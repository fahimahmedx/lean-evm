/-
  LeanEVM.Compiler.OptimizeProofs — Pure-kernel (`0 sorry`) soundness proofs for the
  certified SSA optimizer (`validateOptStep`, `validateOptTrace`, `validateOptProgram`).

  Proves that whenever `validateOptProgram raw opt cert = true`, the raw and optimized
  `EvmIR` programs are semantically identical for EVERY initial `IRWorld` and EVERY `fuel`:
    `∀ w fuel, evalIRProg raw w fuel = evalIRProg opt w fuel`.
-/
import LeanEVM.Compiler.IR
import LeanEVM.Compiler.Optimize
import LeanEVM.Compiler.Validate
import LeanEVM.Compiler.Proofs

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.Compiler.Proofs

-- ============================================================================
-- 1. Helper Lemmas (List split, RegEnv, Constant-Tracking)
-- ============================================================================

private theorem list_split_at {α : Type} (xs : List α) (idx : Nat) (h : idx < xs.length) :
    xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
    cases idx with
    | zero => simp
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons,
                 List.cons_append]
      congr 1
      exact ih i' h

theorem RegEnv.set_self (ρ : RegEnv) (r : VReg) (v : UInt256) :
    (ρ.set r v) r = v := by
  simp [RegEnv.set]

theorem RegEnv.set_ne (ρ : RegEnv) (r k : VReg) (v : UInt256) (h : k ≠ r) :
    (ρ.set r v) k = ρ k := by
  simp [RegEnv.set, beq_false_of_ne h]

/-- Evaluating a statement that does not define `r` preserves `ρ r`. -/
theorem evalStmt_preserves_reg (ρ : RegEnv) (w : IRWorld) (s : IRStmt) (r : VReg)
    (hndef : s.defReg? ≠ some r) :
    (evalStmt ρ w s).1 r = ρ r := by
  cases s with
  | pureOp dst op args =>
    simp only [IRStmt.defReg?, ne_eq, Option.some.injEq] at hndef
    simp [evalStmt, RegEnv.set, beq_false_of_ne (Ne.symm hndef)]
  | sload dst slot =>
    simp only [IRStmt.defReg?, ne_eq, Option.some.injEq] at hndef
    simp [evalStmt, RegEnv.set, beq_false_of_ne (Ne.symm hndef)]
  | tload dst slot =>
    simp only [IRStmt.defReg?, ne_eq, Option.some.injEq] at hndef
    simp [evalStmt, RegEnv.set, beq_false_of_ne (Ne.symm hndef)]
  | sstore _ _ | tstore _ _ | log _ _ =>
    simp [evalStmt]

private theorem option_some_beq_false {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (some a == some b) = false := by
  simp [h]

private theorem lookupConstBefore_go_sound
    (xs : List IRStmt) (idx : Nat) (r : VReg) (cur : Option UInt256)
    (ρ : RegEnv) (w : IRWorld) (v : UInt256)
    (hcur : ∀ c, cur = some c → ρ r = c)
    (hres : lookupConstBefore.go r xs idx cur = some v) :
    (evalStmts ρ w (xs.take idx)).1 r = v := by
  induction idx generalizing xs cur ρ w with
  | zero =>
    simp only [lookupConstBefore.go] at hres
    simp only [List.take_zero, evalStmts_nil]
    exact hcur v hres
  | succ i' ih =>
    cases xs with
    | nil =>
      simp only [lookupConstBefore.go] at hres
      simp only [List.take_nil, evalStmts_nil]
      exact hcur v hres
    | cons s rest =>
      simp only [lookupConstBefore.go] at hres
      simp only [List.take_succ_cons, evalStmts_cons]
      apply ih rest _ (evalStmt ρ w s).1 (evalStmt ρ w s).2 _ hres
      intro c hc
      cases s with
      | pureOp dst op args =>
        cases op with
        | const cv =>
          cases args with
          | nil =>
            dsimp only at hc
            by_cases hEq : dst = r
            · subst hEq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
              subst hc
              simp [evalStmt, RegEnv.set, PureOp.eval]
            · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hc
              rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?, hEq])]
              exact hcur c hc
          | cons _ _ =>
            dsimp only [IRStmt.defReg?] at hc
            by_cases hEq : dst = r
            · subst hEq; simp at hc
            · simp only [option_some_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hc
              rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?, hEq])]
              exact hcur c hc
        | _ =>
          dsimp only [IRStmt.defReg?] at hc
          by_cases hEq : dst = r
          · subst hEq; simp at hc
          · simp only [option_some_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hc
            rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?, hEq])]
            exact hcur c hc
      | sload dst slot =>
        dsimp only [IRStmt.defReg?] at hc
        by_cases hEq : dst = r
        · subst hEq; simp at hc
        · simp only [option_some_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hc
          rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?, hEq])]
          exact hcur c hc
      | tload dst slot =>
        dsimp only [IRStmt.defReg?] at hc
        by_cases hEq : dst = r
        · subst hEq; simp at hc
        · simp only [option_some_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hc
          rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?, hEq])]
          exact hcur c hc
      | sstore _ _ | tstore _ _ | log _ _ =>
        simp only [IRStmt.defReg?] at hc
        rw [evalStmt_preserves_reg ρ w _ r (by simp [IRStmt.defReg?])]
        exact hcur c hc

theorem lookupConstAtEnd_sound (stmts : List IRStmt) (r : VReg) (ρ : RegEnv) (w : IRWorld)
    (v : UInt256) (h : lookupConstAtEnd stmts r = some v) :
    (evalStmts ρ w stmts).1 r = v := by
  have := lookupConstBefore_go_sound stmts stmts.length r none ρ w v (by intro _ hc; cases hc) h
  simpa [List.take_length] using this

theorem PureOp.eval_envIndependent (op : PureOp) (h : op.isEnvIndependent = true)
    (env1 env2 : EvmEnv) (args : List UInt256) :
    PureOp.eval env1 op args = PureOp.eval env2 op args := by
  cases op <;> simp [PureOp.isEnvIndependent] at h <;>
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl

theorem mapM_lookupConstAtEnd_sound (pre : List IRStmt) (args : List VReg) (vals : List UInt256)
    (ρ : RegEnv) (w : IRWorld)
    (h : args.mapM (lookupConstAtEnd pre) = some vals) :
    args.map (evalStmts ρ w pre).1 = vals := by
  induction args generalizing vals with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : lookupConstAtEnd pre a with
    | none => simp [ha] at h
    | some va =>
      simp only [ha] at h
      cases hrest : rest.mapM (lookupConstAtEnd pre) with
      | none => simp [hrest] at h
      | some vrest =>
        simp only [hrest, pure, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, lookupConstAtEnd_sound pre a ρ w va ha, ih vrest hrest]

-- ============================================================================
-- 2. Block Lookup & Update Lemmas (for `Nodup` block IDs)
-- ============================================================================

private theorem findBlock_map_eq (bs : List IRBlock) (bid : BlockId) (g : IRBlock → IRBlock)
    (blk : IRBlock) (hfind : bs.find? (·.id == bid) = some blk) (hid : (g blk).id = bid) :
    (bs.map fun b => if b.id == bid then g b else b).find? (·.id == bid) = some (g blk) := by
  induction bs with
  | nil => cases hfind
  | cons b rest ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.find?_cons]
    cases hb : (b.id == bid)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
      exact ih hfind
    · simp only [hb, Option.some.injEq] at hfind
      subst hfind
      simp [hid]

theorem findBlock_updateBlock_eq (f : IRFunc) (bid : BlockId) (g : IRBlock → IRBlock)
    (blk : IRBlock) (hfind : f.findBlock? bid = some blk) (hid : (g blk).id = bid) :
    (updateBlock f bid g).findBlock? bid = some (g blk) :=
  findBlock_map_eq f.blocks bid g blk hfind hid

private theorem findBlock_id_eq {f : IRFunc} {bid : BlockId} {blk : IRBlock}
    (h : f.findBlock? bid = some blk) : blk.id = bid := by
  unfold IRFunc.findBlock? at h
  have := List.find?_some (p := fun b : IRBlock => b.id == bid) h
  exact beq_iff_eq.mp this

private theorem findBlock_map_ne (bs : List IRBlock) (bid other : BlockId) (g : IRBlock → IRBlock)
    (hne : other ≠ bid) (hid : ∀ b, b.id = bid → (g b).id = bid) :
    (bs.map fun b => if b.id == bid then g b else b).find? (·.id == other) =
    bs.find? (·.id == other) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hb : (b.id == bid)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ho : (b.id == other)
      · exact ih
      · rfl
    · simp only [↓reduceIte]
      have hbid : b.id = bid := beq_iff_eq.mp hb
      have hne1 : ((g b).id == other) = false := beq_false_of_ne (by rw [hid b hbid]; exact Ne.symm hne)
      have hne2 : (b.id == other) = false := beq_false_of_ne (by rw [hbid]; exact Ne.symm hne)
      simp only [hne1, hne2]
      exact ih

theorem findBlock_updateBlock_ne (f : IRFunc) (bid other : BlockId) (g : IRBlock → IRBlock)
    (hne : other ≠ bid) (hid : ∀ b, b.id = bid → (g b).id = bid) :
    (updateBlock f bid g).findBlock? other = f.findBlock? other :=
  findBlock_map_ne f.blocks bid other g hne hid

/-- Block-level semantic congruence for `evalIRFunc`. -/
theorem evalIRFunc_congr_block (f1 f2 : IRFunc)
    (hfind : ∀ bid, (f1.findBlock? bid).isSome = (f2.findBlock? bid).isSome)
    (hparams : ∀ bid b1 b2, f1.findBlock? bid = some b1 → f2.findBlock? bid = some b2 →
      b1.params = b2.params)
    (hstep : ∀ bid b1 b2 ρ w, f1.findBlock? bid = some b1 → f2.findBlock? bid = some b2 →
      evalStmts ρ w b1.stmts = evalStmts ρ w b2.stmts ∧
      (let (ρ', _) := evalStmts ρ w b1.stmts
       match b1.term, b2.term with
       | .jmp t1 a1, .jmp t2 a2 => t1 = t2 ∧ a1.map ρ' = a2.map ρ'
       | .br c1 t1 ta1 e1 ea1, .br c2 t2 ta2 e2 ea2 =>
           (if ρ' c1 != 0 then (t1, ta1.map ρ') else (e1, ea1.map ρ')) =
           (if ρ' c2 != 0 then (t2, ta2.map ρ') else (e2, ea2.map ρ'))
       | .br c1 t1 ta1 e1 ea1, .jmp t2 a2 =>
           (if ρ' c1 != 0 then (t1, ta1.map ρ') else (e1, ea1.map ρ')) = (t2, a2.map ρ')
       | .evmReturn ws1, .evmReturn ws2 => ws1.map ρ' = ws2.map ρ'
       | .evmRevert r1, .evmRevert r2 => r1.map ρ' = r2.map ρ'
       | .evmStop, .evmStop => True
       | .unreach, .unreach => True
       | _, _ => False)) :
    ∀ fuel bid ρ w, evalIRFunc f1 bid ρ w fuel = evalIRFunc f2 bid ρ w fuel := by
  have jumpHelper : ∀ (fuel' : Nat) (t : BlockId) (ρ' : RegEnv) (args1 args2 : List UInt256) (w' : IRWorld),
      (∀ bid ρ w, evalIRFunc f1 bid ρ w fuel' = evalIRFunc f2 bid ρ w fuel') →
      args1 = args2 →
      (match f1.findBlock? t with
       | none => IROutcome.stuck
       | some tblk => evalIRFunc f1 t (RegEnv.setMany ρ' tblk.params args1) w' fuel') =
      (match f2.findBlock? t with
       | none => IROutcome.stuck
       | some tblk => evalIRFunc f2 t (RegEnv.setMany ρ' tblk.params args2) w' fuel') := by
    intro fuel' t ρ' a1 a2 w' ih ha
    subst ha
    cases htf1 : f1.findBlock? t with
    | none =>
      have ht := hfind t; rw [htf1] at ht
      cases htf2 : f2.findBlock? t with
      | none => rfl
      | some _ => simp [htf2] at ht
    | some tb1 =>
      have ht := hfind t; rw [htf1] at ht
      cases htf2 : f2.findBlock? t with
      | none => simp [htf2] at ht
      | some tb2 =>
        dsimp only
        rw [hparams t tb1 tb2 htf1 htf2]
        exact ih t _ w'
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel' ih =>
    intro bid ρ w
    simp only [evalIRFunc]
    cases hb1 : f1.findBlock? bid with
    | none =>
      have h2 := hfind bid; rw [hb1] at h2
      cases hb2 : f2.findBlock? bid with
      | none => rfl
      | some _ => simp [hb2] at h2
    | some b1 =>
      have h2 := hfind bid; rw [hb1] at h2
      cases hb2 : f2.findBlock? bid with
      | none => simp [hb2] at h2
      | some b2 =>
        have ⟨hstmts, hterm⟩ := hstep bid b1 b2 ρ w hb1 hb2
        simp only [← hstmts]
        cases hst : evalStmts ρ w b1.stmts with
        | mk ρ' w' =>
          simp only [hst] at hterm
          cases ht1 : b1.term <;> cases ht2 : b2.term <;> simp only [ht1, ht2] at hterm
          all_goals try exact False.elim hterm
          · rcases hterm with ⟨rfl, hargs⟩
            exact jumpHelper fuel' _ ρ' _ _ w' ih hargs
          · split at hterm
            · rename_i hc1
              simp only [hc1, ↓reduceIte]
              injection hterm with htEq haEq
              subst htEq
              exact jumpHelper fuel' _ ρ' _ _ w' ih haEq
            · rename_i hc1
              simp only [hc1]
              injection hterm with htEq haEq
              subst htEq
              exact jumpHelper fuel' _ ρ' _ _ w' ih haEq
          · rename_i c1 t1 ta1 e1 ea1 c2 t2 ta2 e2 ea2
            by_cases hc1 : (ρ' c1 != 0) = true <;> by_cases hc2 : (ρ' c2 != 0) = true <;>
              simp only [hc1, hc2, ↓reduceIte, Bool.false_eq_true] at hterm ⊢ <;>
              (injection hterm with htEq haEq; subst htEq; exact jumpHelper fuel' _ ρ' _ _ w' ih haEq)
          · simp [hterm]
          · rename_i r1 r2
            cases r1 <;> cases r2 <;> simp at hterm ⊢
            rw [hterm]
          · rfl
          · rfl

-- ============================================================================
-- 3. Soundness of All 26 Algebraic Rules (`AlgRule`)
-- ============================================================================

private theorem ofBool_true_eq_1 : UInt256.ofBool true = 1 := by decide
private theorem ofBool_false_eq_0 : UInt256.ofBool false = 0 := by decide

/-- All 26 algebraic simplification rules proved individually for instant kernel checking. -/
theorem applyAlgRule_sound (pre : List IRStmt) (s s' : IRStmt) (rule : AlgRule)
    (ρ : RegEnv) (w : IRWorld)
    (h : applyAlgRule? pre s rule = some s') :
    let (ρ1, w1) := evalStmts ρ w pre
    evalStmt ρ1 w1 s = evalStmt ρ1 w1 s' := by
  have hc := fun r v (hc : lookupConstAtEnd pre r = some v) =>
    lookupConstAtEnd_sound pre r ρ w v hc
  cases s with
  | sload _ _ | sstore _ _ | tload _ _ | tstore _ _ | log _ _ =>
    cases rule <;> simp [applyAlgRule?] at h
  | pureOp dst op args =>
    cases args with
    | nil => cases op <;> cases rule <;> simp [applyAlgRule?] at h
    | cons a r1 =>
      cases r1 with
      | nil => cases op <;> cases rule <;> simp [applyAlgRule?] at h
      | cons b r2 =>
        cases r2 with
        | cons _ _ => cases op <;> cases rule <;> simp [applyAlgRule?] at h
        | nil =>
          cases rule with
          | addZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_add_zero]
            · cases h
          | addZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_zero_add]
            · cases h
          | subZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_sub_zero]
            · cases h
          | subSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_sub_self]
            · cases h
          | mulZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_mul_zero]
            · cases h
          | mulZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_zero_mul]
            · cases h
          | mulOneR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 1 (beq_iff_eq.mp ‹_›), uint256_mul_one]
            · cases h
          | mulOneL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 1 (beq_iff_eq.mp ‹_›), uint256_one_mul]
            · cases h
          | divOneR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 1 (beq_iff_eq.mp ‹_›), uint256_div_one]
            · cases h
          | divZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_div_zero]
            · cases h
          | modZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_mod_zero]
            · cases h
          | modOneR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 1 (beq_iff_eq.mp ‹_›), uint256_mod_one]
            · cases h
          | andZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_and_zero]
            · cases h
          | andZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_zero_and]
            · cases h
          | andSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_and_self]
            · cases h
          | orZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_or_zero]
            · cases h
          | orZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_zero_or]
            · cases h
          | orSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_or_self]
            · cases h
          | xorZeroR =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc b 0 (beq_iff_eq.mp ‹_›), uint256_xor_zero]
            · cases h
          | xorZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_zero_xor]
            · cases h
          | xorSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_xor_self]
            · cases h
          | shlZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_shl_zero]
            · cases h
          | shrZeroL =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, hc a 0 (beq_iff_eq.mp ‹_›), uint256_shr_zero]
            · cases h
          | eqSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_eq_self, ofBool_true_eq_1]
            · cases h
          | ltSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_lt_self, ofBool_false_eq_0]
            · cases h
          | gtSelf =>
            cases op <;> simp only [applyAlgRule?] at h <;> try cases h
            split at h; · injection h with hs; subst hs; have hab : a = b := beq_iff_eq.mp ‹_›; subst hab; simp only [evalStmt, PureOp.eval, List.map_cons, List.map_nil, uint256_gt_self, ofBool_false_eq_0]
            · cases h

-- ============================================================================
-- 4. Copy Propagation, DCE, and Dead-Block Elimination Soundness
-- ============================================================================

theorem evalStmt_substUses_eq (oldReg newReg : VReg) (ρ : RegEnv) (w : IRWorld) (s : IRStmt)
    (heq : ρ oldReg = ρ newReg) :
    evalStmt ρ w (s.substUses fun r => if r == oldReg then newReg else r) = evalStmt ρ w s := by
  have h1 : ∀ r : VReg, ρ (if r == oldReg then newReg else r) = ρ r := by
    intro r
    by_cases h : r = oldReg
    · subst h; simp [heq]
    · simp [beq_false_of_ne h]
  have hmap : ∀ xs : List VReg,
      (xs.map fun r => if r == oldReg then newReg else r).map ρ = xs.map ρ := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.map_cons, h1 x, ih]
  cases s with
  | pureOp dst op args => simp only [IRStmt.substUses, evalStmt, hmap]
  | sload dst slot => simp only [IRStmt.substUses, evalStmt, h1]
  | tload dst slot => simp only [IRStmt.substUses, evalStmt, h1]
  | sstore slot val => simp only [IRStmt.substUses, evalStmt, h1]
  | tstore slot val => simp only [IRStmt.substUses, evalStmt, h1]
  | log topics dataWords => simp only [IRStmt.substUses, evalStmt, hmap]

theorem substCopyInTail_go_sound (oldReg newReg : VReg) (tail : List IRStmt)
    (ρ : RegEnv) (w : IRWorld) (heq : ρ oldReg = ρ newReg) :
    let (tail', cont) := substCopyInTail.go oldReg newReg (fun r => if r == oldReg then newReg else r) tail
    evalStmts ρ w tail' = evalStmts ρ w tail ∧
    (cont = true → (evalStmts ρ w tail).1 oldReg = (evalStmts ρ w tail).1 newReg) := by
  induction tail generalizing ρ w with
  | nil => simp [substCopyInTail.go, evalStmts_nil, heq]
  | cons s rest ih =>
    simp only [substCopyInTail.go]
    have hsEq := evalStmt_substUses_eq oldReg newReg ρ w s heq
    split
    · simp only [evalStmts_cons, hsEq, Bool.false_eq_true, false_implies, and_true]
    · rename_i hndef
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hndef
      have heq' : (evalStmt ρ w s).1 oldReg = (evalStmt ρ w s).1 newReg := by
        rw [evalStmt_preserves_reg ρ w s oldReg hndef.1,
            evalStmt_preserves_reg ρ w s newReg hndef.2]
        exact heq
      have hih := ih (evalStmt ρ w s).1 (evalStmt ρ w s).2 heq'
      cases hgo : substCopyInTail.go oldReg newReg (fun r => if r == oldReg then newReg else r) rest with
      | mk r' cont =>
        simp only [hgo] at hih
        simp only [evalStmts_cons, hsEq, hih.1, true_and]
        exact hih.2

def EqExcept (dead : VReg) (ρ1 ρ2 : RegEnv) : Prop :=
  ∀ r, r ≠ dead → ρ1 r = ρ2 r

theorem EqExcept.refl (dead : VReg) (ρ : RegEnv) : EqExcept dead ρ ρ :=
  fun _ _ => rfl

theorem EqExcept.set_both (dead : VReg) (ρ1 ρ2 : RegEnv) (r : VReg) (v : UInt256)
    (h : EqExcept dead ρ1 ρ2) :
    EqExcept dead (ρ1.set r v) (ρ2.set r v) := by
  intro k hk
  by_cases hkr : k = r
  · subst hkr; simp [RegEnv.set]
  · simp [RegEnv.set, beq_false_of_ne hkr, h k hk]

theorem EqExcept.setMany_both (dead : VReg) (ρ1 ρ2 : RegEnv) (rs : List VReg) (vs : List UInt256)
    (h : EqExcept dead ρ1 ρ2) :
    EqExcept dead (RegEnv.setMany ρ1 rs vs) (RegEnv.setMany ρ2 rs vs) := by
  induction rs generalizing ρ1 ρ2 vs with
  | nil => exact h
  | cons r rest ih =>
    cases vs with
    | nil => exact h
    | cons v vrest => exact ih (ρ1.set r v) (ρ2.set r v) vrest (EqExcept.set_both dead ρ1 ρ2 r v h)

theorem EqExcept.map_eq (dead : VReg) (ρ1 ρ2 : RegEnv) (xs : List VReg)
    (h : EqExcept dead ρ1 ρ2) (hnu : xs.contains dead = false) :
    xs.map ρ1 = xs.map ρ2 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnu
    simp only [List.map_cons, h x (Ne.symm hnu.1), ih hnu.2]

theorem evalStmt_eqExcept (dead : VReg) (ρ1 ρ2 : RegEnv) (w : IRWorld) (s : IRStmt)
    (h : EqExcept dead ρ1 ρ2) (hnu : s.usedRegs.contains dead = false) :
    EqExcept dead (evalStmt ρ1 w s).1 (evalStmt ρ2 w s).1 ∧
    (evalStmt ρ1 w s).2 = (evalStmt ρ2 w s).2 := by
  cases s with
  | pureOp dst op args =>
    simp only [IRStmt.usedRegs] at hnu
    have hm := EqExcept.map_eq dead ρ1 ρ2 args h hnu
    simp only [evalStmt, hm]
    exact ⟨EqExcept.set_both dead ρ1 ρ2 dst _ h, trivial⟩
  | sload dst slot =>
    simp only [IRStmt.usedRegs, List.contains_cons, List.contains_nil, Bool.or_false,
               beq_eq_false_iff_ne] at hnu
    have hs := h slot (Ne.symm hnu)
    simp only [evalStmt, hs]
    exact ⟨EqExcept.set_both dead ρ1 ρ2 dst _ h, trivial⟩
  | tload dst slot =>
    simp only [IRStmt.usedRegs, List.contains_cons, List.contains_nil, Bool.or_false,
               beq_eq_false_iff_ne] at hnu
    have hs := h slot (Ne.symm hnu)
    simp only [evalStmt, hs]
    exact ⟨EqExcept.set_both dead ρ1 ρ2 dst _ h, trivial⟩
  | sstore slot val =>
    simp only [IRStmt.usedRegs, List.contains_cons, List.contains_nil, Bool.or_false,
               Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnu
    have hs := h slot (Ne.symm hnu.1)
    have hv := h val (Ne.symm hnu.2)
    simp only [evalStmt, hs, hv]
    exact ⟨h, trivial⟩
  | tstore slot val =>
    simp only [IRStmt.usedRegs, List.contains_cons, List.contains_nil, Bool.or_false,
               Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnu
    have hs := h slot (Ne.symm hnu.1)
    have hv := h val (Ne.symm hnu.2)
    simp only [evalStmt, hs, hv]
    exact ⟨h, trivial⟩
  | log topics dataWords =>
    simp only [IRStmt.usedRegs, List.contains_append, Bool.or_eq_false_iff] at hnu
    have ht := EqExcept.map_eq dead ρ1 ρ2 topics h hnu.1
    have hd := EqExcept.map_eq dead ρ1 ρ2 dataWords h hnu.2
    simp only [evalStmt, ht, hd]
    exact ⟨h, trivial⟩

theorem evalStmts_eqExcept (dead : VReg) (ρ1 ρ2 : RegEnv) (w : IRWorld) (stmts : List IRStmt)
    (h : EqExcept dead ρ1 ρ2) (hnu : regUsedInStmts dead stmts = false) :
    EqExcept dead (evalStmts ρ1 w stmts).1 (evalStmts ρ2 w stmts).1 ∧
    (evalStmts ρ1 w stmts).2 = (evalStmts ρ2 w stmts).2 := by
  induction stmts generalizing ρ1 ρ2 w with
  | nil => exact ⟨h, rfl⟩
  | cons s rest ih =>
    simp only [regUsedInStmts, List.any_cons, Bool.or_eq_false_iff] at hnu
    have ⟨hρ, hw⟩ := evalStmt_eqExcept dead ρ1 ρ2 w s h hnu.1
    simp only [evalStmts_cons, hw]
    exact ih (evalStmt ρ1 w s).1 (evalStmt ρ2 w s).1 (evalStmt ρ2 w s).2 hρ hnu.2

private theorem dce_sound (f1 : IRFunc) (bid : BlockId) (idx : Nat) (blk : IRBlock)
    (dst : VReg) (op : PureOp) (args : List VReg)
    (hfind : f1.findBlock? bid = some blk)
    (hidx : idx < blk.stmts.length)
    (hstmt : blk.stmts[idx] = .pureOp dst op args)
    (hunused : regUsedInFunc dst f1 = false) :
    let blk' := { blk with stmts := blk.stmts.take idx ++ blk.stmts.drop (idx + 1) }
    let f2 := updateBlock f1 bid (fun _ => blk')
    ∀ fuel curBid ρ1 ρ2 w, EqExcept dst ρ1 ρ2 →
      evalIRFunc f1 curBid ρ1 w fuel = evalIRFunc f2 curBid ρ2 w fuel := by
  intro blk' f2 fuel
  have hblkid : blk.id = bid := findBlock_id_eq hfind
  have hblockUnused : ∀ b ∈ f1.blocks, regUsedInBlock dst b = false := by
    intro b hb
    unfold regUsedInFunc at hunused
    rw [List.any_eq_false] at hunused
    have := hunused b hb
    cases h : regUsedInBlock dst b <;> simp_all
  have hfindEq : ∀ b, f1.findBlock? b = none → f2.findBlock? b = none := by
    intro b hb
    by_cases heq : b = bid
    · subst heq; rw [hfind] at hb; cases hb
    · dsimp only [f2]
      rw [findBlock_updateBlock_ne f1 bid b (fun _ => blk') heq (fun _ _ => hblkid), hb]
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel' ih =>
    intro curBid ρ1 ρ2 w heq
    simp only [evalIRFunc]
    cases hb1 : f1.findBlock? curBid with
    | none => rw [hfindEq curBid hb1]
    | some b1 =>
      have hb1Mem : b1 ∈ f1.blocks := List.mem_of_find?_eq_some hb1
      have hbu := hblockUnused b1 hb1Mem
      simp only [regUsedInBlock, Bool.or_eq_false_iff] at hbu
      have hblkEval : ∃ b2, f2.findBlock? curBid = some b2 ∧ b2.term = b1.term ∧
          EqExcept dst (evalStmts ρ1 w b1.stmts).1 (evalStmts ρ2 w b2.stmts).1 ∧
          (evalStmts ρ1 w b1.stmts).2 = (evalStmts ρ2 w b2.stmts).2 := by
        by_cases hcb : curBid = bid
        · subst hcb
          rw [hfind] at hb1; injection hb1 with hb1eq; subst hb1eq
          have hf2 := findBlock_updateBlock_eq f1 curBid (fun _ => blk') blk hfind hblkid
          refine ⟨blk', hf2, rfl, ?_⟩
          have hsplit : blk.stmts = blk.stmts.take idx ++ [blk.stmts[idx]] ++ blk.stmts.drop (idx + 1) :=
            list_split_at blk.stmts idx hidx
          have hnuSplit : regUsedInStmts dst (blk.stmts.take idx) = false ∧
              regUsedInStmts dst (blk.stmts.drop (idx + 1)) = false := by
            have h1 := hbu.1
            rw [hsplit] at h1
            simp only [regUsedInStmts, List.any_append, Bool.or_eq_false_iff] at h1
            exact ⟨h1.1.1, h1.2⟩
          have hlhs : evalStmts ρ1 w blk.stmts =
              evalStmts ρ1 w (blk.stmts.take idx ++ [blk.stmts[idx]] ++ blk.stmts.drop (idx + 1)) := by
            rw [← hsplit]
          rw [hlhs]
          simp only [evalStmts_append, blk']
          have ⟨hpreρ, hpreW⟩ := evalStmts_eqExcept dst ρ1 ρ2 w (blk.stmts.take idx) heq hnuSplit.1
          have hmid :
              let (ρa, wa) := evalStmts ρ1 w (blk.stmts.take idx)
              let (ρb, wb) := evalStmts ρ2 w (blk.stmts.take idx)
              EqExcept dst (evalStmts ρa wa [blk.stmts[idx]]).1 ρb ∧
              (evalStmts ρa wa [blk.stmts[idx]]).2 = wb := by
            simp only [hstmt, evalStmts_cons, evalStmts_nil, evalStmt]
            refine ⟨?_, hpreW⟩
            intro r hr
            rw [RegEnv.set_ne _ dst r _ hr]
            exact hpreρ r hr
          simp only [hmid.2]
          exact evalStmts_eqExcept dst _ _ _ (blk.stmts.drop (idx + 1)) hmid.1 hnuSplit.2
        · have hf2 := findBlock_updateBlock_ne f1 bid curBid (fun _ => blk') hcb (fun _ _ => hblkid)
          rw [hf2, hb1]
          exact ⟨b1, rfl, rfl, evalStmts_eqExcept dst ρ1 ρ2 w b1.stmts heq hbu.1⟩
      rcases hblkEval with ⟨b2, hb2, htermEq, hpostρ, hpostW⟩
      rw [hb2]
      dsimp only
      rw [htermEq]
      cases hst1 : evalStmts ρ1 w b1.stmts with
      | mk ρ1' w1' =>
        cases hst2 : evalStmts ρ2 w b2.stmts with
        | mk ρ2' w2' =>
          simp only [hst1, hst2] at hpostρ hpostW
          subst hpostW
          have htu := hbu.2
          have hparamsEq : ∀ tid tb1, f1.findBlock? tid = some tb1 →
              ∃ tb2, f2.findBlock? tid = some tb2 ∧ tb2.params = tb1.params := by
            intro tid tb1 htf1
            by_cases ht : tid = bid
            · subst ht
              rw [hfind] at htf1; injection htf1 with hteq; subst hteq
              exact ⟨blk', findBlock_updateBlock_eq f1 tid (fun _ => blk') blk hfind hblkid, rfl⟩
            · rw [findBlock_updateBlock_ne f1 bid tid (fun _ => blk') ht (fun _ _ => hblkid), htf1]
              exact ⟨tb1, rfl, rfl⟩
          cases htm : b1.term with
          | jmp target args =>
            dsimp only
            simp only [htm, IRTerm.usedRegs] at htu
            have hargs := EqExcept.map_eq dst ρ1' ρ2' args hpostρ htu
            cases htf1 : f1.findBlock? target with
            | none => rw [hfindEq target htf1]
            | some tb1 =>
              rcases hparamsEq target tb1 htf1 with ⟨tb2, htf2, hp⟩
              rw [htf2]
              dsimp only
              rw [hp, hargs]
              exact ih target _ _ w1' (EqExcept.setMany_both dst ρ1' ρ2' tb1.params _ hpostρ)
          | br cond t tArgs e eArgs =>
            dsimp only
            simp only [htm, IRTerm.usedRegs, List.contains_cons, List.contains_append,
                       Bool.or_eq_false_iff, beq_eq_false_iff_ne] at htu
            have hc := hpostρ cond (Ne.symm htu.1)
            have htA := EqExcept.map_eq dst ρ1' ρ2' tArgs hpostρ htu.2.1
            have heA := EqExcept.map_eq dst ρ1' ρ2' eArgs hpostρ htu.2.2
            simp only [hc]
            by_cases hcond : (ρ2' cond != 0) = true
            · simp only [hcond, ↓reduceIte]
              cases htf1 : f1.findBlock? t with
              | none => rw [hfindEq t htf1]
              | some tb1 =>
                rcases hparamsEq t tb1 htf1 with ⟨tb2, htf2, hp⟩
                rw [htf2]
                dsimp only
                rw [hp, htA]
                exact ih t _ _ w1' (EqExcept.setMany_both dst ρ1' ρ2' tb1.params _ hpostρ)
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              cases htf1 : f1.findBlock? e with
              | none => rw [hfindEq e htf1]
              | some tb1 =>
                rcases hparamsEq e tb1 htf1 with ⟨tb2, htf2, hp⟩
                rw [htf2]
                dsimp only
                rw [hp, heA]
                exact ih e _ _ w1' (EqExcept.setMany_both dst ρ1' ρ2' tb1.params _ hpostρ)
          | evmReturn words =>
            dsimp only
            simp only [htm, IRTerm.usedRegs] at htu
            rw [EqExcept.map_eq dst ρ1' ρ2' words hpostρ htu]
          | evmRevert r? =>
            dsimp only
            cases r? with
            | none => rfl
            | some r =>
              dsimp only
              simp only [htm, IRTerm.usedRegs, List.contains_cons, List.contains_nil,
                         Bool.or_false, beq_eq_false_iff_ne] at htu
              rw [hpostρ r (Ne.symm htu)]
          | evmStop => rfl
          | unreach => rfl

private theorem deadBlockElim_sound (f1 : IRFunc) (deadId : BlockId)
    (hnoEdge : f1.blocks.any (fun b => b.id != deadId && b.term.successors.contains deadId) = false) :
    let f2 : IRFunc := { f1 with blocks := f1.blocks.filter (·.id != deadId) }
    ∀ fuel curBid ρ w, curBid ≠ deadId →
      evalIRFunc f1 curBid ρ w fuel = evalIRFunc f2 curBid ρ w fuel := by
  intro f2 fuel
  have hfindNe : ∀ b, b ≠ deadId → f2.findBlock? b = f1.findBlock? b := by
    intro b hne
    unfold IRFunc.findBlock?
    simp only [f2]
    induction f1.blocks with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filter_cons, List.find?_cons]
      cases hx : (x.id != deadId)
      · have hxid : x.id = deadId := by simpa using hx
        have hxb : (x.id == b) = false := beq_false_of_ne (by rw [hxid]; exact Ne.symm hne)
        simp [hxb, ih]
      · simp only [↓reduceIte, List.find?_cons]
        cases (x.id == b) <;> simp [ih]
  have hsuccNe : ∀ b ∈ f1.blocks, b.id ≠ deadId →
      ∀ s ∈ b.term.successors, s ≠ deadId := by
    intro b hb hbid s hs hseq
    subst hseq
    rw [List.any_eq_false] at hnoEdge
    have hnot := hnoEdge b hb
    have h1 : (b.id != s) = true := bne_iff_ne.mpr hbid
    have h2 : b.term.successors.contains s = true := List.contains_iff_mem.mpr hs
    rw [h1, h2] at hnot
    simp at hnot
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel' ih =>
    intro curBid ρ w hne
    simp only [evalIRFunc, hfindNe curBid hne]
    cases hb : f1.findBlock? curBid with
    | none => rfl
    | some blk =>
      dsimp only
      have hmem : blk ∈ f1.blocks := List.mem_of_find?_eq_some hb
      have hblkid : blk.id = curBid := findBlock_id_eq hb
      have hblkNe : blk.id ≠ deadId := by rw [hblkid]; exact hne
      cases hst : evalStmts ρ w blk.stmts with
      | mk ρ' w' =>
        dsimp only
        cases htm : blk.term with
        | jmp target args =>
          dsimp only
          have htNe : target ≠ deadId :=
            hsuccNe blk hmem hblkNe target (by simp [htm, IRTerm.successors])
          rw [hfindNe target htNe]
          cases f1.findBlock? target with
          | none => rfl
          | some tb => exact ih target _ w' htNe
        | br cond t tArgs e eArgs =>
          dsimp only
          by_cases hcond : (ρ' cond != 0) = true
          · simp only [hcond, ↓reduceIte]
            have htNe : t ≠ deadId :=
              hsuccNe blk hmem hblkNe t (by simp [htm, IRTerm.successors])
            rw [hfindNe t htNe]
            cases f1.findBlock? t with
            | none => rfl
            | some tb => exact ih t _ w' htNe
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have heNe : e ≠ deadId :=
              hsuccNe blk hmem hblkNe e (by simp [htm, IRTerm.successors])
            rw [hfindNe e heNe]
            cases f1.findBlock? e with
            | none => rfl
            | some tb => exact ih e _ w' heNe
        | evmReturn _ => rfl
        | evmRevert r? => cases r? <;> rfl
        | evmStop => rfl
        | unreach => rfl

-- ============================================================================
-- 5. Master Single-Step, Trace, and Whole-Program Optimization Soundness
-- ============================================================================

/-- Helper to factor out boilerplate for single-block statement/term replacement proofs. -/
private theorem updateBlock_congr (f1 : IRFunc) (bid : BlockId) (blk blk' : IRBlock)
    (hfind : f1.findBlock? bid = some blk)
    (hid : blk'.id = bid)
    (hpar : blk'.params = blk.params)
    (hblkEq : ∀ ρ w, evalStmts ρ w blk.stmts = evalStmts ρ w blk'.stmts ∧
      (let (ρ', _) := evalStmts ρ w blk.stmts
       match blk.term, blk'.term with
       | .jmp t1 a1, .jmp t2 a2 => t1 = t2 ∧ a1.map ρ' = a2.map ρ'
       | .br c1 t1 ta1 e1 ea1, .br c2 t2 ta2 e2 ea2 =>
           (if ρ' c1 != 0 then (t1, ta1.map ρ') else (e1, ea1.map ρ')) =
           (if ρ' c2 != 0 then (t2, ta2.map ρ') else (e2, ea2.map ρ'))
       | .br c1 t1 ta1 e1 ea1, .jmp t2 a2 =>
           (if ρ' c1 != 0 then (t1, ta1.map ρ') else (e1, ea1.map ρ')) = (t2, a2.map ρ')
       | .evmReturn ws1, .evmReturn ws2 => ws1.map ρ' = ws2.map ρ'
       | .evmRevert r1, .evmRevert r2 => r1.map ρ' = r2.map ρ'
       | .evmStop, .evmStop => True
       | .unreach, .unreach => True
       | _, _ => False)) :
    ∀ w fuel, evalIRFunc f1 f1.entry RegEnv.empty w fuel =
              evalIRFunc (updateBlock f1 bid (fun _ => blk')) f1.entry RegEnv.empty w fuel := by
  intro w fuel
  apply evalIRFunc_congr_block f1 (updateBlock f1 bid (fun _ => blk')) _ _ _ fuel f1.entry RegEnv.empty w
  · intro b
    by_cases hb : b = bid
    · subst hb
      rw [hfind, findBlock_updateBlock_eq f1 b (fun _ => blk') blk hfind hid]; rfl
    · rw [findBlock_updateBlock_ne f1 bid b (fun _ => blk') hb (fun _ _ => hid)]
  · intro b b1 b2 hb1 hb2
    by_cases hb : b = bid
    · subst hb
      rw [hfind] at hb1; injection hb1 with e1; subst e1
      rw [findBlock_updateBlock_eq f1 b (fun _ => blk') blk hfind hid] at hb2
      injection hb2 with e2; subst e2
      exact hpar.symm
    · rw [findBlock_updateBlock_ne f1 bid b (fun _ => blk') hb (fun _ _ => hid), hb1] at hb2
      injection hb2 with e2; subst e2; rfl
  · intro b b1 b2 ρ w0 hb1 hb2
    by_cases hb : b = bid
    · subst hb
      rw [hfind] at hb1; injection hb1 with e1; subst e1
      rw [findBlock_updateBlock_eq f1 b (fun _ => blk') blk hfind hid] at hb2
      injection hb2 with e2; subst e2
      exact hblkEq ρ w0
    · rw [findBlock_updateBlock_ne f1 bid b (fun _ => blk') hb (fun _ _ => hid), hb1] at hb2
      injection hb2 with e2; subst e2
      refine ⟨rfl, ?_⟩
      cases b1.term <;> simp

theorem applyOptStep_sound (f1 f2 : IRFunc) (step : OptStep)
    (h : applyOptStep? f1 step = some f2) :
    f1.entry = f2.entry ∧
    ∀ w fuel, evalIRFunc f1 f1.entry RegEnv.empty w fuel =
              evalIRFunc f2 f2.entry RegEnv.empty w fuel := by
  unfold applyOptStep? at h
  split at h
  · cases h
  · cases step with
    | constFold bid idx val =>
      cases hfind : f1.findBlock? bid with
      | none => simp [hfind] at h
      | some blk =>
        simp only [hfind] at h
        split at h
        · rename_i hidx
          cases hst : blk.stmts[idx] with
          | pureOp dst op args =>
            simp only [hst] at h
            split at h
            · cases h
            · rename_i hind
              have hind' : op.isEnvIndependent = true := by simpa using hind
              split at h
              · cases h
              · cases hmap : args.mapM (lookupConstAtEnd (blk.stmts.take idx)) with
                | none => simp [hmap] at h
                | some argVals =>
                  simp only [hmap] at h
                  split at h
                  · rename_i hvalEq
                    injection h with hf2; subst hf2
                    have hv : PureOp.eval {} op argVals = val := beq_iff_eq.mp hvalEq
                    have hblkid : blk.id = bid := findBlock_id_eq hfind
                    refine ⟨rfl, updateBlock_congr f1 bid blk _ hfind hblkid rfl ?_⟩
                    intro ρ w0
                    have hsplit := list_split_at blk.stmts idx hidx
                    have hEqStmts : evalStmts ρ w0 blk.stmts =
                        evalStmts ρ w0 (blk.stmts.take idx ++ [.pureOp dst (.const val) []] ++ blk.stmts.drop (idx + 1)) := by
                      rw [congrArg (evalStmts ρ w0) hsplit]
                      simp only [evalStmts_append, hst, evalStmts_cons, evalStmts_nil, evalStmt]
                      have hm := mapM_lookupConstAtEnd_sound (blk.stmts.take idx) args argVals ρ w0 hmap
                      rw [hm, PureOp.eval_envIndependent op hind' _ {} argVals, hv]
                      rfl
                    refine ⟨hEqStmts, ?_⟩
                    cases blk.term <;> simp
                  · cases h
          | sload _ _ => simp [hst] at h
          | sstore _ _ => simp [hst] at h
          | tload _ _ => simp [hst] at h
          | tstore _ _ => simp [hst] at h
          | log _ _ => simp [hst] at h
        · cases h

    | copyProp bid idx =>
      cases hfind : f1.findBlock? bid with
      | none => simp [hfind] at h
      | some blk =>
        simp only [hfind] at h
        split at h
        · rename_i hidx
          cases hst : blk.stmts[idx] with
          | pureOp dst op args =>
            cases op with
            | copy =>
              cases args with
              | cons src rest =>
                cases rest with
                | nil =>
                  simp only [hst] at h
                  injection h with hf2; subst hf2
                  have hblkid : blk.id = bid := findBlock_id_eq hfind
                  refine ⟨rfl, updateBlock_congr f1 bid blk _ hfind hblkid rfl ?_⟩
                  intro ρ w0
                  have hsplit := list_split_at blk.stmts idx hidx
                  dsimp only [substCopyInTail]
                  have hmidEq : (evalStmts ρ w0 (blk.stmts.take idx ++ [blk.stmts[idx]])).1 dst =
                                (evalStmts ρ w0 (blk.stmts.take idx ++ [blk.stmts[idx]])).1 src := by
                    simp only [evalStmts_append, hst, evalStmts_cons, evalStmts_nil, evalStmt,
                               PureOp.eval, List.map_cons, List.map_nil]
                    by_cases hds : dst = src
                    · subst hds; simp [RegEnv.set]
                    · simp [RegEnv.set, beq_false_of_ne (Ne.symm hds)]
                  have htail := substCopyInTail_go_sound dst src (blk.stmts.drop (idx + 1))
                    (evalStmts ρ w0 (blk.stmts.take idx ++ [blk.stmts[idx]])).1
                    (evalStmts ρ w0 (blk.stmts.take idx ++ [blk.stmts[idx]])).2 hmidEq
                  cases hgo : substCopyInTail.go dst src (fun r => if r == dst then src else r) (blk.stmts.drop (idx + 1)) with
                  | mk post' cont =>
                    simp only [hgo] at htail ⊢
                    have hEqStmts : evalStmts ρ w0 blk.stmts =
                        evalStmts ρ w0 (blk.stmts.take idx ++ [.pureOp dst .copy [src]] ++ post') := by
                      rw [← hst]
                      rw [congrArg (evalStmts ρ w0) hsplit]
                      simp only [evalStmts_append] at htail ⊢
                      exact htail.1.symm
                    refine ⟨hEqStmts, ?_⟩
                    cases cont with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases blk.term <;> simp
                    | true =>
                      simp only [↓reduceIte]
                      have hendEq : (evalStmts ρ w0 blk.stmts).1 dst = (evalStmts ρ w0 blk.stmts).1 src := by
                        have hs : evalStmts ρ w0 blk.stmts =
                            evalStmts ρ w0 (blk.stmts.take idx ++ [blk.stmts[idx]] ++ blk.stmts.drop (idx + 1)) := by
                          rw [← hsplit]
                        rw [hs]
                        simp only [evalStmts_append] at htail ⊢
                        exact htail.2 trivial
                      have hsub1 : ∀ r : VReg,
                          (evalStmts ρ w0 blk.stmts).1 (if r == dst then src else r) =
                          (evalStmts ρ w0 blk.stmts).1 r := by
                        intro r
                        by_cases hx : r = dst
                        · subst hx; simp [hendEq]
                        · simp [beq_false_of_ne hx]
                      have hsubMap : ∀ xs : List VReg,
                          (xs.map fun r => if r == dst then src else r).map (evalStmts ρ w0 blk.stmts).1 =
                          xs.map (evalStmts ρ w0 blk.stmts).1 := by
                        intro xs
                        induction xs with
                        | nil => rfl
                        | cons x r ih => simp only [List.map_cons, hsub1 x, ih]
                      cases blk.term with
                      | jmp t args => simp only [IRTerm.substUses, hsubMap, and_self]
                      | br c t ta e ea => simp only [IRTerm.substUses, hsub1, hsubMap]
                      | evmReturn ws => simp only [IRTerm.substUses, hsubMap]
                      | evmRevert r? =>
                        cases r? with
                        | none => simp only [IRTerm.substUses, Option.map_none]
                        | some r => simp only [IRTerm.substUses, Option.map_some, hsub1]
                      | evmStop => trivial
                      | unreach => trivial
                | cons _ _ => simp [hst] at h
              | nil => simp [hst] at h
            | _ => simp [hst] at h
          | _ => simp [hst] at h
        · cases h

    | algSimp bid idx rule =>
      cases hfind : f1.findBlock? bid with
      | none => simp [hfind] at h
      | some blk =>
        simp only [hfind] at h
        split at h
        · rename_i hidx
          cases halg : applyAlgRule? (blk.stmts.take idx) blk.stmts[idx] rule with
          | none => simp [halg] at h
          | some stmt' =>
            simp only [halg, Option.some.injEq] at h
            subst h
            have hblkid : blk.id = bid := findBlock_id_eq hfind
            refine ⟨rfl, updateBlock_congr f1 bid blk _ hfind hblkid rfl ?_⟩
            intro ρ w0
            have hsplit := list_split_at blk.stmts idx hidx
            have hEqStmts : evalStmts ρ w0 blk.stmts =
                evalStmts ρ w0 (blk.stmts.take idx ++ [stmt'] ++ blk.stmts.drop (idx + 1)) := by
              rw [congrArg (evalStmts ρ w0) hsplit]
              simp only [evalStmts_append, evalStmts_cons, evalStmts_nil]
              have ha := applyAlgRule_sound (blk.stmts.take idx) blk.stmts[idx] stmt' rule ρ w0 halg
              cases hpre : evalStmts ρ w0 (blk.stmts.take idx) with
              | mk ρ1 w1 =>
                simp only [hpre] at ha
                rw [ha]
            refine ⟨hEqStmts, ?_⟩
            cases blk.term <;> simp
        · cases h

    | dce bid idx =>
      cases hfind : f1.findBlock? bid with
      | none => simp [hfind] at h
      | some blk =>
        simp only [hfind] at h
        split at h
        · rename_i hidx
          cases hst : blk.stmts[idx] with
          | pureOp dst op args =>
            simp only [hst] at h
            split at h
            · rename_i hnu
              injection h with hf2; subst hf2
              have hnu' : regUsedInFunc dst f1 = false := by simpa using hnu
              refine ⟨rfl, fun w fuel => ?_⟩
              exact dce_sound f1 bid idx blk dst op args hfind hidx hst hnu'
                fuel f1.entry RegEnv.empty RegEnv.empty w (EqExcept.refl dst RegEnv.empty)
            · cases h
          | _ => simp [hst] at h
        · cases h

    | branchFold bid taken =>
      cases hfind : f1.findBlock? bid with
      | none => simp [hfind] at h
      | some blk =>
        simp only [hfind] at h
        cases htm : blk.term with
        | br cond t tArgs e eArgs =>
          simp only [htm] at h
          cases hc : lookupConstAtEnd blk.stmts cond with
          | none => simp [hc] at h
          | some c =>
            simp only [hc] at h
            split at h
            · rename_i htk
              injection h with hf2; subst hf2
              have hblkid : blk.id = bid := findBlock_id_eq hfind
              have htkEq : (c != 0) = taken := beq_iff_eq.mp htk
              refine ⟨rfl, updateBlock_congr f1 bid blk _ hfind hblkid rfl ?_⟩
              intro ρ w0
              refine ⟨rfl, ?_⟩
              have hcondVal := lookupConstAtEnd_sound blk.stmts cond ρ w0 c hc
              cases hst : evalStmts ρ w0 blk.stmts with
              | mk ρ' w' =>
                simp only [hst] at hcondVal
                dsimp only
                rw [htm]
                cases taken <;> simp [hcondVal, htkEq]
            · cases h
        | jmp _ _ => simp [htm] at h
        | evmReturn _ => simp [htm] at h
        | evmRevert _ => simp [htm] at h
        | evmStop => simp [htm] at h
        | unreach => simp [htm] at h

    | deadBlockElim bid =>
      dsimp only at h
      split at h
      · cases h
      · rename_i hneEntry
        split at h
        · cases h
        · rename_i hnoEdge
          split at h
          · injection h with hf2; subst hf2
            have hne' : f1.entry ≠ bid := by
              intro heq; apply hneEntry; simp [heq]
            have hno' : f1.blocks.any (fun b => b.id != bid && b.term.successors.contains bid) = false := by
              simpa using hnoEdge
            refine ⟨rfl, fun w fuel => ?_⟩
            exact deadBlockElim_sound f1 bid hno' fuel f1.entry RegEnv.empty w hne'
          · cases h

theorem validateOptTrace_sound (f1 f2 : IRFunc) (steps : List OptStep)
    (h : validateOptTrace f1 f2 steps = true) :
    ∀ w fuel, evalIRFunc f1 f1.entry RegEnv.empty w fuel =
              evalIRFunc f2 f2.entry RegEnv.empty w fuel := by
  induction steps generalizing f1 with
  | nil =>
    simp only [validateOptTrace, beq_iff_eq] at h
    subst h; intro _ _; rfl
  | cons s rest ih =>
    simp only [validateOptTrace] at h
    cases hstep : applyOptStep? f1 s with
    | none => simp [hstep] at h
    | some fMid =>
      simp only [hstep] at h
      have h1 := (applyOptStep_sound f1 fMid s hstep).2
      have h2 := ih fMid h
      intro w fuel
      rw [h1 w fuel, h2 w fuel]

theorem validateOptProgram_sound (raw opt : IRProg) (cert : OptProgramCert)
    (h : validateOptProgram raw opt cert = true) :
    ∀ w fuel, evalIRProg raw w fuel = evalIRProg opt w fuel := by
  unfold validateOptProgram at h
  unfold evalIRProg
  exact validateOptTrace_sound raw.entry opt.entry cert.steps h

end LeanEVM.Compiler
