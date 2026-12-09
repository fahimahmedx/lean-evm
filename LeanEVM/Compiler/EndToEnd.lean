/-
  LeanEVM.Compiler.EndToEnd — Whole-program refinement from `EvmIR` to raw bytecode.

  The earlier stages each establish a local fact. This file composes them into one
  statement about executing the emitted *bytes*:

    If Stage 3 (`validateProgramRefinement`) and Stage 5 (`validateLayout`) accept, then
    running the byte buffer on the bytecode machine (`EVM.run`, with real `JUMP` / `JUMPI`
    and consensus `JUMPDEST` analysis) from the initial state produces exactly the outcome
    `evalIRProg` assigns to the IR program: the same return or revert data, the same
    storage, transient storage and logs.

  See `bytecode_refines_ir`. The proof is a simulation by induction on IR fuel, one basic
  block per step: statements via `validateCompiledStmt_sound`, terminators here.
-/
import LeanEVM.EVM.Exec
import LeanEVM.Compiler.Layout
import LeanEVM.Compiler.RefinementProofs

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM
open LeanEVM.Compiler.Proofs

-- ============================================================================
-- 1. What it means for bytecode to produce an IR outcome
-- ============================================================================

/-- Machine a message call starts in: empty stack and memory, world taken from `w`. -/
def initMachine (w : IRWorld) : EvmMachine :=
  { storage := w.storage, transient := w.transient, logs := w.logs, env := w.env }

/-- The machine has halted with `h`, leaving world state `w`. -/
def HaltsWith (m : EvmMachine) (h : EvmHalt) (w : IRWorld) : Prop :=
  m.halted = some h ∧ m.storage = w.storage ∧ m.transient = w.transient ∧ m.logs = w.logs

/-- Executing `code` from `s` realises IR outcome `o`.

    - `returned` / `reverted`: the bytecode halts the same way with the same data and world.
    - `stuck` (only reachable through `unreach`): the bytecode halts exceptionally.
    - `outOfFuel`: the IR evaluator was not given enough fuel to decide, so nothing is claimed.

    `run` is deterministic and halted states are fixed points, so "some `n`" pins down the
    unique final state. -/
def OutcomeSim (o : IROutcome) (code : ByteArray) (s : ExecState) : Prop :=
  match o with
  | .outOfFuel => True
  | .returned data w' => ∃ n, HaltsWith (run code s n).m (.returned data) w'
  | .reverted data w' => ∃ n, HaltsWith (run code s n).m (.reverted data) w'
  | .stuck => ∃ n, (run code s n).m.halted = some .exceptional

/-- Bytecode `code` implements IR program `p` on every initial world. -/
def BytecodeRefinesIR (p : IRProg) (code : ByteArray) : Prop :=
  ∀ (w : IRWorld) (fuel : Nat),
    OutcomeSim (evalIRProg p w fuel) code { m := initMachine w, pc := 0 }

theorem OutcomeSim.of_run {o : IROutcome} {code : ByteArray} {s s' : ExecState} (k : Nat)
    (h : run code s k = s') (hs : OutcomeSim o code s') : OutcomeSim o code s := by
  cases o with
  | outOfFuel => trivial
  | returned data w' =>
    obtain ⟨n, hn⟩ := hs
    exact ⟨k + n, by rw [run_add, h]; exact hn⟩
  | reverted data w' =>
    obtain ⟨n, hn⟩ := hs
    exact ⟨k + n, by rw [run_add, h]; exact hn⟩
  | stuck =>
    obtain ⟨n, hn⟩ := hs
    exact ⟨k + n, by rw [run_add, h]; exact hn⟩

theorem OutcomeSim.of_step {o : IROutcome} {code : ByteArray} {s s' : ExecState}
    (h : step code s = s') (hs : OutcomeSim o code s') : OutcomeSim o code s :=
  OutcomeSim.of_run 1 (by simpa [run] using h) hs

-- ============================================================================
-- 2. Statements of a block
-- ============================================================================

theorem stmtDefFresh_spec (curStack : List VReg) (s : IRStmt)
    (h : stmtDefFresh curStack s = true) :
    ∀ d, s.defReg? = some d → d ∉ curStack := by
  intro d hd
  unfold stmtDefFresh at h
  rw [hd] at h
  simpa using h

theorem validateCompiledStmts_sound :
    ∀ (irStmts : List IRStmt) (cstmts : List CompiledStmt) (curStack endStk : List VReg)
      (ρ : RegEnv) (w : IRWorld) (m : EvmMachine),
      MachineMatches m curStack ρ w →
      validateCompiledStmts curStack irStmts cstmts = some endStk →
      MachineMatches (m.stepList (cstmts.flatMap (·.allInsns))) endStk
        (evalStmts ρ w irStmts).1 (evalStmts ρ w irStmts).2
  | [], [], curStack, endStk, ρ, w, m, hm, hv => by
    simp only [validateCompiledStmts, Option.some.injEq] at hv
    subst hv
    simpa [EvmMachine.stepList, evalStmts] using hm
  | s :: ss, cs :: css, curStack, endStk, ρ, w, m, hm, hv => by
    simp only [validateCompiledStmts] at hv
    split at hv
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have h1 := validateCompiledStmt_sound curStack s cs ρ w m hm
        (stmtDefFresh_spec _ _ hc.2) hc.1
      cases hE : evalStmt ρ w s with
      | mk ρ1 w1 =>
        simp only [hE] at h1
        have ih := validateCompiledStmts_sound ss css cs.stackAfter endStk ρ1 w1 _ h1 hv
        simpa [List.flatMap_cons, EvmMachine.stepList_append, evalStmts_cons, hE] using ih
    · cases hv
  | [], _ :: _, _, _, _, _, _, _, hv => by simp [validateCompiledStmts] at hv
  | _ :: _, [], _, _, _, _, _, _, hv => by simp [validateCompiledStmts] at hv

-- ============================================================================
-- 3. Jump arguments: parallel assignment of block parameters
-- ============================================================================

theorem zip_find?_none :
    ∀ (ps as : List VReg) (r : VReg), r ∉ ps → (ps.zip as).find? (·.1 == r) = none
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | p :: ps, a :: as, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne (Ne.symm h.1)]
    exact zip_find?_none ps as r h.2

/-- Binding distinct parameters to argument values (read in the *old* environment) looks up
    as: a parameter gets its argument's value, anything else is unchanged. -/
theorem setMany_jump (ρ : RegEnv) :
    ∀ (ps args : List VReg) (ρ0 : RegEnv) (r : VReg), ps.Nodup → ps.length = args.length →
      (RegEnv.setMany ρ0 ps (args.map ρ)) r =
        match (ps.zip args).find? (·.1 == r) with
        | some (_, a) => ρ a
        | none => ρ0 r
  | [], [], _, _, _, _ => rfl
  | p :: ps, a :: as, ρ0, r, hnd, hlen => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, RegEnv.setMany, List.zip_cons_cons, List.find?_cons]
    rw [setMany_jump ρ ps as (ρ0.set p (ρ a)) r hnd'.2 (by simpa using hlen)]
    by_cases hpr : p = r
    · subst hpr
      simp [zip_find?_none ps as p hnd'.1, RegEnv.set]
    · have hne : (p == r) = false := beq_false_of_ne hpr
      have hne' : (r == p) = false := beq_false_of_ne (Ne.symm hpr)
      simp only [hne]
      cases (ps.zip as).find? (·.1 == r) with
      | some x => rfl
      | none => simp [RegEnv.set, hne']
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

theorem jumpTargetStack?_sound (f : IRFunc) (plan : StackPlan) (target : BlockId)
    (args tStack : List VReg) (ρ : RegEnv)
    (h : jumpTargetStack? f plan target args = some tStack) :
    ∃ tblk, f.findBlock? target = some tblk ∧
      tStack.map ρ =
        (plan.getFrame target).map (RegEnv.setMany ρ tblk.params (args.map ρ)) := by
  unfold jumpTargetStack? at h
  cases hf : f.findBlock? target with
  | none => simp [hf] at h
  | some tblk =>
    simp only [hf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨tblk, rfl, ?_⟩
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp]
      rw [setMany_jump ρ tblk.params args ρ r hc.2 hc.1]
      cases (tblk.params.zip args).find? (·.1 == r) with
      | none => rfl
      | some x => obtain ⟨_, _⟩ := x; rfl
    · cases h

-- ============================================================================
-- 4. Pushing a label and jumping
-- ============================================================================

theorem labelPushOk_spec (c : LayoutCert) (pc : Nat) (h : labelPushOk c pc = true) :
    1 ≤ c.labelWidth ∧ c.labelWidth ≤ 32 ∧
    (UInt256.ofNat ((UInt256.ofNat pc).toNat % 2 ^ (8 * c.labelWidth))).toNat = pc := by
  simpa [labelPushOk, and_assoc] using h

theorem stepInsn_labelPush (c : LayoutCert) (pc : Nat) (m : EvmMachine) (hrun : m.halted = none)
    (hok : labelPushOk c pc = true) (hlen : m.stack.length < maxStackDepth) :
    ∃ v : UInt256, v.toNat = pc ∧
      m.stepInsn (labelPush c pc) = { m with stack := v :: m.stack } := by
  obtain ⟨h1, h2, h3⟩ := labelPushOk_spec c pc hok
  refine ⟨_, h3, ?_⟩
  simp [labelPush, EvmMachine.stepInsn, hrun, h1, h2, hlen]

theorem resolveTarget_spec (c : LayoutCert) (jds : List Nat) (id pc : Nat)
    (h : resolveTarget c jds id = some pc) :
    c.pcOf id = some pc ∧ jds.contains pc = true ∧ labelPushOk c pc = true := by
  unfold resolveTarget at h
  cases hp : c.pcOf id with
  | none => simp [hp] at h
  | some pc' =>
    simp only [hp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · cases h

/-- `shuffle; PUSH <tpc>; JUMP` laid out at `pc`: rearranges the stack into the target's
    frame and transfers control to `tpc`. -/
theorem run_jump_seq (code : ByteArray) (c : LayoutCert) (shuffle : List Insn) (pc tpc : Nat)
    (m : EvmMachine) (stk tStack : List VReg) (ρ : RegEnv)
    (hrun : m.halted = none) (hstk : m.stack = stk.map ρ)
    (hsym : symStepStackOps stk shuffle = some tStack)
    (hstraight : shuffle.all Insn.isStraight = true)
    (hmc : (matchCode code pc (shuffle ++ [labelPush c tpc, .jump])).isSome = true)
    (hjd : isJumpDest code tpc = true) (hpush : labelPushOk c tpc = true)
    (hlen : tStack.length < maxStackDepth) :
    run code { m := m, pc := pc } (shuffle.length + 2) =
      { m := { m with stack := tStack.map ρ }, pc := tpc } := by
  obtain ⟨endPc, hmc⟩ := Option.isSome_iff_exists.mp hmc
  obtain ⟨mid, h1, h2⟩ := matchCode_append code shuffle _ pc endPc hmc
  obtain ⟨p2, hd1, h3⟩ := matchCode_cons code mid endPc _ _ h2
  obtain ⟨p3, hd2, _⟩ := matchCode_cons code p2 endPc _ _ h3
  have hsl := symStepStackOps_sound stk tStack shuffle ρ m hrun hstk hsym
  have hstr : ∀ i ∈ shuffle, i.isStraight = true := List.all_eq_true.mp hstraight
  have hr1 : run code { m := m, pc := pc } shuffle.length =
      { m := { m with stack := tStack.map ρ }, pc := mid } := by
    rw [run_straight code shuffle pc mid m h1 hstr (by rw [hsl]; exact hrun), hsl]
  obtain ⟨v, hv, hpushStep⟩ :=
    stepInsn_labelPush c tpc { m with stack := tStack.map ρ } hrun hpush (by simpa using hlen)
  have hs1 : step code { m := { m with stack := tStack.map ρ }, pc := mid } =
      { m := { m with stack := v :: tStack.map ρ }, pc := p2 } := by
    rw [step_straight code _ _ p2 hrun hd1 rfl, hpushStep]
  have hs2 : step code { m := { m with stack := v :: tStack.map ρ }, pc := p2 } =
      { m := { m with stack := tStack.map ρ }, pc := tpc } := by
    rw [step_jump code _ p3 v (tStack.map ρ) hrun hd2 rfl (by rw [hv]; exact hjd), hv]
  rw [run_add, hr1]
  simp only [run, hs1, hs2]

-- ============================================================================
-- 5. Halting terminators
-- ============================================================================

theorem toNat_ofNat_small (n : Nat) (h : n ≤ 96) : (UInt256.ofNat n).toNat = n := by
  simp only [UInt256.ofNat, UInt256.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- `PUSH len; PUSH0; RETURN`: return `len` bytes of scratch memory. -/
theorem ret_tail_sound (m : EvmMachine) (len : Nat) (hrun : m.halted = none)
    (hlen : len ≤ 96) (hsp : m.stack.length + 2 < maxStackDepth) :
    let m' := m.stepList [Insn.pushWord (UInt256.ofNat len), .push0, .ret]
    m'.halted = some (.returned (Mem.readSlice m.mem 0 len)) ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧ m'.logs = m.logs := by
  have hsp1 : m.stack.length < maxStackDepth := by omega
  have hsp2 : m.stack.length + 1 < maxStackDepth := by omega
  simp only [EvmMachine.stepList_cons, EvmMachine.stepList_nil]
  rw [stepInsn_pushWord m (UInt256.ofNat len) hrun hsp1]
  simp [EvmMachine.stepInsn, hrun, hsp2, toNat_0, toNat_ofNat_small len hlen]

theorem emitReturnOpInsns_sound (words rest : List UInt256) (m : EvmMachine)
    (hrun : m.halted = none) (hstk : m.stack = words ++ rest) (hlen : words.length ≤ 3)
    (hspace : words.length + rest.length + 4 < maxStackDepth) :
    let m' := m.stepList (emitReturnOpInsns words.length)
    m'.halted = some (.returned (encodeWords words)) ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧ m'.logs = m.logs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ :=
    log_store_words_sound words rest m hrun hstk hlen hspace
  simp only [emitReturnOpInsns, EvmMachine.stepList_append]
  obtain ⟨g1, g2, g3, g4⟩ := ret_tail_sound _ (words.length * 32) h1 (by omega)
    (by rw [h2]; omega)
  -- `g*` and the goal mention two copies of the same `match`; they agree by unfolding.
  exact ⟨g1.trans (by rw [h3]), g2.trans h4, g3.trans h5, g4.trans h6⟩

/-- `PUSH0; MSTORE; PUSH1 32; PUSH0; REVERT`: revert with one word of data. -/
theorem emitRevertOpInsns_some_sound (r : VReg) (v : UInt256) (rest : List UInt256)
    (m : EvmMachine) (hrun : m.halted = none) (hstk : m.stack = v :: rest)
    (hspace : rest.length + 2 < maxStackDepth) :
    let m' := m.stepList (emitRevertOpInsns (some r))
    m'.halted = some (.reverted v.toBytes32) ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧ m'.logs = m.logs := by
  have hsp1 : rest.length + 1 < maxStackDepth := by omega
  have hsp0 : rest.length < maxStackDepth := by omega
  have h132 : 1 ≤ 1 ∧ 1 ≤ 32 := ⟨Nat.le_refl 1, by omega⟩
  simp only [emitRevertOpInsns, EvmMachine.stepList_cons, EvmMachine.stepList_nil,
             EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
             hstk, List.length_cons, hsp1, hsp0, h132, and_self,
             push32_toNat, toNat_0, mem_readSlice_mstore_1]

/-- `PUSH0; PUSH0; REVERT`: revert with no data. -/
theorem emitRevertOpInsns_none_sound (m : EvmMachine) (hrun : m.halted = none)
    (hspace : m.stack.length + 2 < maxStackDepth) :
    let m' := m.stepList (emitRevertOpInsns none)
    m'.halted = some (.reverted ByteArray.empty) ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧ m'.logs = m.logs := by
  have hsp1 : m.stack.length + 1 < maxStackDepth := by omega
  have hsp0 : m.stack.length < maxStackDepth := by omega
  simp [emitRevertOpInsns, EvmMachine.stepList, EvmMachine.stepInsn, hrun, hsp1, hsp0,
        toNat_0, mem_readSlice_zero]

-- ============================================================================
-- 6. Unpacking the validators
-- ============================================================================

theorem blockStart_pre (c : LayoutCert) (cf : CompiledFunc) (cb : CompiledBlock) (start : Nat)
    (pre : List Insn) (h : blockStart c cf cb = some (start, pre)) :
    pre = [] ∨ pre = [.jumpdest] := by
  unfold blockStart at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr h.2.symm
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl h.2.symm
    · cases h

theorem stepList_pre (m : EvmMachine) (pre : List Insn) (hrun : m.halted = none)
    (hpre : pre = [] ∨ pre = [.jumpdest]) : m.stepList pre = m := by
  rcases hpre with rfl | rfl
  · rfl
  · simp [EvmMachine.stepList, EvmMachine.stepInsn_jumpdest m hrun]

theorem validateCompiledBlock_spec (f : IRFunc) (plan : StackPlan) (cb : CompiledBlock)
    (h : validateCompiledBlock f plan cb = true) :
    ∃ blk endStk, f.findBlock? cb.id = some blk ∧ cb.frameIn = plan.getFrame cb.id ∧
      validateCompiledStmts cb.frameIn blk.stmts cb.stmts = some endStk ∧
      validateCompiledTerm f plan endStk blk.term cb.termCode = true := by
  unfold validateCompiledBlock at h
  cases hf : f.findBlock? cb.id with
  | none => simp [hf] at h
  | some blk =>
    simp only [hf] at h
    split at h
    · cases h
    · rename_i hfr
      cases hs : validateCompiledStmts cb.frameIn blk.stmts cb.stmts with
      | none => simp [hs] at h
      | some endStk =>
        simp only [hs, Bool.and_eq_true] at h
        exact ⟨blk, endStk, rfl, by simpa using hfr, hs, h.2⟩

theorem checkBlockLayout_spec (code : ByteArray) (c : LayoutCert) (jds : List Nat)
    (cf : CompiledFunc) (cb : CompiledBlock) (start : Nat) (pre : List Insn)
    (hs : blockStart c cf cb = some (start, pre))
    (h : checkBlockLayout code c jds cf cb = true) :
    (∀ i ∈ pre ++ cb.stmts.flatMap (·.allInsns), i.isStraight = true) ∧
    ∃ termPc, matchCode code start (pre ++ cb.stmts.flatMap (·.allInsns)) = some termPc ∧
      checkTermLayout code c jds termPc cb.termCode = true := by
  unfold checkBlockLayout at h
  simp only [hs, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases hm : matchCode code start (pre ++ cb.stmts.flatMap (·.allInsns)) with
  | none => simp [hm] at h2
  | some termPc => exact ⟨termPc, rfl, by simpa [hm] using h2⟩

-- ============================================================================
-- 7. Entering a jump target
-- ============================================================================

/-- Induction hypothesis of the simulation: every compiled block, entered at its start PC
    with its frame on the stack, realises the IR outcome with `fuel` steps of fuel. -/
def BlockSim (p : IRProg) (cf : CompiledFunc) (code : ByteArray) (c : LayoutCert)
    (fuel : Nat) : Prop :=
  ∀ (cb : CompiledBlock) (start : Nat) (pre : List Insn) (ρ : RegEnv) (w : IRWorld)
    (m : EvmMachine),
    cb ∈ cf.blocks → blockStart c cf cb = some (start, pre) →
    MachineMatches m cb.frameIn ρ w →
    OutcomeSim (evalIRFunc p.entry cb.id ρ w fuel) code { m := m, pc := start }

/-- Once control has landed on the label of `target` with the jump's outgoing stack, the
    rest of the execution is the target block's, under the parameter-bound environment. -/
theorem sim_enter_target (p : IRProg) (plan : StackPlan) (cf : CompiledFunc) (code : ByteArray)
    (c : LayoutCert) (fuel : Nat) (hR : ProgramRefines p plan cf)
    (IH : BlockSim p cf code c fuel)
    (target : BlockId) (args tStack curStack : List VReg) (ρ : RegEnv) (w : IRWorld)
    (m : EvmMachine) (tpc : Nat)
    (hjt : jumpTargetStack? p.entry plan target args = some tStack)
    (hpc : c.pcOf target = some tpc)
    (hM : MachineMatches m curStack ρ w) :
    OutcomeSim
      (match p.entry.findBlock? target with
       | none => IROutcome.stuck
       | some tblk =>
         evalIRFunc p.entry target (RegEnv.setMany ρ tblk.params (args.map ρ)) w fuel)
      code { m := { m with stack := tStack.map ρ }, pc := tpc } := by
  obtain ⟨tblk, hfind, hmap⟩ := jumpTargetStack?_sound p.entry plan target args tStack ρ hjt
  simp only [hfind]
  have hmem : tblk ∈ p.entry.blocks := List.mem_of_find?_eq_some hfind
  have hid : tblk.id = target := by
    have := List.find?_some hfind
    simpa using this
  obtain ⟨cbT, hcbT, hcid⟩ := hR.allIRBlocksCompiled tblk hmem
  have hcid' : cbT.id = target := hcid.trans hid
  obtain ⟨_, _, _, hframe, _, _⟩ :=
    validateCompiledBlock_spec p.entry plan cbT (hR.allBlocksValidated cbT hcbT)
  have hstart : blockStart c cf cbT = some (tpc, [.jumpdest]) := by
    unfold blockStart
    rw [hcid', hpc]
  have hMM : MachineMatches { m with stack := tStack.map ρ } cbT.frameIn
      (RegEnv.setMany ρ tblk.params (args.map ρ)) w :=
    { running := hM.running
      stackEq := by rw [hframe, hcid']; exact hmap
      storageEq := hM.storageEq
      transientEq := hM.transientEq
      logsEq := hM.logsEq
      envEq := hM.envEq }
  have := IH cbT tpc [.jumpdest] _ w _ hcbT hstart hMM
  rw [hcid'] at this
  exact this

-- ============================================================================
-- 8. One basic block, then the whole program
-- ============================================================================

theorem sim_blocks (p : IRProg) (plan : StackPlan) (cf : CompiledFunc) (code : ByteArray)
    (c : LayoutCert) (hR : ProgramRefines p plan cf) (hL : validateLayout cf code c = true) :
    ∀ fuel, BlockSim p cf code c fuel
  | 0 => by
    intro cb start pre ρ w m _ _ _
    simp [evalIRFunc, OutcomeSim]
  | fuel + 1 => by
    intro cb start pre ρ w m hcb hstart hM
    have IH := sim_blocks p plan cf code c hR hL fuel
    obtain ⟨blk, endStk, hfind, _, hstmts, hterm⟩ :=
      validateCompiledBlock_spec p.entry plan cb (hR.allBlocksValidated cb hcb)
    have hLb : checkBlockLayout code c (jumpDests code) cf cb = true := by
      unfold validateLayout at hL
      simp only [Bool.and_eq_true, List.all_eq_true] at hL
      exact hL.1 cb hcb
    obtain ⟨hstr, termPc, hmc, htl⟩ :=
      checkBlockLayout_spec code c _ cf cb start pre hstart hLb
    -- Statements: straight-line, so `run` is `stepList` and we land on the terminator.
    have hpre := blockStart_pre c cf cb start pre hstart
    have hS := validateCompiledStmts_sound blk.stmts cb.stmts cb.frameIn endStk ρ w m hM hstmts
    have hm1 : m.stepList (pre ++ cb.stmts.flatMap (·.allInsns)) =
        m.stepList (cb.stmts.flatMap (·.allInsns)) := by
      rw [EvmMachine.stepList_append, stepList_pre m pre hM.running hpre]
    have hrun1 := run_straight code _ start termPc m hmc hstr (by rw [hm1]; exact hS.running)
    rw [hm1] at hrun1
    apply OutcomeSim.of_run _ hrun1
    cases hE : evalStmts ρ w blk.stmts with
    | mk ρ' w' =>
    rw [hE] at hS
    simp only at hS
    simp only [evalIRFunc, hfind, hE]
    generalize m.stepList (cb.stmts.flatMap (·.allInsns)) = m1 at hS ⊢
    generalize blk.term = term at hterm ⊢
    generalize cb.termCode = ct at hterm htl
    cases term with
    | jmp target args =>
      cases ct with
      | jmp target' tStack shuffle =>
        simp only [validateCompiledTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
        obtain ⟨⟨⟨ht, hjt⟩, hsym⟩, hlen⟩ := hterm
        subst ht
        simp only [checkTermLayout] at htl
        cases hrt : resolveTarget c (jumpDests code) target with
        | none => simp [hrt] at htl
        | some tpc =>
          simp only [hrt, Bool.and_eq_true] at htl
          obtain ⟨hpc, hjd, hpok⟩ := resolveTarget_spec c _ target tpc hrt
          have hj := run_jump_seq code c shuffle termPc tpc m1 endStk tStack ρ'
            hS.running hS.stackEq hsym htl.1 htl.2 hjd hpok hlen
          apply OutcomeSim.of_run _ hj
          exact sim_enter_target p plan cf code c fuel hR IH target args tStack endStk ρ' w' m1
            tpc hjt hpc hS
      | _ => simp [validateCompiledTerm] at hterm
    | br cond t tArgs e eArgs =>
      cases ct with
      | br cond' condDup t' tStack tSh e' eStack eSh tramp =>
        simp only [validateCompiledTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ht⟩, he⟩, hjtT⟩, hjtE⟩, hdup⟩, hsymT⟩, hsymE⟩, hlen1⟩, hlenT⟩, hlenE⟩ :=
          hterm
        subst hc ht he
        simp only [checkTermLayout] at htl
        cases hrT : resolveTarget c (jumpDests code) t with
        | none => simp [hrT] at htl
        | some tpc =>
        cases hrE : resolveTarget c (jumpDests code) e with
        | none => simp [hrT, hrE] at htl
        | some epc =>
        cases hrTr : resolveTarget c (jumpDests code) tramp with
        | none => simp [hrT, hrE, hrTr] at htl
        | some trpc =>
        simp only [hrT, hrE, hrTr, Bool.and_eq_true] at htl
        obtain ⟨⟨⟨hsDup, hsT⟩, hsE⟩, hmcs⟩ := htl
        cases hm3 : matchCode code termPc [condDup, labelPush c trpc, .jumpi] with
        | none => simp [hm3] at hmcs
        | some p3 =>
        simp only [hm3, Bool.and_eq_true] at hmcs
        obtain ⟨hmcE, hmcT⟩ := hmcs
        obtain ⟨hpcT, hjdT, hpokT⟩ := resolveTarget_spec c _ t tpc hrT
        obtain ⟨hpcE, hjdE, hpokE⟩ := resolveTarget_spec c _ e epc hrE
        obtain ⟨_, hjdTr, hpokTr⟩ := resolveTarget_spec c _ tramp trpc hrTr
        -- condDup ; PUSH tramp ; JUMPI
        obtain ⟨q1, hd1, hr1⟩ := matchCode_cons code termPc p3 _ _ hm3
        obtain ⟨q2, hd2, hr2⟩ := matchCode_cons code q1 p3 _ _ hr1
        obtain ⟨q3, hd3, hr3⟩ := matchCode_cons code q2 p3 _ _ hr2
        simp only [matchCode, Option.some.injEq] at hr3
        subst hr3
        have hdupStep := symStepStackOp_sound endStk (cond :: endStk) condDup ρ' m1
          hS.running hS.stackEq hdup
        have hs1 : step code { m := m1, pc := termPc } =
            { m := { m1 with stack := (cond :: endStk).map ρ' }, pc := q1 } := by
          rw [step_straight code _ _ q1 hS.running hd1 hsDup, hdupStep]
        obtain ⟨v, hv, hpushStep⟩ := stepInsn_labelPush c trpc
          { m1 with stack := (cond :: endStk).map ρ' } hS.running hpokTr
          (by simpa using hlen1)
        have hs2 : step code { m := { m1 with stack := (cond :: endStk).map ρ' }, pc := q1 } =
            { m := { m1 with stack := v :: ρ' cond :: endStk.map ρ' }, pc := q2 } := by
          rw [step_straight code _ _ q2 hS.running hd2 rfl, hpushStep]
          rfl
        have hSame : ({ m1 with stack := endStk.map ρ' } : EvmMachine) = m1 := by
          rw [← hS.stackEq]
        apply OutcomeSim.of_step hs1
        apply OutcomeSim.of_step hs2
        by_cases hcond : (ρ' cond != 0) = true
        · -- taken: land on the trampoline, then shuffle and jump to the `then` block
          have hs3 : step code { m := { m1 with stack := v :: ρ' cond :: endStk.map ρ' }, pc := q2 } =
              { m := m1, pc := trpc } := by
            rw [step_jumpi_taken code _ q3 v (ρ' cond) (endStk.map ρ') hS.running hd3 rfl hcond
              (by rw [hv]; exact hjdTr), hv]
            exact congrArg (fun x => ({ m := x, pc := trpc } : ExecState)) hSame
          apply OutcomeSim.of_step hs3
          obtain ⟨endT, hmcT⟩ := Option.isSome_iff_exists.mp hmcT
          obtain ⟨q4, hd4, hr4⟩ := matchCode_cons code trpc endT _ _ hmcT
          have hs4 : step code { m := m1, pc := trpc } = { m := m1, pc := q4 } := by
            rw [step_straight code _ _ q4 hS.running hd4 rfl,
              EvmMachine.stepInsn_jumpdest m1 hS.running]
          apply OutcomeSim.of_step hs4
          have hj := run_jump_seq code c tSh q4 tpc m1 endStk tStack ρ'
            hS.running hS.stackEq hsymT hsT (by rw [hr4]; rfl) hjdT hpokT hlenT
          apply OutcomeSim.of_run _ hj
          simp only [hcond, ↓reduceIte]
          exact sim_enter_target p plan cf code c fuel hR IH t tArgs tStack endStk ρ' w' m1
            tpc hjtT hpcT hS
        · -- not taken: fall through, shuffle and jump to the `else` block
          have hcond' : (ρ' cond != 0) = false := by simpa using hcond
          have hs3 : step code { m := { m1 with stack := v :: ρ' cond :: endStk.map ρ' }, pc := q2 } =
              { m := m1, pc := q3 } := by
            rw [step_jumpi_fall code _ q3 v (ρ' cond) (endStk.map ρ') hS.running hd3 rfl hcond']
            exact congrArg (fun x => ({ m := x, pc := q3 } : ExecState)) hSame
          apply OutcomeSim.of_step hs3
          have hj := run_jump_seq code c eSh q3 epc m1 endStk eStack ρ'
            hS.running hS.stackEq hsymE hsE hmcE hjdE hpokE hlenE
          apply OutcomeSim.of_run _ hj
          simp only [hcond', Bool.false_eq_true, ↓reduceIte]
          exact sim_enter_target p plan cf code c fuel hR IH e eArgs eStack endStk ρ' w' m1
            epc hjtE hpcE hS
      | _ => simp [validateCompiledTerm] at hterm
    | evmReturn words =>
      cases ct with
      | evmReturn words' insns =>
        simp only [validateCompiledTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
        obtain ⟨⟨⟨⟨hw, hlen⟩, hspace⟩, hdrop⟩, hsym⟩ := hterm
        subst hw
        simp only [checkTermLayout, Bool.and_eq_true, List.all_eq_true] at htl
        obtain ⟨endPc, hmcI⟩ := Option.isSome_iff_exists.mp htl.2
        have hrm := run_straight_m code insns termPc endPc m1 hmcI htl.1
        have hsplit : insns = insns.take (insns.length - (emitReturnOpInsns words.length).length) ++
            emitReturnOpInsns words.length := by
          have h := (List.take_append_drop
            (insns.length - (emitReturnOpInsns words.length).length) insns).symm
          rw [hdrop] at h
          exact h
        have hpush := symStepStackOps_sound endStk (words ++ endStk) _ ρ' m1
          hS.running hS.stackEq hsym
        have hret := emitReturnOpInsns_sound (words.map ρ') (endStk.map ρ')
          { m1 with stack := (words ++ endStk).map ρ' } hS.running (by simp)
          (by simpa using hlen) (by simp only [List.length_map]; omega)
        simp only [List.length_map] at hret
        refine ⟨insns.length, ?_⟩
        rw [hrm, hsplit, EvmMachine.stepList_append, hpush]
        exact ⟨hret.1, hret.2.1.trans hS.storageEq, hret.2.2.1.trans hS.transientEq,
          hret.2.2.2.trans hS.logsEq⟩
      | _ => simp [validateCompiledTerm] at hterm
    | evmRevert code? =>
      cases code? with
      | some r =>
        cases ct with
        | evmRevert code?' insns =>
          cases code?' with
          | some r' =>
            simp only [validateCompiledTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              at hterm
            obtain ⟨⟨⟨hr, hspace⟩, hdrop⟩, hsym⟩ := hterm
            subst hr
            simp only [checkTermLayout, Bool.and_eq_true, List.all_eq_true] at htl
            obtain ⟨endPc, hmcI⟩ := Option.isSome_iff_exists.mp htl.2
            have hrm := run_straight_m code insns termPc endPc m1 hmcI htl.1
            have hsplit : insns =
                insns.take (insns.length - (emitRevertOpInsns (some r)).length) ++
                  emitRevertOpInsns (some r) := by
              have h := (List.take_append_drop
                (insns.length - (emitRevertOpInsns (some r)).length) insns).symm
              rw [hdrop] at h
              exact h
            have hpush := symStepStackOps_sound endStk (r :: endStk) _ ρ' m1
              hS.running hS.stackEq hsym
            have hrev := emitRevertOpInsns_some_sound r (ρ' r) (endStk.map ρ')
              { m1 with stack := (r :: endStk).map ρ' } hS.running rfl
              (by simp only [List.length_map]; omega)
            refine ⟨insns.length, ?_⟩
            rw [hrm, hsplit, EvmMachine.stepList_append, hpush]
            exact ⟨hrev.1, hrev.2.1.trans hS.storageEq, hrev.2.2.1.trans hS.transientEq,
              hrev.2.2.2.trans hS.logsEq⟩
          | none => simp [validateCompiledTerm] at hterm
        | _ => simp [validateCompiledTerm] at hterm
      | none =>
        cases ct with
        | evmRevert code?' insns =>
          cases code?' with
          | some r' => simp [validateCompiledTerm] at hterm
          | none =>
            simp only [validateCompiledTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              at hterm
            obtain ⟨hspace, hins⟩ := hterm
            subst hins
            simp only [checkTermLayout, Bool.and_eq_true, List.all_eq_true] at htl
            obtain ⟨endPc, hmcI⟩ := Option.isSome_iff_exists.mp htl.2
            have hrm := run_straight_m code _ termPc endPc m1 hmcI htl.1
            have hrev := emitRevertOpInsns_none_sound m1 hS.running
              (by rw [hS.stackEq, List.length_map]; omega)
            refine ⟨(emitRevertOpInsns none).length, ?_⟩
            rw [hrm]
            exact ⟨hrev.1, hrev.2.1.trans hS.storageEq, hrev.2.2.1.trans hS.transientEq,
              hrev.2.2.2.trans hS.logsEq⟩
        | _ => simp [validateCompiledTerm] at hterm
    | evmStop =>
      cases ct with
      | evmStop insns =>
        simp only [validateCompiledTerm, beq_iff_eq] at hterm
        subst hterm
        simp only [checkTermLayout, Bool.and_eq_true, List.all_eq_true] at htl
        obtain ⟨endPc, hmcI⟩ := Option.isSome_iff_exists.mp htl.2
        have hrm := run_straight_m code _ termPc endPc m1 hmcI htl.1
        refine ⟨1, ?_⟩
        rw [show (1 : Nat) = [Insn.stop].length from rfl, hrm]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [EvmMachine.stepList, EvmMachine.stepInsn, hS.running, hS.storageEq,
            hS.transientEq, hS.logsEq]
      | _ => simp [validateCompiledTerm] at hterm
    | unreach =>
      cases ct with
      | unreach insns =>
        simp only [validateCompiledTerm, beq_iff_eq] at hterm
        subst hterm
        simp only [checkTermLayout, Bool.and_eq_true, List.all_eq_true] at htl
        obtain ⟨endPc, hmcI⟩ := Option.isSome_iff_exists.mp htl.2
        have hrm := run_straight_m code _ termPc endPc m1 hmcI htl.1
        refine ⟨1, ?_⟩
        rw [show (1 : Nat) = [Insn.invalid].length from rfl, hrm]
        simp [EvmMachine.stepList, EvmMachine.stepInsn, hS.running, EvmMachine.fail]
      | _ => simp [validateCompiledTerm] at hterm

/--
  **IR → bytecode refinement.** If the Stage 3 refinement validator accepts the compiled
  function and the Stage 5 layout validator accepts the byte buffer, then executing those
  bytes from the initial state realises the IR program's outcome on every world.
-/
theorem bytecode_refines_ir (p : IRProg) (plan : StackPlan) (cf : CompiledFunc)
    (code : ByteArray) (c : LayoutCert)
    (hR : ProgramRefines p plan cf) (hL : validateLayout cf code c = true) :
    BytecodeRefinesIR p code := by
  intro w fuel
  have hL' := hL
  unfold validateLayout at hL'
  simp only [Bool.and_eq_true] at hL'
  cases hfe : cf.blocks.find? (·.id == cf.entry) with
  | none => simp [hfe] at hL'
  | some eb =>
    cases hbs : blockStart c cf eb with
    | none => simp [hfe, hbs] at hL'
    | some sp =>
      obtain ⟨start, pre⟩ := sp
      have hstart0 : start = 0 := by simpa [hfe, hbs] using hL'.2
      subst hstart0
      have hmem : eb ∈ cf.blocks := List.mem_of_find?_eq_some hfe
      have hid : eb.id = p.entry.entry := by
        have := List.find?_some hfe
        simp only [beq_iff_eq] at this
        exact this.trans hR.entryMatch.1
      obtain ⟨_, _, _, hframe, _, _⟩ :=
        validateCompiledBlock_spec p.entry plan eb (hR.allBlocksValidated eb hmem)
      have hMM : MachineMatches (initMachine w) eb.frameIn RegEnv.empty w :=
        { running := rfl
          stackEq := by rw [hframe, hid, hR.entryMatch.2]; rfl
          storageEq := rfl
          transientEq := rfl
          logsEq := rfl
          envEq := rfl }
      have := sim_blocks p plan cf code c hR hL fuel eb 0 pre RegEnv.empty w (initMachine w)
        hmem hbs hMM
      rw [hid] at this
      exact this

end LeanEVM.Compiler
