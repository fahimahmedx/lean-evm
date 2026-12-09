/-
  LeanEVM.Compiler.SourceRefinement — Connecting the contract *source* to the IR, and
  through it to the emitted bytes.

  The LCNF → IR lowering runs in `MetaM` over Lean's compiler IR, which has no formal
  semantics, so it is not proved correct in general. Instead its output is checked per
  contract: `IRRefinesSource entry p` says the IR program `p` computes exactly what the
  Lean function `entry` computes, on every state. It is proved by symbolically executing
  `p` (see the `ir_sem` simp set and `Examples/Counter/Certified.lean`).

  With that in hand, `bytecode_refines_source` gives a statement with no compiler stage
  left in the trusted base: running the bytes does what the Lean source says.
-/
import Lean
import LeanEVM.Compiler.EndToEnd
import LeanEVM.Attr

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM

/-- The IR-level world a source-level state corresponds to. -/
def worldOf (st : EvmState) : IRWorld :=
  { storage := st.storage, transient := st.transient, logs := st.logs, env := st.env }

/-- The observable outcome of a source-level call. Falling off the end of the entrypoint
    without halting is `STOP`. -/
def stepOutcome : EvmStep Unit → IROutcome
  | .ok _ st => .returned ByteArray.empty (worldOf st)
  | .ret data st => .returned data (worldOf st)
  | .revert data st => .reverted data (worldOf st)

/-- IR program `p` computes what the source entrypoint computes, on every state. -/
def IRRefinesSource (entry : EvmM Unit) (p : IRProg) : Prop :=
  ∀ st : EvmState, ∃ fuel, evalIRProg p (worldOf st) fuel = stepOutcome (entry st)

/-- Executing `code` on a message call does what the source entrypoint says: the same
    return or revert data, and the same storage, transient storage and logs. -/
def BytecodeRefinesSource (entry : EvmM Unit) (code : ByteArray) : Prop :=
  ∀ st : EvmState,
    OutcomeSim (stepOutcome (entry st)) code { m := initMachine (worldOf st), pc := 0 }

theorem bytecode_refines_source {entry : EvmM Unit} {p : IRProg} {code : ByteArray}
    (h1 : IRRefinesSource entry p) (h2 : BytecodeRefinesIR p code) :
    BytecodeRefinesSource entry code := by
  intro st
  obtain ⟨fuel, hf⟩ := h1 st
  rw [← hf]
  exact h2 (worldOf st) fuel

/-- The final machine state of running `code` on the call described by `st`. -/
def callResult (code : ByteArray) (st : EvmState) (n : Nat) : EvmMachine :=
  (run code { m := initMachine (worldOf st), pc := 0 } n).m

/-- Every call halts (in the gas-free model). -/
theorem BytecodeRefinesSource.halts {entry : EvmM Unit} {code : ByteArray}
    (h : BytecodeRefinesSource entry code) (st : EvmState) :
    ∃ n, (callResult code st n).halted.isSome = true := by
  have := h st
  cases hE : entry st with
  | ok u st' =>
    rw [hE] at this
    obtain ⟨n, hn, _⟩ := this
    exact ⟨n, by simp [callResult, hn]⟩
  | ret data st' =>
    rw [hE] at this
    obtain ⟨n, hn, _⟩ := this
    exact ⟨n, by simp [callResult, hn]⟩
  | revert data st' =>
    rw [hE] at this
    obtain ⟨n, hn, _⟩ := this
    exact ⟨n, by simp [callResult, hn]⟩

/-- **Transport.** At any step count where the bytecode has halted, it has halted exactly
    the way the source says, leaving exactly the world the source says. Together with
    `halts` this is total correctness of the bytes against the Lean source, up to gas. -/
theorem BytecodeRefinesSource.halted_eq {entry : EvmM Unit} {code : ByteArray}
    (h : BytecodeRefinesSource entry code) (st : EvmState) (n : Nat)
    (hh : (callResult code st n).halted.isSome = true) :
    match entry st with
    | .ok _ st' => HaltsWith (callResult code st n) (.returned ByteArray.empty) (worldOf st')
    | .ret data st' => HaltsWith (callResult code st n) (.returned data) (worldOf st')
    | .revert data st' => HaltsWith (callResult code st n) (.reverted data) (worldOf st') := by
  have := h st
  have key : ∀ n0, (run code { m := initMachine (worldOf st), pc := 0 } n0).m.halted.isSome = true →
      callResult code st n = (run code { m := initMachine (worldOf st), pc := 0 } n0).m := by
    intro n0 h0
    unfold callResult
    rw [run_halted_unique code _ n n0 hh h0]
  cases hE : entry st with
  | ok u st' =>
    rw [hE] at this
    obtain ⟨n0, hn0⟩ := this
    rw [key n0 (by simp [hn0.1])]
    exact hn0
  | ret data st' =>
    rw [hE] at this
    obtain ⟨n0, hn0⟩ := this
    rw [key n0 (by simp [hn0.1])]
    exact hn0
  | revert data st' =>
    rw [hE] at this
    obtain ⟨n0, hn0⟩ := this
    rw [key n0 (by simp [hn0.1])]
    exact hn0

-- ============================================================================
-- Symbolic execution of a reified IR program: the `ir_sem` simp set
-- ============================================================================

/-- Enter block `target`, binding its parameters to `args` read in `ρ`. -/
def enterBlock (f : IRFunc) (fuel : Nat) (ρ : RegEnv) (w : IRWorld) (target : BlockId)
    (args : List VReg) : IROutcome :=
  match f.findBlock? target with
  | none => .stuck
  | some tblk => evalIRFunc f target (RegEnv.setMany ρ tblk.params (args.map ρ)) w fuel

/-- Meaning of a terminator, with the branch condition as the outermost `if` so that
    symbolic execution can continue down both arms. -/
def evalTerm (f : IRFunc) (fuel : Nat) (ρ : RegEnv) (w : IRWorld) : IRTerm → IROutcome
  | .jmp t args => enterBlock f fuel ρ w t args
  | .br c t tArgs e eArgs =>
    if ρ c != 0 then enterBlock f fuel ρ w t tArgs else enterBlock f fuel ρ w e eArgs
  | .evmReturn words => .returned (encodeWords (words.map ρ)) w
  | .evmRevert (some r) => .reverted (ρ r).toBytes32 w
  | .evmRevert none => .reverted ByteArray.empty w
  | .evmStop => .returned ByteArray.empty w
  | .unreach => .stuck

/-- One block of IR execution, as a rewrite rule. -/
theorem evalIRFunc_step (f : IRFunc) (bid : BlockId) (ρ : RegEnv) (w : IRWorld) (fuel : Nat) :
    evalIRFunc f bid ρ w (fuel + 1) =
      match f.findBlock? bid with
      | none => .stuck
      | some blk =>
        evalTerm f fuel (evalStmts ρ w blk.stmts).1 (evalStmts ρ w blk.stmts).2 blk.term := by
  simp only [evalIRFunc]
  cases f.findBlock? bid with
  | none => rfl
  | some blk =>
    simp only
    cases blk.term with
    | br c t tArgs e eArgs =>
      -- both sides are the same `match` up to unfolding its auxiliary matcher
      by_cases hc : ((evalStmts ρ w blk.stmts).1 c != 0) = true <;>
        (simp [evalTerm, enterBlock, hc]; rfl)
    | evmRevert code? => cases code? <;> rfl
    | _ => rfl

theorem RegEnv.set_apply (ρ : RegEnv) (r : VReg) (v : UInt256) (k : VReg) :
    (ρ.set r v) k = if k == r then v else ρ k := rfl

theorem RegEnv.empty_apply (k : VReg) : RegEnv.empty k = 0 := rfl

-- Words that encode booleans, as the lowering produces them.

theorem ofBool_bne_zero (b : Bool) : (UInt256.ofBool b != 0) = b := by
  cases b <;> decide

theorem isZero_ofBool (b : Bool) : UInt256.isZero (UInt256.ofBool b) = !b := by
  cases b <;> decide

theorem ge_eq_not_lt (a b : UInt256) : UInt256.ge a b = !UInt256.lt a b := by
  simp only [UInt256.ge, UInt256.lt]
  by_cases h : a.val < b.val
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]

theorem le_eq_not_gt (a b : UInt256) : UInt256.le a b = !UInt256.gt a b := by
  simp only [UInt256.le, UInt256.gt]
  by_cases h : b.val < a.val
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]

theorem encodeWords_nil : encodeWords [] = ByteArray.empty := rfl

theorem encodeWords_one (a : UInt256) : encodeWords [a] = a.toBytes32 := by
  simp [encodeWords]

theorem encodeWords_two (a b : UInt256) : encodeWords [a, b] = a.toBytes32 ++ b.toBytes32 := by
  simp [encodeWords]

theorem encodeWords_three (a b c : UInt256) :
    encodeWords [a, b, c] = a.toBytes32 ++ b.toBytes32 ++ c.toBytes32 := by
  simp [encodeWords, ByteArray.append_assoc]

theorem stepOutcome_ok (u : Unit) (st : EvmState) :
    stepOutcome (.ok u st) = .returned ByteArray.empty (worldOf st) := rfl

theorem stepOutcome_ret (data : ByteArray) (st : EvmState) :
    stepOutcome (.ret data st) = .returned data (worldOf st) := rfl

theorem stepOutcome_revert (data : ByteArray) (st : EvmState) :
    stepOutcome (.revert data st) = .reverted data (worldOf st) := rfl

theorem stepOutcome_ite (c : Prop) [Decidable c] (a b : EvmStep Unit) :
    stepOutcome (if c then a else b) = if c then stepOutcome a else stepOutcome b := by
  split <;> rfl

attribute [ir_sem] evalIRProg evalIRFunc_step enterBlock evalTerm evalStmts evalStmt PureOp.eval
  List.map RegEnv.set_apply RegEnv.empty_apply RegEnv.setMany
  ofBool_bne_zero isZero_ofBool ge_eq_not_lt le_eq_not_gt
  encodeWords_nil encodeWords_one encodeWords_two encodeWords_three
  stepOutcome_ok stepOutcome_ret stepOutcome_revert stepOutcome_ite worldOf

attribute [ir_sem] Proofs.uint256_mul_zero Proofs.uint256_add_zero Proofs.uint256_zero_add

-- Constants. The optimizer folds constant arithmetic and comparisons that the source still
-- spells out (`4 + 32 * 1` for an argument offset, a selector compared with a selector), so
-- both sides are brought to numerals. Each reduction is justified by `decide`, checked by
-- the kernel.

open Lean Meta in
/-- Decide `UInt256.eq` on two numerals. -/
simproc reduceUInt256Eq (UInt256.eq _ _) := fun e => do
  let_expr UInt256.eq a b := e | return .continue
  let some n := a.nat? | return .continue
  let some m := b.nat? | return .continue
  let rhs := toExpr ((n % 2 ^ 256) == (m % 2 ^ 256))
  let prf ← mkDecideProof (← mkEq e rhs)
  return .done { expr := rhs, proof? := some prf }

open Lean Meta in
/-- Evaluate `UInt256.add`, `UInt256.sub` and `UInt256.mul` on two numerals. -/
simproc reduceUInt256Arith (_) := fun e => do
  let (a, b, op) ← match_expr e with
    | UInt256.add a b => pure (a, b, fun (x y : Nat) => (x + y) % 2 ^ 256)
    | UInt256.sub a b => pure (a, b, fun (x y : Nat) => (x + (2 ^ 256 - y % 2 ^ 256)) % 2 ^ 256)
    | UInt256.mul a b => pure (a, b, fun (x y : Nat) => (x * y) % 2 ^ 256)
    | _ => return .continue
  let some n := a.nat? | return .continue
  let some m := b.nat? | return .continue
  let rhs ← mkNumeral (mkConst ``UInt256) (op n m)
  let prf ← mkDecideProof (← mkEq e rhs)
  return .done { expr := rhs, proof? := some prf }

open Lean Meta in
/-- Decide `UInt256.lt`, `gt`, `le`, `ge` and `isZero` on numerals. -/
simproc reduceUInt256Cmp (_) := fun e => do
  let r ← match_expr e with
    | UInt256.lt a b =>
      pure (a.nat?.bind fun n => b.nat?.map fun m => decide (n % 2 ^ 256 < m % 2 ^ 256))
    | UInt256.gt a b =>
      pure (a.nat?.bind fun n => b.nat?.map fun m => decide (m % 2 ^ 256 < n % 2 ^ 256))
    | UInt256.le a b =>
      pure (a.nat?.bind fun n => b.nat?.map fun m => decide (n % 2 ^ 256 ≤ m % 2 ^ 256))
    | UInt256.ge a b =>
      pure (a.nat?.bind fun n => b.nat?.map fun m => decide (m % 2 ^ 256 ≤ n % 2 ^ 256))
    | UInt256.isZero a => pure (a.nat?.map fun n => decide (n % 2 ^ 256 = 0))
    | _ => return .continue
  let some b := r | return .continue
  let rhs := toExpr b
  let prf ← mkDecideProof (← mkEq e rhs)
  return .done { expr := rhs, proof? := some prf }

theorem one_bne_zero : ((1 : UInt256) != 0) = true := by decide

theorem zero_bne_zero : ((0 : UInt256) != 0) = false := by decide

/-- The lowering branches on a condition where the source branches on its negation. Both
    are brought to the un-negated form. -/
theorem ite_not_eq_true {α : Sort _} (b : Bool) (x y : α) :
    (if (!b) = true then x else y) = if b = true then y else x := by
  cases b <;> rfl

theorem UInt256.eq_false_of_ne {a b : UInt256} (h : a ≠ b) : UInt256.eq a b = false := by
  cases a; cases b
  simp only [UInt256.eq, beq_eq_false_iff_ne, ne_eq]
  intro hv
  exact h (by rw [hv])

attribute [ir_sem] one_bne_zero zero_bne_zero ite_not_eq_true

/-- Prove `evalIRProg N.ir (worldOf st) fuel = stepOutcome (entry st)` for a loop-free
    contract: symbolically execute the reified IR (`ir_sem`, `ir_blocks`) and the source
    (`src_sem` plus the contract's own definitions, passed as arguments) to the same tree of
    `if`s. Any difference between what the lowering produced and what the source says is
    left as the goal.

    A contract with a loop needs a summary of that loop first, passed in as a rewrite rule
    for its header block; see `Examples/Amm/Certified.lean`.

    Every rewrite is recorded as an explicit proof step (`implicitDefEqProofs := false`).
    Left implicit, the kernel has to rediscover thousands of unfoldings by definitional
    unfolding on its own, which does not finish on a contract the size of an ERC-20. -/
macro "ir_symex" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 4000000, implicitDefEqProofs := false, dsimp := false }) only
      [ir_sem, ir_blocks, src_sem, $defs,*, reduceUInt256Eq, reduceUInt256Arith, reduceUInt256Cmp,
       Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])

end LeanEVM.Compiler
