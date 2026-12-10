/-
  Examples.Counter.Certified — The Counter contract, verified down to its deployed bytes.

  `Examples/Counter.lean` proves properties of Lean functions. This file connects them to
  the bytecode that actually runs:

  1. `certified_contract` compiles the entrypoint and reifies the result. The kernel
     re-checks the code-generation and layout validators on the concrete artifacts, giving
     `Certified.bytecode_refines_ir`.
  2. `ir_refines_source` proves the compiled IR computes exactly what `entrypoint` computes,
     by symbolic execution. This is the step the general compiler theorem cannot provide,
     because the LCNF → IR lowering is not verified.
  3. `bytecode_refines_source` composes the two: running `Certified.runtime` does what the
     Lean source says, for every state and every calldata.

  The theorems at the end are then statements about executing `Certified.runtime`, the same
  bytes `lean-evm build --certify` writes to disk (`scripts/build-and-test.sh` checks that).
-/
import Examples.Counter
import LeanEVM.Compiler.Reify
import LeanEVM.Compiler.SourceRefinement
import LeanEVM.Verify

namespace Examples.Counter

open LeanEVM LeanEVM.Compiler LeanEVM.EVM LeanEVM.Runtime LeanEVM.ABI LeanEVM.Math
open LeanEVM.Verify

certified_contract Certified := Examples.Counter.entrypoint

-- The selectors and event topics, each evaluated by the kernel (Keccak-256 included).
-- One theorem per constant: the kernel keeps every intermediate term of a declaration
-- alive until it is done, so hashing them all in one declaration needs over 20 GB.
theorem selGet_val : selGet = 0x6d4ce63c := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selIncrement_val : selIncrement = 0xd09de08a := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selDecrement_val : selDecrement = 0x2baeceb7 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selAdd_val : selAdd = 0x1003e2d2 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selSet_val : selSet = 0x60fe47b1 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selReset_val : selReset = 0xd826f88f := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicCountChanged_val :
    topicCountChanged = 0x0ef4482aceb854636f33f9cd319f9e1cd6fe3aa2e60523f3583c287b89382445 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- All of the above, in the order the proofs below destructure them. -/
theorem const_vals :
    selGet = 0x6d4ce63c ∧
    selIncrement = 0xd09de08a ∧
    selDecrement = 0x2baeceb7 ∧
    selAdd = 0x1003e2d2 ∧
    selSet = 0x60fe47b1 ∧
    selReset = 0xd826f88f ∧
    topicCountChanged = 0x0ef4482aceb854636f33f9cd319f9e1cd6fe3aa2e60523f3583c287b89382445 :=
  ⟨selGet_val, selIncrement_val, selDecrement_val, selAdd_val, selSet_val, selReset_val,
   topicCountChanged_val⟩

/-- The 4-byte selector of the call, in the form symbolic execution leaves it. -/
local macro "selOf(" st:term ")" : term =>
  `(UInt256.shr 224 (UInt256.readWordAt (EvmState.env $st).calldata (UInt256.toNat 0)))

/-- Symbolically execute the compiled IR and the source `entrypoint`, given what is known
    about the selector. -/
local macro "counter_symex" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := const_vals
    ir_symex [entrypoint, doGet, doIncrement, doDecrement, doAdd, doSet, doReset, slotCount,
      h1, h2, h3, h4, h5, h6, h7, errOverflow, errUnderflow, $hs,*]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The compiled IR computes exactly what the Lean `entrypoint` computes.

    One case per selector: executing every function at once makes the recorded proof large
    enough to exhaust memory when the kernel checks it. -/
theorem ir_refines_source : IRRefinesSource entrypoint Certified.ir := by
  intro st
  refine ⟨64, ?_⟩
  by_cases c1 : selOf(st) = 0x6d4ce63c  -- get
  · counter_symex [c1]
  by_cases c2 : selOf(st) = 0xd09de08a  -- increment
  · counter_symex [c2]
  by_cases c3 : selOf(st) = 0x2baeceb7  -- decrement
  · counter_symex [c3]
  by_cases c4 : selOf(st) = 0x1003e2d2  -- add
  · counter_symex [c4]
  by_cases c5 : selOf(st) = 0x60fe47b1  -- set
  · counter_symex [c5]
  by_cases c6 : selOf(st) = 0xd826f88f  -- reset
  · counter_symex [c6]
  -- no selector matches
  have d1 := UInt256.eq_false_of_ne c1
  have d2 := UInt256.eq_false_of_ne c2
  have d3 := UInt256.eq_false_of_ne c3
  have d4 := UInt256.eq_false_of_ne c4
  have d5 := UInt256.eq_false_of_ne c5
  have d6 := UInt256.eq_false_of_ne c6
  counter_symex [d1, d2, d3, d4, d5, d6]

/-- **End to end.** Executing the Counter's runtime bytecode on any call does what the Lean
    source `entrypoint` says: same return or revert data, same storage, same logs. -/
theorem bytecode_refines_source : BytecodeRefinesSource entrypoint Certified.runtime :=
  Compiler.bytecode_refines_source ir_refines_source Certified.bytecode_refines_ir

-- ============================================================================
-- Source-level specifications of whole calls (through the dispatcher)
-- ============================================================================

theorem add_one_ge (c : UInt256) (hlt : c.toNat + 1 < 2 ^ 256) :
    UInt256.ge (UInt256.add c 1) c = true := by
  have h1 : (1 : UInt256).val.toNat = 1 := by decide
  simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.le_def, BitVec.toNat_add,
             h1, decide_eq_true_eq] at hlt ⊢
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- `get()`: returns the count and changes nothing. -/
theorem entrypoint_get (st : EvmState) (hsel : CallsSelector st selGet)
    (hval : st.env.callvalue = 0) :
    entrypoint st = .ret (st.storage slotCount).toBytes32 st := by
  obtain ⟨hsz, hs⟩ := hsel
  have hz : UInt256.isZero (0 : UInt256) = true := by decide
  simp only [src_sem, entrypoint, doGet, hsz, hs, hval, hz, Proofs.uint256_eq_self, ↓reduceIte]

/-- `increment()`: stores and returns `count + 1` and logs it, when that does not overflow. -/
theorem entrypoint_increment (st : EvmState) (hsel : CallsSelector st selIncrement)
    (hval : st.env.callvalue = 0) (hno : (st.storage slotCount).toNat + 1 < 2 ^ 256) :
    entrypoint st = .ret (UInt256.add (st.storage slotCount) 1).toBytes32
      ((st.writeStorage slotCount (UInt256.add (st.storage slotCount) 1)).emitLog
        [topicCountChanged] (UInt256.add (st.storage slotCount) 1).toBytes32) := by
  obtain ⟨hsz, hs⟩ := hsel
  obtain ⟨h1, h2, _⟩ := const_vals
  have hge := add_one_ge _ hno
  have hne : UInt256.eq selIncrement selGet = false := by rw [h1, h2]; decide
  have hz : UInt256.isZero (0 : UInt256) = true := by decide
  simp only [src_sem, entrypoint, doIncrement, hsz, hs, hne, hval, hz, hge,
    Proofs.uint256_eq_self, errOverflow, Bool.false_eq_true, ↓reduceIte]

/-- `decrement()` on a zero counter reverts with the underflow code and changes nothing. -/
theorem entrypoint_decrement_zero (st : EvmState) (hsel : CallsSelector st selDecrement)
    (hval : st.env.callvalue = 0) (hzero : st.storage slotCount = 0) :
    entrypoint st = .revert errUnderflow.toBytes32 st := by
  obtain ⟨hsz, hs⟩ := hsel
  obtain ⟨h1, h2, h3, _⟩ := const_vals
  have hne1 : UInt256.eq selDecrement selGet = false := by rw [h1, h3]; decide
  have hne2 : UInt256.eq selDecrement selIncrement = false := by rw [h2, h3]; decide
  have hz : UInt256.isZero (0 : UInt256) = true := by decide
  have hge : UInt256.ge 0 1 = false := by decide
  simp only [src_sem, entrypoint, doDecrement, hsz, hs, hne1, hne2, hval, hz, hzero, hge,
    Proofs.uint256_eq_self, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 2000000 in
/-- Frame: whatever the calldata, a successful call writes no storage slot but `slotCount`. -/
theorem entrypoint_frame (st : EvmState) (data : ByteArray) (w' : IRWorld)
    (h : stepOutcome (entrypoint st) = .returned data w') :
    ∀ k, k ≠ slotCount → w'.storage k = st.storage k := by
  simp only [src_sem, ir_sem, entrypoint, doGet, doIncrement, doDecrement, doAdd, doSet, doReset] at h
  intro k hk
  repeat' split at h
  all_goals first
    | (simp only [IROutcome.returned.injEq] at h
       obtain ⟨_, rfl⟩ := h
       simp [hk])
    | simp at h

-- ============================================================================
-- The same statements, about executing the deployed bytes
--
-- `callResult Certified.runtime st n` is the machine after `n` steps of running the
-- runtime bytecode on the call described by `st`. Each theorem holds at every step count
-- at which that machine has halted; `onchain_halts` says there is one.
-- ============================================================================

/-- Every call to the deployed Counter halts (in the gas-free model). -/
theorem onchain_halts (st : EvmState) :
    ∃ n, (callResult Certified.runtime st n).halted.isSome = true :=
  bytecode_refines_source.halts st

/-- `get()` on the deployed bytes returns the count and leaves storage and logs untouched. -/
theorem onchain_get (st : EvmState) (hsel : CallsSelector st selGet)
    (hval : st.env.callvalue = 0) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted =
        some (.returned (st.storage slotCount).toBytes32) ∧
    (callResult Certified.runtime st n).storage = st.storage ∧
    (callResult Certified.runtime st n).logs = st.logs := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_get st hsel hval] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- `increment()` on the deployed bytes returns `count + 1`, stores it in `slotCount`, and
    writes no other slot. -/
theorem onchain_increment (st : EvmState) (hsel : CallsSelector st selIncrement)
    (hval : st.env.callvalue = 0) (hno : (st.storage slotCount).toNat + 1 < 2 ^ 256) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted =
        some (.returned (UInt256.add (st.storage slotCount) 1).toBytes32) ∧
    (callResult Certified.runtime st n).storage slotCount = UInt256.add (st.storage slotCount) 1 ∧
    ∀ k, k ≠ slotCount → (callResult Certified.runtime st n).storage k = st.storage k := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_increment st hsel hval hno] at h
  obtain ⟨h1, h2, _, _⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog]
  · intro k hk
    rw [h2]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog, hk]

/-- `decrement()` on a zero counter reverts on the deployed bytes with the underflow code. -/
theorem onchain_decrement_zero (st : EvmState) (hsel : CallsSelector st selDecrement)
    (hval : st.env.callvalue = 0) (hzero : st.storage slotCount = 0) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted = some (.reverted errUnderflow.toBytes32) := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_decrement_zero st hsel hval hzero] at h
  exact h.1

/-- Whatever the calldata, caller or value, a call to the deployed Counter that returns
    has written no storage slot other than `slotCount`. -/
theorem onchain_frame (st : EvmState) (n : Nat) (data : ByteArray)
    (hh : (callResult Certified.runtime st n).halted = some (.returned data)) :
    ∀ k, k ≠ slotCount → (callResult Certified.runtime st n).storage k = st.storage k := by
  have h := bytecode_refines_source.halted_eq st n (by simp [hh])
  intro k hk
  cases hE : entrypoint st with
  | ok u st' =>
    rw [hE] at h
    rw [h.2.1]
    exact entrypoint_frame st ByteArray.empty (worldOf st') (by rw [hE]; rfl) k hk
  | ret d st' =>
    rw [hE] at h
    rw [h.2.1]
    exact entrypoint_frame st d (worldOf st') (by rw [hE]; rfl) k hk
  | revert d st' =>
    rw [hE] at h
    rw [h.1] at hh
    cases hh

end Examples.Counter
