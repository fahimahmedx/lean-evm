/-
  Examples.Counter — Verified Solidity-ABI compatible Counter contract in pure Lean 4.

  Storage layout:
    slot 0 : count (uint256)

  ABI Methods:
    get()                 -> uint256
    increment()           -> uint256
    decrement()           -> uint256
    add(uint256 delta)    -> uint256
    set(uint256 val)
    reset()
-/
import LeanEVM

namespace Examples.Counter

open LeanEVM
open LeanEVM.Runtime
open LeanEVM.ABI
open LeanEVM.Math

-- Storage slot
def slotCount : UInt256 := 0

-- Solidity 4-byte selectors (computed at compile time via pure-Lean Keccak256)
def selGet       : UInt256 := Keccak256.selector "get()"
def selIncrement : UInt256 := Keccak256.selector "increment()"
def selDecrement : UInt256 := Keccak256.selector "decrement()"
def selAdd       : UInt256 := Keccak256.selector "add(uint256)"
def selSet       : UInt256 := Keccak256.selector "set(uint256)"
def selReset     : UInt256 := Keccak256.selector "reset()"

-- Event topic0: CountChanged(uint256)
def topicCountChanged : UInt256 := Keccak256.topic0 "CountChanged(uint256)"

def contractABI : ContractABI := {
  name := "Counter"
  methods := [
    { name := "get", outputs := [{ name := "", ty := "uint256" }], mutability := .view },
    { name := "increment", outputs := [{ name := "", ty := "uint256" }] },
    { name := "decrement", outputs := [{ name := "", ty := "uint256" }] },
    { name := "add", inputs := [{ name := "delta", ty := "uint256" }],
      outputs := [{ name := "", ty := "uint256" }] },
    { name := "set", inputs := [{ name := "val", ty := "uint256" }] },
    { name := "reset" }
  ]
  events := [
    { name := "CountChanged", inputs := [{ name := "newValue", ty := "uint256", indexed := false }] }
  ]
}

def doGet : EvmM Unit := do
  nonPayable
  let c ← sload slotCount
  returnUint256 c

def doIncrement : EvmM Unit := do
  nonPayable
  let c ← sload slotCount
  let next ← checkedAdd c 1
  sstore slotCount next
  log1_1 topicCountChanged next
  returnUint256 next

def doDecrement : EvmM Unit := do
  nonPayable
  let c ← sload slotCount
  let next ← checkedSub c 1
  sstore slotCount next
  log1_1 topicCountChanged next
  returnUint256 next

def doAdd : EvmM Unit := do
  nonPayable
  requireCalldataSize 36
  let delta ← argWord 0
  let c ← sload slotCount
  let next ← checkedAdd c delta
  sstore slotCount next
  log1_1 topicCountChanged next
  returnUint256 next

def doSet : EvmM Unit := do
  nonPayable
  requireCalldataSize 36
  let v ← argWord 0
  sstore slotCount v
  log1_1 topicCountChanged v
  returnEmpty

def doReset : EvmM Unit := do
  nonPayable
  sstore slotCount 0
  log1_1 topicCountChanged 0
  returnEmpty

/-- Contract entrypoint compiled natively to Base Denim EVM bytecode. -/
def entrypoint : EvmM Unit := do
  requireCalldataSize 4
  let sel ← callSelector
  if UInt256.eq sel selGet then
    doGet
  else if UInt256.eq sel selIncrement then
    doIncrement
  else if UInt256.eq sel selDecrement then
    doDecrement
  else if UInt256.eq sel selAdd then
    doAdd
  else if UInt256.eq sel selSet then
    doSet
  else if UInt256.eq sel selReset then
    doReset
  else
    revertWith 0xdead

-- ============================================================================
-- Contract-Level Functional Correctness Proofs (`0 sorry`)
-- ============================================================================

/-- Calling `doDecrement` when `count == 0` (and `callvalue == 0`) always reverts with `errUnderflow`. -/
theorem decrement_zero_reverts (st : EvmState)
    (hval : st.env.callvalue = 0)
    (hzero : st.storage slotCount = 0) :
    ∃ st', doDecrement st = .revert errUnderflow.toBytes32 st' := by
  have hz : UInt256.isZero 0 = true := by decide
  have hge : UInt256.ge 0 1 = false := by decide
  refine ⟨st, ?_⟩
  unfold doDecrement nonPayable callvalue sload checkedSub
  simp [require, Bind.bind, Pure.pure, EvmM.bind, EvmM.pure, EvmState.readStorage,
        hval, hzero, hz, hge, revertWith]

/-- Calling `doIncrement` when `count + 1 < 2^256` succeeds and stores `count + 1` at slot 0. -/
theorem increment_updates_slot (st : EvmState)
    (hval : st.env.callvalue = 0)
    (hlt : (st.storage slotCount).toNat + 1 < 2 ^ 256) :
    ∃ st', doIncrement st = .ret (UInt256.add (st.storage slotCount) 1).toBytes32 st' ∧
           st'.storage slotCount = UInt256.add (st.storage slotCount) 1 := by
  have hz : UInt256.isZero 0 = true := by decide
  have hge : UInt256.ge (UInt256.add (st.storage slotCount) 1) (st.storage slotCount) = true := by
    have h1 : (1 : UInt256).val.toNat = 1 := by decide
    simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.le_def, BitVec.toNat_add,
               h1, decide_eq_true_eq] at hlt ⊢
    rw [Nat.mod_eq_of_lt hlt]
    omega
  let next := UInt256.add (st.storage slotCount) 1
  refine ⟨(st.writeStorage slotCount next).emitLog [topicCountChanged] next.toBytes32, ?_, ?_⟩
  · unfold doIncrement nonPayable callvalue sload checkedAdd sstore log1_1 returnUint256 returnWord
    simp [next, require, Bind.bind, Pure.pure, EvmM.bind, EvmM.pure,
          EvmState.readStorage, EvmState.writeStorage, EvmState.emitLog, hval, hz, hge]
  · simp [EvmState.writeStorage, EvmState.emitLog]; rfl

end Examples.Counter
