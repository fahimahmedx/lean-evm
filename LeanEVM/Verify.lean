/-
  LeanEVM.Verify — Simulation and functional-correctness proof helpers for LeanEVM contracts.
-/
import LeanEVM.Types
import LeanEVM.Runtime
import LeanEVM.ABI
import LeanEVM.Math
import LeanEVM.Attr

namespace LeanEVM.Verify

/-- Run an `EvmM Unit` contract entrypoint on an initial `EvmState` and calldata. -/
def runCall (entry : EvmM Unit) (st : EvmState) (calldata : ByteArray)
    (caller : Address := 0) (callvalue : UInt256 := 0) : EvmStep Unit :=
  let st' := { st with env := { st.env with calldata, caller, callvalue } }
  entry st'

/-- The call selects `sel`: calldata holds at least a 4-byte selector, and it is `sel`.
    Phrased exactly as the dispatcher tests it. -/
def CallsSelector (st : EvmState) (sel : UInt256) : Prop :=
  UInt256.ge (UInt256.ofNat st.env.calldata.size) 4 = true ∧
  UInt256.shr 224 (UInt256.readWordAt st.env.calldata (0 : UInt256).toNat) = sel

/-- Extract the returned 32-byte word if an `EvmStep` returned at least 32 bytes. -/
def returnedWord? : EvmStep Unit → Option UInt256
  | .ret data _ =>
    if data.size ≥ 32 then some (UInt256.readWordAt data 0) else none
  | _ => none

/-- Extract the post-state from a non-reverting `EvmStep`. -/
def postState? : EvmStep Unit → Option EvmState
  | .ok _ st => some st
  | .ret _ st => some st
  | .revert _ _ => none

/-- Predicate asserting that a call reverted. -/
def isRevert {α : Type} : EvmStep α → Bool
  | .revert _ _ => true
  | _ => false

/-- Predicate asserting that a call returned cleanly (`.ret` or `.ok`). -/
def isSuccess {α : Type} : EvmStep α → Bool
  | .revert _ _ => false
  | _ => true
/-- Decomposition lemma for `EvmM` bind returning `.ok` (avoids deep nested match terms in kernel). -/
theorem bind_eq_ok {α β : Type} (m : EvmM α) (f : α → EvmM β) (st st'' : EvmState) (b : β)
    (h : (m >>= f) st = .ok b st'') :
    ∃ a st', m st = .ok a st' ∧ f a st' = .ok b st'' := by
  simp only [Bind.bind, EvmM.bind] at h
  cases hm : m st with
  | ok a st' => rw [hm] at h; exact ⟨a, st', rfl, h⟩
  | ret _ _ => rw [hm] at h; cases h
  | revert _ _ => rw [hm] at h; cases h

theorem require_eq_ok (cond : Bool) (code : UInt256) (st st' : EvmState)
    (h : Runtime.require cond code st = .ok () st') :
    cond = true ∧ st' = st := by
  unfold Runtime.require at h
  cases cond
  · simp [Runtime.revertWith] at h
  · simp only [↓reduceIte, Pure.pure, EvmM.pure, EvmStep.ok.injEq] at h
    exact ⟨rfl, h.2.symm⟩

-- ============================================================================
-- Running a source-level program one primitive at a time: the `src_sem` simp set
--
-- Each rule rewrites `(prim >>= k) st` to the continuation applied to the primitive's
-- result, so a contract entrypoint normalises to a tree of `if`s whose leaves are
-- `EvmStep.ret` / `EvmStep.revert` values.
-- ============================================================================

open _root_.LeanEVM.Runtime

section
variable {α β γ : Type}

theorem bind_assoc (m : EvmM α) (f : α → EvmM β) (g : β → EvmM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext st
  simp only [Bind.bind, EvmM.bind]
  cases m st <;> rfl

theorem pure_bind (a : α) (k : α → EvmM β) : (pure a >>= k) = k a := rfl

theorem pure_apply (a : α) (st : EvmState) : (pure a : EvmM α) st = .ok a st := rfl

theorem ite_bind (c : Prop) [Decidable c] (m1 m2 : EvmM α) (k : α → EvmM β) :
    ((if c then m1 else m2) >>= k) = if c then m1 >>= k else m2 >>= k := by
  split <;> rfl

theorem ite_apply (c : Prop) [Decidable c] (m1 m2 : EvmM α) (st : EvmState) :
    (if c then m1 else m2) st = if c then m1 st else m2 st := by
  split <;> rfl

-- State and environment primitives
theorem sload_bind (s : UInt256) (k : UInt256 → EvmM β) (st : EvmState) :
    (sload s >>= k) st = k (st.storage s) st := rfl
theorem sstore_bind (s v : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (sstore s v >>= k) st = k () (st.writeStorage s v) := rfl
theorem tload_bind (s : UInt256) (k : UInt256 → EvmM β) (st : EvmState) :
    (tload s >>= k) st = k (st.transient s) st := rfl
theorem tstore_bind (s v : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (tstore s v >>= k) st = k () (st.writeTransient s v) := rfl
theorem calldatasize_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (calldatasize >>= k) st = k (UInt256.ofNat st.env.calldata.size) st := rfl
theorem calldataload_bind (off : UInt256) (k : UInt256 → EvmM β) (st : EvmState) :
    (calldataload off >>= k) st = k (UInt256.readWordAt st.env.calldata off.toNat) st := rfl
theorem caller_bind (k : Address → EvmM β) (st : EvmState) :
    (caller >>= k) st = k st.env.caller st := rfl
theorem origin_bind (k : Address → EvmM β) (st : EvmState) :
    (origin >>= k) st = k st.env.origin st := rfl
theorem callvalue_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (callvalue >>= k) st = k st.env.callvalue st := rfl
theorem selfAddress_bind (k : Address → EvmM β) (st : EvmState) :
    (selfAddress >>= k) st = k st.env.selfAddress st := rfl
theorem timestamp_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (timestamp >>= k) st = k st.env.timestamp st := rfl
theorem blockNumber_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (blockNumber >>= k) st = k st.env.blockNumber st := rfl
theorem chainId_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (chainId >>= k) st = k st.env.chainId st := rfl
theorem gasPrice_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (gasPrice >>= k) st = k st.env.gasPrice st := rfl
theorem baseFee_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (baseFee >>= k) st = k st.env.baseFee st := rfl
theorem selfBalance_bind (k : UInt256 → EvmM β) (st : EvmState) :
    (selfBalance >>= k) st = k st.env.selfBalance st := rfl
theorem keccak256_1_bind (a : UInt256) (k : UInt256 → EvmM β) (st : EvmState) :
    (keccak256_1 a >>= k) st = k (Keccak256.hashWord1 a) st := rfl
theorem keccak256_2_bind (a b : UInt256) (k : UInt256 → EvmM β) (st : EvmState) :
    (keccak256_2 a b >>= k) st = k (Keccak256.hashWord2 a b) st := rfl
theorem log1_1_bind (t0 d0 : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (log1_1 t0 d0 >>= k) st = k () (st.emitLog [t0] d0.toBytes32) := rfl
theorem log2_1_bind (t0 t1 d0 : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (log2_1 t0 t1 d0 >>= k) st = k () (st.emitLog [t0, t1] d0.toBytes32) := rfl
theorem log3_1_bind (t0 t1 t2 d0 : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (log3_1 t0 t1 t2 d0 >>= k) st = k () (st.emitLog [t0, t1, t2] d0.toBytes32) := rfl
theorem log3_2_bind (t0 t1 t2 d0 d1 : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (log3_2 t0 t1 t2 d0 d1 >>= k) st =
      k () (st.emitLog [t0, t1, t2] (d0.toBytes32 ++ d1.toBytes32)) := rfl

-- Guards
theorem require_bind (c : Bool) (code : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (require c code >>= k) st = if c = true then k () st else .revert code.toBytes32 st := by
  cases c <;> rfl
theorem require_apply (c : Bool) (code : UInt256) (st : EvmState) :
    require c code st = if c = true then .ok () st else .revert code.toBytes32 st := by
  cases c <;> rfl

-- Halting primitives: whatever follows is unreachable
theorem stop_bind (k : Unit → EvmM β) (st : EvmState) :
    (stop >>= k) st = .ret ByteArray.empty st := rfl
theorem returnEmpty_bind (k : Unit → EvmM β) (st : EvmState) :
    (returnEmpty >>= k) st = .ret ByteArray.empty st := rfl
theorem returnWord_bind (w : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (returnWord w >>= k) st = .ret w.toBytes32 st := rfl
theorem return2Words_bind (a b : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (return2Words a b >>= k) st = .ret (a.toBytes32 ++ b.toBytes32) st := rfl
theorem return3Words_bind (a b c : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (return3Words a b c >>= k) st = .ret (a.toBytes32 ++ b.toBytes32 ++ c.toBytes32) st := rfl
theorem revertEmpty_bind (k : Unit → EvmM β) (st : EvmState) :
    (revertEmpty >>= k) st = .revert ByteArray.empty st := rfl
theorem revertWith_bind (code : UInt256) (k : Unit → EvmM β) (st : EvmState) :
    (revertWith code >>= k) st = .revert code.toBytes32 st := rfl

end

theorem stop_apply (st : EvmState) : stop st = .ret ByteArray.empty st := rfl
theorem returnEmpty_apply (st : EvmState) : returnEmpty st = .ret ByteArray.empty st := rfl
theorem returnWord_apply (w : UInt256) (st : EvmState) :
    returnWord w st = .ret w.toBytes32 st := rfl
theorem return2Words_apply (a b : UInt256) (st : EvmState) :
    return2Words a b st = .ret (a.toBytes32 ++ b.toBytes32) st := rfl
theorem return3Words_apply (a b c : UInt256) (st : EvmState) :
    return3Words a b c st = .ret (a.toBytes32 ++ b.toBytes32 ++ c.toBytes32) st := rfl
theorem revertEmpty_apply (st : EvmState) : revertEmpty st = .revert ByteArray.empty st := rfl
theorem revertWith_apply (code : UInt256) (st : EvmState) :
    revertWith code st = .revert code.toBytes32 st := rfl

attribute [src_sem] bind_assoc pure_bind pure_apply ite_bind ite_apply
  sload_bind sstore_bind tload_bind tstore_bind calldatasize_bind calldataload_bind
  caller_bind origin_bind callvalue_bind selfAddress_bind timestamp_bind blockNumber_bind
  chainId_bind gasPrice_bind baseFee_bind selfBalance_bind keccak256_1_bind keccak256_2_bind
  log1_1_bind log2_1_bind log3_1_bind log3_2_bind require_bind require_apply
  stop_bind returnEmpty_bind returnWord_bind return2Words_bind return3Words_bind
  revertEmpty_bind revertWith_bind
  stop_apply returnEmpty_apply returnWord_apply return2Words_apply return3Words_apply
  revertEmpty_apply revertWith_apply
  EvmState.writeStorage EvmState.writeTransient EvmState.emitLog

theorem ofBool_true : UInt256.ofBool true = 1 := rfl
theorem ofBool_false : UInt256.ofBool false = 0 := rfl
theorem maxValue_val :
    UInt256.maxValue = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  decide
theorem addressMask_val :
    UInt256.addressMask = 0xffffffffffffffffffffffffffffffffffffffff := by
  decide

attribute [src_sem] ofBool_true ofBool_false maxValue_val addressMask_val

-- ABI and checked-arithmetic helpers are ordinary `EvmM` programs: unfold them.
attribute [src_sem] ABI.callSelector ABI.requireCalldataSize ABI.nonPayable ABI.argWord
  ABI.argAddress ABI.argBool ABI.mappingSlot ABI.mapping2Slot
  ABI.returnUint256 ABI.returnPair ABI.returnBool ABI.returnAddress ABI.returnShortString
  Math.checkedAdd Math.checkedSub Math.checkedMul Math.checkedDiv

-- ---------------------------------------------------------------------------
-- From checked 256-bit arithmetic to facts about natural numbers
-- ---------------------------------------------------------------------------

/-- A checked subtraction that passes its check is subtraction of naturals. -/
theorem sub_toNat_of_ge (a b : UInt256) (h : UInt256.ge a b = true) :
    (UInt256.sub a b).toNat + b.toNat = a.toNat := by
  simp only [UInt256.ge, UInt256.sub, UInt256.toNat, BitVec.le_def, BitVec.toNat_sub,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

/-- A checked addition that passes its check is addition of naturals. -/
theorem add_toNat_of_ge (a b : UInt256) (h : UInt256.ge (UInt256.add a b) a = true) :
    (UInt256.add a b).toNat = a.toNat + b.toNat := by
  simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.le_def, BitVec.toNat_add,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

end LeanEVM.Verify
