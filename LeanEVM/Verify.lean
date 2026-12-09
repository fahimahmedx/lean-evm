/-
  LeanEVM.Verify — Simulation and functional-correctness proof helpers for LeanEVM contracts.
-/
import LeanEVM.Types
import LeanEVM.Runtime
import LeanEVM.ABI

namespace LeanEVM.Verify

/-- Run an `EvmM Unit` contract entrypoint on an initial `EvmState` and calldata. -/
def runCall (entry : EvmM Unit) (st : EvmState) (calldata : ByteArray)
    (caller : Address := 0) (callvalue : UInt256 := 0) : EvmStep Unit :=
  let st' := { st with env := { st.env with calldata, caller, callvalue } }
  entry st'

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

end LeanEVM.Verify
