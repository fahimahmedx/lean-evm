/-
  LeanEVM.Math — Checked 256-bit arithmetic, integer square root, and DeFi math primitives
  with kernel-verified arithmetic properties (`0 sorry`).
-/
import LeanEVM.Types
import LeanEVM.Runtime

namespace LeanEVM.Math

open LeanEVM.Runtime

-- Error codes for checked arithmetic reverts
def errOverflow : UInt256 := 0x11
def errUnderflow : UInt256 := 0x12
def errDivZero : UInt256 := 0x13

/-- Checked 256-bit unsigned addition: reverts with `0x11` on overflow. -/
@[inline] def checkedAdd (a b : UInt256) : EvmM UInt256 := do
  let c := UInt256.add a b
  require (UInt256.ge c a) errOverflow
  pure c

/-- Checked 256-bit unsigned subtraction: reverts with `0x12` on underflow. -/
@[inline] def checkedSub (a b : UInt256) : EvmM UInt256 := do
  require (UInt256.ge a b) errUnderflow
  pure (UInt256.sub a b)

/-- Checked 256-bit unsigned multiplication: reverts with `0x11` on overflow. -/
@[inline] def checkedMul (a b : UInt256) : EvmM UInt256 := do
  if UInt256.isZero a then
    pure 0
  else
    let c := UInt256.mul a b
    require (UInt256.eq (UInt256.div c a) b) errOverflow
    pure c

/-- Checked 256-bit unsigned division: reverts with `0x13` on zero divisor. -/
@[inline] def checkedDiv (a b : UInt256) : EvmM UInt256 := do
  require (!(UInt256.isZero b)) errDivZero
  pure (UInt256.div a b)

/-- Minimum of two `UInt256` values. -/
@[inline] def min256 (a b : UInt256) : UInt256 :=
  if UInt256.le a b then a else b

/-- Tail-recursive Newton-Raphson loop for integer square root `⌊√y⌋`.
    Strictly decreases `z` on every step (`x < z`) with a pure-kernel termination proof,
    and compiles to a tight zero-allocation EVM loop. -/
def isqrtLoop (y z x : UInt256) : UInt256 :=
  if _h : UInt256.lt x z = true then
    let next := UInt256.shr 1 (UInt256.add (UInt256.div y x) x)
    isqrtLoop y x next
  else
    z
termination_by z.val.toNat
decreasing_by
  simp [UInt256.lt, BitVec.lt_def] at _h
  exact _h

/-- Integer square root `⌊√y⌋` seeded with Base Denim EIP-7939 `CLZ` (`0x1e`),
    converging in ≤ 8 Newton-Raphson iterations for any 256-bit input. -/
def isqrt (y : UInt256) : UInt256 :=
  if UInt256.le y 3 then
    if UInt256.isZero y then 0 else 1
  else
    -- bitlen = 256 - clz(y); initial guess = 2 ^ ((bitlen + 1) / 2)
    let bits := UInt256.sub 256 (UInt256.clz y)
    let shift := UInt256.shr 1 (UInt256.add bits 1)
    let x0 := UInt256.shl shift 1
    let x1 := UInt256.shr 1 (UInt256.add (UInt256.div y x0) x0)
    isqrtLoop y x0 x1

/-- Proof that `checkedAdd` never overflows when it succeeds. -/
theorem checkedAdd_no_overflow (a b : UInt256) (st : EvmState) (c : UInt256) (st' : EvmState)
    (h : checkedAdd a b st = .ok c st') :
    c.toNat = a.toNat + b.toNat ∧ st' = st := by
  simp only [checkedAdd, Bind.bind, Pure.pure, EvmM.bind, EvmM.pure, require] at h
  cases hge : (UInt256.add a b).ge a
  · simp [hge, revertWith] at h
  · simp only [hge, ↓reduceIte] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.toNat_add, BitVec.le_def,
               decide_eq_true_eq] at hge ⊢
    have ha := a.val.isLt
    have hb := b.val.isLt
    omega

/-- Proof that `checkedSub` never underflows when it succeeds. -/
theorem checkedSub_no_underflow (a b : UInt256) (st : EvmState) (c : UInt256) (st' : EvmState)
    (h : checkedSub a b st = .ok c st') :
    b.toNat ≤ a.toNat ∧ c.toNat = a.toNat - b.toNat ∧ st' = st := by
  simp only [checkedSub, Bind.bind, Pure.pure, EvmM.bind, EvmM.pure, require] at h
  cases hge : a.ge b
  · simp [hge, revertWith] at h
  · simp only [hge, ↓reduceIte] at h
    rcases h with ⟨rfl, rfl⟩
    have hle : b.val.toNat ≤ a.val.toNat := by
      simp only [UInt256.ge, BitVec.le_def, decide_eq_true_eq] at hge
      exact hge
    refine ⟨hle, ?_, rfl⟩
    simp only [UInt256.sub, UInt256.toNat, BitVec.toNat_sub]
    have ha := a.val.isLt
    have hb := b.val.isLt
    omega

end LeanEVM.Math
