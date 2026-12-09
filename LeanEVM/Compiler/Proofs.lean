/-
  LeanEVM.Compiler.Proofs — Core pure-kernel (`0 sorry`) theorems for:
  - Base Denim EIP-8024 (`DUPN`/`SWAPN`/`EXCHANGE`) encoding/decoding bijections and
    JUMPDEST (`0x5b`) + PUSH (`0x60..0x7f`) exclusion safety
  - 256-bit EVM arithmetic & bitwise algebraic laws (backing certified SSA optimizations)
  - EVM stack-manipulation small-step lemmas (backing certified stackification/codegen)
-/
import LeanEVM.Types
import LeanEVM.EVM.ISA
import LeanEVM.EVM.Semantics

namespace LeanEVM.Compiler.Proofs

open LeanEVM
open LeanEVM.EVM

-- ============================================================================
-- 1. Base Denim EIP-8024 Encoding/Decoding & JUMPDEST-Safety Theorems
-- ============================================================================

/-- Every valid `DUPN`/`SWAPN` depth `n ∈ [17, 235]` encodes to a legal EIP-8024 immediate
    byte avoiding `0x5b..0x7f` (91..127). -/
theorem encodeSingle_valid (n : Nat) (hlo : 17 ≤ n) (hhi : n ≤ 235) :
    isValidSingleImm (encodeSingle n) = true := by
  unfold isValidSingleImm encodeSingle
  by_cases h144 : n ≤ 144
  · rw [Nat.mod_eq_of_lt (by omega : n + 111 < 256)]
    simp; omega
  · have h2 : (n + 111) % 256 = n - 145 := by omega
    rw [h2]; simp; omega

/-- `encodeSingle n` never equals `0x5b` (`JUMPDEST`) for any `n ∈ [17, 235]`. -/
theorem encodeSingle_not_jumpdest (n : Nat) (hlo : 17 ≤ n) (hhi : n ≤ 235) :
    encodeSingle n ≠ 0x5b := by
  simp only [encodeSingle]
  omega

/-- `encodeSingle n` never falls inside `0x60..0x7f` (`PUSH1..PUSH32`). -/
theorem encodeSingle_not_push (n : Nat) (hlo : 17 ≤ n) (hhi : n ≤ 235) :
    ¬(0x60 ≤ encodeSingle n ∧ encodeSingle n ≤ 0x7f) := by
  simp only [encodeSingle]
  omega

/-- Exact left-inverse: `decodeSingle (encodeSingle n) = n` for all `n ∈ [17, 235]`. -/
theorem decodeSingle_encodeSingle (n : Nat) (hlo : 17 ≤ n) (hhi : n ≤ 235) :
    decodeSingle (encodeSingle n) = n := by
  simp only [decodeSingle, encodeSingle]
  omega

/-- Exact right-inverse: `encodeSingle (decodeSingle x) = x` for all valid `x`. -/
theorem encodeSingle_decodeSingle (x : Nat) (hx : isValidSingleImm x = true) :
    encodeSingle (decodeSingle x) = x := by
  simp [isValidSingleImm] at hx
  simp only [encodeSingle, decodeSingle]
  omega

/-- Decoded `DUPN`/`SWAPN` depth always lies in `[17, 235]`. -/
theorem decodeSingle_bounds (x : Nat) (hx : isValidSingleImm x = true) :
    17 ≤ decodeSingle x ∧ decodeSingle x ≤ 235 := by
  simp [isValidSingleImm] at hx
  simp only [decodeSingle]
  omega

/-- Bounded exhaustiveness helper for EIP-8024 `EXCHANGE` pair proofs (only 210 valid pairs). -/
private def checkAllExchangePairs : Bool :=
  (List.range 31).all fun n =>
    (List.range 31).all fun m =>
      if 1 ≤ n ∧ n < m ∧ n + m ≤ 30 then
        let x := encodePair n m
        isValidPairImm x && (x != 0x5b) && (decodePair x == (n, m))
      else true

private theorem checkAllExchangePairs_true : checkAllExchangePairs = true := by decide

/-- Every valid `EXCHANGE (n, m)` pair (`1 ≤ n < m ∧ n + m ≤ 30`) encodes to a legal
    EIP-8024 immediate avoiding `0x52..0x7f` (including `0x5b JUMPDEST`) and round-trips
    exactly through `decodePair`. -/
theorem encodePair_sound (n m : Nat) (h1 : 1 ≤ n) (h2 : n < m) (h3 : n + m ≤ 30) :
    isValidPairImm (encodePair n m) = true ∧
    encodePair n m ≠ 0x5b ∧
    decodePair (encodePair n m) = (n, m) := by
  have hall := checkAllExchangePairs_true
  simp only [checkAllExchangePairs, List.all_eq_true] at hall
  have hn : n ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hm : m ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hnm := hall n hn m hm
  have hcond : 1 ≤ n ∧ n < m ∧ n + m ≤ 30 := ⟨h1, h2, h3⟩
  simp only [hcond, and_self, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
             beq_iff_eq] at hnm
  exact ⟨hnm.1.1, hnm.1.2, hnm.2⟩

theorem encodePair_valid (n m : Nat) (h1 : 1 ≤ n) (h2 : n < m) (h3 : n + m ≤ 30) :
    isValidPairImm (encodePair n m) = true :=
  (encodePair_sound n m h1 h2 h3).1

theorem encodePair_not_jumpdest (n m : Nat) (h1 : 1 ≤ n) (h2 : n < m) (h3 : n + m ≤ 30) :
    encodePair n m ≠ 0x5b :=
  (encodePair_sound n m h1 h2 h3).2.1

theorem decodePair_encodePair (n m : Nat) (h1 : 1 ≤ n) (h2 : n < m) (h3 : n + m ≤ 30) :
    decodePair (encodePair n m) = (n, m) :=
  (encodePair_sound n m h1 h2 h3).2.2

-- ============================================================================
-- 2. 256-Bit Algebraic & Bitwise Identities (backing certified OptimizeProofs)
-- ============================================================================

theorem uint256_add_zero (x : UInt256) : UInt256.add x 0 = x := by
  cases x; simp [UInt256.add, OfNat.ofNat, UInt256.ofNat]

theorem uint256_zero_add (x : UInt256) : UInt256.add 0 x = x := by
  cases x; simp [UInt256.add, OfNat.ofNat, UInt256.ofNat]

theorem uint256_sub_zero (x : UInt256) : UInt256.sub x 0 = x := by
  cases x; simp [UInt256.sub, OfNat.ofNat, UInt256.ofNat]

theorem uint256_sub_self (x : UInt256) : UInt256.sub x x = 0 := by
  cases x; simp [UInt256.sub, OfNat.ofNat, UInt256.ofNat]

theorem uint256_mul_zero (x : UInt256) : UInt256.mul x 0 = 0 := by
  cases x; simp [UInt256.mul, OfNat.ofNat, UInt256.ofNat]

theorem uint256_zero_mul (x : UInt256) : UInt256.mul 0 x = 0 := by
  cases x; simp [UInt256.mul, OfNat.ofNat, UInt256.ofNat]

theorem uint256_mul_one (x : UInt256) : UInt256.mul x 1 = x := by
  cases x; simp [UInt256.mul, OfNat.ofNat, UInt256.ofNat]

theorem uint256_one_mul (x : UInt256) : UInt256.mul 1 x = x := by
  cases x; simp [UInt256.mul, OfNat.ofNat, UInt256.ofNat]

theorem uint256_div_one (x : UInt256) : UInt256.div x 1 = x := by
  cases x; simp [UInt256.div, OfNat.ofNat, UInt256.ofNat]

theorem uint256_div_zero (x : UInt256) : UInt256.div x 0 = 0 := by
  cases x; simp [UInt256.div, OfNat.ofNat, UInt256.ofNat]

theorem uint256_mod_zero (x : UInt256) : UInt256.mod x 0 = 0 := by
  cases x; simp [UInt256.mod, OfNat.ofNat, UInt256.ofNat]

theorem uint256_mod_one (x : UInt256) : UInt256.mod x 1 = 0 := by
  cases x; simp [UInt256.mod, OfNat.ofNat, UInt256.ofNat]

theorem uint256_and_zero (x : UInt256) : UInt256.land x 0 = 0 := by
  cases x; simp [UInt256.land, OfNat.ofNat, UInt256.ofNat]

theorem uint256_zero_and (x : UInt256) : UInt256.land 0 x = 0 := by
  cases x; simp [UInt256.land, OfNat.ofNat, UInt256.ofNat]

theorem uint256_and_self (x : UInt256) : UInt256.land x x = x := by
  cases x; simp [UInt256.land]

theorem uint256_or_zero (x : UInt256) : UInt256.lor x 0 = x := by
  cases x; simp [UInt256.lor, OfNat.ofNat, UInt256.ofNat]

theorem uint256_zero_or (x : UInt256) : UInt256.lor 0 x = x := by
  cases x; simp [UInt256.lor, OfNat.ofNat, UInt256.ofNat]

theorem uint256_or_self (x : UInt256) : UInt256.lor x x = x := by
  cases x; simp [UInt256.lor]

theorem uint256_xor_zero (x : UInt256) : UInt256.lxor x 0 = x := by
  cases x; simp [UInt256.lxor, OfNat.ofNat, UInt256.ofNat]

theorem uint256_zero_xor (x : UInt256) : UInt256.lxor 0 x = x := by
  cases x; simp [UInt256.lxor, OfNat.ofNat, UInt256.ofNat]

theorem uint256_xor_self (x : UInt256) : UInt256.lxor x x = 0 := by
  cases x; simp [UInt256.lxor, OfNat.ofNat, UInt256.ofNat]

theorem uint256_shl_zero (x : UInt256) : UInt256.shl 0 x = x := by
  cases x; simp [UInt256.shl, OfNat.ofNat, UInt256.ofNat]

theorem uint256_shr_zero (x : UInt256) : UInt256.shr 0 x = x := by
  cases x; simp [UInt256.shr, OfNat.ofNat, UInt256.ofNat]

theorem uint256_eq_self (x : UInt256) : UInt256.eq x x = true := by
  cases x; simp [UInt256.eq]

theorem uint256_lt_self (x : UInt256) : UInt256.lt x x = false := by
  cases x; simp [UInt256.lt]

theorem uint256_gt_self (x : UInt256) : UInt256.gt x x = false := by
  cases x; simp [UInt256.gt]

theorem uint256_not_not (x : UInt256) : UInt256.lnot (UInt256.lnot x) = x := by
  cases x; simp [UInt256.lnot]

-- ============================================================================
-- 3. Stack & Push Helper Lemmas (backing RefinementProofs)
-- ============================================================================

private theorem minPushBytes_go_bounds (f v acc : Nat) (h1 : 1 ≤ acc) (h2 : acc + f ≤ 32) :
    1 ≤ Insn.minPushBytes.go v acc f ∧ Insn.minPushBytes.go v acc f ≤ 32 := by
  induction f generalizing v acc with
  | zero =>
    simp only [Insn.minPushBytes.go]
    omega
  | succ f' ih =>
    simp only [Insn.minPushBytes.go]
    split
    · omega
    · exact ih (v >>> 8) (acc + 1) (by omega) (by omega)

theorem minPushBytes_bounds (v : Nat) (hne : v ≠ 0) :
    1 ≤ Insn.minPushBytes v ∧ Insn.minPushBytes v ≤ 32 := by
  have hbeq : (v == 0) = false := beq_false_of_ne hne
  simp only [Insn.minPushBytes, hbeq, Bool.false_eq_true, ↓reduceIte, Insn.minPushBytes.go]
  exact minPushBytes_go_bounds 31 (v >>> 8) 1 (by omega) (by omega)

theorem pushWord_wellFormed (w : UInt256) : (Insn.pushWord w).isWellFormed = true := by
  simp only [Insn.pushWord]
  by_cases hz : w.toNat = 0
  · simp [hz, Insn.isWellFormed]
  · have hbeq : (w.toNat == 0) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Insn.isWellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact minPushBytes_bounds w.toNat hz

private theorem minPushBytes_go_ge (f v acc : Nat) :
    acc ≤ Insn.minPushBytes.go v acc f := by
  induction f generalizing v acc with
  | zero => simp [Insn.minPushBytes.go]
  | succ k ih =>
    simp only [Insn.minPushBytes.go]
    split
    · omega
    · have := ih (v >>> 8) (acc + 1)
      omega

private theorem minPushBytes_go_fits (f v acc : Nat) (hv : v < 2 ^ (8 * f)) :
    v < 2 ^ (8 * (Insn.minPushBytes.go v acc f - acc)) := by
  induction f generalizing v acc with
  | zero =>
    simp only [Insn.minPushBytes.go]
    have : v = 0 := by omega
    subst this; simp
  | succ f' ih =>
    simp only [Insn.minPushBytes.go]
    split
    · rename_i hv0
      have : v = 0 := by simpa using hv0
      subst this; simp
    · have hdiv : v >>> 8 = v / 256 := Nat.shiftRight_eq_div_pow v 8
      have hv' : v >>> 8 < 2 ^ (8 * f') := by
        rw [hdiv]
        have hpow : 2 ^ (8 * (f' + 1)) = 2 ^ (8 * f') * 2 ^ 8 := by
          rw [← Nat.pow_add]; congr 1
        rw [hpow] at hv
        exact Nat.div_lt_of_lt_mul (by omega)
      have hih := ih (v >>> 8) (acc + 1) hv'
      have hge := minPushBytes_go_ge f' (v >>> 8) (acc + 1)
      have hexp : Insn.minPushBytes.go (v >>> 8) (acc + 1) f' - acc =
          (Insn.minPushBytes.go (v >>> 8) (acc + 1) f' - (acc + 1)) + 1 := by omega
      rw [hexp]
      have hpow : 2 ^ (8 * (Insn.minPushBytes.go (v >>> 8) (acc + 1) f' - (acc + 1) + 1)) =
          2 ^ (8 * (Insn.minPushBytes.go (v >>> 8) (acc + 1) f' - (acc + 1))) * 2 ^ 8 := by
        rw [← Nat.pow_add]; congr 1
      rw [hpow]
      omega

theorem minPushBytes_fits (w : UInt256) (hne : w.toNat ≠ 0) :
    w.toNat < 2 ^ (8 * Insn.minPushBytes w.toNat) := by
  have hbeq : (w.toNat == 0) = false := beq_false_of_ne hne
  simp only [Insn.minPushBytes, hbeq, Bool.false_eq_true, ↓reduceIte]
  have hlt : w.toNat < 2 ^ (8 * 32) := w.val.isLt
  simpa using minPushBytes_go_fits 32 w.toNat 0 hlt

/-- Executing `Insn.pushWord w` on a non-halted machine with stack space pushes `w` verbatim. -/
theorem stepInsn_pushWord (m : EvmMachine) (w : UInt256)
    (hrun : m.halted = none) (hstack : m.stack.length < maxStackDepth) :
    m.stepInsn (Insn.pushWord w) = { m with stack := w :: m.stack } := by
  simp only [Insn.pushWord]
  by_cases hz : w.toNat = 0
  · have hw0 : w = 0 := by
      cases w with | mk bv =>
      simp only [UInt256.toNat] at hz
      simp only [OfNat.ofNat, UInt256.ofNat]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simpa using hz)
    subst hw0
    simp [EvmMachine.stepInsn, hrun, hstack, UInt256.toNat, OfNat.ofNat, UInt256.ofNat]
  · have hbeq : (w.toNat == 0) = false := beq_false_of_ne hz
    have hb := minPushBytes_bounds w.toNat hz
    have hf := minPushBytes_fits w hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, EvmMachine.stepInsn, hrun,
               Option.isSome_none, hb.1, hb.2, hstack, and_self]
    congr 1
    rw [Nat.mod_eq_of_lt hf]
    cases w with | mk bv =>
    simp only [UInt256.ofNat, UInt256.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end LeanEVM.Compiler.Proofs
