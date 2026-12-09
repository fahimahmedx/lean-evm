/-
  Examples.Amm.Properties — what the deployed pool guarantees.

  `Examples.Amm.Certified` proves that the runtime bytecode behaves as the Lean `entrypoint`
  does. This file proves a property of `entrypoint` and carries it over to the bytes:
  a swap that does not revert never decreases `reserveA * reserveB`.
-/
import Examples.Amm.Certified

namespace Examples.Amm

open LeanEVM LeanEVM.Compiler LeanEVM.EVM LeanEVM.Runtime LeanEVM.ABI LeanEVM.Math
open LeanEVM.Verify

-- ---------------------------------------------------------------------------
-- From the contract's 256-bit checks to facts about natural numbers
-- ---------------------------------------------------------------------------

theorem toNat_pos_of_isZero_false (a : UInt256) (h : UInt256.isZero a = false) : 0 < a.toNat := by
  simp only [UInt256.isZero, beq_eq_false_iff_ne, ne_eq] at h
  have : a.val.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
  simp only [UInt256.toNat]
  omega

theorem toNat_zero_of_isZero (a : UInt256) (h : UInt256.isZero a = true) : a.toNat = 0 := by
  simp only [UInt256.isZero, beq_iff_eq] at h
  simp [UInt256.toNat, h]

theorem isZero_false_of_pos (a : UInt256) (h : 0 < a.toNat) : UInt256.isZero a = false := by
  cases hz : UInt256.isZero a
  · rfl
  · have := toNat_zero_of_isZero a hz
    omega

theorem div_toNat (a b : UInt256) : (UInt256.div a b).toNat = a.toNat / b.toNat := by
  simp only [UInt256.div, UInt256.toNat]
  split
  · rename_i h
    have hb : b.val = 0#256 := by simpa using h
    simp [hb]
  · simp [BitVec.toNat_udiv]

theorem add_toNat_of_ge (a b : UInt256) (h : UInt256.ge (UInt256.add a b) a = true) :
    (UInt256.add a b).toNat = a.toNat + b.toNat := by
  simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.le_def, BitVec.toNat_add,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

theorem sub_toNat_of_ge (a b : UInt256) (h : UInt256.ge a b = true) :
    (UInt256.sub a b).toNat + b.toNat = a.toNat := by
  simp only [UInt256.ge, UInt256.sub, UInt256.toNat, BitVec.le_def, BitVec.toNat_sub,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

/-- The overflow check of `checkedMul`: if `(a * b) / a = b` in 256-bit arithmetic and
    `a ≠ 0`, the product did not wrap. -/
theorem mul_toNat_of_checked (a b : UInt256) (ha : UInt256.isZero a = false)
    (h : UInt256.eq (UInt256.div (UInt256.mul a b) a) b = true) :
    (UInt256.mul a b).toNat = a.toNat * b.toNat := by
  have hpos := toNat_pos_of_isZero_false a ha
  have hv : (UInt256.div (UInt256.mul a b) a).val = b.val := by simpa [UInt256.eq] using h
  have hdiv : (UInt256.div (UInt256.mul a b) a).toNat = b.toNat := by
    simp only [UInt256.toNat, hv]
  rw [div_toNat] at hdiv
  have hm : (UInt256.mul a b).toNat = (a.toNat * b.toNat) % 2 ^ 256 := by
    simp [UInt256.mul, UInt256.toNat, BitVec.toNat_mul]
  have h1 := Nat.div_mul_le_self (UInt256.mul a b).toNat a.toNat
  rw [hdiv] at h1
  have h2 : (a.toNat * b.toNat) % 2 ^ 256 ≤ a.toNat * b.toNat := Nat.mod_le _ _
  rw [← hm] at h2
  have h3 : b.toNat * a.toNat = a.toNat * b.toNat := Nat.mul_comm _ _
  omega

/-- A swap that passes every check of `computeSwapOut` and of the reserve updates does not
    decrease the product of the reserves. `dx` is the amount in, `rIn` / `rOut` the reserves
    of the token paid in and of the token paid out. -/
theorem swap_core (dx rIn rOut : UInt256)
    (hdx : UInt256.isZero dx = false) (hIn : UInt256.isZero rIn = false)
    (hOut : UInt256.isZero rOut = false)
    (hfee : UInt256.eq (UInt256.div (UInt256.mul dx 997) dx) 997 = true)
    (hnum : UInt256.eq (UInt256.div (UInt256.mul (UInt256.mul dx 997) rOut) (UInt256.mul dx 997))
      rOut = true)
    (hsc : UInt256.eq (UInt256.div (UInt256.mul rIn 1000) rIn) 1000 = true)
    (hden : UInt256.ge (UInt256.add (UInt256.mul rIn 1000) (UInt256.mul dx 997))
      (UInt256.mul rIn 1000) = true)
    (hnew : UInt256.ge (UInt256.add rIn dx) rIn = true)
    (hpay : UInt256.ge rOut (UInt256.div (UInt256.mul (UInt256.mul dx 997) rOut)
      (UInt256.add (UInt256.mul rIn 1000) (UInt256.mul dx 997))) = true) :
    rIn.toNat * rOut.toNat ≤
      (UInt256.add rIn dx).toNat *
        (UInt256.sub rOut (UInt256.div (UInt256.mul (UInt256.mul dx 997) rOut)
          (UInt256.add (UInt256.mul rIn 1000) (UInt256.mul dx 997)))).toNat := by
  have c997 : (997 : UInt256).toNat = 997 := by decide
  have c1000 : (1000 : UInt256).toNat = 1000 := by decide
  have pdx := toNat_pos_of_isZero_false dx hdx
  have pIn := toNat_pos_of_isZero_false rIn hIn
  have pOut := toNat_pos_of_isZero_false rOut hOut
  have e1 := mul_toNat_of_checked dx 997 hdx hfee
  rw [c997] at e1
  have hfz : UInt256.isZero (UInt256.mul dx 997) = false := isZero_false_of_pos _ (by omega)
  have e2 := mul_toNat_of_checked (UInt256.mul dx 997) rOut hfz hnum
  have e3 := mul_toNat_of_checked rIn 1000 hIn hsc
  rw [c1000] at e3
  have e4 := add_toNat_of_ge _ _ hden
  have e5 := div_toNat (UInt256.mul (UInt256.mul dx 997) rOut)
    (UInt256.add (UInt256.mul rIn 1000) (UInt256.mul dx 997))
  have e6 := add_toNat_of_ge rIn dx hnew
  have e7 := sub_toNat_of_ge _ _ hpay
  have key := (swap_k_monotonic rIn.toNat rOut.toNat dx.toNat pIn pOut pdx).2
  rw [e2, e4, e3, e1] at e5
  rw [e6]
  have e8 : (UInt256.sub rOut (UInt256.div (UInt256.mul (UInt256.mul dx 997) rOut)
      (UInt256.add (UInt256.mul rIn 1000) (UInt256.mul dx 997)))).toNat =
      rOut.toNat - dx.toNat * 997 * rOut.toNat / (rIn.toNat * 1000 + dx.toNat * 997) := by
    omega
  rw [e8]
  exact key


-- ---------------------------------------------------------------------------
-- The swap entrypoints never decrease the product of the reserves
-- ---------------------------------------------------------------------------

/-- Unfold the source `entrypoint` on a swap call, given the selector facts. -/
local macro "amm_src" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| (
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := const_vals
    have hz : UInt256.isZero (0 : UInt256) = true := by decide
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [src_sem, entrypoint, doSwapAForB, doSwapBForA, computeSwapOut,
       slotReserveA, slotReserveB, feeNum, feeDen,
       errZeroAmount, errEmptyPool, errSlippage, errOverflow, errUnderflow, errDivZero,
       c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hz,
       reduceUInt256Eq, reduceUInt256Arith, reduceUInt256Cmp,
       Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, $hs,*] at $h:ident ⊢))

/-- Close a goal in which, given the facts `hs`, every remaining path of the call reverts,
    contradicting `h : postState? _ = some _`. -/
local macro "swap_dead" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| (
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [Bool.false_eq_true, Bool.not_false, Bool.not_true, eq_self, ↓reduceIte, $hs,*] at $h:ident
    all_goals ((repeat' split at $h:ident) <;> simp only [postState?, reduceCtorEq] at $h:ident)))

/-- The shared core of both swap directions. `h` is the unfolded call with `dx` the amount
    in and `rIn` / `rOut` the reserves; `fin` closes the one path that
    does not revert, using `core`, the reserve-product inequality for that path. -/
local macro "swap_k_proof" h:ident dx:ident rIn:ident rOut:ident "with" core:ident "then"
    fin:tacticSeq : tactic =>
  `(tactic| (
    by_cases hdx : UInt256.isZero $dx = true
    · swap_dead [hdx] at $h
    have hdx' : UInt256.isZero $dx = false := by simpa using hdx
    by_cases hIn : UInt256.isZero $rIn = true
    · swap_dead [hdx', hIn] at $h
    have hIn' : UInt256.isZero $rIn = false := by simpa using hIn
    by_cases hOut : UInt256.isZero $rOut = true
    · swap_dead [hdx', hIn', hOut] at $h
    have hOut' : UInt256.isZero $rOut = false := by simpa using hOut
    by_cases hfee : UInt256.eq (UInt256.div (UInt256.mul $dx 997) $dx) 997 = true
    case neg => swap_dead [hdx', hIn', hOut', hfee] at $h
    have hfz : UInt256.isZero (UInt256.mul $dx 997) = false := by
      have c997 : (997 : UInt256).toNat = 997 := by decide
      have e := mul_toNat_of_checked $dx 997 hdx' hfee
      have p := toNat_pos_of_isZero_false $dx hdx'
      rw [c997] at e
      exact isZero_false_of_pos _ (by omega)
    by_cases hnum : UInt256.eq (UInt256.div (UInt256.mul (UInt256.mul $dx 997) $rOut)
        (UInt256.mul $dx 997)) $rOut = true
    case neg => swap_dead [hdx', hIn', hOut', hfee, hfz, hnum] at $h
    by_cases hsc : UInt256.eq (UInt256.div (UInt256.mul $rIn 1000) $rIn) 1000 = true
    case neg => swap_dead [hdx', hIn', hOut', hfee, hfz, hnum, hsc] at $h
    by_cases hden : UInt256.ge (UInt256.add (UInt256.mul $rIn 1000) (UInt256.mul $dx 997))
        (UInt256.mul $rIn 1000) = true
    case neg => swap_dead [hdx', hIn', hOut', hfee, hfz, hnum, hsc, hden] at $h
    by_cases hnew : UInt256.ge (UInt256.add $rIn $dx) $rIn = true
    case neg => swap_dead [hdx', hIn', hOut', hfee, hfz, hnum, hsc, hden, hnew] at $h
    by_cases hpay : UInt256.ge $rOut (UInt256.div (UInt256.mul (UInt256.mul $dx 997) $rOut)
        (UInt256.add (UInt256.mul $rIn 1000) (UInt256.mul $dx 997))) = true
    case neg => swap_dead [hdx', hIn', hOut', hfee, hfz, hnum, hsc, hden, hnew, hpay] at $h
    have $core := swap_core $dx $rIn $rOut hdx' hIn' hOut' hfee hnum hsc hden hnew hpay
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [hdx', hIn', hOut', hfee, hfz, hnum, hsc, hden, hnew, hpay,
       Bool.false_eq_true, Bool.not_false, Bool.not_true, eq_self, ↓reduceIte] at $h:ident
    repeat' split at $h:ident
    all_goals first
      | (simp only [postState?, reduceCtorEq] at $h:ident; done)
      | skip
    simp only [postState?, Option.some.injEq] at $h:ident
    subst $h
    have e00 : ((0 : UInt256) == 0) = true := by decide
    have e01 : ((0 : UInt256) == 1) = false := by decide
    have e11 : ((1 : UInt256) == 1) = true := by decide
    simp only [e00, e01, e11, Bool.false_eq_true, ↓reduceIte]
    ($fin)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Source level: if `swapAForB` does not revert, `reserveA * reserveB` (as integers) is at
    least what it was. No assumption on the arguments, the reserves, or the call value. -/
theorem entrypoint_swapAForB_k (st st' : EvmState) (hsel : CallsSelector st selSwapAForB)
    (h : postState? (entrypoint st) = some st') :
    (st.storage slotReserveA).toNat * (st.storage slotReserveB).toNat ≤
      (st'.storage slotReserveA).toNat * (st'.storage slotReserveB).toNat := by
  obtain ⟨hsz4, hs⟩ := hsel
  amm_src [hsz4, hs] at h
  generalize UInt256.readWordAt st.env.calldata (UInt256.toNat 4) = dx at h
  generalize st.storage 0 = rA at h ⊢
  generalize st.storage 1 = rB at h ⊢
  swap_k_proof h dx rA rB with core then exact core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Source level: the same for `swapBForA`. -/
theorem entrypoint_swapBForA_k (st st' : EvmState) (hsel : CallsSelector st selSwapBForA)
    (h : postState? (entrypoint st) = some st') :
    (st.storage slotReserveA).toNat * (st.storage slotReserveB).toNat ≤
      (st'.storage slotReserveA).toNat * (st'.storage slotReserveB).toNat := by
  obtain ⟨hsz4, hs⟩ := hsel
  amm_src [hsz4, hs] at h
  generalize UInt256.readWordAt st.env.calldata (UInt256.toNat 4) = dx at h
  generalize st.storage 0 = rA at h ⊢
  generalize st.storage 1 = rB at h ⊢
  swap_k_proof h dx rB rA with core then
    rw [Nat.mul_comm rA.toNat, Nat.mul_comm (UInt256.sub _ _).toNat]
    exact core

-- ============================================================================
-- The same statements, about executing the deployed bytes
--
-- `callResult Certified.runtime st n` is the machine after `n` steps of running the
-- runtime bytecode on the call described by `st`.
-- ============================================================================

/-- Every call to the deployed pool halts (in the gas-free model). -/
theorem onchain_halts (st : EvmState) :
    ∃ n, (callResult Certified.runtime st n).halted.isSome = true :=
  bytecode_refines_source.halts st

/-- If the deployed bytes return, the source `entrypoint` did not revert, and the storage
    the bytes leave behind is the storage the source computes. -/
theorem onchain_returned (st : EvmState) (n : Nat) (data : ByteArray)
    (hret : (callResult Certified.runtime st n).halted = some (.returned data)) :
    ∃ st', postState? (entrypoint st) = some st' ∧
      (callResult Certified.runtime st n).storage = st'.storage := by
  have hh : (callResult Certified.runtime st n).halted.isSome = true := by rw [hret]; rfl
  have h := bytecode_refines_source.halted_eq st n hh
  cases hE : entrypoint st with
  | ok u st' => rw [hE] at h; exact ⟨st', rfl, h.2.1⟩
  | ret d st' => rw [hE] at h; exact ⟨st', rfl, h.2.1⟩
  | revert d st' =>
    rw [hE] at h
    have hrev := h.1
    rw [hret] at hrev
    simp at hrev

/-- **Constant-product invariant on the deployed bytes.** Whenever a call to `swapAForB`
    returns, `reserveA * reserveB` (as integers) is at least what it was before the call.
    This holds for every caller, every argument and every prior state. -/
theorem onchain_swapAForB_k (st : EvmState) (hsel : CallsSelector st selSwapAForB)
    (n : Nat) (data : ByteArray)
    (hret : (callResult Certified.runtime st n).halted = some (.returned data)) :
    (st.storage slotReserveA).toNat * (st.storage slotReserveB).toNat ≤
      ((callResult Certified.runtime st n).storage slotReserveA).toNat *
        ((callResult Certified.runtime st n).storage slotReserveB).toNat := by
  obtain ⟨st', hsrc, hst⟩ := onchain_returned st n data hret
  rw [hst]
  exact entrypoint_swapAForB_k st st' hsel hsrc

/-- The same for `swapBForA`. -/
theorem onchain_swapBForA_k (st : EvmState) (hsel : CallsSelector st selSwapBForA)
    (n : Nat) (data : ByteArray)
    (hret : (callResult Certified.runtime st n).halted = some (.returned data)) :
    (st.storage slotReserveA).toNat * (st.storage slotReserveB).toNat ≤
      ((callResult Certified.runtime st n).storage slotReserveA).toNat *
        ((callResult Certified.runtime st n).storage slotReserveB).toNat := by
  obtain ⟨st', hsrc, hst⟩ := onchain_returned st n data hret
  rw [hst]
  exact entrypoint_swapBForA_k st st' hsel hsrc

end Examples.Amm
