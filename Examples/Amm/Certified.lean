/-
  Examples.Amm.Certified — The constant-product AMM, verified down to its deployed bytes.

  Same structure as `Examples/Counter/Certified.lean` and `Examples/ERC20/Certified.lean`,
  with one addition. `addLiquidity` takes an integer square root (`Math.isqrt`), which
  compiles to a loop. Symbolic execution cannot unroll a loop whose trip count depends on
  the input, so the loop is summarised first (`loop_exit`), by induction on the same measure
  that makes `Math.isqrtLoop` terminate, and the summary is used when execution reaches it.

  The loop lemmas name the block and register numbers of the compiled IR (B195, v463, …).
  They are checked against `Certified.ir` like everything else, so a compiler change that
  renumbers them makes this file fail to build rather than silently prove something else.
-/
import Examples.Amm
import LeanEVM.Compiler.Reify
import LeanEVM.Compiler.SourceRefinement
import LeanEVM.Verify

namespace Examples.Amm

open LeanEVM LeanEVM.Compiler LeanEVM.EVM LeanEVM.Runtime LeanEVM.ABI LeanEVM.Math
open LeanEVM.Verify

certified_contract Certified := Examples.Amm.entrypoint

-- The selectors and event topics, each evaluated by the kernel (Keccak-256 included).
-- One theorem per constant: the kernel keeps every intermediate term of a declaration
-- alive until it is done, so hashing them all in one declaration needs over 20 GB.
theorem selGetReserves_val : selGetReserves = 0x0902f1ac := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selTotalShares_val : selTotalShares = 0x3a98ef39 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selSharesOf_val : selSharesOf = 0xf5eb42dc := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selQuoteAForB_val : selQuoteAForB = 0xd959d269 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selAddLiquidity_val : selAddLiquidity = 0x9cd441da := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selRemoveLiquidity_val : selRemoveLiquidity = 0x9c8f9f23 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selSwapAForB_val : selSwapAForB = 0x553a1db7 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selSwapBForA_val : selSwapBForA = 0x5938c86b := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicMint_val :
    topicMint = 0x4c209b5fc8ad50758f13e2e1088ba56a560dff690a1c6fef26394f4c03821c4f := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicBurn_val :
    topicBurn = 0x49995e5dd6158cf69ad3e9777c46755a1a826a446c6416992167462dad033b2a := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicSwap_val :
    topicSwap = 0x5620e542b9ce6a03dbe5af2c6483e766af6c96439562b26a0dcd2edd7099524b := by
  set_option maxRecDepth 100000 in decide +kernel

/-- All of the above, in the order the proofs below destructure them. -/
theorem const_vals :
    selGetReserves = 0x0902f1ac ∧
    selTotalShares = 0x3a98ef39 ∧
    selSharesOf = 0xf5eb42dc ∧
    selQuoteAForB = 0xd959d269 ∧
    selAddLiquidity = 0x9cd441da ∧
    selRemoveLiquidity = 0x9c8f9f23 ∧
    selSwapAForB = 0x553a1db7 ∧
    selSwapBForA = 0x5938c86b ∧
    topicMint = 0x4c209b5fc8ad50758f13e2e1088ba56a560dff690a1c6fef26394f4c03821c4f ∧
    topicBurn = 0x49995e5dd6158cf69ad3e9777c46755a1a826a446c6416992167462dad033b2a ∧
    topicSwap = 0x5620e542b9ce6a03dbe5af2c6483e766af6c96439562b26a0dcd2edd7099524b :=
  ⟨selGetReserves_val, selTotalShares_val, selSharesOf_val, selQuoteAForB_val,
   selAddLiquidity_val, selRemoveLiquidity_val, selSwapAForB_val, selSwapBForA_val,
   topicMint_val, topicBurn_val, topicSwap_val⟩

/-- The selector word of the call described by `st`. -/
local macro "selOf(" st:term ")" : term =>
  `(UInt256.shr 224 (UInt256.readWordAt (EvmState.env $st).calldata (UInt256.toNat 0)))

/-- Symbolically execute the compiled IR and the source `entrypoint`, given what is known
    about the call. -/
local macro "amm_symex" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := const_vals
    ir_symex [entrypoint, doGetReserves, doTotalShares, doSharesOf, doQuoteAForB, doAddLiquidity,
      doRemoveLiquidity, doSwapAForB, doSwapBForA, computeSwapOut,
      slotReserveA, slotReserveB, slotTotalShares, slotShares, feeNum, feeDen,
      errZeroAmount, errEmptyPool, errZeroShares, errInsufficientShares, errSlippage,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      errOverflow, errUnderflow, errDivZero, $hs,*]))


-- ============================================================================
-- The square-root loop
--
-- `Math.isqrtLoop` compiles to two basic blocks:
--
--   B195(v463, v464, v465):  v467 := lt(v465, v464);  br v467 ? B197() : B198()
--   B197():  v471 := shr(1, add(div(v463, v465), v465));  jmp B195(v463, v465, v471)
--
-- with `(v463, v464, v465) = (y, z, x)`. Symbolic execution cannot run a loop whose trip
-- count depends on the input, so the loop is summarised once, by induction, and the
-- summary is used as a rewrite rule when execution reaches B195.
-- ============================================================================

/-- Number of trips round the loop from `(y, z, x)`: the recursion of `Math.isqrtLoop`. -/
def loopIters (y z x : UInt256) : Nat :=
  if _h : UInt256.lt x z = true then
    loopIters y x (UInt256.shr 1 (UInt256.add (UInt256.div y x) x)) + 1
  else
    0
termination_by z.val.toNat
decreasing_by
  simp [UInt256.lt, BitVec.lt_def] at _h
  exact _h

/-- Registers after one trip round the loop: B195 with the branch taken, B197, and the jump
    back to B195. -/
def loopBody (ρ : RegEnv) : RegEnv :=
  ((((((((ρ.set 467 1).set 468 1).set 469 (UInt256.div (ρ 463) (ρ 465))).set 470
      (UInt256.add (UInt256.div (ρ 463) (ρ 465)) (ρ 465))).set 471
      (UInt256.shr 1 (UInt256.add (UInt256.div (ρ 463) (ρ 465)) (ρ 465)))).set 463 (ρ 463)).set 464
      (ρ 465)).set 465 (UInt256.shr 1 (UInt256.add (UInt256.div (ρ 463) (ρ 465)) (ρ 465))))

theorem loopBody_463 (ρ : RegEnv) : loopBody ρ 463 = ρ 463 := by
  simp [loopBody, RegEnv.set]

theorem loopBody_464 (ρ : RegEnv) : loopBody ρ 464 = ρ 465 := by
  simp [loopBody, RegEnv.set]

theorem loopBody_465 (ρ : RegEnv) :
    loopBody ρ 465 = UInt256.shr 1 (UInt256.add (UInt256.div (ρ 463) (ρ 465)) (ρ 465)) := by
  simp [loopBody, RegEnv.set]

/-- Registers when the loop exits to B198. -/
def loopExit (ρ : RegEnv) : RegEnv :=
  if _h : UInt256.lt (ρ 465) (ρ 464) = true then loopExit (loopBody ρ) else ρ.set 467 0
termination_by (ρ 464).val.toNat
decreasing_by
  rw [loopBody_464]
  simp [UInt256.lt, BitVec.lt_def] at _h
  exact _h

set_option maxRecDepth 100000 in
/-- **Loop summary.** Entering B195 with enough fuel for the loop to finish is the same as
    entering B198 with the registers `loopExit` describes. -/
theorem loop_exit (w : IRWorld) (ρ : RegEnv) (n : Nat)
    (h : 2 * loopIters (ρ 463) (ρ 464) (ρ 465) + 1 ≤ n) :
    evalIRFunc Certified.ir.entry 195 ρ w n =
      evalIRFunc Certified.ir.entry 198 (loopExit ρ) w
        (n - (2 * loopIters (ρ 463) (ρ 464) (ρ 465) + 1)) := by
  induction ρ using loopExit.induct generalizing n with
  | case1 ρ hlt ih =>
    have hit : loopIters (ρ 463) (ρ 464) (ρ 465) =
        loopIters (loopBody ρ 463) (loopBody ρ 464) (loopBody ρ 465) + 1 := by
      rw [loopIters, dite_eq_left hlt, loopBody_463, loopBody_464, loopBody_465]
    have hex : loopExit ρ = loopExit (loopBody ρ) := by rw [loopExit, dite_eq_left hlt]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : 2 * loopIters (loopBody ρ 463) (loopBody ρ 464) (loopBody ρ 465) + 1 ≤ m := by omega
    rw [hex, hit]
    have hfuel : m + 2 - (2 * (loopIters (loopBody ρ 463) (loopBody ρ 464) (loopBody ρ 465) + 1) + 1) =
        m - (2 * loopIters (loopBody ρ 463) (loopBody ρ 464) (loopBody ρ 465) + 1) := by omega
    rw [hfuel, ← ih m hm]
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [ir_sem, Certified.block_195, Certified.block_197, hlt, loopBody,
       Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ofBool_true]
  | case2 ρ hlt =>
    have hit : loopIters (ρ 463) (ρ 464) (ρ 465) = 0 := by rw [loopIters, dite_eq_right hlt]
    have hex : loopExit ρ = ρ.set 467 0 := by rw [loopExit, dite_eq_right hlt]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf : UInt256.lt (ρ 465) (ρ 464) = false := by simpa using hlt
    rw [hex, hit]
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [ir_sem, Certified.block_195, Certified.block_198, hf,
       Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ofBool_false, Nat.add_sub_cancel,
       Nat.mul_zero, Nat.zero_add]

/-- The loop leaves `Math.isqrtLoop y z x` in `v464`. -/
theorem loopExit_result (ρ : RegEnv) :
    loopExit ρ 464 = isqrtLoop (ρ 463) (ρ 464) (ρ 465) := by
  induction ρ using loopExit.induct with
  | case1 ρ hlt ih =>
    rw [loopExit, dite_eq_left hlt, ih, loopBody_463, loopBody_464, loopBody_465]
    conv => rhs; rw [isqrtLoop, dite_eq_left hlt]
  | case2 ρ hlt =>
    rw [loopExit, dite_eq_right hlt, isqrtLoop, dite_eq_right hlt]
    simp [RegEnv.set]

/-- The loop writes only its own registers. -/
theorem loopExit_frame (ρ : RegEnv) (k : VReg)
    (hk : (k == 463 || k == 464 || k == 465 || k == 467 || k == 468 || k == 469 || k == 470
      || k == 471) = false) :
    loopExit ρ k = ρ k := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := hk
  induction ρ using loopExit.induct with
  | case1 ρ hlt ih =>
    rw [loopExit, dite_eq_left hlt, ih]
    simp [loopBody, RegEnv.set, k1, k2, k3, k4, k5, k6, k7, k8]
  | case2 ρ hlt =>
    rw [loopExit, dite_eq_right hlt]
    simp [RegEnv.set, k4]

/-- The loop runs at most `z` times: `z` strictly decreases on every trip. -/
theorem loopIters_le (y z x : UInt256) : loopIters y z x ≤ z.val.toNat := by
  induction z, x using loopIters.induct y with
  | case1 z x hlt ih =>
    rw [loopIters, dite_eq_left hlt]
    have : x.val.toNat < z.val.toNat := by simpa [UInt256.lt, BitVec.lt_def] using hlt
    omega
  | case2 z x hlt =>
    rw [loopIters, dite_eq_right hlt]
    omega

/-- More fuel than the loop can use from any state. -/
def loopFuel : Nat := 2 ^ 257 + 1

/-- The loop summary, in the form symbolic execution uses: any fuel `loopFuel + c` gets
    through the loop with `c` (and more) to spare. -/
theorem loop_exit_fuel (w : IRWorld) (ρ : RegEnv) (c : Nat) :
    evalIRFunc Certified.ir.entry 195 ρ w (loopFuel + c) =
      evalIRFunc Certified.ir.entry 198 (loopExit ρ) w
        (loopFuel - (2 * loopIters (ρ 463) (ρ 464) (ρ 465) + 1) + c) := by
  have hle := loopIters_le (ρ 463) (ρ 464) (ρ 465)
  have hz := (ρ 464).val.isLt
  have hb : 2 * loopIters (ρ 463) (ρ 464) (ρ 465) + 1 ≤ loopFuel := by
    unfold loopFuel; omega
  rw [loop_exit w ρ (loopFuel + c) (by omega)]
  congr 1
  omega

/-- `amountA`, the first argument of `addLiquidity`. -/
local macro "amtA(" st:term ")" : term =>
  `(UInt256.readWordAt (EvmState.env $st).calldata (UInt256.toNat 4))

/-- `amountB`, the second argument of `addLiquidity`. -/
local macro "amtB(" st:term ")" : term =>
  `(UInt256.readWordAt (EvmState.env $st).calldata (UInt256.toNat 36))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `addLiquidity`: the one selector whose code contains the loop. The value-level branches
    of the source (`isqrt`'s small cases, `min256`) are split by hand so that both sides
    reduce to the same tree. -/
theorem case_addLiquidity (st : EvmState) (c : selOf(st) = 0x9cd441da) :
    evalIRProg Certified.ir (worldOf st) (loopFuel + 128) = stepOutcome (entrypoint st) := by
  by_cases hA : UInt256.isZero amtA(st) = true
  · amm_symex [c, hA]
  by_cases hB : UInt256.isZero amtB(st) = true
  · amm_symex [c, hA, hB]
  by_cases hts : UInt256.isZero (st.storage 2) = true
  · by_cases hgt : UInt256.gt (UInt256.mul amtA(st) amtB(st)) 3 = true
    · amm_symex [c, hA, hB, hts, hgt, Math.isqrt, ↓loop_exit_fuel, loopExit_result, loopExit_frame,
        Bool.or_false, Bool.or_self]
    · by_cases hY : UInt256.isZero (UInt256.mul amtA(st) amtB(st)) = true
      · amm_symex [c, hA, hB, hts, hgt, hY, Math.isqrt]
      · amm_symex [c, hA, hB, hts, hgt, hY, Math.isqrt]
  · by_cases hmin : UInt256.gt (UInt256.div (UInt256.mul amtA(st) (st.storage 2)) (st.storage 0))
        (UInt256.div (UInt256.mul amtB(st) (st.storage 2)) (st.storage 1)) = true
    · amm_symex [c, hA, hB, hts, hmin, Math.min256]
    · amm_symex [c, hA, hB, hts, hmin, Math.min256]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The compiled IR computes exactly what the Lean `entrypoint` computes. -/
theorem ir_refines_source : IRRefinesSource entrypoint Certified.ir := by
  intro st
  by_cases cAdd : selOf(st) = 0x9cd441da
  · exact ⟨loopFuel + 128, case_addLiquidity st cAdd⟩
  refine ⟨128, ?_⟩
  by_cases c1 : selOf(st) = 0x553a1db7  -- swapAForB
  · amm_symex [c1]
  by_cases c2 : selOf(st) = 0x5938c86b  -- swapBForA
  · amm_symex [c2]
  by_cases c3 : selOf(st) = 0x0902f1ac  -- getReserves
  · amm_symex [c3]
  by_cases c4 : selOf(st) = 0x9c8f9f23  -- removeLiquidity
  · amm_symex [c4]
  by_cases c5 : selOf(st) = 0xd959d269  -- quoteAForB
  · amm_symex [c5]
  by_cases c6 : selOf(st) = 0x3a98ef39  -- totalShares
  · amm_symex [c6]
  by_cases c7 : selOf(st) = 0xf5eb42dc  -- sharesOf
  · amm_symex [c7]
  -- no selector matches
  have dAdd := UInt256.eq_false_of_ne cAdd
  have d1 := UInt256.eq_false_of_ne c1
  have d2 := UInt256.eq_false_of_ne c2
  have d3 := UInt256.eq_false_of_ne c3
  have d4 := UInt256.eq_false_of_ne c4
  have d5 := UInt256.eq_false_of_ne c5
  have d6 := UInt256.eq_false_of_ne c6
  have d7 := UInt256.eq_false_of_ne c7
  amm_symex [dAdd, d1, d2, d3, d4, d5, d6, d7]

/-- **End to end.** Executing the AMM's runtime bytecode on any call does what the Lean
    source `entrypoint` says: same return or revert data, same storage, same logs. -/
theorem bytecode_refines_source : BytecodeRefinesSource entrypoint Certified.runtime :=
  Compiler.bytecode_refines_source ir_refines_source Certified.bytecode_refines_ir

end Examples.Amm
