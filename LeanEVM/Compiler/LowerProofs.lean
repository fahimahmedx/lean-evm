/-
  LeanEVM.Compiler.LowerProofs — Pure-kernel soundness theorems for Stage 1b post-lowering
  structural, CFG, arity, and zero-heap validation (`0 sorry`).
-/
import LeanEVM.Compiler.Validate

namespace LeanEVM.Compiler

/-- Semantic well-formedness specification of a lowered `EvmIR` program. -/
structure ValidLoweredProg (p : IRProg) : Prop where
  uniqueBlockIds : (p.entry.blocks.map (·.id)).Nodup
  entryBlockExists : ∃ eb, p.entry.findBlock? p.entry.entry = some eb ∧ eb.params = []
  zeroHeapScratchBound : p.entry.maxScratchBytes ≤ 96
  allStmtsWellFormed : ∀ b ∈ p.entry.blocks, ∀ s ∈ b.stmts, checkStmtWF s = true
  allTermsWellFormed : ∀ b ∈ p.entry.blocks, checkTermWF p.entry b.term = true

/-- Pure-kernel soundness theorem for Stage 1b (`certifyLoweredProg`). -/
theorem certifyLoweredProg_sound (p : IRProg) (h : certifyLoweredProg p = true) :
    ValidLoweredProg p := by
  unfold certifyLoweredProg checkFuncWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨huniq, hentry⟩, hscratch⟩, hblocks⟩
  refine {
    uniqueBlockIds := huniq
    entryBlockExists := ?_
    zeroHeapScratchBound := hscratch
    allStmtsWellFormed := fun b hb s hs => (hblocks b hb).1 s hs
    allTermsWellFormed := fun b hb => (hblocks b hb).2
  }
  cases hfind : p.entry.findBlock? p.entry.entry with
  | none => simp [hfind] at hentry
  | some eb =>
    simp only [hfind, List.isEmpty_iff] at hentry
    exact ⟨eb, rfl, hentry⟩

end LeanEVM.Compiler
