/-
  LeanEVM.Compiler.Certify — Certified compilation pipeline (`--certify`) and master
  end-to-end pure-kernel certification theorem (`0 sorry`).

  Runs five executable validators and gates emission on all of them:
    1. `certifyLoweredProg`        (Stage 1b: structural/CFG/arity/zero-heap)
    2. `validateOptProgram`        (Stage 2:  SSA optimization equivalence certificate)
    3. `validateProgramRefinement` (Stage 3:  stackification & codegen, per block)
    4. `validateEvmBytecode`       (Stage 4:  EIP-7954 size, EIP-8024 legality, JUMPDEST safety)
    5. `validateLayout`            (Stage 5:  the emitted bytes contain every block where the
                                               assembler says, and every jump target resolves)

  Stages 2, 3 and 5 compose into a single semantic statement about the emitted bytes,
  `compileEntrypointCertified_bytecode_refines`: executing `runtimeBytes` realises the
  outcome of the lowered IR program on every world.

  The uncertified `EVM.peepholeOptimize` is skipped, so the shipped bytes are exactly the
  bytes the validators saw.
-/
import Lean
import LeanEVM.Compiler.Driver
import LeanEVM.Compiler.LowerProofs
import LeanEVM.Compiler.OptimizeProofs
import LeanEVM.Compiler.RefinementProofs
import LeanEVM.Compiler.BytecodeProofs
import LeanEVM.Compiler.EndToEnd

namespace LeanEVM.Compiler

open Lean
open LeanEVM.EVM

/-- Certified compilation output carrying all intermediate IRs, plans, and certificates. -/
structure CertifiedCompileResult extends CompileResult where
  rawProg : IRProg
  optProg : IRProg
  optCert : OptProgramCert
  stackPlan : StackPlan
  compiledFunc : CompiledFunc
  layoutCert : LayoutCert
  lowerValid : Bool
  optValid : Bool
  refinementValid : Bool
  bytecodeValid : Bool
  layoutValid : Bool

def CertifiedCompileResult.formatCertStats (r : CertifiedCompileResult) : String :=
  -- The validators ran here as compiled code. Their soundness theorems are kernel-checked;
  -- this particular run is not. `certified_contract` re-runs them inside the kernel.
  let tick := fun b => if b then "PASS" else "FAIL"
  s!"lean-evm CERTIFIED build '{r.entryName}' (target: Base Denim / Amsterdam, pre-peephole)\n" ++
  s!"  validators executed natively; use `certified_contract` for a kernel-checked theorem\n" ++
  s!"  [Stage 1b] Lowering / CFG / 0-heap : {tick r.lowerValid}\n" ++
  s!"  [Stage 2 ] SSA Opt ({r.optStepsCount} steps)     : {tick r.optValid}\n" ++
  s!"  [Stage 3 ] Stackify & CodeGen      : {tick r.refinementValid}\n" ++
  s!"  [Stage 4 ] Base Denim Bytecode     : {tick r.bytecodeValid}\n" ++
  s!"  [Stage 5 ] Byte layout & jump targets: {tick r.layoutValid}\n" ++
  s!"  blocks       : {r.blockCount}\n" ++
  s!"  instructions : {r.insnCount}\n" ++
  s!"  runtime size : {r.runtimeSize} bytes (EIP-7954 limit: {maxRuntimeCodeSize} B)\n" ++
  s!"  initcode size: {r.initSize} bytes (EIP-7954 limit: {maxInitCodeSize} B)\n" ++
  s!"  scratchpad   : ≤ {r.maxScratchBytes} bytes (static)\n" ++
  s!"  runtime heap : {r.heapBytes} bytes"

private def formatCertInsnsDump (insns : Array Insn) : String := Id.run do
  let mut lines : Array String := #[]
  let mut pc : Nat := 0
  for i in insns do
    let pcHex := String.ofList (Nat.toDigits 16 pc)
    lines := lines.push s!"  0x{pcHex}: {i.format}"
    pc := pc + i.byteSize
  return String.intercalate "\n" lines.toList

/-- Certified compilation pipeline (`--certify`): skips uncertified peepholes and gates
    emission on all 5 validators succeeding. -/
def compileEntrypointCertified (env : Environment) (declName : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult := do
  -- Stage 1: LCNF Mono -> EvmIR
  let rawProg ← lowerEntrypoint env declName
  -- Stage 1b: Post-lowering structural & zero-heap validation
  let lowerValid := certifyLoweredProg rawProg
  if !lowerValid then
    throw "certification failed at Stage 1b: lowered EvmIR failed well-formedness/0-heap check"
  -- Stage 2: Fixed-point SSA optimization + certificate validation
  let (optProg, optCert) := optimizeProgramWithCert rawProg
  let optValid := validateOptProgram rawProg optProg optCert
  if !optValid then
    throw "certification failed at Stage 2: SSA optimization certificate validation failed"
  -- Stage 3: Base Denim EIP-8024 Stackification + CodeGen + refinement validation
  let plan := computeStackPlan optProg.entry
  let compiled ← compileFunc optProg.entry plan
  let refinementValid := validateProgramRefinement optProg plan compiled
  if !refinementValid then
    throw "certification failed at Stage 3: Stackify/CodeGen refinement validation failed"
  -- Stage 4: Pre-peephole assembly + Base Denim bytecode legality validation (peephole SKIPPED!)
  let prePeepholeAsm := compiled.toAsm
  let (runtimeBytes, insns, labelWidth, labels) ← assembleRuntimeWithLayout prePeepholeAsm
  let initBytes := wrapInitcode runtimeBytes opts.initOwnerSlot?
  let bytecodeValid := validateEvmBytecode runtimeBytes initBytes opts.initOwnerSlot?
  if !bytecodeValid then
    throw "certification failed at Stage 4: Base Denim bytecode legality validation failed"
  -- Stage 5: Re-decode the emitted bytes against the compiled blocks (assembler untrusted)
  let layoutCert : LayoutCert := { labelWidth := labelWidth, labels := labels }
  let layoutValid := validateLayout compiled runtimeBytes layoutCert
  if !layoutValid then
    throw "certification failed at Stage 5: emitted bytes do not match the validated code layout"
  return {
    entryName := declName.toString
    runtimeBytes := runtimeBytes
    initBytes := initBytes
    insns := insns
    insnCount := insns.size
    runtimeSize := runtimeBytes.size
    initSize := initBytes.size
    blockCount := optProg.entry.blocks.length
    optStepsCount := optCert.steps.length
    maxScratchBytes := optProg.entry.maxScratchBytes
    heapBytes := 0
    rawIrDump := if opts.dumpIR then rawProg.format else ""
    optIrDump := if opts.dumpIR then optProg.format else ""
    asmDump := if opts.dumpAsm then formatCertInsnsDump insns else ""
    rawProg := rawProg
    optProg := optProg
    optCert := optCert
    stackPlan := plan
    compiledFunc := compiled
    layoutCert := layoutCert
    lowerValid := lowerValid
    optValid := optValid
    refinementValid := refinementValid
    bytecodeValid := bytecodeValid
    layoutValid := layoutValid
  }

-- ============================================================================
-- Certification theorems
-- ============================================================================

/-- Everything the five validators establish about a successful certified compile, before
    it is composed into a semantic statement. -/
structure CertifiedFacts (opts : CompileOptions) (res : CertifiedCompileResult) : Prop where
  lowered : ValidLoweredProg res.rawProg
  optEquiv : ∀ w fuel, evalIRProg res.rawProg w fuel = evalIRProg res.optProg w fuel
  refines : ProgramRefines res.optProg res.stackPlan res.compiledFunc
  bytecode : ValidDenimBytecode res.runtimeBytes res.initBytes opts.initOwnerSlot?
  layout : validateLayout res.compiledFunc res.runtimeBytes res.layoutCert = true

/-- A successful certified compile passed every validator. -/
theorem compileEntrypointCertified_facts
    (env : Environment) (declName : Name) (opts : CompileOptions)
    (res : CertifiedCompileResult)
    (h : compileEntrypointCertified env declName opts = .ok res) :
    CertifiedFacts opts res := by
  unfold compileEntrypointCertified at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hlow : lowerEntrypoint env declName with
  | error _ => simp [hlow] at h
  | ok rawProg =>
    simp only [hlow] at h
    cases hl : certifyLoweredProg rawProg with
    | false => simp [hl] at h
    | true =>
      simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hopt : optimizeProgramWithCert rawProg with
      | mk optProg optCert =>
        simp only [hopt] at h
        cases ho : validateOptProgram rawProg optProg optCert with
        | false => simp [ho] at h
        | true =>
          simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hcg : compileFunc optProg.entry (computeStackPlan optProg.entry) with
          | error _ => simp [hcg] at h
          | ok compiled =>
            simp only [hcg] at h
            cases hr : validateProgramRefinement optProg (computeStackPlan optProg.entry) compiled with
            | false => simp [hr] at h
            | true =>
              simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hasm : assembleRuntimeWithLayout compiled.toAsm with
              | error _ => simp [hasm] at h
              | ok asmRes =>
                rcases asmRes with ⟨rtBytes, insns, width, labels⟩
                simp only [hasm] at h
                cases hbc : validateEvmBytecode rtBytes (wrapInitcode rtBytes opts.initOwnerSlot?) opts.initOwnerSlot? with
                | false => simp [hbc] at h
                | true =>
                  simp only [hbc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hlay : validateLayout compiled rtBytes { labelWidth := width, labels := labels } with
                  | false => simp [hlay] at h
                  | true =>
                    simp only [hlay, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
                    subst h
                    exact {
                      lowered := certifyLoweredProg_sound rawProg hl
                      optEquiv := validateOptProgram_sound rawProg optProg optCert ho
                      refines := validateProgramRefinement_sound optProg (computeStackPlan optProg.entry) compiled hr
                      bytecode := validateEvmBytecode_sound rtBytes (wrapInitcode rtBytes opts.initOwnerSlot?) opts.initOwnerSlot? hbc
                      layout := hlay
                    }

/--
  **Certified compilation is semantics-preserving from the lowered IR to the emitted bytes.**

  Whenever `compileEntrypointCertified` succeeds, executing `res.runtimeBytes` on the
  bytecode machine from the initial state of a message call realises exactly the outcome
  `evalIRProg res.rawProg` computes, on every world and for every fuel: the same return or
  revert data and the same storage, transient storage and logs.

  This composes the optimizer equivalence (Stage 2) with the IR → bytecode simulation
  (Stages 3 and 5). What it does not cover is stated in `README.md` under *Trust boundary*:
  the LCNF → IR lowering that produced `res.rawProg`, the fidelity of the EVM model in
  `EVM/Semantics.lean` and `EVM/Exec.lean`, and gas.
-/
theorem compileEntrypointCertified_bytecode_refines
    (env : Environment) (declName : Name) (opts : CompileOptions)
    (res : CertifiedCompileResult)
    (h : compileEntrypointCertified env declName opts = .ok res) :
    BytecodeRefinesIR res.rawProg res.runtimeBytes := by
  have facts := compileEntrypointCertified_facts env declName opts res h
  intro w fuel
  rw [facts.optEquiv w fuel]
  exact bytecode_refines_ir res.optProg res.stackPlan res.compiledFunc res.runtimeBytes
    res.layoutCert facts.refines facts.layout w fuel

/-- The per-stage facts and the composed refinement, in one statement. -/
theorem compileEntrypointCertified_certifies_all
    (env : Environment) (declName : Name) (opts : CompileOptions)
    (res : CertifiedCompileResult)
    (h : compileEntrypointCertified env declName opts = .ok res) :
    ValidLoweredProg res.rawProg ∧
    (∀ w fuel, evalIRProg res.rawProg w fuel = evalIRProg res.optProg w fuel) ∧
    ProgramRefines res.optProg res.stackPlan res.compiledFunc ∧
    ValidDenimBytecode res.runtimeBytes res.initBytes opts.initOwnerSlot? ∧
    BytecodeRefinesIR res.rawProg res.runtimeBytes :=
  have facts := compileEntrypointCertified_facts env declName opts res h
  ⟨facts.lowered, facts.optEquiv, facts.refines, facts.bytecode,
    compileEntrypointCertified_bytecode_refines env declName opts res h⟩

end LeanEVM.Compiler
