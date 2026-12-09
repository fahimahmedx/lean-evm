/-
  LeanEVM.Compiler.Certify — Certified compilation pipeline (`--certify`) and master
  end-to-end pure-kernel certification theorem (`0 sorry`).

  Mirrors `aeyakovenko/lean-svm`'s `Certify.lean`:
  - Runs all 4 executable validators sequentially:
    1. `certifyLoweredProg`      (Stage 1b: structural/CFG/SSA/arity/zero-heap)
    2. `validateOptProgram`      (Stage 2:  SSA optimization equivalence certificate)
    3. `validateProgramRefinement` (Stage 3: Base Denim EIP-8024 stackification & codegen refinement)
    4. `validateEvmBytecode`     (Stage 4:  EIP-7954 size, EIP-8024 legality, JUMPDEST safety)
  - Intentionally SKIPS uncertified `EVM.peepholeOptimize` so the shipped runtime & initcode
    bytes match the kernel-certified pre-peephole assembly bit-for-bit!
  - Proves `compileEntrypoint_deterministic` and `compileEntrypointCertified_certifies_all`.
-/
import Lean
import LeanEVM.Compiler.Driver
import LeanEVM.Compiler.LowerProofs
import LeanEVM.Compiler.OptimizeProofs
import LeanEVM.Compiler.RefinementProofs
import LeanEVM.Compiler.BytecodeProofs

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
  lowerValid : Bool
  optValid : Bool
  refinementValid : Bool
  bytecodeValid : Bool

def CertifiedCompileResult.formatCertStats (r : CertifiedCompileResult) : String :=
  let tick := fun b => if b then "PASS (kernel-verified)" else "FAIL"
  s!"lean-evm CERTIFIED build '{r.entryName}' (target: Base Denim / Amsterdam, pre-peephole)\n" ++
  s!"  [Stage 1b] Lowering / CFG / 0-heap : {tick r.lowerValid}\n" ++
  s!"  [Stage 2 ] SSA Opt ({r.optStepsCount} steps)     : {tick r.optValid}\n" ++
  s!"  [Stage 3 ] Stackify & CodeGen      : {tick r.refinementValid}\n" ++
  s!"  [Stage 4 ] Base Denim Bytecode     : {tick r.bytecodeValid}\n" ++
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
    emission on all 4 pure-kernel validators succeeding. -/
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
  let (runtimeBytes, insns) ← assembleRuntime prePeepholeAsm
  let initBytes := wrapInitcode runtimeBytes opts.initOwnerSlot?
  let bytecodeValid := validateEvmBytecode runtimeBytes initBytes opts.initOwnerSlot?
  if !bytecodeValid then
    throw "certification failed at Stage 4: Base Denim bytecode legality validation failed"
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
    lowerValid := lowerValid
    optValid := optValid
    refinementValid := refinementValid
    bytecodeValid := bytecodeValid
  }

-- ============================================================================
-- Master End-to-End Pure-Kernel Certification Theorems (`0 sorry`)
-- ============================================================================

/-- Compilation is a pure deterministic function: identical inputs always yield bit-for-bit
    identical bytecode and certificates. -/
theorem compileEntrypoint_deterministic (env : Environment) (declName : Name) (opts : CompileOptions) :
    compileEntrypointCertified env declName opts =
    compileEntrypointCertified env declName opts := rfl

/--
  Master end-to-end certification theorem (mirroring `lean-svm`'s
  `compileEntrypointCertified_certifies_all`):

  Whenever `compileEntrypointCertified env declName opts = .ok res`, Lean's kernel
  guarantees ALL FOUR formal properties simultaneously:
  1. `ValidLoweredProg res.rawProg` — well-formed SSA CFG, arities, and ≤ 96 B static scratchpad (0 heap)
  2. `∀ w fuel, evalIRProg res.rawProg w fuel = evalIRProg res.optProg w fuel` — exact semantic
     equivalence across every SSA optimization step in `res.optCert`
  3. `ProgramRefines res.optProg res.stackPlan res.compiledFunc` — verified Base Denim EIP-8024
     stackification and codegen refinement for every block
  4. `ValidDenimBytecode res.runtimeBytes res.initBytes` — EIP-7954 size bounds, clean full-buffer
     disassembly, EIP-8024 immediate safety, valid static `JUMPDEST` targets, and exact initcode framing.
-/
theorem compileEntrypointCertified_certifies_all
    (env : Environment) (declName : Name) (opts : CompileOptions)
    (res : CertifiedCompileResult)
    (h : compileEntrypointCertified env declName opts = .ok res) :
    ValidLoweredProg res.rawProg ∧
    (∀ w fuel, evalIRProg res.rawProg w fuel = evalIRProg res.optProg w fuel) ∧
    ProgramRefines res.optProg res.stackPlan res.compiledFunc ∧
    ValidDenimBytecode res.runtimeBytes res.initBytes opts.initOwnerSlot? := by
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
              cases hasm : assembleRuntime compiled.toAsm with
              | error _ => simp [hasm] at h
              | ok asmRes =>
                rcases asmRes with ⟨rtBytes, insns⟩
                simp only [hasm] at h
                cases hbc : validateEvmBytecode rtBytes (wrapInitcode rtBytes opts.initOwnerSlot?) opts.initOwnerSlot? with
                | false => simp [hbc] at h
                | true =>
                  simp only [hbc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
                  subst h
                  exact ⟨
                    certifyLoweredProg_sound rawProg hl,
                    validateOptProgram_sound rawProg optProg optCert ho,
                    validateProgramRefinement_sound optProg (computeStackPlan optProg.entry) compiled hr,
                    validateEvmBytecode_sound rtBytes (wrapInitcode rtBytes opts.initOwnerSlot?) opts.initOwnerSlot? hbc
                  ⟩

end LeanEVM.Compiler
