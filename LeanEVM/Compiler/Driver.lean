/-
  LeanEVM.Compiler.Driver — End-to-end native Lean 4 → Base Denim EVM compilation driver.

  Pipeline:
    Stage 1: LCNF Mono → EvmIR (`Lower.lowerEntrypoint`)
    Stage 2: Fixed-point SSA optimization (`Optimize.optimizeProgramWithCert`)
    Stage 3: Base Denim EIP-8024 Stackification & CodeGen (`Stackify`, `CodeGen`)
    Stage 4: Optional Peephole optimization (`EVM.peepholeOptimize`, skipped by `--certify`)
    Stage 5: Deterministic fixed-point bytecode assembly + deployment initcode wrapper
-/
import Lean
import LeanEVM.EVM.ISA
import LeanEVM.EVM.Bytecode
import LeanEVM.EVM.Peephole
import LeanEVM.Compiler.IR
import LeanEVM.Compiler.Lower
import LeanEVM.Compiler.Optimize
import LeanEVM.Compiler.Stackify
import LeanEVM.Compiler.CodeGen
import LeanEVM.Compiler.Validate

namespace LeanEVM.Compiler

open Lean
open LeanEVM.EVM

structure CompileOptions where
  dumpIR : Bool := false
  dumpAsm : Bool := false
  initOwnerSlot? : Option Nat := none
  deriving Repr

structure CompileResult where
  entryName : String
  runtimeBytes : ByteArray
  initBytes : ByteArray
  insns : Array Insn
  insnCount : Nat
  runtimeSize : Nat
  initSize : Nat
  blockCount : Nat
  optStepsCount : Nat
  maxScratchBytes : Nat := 96
  heapBytes : Nat := 0
  rawIrDump : String := ""
  optIrDump : String := ""
  asmDump : String := ""

def CompileResult.formatStats (r : CompileResult) : String :=
  s!"lean-evm compiled '{r.entryName}' (target: Base Denim / Amsterdam)\n" ++
  s!"  blocks       : {r.blockCount}\n" ++
  s!"  opt steps    : {r.optStepsCount}\n" ++
  s!"  instructions : {r.insnCount}\n" ++
  s!"  runtime size : {r.runtimeSize} bytes (EIP-7954 limit: {maxRuntimeCodeSize} B)\n" ++
  s!"  initcode size: {r.initSize} bytes (EIP-7954 limit: {maxInitCodeSize} B)\n" ++
  s!"  scratchpad   : ≤ {r.maxScratchBytes} bytes (static)\n" ++
  s!"  runtime heap : {r.heapBytes} bytes"

private def formatInsnsDump (insns : Array Insn) : String := Id.run do
  let mut lines : Array String := #[]
  let mut pc : Nat := 0
  for i in insns do
    let pcHex := String.ofList (Nat.toDigits 16 pc)
    lines := lines.push s!"  0x{pcHex}: {i.format}"
    pc := pc + i.byteSize
  return String.intercalate "\n" lines.toList

/-- Standard compilation pipeline (runs uncertified peephole optimization after certified CodeGen). -/
def compileEntrypoint (env : Environment) (declName : Name) (opts : CompileOptions := {}) :
    Except String CompileResult := do
  -- Stage 1: LCNF Mono -> EvmIR
  let rawProg ← lowerEntrypoint env declName
  if !certifyLoweredProg rawProg then
    throw "Stage 1b validation failed: lowered EvmIR is ill-formed"
  -- Stage 2: Fixed-point SSA optimization
  let (optProg, optCert) := optimizeProgramWithCert rawProg
  if !validateOptProgram rawProg optProg optCert then
    throw "Stage 2 validation failed: SSA optimization certificate rejected"
  -- Stage 3: Base Denim EIP-8024 Stackification & CodeGen
  let plan := computeStackPlan optProg.entry
  let compiled ← compileFunc optProg.entry plan
  if !validateProgramRefinement optProg plan compiled then
    throw "Stage 3 validation failed: stackification/codegen refinement rejected"
  -- Stage 4: Optional peephole optimization (uncertified)
  let rawAsm := compiled.toAsm
  let optAsm := peepholeOptimize rawAsm
  -- Stage 5: Deterministic Base Denim bytecode assembly & initcode wrapper
  let (runtimeBytes, insns) ← assembleRuntime optAsm
  let initBytes := wrapInitcode runtimeBytes opts.initOwnerSlot?
  if !validateEvmBytecode runtimeBytes initBytes opts.initOwnerSlot? then
    throw "Stage 5 validation failed: emitted bytecode failed Base Denim legality checks"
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
    asmDump := if opts.dumpAsm then formatInsnsDump insns else ""
  }

end LeanEVM.Compiler
