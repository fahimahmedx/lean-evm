/-
  LeanEVM.Compiler.CodeGen — Direct `EvmIR` + `StackPlan` → Base Denim EVM Assembly generator.

  Produces both:
  1. `CompiledFunc` (structured per-block, per-statement EVM instruction slices for certified
     translation validation in `Validate.lean` & `RefinementProofs.lean`)
  2. Flattened `Array AsmItem` for deterministic bytecode assembly (`EVM.Bytecode.assembleRuntime`).
-/
import LeanEVM.Compiler.IR
import LeanEVM.Compiler.Stackify
import LeanEVM.EVM.ISA

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM

/-- Structured compiled statement pairing an `IRStmt` with its operand pushes, core opcode(s),
    and optional stack-pruning shuffle, plus the expected post-statement stack layout. -/
structure CompiledStmt where
  stmt : IRStmt
  pushInsns : List Insn
  opInsns : List Insn
  pruneInsns : List Insn
  stackAfter : List VReg
  deriving DecidableEq, Repr, BEq

def CompiledStmt.allInsns (cs : CompiledStmt) : List Insn :=
  cs.pushInsns ++ cs.opInsns ++ cs.pruneInsns

/-- Structured compiled terminator for certified refinement validation. -/
inductive CompiledTerm where
  | jmp (target : BlockId) (targetStack : List VReg) (shuffleInsns : List Insn)
  | br (cond : VReg) (condDupInsn : Insn)
       (thenBlk : BlockId) (thenTargetStack : List VReg) (thenShuffle : List Insn)
       (elseBlk : BlockId) (elseTargetStack : List VReg) (elseShuffle : List Insn)
       (trampolineLabel : Nat)
  | evmReturn (words : List VReg) (insns : List Insn)
  | evmRevert (code? : Option VReg) (insns : List Insn)
  | evmStop (insns : List Insn)
  | unreach (insns : List Insn)
  deriving DecidableEq, Repr, BEq

/-- Structured compiled basic block pairing every `IRStmt` with its exact emitted EVM instructions. -/
structure CompiledBlock where
  id : BlockId
  frameIn : List VReg
  stmts : List CompiledStmt
  stackBeforeTerm : List VReg
  termCode : CompiledTerm
  deriving DecidableEq, Repr, BEq

/-- Structured compiled function (certified unit of code generation). -/
structure CompiledFunc where
  name : String
  entry : BlockId
  blocks : List CompiledBlock
  deriving DecidableEq, Repr, BEq

/-- Emit `DUP`/`DUPN` to push each VReg in `args.reverse` onto `curStack` so `args[0]` ends up on top. -/
def emitPushArgs (curStack : List VReg) (args : List VReg) :
    Except String (List Insn × List VReg) := do
  let mut insns : List Insn := []
  let mut sim := curStack
  for r in args.reverse do
    match findStackIdx? sim r with
    | some idx =>
      let d ← emitDupIdx idx
      insns := insns ++ [d]
      sim := r :: sim
    | none =>
      throw s!"codegen: VReg v{r} not on stack {sim}"
  return (insns, sim)

/-- Emit EVM instructions for a `PureOp` assuming its operands are already on top of stack
    (first operand on top). -/
def emitPureOpInsn : PureOp → List Insn
  | .const v => [Insn.pushWord v]
  | .copy => []  -- operand was already duplicated onto top of stack!
  | .add => [.add] | .sub => [.sub] | .mul => [.mul]
  | .div => [.div] | .sdiv => [.sdiv] | .mod => [.mod] | .smod => [.smod]
  | .addmod => [.addmod] | .mulmod => [.mulmod] | .exp => [.exp] | .signextend => [.signextend]
  | .lt => [.lt] | .gt => [.gt] | .slt => [.slt] | .sgt => [.sgt]
  | .eq => [.eq] | .iszero => [.iszero]
  | .land => [.land] | .lor => [.lor] | .lxor => [.lxor] | .lnot => [.lnot]
  | .byte => [.byte] | .shl => [.shl] | .shr => [.shr] | .sar => [.sar]
  | .clz => [.clz]
  | .address => [.address] | .origin => [.origin] | .caller => [.caller]
  | .callvalue => [.callvalue] | .calldatasize => [.calldatasize] | .calldataload => [.calldataload]
  | .gasprice => [.gasprice] | .timestamp => [.timestamp] | .number => [.number]
  | .chainid => [.chainid] | .selfbalance => [.selfbalance] | .basefee => [.basefee]
  -- keccak1: stack has [a, ...] -> MSTORE(0, a); KECCAK256(0, 32)
  | .keccak1 => [.push0, .mstore, .push 1 32, .push0, .keccak256]
  -- keccak2: stack has [a, b, ...] -> MSTORE(0, a); MSTORE(32, b); KECCAK256(0, 64)
  | .keccak2 => [.push0, .mstore, .push 1 32, .mstore, .push 1 64, .push0, .keccak256]

/-- Emit core opcode sequence for `log` assuming `[dataWords..., topics...]` are on top of stack
    (with `dataWords[0]` on top, followed by `dataWords[1..]`, followed by `topics[0..]`). -/
def emitLogOpInsns (topicCount dataWordCount : Nat) : List Insn :=
  let storeInsns :=
    match dataWordCount with
    | 0 => []
    | 1 => [.push0, .mstore]
    | 2 => [.push0, .mstore, .push 1 32, .mstore]
    | _ => [.push0, .mstore, .push 1 32, .mstore, .push 1 64, .mstore]
  let logOp : Insn := match topicCount with
    | 0 => .log0 | 1 => .log1 | 2 => .log2 | 3 => .log3 | _ => .log4
  storeInsns ++ [Insn.pushWord (UInt256.ofNat (dataWordCount * 32)), .push0, logOp]

/-- Emit core opcode sequence for `evmReturn` assuming `words` are pushed on top of stack
    (`words[0]` on top). -/
def emitReturnOpInsns (wordCount : Nat) : List Insn :=
  let storeInsns :=
    match wordCount with
    | 0 => []
    | 1 => [.push0, .mstore]
    | 2 => [.push0, .mstore, .push 1 32, .mstore]
    | _ => [.push0, .mstore, .push 1 32, .mstore, .push 1 64, .mstore]
  storeInsns ++ [Insn.pushWord (UInt256.ofNat (wordCount * 32)), .push0, .ret]

/-- Emit core opcode sequence for `evmRevert` assuming optional `code` is on top of stack. -/
def emitRevertOpInsns : Option VReg → List Insn
  | some _ => [.push0, .mstore, .push 1 32, .push0, .revert]
  | none => [.push0, .push0, .revert]

/-- Expected core opcode sequence for any `IRStmt` once its operand list is pushed on top. -/
def expectedStmtArgs : IRStmt → List VReg
  | .pureOp _ _ args => args
  | .sload _ slot => [slot]
  | .sstore slot val => [slot, val]
  | .tload _ slot => [slot]
  | .tstore slot val => [slot, val]
  | .log topics dataWords => dataWords ++ topics

def expectedStmtOpInsns : IRStmt → List Insn
  | .pureOp _ op _ => emitPureOpInsn op
  | .sload _ _ => [.sload]
  | .sstore _ _ => [.sstore]
  | .tload _ _ => [.tload]
  | .tstore _ _ => [.tstore]
  | .log topics dataWords => emitLogOpInsns topics.length dataWords.length

def expectedStmtPostStack (curStack : List VReg) : IRStmt → List VReg
  | .pureOp dst _ _ | .sload dst _ | .tload dst _ => dst :: curStack
  | .sstore _ _ | .tstore _ _ | .log _ _ => curStack

/-- Emit `(pushInsns, opInsns, postStack)` for a single `IRStmt`. -/
def emitStmt (curStack : List VReg) (stmt : IRStmt) :
    Except String (List Insn × List Insn × List VReg) := do
  match stmt with
  | .pureOp _ op args =>
    if args.length != op.arity then
      throw s!"codegen: PureOp {op.format} arity mismatch (got {args.length}, expected {op.arity})"
  | .log topics dataWords =>
    if topics.length > 4 then
      throw s!"codegen: LOG supports at most 4 topics (got {topics.length})"
    if dataWords.length > 3 then
      throw s!"codegen: static scratchpad supports at most 3 log data words (got {dataWords.length})"
  | _ => pure ()
  let (pushInsns, _) ← emitPushArgs curStack (expectedStmtArgs stmt)
  return (pushInsns, expectedStmtOpInsns stmt, expectedStmtPostStack curStack stmt)

/-- Compute the outgoing stack VReg list required on entry to `targetBlk` when jumping with `args`.
    Each parameter `targetBlk.params[i]` is replaced by `args[i]`; live-across VRegs remain as-is. -/
def targetStackForJump (f : IRFunc) (plan : StackPlan) (targetId : BlockId) (args : List VReg) :
    Except String (List VReg) := do
  let some tblk := f.findBlock? targetId
    | throw s!"codegen: jump target block B{targetId} not found"
  if tblk.params.length != args.length then
    throw s!"codegen: jump to B{targetId} passes {args.length} args, expected {tblk.params.length}"
  let pairs := tblk.params.zip args
  let targetFrame := plan.getFrame targetId
  return targetFrame.map fun r =>
    match pairs.find? (·.1 == r) with
    | some (_, arg) => arg
    | none => r

/-- Drop VRegs from `curStack` that are no longer needed, keeping stack depth compact. -/
private def dropDeadRegs (curStack : List VReg) (stillNeeded : List VReg) :
    Except String (List Insn × List VReg) := do
  let mut kept : List VReg := []
  for r in curStack do
    if stillNeeded.contains r && !kept.contains r then
      kept := kept ++ [r]
  if kept.length == curStack.length then
    return ([], curStack)
  let insns ← emitStackShuffle curStack kept
  return (insns, kept)

/-- Compute VRegs still needed after statement index `afterIdx` in block `blk`. -/
private def regsNeededAfter (f : IRFunc) (plan : StackPlan) (blk : IRBlock) (afterIdx : Nat) :
    List VReg := Id.run do
  let mut needed : List VReg := []
  for s in blk.stmts.drop (afterIdx + 1) do
    for r in s.usedRegs do
      if !needed.contains r then needed := needed ++ [r]
  for r in blk.term.usedRegs do
    if !needed.contains r then needed := needed ++ [r]
  for succId in blk.term.successors do
    let sParams := (f.findBlock? succId).map (·.params) |>.getD []
    for r in plan.getFrame succId do
      if !sParams.contains r && !needed.contains r then
        needed := needed ++ [r]
  return needed

/-- Compile an entire `IRFunc` into a structured `CompiledFunc` ready for validation & assembly. -/
def compileFunc (f : IRFunc) (plan : StackPlan) : Except String CompiledFunc := do
  let maxBid := f.blocks.foldl (fun acc b => max acc b.id) 0
  let mut nextTramp := maxBid + 1000
  let mut compiledBlocks : List CompiledBlock := []

  let orderedBlocks :=
    match f.blocks.find? (·.id == f.entry) with
    | some eb => eb :: f.blocks.filter (·.id != f.entry)
    | none => f.blocks

  for blk in orderedBlocks do
    let frameIn := plan.getFrame blk.id
    let mut curStack := frameIn
    let mut cStmts : List CompiledStmt := []

    let mut idx := 0
    for stmt in blk.stmts do
      let (pushInsns, opInsns, afterStack) ← emitStmt curStack stmt
      let (pruneInsns, nextStack) ←
        if afterStack.length > 8 then
          let needed := regsNeededAfter f plan blk idx
          dropDeadRegs afterStack needed
        else
          pure ([], afterStack)
      cStmts := cStmts ++ [{
        stmt := stmt
        pushInsns := pushInsns
        opInsns := opInsns
        pruneInsns := pruneInsns
        stackAfter := nextStack
      }]
      curStack := nextStack
      idx := idx + 1

    let termCode : CompiledTerm ←
      match blk.term with
      | .jmp target args =>
        let tStack ← targetStackForJump f plan target args
        let shuffle ← emitStackShuffle curStack tStack
        pure (CompiledTerm.jmp target tStack shuffle)

      | .br cond thenBlk thenArgs elseBlk elseArgs =>
        let some condIdx := findStackIdx? curStack cond
          | throw s!"codegen: branch condition VReg v{cond} not on stack {curStack}"
        let condDup ← emitDupIdx condIdx
        let tStack ← targetStackForJump f plan thenBlk thenArgs
        let eStack ← targetStackForJump f plan elseBlk elseArgs
        let tShuffle ← emitStackShuffle curStack tStack
        let eShuffle ← emitStackShuffle curStack eStack
        let tramp := nextTramp
        nextTramp := nextTramp + 1
        pure (CompiledTerm.br cond condDup thenBlk tStack tShuffle elseBlk eStack eShuffle tramp)

      | .evmReturn words =>
        if words.length > 3 then
          throw s!"codegen: static scratchpad return supports at most 3 words (got {words.length})"
        let (pushInsns, _) ← emitPushArgs curStack words
        pure (CompiledTerm.evmReturn words (pushInsns ++ emitReturnOpInsns words.length))

      | .evmRevert (some r) =>
        let (pushInsns, _) ← emitPushArgs curStack [r]
        pure (CompiledTerm.evmRevert (some r) (pushInsns ++ emitRevertOpInsns (some r)))

      | .evmRevert none =>
        pure (CompiledTerm.evmRevert none (emitRevertOpInsns none))

      | .evmStop =>
        pure (CompiledTerm.evmStop [.stop])

      | .unreach =>
        pure (CompiledTerm.unreach [.invalid])

    compiledBlocks := compiledBlocks ++ [{
      id := blk.id
      frameIn := frameIn
      stmts := cStmts
      stackBeforeTerm := curStack
      termCode := termCode
    }]

  return { name := f.name, entry := f.entry, blocks := compiledBlocks }

/-- Flatten a `CompiledFunc` deterministically into symbolic `AsmItem`s. -/
def CompiledFunc.toAsm (cf : CompiledFunc) : Array AsmItem := Id.run do
  let mut out : Array AsmItem := #[]
  for blk in cf.blocks do
    if blk.id != cf.entry then
      out := out.push (.label blk.id)
    else
      let entryTargeted := cf.blocks.any fun b =>
        match b.termCode with
        | .jmp t _ _ => t == cf.entry
        | .br _ _ t _ _ e _ _ _ => t == cf.entry || e == cf.entry
        | _ => false
      if entryTargeted then
        out := out.push (.label blk.id)
    for cs in blk.stmts do
      for i in cs.allInsns do
        out := out.push (.insn i)
    match blk.termCode with
    | .jmp target _ shuffle =>
      for i in shuffle do out := out.push (.insn i)
      out := out.push (.pushLabel target)
      out := out.push (.insn .jump)
    | .br _ condDup thenBlk _ thenShuffle elseBlk _ elseShuffle tramp =>
      out := out.push (.insn condDup)
      out := out.push (.pushLabel tramp)
      out := out.push (.insn .jumpi)
      for i in elseShuffle do out := out.push (.insn i)
      out := out.push (.pushLabel elseBlk)
      out := out.push (.insn .jump)
      out := out.push (.label tramp)
      for i in thenShuffle do out := out.push (.insn i)
      out := out.push (.pushLabel thenBlk)
      out := out.push (.insn .jump)
    | .evmReturn _ insns | .evmRevert _ insns | .evmStop insns | .unreach insns =>
      for i in insns do out := out.push (.insn i)
  return out

end LeanEVM.Compiler
