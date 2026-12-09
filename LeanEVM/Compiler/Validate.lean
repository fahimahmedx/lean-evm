/-
  LeanEVM.Compiler.Validate — Executable translation validators for all certified compiler stages.

  Mirrors `aeyakovenko/lean-svm`'s `Validate.lean`:
  1. `certifyLoweredProg`: Post-lowering structural, CFG, arity, and zero-heap scratchpad checks
  2. `validateOptStep` / `validateOptTrace` / `validateOptProgram`: SSA optimization certificate checker
  3. `symStepStackOp` / `symStepStackOps` / `validateProgramRefinement`: Stackification & CodeGen
     symbolic-stack refinement validator against Base Denim EVM semantics
  4. `validateEvmBytecode` (from `BytecodeProofs.lean`): EIP-8024, JUMPDEST, and EIP-7954 legality
-/
import LeanEVM.Compiler.IR
import LeanEVM.Compiler.Optimize
import LeanEVM.Compiler.Stackify
import LeanEVM.Compiler.CodeGen
import LeanEVM.Compiler.BytecodeProofs

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM

-- ============================================================================
-- Stage 1b: Post-Lowering Structural & Zero-Heap Validator
-- ============================================================================

/-- Check well-formedness of a single `IRStmt` (op arities, static scratchpad limits). -/
def checkStmtWF : IRStmt → Bool
  | .pureOp _ op args => args.length == op.arity
  | .sload _ _ | .sstore _ _ | .tload _ _ | .tstore _ _ => true
  | .log topics dataWords => topics.length ≤ 4 && dataWords.length ≤ 3

/-- Check well-formedness of a block terminator against `f`'s CFG. -/
def checkTermWF (f : IRFunc) : IRTerm → Bool
  | .jmp target args =>
    match f.findBlock? target with
    | some tblk => tblk.params.length == args.length
    | none => false
  | .br _ t tArgs e eArgs =>
    (match f.findBlock? t with | some tb => tb.params.length == tArgs.length | none => false) &&
    (match f.findBlock? e with | some eb => eb.params.length == eArgs.length | none => false)
  | .evmReturn words => words.length ≤ 3
  | .evmRevert _ | .evmStop | .unreach => true

/-- Check structural, CFG, arity, and zero-heap scratchpad well-formedness of `IRFunc`. -/
def checkFuncWF (f : IRFunc) : Bool :=
  let uniqueIds := (f.blocks.map (·.id)).Nodup
  let entryOk :=
    match f.findBlock? f.entry with
    | some eb => eb.params.isEmpty
    | none => false
  let scratchOk := f.maxScratchBytes ≤ 96
  let blocksOk := f.blocks.all fun b =>
    b.stmts.all checkStmtWF && checkTermWF f b.term
  uniqueIds && entryOk && scratchOk && blocksOk

/-- Stage 1b certified post-lowering structural & zero-heap validator. -/
def certifyLoweredProg (p : IRProg) : Bool :=
  checkFuncWF p.entry

-- ============================================================================
-- Stage 2: Certified SSA Optimization Validator
-- ============================================================================

/-- Validate a single atomic `OptStep` transforming `f1` into `f2`. -/
def validateOptStep (f1 f2 : IRFunc) (step : OptStep) : Bool :=
  applyOptStep? f1 step == some f2

/-- Replay and validate a sequence of atomic `OptStep`s from `f1` to `f2`. -/
def validateOptTrace (f1 f2 : IRFunc) : List OptStep → Bool
  | [] => f1 == f2
  | s :: rest =>
    match applyOptStep? f1 s with
    | some fMid => validateOptTrace fMid f2 rest
    | none => false

/-- Stage 2 certified whole-program SSA optimization validator. -/
def validateOptProgram (raw opt : IRProg) (cert : OptProgramCert) : Bool :=
  validateOptTrace raw.entry opt.entry cert.steps

-- ============================================================================
-- Stage 3: Certified Stackification & CodeGen Refinement Validator
-- ============================================================================

/-- Symbolic execution of one pure stack-manipulation instruction (`DUP`, `DUPN`, `SWAP`,
    `SWAPN`, `EXCHANGE`, `POP`) on an abstract stack of `VReg`s.
    Checks stack bounds (`< maxStackDepth`), valid indices, and EIP-8024 immediate legality! -/
def symStepStackOp (stk : List VReg) : Insn → Option (List VReg)
  | .pop =>
    match stk with
    | _ :: rest => some rest
    | [] => none
  | .dup n =>
    if 1 ≤ n ∧ n ≤ 16 ∧ stk.length < maxStackDepth then
      match stk[n - 1]? with
      | some v => some (v :: stk)
      | none => none
    else none
  | .dupn n =>
    if 17 ≤ n ∧ n ≤ 235 ∧ isValidSingleImm (encodeSingle n) ∧ stk.length < maxStackDepth then
      match stk[n - 1]? with
      | some v => some (v :: stk)
      | none => none
    else none
  | .swap n =>
    if 1 ≤ n ∧ n ≤ 16 then
      EvmMachine.swapIndices stk 0 n
    else none
  | .swapn n =>
    if 17 ≤ n ∧ n ≤ 235 ∧ isValidSingleImm (encodeSingle n) then
      EvmMachine.swapIndices stk 0 n
    else none
  | .exchange n m =>
    if 1 ≤ n ∧ n < m ∧ n + m ≤ 30 ∧ isValidPairImm (encodePair n m) then
      EvmMachine.swapIndices stk n m
    else none
  | _ => none

/-- Symbolic execution of a sequence of pure stack-manipulation instructions. -/
def symStepStackOps (stk : List VReg) : List Insn → Option (List VReg)
  | [] => some stk
  | i :: rest =>
    match symStepStackOp stk i with
    | some stk' => symStepStackOps stk' rest
    | none => none

/-- Check whether `cs : CompiledStmt` faithfully compiles `irStmt` from `curStack`,
    including stack-depth safety margin (for `keccak`/`log` temporary pushes) and
    post-statement pruning shuffle. -/
def validateCompiledStmt (curStack : List VReg) (irStmt : IRStmt) (cs : CompiledStmt) : Bool :=
  if cs.stmt != irStmt then false
  else if !checkStmtWF irStmt then false
  else
    let args := expectedStmtArgs irStmt
    -- Ensure safe EVM stack headroom (max 4 extra temporary pushes during keccak/log)
    if curStack.length + args.length + 4 ≥ maxStackDepth then false
    else
      match symStepStackOps curStack cs.pushInsns with
      | none => false
      | some pushedStk =>
        if pushedStk != args ++ curStack then false
        else if cs.opInsns != expectedStmtOpInsns irStmt then false
        else
          let postOpStk := expectedStmtPostStack curStack irStmt
          match symStepStackOps postOpStk cs.pruneInsns with
          | none => false
          | some finalStk => finalStk == cs.stackAfter

/-- SSA freshness: the register a statement defines is not already live on the stack.
    Needed so that binding it does not change the value of any stack slot. -/
def stmtDefFresh (curStack : List VReg) (s : IRStmt) : Bool :=
  match s.defReg? with
  | some d => !curStack.contains d
  | none => true

/-- Validate all statements of a block sequentially, returning `some finalStack` on success. -/
def validateCompiledStmts (curStack : List VReg) :
    List IRStmt → List CompiledStmt → Option (List VReg)
  | [], [] => some curStack
  | s :: ss, cs :: css =>
    if validateCompiledStmt curStack s cs && stmtDefFresh curStack s then
      validateCompiledStmts cs.stackAfter ss css
    else none
  | _, _ => none

/-- Expected outgoing stack for a jump to `target` passing `args`: the target's canonical
    frame with each block parameter replaced by its argument. Pure twin of
    `targetStackForJump`, defined only when the target exists, the arity matches, and the
    target's parameters are pairwise distinct (so parallel assignment is unambiguous). -/
def jumpTargetStack? (f : IRFunc) (plan : StackPlan) (target : BlockId) (args : List VReg) :
    Option (List VReg) :=
  match f.findBlock? target with
  | none => none
  | some tblk =>
    if tblk.params.length = args.length ∧ tblk.params.Nodup then
      some ((plan.getFrame target).map fun r =>
        match (tblk.params.zip args).find? (·.1 == r) with
        | some (_, arg) => arg
        | none => r)
    else none

/-- Validate that a `CompiledTerm` faithfully compiles `irTerm` from `curStack` under `plan`,
    including the stack headroom every pushed jump target needs. -/
def validateCompiledTerm (f : IRFunc) (plan : StackPlan) (curStack : List VReg)
    (irTerm : IRTerm) (ct : CompiledTerm) : Bool :=
  match irTerm, ct with
  | .jmp target args, .jmp target' tStack shuffle =>
    target == target' &&
    jumpTargetStack? f plan target args == some tStack &&
    symStepStackOps curStack shuffle == some tStack &&
    decide (tStack.length < maxStackDepth)
  | .br cond t tArgs e eArgs, .br cond' condDup t' tStack tShuffle e' eStack eShuffle _ =>
    cond == cond' && t == t' && e == e' &&
    jumpTargetStack? f plan t tArgs == some tStack &&
    jumpTargetStack? f plan e eArgs == some eStack &&
    symStepStackOp curStack condDup == some (cond :: curStack) &&
    symStepStackOps curStack tShuffle == some tStack &&
    symStepStackOps curStack eShuffle == some eStack &&
    decide (curStack.length + 1 < maxStackDepth) &&
    decide (tStack.length < maxStackDepth) &&
    decide (eStack.length < maxStackDepth)
  | .evmReturn words, .evmReturn words' insns =>
    let opInsns := emitReturnOpInsns words.length
    let pushLen := insns.length - opInsns.length
    words == words' && decide (words.length ≤ 3) &&
    decide (curStack.length + words.length + 4 < maxStackDepth) &&
    insns.drop pushLen == opInsns &&
    symStepStackOps curStack (insns.take pushLen) == some (words ++ curStack)
  | .evmRevert (some r), .evmRevert (some r') insns =>
    let opInsns := emitRevertOpInsns (some r)
    let pushLen := insns.length - opInsns.length
    r == r' && decide (curStack.length + 5 < maxStackDepth) &&
    insns.drop pushLen == opInsns &&
    symStepStackOps curStack (insns.take pushLen) == some (r :: curStack)
  | .evmRevert none, .evmRevert none insns =>
    decide (curStack.length + 4 < maxStackDepth) && insns == emitRevertOpInsns none
  | .evmStop, .evmStop insns => insns == [.stop]
  | .unreach, .unreach insns => insns == [.invalid]
  | _, _ => false

/-- Validate one `CompiledBlock` against its corresponding `IRBlock`. -/
def validateCompiledBlock (f : IRFunc) (plan : StackPlan) (cb : CompiledBlock) : Bool :=
  match f.findBlock? cb.id with
  | none => false
  | some blk =>
    if cb.frameIn != plan.getFrame cb.id then false
    else
      match validateCompiledStmts cb.frameIn blk.stmts cb.stmts with
      | none => false
      | some endStk =>
        endStk == cb.stackBeforeTerm &&
        validateCompiledTerm f plan endStk blk.term cb.termCode

/-- Stage 3 certified whole-program Stackify + CodeGen refinement validator. -/
def validateProgramRefinement (p : IRProg) (plan : StackPlan) (cf : CompiledFunc) : Bool :=
  let f := p.entry
  let entryOk := cf.entry == f.entry && plan.getFrame f.entry == []
  let idsUnique := (cf.blocks.map (·.id)).Nodup
  let allIRBlocksCovered := f.blocks.all fun b => cf.blocks.any (·.id == b.id)
  let allBlocksValid := cf.blocks.all (validateCompiledBlock f plan)
  entryOk && idsUnique && allIRBlocksCovered && allBlocksValid

end LeanEVM.Compiler
