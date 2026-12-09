/-
  LeanEVM.Compiler.Lower — Native Lean 4 LCNF (`Lean.Compiler.LCNF.monoExt`) → SSA `EvmIR` lowering.

  Modeled on `aeyakovenko/lean-svm`'s `Lower.lean`:
  - Reads monomorphic LCNF directly from Lean 4's compiled environment (`monoExt` / `baseExt`)
  - Zero-cost ghost erasure for `EvmState`, `Unit`, `PUnit`, `Prop`, `Sort`, `lcErased`
  - SROA unboxing of `UInt256`, `Bool`, `EvmStep`, `Option`, flat structs, and enums
  - Zero-overhead `EvmM` monad lowering (`returnWord`/`revertWith` emit halting terminators directly)
  - Compile-time folding of `Keccak256.selector`, `Keccak256.topic0`, `ABI.packShortStringWord`,
    and 0-ary `UInt256` constant definitions
  - Tail-recursion → zero-allocation SSA loops (e.g. `isqrtLoop`)
  - Automatic inlining of acyclic helper functions with zero runtime heap
-/
import Lean
import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.PhaseExt
import LeanEVM.Types
import LeanEVM.Keccak256
import LeanEVM.Runtime
import LeanEVM.ABI
import LeanEVM.Compiler.IR
import Std.Data.HashMap

namespace LeanEVM.Compiler

open Lean
open Lean.Compiler.LCNF

/-- Compile-time lowered representation of a Lean LCNF value (unboxed, zero heap). -/
inductive LVal where
  | erased                                      -- Ghost/Prop/Unit/EvmState (0 VRegs)
  | reg (r : VReg)                              -- 256-bit scalar word on EVM stack
  | strLit (s : String)                         -- Compile-time string literal (for selector/topic0)
  | ctorVal (tag : Nat) (fields : Array LVal)   -- Unboxed struct/enum/EvmStep/Option
  | halted                                      -- Path already terminated with RETURN/REVERT/STOP
  deriving Repr, Inhabited

/-- Scalar layout shape for join-point / loop parameter packing. -/
inductive ValShape where
  | erased
  | scalar
  | tuple (fields : Array ValShape)
  deriving Repr, BEq, Inhabited

private def ValShape.width : ValShape → Nat
  | .erased => 0
  | .scalar => 1
  | .tuple fs => fs.foldl (fun acc s => acc + s.width) 0

private def LVal.shape : LVal → ValShape
  | .erased | .strLit _ | .halted => .erased
  | .reg _ => .scalar
  | .ctorVal _ fs => .tuple (fs.map LVal.shape)

private partial def LVal.flattenRegs : LVal → List VReg
  | .erased | .strLit _ | .halted => []
  | .reg r => [r]
  | .ctorVal _ fs => fs.toList.flatMap LVal.flattenRegs

private partial def LVal.isAllErased : LVal → Bool
  | .erased | .strLit _ | .halted => true
  | .reg _ => false
  | .ctorVal _ fs => fs.all LVal.isAllErased

/-- Join-point metadata recorded during lowering. -/
structure JpInfo where
  blockId : BlockId
  paramShapes : Array ValShape
  paramRegs : Array (Array VReg)
  paramFVars : Array FVarId

/-- Tail-loop metadata for self-tail-recursive functions (e.g. `isqrtLoop`). -/
structure LoopInfo where
  declName : Name
  headerBlock : BlockId
  paramShapes : Array ValShape
  paramRegs : List VReg

/-- Mutable lowering state for building an `IRFunc`. -/
structure LowerState where
  env : Environment
  nextReg : VReg := 0
  nextBlock : BlockId := 1
  curBlock : BlockId := 0
  curParams : List VReg := []
  curStmts : List IRStmt := []
  finishedBlocks : List IRBlock := []
  blockClosed : Bool := false
  inlineDepth : Nat := 0
  activeLoops : List LoopInfo := []

abbrev LowerM := StateT LowerState (Except String)

private def freshReg : LowerM VReg := do
  let st ← get
  set { st with nextReg := st.nextReg + 1 }
  return st.nextReg

private def freshBlock : LowerM BlockId := do
  let st ← get
  set { st with nextBlock := st.nextBlock + 1 }
  return st.nextBlock

private def emit (s : IRStmt) : LowerM Unit := do
  let st ← get
  if !st.blockClosed then
    set { st with curStmts := st.curStmts ++ [s] }

private def emitConst (w : UInt256) : LowerM VReg := do
  let r ← freshReg
  emit (.pureOp r (.const w) [])
  return r

private def emitPure (op : PureOp) (args : List VReg) : LowerM VReg := do
  let r ← freshReg
  emit (.pureOp r op args)
  return r

private def finishBlock (term : IRTerm) : LowerM Unit := do
  let st ← get
  if !st.blockClosed then
    let blk : IRBlock := {
      id := st.curBlock
      params := st.curParams
      stmts := st.curStmts
      term := term
    }
    set { st with
      finishedBlocks := st.finishedBlocks ++ [blk]
      curStmts := []
      curParams := []
      blockClosed := true
    }

private def startBlock (bid : BlockId) (params : List VReg := []) : LowerM Unit := do
  let st ← get
  set { st with
    curBlock := bid
    curParams := params
    curStmts := []
    blockClosed := false
  }

/-- Look up an LCNF declaration in `monoExt` (falling back to `baseExt`). -/
private def lookupDecl? (env : Environment) (name : Name) : Option (Decl .pure) :=
  match getDeclCore? env monoExt name with
  | some d => some d
  | none => getDeclCore? env baseExt name

/-- Check whether a Lean type expression erases to 0 runtime EVM words. -/
private def isErasedType (env : Environment) (ty : Expr) : Bool :=
  let e := ty.consumeMData
  if e.isSort then true
  else
    let fn := e.getAppFn.consumeMData
    match fn with
    | .const n _ =>
      if n == ``Unit || n == ``PUnit || n == ``LeanEVM.EvmState || n == ``lcErased then true
      else
        match env.find? n with
        | some ci =>
          -- Erase any `Prop` type (whose type ends in `Sort 0`)
          let rec endsInProp (t : Expr) (fuel : Nat) : Bool :=
            match fuel with
            | 0 => false
            | fuel' + 1 =>
              match t.consumeMData with
              | .forallE _ _ body _ => endsInProp body fuel'
              | .sort l => l.isZero
              | _ => false
          endsInProp ci.type 64
        | none => false
    | _ => false

/-- Extract a single scalar `VReg` from an `LVal` (unwrapping single-field structs like `UInt256`/`BitVec`). -/
private partial def valToReg (v : LVal) : LowerM VReg := do
  match v with
  | .reg r => return r
  | .erased => emitConst 0
  | .halted => emitConst 0
  | .strLit _ => throw "cannot materialize compile-time String literal as runtime EVM word"
  | .ctorVal tag fs =>
    let live := fs.filter (!·.isAllErased)
    if live.size == 1 then
      valToReg live[0]!
    else if live.size == 0 then
      emitConst (UInt256.ofNat tag)
    else
      throw s!"cannot coerce multi-field constructor (tag={tag}, {live.size} live fields) to scalar word"

/-- Extract a compile-time string literal if present. -/
private def valToStr? : LVal → Option String
  | .strLit s => some s
  | _ => none

/-- Check whether a Lean type expression returns `EvmStep` / `EvmM`. -/
private def isEvmStepType (ty : Expr) : Bool :=
  let rec go (e : Expr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match e.consumeMData with
      | .forallE _ _ body _ => go body fuel'
      | other =>
        match other.getAppFn.consumeMData with
        | .const n _ => n == ``LeanEVM.EvmStep || n == ``LeanEVM.EvmM
        | _ => false
  go ty 16

/-- Compute the `ValShape` of a Lean type expression (for join-point & loop parameters). -/
private partial def typeShape (env : Environment) (ty : Expr) : ValShape :=
  if isErasedType env ty then .erased
  else
    let fn := ty.consumeMData.getAppFn.consumeMData
    match fn with
    | .const n _ =>
      if n == ``LeanEVM.UInt256 || n == ``BitVec || n == ``Nat || n == ``Bool ||
         n == ``UInt8 || n == ``UInt16 || n == ``UInt32 || n == ``UInt64 || n == ``USize then
        .scalar
      else if n == ``LeanEVM.EvmStep then
        -- Only `.ok` payload reaches continuations (`.ret`/`.revert` halt directly)
        let args := ty.consumeMData.getAppArgs
        if args.size ≥ 1 then typeShape env args[0]! else .erased
      else
        .scalar
    | _ => .scalar

/-- Allocate fresh VRegs matching a `ValShape`, returning both the `LVal` and flat `VReg` list. -/
private partial def allocForShape (s : ValShape) : LowerM (LVal × List VReg) := do
  match s with
  | .erased => return (.erased, [])
  | .scalar =>
    let r ← freshReg
    return (.reg r, [r])
  | .tuple fs =>
    let mut vals : Array LVal := #[]
    let mut regs : List VReg := []
    for f in fs do
      let (v, rs) ← allocForShape f
      vals := vals.push v
      regs := regs ++ rs
    return (.ctorVal 0 vals, regs)

/-- Pack an `LVal` to flat `List VReg` matching a target `ValShape`. -/
private partial def packToShape (v : LVal) (s : ValShape) : LowerM (List VReg) := do
  match s with
  | .erased => return []
  | .scalar => return [← valToReg v]
  | .tuple fs =>
    match v with
    | .ctorVal _ vs =>
      let mut out : List VReg := []
      for i in [:fs.size] do
        let vi := if i < vs.size then vs[i]! else .erased
        out := out ++ (← packToShape vi fs[i]!)
      return out
    | _ =>
      if fs.size == 1 then packToShape v fs[0]!
      else throw s!"packToShape: shape mismatch between {repr v} and {repr s}"

/-- Look up an LCNF `Arg` in the local FVar map. -/
private def lowerArg (fvars : Std.HashMap FVarId LVal) : Arg .pure → LowerM LVal
  | .erased => return .erased
  | .type _ => return .erased
  | .fvar fid =>
    match fvars.get? fid with
    | some v => return v
    | none => throw s!"lowering: unbound FVarId {fid.name}"

/-- Filter out erased values from an argument array. -/
private def liveArgs (vals : Array LVal) : Array LVal :=
  vals.filter (!·.isAllErased)

/-- Check if a `Code .pure` contains a direct call to `declName`. -/
private partial def codeCallsSelf (declName : Name) (c : Code .pure) : Bool :=
  match c with
  | .let decl k =>
    let hit := match decl.value with
      | .const n _ _ _ => n == declName
      | _ => false
    hit || codeCallsSelf declName k
  | .jp jpDecl k => codeCallsSelf declName jpDecl.value || codeCallsSelf declName k
  | .cases cs =>
    cs.alts.any fun alt =>
      match alt with
      | .alt _ _ body _ => codeCallsSelf declName body
      | .default body => codeCallsSelf declName body
  | .fun d k _ => codeCallsSelf declName d.value || codeCallsSelf declName k
  | .jmp _ _ | .return _ | .unreach _ => false

/-- Helper to try lowering a known built-in primitive constant call.
    Returns `some LVal` if handled, `none` if it should be looked up as a user definition. -/
private def tryLowerPrimitive (name : Name) (argVals : Array LVal) : LowerM (Option LVal) := do
  let live := liveArgs argVals
  let get1 : LowerM VReg := do
    if live.size ≥ 1 then valToReg live[live.size - 1]!
    else throw s!"primitive {name}: expected 1 live arg, got {live.size}"
  let get2 : LowerM (VReg × VReg) := do
    if live.size ≥ 2 then
      return (← valToReg live[live.size - 2]!, ← valToReg live[live.size - 1]!)
    else throw s!"primitive {name}: expected 2 live args, got {live.size}"
  let get3 : LowerM (VReg × VReg × VReg) := do
    if live.size ≥ 3 then
      return (← valToReg live[live.size - 3]!, ← valToReg live[live.size - 2]!, ← valToReg live[live.size - 1]!)
    else throw s!"primitive {name}: expected 3 live args, got {live.size}"

  -- Ghost / erased constructors
  if name == ``Unit.unit || name == ``PUnit.unit || name == ``LeanEVM.EvmState.mk then
    return some .erased

  -- Bool constructors & ops
  if name == ``Bool.false then return some (.reg (← emitConst 0))
  if name == ``Bool.true then return some (.reg (← emitConst 1))
  if name == ``Bool.not || name == ``not then
    let a ← get1
    return some (.reg (← emitPure .iszero [a]))
  if name == ``Bool.and || name == ``and then
    let (a, b) ← get2
    return some (.reg (← emitPure .land [a, b]))
  if name == ``Bool.or || name == ``or then
    let (a, b) ← get2
    return some (.reg (← emitPure .lor [a, b]))

  -- Compile-time Keccak256 / ABI string-folding helpers
  if name == ``LeanEVM.Keccak256.selector then
    for v in argVals do
      if let some s := valToStr? v then
        return some (.reg (← emitConst (Keccak256.selector s)))
    throw "Keccak256.selector requires a compile-time String literal"
  if name == ``LeanEVM.Keccak256.topic0 then
    for v in argVals do
      if let some s := valToStr? v then
        return some (.reg (← emitConst (Keccak256.topic0 s)))
    throw "Keccak256.topic0 requires a compile-time String literal"
  if name == ``LeanEVM.Keccak256.hashString then
    for v in argVals do
      if let some s := valToStr? v then
        return some (.reg (← emitConst (Keccak256.hashString s)))
    throw "Keccak256.hashString requires a compile-time String literal"
  if name == ``LeanEVM.ABI.packShortStringWord then
    for v in argVals do
      if let some s := valToStr? v then
        return some (.reg (← emitConst (ABI.packShortStringWord s)))
    throw "ABI.packShortStringWord requires a compile-time String literal"

  -- UInt256 constructors & conversions
  if name == ``LeanEVM.UInt256.mk || name == ``LeanEVM.UInt256.val ||
     name == ``LeanEVM.UInt256.ofNat || name == ``LeanEVM.UInt256.toNat ||
     name == ``LeanEVM.UInt256.ofUInt64 || name == ``LeanEVM.UInt256.ofBool ||
     name == ``BitVec.ofNat || name == ``BitVec.toNat || name == ``BitVec.ofFin then
    let a ← get1
    return some (.reg a)
  if name == ``LeanEVM.UInt256.toBool then
    let a ← get1
    let z ← emitPure .iszero [a]
    return some (.reg (← emitPure .iszero [z]))
  if name == ``LeanEVM.UInt256.zero then return some (.reg (← emitConst 0))
  if name == ``LeanEVM.UInt256.one then return some (.reg (← emitConst 1))
  if name == ``LeanEVM.UInt256.maxValue then return some (.reg (← emitConst UInt256.maxValue))
  if name == ``LeanEVM.UInt256.addressMask then return some (.reg (← emitConst UInt256.addressMask))

  -- UInt256 arithmetic / bitwise / comparison / Base Denim CLZ
  if name == ``LeanEVM.UInt256.add || name == ``Nat.add then
    let (a, b) ← get2; return some (.reg (← emitPure .add [a, b]))
  if name == ``LeanEVM.UInt256.sub || name == ``Nat.sub then
    let (a, b) ← get2; return some (.reg (← emitPure .sub [a, b]))
  if name == ``LeanEVM.UInt256.mul || name == ``Nat.mul then
    let (a, b) ← get2; return some (.reg (← emitPure .mul [a, b]))
  if name == ``LeanEVM.UInt256.div || name == ``Nat.div then
    let (a, b) ← get2; return some (.reg (← emitPure .div [a, b]))
  if name == ``LeanEVM.UInt256.sdiv then
    let (a, b) ← get2; return some (.reg (← emitPure .sdiv [a, b]))
  if name == ``LeanEVM.UInt256.mod || name == ``Nat.mod then
    let (a, b) ← get2; return some (.reg (← emitPure .mod [a, b]))
  if name == ``LeanEVM.UInt256.smod then
    let (a, b) ← get2; return some (.reg (← emitPure .smod [a, b]))
  if name == ``LeanEVM.UInt256.addmod then
    let (a, b, m) ← get3; return some (.reg (← emitPure .addmod [a, b, m]))
  if name == ``LeanEVM.UInt256.mulmod then
    let (a, b, m) ← get3; return some (.reg (← emitPure .mulmod [a, b, m]))
  if name == ``LeanEVM.UInt256.exp then
    let (a, b) ← get2; return some (.reg (← emitPure .exp [a, b]))
  if name == ``LeanEVM.UInt256.signextend then
    let (b, x) ← get2; return some (.reg (← emitPure .signextend [b, x]))
  if name == ``LeanEVM.UInt256.lt || name == ``Nat.blt then
    let (a, b) ← get2; return some (.reg (← emitPure .lt [a, b]))
  if name == ``LeanEVM.UInt256.gt then
    let (a, b) ← get2; return some (.reg (← emitPure .gt [a, b]))
  if name == ``LeanEVM.UInt256.le || name == ``Nat.ble then
    let (a, b) ← get2
    let gtR ← emitPure .gt [a, b]
    return some (.reg (← emitPure .iszero [gtR]))
  if name == ``LeanEVM.UInt256.ge then
    let (a, b) ← get2
    let ltR ← emitPure .lt [a, b]
    return some (.reg (← emitPure .iszero [ltR]))
  if name == ``LeanEVM.UInt256.slt then
    let (a, b) ← get2; return some (.reg (← emitPure .slt [a, b]))
  if name == ``LeanEVM.UInt256.sgt then
    let (a, b) ← get2; return some (.reg (← emitPure .sgt [a, b]))
  if name == ``LeanEVM.UInt256.eq || name == ``Nat.beq || name == ``Nat.decEq ||
     name == ``LeanEVM.instDecidableEqUInt256.decEq ||
     name == ``BitVec.decEq || name.toString.endsWith ".beq" || name.toString.endsWith ".decEq" then
    let (a, b) ← get2; return some (.reg (← emitPure .eq [a, b]))
  if name == ``LeanEVM.UInt256.isZero then
    let a ← get1; return some (.reg (← emitPure .iszero [a]))
  if name == ``LeanEVM.UInt256.land then
    let (a, b) ← get2; return some (.reg (← emitPure .land [a, b]))
  if name == ``LeanEVM.UInt256.lor then
    let (a, b) ← get2; return some (.reg (← emitPure .lor [a, b]))
  if name == ``LeanEVM.UInt256.lxor then
    let (a, b) ← get2; return some (.reg (← emitPure .lxor [a, b]))
  if name == ``LeanEVM.UInt256.lnot then
    let a ← get1; return some (.reg (← emitPure .lnot [a]))
  if name == ``LeanEVM.UInt256.byte then
    let (i, x) ← get2; return some (.reg (← emitPure .byte [i, x]))
  if name == ``LeanEVM.UInt256.shl then
    let (sh, v) ← get2; return some (.reg (← emitPure .shl [sh, v]))
  if name == ``LeanEVM.UInt256.shr then
    let (sh, v) ← get2; return some (.reg (← emitPure .shr [sh, v]))
  if name == ``LeanEVM.UInt256.sar then
    let (sh, v) ← get2; return some (.reg (← emitPure .sar [sh, v]))
  if name == ``LeanEVM.UInt256.clz then
    let x ← get1; return some (.reg (← emitPure .clz [x]))

  -- Decidable.decide / instBEq / bne wrappers
  if name == ``Decidable.decide then
    let a ← get1; return some (.reg a)
  if name == ``BEq.beq then
    let (a, b) ← get2; return some (.reg (← emitPure .eq [a, b]))
  if name == ``bne then
    let (a, b) ← get2
    let eqR ← emitPure .eq [a, b]
    return some (.reg (← emitPure .iszero [eqR]))
  if name == ``OfNat.ofNat then
    let a ← get1; return some (.reg a)

  -- LeanEVM.Runtime EVM intrinsics (return unboxed EvmStep.ok or emit halting terminator!)
  if name == ``LeanEVM.Runtime.sload then
    let slot ← get1
    let r ← freshReg
    emit (.sload r slot)
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.sstore then
    let (slot, val) ← get2
    emit (.sstore slot val)
    return some (.ctorVal 0 #[.erased, .erased])
  if name == ``LeanEVM.Runtime.tload then
    let slot ← get1
    let r ← freshReg
    emit (.tload r slot)
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.tstore then
    let (slot, val) ← get2
    emit (.tstore slot val)
    return some (.ctorVal 0 #[.erased, .erased])
  if name == ``LeanEVM.Runtime.calldatasize then
    let r ← emitPure .calldatasize []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.calldataload then
    let off ← get1
    let r ← emitPure .calldataload [off]
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.caller then
    let r ← emitPure .caller []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.origin then
    let r ← emitPure .origin []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.callvalue then
    let r ← emitPure .callvalue []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.selfAddress then
    let r ← emitPure .address []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.timestamp then
    let r ← emitPure .timestamp []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.blockNumber then
    let r ← emitPure .number []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.chainId then
    let r ← emitPure .chainid []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.gasPrice then
    let r ← emitPure .gasprice []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.baseFee then
    let r ← emitPure .basefee []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.selfBalance then
    let r ← emitPure .selfbalance []
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.keccak256_1 then
    let a ← get1
    let r ← emitPure .keccak1 [a]
    return some (.ctorVal 0 #[.reg r, .erased])
  if name == ``LeanEVM.Runtime.keccak256_2 then
    let (a, b) ← get2
    let r ← emitPure .keccak2 [a, b]
    return some (.ctorVal 0 #[.reg r, .erased])

  -- Static-scratchpad Logs
  if name == ``LeanEVM.Runtime.log1_1 then
    let (t0, d0) ← get2
    emit (.log [t0] [d0])
    return some (.ctorVal 0 #[.erased, .erased])
  if name == ``LeanEVM.Runtime.log2_1 then
    let (t0, t1, d0) ← get3
    emit (.log [t0, t1] [d0])
    return some (.ctorVal 0 #[.erased, .erased])
  if name == ``LeanEVM.Runtime.log3_1 then
    if live.size < 4 then throw "log3_1 expects 4 live args"
    let t0 ← valToReg live[live.size - 4]!
    let t1 ← valToReg live[live.size - 3]!
    let t2 ← valToReg live[live.size - 2]!
    let d0 ← valToReg live[live.size - 1]!
    emit (.log [t0, t1, t2] [d0])
    return some (.ctorVal 0 #[.erased, .erased])
  if name == ``LeanEVM.Runtime.log3_2 then
    if live.size < 5 then throw "log3_2 expects 5 live args"
    let t0 ← valToReg live[live.size - 5]!
    let t1 ← valToReg live[live.size - 4]!
    let t2 ← valToReg live[live.size - 3]!
    let d0 ← valToReg live[live.size - 2]!
    let d1 ← valToReg live[live.size - 1]!
    emit (.log [t0, t1, t2] [d0, d1])
    return some (.ctorVal 0 #[.erased, .erased])

  -- Immediate halting terminators (zero-overhead EvmStep.ret / EvmStep.revert)
  if name == ``LeanEVM.Runtime.stop then
    finishBlock .evmStop
    return some .halted
  if name == ``LeanEVM.Runtime.returnEmpty then
    finishBlock (.evmReturn [])
    return some .halted
  if name == ``LeanEVM.Runtime.returnWord then
    let w ← get1
    finishBlock (.evmReturn [w])
    return some .halted
  if name == ``LeanEVM.Runtime.return2Words then
    let (a, b) ← get2
    finishBlock (.evmReturn [a, b])
    return some .halted
  if name == ``LeanEVM.Runtime.return3Words then
    let (a, b, c) ← get3
    finishBlock (.evmReturn [a, b, c])
    return some .halted
  if name == ``LeanEVM.Runtime.revertEmpty then
    finishBlock (.evmRevert none)
    return some .halted
  if name == ``LeanEVM.Runtime.revertWith then
    let code ← get1
    finishBlock (.evmRevert (some code))
    return some .halted

  -- EvmStep constructors directly (from inlined EvmM.pure / EvmM.bind)
  if name == ``LeanEVM.EvmStep.ok then
    -- args: [α, val, st] -> strip erased type/st, wrap live value
    return some (.ctorVal 0 (argVals.extract (argVals.size - 2) argVals.size))
  -- `ret` / `revert` carry raw bytes, which have no stack representation. Halting must go
  -- through the `Runtime` primitives above, whose payloads are words.
  if name == ``LeanEVM.EvmStep.ret then
    throw "lowering: construct returns with `Runtime.returnWord` / `return2Words` / `return3Words` / `returnEmpty`, not `EvmStep.ret` directly"
  if name == ``LeanEVM.EvmStep.revert then
    throw "lowering: construct reverts with `Runtime.revertWith` / `revertEmpty`, not `EvmStep.revert` directly"

  -- Generic inductive constructors
  let env := (← get).env
  if let some (.ctorInfo ci) := env.find? name then
    let fields := argVals.extract ci.numParams argVals.size
    return some (.ctorVal ci.cidx fields)

  return none

/-- Lower an LCNF `Code .pure` expression.
    `retKont?`:
    - `none` means we are at the top-level contract entrypoint (exiting emits `.evmStop` if not already halted).
    - `some (exitBlk, retShape)` means we are inside an inlined helper/loop and returning jumps to `exitBlk`
      passing packed return regs. -/
private partial def lowerCode
    (fvars : Std.HashMap FVarId LVal)
    (jps : Std.HashMap FVarId JpInfo)
    (retKont? : Option (BlockId × ValShape))
    (code : Code .pure) : LowerM Unit := do
  if (← get).blockClosed then return ()
  match code with
  | .unreach _ =>
    finishBlock .unreach

  | .return fid =>
    let val := fvars.getD fid .erased
    match val with
    | .halted =>
      if !(← get).blockClosed then finishBlock .evmStop
    | _ =>
      match retKont? with
      | none =>
        -- Entrypoint finished normally (`.ok () st`) -> STOP
        finishBlock .evmStop
      | some (exitBlk, retShape) =>
        let regs ← packToShape val retShape
        finishBlock (.jmp exitBlk regs)

  | .fun _ _ _ =>
    throw "lowering: runtime closures (LCNF Code.fun) are not supported in zero-heap EVM"

  | .jp jpDecl k =>
    let env := (← get).env
    let jpBid ← freshBlock
    let mut shapes : Array ValShape := #[]
    let mut paramRegsArr : Array (Array VReg) := #[]
    let mut allParamRegs : List VReg := []
    let mut jpFVars := fvars
    for p in jpDecl.params do
      let sh := typeShape env p.type
      let (lvRaw, rs) ← allocForShape sh
      let lv := if isEvmStepType p.type then .ctorVal 0 #[lvRaw, .erased] else lvRaw
      shapes := shapes.push sh
      paramRegsArr := paramRegsArr.push rs.toArray
      allParamRegs := allParamRegs ++ rs
      jpFVars := jpFVars.insert p.fvarId lv
    let info : JpInfo := {
      blockId := jpBid
      paramShapes := shapes
      paramRegs := paramRegsArr
      paramFVars := jpDecl.params.map (·.fvarId)
    }
    let jps' := jps.insert jpDecl.fvarId info
    -- Lower continuation `k` first (current block jumps into `jpBid`)
    lowerCode fvars jps' retKont? k
    -- Now emit the join point block `jpBid`
    startBlock jpBid allParamRegs
    lowerCode jpFVars jps' retKont? jpDecl.value

  | .jmp fid args =>
    let some info := jps.get? fid
      | throw s!"lowering: jump to unknown join point {fid.name}"
    let mut jmpRegs : List VReg := []
    for i in [:info.paramShapes.size] do
      let argVal ← if i < args.size then lowerArg fvars args[i]! else pure .erased
      let rs ← packToShape argVal info.paramShapes[i]!
      jmpRegs := jmpRegs ++ rs
    finishBlock (.jmp info.blockId jmpRegs)

  | .let decl k =>
    let val ← lowerLetValue fvars decl.value decl.type
    match val with
    | .halted =>
      -- Block already terminated by return/revert/stop; dead continuation skipped!
      return ()
    | _ =>
      lowerCode (fvars.insert decl.fvarId val) jps retKont? k

  | .cases cs =>
    let discrValRaw := fvars.getD cs.discr .erased
    -- Since EvmStep.ret and EvmStep.revert halt immediately with RETURN/REVERT,
    -- any live EvmStep reaching a `cases` is statically guaranteed to be `EvmStep.ok` (tag 0).
    let discrVal :=
      if cs.typeName == ``LeanEVM.EvmStep then
        match discrValRaw with
        | .halted => .halted
        | .ctorVal t fs => .ctorVal t fs
        | other => .ctorVal 0 #[other, .erased]
      else discrValRaw
    match discrVal with
    | .halted => return ()
    | .ctorVal knownTag knownFields =>
      -- Compile-time constant constructor match (e.g., EvmStep.ok from sload/sstore/pure):
      -- ZERO runtime branch emitted!
      let env := (← get).env
      let mut matched := false
      for alt in cs.alts do
        match alt with
        | .alt ctorName params body _ =>
          let ctorTag := match env.find? ctorName with
            | some (.ctorInfo ci) => ci.cidx
            | _ => 0
          if ctorTag == knownTag then
            let mut fvars' := fvars
            for i in [:params.size] do
              let p := params[i]!
              let fv := if i < knownFields.size then knownFields[i]! else .erased
              fvars' := fvars'.insert p.fvarId (if isErasedType env p.type then .erased else fv)
            lowerCode fvars' jps retKont? body
            matched := true
            break
        | .default body =>
          lowerCode fvars jps retKont? body
          matched := true
          break
      if !matched then finishBlock .unreach
    | _ =>
      -- Runtime scalar discriminator (Bool, Nat, UInt256, enum tag)
      let discrReg ← valToReg discrVal
      let env := (← get).env
      -- Separate concrete constructor alts and optional default alt
      let mut ctorAlts : List (Nat × Array (Param .pure) × Code .pure) := []
      let mut defaultAlt? : Option (Code .pure) := none
      for alt in cs.alts do
        match alt with
        | .alt ctorName params body _ =>
          let tag := match env.find? ctorName with
            | some (.ctorInfo ci) => ci.cidx
            | _ => if ctorName == ``Bool.true then 1 else 0
          ctorAlts := ctorAlts ++ [(tag, params, body)]
        | .default body =>
          defaultAlt? := some body

      -- Fast path for standard 2-way Bool `if`: tag 1 (true) vs tag 0 (false)
      if cs.typeName == ``Bool then
        let trueBody? := (ctorAlts.find? (·.1 == 1)).map (·.2.2) <|> defaultAlt?
        let falseBody? := (ctorAlts.find? (·.1 == 0)).map (·.2.2) <|> defaultAlt?
        let thenBid ← freshBlock
        let elseBid ← freshBlock
        finishBlock (.br discrReg thenBid [] elseBid [])
        startBlock thenBid []
        match trueBody? with
        | some b => lowerCode fvars jps retKont? b
        | none => finishBlock .unreach
        startBlock elseBid []
        match falseBody? with
        | some b => lowerCode fvars jps retKont? b
        | none => finishBlock .unreach
      else
        -- General multi-way tag dispatch chain
        let rec emitChain (alts : List (Nat × Array (Param .pure) × Code .pure)) : LowerM Unit := do
          match alts with
          | [] =>
            match defaultAlt? with
            | some db => lowerCode fvars jps retKont? db
            | none => finishBlock .unreach
          | (tag, params, body) :: rest =>
            let tagReg ← emitConst (UInt256.ofNat tag)
            let eqReg ← emitPure .eq [discrReg, tagReg]
            let hitBid ← freshBlock
            let missBid ← freshBlock
            finishBlock (.br eqReg hitBid [] missBid [])
            startBlock hitBid []
            let mut fvars' := fvars
            for p in params do
              if isErasedType env p.type then
                fvars' := fvars'.insert p.fvarId .erased
              else
                fvars' := fvars'.insert p.fvarId (.reg discrReg)
            lowerCode fvars' jps retKont? body
            startBlock missBid []
            emitChain rest
        emitChain ctorAlts

where
  lowerLetValue (fvars : Std.HashMap FVarId LVal) (lv : LetValue .pure) (ty : Expr) :
      LowerM LVal := do
    match lv with
    | .erased => return .erased
    | .lit litVal =>
      match litVal with
      | .nat n => return .reg (← emitConst (UInt256.ofNat n))
      | .uint8 n => return .reg (← emitConst (UInt256.ofNat n.toNat))
      | .uint16 n => return .reg (← emitConst (UInt256.ofNat n.toNat))
      | .uint32 n => return .reg (← emitConst (UInt256.ofNat n.toNat))
      | .uint64 n => return .reg (← emitConst (UInt256.ofNat n.toNat))
      | .usize n => return .reg (← emitConst (UInt256.ofNat n.toNat))
      | .str s => return .strLit s
    | .proj _ idx structFid _ =>
      let env := (← get).env
      if isErasedType env ty then return .erased
      let sv := fvars.getD structFid .erased
      match sv with
      | .ctorVal _ fs =>
        if idx < fs.size then return fs[idx]! else return .erased
      | .reg r =>
        -- Single-field wrapper projection (e.g. `UInt256.val`, `BitVec.toFin`)
        if idx == 0 then return .reg r
        else throw s!"lowering: projection .{idx} on scalar reg v{r}"
      | .erased => return .erased
      | _ => throw s!"lowering: unsupported projection .{idx} on {repr sv}"
    | .fvar fid args =>
      let v := fvars.getD fid .erased
      if args.isEmpty then return v
      else
        -- Applying an erased/state argument to an already-computed value
        let argVals ← args.mapM (lowerArg fvars)
        if argVals.all LVal.isAllErased then return v
        else throw s!"lowering: higher-order application to FVar {fid.name} not supported"
    | .const declName _ args _ =>
      let argVals ← args.mapM (lowerArg fvars)
      -- 1. Check active self-tail-recursion loops (e.g. `isqrtLoop`)
      let st ← get
      if let some loopInfo := st.activeLoops.find? (·.declName == declName) then
        let mut jmpRegs : List VReg := []
        for i in [:loopInfo.paramShapes.size] do
          let av := if i < argVals.size then argVals[i]! else .erased
          let rs ← packToShape av loopInfo.paramShapes[i]!
          jmpRegs := jmpRegs ++ rs
        finishBlock (.jmp loopInfo.headerBlock jmpRegs)
        return .halted
      -- 2. Try built-in primitives & intrinsics
      if let some v ← tryLowerPrimitive declName argVals then
        return v
      -- 3. Inline user-defined LCNF declaration (supporting both acyclic helpers and self-tail-rec!)
      inlineDecl declName argVals ty

  inlineDecl (declName : Name) (argVals : Array LVal) (resultTy : Expr) : LowerM LVal := do
    let st ← get
    if st.inlineDepth > 64 then
      throw s!"lowering: exceeded max inlining depth (64) at {declName} (non-tail mutual recursion?)"
    let some decl := lookupDecl? st.env declName
      | throw s!"lowering: unknown Lean declaration '{declName}' (missing from LCNF monoExt/baseExt)"
    let .code body := decl.value
      | throw s!"lowering: extern declaration '{declName}' is not supported on EVM"
    let env := st.env
    let retShape := typeShape env resultTy
    let isSelfRec := codeCallsSelf declName body

    if isSelfRec then
      -- Lower self-tail-recursive function as a zero-allocation SSA loop!
      let headerBid ← freshBlock
      let exitBid ← freshBlock
      let mut pShapes : Array ValShape := #[]
      let mut pRegs : List VReg := []
      let mut initRegs : List VReg := []
      let mut bodyFVars : Std.HashMap FVarId LVal := {}
      for i in [:decl.params.size] do
        let p := decl.params[i]!
        let sh := typeShape env p.type
        pShapes := pShapes.push sh
        let (lv, rs) ← allocForShape sh
        pRegs := pRegs ++ rs
        bodyFVars := bodyFVars.insert p.fvarId lv
        let av := if i < argVals.size then argVals[i]! else .erased
        let irs ← packToShape av sh
        initRegs := initRegs ++ irs
      -- Jump from caller into loop header with initial arguments
      finishBlock (.jmp headerBid initRegs)
      startBlock headerBid pRegs
      let loopInfo : LoopInfo := {
        declName := declName
        headerBlock := headerBid
        paramShapes := pShapes
        paramRegs := pRegs
      }
      let (retVal, retRegs) ← allocForShape retShape
      modify fun s => { s with inlineDepth := s.inlineDepth + 1, activeLoops := loopInfo :: s.activeLoops }
      lowerCode bodyFVars {} (some (exitBid, retShape)) body
      modify fun s => { s with inlineDepth := s.inlineDepth - 1, activeLoops := s.activeLoops.tail! }
      -- Continue caller execution at `exitBid` receiving `retRegs`
      startBlock exitBid retRegs
      return retVal
    else
      -- Acyclic helper inlining: bind params directly and join at `exitBid`
      let exitBid ← freshBlock
      let mut bodyFVars : Std.HashMap FVarId LVal := {}
      for i in [:decl.params.size] do
        let p := decl.params[i]!
        let av := if i < argVals.size then argVals[i]! else .erased
        bodyFVars := bodyFVars.insert p.fvarId (if isErasedType env p.type then .erased else av)
      let (retVal, retRegs) ← allocForShape retShape
      modify fun s => { s with inlineDepth := s.inlineDepth + 1 }
      lowerCode bodyFVars {} (some (exitBid, retShape)) body
      modify fun s => { s with inlineDepth := s.inlineDepth - 1 }
      -- If the helper exited via at least one jump to `exitBid`, continue at `exitBid`;
      -- otherwise every path inside the helper already halted (`return`/`revert`)!
      let stAfter ← get
      let exitTargeted := stAfter.finishedBlocks.any fun b => b.term.successors.contains exitBid
      if exitTargeted then
        startBlock exitBid retRegs
        -- If resultTy or decl.type returns `EvmStep α` / `EvmM α`, wrap in `.ctorVal 0 #[retVal, .erased]`
        -- so the caller's `EvmStep` `cases` constant-folds with zero runtime tag check!
        let rec returnsEvmStep (e : Expr) (fuel : Nat) : Bool :=
          match fuel with
          | 0 => false
          | fuel' + 1 =>
            match e.consumeMData with
            | .forallE _ _ body _ => returnsEvmStep body fuel'
            | other =>
              match other.getAppFn.consumeMData with
              | .const n _ => n == ``LeanEVM.EvmStep || n == ``LeanEVM.EvmM
              | _ => false
        if returnsEvmStep resultTy 16 || returnsEvmStep decl.type 16 then
          return .ctorVal 0 #[retVal, .erased]
        else
          return retVal
      else
        return .halted

/-- Lower a top-level Lean 4 `EvmM Unit` contract entrypoint from `Environment` into `IRProg`. -/
def lowerEntrypoint (env : Environment) (declName : Name) : Except String IRProg := do
  let some decl := lookupDecl? env declName
    | throw s!"entrypoint '{declName}' not found in LCNF monoExt/baseExt (did you run `lake build`?)"
  let .code body := decl.value
    | throw s!"entrypoint '{declName}' has no LCNF code body"
  let mut fvars : Std.HashMap FVarId LVal := {}
  for p in decl.params do
    if isErasedType env p.type then
      fvars := fvars.insert p.fvarId .erased
    else
      throw s!"entrypoint '{declName}' parameter '{p.binderName}' must be erased (expected `EvmM Unit`)"
  let initSt : LowerState := { env := env }
  let ((), finalSt) ← (lowerCode fvars {} none body).run initSt
  let finalBlocks :=
    if finalSt.blockClosed then finalSt.finishedBlocks
    else finalSt.finishedBlocks ++ [{
      id := finalSt.curBlock
      params := finalSt.curParams
      stmts := finalSt.curStmts
      term := .evmStop
    }]
  return {
    entryName := declName.toString
    entry := {
      name := declName.toString
      params := []
      blocks := finalBlocks
      entry := 0
      maxScratchBytes := 96
    }
  }

end LeanEVM.Compiler
