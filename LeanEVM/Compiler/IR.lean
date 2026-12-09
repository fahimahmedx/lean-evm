/-
  LeanEVM.Compiler.IR — Typed SSA `EvmIR` and its formal operational semantics (`evalIRProg`).

  Design (modeled on `aeyakovenko/lean-svm`'s `SbfIR`):
  - Every `VReg` holds a 256-bit EVM word (`UInt256`).
  - Zero runtime heap: `keccak1`, `keccak2`, `log`, `evmReturn`, and `evmRevert` use
    statically bounded scratchpad memory (`0x00..0x5f`, ≤ 96 bytes).
  - Basic blocks use SSA block parameters (`params`) and explicit jump arguments (`args`),
    eliminating phi-node ambiguity and enabling clean block-level translation validation.
-/
import LeanEVM.Types
import LeanEVM.Keccak256

namespace LeanEVM.Compiler

open LeanEVM

abbrev VReg := Nat
abbrev BlockId := Nat
abbrev FuncId := Nat

/-- Pure (storage/memory/log-independent) 256-bit EVM operations. -/
inductive PureOp where
  | const (val : UInt256)
  | copy
  -- Arithmetic (2-arg except addmod/mulmod 3-arg)
  | add | sub | mul | div | sdiv | mod | smod | addmod | mulmod | exp | signextend
  -- Comparisons (return 0 or 1 as UInt256)
  | lt | gt | slt | sgt | eq | iszero
  -- Bitwise (+ Base Denim EIP-7939 CLZ)
  | land | lor | lxor | lnot | byte | shl | shr | sar | clz
  -- Read-only environment (constant within a single message call)
  | address | origin | caller | callvalue | calldatasize | calldataload
  | gasprice | timestamp | number | chainid | selfbalance | basefee
  -- Zero-heap pure crypto (static scratchpad 0x00..0x3f)
  | keccak1 | keccak2
  deriving DecidableEq, Repr

namespace PureOp

/-- Expected argument arity of each `PureOp`. -/
def arity : PureOp → Nat
  | .const _ | .address | .origin | .caller | .callvalue | .calldatasize
  | .gasprice | .timestamp | .number | .chainid | .selfbalance | .basefee => 0
  | .copy | .iszero | .lnot | .clz | .calldataload | .keccak1 => 1
  | .add | .sub | .mul | .div | .sdiv | .mod | .smod | .exp | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .land | .lor | .lxor | .byte | .shl | .shr | .sar
  | .keccak2 => 2
  | .addmod | .mulmod => 3

/-- True if the op depends only on its arguments (not on `EvmEnv`). -/
def isEnvIndependent : PureOp → Bool
  | .address | .origin | .caller | .callvalue | .calldatasize | .calldataload
  | .gasprice | .timestamp | .number | .chainid | .selfbalance | .basefee => false
  | _ => true

/-- Formal semantics of a `PureOp` on concrete `UInt256` arguments and `EvmEnv`. -/
def eval (env : EvmEnv) (op : PureOp) (args : List UInt256) : UInt256 :=
  match op, args with
  | .const v, _ => v
  | .copy, [a] => a
  | .add, [a, b] => UInt256.add a b
  | .sub, [a, b] => UInt256.sub a b
  | .mul, [a, b] => UInt256.mul a b
  | .div, [a, b] => UInt256.div a b
  | .sdiv, [a, b] => UInt256.sdiv a b
  | .mod, [a, b] => UInt256.mod a b
  | .smod, [a, b] => UInt256.smod a b
  | .addmod, [a, b, m] => UInt256.addmod a b m
  | .mulmod, [a, b, m] => UInt256.mulmod a b m
  | .exp, [a, b] => UInt256.exp a b
  | .signextend, [b, x] => UInt256.signextend b x
  | .lt, [a, b] => UInt256.ofBool (UInt256.lt a b)
  | .gt, [a, b] => UInt256.ofBool (UInt256.gt a b)
  | .slt, [a, b] => UInt256.ofBool (UInt256.slt a b)
  | .sgt, [a, b] => UInt256.ofBool (UInt256.sgt a b)
  | .eq, [a, b] => UInt256.ofBool (UInt256.eq a b)
  | .iszero, [a] => UInt256.ofBool (UInt256.isZero a)
  | .land, [a, b] => UInt256.land a b
  | .lor, [a, b] => UInt256.lor a b
  | .lxor, [a, b] => UInt256.lxor a b
  | .lnot, [a] => UInt256.lnot a
  | .byte, [i, x] => UInt256.byte i x
  | .shl, [sh, v] => UInt256.shl sh v
  | .shr, [sh, v] => UInt256.shr sh v
  | .sar, [sh, v] => UInt256.sar sh v
  | .clz, [x] => UInt256.clz x
  | .address, _ => env.selfAddress
  | .origin, _ => env.origin
  | .caller, _ => env.caller
  | .callvalue, _ => env.callvalue
  | .calldatasize, _ => UInt256.ofNat env.calldata.size
  | .calldataload, [off] => UInt256.readWordAt env.calldata off.toNat
  | .gasprice, _ => env.gasPrice
  | .timestamp, _ => env.timestamp
  | .number, _ => env.blockNumber
  | .chainid, _ => env.chainId
  | .selfbalance, _ => env.selfBalance
  | .basefee, _ => env.baseFee
  | .keccak1, [a] => Keccak256.hashWord1 a
  | .keccak2, [a, b] => Keccak256.hashWord2 a b
  | _, _ => 0

def format : PureOp → String
  | .const v => s!"const 0x{String.ofList (Nat.toDigits 16 v.toNat)}"
  | .copy => "copy"
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .div => "div" | .sdiv => "sdiv" | .mod => "mod" | .smod => "smod"
  | .addmod => "addmod" | .mulmod => "mulmod" | .exp => "exp" | .signextend => "signextend"
  | .lt => "lt" | .gt => "gt" | .slt => "slt" | .sgt => "sgt" | .eq => "eq" | .iszero => "iszero"
  | .land => "and" | .lor => "or" | .lxor => "xor" | .lnot => "not"
  | .byte => "byte" | .shl => "shl" | .shr => "shr" | .sar => "sar" | .clz => "clz"
  | .address => "address" | .origin => "origin" | .caller => "caller"
  | .callvalue => "callvalue" | .calldatasize => "calldatasize" | .calldataload => "calldataload"
  | .gasprice => "gasprice" | .timestamp => "timestamp" | .number => "number"
  | .chainid => "chainid" | .selfbalance => "selfbalance" | .basefee => "basefee"
  | .keccak1 => "keccak1" | .keccak2 => "keccak2"

end PureOp

/-- Straight-line SSA statement inside a basic block. -/
inductive IRStmt where
  | pureOp (dst : VReg) (op : PureOp) (args : List VReg)
  | sload (dst : VReg) (slot : VReg)
  | sstore (slot : VReg) (val : VReg)
  | tload (dst : VReg) (slot : VReg)
  | tstore (slot : VReg) (val : VReg)
  | log (topics : List VReg) (dataWords : List VReg)
  deriving DecidableEq, Repr

namespace IRStmt

def defReg? : IRStmt → Option VReg
  | .pureOp dst _ _ | .sload dst _ | .tload dst _ => some dst
  | .sstore _ _ | .tstore _ _ | .log _ _ => none

def usedRegs : IRStmt → List VReg
  | .pureOp _ _ args => args
  | .sload _ slot | .tload _ slot => [slot]
  | .sstore slot val | .tstore slot val => [slot, val]
  | .log topics dataWords => topics ++ dataWords

def isPure : IRStmt → Bool
  | .pureOp _ _ _ => true
  | _ => false

def substUses (f : VReg → VReg) : IRStmt → IRStmt
  | .pureOp dst op args => .pureOp dst op (args.map f)
  | .sload dst slot => .sload dst (f slot)
  | .sstore slot val => .sstore (f slot) (f val)
  | .tload dst slot => .tload dst (f slot)
  | .tstore slot val => .tstore (f slot) (f val)
  | .log topics dataWords => .log (topics.map f) (dataWords.map f)

def format : IRStmt → String
  | .pureOp dst op args =>
    let argStr := String.intercalate ", " (args.map fun r => s!"v{r}")
    s!"  v{dst} := {op.format}({argStr})"
  | .sload dst slot => s!"  v{dst} := sload(v{slot})"
  | .sstore slot val => s!"  sstore(v{slot}, v{val})"
  | .tload dst slot => s!"  v{dst} := tload(v{slot})"
  | .tstore slot val => s!"  tstore(v{slot}, v{val})"
  | .log topics data =>
    let ts := String.intercalate ", " (topics.map fun r => s!"v{r}")
    let ds := String.intercalate ", " (data.map fun r => s!"v{r}")
    s!"  log{topics.length}([{ts}], [{ds}])"

end IRStmt

/-- Basic block terminator. -/
inductive IRTerm where
  | jmp (target : BlockId) (args : List VReg)
  | br (cond : VReg) (thenBlk : BlockId) (thenArgs : List VReg)
       (elseBlk : BlockId) (elseArgs : List VReg)
  | evmReturn (words : List VReg)   -- 0..3 words written to static scratchpad 0x00..0x5f
  | evmRevert (code? : Option VReg) -- none => REVERT(0,0); some r => MSTORE(0,r); REVERT(0,32)
  | evmStop
  | unreach
  deriving DecidableEq, Repr

namespace IRTerm

def usedRegs : IRTerm → List VReg
  | .jmp _ args => args
  | .br cond _ tArgs _ eArgs => cond :: (tArgs ++ eArgs)
  | .evmReturn words => words
  | .evmRevert (some r) => [r]
  | .evmRevert none | .evmStop | .unreach => []

def successors : IRTerm → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | _ => []

def substUses (f : VReg → VReg) : IRTerm → IRTerm
  | .jmp t args => .jmp t (args.map f)
  | .br cond t tArgs e eArgs => .br (f cond) t (tArgs.map f) e (eArgs.map f)
  | .evmReturn words => .evmReturn (words.map f)
  | .evmRevert (some r) => .evmRevert (some (f r))
  | .evmRevert none => .evmRevert none
  | .evmStop => .evmStop
  | .unreach => .unreach

def format : IRTerm → String
  | .jmp t args =>
    let a := String.intercalate ", " (args.map fun r => s!"v{r}")
    s!"  jmp B{t}({a})"
  | .br cond t tArgs e eArgs =>
    let ta := String.intercalate ", " (tArgs.map fun r => s!"v{r}")
    let ea := String.intercalate ", " (eArgs.map fun r => s!"v{r}")
    s!"  br v{cond} ? B{t}({ta}) : B{e}({ea})"
  | .evmReturn words =>
    let ws := String.intercalate ", " (words.map fun r => s!"v{r}")
    s!"  return [{ws}]"
  | .evmRevert (some r) => s!"  revert(v{r})"
  | .evmRevert none => "  revert()"
  | .evmStop => "  stop"
  | .unreach => "  unreachable"

end IRTerm

/-- An SSA basic block with explicit block parameters. -/
structure IRBlock where
  id : BlockId
  params : List VReg := []
  stmts : List IRStmt := []
  term : IRTerm := .unreach
  deriving DecidableEq, Repr

def IRBlock.format (b : IRBlock) : String :=
  let ps := String.intercalate ", " (b.params.map fun r => s!"v{r}")
  let hdr := s!"B{b.id}({ps}):"
  let body := b.stmts.map IRStmt.format
  String.intercalate "\n" (hdr :: body ++ [b.term.format])

/-- An `EvmIR` function (entrypoint or helper). Zero runtime heap (`heapBytes = 0`). -/
structure IRFunc where
  name : String
  params : List VReg := []
  blocks : List IRBlock := []
  entry : BlockId := 0
  maxScratchBytes : Nat := 96
  deriving DecidableEq, Repr

def IRFunc.findBlock? (f : IRFunc) (bid : BlockId) : Option IRBlock :=
  f.blocks.find? (·.id == bid)

def IRFunc.format (f : IRFunc) : String :=
  let ps := String.intercalate ", " (f.params.map fun r => s!"v{r}")
  let hdr := s!"fn {f.name}({ps}) [scratch≤{f.maxScratchBytes}B, heap=0B] \{"
  let bs := f.blocks.map IRBlock.format
  String.intercalate "\n" (hdr :: bs ++ ["}"])

/-- Whole compiled `EvmIR` contract program. -/
structure IRProg where
  entryName : String
  entry : IRFunc
  deriving DecidableEq, Repr

def IRProg.format (p : IRProg) : String := p.entry.format

-- ============================================================================
-- Formal Operational Semantics of `EvmIR`
-- ============================================================================

abbrev RegEnv := VReg → UInt256

def RegEnv.empty : RegEnv := fun _ => 0

def RegEnv.set (ρ : RegEnv) (r : VReg) (v : UInt256) : RegEnv :=
  fun k => if k == r then v else ρ k

def RegEnv.setMany (ρ : RegEnv) : List VReg → List UInt256 → RegEnv
  | r :: rs, v :: vs => RegEnv.setMany (ρ.set r v) rs vs
  | _, _ => ρ

/-- World state during `EvmIR` execution (zero heap, static scratchpad is internal). -/
structure IRWorld where
  storage : UInt256 → UInt256 := fun _ => 0
  transient : UInt256 → UInt256 := fun _ => 0
  logs : List EvmLog := []
  env : EvmEnv := {}

/-- Observable execution outcome of an `EvmIR` program. -/
inductive IROutcome where
  | returned (data : ByteArray) (world : IRWorld)
  | reverted (data : ByteArray) (world : IRWorld)
  | stuck
  | outOfFuel

/-- Concatenate 32-byte big-endian encodings of a list of words. -/
def encodeWords : List UInt256 → ByteArray
  | [] => ByteArray.empty
  | w :: ws => w.toBytes32 ++ encodeWords ws

/-- Execute one `IRStmt`. -/
def evalStmt (ρ : RegEnv) (w : IRWorld) : IRStmt → RegEnv × IRWorld
  | .pureOp dst op args =>
    let vals := args.map ρ
    (ρ.set dst (PureOp.eval w.env op vals), w)
  | .sload dst slot =>
    (ρ.set dst (w.storage (ρ slot)), w)
  | .sstore slot val =>
    let s := ρ slot
    let v := ρ val
    (ρ, { w with storage := fun k => if k == s then v else w.storage k })
  | .tload dst slot =>
    (ρ.set dst (w.transient (ρ slot)), w)
  | .tstore slot val =>
    let s := ρ slot
    let v := ρ val
    (ρ, { w with transient := fun k => if k == s then v else w.transient k })
  | .log topics dataWords =>
    let ts := topics.map ρ
    let data := encodeWords (dataWords.map ρ)
    (ρ, { w with logs := w.logs ++ [{ topics := ts, data }] })

/-- Execute a list of statements sequentially. -/
def evalStmts (ρ : RegEnv) (w : IRWorld) : List IRStmt → RegEnv × IRWorld
  | [] => (ρ, w)
  | s :: rest =>
    let (ρ', w') := evalStmt ρ w s
    evalStmts ρ' w' rest

theorem evalStmts_nil (ρ : RegEnv) (w : IRWorld) : evalStmts ρ w [] = (ρ, w) := rfl

theorem evalStmts_cons (ρ : RegEnv) (w : IRWorld) (s : IRStmt) (rest : List IRStmt) :
    evalStmts ρ w (s :: rest) =
      let (ρ', w') := evalStmt ρ w s
      evalStmts ρ' w' rest := rfl

theorem evalStmts_append (ρ : RegEnv) (w : IRWorld) (xs ys : List IRStmt) :
    evalStmts ρ w (xs ++ ys) =
      let (ρ', w') := evalStmts ρ w xs
      evalStmts ρ' w' ys := by
  induction xs generalizing ρ w with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, evalStmts_cons, ih]

/-- Fuel-indexed execution of an `IRFunc` starting at block `bid`. -/
def evalIRFunc (f : IRFunc) (bid : BlockId) (ρ : RegEnv) (w : IRWorld) : Nat → IROutcome
  | 0 => .outOfFuel
  | fuel + 1 =>
    match f.findBlock? bid with
    | none => .stuck
    | some blk =>
      let (ρ', w') := evalStmts ρ w blk.stmts
      match blk.term with
      | .jmp target args =>
        match f.findBlock? target with
        | none => .stuck
        | some tblk =>
          let ρ'' := RegEnv.setMany ρ' tblk.params (args.map ρ')
          evalIRFunc f target ρ'' w' fuel
      | .br cond t tArgs e eArgs =>
        let c := ρ' cond
        let (target, args) := if c != 0 then (t, tArgs) else (e, eArgs)
        match f.findBlock? target with
        | none => .stuck
        | some tblk =>
          let ρ'' := RegEnv.setMany ρ' tblk.params (args.map ρ')
          evalIRFunc f target ρ'' w' fuel
      | .evmReturn words =>
        .returned (encodeWords (words.map ρ')) w'
      | .evmRevert (some r) =>
        .reverted (ρ' r).toBytes32 w'
      | .evmRevert none =>
        .reverted ByteArray.empty w'
      | .evmStop =>
        .returned ByteArray.empty w'
      | .unreach => .stuck

/-- Top-level `EvmIR` program evaluation starting from `entry` with empty register env. -/
def evalIRProg (p : IRProg) (w : IRWorld) (fuel : Nat) : IROutcome :=
  evalIRFunc p.entry p.entry.entry RegEnv.empty w fuel

end LeanEVM.Compiler
