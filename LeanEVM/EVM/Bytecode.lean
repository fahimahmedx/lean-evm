/-
  LeanEVM.EVM.Bytecode — Deterministic fixed-point label resolution, Base Denim bytecode
  assembly, deployment initcode wrapper, and exact disassembler/JUMPDEST analyzer.
-/
import LeanEVM.Types
import LeanEVM.EVM.ISA
import Std.Data.HashMap

namespace LeanEVM.EVM

/-- Byte size of a `PUSH` encoding for a PC offset (always ≥ 1 byte: `PUSH1..PUSH4`). -/
def pushOffsetWidth (pc : Nat) : Nat :=
  if pc < 256 then 1
  else if pc < 65536 then 2
  else if pc < 16777216 then 3
  else 4

/-- Encode a jump target PC using a uniform label width (`1..4` bytes). -/
def pushOffsetInsn (width : Nat) (pc : Nat) : Insn :=
  .push width (UInt256.ofNat pc)

/-- Compute exact label byte offsets given a fixed `labelWidth` (bytes per `PUSH_LABEL` immediate). -/
def computeLabelOffsets (items : Array AsmItem) (labelWidth : Nat) :
    Std.HashMap Nat Nat × Nat := Id.run do
  let mut offsets : Std.HashMap Nat Nat := {}
  let mut pc : Nat := 0
  for item in items do
    match item with
    | .insn i => pc := pc + i.byteSize
    | .label id =>
      offsets := offsets.insert id pc
      pc := pc + 1 -- JUMPDEST is 1 byte
    | .pushLabel _ =>
      pc := pc + (1 + labelWidth)
  return (offsets, pc)

/-- Resolve all symbolic `AsmItem`s into concrete `Insn`s using deterministic fixed-point
    label width selection (`PUSH1` if code < 256 B, `PUSH2` if < 65,536 B, etc.). -/
def resolveAsm (items : Array AsmItem) :
    Except String (Array Insn × Std.HashMap Nat Nat × Nat) := do
  -- Find smallest uniform labelWidth in {1, 2, 3, 4} such that total code size < 2^(8*labelWidth)
  let mut chosenWidth : Nat := 4
  let mut chosenOffsets : Std.HashMap Nat Nat := {}
  for w in [1, 2, 3, 4] do
    let (offs, totalSize) := computeLabelOffsets items w
    if totalSize < (1 <<< (8 * w)) then
      chosenWidth := w
      chosenOffsets := offs
      break
  -- Verify no duplicate labels and emit concrete instructions
  let mut seen : Std.HashMap Nat Bool := {}
  let mut out : Array Insn := Array.mkEmpty items.size
  for item in items do
    match item with
    | .insn i =>
      if !i.isWellFormed then
        throw s!"ill-formed EVM instruction: {i.format}"
      out := out.push i
    | .label id =>
      if seen.contains id then
        throw s!"duplicate assembly label L{id}"
      seen := seen.insert id true
      out := out.push .jumpdest
    | .pushLabel id =>
      match chosenOffsets.get? id with
      | some targetPc => out := out.push (pushOffsetInsn chosenWidth targetPc)
      | none => throw s!"undefined assembly label L{id}"
  return (out, chosenOffsets, chosenWidth)

/-- Encode an array of concrete EVM instructions into raw bytecode. -/
def encodeInsns (insns : Array Insn) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in insns do
    out := out ++ i.encode
  return out

/-- Assemble symbolic `AsmItem`s into concrete runtime bytecode + concrete instruction list. -/
def assembleRuntime (items : Array AsmItem) : Except String (ByteArray × Array Insn) := do
  let (insns, _, _) ← resolveAsm items
  let bytes := encodeInsns insns
  if bytes.size > maxRuntimeCodeSize then
    throw s!"runtime bytecode size {bytes.size} exceeds Base Denim EIP-7954 limit ({maxRuntimeCodeSize})"
  return (bytes, insns)

/-- Assemble as `assembleRuntime`, also reporting the layout the assembler chose: the label
    width and the PC of every label. The layout is a claim, not a trusted result; the
    certified pipeline re-checks it against the emitted bytes (`Compiler.validateLayout`). -/
def assembleRuntimeWithLayout (items : Array AsmItem) :
    Except String (ByteArray × Array Insn × Nat × List (Nat × Nat)) := do
  let (insns, offsets, width) ← resolveAsm items
  let bytes := encodeInsns insns
  if bytes.size > maxRuntimeCodeSize then
    throw s!"runtime bytecode size {bytes.size} exceeds Base Denim EIP-7954 limit ({maxRuntimeCodeSize})"
  return (bytes, insns, width, offsets.toList)

/-- Wrap runtime bytecode into minimal standard EVM deployment initcode.
    When `ownerSlot? = some slot`, atomically stores `CALLER` (the `CREATE` deployer)
    into storage `slot` during deployment before returning `runtime`, preventing
    unauthenticated initializer front-running (CWE-862). -/
def wrapInitcode (runtime : ByteArray) (ownerSlot? : Option Nat := none) : ByteArray :=
  let ownerPrefix : Array Insn :=
    match ownerSlot? with
    | none => #[]
    | some slot => #[.caller, Insn.pushWord (UInt256.ofNat slot), .sstore]
  let prefixBytes := ownerPrefix.foldl (fun acc i => acc + i.byteSize) 0
  let sizeInsn := Insn.pushWord (UInt256.ofNat runtime.size)
  -- Header layout: ownerPrefix | sizeInsn | DUP1(1) | PUSH1 hdrLen(2) | PUSH0(1) | CODECOPY(1) | PUSH0(1) | RETURN(1)
  let hdrLen := prefixBytes + sizeInsn.byteSize + 1 + 2 + 1 + 1 + 1 + 1
  let hdrInsns : Array Insn := ownerPrefix ++ #[
    sizeInsn,
    .dup 1,
    .push 1 (UInt256.ofNat hdrLen),
    .push0,
    .codecopy,
    .push0,
    .ret
  ]
  encodeInsns hdrInsns ++ runtime

/-- Format a ByteArray as lowercase hex string (no `0x` prefix). -/
def toHex (bs : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [:bs.size] do
    let b := (bs.get! i).toNat
    chars := chars.push digits[b >>> 4]!
    chars := chars.push digits[b &&& 0xf]!
  return String.ofList chars.toList

-- ============================================================================
-- Exact Base Denim Bytecode Disassembler & JUMPDEST Analysis
-- ============================================================================

/-- Big-endian value of the `n` bytes of `code` starting at `off`, accumulated onto `acc`.
    Structurally recursive so that it also reduces inside the kernel. -/
def readBE (code : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | off, n + 1, acc => readBE code (off + 1) n ((acc <<< 8) ||| (code.get! off).toNat)

/-- Decode one Base Denim EVM instruction at `pc` in `code`.
    Returns `some (insn, nextPc)` or `none` if truncated / invalid EIP-8024 immediate / unknown opcode. -/
def decodeAt (code : ByteArray) (pc : Nat) : Option (Insn × Nat) :=
  if pc < code.size then
    let op := (code.get! pc).toNat
    match op with
    | 0x00 => some (.stop, pc + 1)
    | 0x01 => some (.add, pc + 1)
    | 0x02 => some (.mul, pc + 1)
    | 0x03 => some (.sub, pc + 1)
    | 0x04 => some (.div, pc + 1)
    | 0x05 => some (.sdiv, pc + 1)
    | 0x06 => some (.mod, pc + 1)
    | 0x07 => some (.smod, pc + 1)
    | 0x08 => some (.addmod, pc + 1)
    | 0x09 => some (.mulmod, pc + 1)
    | 0x0a => some (.exp, pc + 1)
    | 0x0b => some (.signextend, pc + 1)
    | 0x10 => some (.lt, pc + 1)
    | 0x11 => some (.gt, pc + 1)
    | 0x12 => some (.slt, pc + 1)
    | 0x13 => some (.sgt, pc + 1)
    | 0x14 => some (.eq, pc + 1)
    | 0x15 => some (.iszero, pc + 1)
    | 0x16 => some (.land, pc + 1)
    | 0x17 => some (.lor, pc + 1)
    | 0x18 => some (.lxor, pc + 1)
    | 0x19 => some (.lnot, pc + 1)
    | 0x1a => some (.byte, pc + 1)
    | 0x1b => some (.shl, pc + 1)
    | 0x1c => some (.shr, pc + 1)
    | 0x1d => some (.sar, pc + 1)
    | 0x1e => some (.clz, pc + 1)
    | 0x20 => some (.keccak256, pc + 1)
    | 0x30 => some (.address, pc + 1)
    | 0x31 => some (.balance, pc + 1)
    | 0x32 => some (.origin, pc + 1)
    | 0x33 => some (.caller, pc + 1)
    | 0x34 => some (.callvalue, pc + 1)
    | 0x35 => some (.calldataload, pc + 1)
    | 0x36 => some (.calldatasize, pc + 1)
    | 0x37 => some (.calldatacopy, pc + 1)
    | 0x38 => some (.codesize, pc + 1)
    | 0x39 => some (.codecopy, pc + 1)
    | 0x3a => some (.gasprice, pc + 1)
    | 0x3d => some (.returndatasize, pc + 1)
    | 0x3e => some (.returndatacopy, pc + 1)
    | 0x42 => some (.timestamp, pc + 1)
    | 0x43 => some (.number, pc + 1)
    | 0x46 => some (.chainid, pc + 1)
    | 0x47 => some (.selfbalance, pc + 1)
    | 0x48 => some (.basefee, pc + 1)
    | 0x50 => some (.pop, pc + 1)
    | 0x51 => some (.mload, pc + 1)
    | 0x52 => some (.mstore, pc + 1)
    | 0x53 => some (.mstore8, pc + 1)
    | 0x54 => some (.sload, pc + 1)
    | 0x55 => some (.sstore, pc + 1)
    | 0x56 => some (.jump, pc + 1)
    | 0x57 => some (.jumpi, pc + 1)
    | 0x58 => some (.pc, pc + 1)
    | 0x59 => some (.msize, pc + 1)
    | 0x5a => some (.gas, pc + 1)
    | 0x5b => some (.jumpdest, pc + 1)
    | 0x5c => some (.tload, pc + 1)
    | 0x5d => some (.tstore, pc + 1)
    | 0x5e => some (.mcopy, pc + 1)
    | 0x5f => some (.push0, pc + 1)
    | 0xa0 => some (.log0, pc + 1)
    | 0xa1 => some (.log1, pc + 1)
    | 0xa2 => some (.log2, pc + 1)
    | 0xa3 => some (.log3, pc + 1)
    | 0xa4 => some (.log4, pc + 1)
    | 0xe6 => -- EIP-8024 DUPN
      if pc + 1 < code.size then
        let imm := (code.get! (pc + 1)).toNat
        if isValidSingleImm imm then some (.dupn (decodeSingle imm), pc + 2) else none
      else none
    | 0xe7 => -- EIP-8024 SWAPN
      if pc + 1 < code.size then
        let imm := (code.get! (pc + 1)).toNat
        if isValidSingleImm imm then some (.swapn (decodeSingle imm), pc + 2) else none
      else none
    | 0xe8 => -- EIP-8024 EXCHANGE
      if pc + 1 < code.size then
        let imm := (code.get! (pc + 1)).toNat
        if isValidPairImm imm then
          let (n, m) := decodePair imm
          some (.exchange n m, pc + 2)
        else none
      else none
    | 0xf3 => some (.ret, pc + 1)
    | 0xfd => some (.revert, pc + 1)
    | 0xfe => some (.invalid, pc + 1)
    | _ =>
      if 0x60 ≤ op ∧ op ≤ 0x7f then
        let n := op - 0x5f
        if pc + 1 + n ≤ code.size then
          some (.push n (UInt256.ofNat (readBE code (pc + 1) n 0)), pc + 1 + n)
        else none
      else if 0x80 ≤ op ∧ op ≤ 0x8f then
        some (.dup (op - 0x7f), pc + 1)
      else if 0x90 ≤ op ∧ op ≤ 0x9f then
        some (.swap (op - 0x8f), pc + 1)
      else
        none
  else none

/-- Disassemble an entire Base Denim bytecode buffer into `(pc, Insn)` pairs. -/
def decodeBytecode (code : ByteArray) : Option (List (Nat × Insn)) :=
  let rec go (pc : Nat) (fuel : Nat) (acc : List (Nat × Insn)) : Option (List (Nat × Insn)) :=
    if pc == code.size then some acc.reverse
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match decodeAt code pc with
        | some (insn, nextPc) =>
          if nextPc > pc then go nextPc fuel' ((pc, insn) :: acc) else none
        | none => none
  go 0 (code.size + 1) []

/-- Compute the set of valid `JUMPDEST` PCs in a decoded instruction stream. -/
def collectJumpDests (decoded : List (Nat × Insn)) : List Nat :=
  decoded.filterMap fun (pc, insn) =>
    match insn with
    | .jumpdest => some pc
    | _ => none

end LeanEVM.EVM
