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

/-- Big-endian value of a byte list, accumulated onto `acc`. -/
def beValue : List UInt8 → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => beValue bs ((acc <<< 8) ||| b.toNat)

/-- Decode the Base Denim EVM instruction at the head of `bytes`.
    Returns it with its encoded length, or `none` if truncated / invalid EIP-8024 immediate /
    unknown opcode.

    Written over a byte list, consumed front to back, so that it reduces quickly in the
    kernel: `certified_contract` has the kernel re-run the layout validator on real bytecode. -/
def decodeBytes : List UInt8 → Option (Insn × Nat)
  | [] => none
  | opByte :: rest =>
    let op := opByte.toNat
    match op with
    | 0x00 => some (.stop, 1)
    | 0x01 => some (.add, 1)
    | 0x02 => some (.mul, 1)
    | 0x03 => some (.sub, 1)
    | 0x04 => some (.div, 1)
    | 0x05 => some (.sdiv, 1)
    | 0x06 => some (.mod, 1)
    | 0x07 => some (.smod, 1)
    | 0x08 => some (.addmod, 1)
    | 0x09 => some (.mulmod, 1)
    | 0x0a => some (.exp, 1)
    | 0x0b => some (.signextend, 1)
    | 0x10 => some (.lt, 1)
    | 0x11 => some (.gt, 1)
    | 0x12 => some (.slt, 1)
    | 0x13 => some (.sgt, 1)
    | 0x14 => some (.eq, 1)
    | 0x15 => some (.iszero, 1)
    | 0x16 => some (.land, 1)
    | 0x17 => some (.lor, 1)
    | 0x18 => some (.lxor, 1)
    | 0x19 => some (.lnot, 1)
    | 0x1a => some (.byte, 1)
    | 0x1b => some (.shl, 1)
    | 0x1c => some (.shr, 1)
    | 0x1d => some (.sar, 1)
    | 0x1e => some (.clz, 1)
    | 0x20 => some (.keccak256, 1)
    | 0x30 => some (.address, 1)
    | 0x31 => some (.balance, 1)
    | 0x32 => some (.origin, 1)
    | 0x33 => some (.caller, 1)
    | 0x34 => some (.callvalue, 1)
    | 0x35 => some (.calldataload, 1)
    | 0x36 => some (.calldatasize, 1)
    | 0x37 => some (.calldatacopy, 1)
    | 0x38 => some (.codesize, 1)
    | 0x39 => some (.codecopy, 1)
    | 0x3a => some (.gasprice, 1)
    | 0x3d => some (.returndatasize, 1)
    | 0x3e => some (.returndatacopy, 1)
    | 0x42 => some (.timestamp, 1)
    | 0x43 => some (.number, 1)
    | 0x46 => some (.chainid, 1)
    | 0x47 => some (.selfbalance, 1)
    | 0x48 => some (.basefee, 1)
    | 0x50 => some (.pop, 1)
    | 0x51 => some (.mload, 1)
    | 0x52 => some (.mstore, 1)
    | 0x53 => some (.mstore8, 1)
    | 0x54 => some (.sload, 1)
    | 0x55 => some (.sstore, 1)
    | 0x56 => some (.jump, 1)
    | 0x57 => some (.jumpi, 1)
    | 0x58 => some (.pc, 1)
    | 0x59 => some (.msize, 1)
    | 0x5a => some (.gas, 1)
    | 0x5b => some (.jumpdest, 1)
    | 0x5c => some (.tload, 1)
    | 0x5d => some (.tstore, 1)
    | 0x5e => some (.mcopy, 1)
    | 0x5f => some (.push0, 1)
    | 0xa0 => some (.log0, 1)
    | 0xa1 => some (.log1, 1)
    | 0xa2 => some (.log2, 1)
    | 0xa3 => some (.log3, 1)
    | 0xa4 => some (.log4, 1)
    | 0xe6 => -- EIP-8024 DUPN
      match rest with
      | immByte :: _ =>
        let imm := immByte.toNat
        if isValidSingleImm imm then some (.dupn (decodeSingle imm), 2) else none
      | [] => none
    | 0xe7 => -- EIP-8024 SWAPN
      match rest with
      | immByte :: _ =>
        let imm := immByte.toNat
        if isValidSingleImm imm then some (.swapn (decodeSingle imm), 2) else none
      | [] => none
    | 0xe8 => -- EIP-8024 EXCHANGE
      match rest with
      | immByte :: _ =>
        let imm := immByte.toNat
        if isValidPairImm imm then
          let (n, m) := decodePair imm
          some (.exchange n m, 2)
        else none
      | [] => none
    | 0xf3 => some (.ret, 1)
    | 0xfd => some (.revert, 1)
    | 0xfe => some (.invalid, 1)
    | _ =>
      if 0x60 ≤ op ∧ op ≤ 0x7f then
        -- A `PUSH` cut off by the end of the code reads the missing bytes as zero, then
        -- execution runs off the end (`STOP`), as on a real EVM.
        let n := op - 0x5f
        let imm := rest.take n
        let imm := imm ++ List.replicate (n - imm.length) 0
        some (.push n (UInt256.ofNat (beValue imm 0)), 1 + n)
      else if 0x80 ≤ op ∧ op ≤ 0x8f then
        some (.dup (op - 0x7f), 1)
      else if 0x90 ≤ op ∧ op ≤ 0x9f then
        some (.swap (op - 0x8f), 1)
      else
        none

/-- Decode one instruction at `pc` in `code`: `some (insn, nextPc)`, or `none`. -/
def decodeAt (code : ByteArray) (pc : Nat) : Option (Insn × Nat) :=
  (decodeBytes (code.data.toList.drop pc)).map fun (i, len) => (i, pc + len)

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
