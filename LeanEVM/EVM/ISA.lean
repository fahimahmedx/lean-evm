/-
  LeanEVM.EVM.ISA — Base Denim (upstream Amsterdam) EVM Instruction Set Architecture.

  Supports:
  - Full legacy EVM arithmetic, bitwise, environment, memory, storage, logging, and control opcodes
  - Shanghai `PUSH0` (0x5f)
  - Cancun `TLOAD` (0x5c), `TSTORE` (0x5d), `MCOPY` (0x5e)
  - Base Azul / EIP-7939 `CLZ` (0x1e, 5 gas)
  - Base Denim / EIP-8024 `DUPN` (0xe6), `SWAPN` (0xe7), `EXCHANGE` (0xe8) (3 gas each,
    with exact excluded-immediate encoding avoiding 0x5b JUMPDEST and 0x60..0x7f PUSH1..32)
  - Base Denim / EIP-7954 contract size caps: 65,536 B runtime / 131,072 B initcode
-/
import LeanEVM.Types

namespace LeanEVM.EVM

/-- Base Denim (EIP-7954) maximum deployed runtime bytecode size (64 KiB). -/
def maxRuntimeCodeSize : Nat := 65536

/-- Base Denim (EIP-7954) maximum deployment initcode size (128 KiB). -/
def maxInitCodeSize : Nat := 131072

/-- Maximum EVM stack depth. -/
def maxStackDepth : Nat := 1024

-- ============================================================================
-- EIP-8024 immediate encoding/decoding (Base Denim / Amsterdam)
-- ============================================================================

/-- Valid immediate byte `x` for `DUPN` / `SWAPN`: excludes `0x5b..0x7f` (91..127). -/
def isValidSingleImm (x : Nat) : Bool :=
  (x ≤ 90 || (128 ≤ x && x ≤ 255))

/-- Valid immediate byte `x` for `EXCHANGE`: excludes `0x52..0x7f` (82..127). -/
def isValidPairImm (x : Nat) : Bool :=
  (x ≤ 81 || (128 ≤ x && x ≤ 255))

/-- EIP-8024 `encode_single(n)` for `17 ≤ n ≤ 235`: `(n + 111) % 256`. -/
def encodeSingle (n : Nat) : Nat :=
  (n + 111) % 256

/-- EIP-8024 `decode_single(x)`: `(x + 145) % 256`, yielding `17 ≤ n ≤ 235`. -/
def decodeSingle (x : Nat) : Nat :=
  (x + 145) % 256

/-- EIP-8024 `encode_pair(n, m)` for `1 ≤ n < m` and `n + m ≤ 30`. -/
def encodePair (n m : Nat) : Nat :=
  let (q, r) := if m ≤ 16 then (n - 1, m - 1) else (29 - m, n - 1)
  (16 * q + r) ^^^ 143

/-- EIP-8024 `decode_pair(x)` returning `(n, m)` with `1 ≤ n < m` and `n + m ≤ 30`. -/
def decodePair (x : Nat) : Nat × Nat :=
  let k := x ^^^ 143
  let q := k / 16
  let r := k % 16
  if q < r then (q + 1, r + 1) else (r + 1, 29 - q)

-- ============================================================================
-- EVM Instructions
-- ============================================================================

/-- Concrete Base Denim EVM instructions. -/
inductive Insn where
  -- 0x00 Stop & Arithmetic
  | stop
  | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp | signextend
  -- 0x10 Comparisons & Bitwise (+ EIP-7939 CLZ)
  | lt | gt | slt | sgt | eq | iszero
  | land | lor | lxor | lnot | byte | shl | shr | sar
  | clz
  -- 0x20 Keccak256
  | keccak256
  -- 0x30 Environment
  | address | balance | origin | caller | callvalue
  | calldataload | calldatasize | calldatacopy
  | codesize | codecopy | gasprice
  | returndatasize | returndatacopy
  -- 0x40 Block
  | timestamp | number | chainid | selfbalance | basefee
  -- 0x50 Stack, Memory, Storage, Flow (+ Cancun TLOAD/TSTORE/MCOPY + Shanghai PUSH0)
  | pop | mload | mstore | mstore8 | sload | sstore
  | jump | jumpi | pc | msize | gas | jumpdest
  | tload | tstore | mcopy | push0
  -- 0x60..0x7f PUSH1..PUSH32 (`n` in 1..32, big-endian payload `val`)
  | push (n : Nat) (val : UInt256)
  -- 0x80..0x8f DUP1..DUP16 (`n` in 1..16)
  | dup (n : Nat)
  -- 0x90..0x9f SWAP1..SWAP16 (`n` in 1..16)
  | swap (n : Nat)
  -- 0xa0..0xa4 LOG0..LOG4
  | log0 | log1 | log2 | log3 | log4
  -- 0xe6..0xe8 Base Denim EIP-8024 extended stack ops
  | dupn (n : Nat)          -- 17 ≤ n ≤ 235
  | swapn (n : Nat)         -- 17 ≤ n ≤ 235
  | exchange (n m : Nat)    -- 1 ≤ n < m ∧ n + m ≤ 30
  -- 0xf3..0xfe System
  | ret | revert | invalid
  deriving DecidableEq, Repr

/-- Symbolic assembly items emitted by CodeGen before fixed-point label resolution. -/
inductive AsmItem where
  | insn (i : Insn)
  | label (id : Nat)        -- Emits JUMPDEST (0x5b) at its resolved PC
  | pushLabel (id : Nat)    -- Emits PUSH1..PUSH4 with resolved PC of `label id`
  deriving DecidableEq, Repr

namespace Insn

/-- Minimum byte width (`1..32`) needed to encode a nonzero `Nat` in big-endian `PUSHn`. -/
def minPushBytes (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let rec go (v acc : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
        if v == 0 then acc
        else go (v >>> 8) (acc + 1) fuel'
    go n 0 32

/-- Optimal `PUSH0` or `PUSH1..PUSH32` instruction for any 256-bit constant. -/
def pushWord (w : UInt256) : Insn :=
  let n := w.toNat
  if n == 0 then .push0
  else .push (minPushBytes n) w

/-- Optimal `DUP1..DUP16` (1 byte) or Base Denim `DUPN` (2 bytes, `17 ≤ n ≤ 235`). -/
def dupDepth (n : Nat) : Insn :=
  if n ≤ 16 then .dup n else .dupn n

/-- Optimal `SWAP1..SWAP16` (1 byte) or Base Denim `SWAPN` (2 bytes, `17 ≤ n ≤ 235`). -/
def swapDepth (n : Nat) : Insn :=
  if n ≤ 16 then .swap n else .swapn n

/-- Encoded byte size of an instruction. -/
def byteSize : Insn → Nat
  | .push n _ => 1 + n
  | .dupn _ | .swapn _ | .exchange _ _ => 2
  | _ => 1

/-- Check static instruction legality (valid `PUSH`, `DUP`, `SWAP`, and EIP-8024 operands). -/
def isWellFormed : Insn → Bool
  | .push n _ => 1 ≤ n && n ≤ 32
  | .dup n => 1 ≤ n && n ≤ 16
  | .swap n => 1 ≤ n && n ≤ 16
  | .dupn n => 17 ≤ n && n ≤ 235 && isValidSingleImm (encodeSingle n)
  | .swapn n => 17 ≤ n && n ≤ 235 && isValidSingleImm (encodeSingle n)
  | .exchange n m => 1 ≤ n && n < m && n + m ≤ 30 && isValidPairImm (encodePair n m)
  | _ => true

/-- Encode a single EVM instruction into bytes. -/
def encode : Insn → ByteArray
  | .stop => ByteArray.mk #[0x00]
  | .add => ByteArray.mk #[0x01]
  | .mul => ByteArray.mk #[0x02]
  | .sub => ByteArray.mk #[0x03]
  | .div => ByteArray.mk #[0x04]
  | .sdiv => ByteArray.mk #[0x05]
  | .mod => ByteArray.mk #[0x06]
  | .smod => ByteArray.mk #[0x07]
  | .addmod => ByteArray.mk #[0x08]
  | .mulmod => ByteArray.mk #[0x09]
  | .exp => ByteArray.mk #[0x0a]
  | .signextend => ByteArray.mk #[0x0b]
  | .lt => ByteArray.mk #[0x10]
  | .gt => ByteArray.mk #[0x11]
  | .slt => ByteArray.mk #[0x12]
  | .sgt => ByteArray.mk #[0x13]
  | .eq => ByteArray.mk #[0x14]
  | .iszero => ByteArray.mk #[0x15]
  | .land => ByteArray.mk #[0x16]
  | .lor => ByteArray.mk #[0x17]
  | .lxor => ByteArray.mk #[0x18]
  | .lnot => ByteArray.mk #[0x19]
  | .byte => ByteArray.mk #[0x1a]
  | .shl => ByteArray.mk #[0x1b]
  | .shr => ByteArray.mk #[0x1c]
  | .sar => ByteArray.mk #[0x1d]
  | .clz => ByteArray.mk #[0x1e]
  | .keccak256 => ByteArray.mk #[0x20]
  | .address => ByteArray.mk #[0x30]
  | .balance => ByteArray.mk #[0x31]
  | .origin => ByteArray.mk #[0x32]
  | .caller => ByteArray.mk #[0x33]
  | .callvalue => ByteArray.mk #[0x34]
  | .calldataload => ByteArray.mk #[0x35]
  | .calldatasize => ByteArray.mk #[0x36]
  | .calldatacopy => ByteArray.mk #[0x37]
  | .codesize => ByteArray.mk #[0x38]
  | .codecopy => ByteArray.mk #[0x39]
  | .gasprice => ByteArray.mk #[0x3a]
  | .returndatasize => ByteArray.mk #[0x3d]
  | .returndatacopy => ByteArray.mk #[0x3e]
  | .timestamp => ByteArray.mk #[0x42]
  | .number => ByteArray.mk #[0x43]
  | .chainid => ByteArray.mk #[0x46]
  | .selfbalance => ByteArray.mk #[0x47]
  | .basefee => ByteArray.mk #[0x48]
  | .pop => ByteArray.mk #[0x50]
  | .mload => ByteArray.mk #[0x51]
  | .mstore => ByteArray.mk #[0x52]
  | .mstore8 => ByteArray.mk #[0x53]
  | .sload => ByteArray.mk #[0x54]
  | .sstore => ByteArray.mk #[0x55]
  | .jump => ByteArray.mk #[0x56]
  | .jumpi => ByteArray.mk #[0x57]
  | .pc => ByteArray.mk #[0x58]
  | .msize => ByteArray.mk #[0x59]
  | .gas => ByteArray.mk #[0x5a]
  | .jumpdest => ByteArray.mk #[0x5b]
  | .tload => ByteArray.mk #[0x5c]
  | .tstore => ByteArray.mk #[0x5d]
  | .mcopy => ByteArray.mk #[0x5e]
  | .push0 => ByteArray.mk #[0x5f]
  | .push n val => Id.run do
    let mut out := ByteArray.emptyWithCapacity (1 + n)
    out := out.push (0x5f + n).toUInt8
    let v := val.toNat
    for i in [:n] do
      let shift := (n - 1 - i) * 8
      out := out.push ((v >>> shift) &&& 0xff).toUInt8
    return out
  | .dup n => ByteArray.mk #[(0x7f + n).toUInt8]
  | .swap n => ByteArray.mk #[(0x8f + n).toUInt8]
  | .log0 => ByteArray.mk #[0xa0]
  | .log1 => ByteArray.mk #[0xa1]
  | .log2 => ByteArray.mk #[0xa2]
  | .log3 => ByteArray.mk #[0xa3]
  | .log4 => ByteArray.mk #[0xa4]
  | .dupn n => ByteArray.mk #[0xe6, (encodeSingle n).toUInt8]
  | .swapn n => ByteArray.mk #[0xe7, (encodeSingle n).toUInt8]
  | .exchange n m => ByteArray.mk #[0xe8, (encodePair n m).toUInt8]
  | .ret => ByteArray.mk #[0xf3]
  | .revert => ByteArray.mk #[0xfd]
  | .invalid => ByteArray.mk #[0xfe]

/-- Human-readable EVM assembly mnemonic. -/
def format : Insn → String
  | .stop => "STOP"
  | .add => "ADD"
  | .mul => "MUL"
  | .sub => "SUB"
  | .div => "DIV"
  | .sdiv => "SDIV"
  | .mod => "MOD"
  | .smod => "SMOD"
  | .addmod => "ADDMOD"
  | .mulmod => "MULMOD"
  | .exp => "EXP"
  | .signextend => "SIGNEXTEND"
  | .lt => "LT"
  | .gt => "GT"
  | .slt => "SLT"
  | .sgt => "SGT"
  | .eq => "EQ"
  | .iszero => "ISZERO"
  | .land => "AND"
  | .lor => "OR"
  | .lxor => "XOR"
  | .lnot => "NOT"
  | .byte => "BYTE"
  | .shl => "SHL"
  | .shr => "SHR"
  | .sar => "SAR"
  | .clz => "CLZ"
  | .keccak256 => "KECCAK256"
  | .address => "ADDRESS"
  | .balance => "BALANCE"
  | .origin => "ORIGIN"
  | .caller => "CALLER"
  | .callvalue => "CALLVALUE"
  | .calldataload => "CALLDATALOAD"
  | .calldatasize => "CALLDATASIZE"
  | .calldatacopy => "CALLDATACOPY"
  | .codesize => "CODESIZE"
  | .codecopy => "CODECOPY"
  | .gasprice => "GASPRICE"
  | .returndatasize => "RETURNDATASIZE"
  | .returndatacopy => "RETURNDATACOPY"
  | .timestamp => "TIMESTAMP"
  | .number => "NUMBER"
  | .chainid => "CHAINID"
  | .selfbalance => "SELFBALANCE"
  | .basefee => "BASEFEE"
  | .pop => "POP"
  | .mload => "MLOAD"
  | .mstore => "MSTORE"
  | .mstore8 => "MSTORE8"
  | .sload => "SLOAD"
  | .sstore => "SSTORE"
  | .jump => "JUMP"
  | .jumpi => "JUMPI"
  | .pc => "PC"
  | .msize => "MSIZE"
  | .gas => "GAS"
  | .jumpdest => "JUMPDEST"
  | .tload => "TLOAD"
  | .tstore => "TSTORE"
  | .mcopy => "MCOPY"
  | .push0 => "PUSH0"
  | .push n val => s!"PUSH{n} 0x{String.ofList (Nat.toDigits 16 val.toNat)}"
  | .dup n => s!"DUP{n}"
  | .swap n => s!"SWAP{n}"
  | .log0 => "LOG0"
  | .log1 => "LOG1"
  | .log2 => "LOG2"
  | .log3 => "LOG3"
  | .log4 => "LOG4"
  | .dupn n => s!"DUPN {n}"
  | .swapn n => s!"SWAPN {n}"
  | .exchange n m => s!"EXCHANGE {n} {m}"
  | .ret => "RETURN"
  | .revert => "REVERT"
  | .invalid => "INVALID"

end Insn

def AsmItem.format : AsmItem → String
  | .insn i => s!"  {i.format}"
  | .label id => s!"L{id}:  ; JUMPDEST"
  | .pushLabel id => s!"  PUSH_LABEL L{id}"

end LeanEVM.EVM
