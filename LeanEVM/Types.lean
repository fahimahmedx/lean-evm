/-
  LeanEVM.Types — Core 256-bit EVM word type, addresses, state token, and EvmM monad.

  Design principles (modeled on aeyakovenko/lean-svm):
  - `UInt256` wraps `BitVec 256` for faithful mod-2^256 EVM semantics and native Lean proofs.
  - Arithmetic/bitwise operations on `UInt256` are marked `@[noinline]` so Lean's LCNF
    keeps them as direct calls that lower 1-to-1 to single EVM opcodes, while remaining
    transparent to Lean's kernel for contract correctness proofs.
  - `EvmState` is a ghost token erased to 0 stack slots at compile time, while carrying
    full concrete EVM state (storage, transient storage, calldata, env, logs) for
    in-Lean simulation and functional-correctness proofs.
  - `EvmStep` is unboxed into control flow (normal / return / revert) with zero heap allocation.
-/

namespace LeanEVM

/-- Native 256-bit EVM word, backed by Lean's `BitVec 256`. -/
structure UInt256 where
  val : BitVec 256
  deriving DecidableEq, Repr, Hashable

namespace UInt256

@[noinline] def ofNat (n : Nat) : UInt256 := ⟨BitVec.ofNat 256 n⟩
@[noinline] def toNat (a : UInt256) : Nat := a.val.toNat

instance : OfNat UInt256 n := ⟨UInt256.ofNat n⟩
instance : Inhabited UInt256 := ⟨⟨0#256⟩⟩
instance : ToString UInt256 := ⟨fun w => toString w.val.toNat⟩

def zero : UInt256 := ⟨0#256⟩
def one : UInt256 := ⟨1#256⟩
def maxValue : UInt256 := ⟨BitVec.allOnes 256⟩
def addressMask : UInt256 := ⟨BitVec.ofNat 256 ((1 <<< 160) - 1)⟩

/-- Convert a UInt256 to a 32-byte big-endian ByteArray. -/
def toBytes32 (w : UInt256) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin 32) =>
    ((w.val.toNat >>> ((31 - i.val) * 8)) &&& 0xff).toUInt8)

/-- Decode a big-endian ByteArray (up to 32 bytes, right-padded with zeros if shorter
    when reading calldata, or left-padded for word decoding). -/
def ofBytesBE (bs : ByteArray) : UInt256 := Id.run do
  let mut acc : Nat := 0
  for i in [:bs.size] do
    acc := (acc <<< 8) ||| (bs.get! i).toNat
  return ⟨BitVec.ofNat 256 acc⟩

/-- Read a 32-byte big-endian word at `offset` from a ByteArray, zero-padding past EOF
    (matching EVM `CALLDATALOAD` / `MLOAD` semantics). -/
def readWordAt (bs : ByteArray) (offset : Nat) : UInt256 := Id.run do
  let mut acc : Nat := 0
  for i in [:32] do
    let b : Nat := if offset + i < bs.size then (bs.get! (offset + i)).toNat else 0
    acc := (acc <<< 8) ||| b
  return ⟨BitVec.ofNat 256 acc⟩

/-- Hex string (64 lowercase hex chars, no 0x prefix). -/
def toHex64 (w : UInt256) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let n := w.val.toNat
  let mut chars : Array Char := Array.mkEmpty 64
  for i in [:64] do
    let nibble := (n >>> ((63 - i) * 4)) &&& 0xf
    chars := chars.push digits[nibble]!
  return String.ofList chars.toList

-- EVM 256-bit arithmetic opcodes (exact EVM Yellow Paper + Base Denim semantics)

@[noinline] def add (a b : UInt256) : UInt256 := ⟨a.val + b.val⟩
@[noinline] def sub (a b : UInt256) : UInt256 := ⟨a.val - b.val⟩
@[noinline] def mul (a b : UInt256) : UInt256 := ⟨a.val * b.val⟩

/-- EVM `DIV`: returns 0 on division by zero. -/
@[noinline] def div (a b : UInt256) : UInt256 :=
  if b.val == 0#256 then ⟨0#256⟩ else ⟨a.val / b.val⟩

/-- EVM `SDIV`: signed two's-complement division, 0 on div-by-0, MIN_INT / -1 = MIN_INT. -/
@[noinline] def sdiv (a b : UInt256) : UInt256 :=
  if b.val == 0#256 then ⟨0#256⟩
  else ⟨BitVec.sdiv a.val b.val⟩

/-- EVM `MOD`: returns 0 on modulo by zero. -/
@[noinline] def mod (a b : UInt256) : UInt256 :=
  if b.val == 0#256 then ⟨0#256⟩ else ⟨a.val % b.val⟩

/-- EVM `SMOD`: signed two's-complement remainder, 0 on mod-by-0. -/
@[noinline] def smod (a b : UInt256) : UInt256 :=
  if b.val == 0#256 then ⟨0#256⟩
  else ⟨BitVec.srem a.val b.val⟩

/-- EVM `ADDMOD`: `(a + b) % m` computed in arbitrary precision, 0 if `m = 0`. -/
@[noinline] def addmod (a b m : UInt256) : UInt256 :=
  if m.val == 0#256 then ⟨0#256⟩
  else ⟨BitVec.ofNat 256 ((a.val.toNat + b.val.toNat) % m.val.toNat)⟩

/-- EVM `MULMOD`: `(a * b) % m` computed in arbitrary precision, 0 if `m = 0`. -/
@[noinline] def mulmod (a b m : UInt256) : UInt256 :=
  if m.val == 0#256 then ⟨0#256⟩
  else ⟨BitVec.ofNat 256 ((a.val.toNat * b.val.toNat) % m.val.toNat)⟩

private def powMod256Aux (base exp acc : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % (2 ^ 256) else acc
      powMod256Aux ((base * base) % (2 ^ 256)) (exp / 2) acc' fuel'

/-- EVM `EXP`: `a ^ b mod 2^256`. -/
@[noinline] def exp (a b : UInt256) : UInt256 :=
  ⟨BitVec.ofNat 256 (powMod256Aux a.val.toNat b.val.toNat 1 256)⟩

/-- EVM `SIGNEXTEND`: sign-extends `x` from `(b + 1)` bytes. -/
@[noinline] def signextend (b x : UInt256) : UInt256 :=
  let bn := b.val.toNat
  if bn ≥ 31 then x
  else
    let bitPos := bn * 8 + 7
    let signBit := (x.val.toNat >>> bitPos) &&& 1
    let mask := (1 <<< (bitPos + 1)) - 1
    if signBit == 1 then
      ⟨BitVec.ofNat 256 (x.val.toNat ||| (((1 <<< 256) - 1) ^^^ mask))⟩
    else
      ⟨BitVec.ofNat 256 (x.val.toNat &&& mask)⟩

-- Comparisons (returning Bool for Lean control flow, or 0/1 word via ofBool)

@[noinline] def lt (a b : UInt256) : Bool := a.val < b.val
@[noinline] def gt (a b : UInt256) : Bool := b.val < a.val
@[noinline] def le (a b : UInt256) : Bool := a.val ≤ b.val
@[noinline] def ge (a b : UInt256) : Bool := b.val ≤ a.val
@[noinline] def slt (a b : UInt256) : Bool := BitVec.slt a.val b.val
@[noinline] def sgt (a b : UInt256) : Bool := BitVec.slt b.val a.val
@[noinline] def eq (a b : UInt256) : Bool := a.val == b.val
@[noinline] def isZero (a : UInt256) : Bool := a.val == 0#256

-- Bitwise operations

@[noinline] def land (a b : UInt256) : UInt256 := ⟨a.val &&& b.val⟩
@[noinline] def lor (a b : UInt256) : UInt256 := ⟨a.val ||| b.val⟩
@[noinline] def lxor (a b : UInt256) : UInt256 := ⟨a.val ^^^ b.val⟩
@[noinline] def lnot (a : UInt256) : UInt256 := ⟨~~~a.val⟩

/-- EVM `BYTE`: extracts the `i`-th byte (0 = MSB) from `x`, 0 if `i ≥ 32`. -/
@[noinline] def byte (i x : UInt256) : UInt256 :=
  let idx := i.val.toNat
  if idx ≥ 32 then ⟨0#256⟩
  else ⟨BitVec.ofNat 256 ((x.val.toNat >>> ((31 - idx) * 8)) &&& 0xff)⟩

/-- EVM `SHL`: `val << shift` (note: EVM stack order is `shift` on top, `val` second;
    this function takes `(shift, val)` matching EVM `SHL(shift, val)`). -/
@[noinline] def shl (shift val : UInt256) : UInt256 :=
  if shift.val.toNat ≥ 256 then ⟨0#256⟩
  else ⟨val.val <<< shift.val.toNat⟩

/-- EVM `SHR`: logical right shift `val >>> shift`. -/
@[noinline] def shr (shift val : UInt256) : UInt256 :=
  if shift.val.toNat ≥ 256 then ⟨0#256⟩
  else ⟨val.val >>> shift.val.toNat⟩

/-- EVM `SAR`: arithmetic right shift. -/
@[noinline] def sar (shift val : UInt256) : UInt256 :=
  if shift.val.toNat ≥ 256 then
    if BitVec.slt val.val 0#256 then ⟨BitVec.allOnes 256⟩ else ⟨0#256⟩
  else ⟨BitVec.sshiftRight val.val shift.val.toNat⟩

/-- Base Denim / EIP-7939 `CLZ` (`0x1e`): count leading zeros in 256-bit word (256 if 0). -/
@[noinline] def clz (x : UInt256) : UInt256 :=
  let n := x.val.toNat
  if n == 0 then ⟨BitVec.ofNat 256 256⟩
  else ⟨BitVec.ofNat 256 (256 - n.log2 - 1)⟩

@[noinline] def ofBool (b : Bool) : UInt256 := if b then ⟨1#256⟩ else ⟨0#256⟩
@[noinline] def toBool (a : UInt256) : Bool := a.val != 0#256
@[noinline] def ofUInt64 (n : UInt64) : UInt256 := ⟨BitVec.ofNat 256 n.toNat⟩

-- Standard typeclass instances using our @[noinline] primitives
instance : Add UInt256 := ⟨UInt256.add⟩
instance : Sub UInt256 := ⟨UInt256.sub⟩
instance : Mul UInt256 := ⟨UInt256.mul⟩
instance : Div UInt256 := ⟨UInt256.div⟩
instance : Mod UInt256 := ⟨UInt256.mod⟩
instance : AndOp UInt256 := ⟨UInt256.land⟩
instance : OrOp UInt256 := ⟨UInt256.lor⟩
instance : XorOp UInt256 := ⟨UInt256.lxor⟩
instance : Complement UInt256 := ⟨UInt256.lnot⟩
instance : LT UInt256 := ⟨fun a b => a.val < b.val⟩
instance : LE UInt256 := ⟨fun a b => a.val ≤ b.val⟩
instance : DecidableLT UInt256 := fun a b => inferInstanceAs (Decidable (a.val < b.val))
instance : DecidableLE UInt256 := fun a b => inferInstanceAs (Decidable (a.val ≤ b.val))

end UInt256

/-- 160-bit Ethereum address represented as a 256-bit EVM word (upper 96 bits zero). -/
abbrev Address := UInt256

/-- 32-byte value represented as a 256-bit EVM word. -/
abbrev Bytes32 := UInt256

/-- An emitted EVM log entry (`LOG0..LOG4`). -/
structure EvmLog where
  topics : List UInt256
  data : ByteArray

/-- Execution environment of a single EVM message call. -/
structure EvmEnv where
  caller : UInt256 := 0
  origin : UInt256 := 0
  callvalue : UInt256 := 0
  selfAddress : UInt256 := 0
  timestamp : UInt256 := 0
  blockNumber : UInt256 := 0
  chainId : UInt256 := 8453  -- Base mainnet chain ID
  gasPrice : UInt256 := 0
  baseFee : UInt256 := 0
  selfBalance : UInt256 := 0
  calldata : ByteArray := ByteArray.empty

/--
  Ghost state token for `EvmM` computations.
  Erased completely (0 stack slots, 0 memory bytes) during LCNF → EvmIR lowering.
  In Lean proofs and in-Lean simulation, carries full persistent storage, transient storage,
  execution environment, and emitted logs.
-/
structure EvmState where
  env : EvmEnv := {}
  storage : UInt256 → UInt256 := fun _ => 0
  transient : UInt256 → UInt256 := fun _ => 0
  logs : List EvmLog := []

namespace EvmState

def readStorage (st : EvmState) (slot : UInt256) : UInt256 := st.storage slot

def writeStorage (st : EvmState) (slot val : UInt256) : EvmState :=
  { st with storage := fun k => if k == slot then val else st.storage k }

def readTransient (st : EvmState) (slot : UInt256) : UInt256 := st.transient slot

def writeTransient (st : EvmState) (slot val : UInt256) : EvmState :=
  { st with transient := fun k => if k == slot then val else st.transient k }

def emitLog (st : EvmState) (topics : List UInt256) (data : ByteArray) : EvmState :=
  { st with logs := st.logs ++ [{ topics, data }] }

end EvmState

/-- Result of an EVM computation step. Unboxed during LCNF lowering.

    `ret` and `revert` carry the exact bytes handed to `RETURN` / `REVERT`, so the source
    model distinguishes `REVERT(0, 0)` (empty data) from reverting with a zero word. -/
inductive EvmStep (α : Type) where
  | ok (val : α) (st : EvmState)
  | ret (data : ByteArray) (st : EvmState)
  | revert (data : ByteArray) (st : EvmState)

/-- Zero-overhead EVM state monad. `EvmState` is erased to 0 words at compile time. -/
abbrev EvmM (α : Type) := EvmState → EvmStep α

namespace EvmM

@[inline] def pure {α : Type} (a : α) : EvmM α := fun st => .ok a st

@[inline] def bind {α β : Type} (m : EvmM α) (f : α → EvmM β) : EvmM β := fun st =>
  match m st with
  | .ok a st' => f a st'
  | .ret data st' => .ret data st'
  | .revert data st' => .revert data st'

instance : Monad EvmM where
  pure := EvmM.pure
  bind := EvmM.bind

end EvmM

end LeanEVM
