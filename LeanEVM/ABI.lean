/-
  LeanEVM.ABI — Layered Solidity-ABI layer over `LeanEVM.Runtime`.

  Provides:
  - Calldata 4-byte selector extraction and typed ABI argument decoders
  - Standard Solidity mapping & nested mapping storage slot helpers
  - Zero-heap ABI return encoders (uint256, bool, address, pair, short string ≤ 32 bytes)
  - Declarative `ContractABI` specification and Ethereum ABI JSON serializer
-/
import LeanEVM.Types
import LeanEVM.Keccak256
import LeanEVM.Runtime

namespace LeanEVM.ABI

open LeanEVM.Runtime

-- Calldata decoding helpers

/-- Extract the 4-byte Solidity function selector from `calldata[0..4]`. -/
@[inline] def callSelector : EvmM UInt256 := do
  let w ← calldataload 0
  pure (UInt256.shr 224 w)

/-- Require `calldatasize >= minBytes`, otherwise revert with `0x01`. -/
@[inline] def requireCalldataSize (minBytes : UInt256) : EvmM Unit := do
  let sz ← calldatasize
  require (UInt256.ge sz minBytes) 0x01

/-- Require `msg.value == 0` (non-payable guard), otherwise revert with `0x02`. -/
@[inline] def nonPayable : EvmM Unit := do
  let v ← callvalue
  require (UInt256.isZero v) 0x02

/-- Load ABI argument `idx` (0-indexed) at calldata byte offset `4 + 32 * idx`. -/
@[inline] def argWord (idx : UInt256) : EvmM UInt256 :=
  calldataload (UInt256.add 4 (UInt256.mul 32 idx))

/-- Load ABI address argument `idx` masked to lower 160 bits. -/
@[inline] def argAddress (idx : UInt256) : EvmM Address := do
  let raw ← argWord idx
  pure (UInt256.land raw UInt256.addressMask)

/-- Load ABI bool argument `idx` (`raw != 0`). -/
@[inline] def argBool (idx : UInt256) : EvmM Bool := do
  let raw ← argWord idx
  pure (UInt256.toBool raw)

-- Standard Solidity mapping storage slots: keccak256(abi.encode(key, baseSlot))

/-- Single-key mapping slot: `mapping(K => V)` at `baseSlot`. -/
@[inline] def mappingSlot (key baseSlot : UInt256) : EvmM UInt256 :=
  keccak256_2 key baseSlot

/-- Nested mapping slot: `mapping(K1 => mapping(K2 => V))` at `baseSlot`. -/
@[inline] def mapping2Slot (k1 k2 baseSlot : UInt256) : EvmM UInt256 := do
  let inner ← keccak256_2 k1 baseSlot
  keccak256_2 k2 inner

-- Zero-heap ABI return encoders

@[inline] def returnUint256 (v : UInt256) : EvmM Unit := returnWord v

@[inline] def returnAddress (a : Address) : EvmM Unit :=
  returnWord (UInt256.land a UInt256.addressMask)

@[inline] def returnBool (b : Bool) : EvmM Unit :=
  returnWord (UInt256.ofBool b)

@[inline] def returnPair (a b : UInt256) : EvmM Unit :=
  return2Words a b

/-- Encode a short ASCII string (≤ 32 bytes) as a standard ABI dynamic `string` return:
    word0 = offset 0x20, word1 = byte length, word2 = left-aligned UTF-8 bytes.
    Zero heap: uses 96 bytes of static scratchpad `0x00..0x5f`. -/
def packShortStringWord (s : String) : UInt256 := Id.run do
  let bytes := s.toUTF8
  let mut acc : Nat := 0
  for i in [:32] do
    let b : Nat := if i < bytes.size then (bytes.get! i).toNat else 0
    acc := (acc <<< 8) ||| b
  return UInt256.ofNat acc

@[inline] def returnShortString (byteLen : UInt256) (packedData : UInt256) : EvmM Unit :=
  return3Words 32 byteLen packedData

-- Compile-time ABI calldata builder (for in-Lean proofs & simulation tests)

/-- Encode a Solidity ABI call from selector + 32-byte word arguments. -/
def encodeCall (sel : UInt256) (args : List UInt256) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 + 32 * args.length)
  let s := sel.toNat
  out := out.push ((s >>> 24) &&& 0xff).toUInt8
  out := out.push ((s >>> 16) &&& 0xff).toUInt8
  out := out.push ((s >>> 8) &&& 0xff).toUInt8
  out := out.push (s &&& 0xff).toUInt8
  for a in args do
    out := out ++ a.toBytes32
  return out

-- Declarative Ethereum ABI JSON representation (emitted via `--abi`)

structure ParamSpec where
  name : String
  ty : String
  indexed : Bool := false
  deriving Repr

inductive Mutability where
  | pure
  | view
  | nonpayable
  | payable
  deriving Repr, BEq

def Mutability.toString : Mutability → String
  | .pure => "pure"
  | .view => "view"
  | .nonpayable => "nonpayable"
  | .payable => "payable"

structure MethodSpec where
  name : String
  inputs : List ParamSpec := []
  outputs : List ParamSpec := []
  mutability : Mutability := .nonpayable
  deriving Repr

structure EventSpec where
  name : String
  inputs : List ParamSpec := []
  anonymous : Bool := false
  deriving Repr

structure ContractABI where
  name : String
  methods : List MethodSpec := []
  events : List EventSpec := []
  deriving Repr

private def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

private def paramToJson (p : ParamSpec) (includeIndexed : Bool) : String :=
  let base := s!"\{\"name\":\"{jsonEscape p.name}\",\"type\":\"{jsonEscape p.ty}\""
  if includeIndexed then
    s!"{base},\"indexed\":{if p.indexed then "true" else "false"}}"
  else
    s!"{base}}"

private def methodToJson (m : MethodSpec) : String :=
  let ins := String.intercalate "," (m.inputs.map (paramToJson · false))
  let outs := String.intercalate "," (m.outputs.map (paramToJson · false))
  s!"\{\"type\":\"function\",\"name\":\"{jsonEscape m.name}\",\"inputs\":[{ins}],\"outputs\":[{outs}],\"stateMutability\":\"{m.mutability.toString}\"}"

private def eventToJson (e : EventSpec) : String :=
  let ins := String.intercalate "," (e.inputs.map (paramToJson · true))
  s!"\{\"type\":\"event\",\"name\":\"{jsonEscape e.name}\",\"inputs\":[{ins}],\"anonymous\":{if e.anonymous then "true" else "false"}}"

/-- Serialize `ContractABI` to standard Ethereum ABI JSON. -/
def ContractABI.toJson (abi : ContractABI) : String :=
  let items := abi.methods.map methodToJson ++ abi.events.map eventToJson
  "[\n  " ++ String.intercalate ",\n  " items ++ "\n]"

end LeanEVM.ABI
