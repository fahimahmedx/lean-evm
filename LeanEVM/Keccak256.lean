/-
  LeanEVM.Keccak256 — Pure, zero-dependency Lean 4 Keccak-256 (Ethereum / FIPS-202 pre-standard,
  0x01 domain padding, rate = 136 bytes, capacity = 64 bytes).

  Used for:
  - Compile-time Solidity 4-byte function selector derivation (`keccak256("transfer(address,uint256)")[0..4]`)
  - Compile-time Solidity event topic0 derivation (`keccak256("Transfer(address,address,uint256)")`)
  - In-Lean EVM simulation & formal proofs matching on-chain `KECCAK256` (`0x20`) opcode bit-for-bit.
-/
import LeanEVM.Types

namespace LeanEVM.Keccak256

private def rc : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

private def rotOffsets : Array Nat := #[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14
]

private def piLane : Array Nat := #[
   0, 10, 20,  5, 15,
  16,  1, 11, 21,  6,
   7, 17,  2, 12, 22,
  23,  8, 18,  3, 13,
  14, 24,  9, 19,  4
]

@[inline] private def rotl64 (x : UInt64) (r : Nat) : UInt64 :=
  if r == 0 then x
  else (x <<< r.toUInt64) ||| (x >>> (64 - r).toUInt64)

private def keccakF1600 (state : Array UInt64) : Array UInt64 := Id.run do
  let mut st := state
  for round in [:24] do
    -- θ step
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      c := c.set! x (st[x]! ^^^ st[x + 5]! ^^^ st[x + 10]! ^^^ st[x + 15]! ^^^ st[x + 20]!)
    let mut d : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      let prev := c[(x + 4) % 5]!
      let next := c[(x + 1) % 5]!
      d := d.set! x (prev ^^^ rotl64 next 1)
    for y in [:5] do
      for x in [:5] do
        let idx := x + 5 * y
        st := st.set! idx (st[idx]! ^^^ d[x]!)
    -- ρ and π steps
    let mut b : Array UInt64 := Array.replicate 25 0
    for idx in [:25] do
      b := b.set! piLane[idx]! (rotl64 st[idx]! rotOffsets[idx]!)
    -- χ step
    for y in [:5] do
      let base := 5 * y
      for x in [:5] do
        let v0 := b[base + x]!
        let v1 := b[base + ((x + 1) % 5)]!
        let v2 := b[base + ((x + 2) % 5)]!
        st := st.set! (base + x) (v0 ^^^ ((~~~v1) &&& v2))
    -- ι step
    st := st.set! 0 (st[0]! ^^^ rc[round]!)
  return st

/-- Compute Ethereum Keccak-256 hash of a ByteArray, returning 32 bytes. -/
def hashBytes (input : ByteArray) : ByteArray := Id.run do
  let rate := 136
  -- Pad with 0x01 ... 0x80
  let rem := input.size % rate
  let padLen := rate - rem
  let mut padded := ByteArray.emptyWithCapacity (input.size + padLen)
  for i in [:input.size] do
    padded := padded.push (input.get! i)
  if padLen == 1 then
    padded := padded.push 0x81
  else
    padded := padded.push 0x01
    for _ in [:padLen - 2] do
      padded := padded.push 0x00
    padded := padded.push 0x80
  -- Absorb
  let mut st : Array UInt64 := Array.replicate 25 0
  let numBlocks := padded.size / rate
  for blk in [:numBlocks] do
    let base := blk * rate
    for lane in [:17] do
      let off := base + lane * 8
      let mut w : UInt64 := 0
      for b in [:8] do
        w := w ||| ((padded.get! (off + b)).toUInt64 <<< (b * 8).toUInt64)
      st := st.set! lane (st[lane]! ^^^ w)
    st := keccakF1600 st
  -- Squeeze 32 bytes (4 little-endian 64-bit lanes)
  let mut out := ByteArray.emptyWithCapacity 32
  for lane in [:4] do
    let w := st[lane]!
    for b in [:8] do
      out := out.push ((w >>> (b * 8).toUInt64) &&& 0xff).toUInt8
  return out

/-- Keccak-256 of a ByteArray as a 256-bit big-endian EVM word. -/
def hashToWord (input : ByteArray) : UInt256 :=
  UInt256.ofBytesBE (hashBytes input)

/-- Keccak-256 of an ASCII/UTF-8 string as a 256-bit EVM word. -/
def hashString (s : String) : UInt256 :=
  hashToWord s.toUTF8

/-- Standard Solidity 4-byte function selector as a UInt256 (`0x00..00_AABBCCDD`). -/
def selector (sig : String) : UInt256 :=
  UInt256.ofNat ((hashString sig).toNat >>> 224)

/-- Standard Solidity 32-byte event topic0 hash. -/
def topic0 (sig : String) : UInt256 :=
  hashString sig

/-- Keccak-256 of a single 32-byte word (`keccak256(abi.encode(a))`). -/
def hashWord1 (a : UInt256) : UInt256 :=
  hashToWord a.toBytes32

/-- Keccak-256 of two 32-byte words (`keccak256(abi.encode(a, b))`, standard Solidity mapping slot). -/
def hashWord2 (a b : UInt256) : UInt256 :=
  hashToWord (a.toBytes32 ++ b.toBytes32)

end LeanEVM.Keccak256
