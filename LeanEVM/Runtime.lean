/-
  LeanEVM.Runtime — Zero-heap raw EVM primitives inside `EvmM`.

  Every primitive is `@[noinline]` so LCNF preserves the call verbatim for 1-to-1 lowering
  into `EvmIR` instructions, while remaining completely transparent for Lean execution and proofs.
  All memory-touching operations (`keccak256_1`, `keccak256_2`, `log*`, `return*`, `revertWith`)
  use fixed static scratchpad offsets (`0x00..0x5f`), requiring zero runtime heap allocation.
-/
import LeanEVM.Types
import LeanEVM.Keccak256

namespace LeanEVM.Runtime

-- Persistent storage (SLOAD / SSTORE)

@[noinline] def sload (slot : UInt256) : EvmM UInt256 := fun st =>
  .ok (st.readStorage slot) st

@[noinline] def sstore (slot val : UInt256) : EvmM Unit := fun st =>
  .ok () (st.writeStorage slot val)

-- Transient storage (TLOAD / TSTORE — Cancun / Base Denim)

@[noinline] def tload (slot : UInt256) : EvmM UInt256 := fun st =>
  .ok (st.readTransient slot) st

@[noinline] def tstore (slot val : UInt256) : EvmM Unit := fun st =>
  .ok () (st.writeTransient slot val)

-- Calldata (CALLDATASIZE / CALLDATALOAD)

@[noinline] def calldatasize : EvmM UInt256 := fun st =>
  .ok (UInt256.ofNat st.env.calldata.size) st

@[noinline] def calldataload (offset : UInt256) : EvmM UInt256 := fun st =>
  .ok (UInt256.readWordAt st.env.calldata offset.toNat) st

-- Environment opcodes

@[noinline] def caller : EvmM Address := fun st => .ok st.env.caller st
@[noinline] def origin : EvmM Address := fun st => .ok st.env.origin st
@[noinline] def callvalue : EvmM UInt256 := fun st => .ok st.env.callvalue st
@[noinline] def selfAddress : EvmM Address := fun st => .ok st.env.selfAddress st
@[noinline] def timestamp : EvmM UInt256 := fun st => .ok st.env.timestamp st
@[noinline] def blockNumber : EvmM UInt256 := fun st => .ok st.env.blockNumber st
@[noinline] def chainId : EvmM UInt256 := fun st => .ok st.env.chainId st
@[noinline] def gasPrice : EvmM UInt256 := fun st => .ok st.env.gasPrice st
@[noinline] def baseFee : EvmM UInt256 := fun st => .ok st.env.baseFee st
@[noinline] def selfBalance : EvmM UInt256 := fun st => .ok st.env.selfBalance st

-- Zero-heap static-scratchpad Keccak-256 (MSTORE 0x00.. + KECCAK256)

/-- `keccak256(abi.encode(a))` using static scratchpad `0x00..0x1f`. -/
@[noinline] def keccak256_1 (a : UInt256) : EvmM UInt256 := fun st =>
  .ok (Keccak256.hashWord1 a) st

/-- `keccak256(abi.encode(a, b))` using static scratchpad `0x00..0x3f` (Solidity mapping slot). -/
@[noinline] def keccak256_2 (a b : UInt256) : EvmM UInt256 := fun st =>
  .ok (Keccak256.hashWord2 a b) st

-- Zero-heap static-scratchpad event logs (LOG1..LOG3)

/-- Emit `LOG1` with 1 topic and 1 word of data (32 bytes at `0x00`). -/
@[noinline] def log1_1 (t0 data0 : UInt256) : EvmM Unit := fun st =>
  .ok () (st.emitLog [t0] data0.toBytes32)

/-- Emit `LOG2` with 2 topics and 1 word of data (32 bytes at `0x00`). -/
@[noinline] def log2_1 (t0 t1 data0 : UInt256) : EvmM Unit := fun st =>
  .ok () (st.emitLog [t0, t1] data0.toBytes32)

/-- Emit `LOG3` with 3 topics and 1 word of data (32 bytes at `0x00`) — e.g. ERC-20 Transfer/Approval. -/
@[noinline] def log3_1 (t0 t1 t2 data0 : UInt256) : EvmM Unit := fun st =>
  .ok () (st.emitLog [t0, t1, t2] data0.toBytes32)

/-- Emit `LOG3` with 3 topics and 2 words of data (64 bytes at `0x00..0x3f`) — e.g. AMM Swap/Mint/Burn. -/
@[noinline] def log3_2 (t0 t1 t2 data0 data1 : UInt256) : EvmM Unit := fun st =>
  .ok () (st.emitLog [t0, t1, t2] (data0.toBytes32 ++ data1.toBytes32))

-- Halting / Return / Revert primitives (zero-heap static scratchpad)

@[noinline] def stop : EvmM Unit := fun st =>
  .ret ByteArray.empty st

@[noinline] def returnEmpty : EvmM Unit := fun st =>
  .ret ByteArray.empty st

/-- `RETURN(0x00, 32)` with single ABI word. -/
@[noinline] def returnWord (w : UInt256) : EvmM Unit := fun st =>
  .ret w.toBytes32 st

/-- `RETURN(0x00, 64)` with two ABI words. -/
@[noinline] def return2Words (a b : UInt256) : EvmM Unit := fun st =>
  .ret (a.toBytes32 ++ b.toBytes32) st

/-- `RETURN(0x00, 96)` with three ABI words (e.g. ABI-encoded short string). -/
@[noinline] def return3Words (a b c : UInt256) : EvmM Unit := fun st =>
  .ret (a.toBytes32 ++ b.toBytes32 ++ c.toBytes32) st

/-- `REVERT(0x00, 0)`. -/
@[noinline] def revertEmpty : EvmM Unit := fun st =>
  .revert ByteArray.empty st

/-- `MSTORE(0x00, code); REVERT(0x00, 32)`. -/
@[noinline] def revertWith (code : UInt256) : EvmM Unit := fun st =>
  .revert code.toBytes32 st

/-- Guard condition: revert with `code` if `cond == false`. -/
@[inline] def require (cond : Bool) (code : UInt256) : EvmM Unit :=
  if cond then pure () else revertWith code

end LeanEVM.Runtime
