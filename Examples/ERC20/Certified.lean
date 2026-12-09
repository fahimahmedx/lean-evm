import Examples.ERC20
import LeanEVM.Compiler.Reify
import LeanEVM.Compiler.SourceRefinement
import LeanEVM.Verify

namespace Examples.ERC20

open LeanEVM LeanEVM.Compiler LeanEVM.EVM LeanEVM.Runtime LeanEVM.ABI LeanEVM.Math
open LeanEVM.Verify

certified_contract Certified := Examples.ERC20.entrypoint

/-- Selectors, event topics and packed strings, evaluated by the kernel (Keccak-256
    included). These are the standard ERC-20 values. -/
theorem const_vals :
    selName = 0x06fdde03 ∧ selSymbol = 0x95d89b41 ∧ selDecimals = 0x313ce567 ∧
    selTotalSupply = 0x18160ddd ∧ selBalanceOf = 0x70a08231 ∧ selAllowance = 0xdd62ed3e ∧
    selInitialize = 0xcd6dc687 ∧ selMint = 0x40c10f19 ∧ selTransfer = 0xa9059cbb ∧
    selApprove = 0x095ea7b3 ∧ selTransferFrom = 0x23b872dd ∧
    topicTransfer = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef ∧
    topicApproval = 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 ∧
    packedName = 0x4c65616e546f6b656e0000000000000000000000000000000000000000000000 ∧
    packedSymbol = 0x4c544b4e00000000000000000000000000000000000000000000000000000000 := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- The compiled IR computes exactly what the Lean `entrypoint` computes. -/
theorem ir_refines_source : IRRefinesSource entrypoint Certified.ir := by
  intro st
  refine ⟨128, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := const_vals
  ir_symex [entrypoint, doName, doSymbol, doDecimals, doTotalSupply, doBalanceOf, doAllowance,
    doInitialize, doMint, doTransfer, doApprove, doTransferFrom, transferInternal,
    slotTotalSupply, slotBalances, slotAllowances, slotOwner, slotInitialized,
    errZeroAddress, errUnauthorized, errAlreadyInit, errInsufficientBal, errInsufficientAllw,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, errOverflow, errUnderflow]

end Examples.ERC20
