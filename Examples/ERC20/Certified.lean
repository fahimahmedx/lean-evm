/-
  Examples.ERC20.Certified — The ERC-20 token, verified down to its deployed bytes.

  Same structure as `Examples/Counter/Certified.lean`:

  1. `certified_contract` reifies the compile; the kernel re-checks the code-generation and
     layout validators on the concrete IR and bytes (`Certified.bytecode_refines_ir`).
  2. `ir_refines_source` proves the compiled IR computes what `entrypoint` computes, by
     symbolic execution, one case per selector.
  3. `bytecode_refines_source` composes the two.

  The `onchain_*` theorems at the end are about executing `Certified.runtime`, the bytes
  that `lean-evm build --certify` writes to disk (`scripts/build-and-test.sh` compares
  them): what `balanceOf`, `totalSupply` and `transfer` do, that a transfer conserves the
  two balances and leaves the supply alone, and that only the owner can `mint`.

  Balances live at `keccak256(account, 1)`. Statements that need two such slots to differ,
  or to differ from slot 0, take that as an explicit hypothesis about the accounts in the
  call. It cannot be proved (it is collision resistance of Keccak-256), and it is stated per
  call rather than for all 2^256 words, where it would be false with high probability.
-/
import Examples.ERC20
import LeanEVM.Compiler.Reify
import LeanEVM.Compiler.SourceRefinement
import LeanEVM.Verify

namespace Examples.ERC20

open LeanEVM LeanEVM.Compiler LeanEVM.EVM LeanEVM.Runtime LeanEVM.ABI LeanEVM.Math
open LeanEVM.Verify

certified_contract Certified := Examples.ERC20.entrypoint

-- The selectors and event topics, each evaluated by the kernel (Keccak-256 included).
-- One theorem per constant: the kernel keeps every intermediate term of a declaration
-- alive until it is done, so hashing them all in one declaration needs over 20 GB.
theorem selName_val : selName = 0x06fdde03 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selSymbol_val : selSymbol = 0x95d89b41 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selDecimals_val : selDecimals = 0x313ce567 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selTotalSupply_val : selTotalSupply = 0x18160ddd := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selBalanceOf_val : selBalanceOf = 0x70a08231 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selAllowance_val : selAllowance = 0xdd62ed3e := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selInitialize_val : selInitialize = 0xcd6dc687 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selMint_val : selMint = 0x40c10f19 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selTransfer_val : selTransfer = 0xa9059cbb := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selApprove_val : selApprove = 0x095ea7b3 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem selTransferFrom_val : selTransferFrom = 0x23b872dd := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicTransfer_val :
    topicTransfer = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef := by
  set_option maxRecDepth 100000 in decide +kernel
theorem topicApproval_val :
    topicApproval = 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem packedName_val :
    packedName = 0x4c65616e546f6b656e0000000000000000000000000000000000000000000000 := by
  set_option maxRecDepth 100000 in decide +kernel
theorem packedSymbol_val :
    packedSymbol = 0x4c544b4e00000000000000000000000000000000000000000000000000000000 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- All of the above, in the order the proofs below destructure them. -/
theorem const_vals :
    selName = 0x06fdde03 ∧
    selSymbol = 0x95d89b41 ∧
    selDecimals = 0x313ce567 ∧
    selTotalSupply = 0x18160ddd ∧
    selBalanceOf = 0x70a08231 ∧
    selAllowance = 0xdd62ed3e ∧
    selInitialize = 0xcd6dc687 ∧
    selMint = 0x40c10f19 ∧
    selTransfer = 0xa9059cbb ∧
    selApprove = 0x095ea7b3 ∧
    selTransferFrom = 0x23b872dd ∧
    topicTransfer = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef ∧
    topicApproval = 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 ∧
    packedName = 0x4c65616e546f6b656e0000000000000000000000000000000000000000000000 ∧
    packedSymbol = 0x4c544b4e00000000000000000000000000000000000000000000000000000000 :=
  ⟨selName_val, selSymbol_val, selDecimals_val, selTotalSupply_val, selBalanceOf_val,
   selAllowance_val, selInitialize_val, selMint_val, selTransfer_val, selApprove_val,
   selTransferFrom_val, topicTransfer_val, topicApproval_val, packedName_val,
   packedSymbol_val⟩


/-- The selector word of the call described by `st`. -/
local macro "selOf(" st:term ")" : term =>
  `(UInt256.shr 224 (UInt256.readWordAt (EvmState.env $st).calldata (UInt256.toNat 0)))

/-- Symbolically execute the compiled IR and the source `entrypoint`, given what is known
    about the selector. -/
local macro "erc20_symex" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := const_vals
    ir_symex [entrypoint, doName, doSymbol, doDecimals, doTotalSupply, doBalanceOf, doAllowance,
      doInitialize, doMint, doTransfer, doApprove, doTransferFrom, transferInternal,
      slotTotalSupply, slotBalances, slotAllowances, slotOwner, slotInitialized,
      errZeroAddress, errUnauthorized, errAlreadyInit, errInsufficientBal, errInsufficientAllw,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      errOverflow, errUnderflow, $hs,*]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The compiled IR computes exactly what the Lean `entrypoint` computes. -/
theorem ir_refines_source : IRRefinesSource entrypoint Certified.ir := by
  intro st
  refine ⟨128, ?_⟩
  by_cases c1 : selOf(st) = 0x06fdde03
  · erc20_symex [c1]
  by_cases c2 : selOf(st) = 0x95d89b41
  · erc20_symex [c2]
  by_cases c3 : selOf(st) = 0x313ce567
  · erc20_symex [c3]
  by_cases c4 : selOf(st) = 0x18160ddd
  · erc20_symex [c4]
  by_cases c5 : selOf(st) = 0x70a08231
  · erc20_symex [c5]
  by_cases c6 : selOf(st) = 0xdd62ed3e
  · erc20_symex [c6]
  by_cases c7 : selOf(st) = 0xcd6dc687
  · erc20_symex [c7]
  by_cases c8 : selOf(st) = 0x40c10f19
  · erc20_symex [c8]
  by_cases c9 : selOf(st) = 0xa9059cbb
  · erc20_symex [c9]
  by_cases c10 : selOf(st) = 0x095ea7b3
  · erc20_symex [c10]
  by_cases c11 : selOf(st) = 0x23b872dd
  · erc20_symex [c11]
  -- no selector matches
  have d1 := UInt256.eq_false_of_ne c1
  have d2 := UInt256.eq_false_of_ne c2
  have d3 := UInt256.eq_false_of_ne c3
  have d4 := UInt256.eq_false_of_ne c4
  have d5 := UInt256.eq_false_of_ne c5
  have d6 := UInt256.eq_false_of_ne c6
  have d7 := UInt256.eq_false_of_ne c7
  have d8 := UInt256.eq_false_of_ne c8
  have d9 := UInt256.eq_false_of_ne c9
  have d10 := UInt256.eq_false_of_ne c10
  have d11 := UInt256.eq_false_of_ne c11
  erc20_symex [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]

/-- **End to end.** Executing the ERC-20's runtime bytecode on any call does what the Lean
    source `entrypoint` says: same return or revert data, same storage, same logs. -/
theorem bytecode_refines_source : BytecodeRefinesSource entrypoint Certified.runtime :=
  Compiler.bytecode_refines_source ir_refines_source Certified.bytecode_refines_ir


-- ============================================================================
-- Source-level specifications of whole calls (through the dispatcher)
-- ============================================================================

/-- Storage slot of `balanceOf[a]`. -/
def balanceSlot (a : UInt256) : UInt256 := Keccak256.hashWord2 a slotBalances

/-- First ABI argument word of the call. -/
def arg0 (st : EvmState) : UInt256 := UInt256.readWordAt st.env.calldata (UInt256.toNat 4)

/-- Second ABI argument word of the call. -/
def arg1 (st : EvmState) : UInt256 := UInt256.readWordAt st.env.calldata (UInt256.toNat 36)

/-- First ABI argument, as an address (low 160 bits). -/
def addr0 (st : EvmState) : UInt256 := UInt256.land (arg0 st) UInt256.addressMask

/-- Run the source `entrypoint` symbolically, given facts about the call. -/
local macro "erc20_src" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := const_vals
    have hz : UInt256.isZero (0 : UInt256) = true := by decide
    simp (config := { implicitDefEqProofs := false, dsimp := false }) only
      [src_sem, entrypoint, doName, doSymbol, doDecimals, doTotalSupply, doBalanceOf, doAllowance,
       doInitialize, doMint, doTransfer, doApprove, doTransferFrom, transferInternal,
       slotTotalSupply, slotBalances, slotAllowances, slotOwner, slotInitialized,
       errZeroAddress, errUnauthorized, errAlreadyInit, errInsufficientBal, errInsufficientAllw,
       balanceSlot, arg0, arg1, addr0,
       h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hz,
       errOverflow, errUnderflow, reduceUInt256Eq, reduceUInt256Arith,
       Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, $hs,*]))

/-- `balanceOf(a)`: returns `balanceOf[a]` and changes nothing. -/
theorem entrypoint_balanceOf (st : EvmState) (hsel : CallsSelector st selBalanceOf)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 36 = true) :
    entrypoint st = .ret (st.storage (balanceSlot (addr0 st))).toBytes32 st := by
  obtain ⟨hsz4, hs⟩ := hsel
  erc20_src [hsz4, hs, hval, hsz]

/-- `totalSupply()`: returns slot 0 and changes nothing. -/
theorem entrypoint_totalSupply (st : EvmState) (hsel : CallsSelector st selTotalSupply)
    (hval : st.env.callvalue = 0) :
    entrypoint st = .ret (st.storage slotTotalSupply).toBytes32 st := by
  obtain ⟨hsz4, hs⟩ := hsel
  erc20_src [hsz4, hs, hval]

/-- `transfer(to, amount)` between two different accounts, when the sender has the funds
    and the recipient's balance does not overflow: debits the sender, credits the
    recipient, logs `Transfer` and returns `true`. -/
theorem entrypoint_transfer (st : EvmState) (hsel : CallsSelector st selTransfer)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hslot : balanceSlot (addr0 st) ≠ balanceSlot st.env.caller)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = true)
    (hov : UInt256.ge (UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st))
      (st.storage (balanceSlot (addr0 st))) = true) :
    entrypoint st = .ret (UInt256.toBytes32 1)
      (((st.writeStorage (balanceSlot st.env.caller)
            (UInt256.sub (st.storage (balanceSlot st.env.caller)) (arg1 st))).writeStorage
          (balanceSlot (addr0 st))
            (UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st))).emitLog
        [topicTransfer, st.env.caller, addr0 st] (arg1 st).toBytes32) := by
  obtain ⟨hsz4, hs⟩ := hsel
  have hb := beq_false_of_ne hslot
  simp only [balanceSlot, arg0, arg1, addr0, slotBalances, addressMask_val] at hto hb hbal hov
  erc20_src [hsz4, hs, hval, hsz, hfrom, hto, hb, hbal, hov, EvmState.writeStorage, EvmState.emitLog]
  rfl

/-- `transfer` of more than the sender's balance reverts with the insufficient-balance code. -/
theorem entrypoint_transfer_insufficient (st : EvmState) (hsel : CallsSelector st selTransfer)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = false) :
    entrypoint st = .revert errInsufficientBal.toBytes32 st := by
  obtain ⟨hsz4, hs⟩ := hsel
  simp only [balanceSlot, arg0, arg1, addr0, slotBalances, addressMask_val] at hto hbal
  erc20_src [hsz4, hs, hval, hsz, hfrom, hto, hbal]

/-- Access control: `mint` called by anyone but the stored owner reverts, whatever the
    arguments, value or calldata length. -/
theorem entrypoint_mint_unauthorized (st : EvmState) (hsel : CallsSelector st selMint)
    (hnot : UInt256.eq st.env.caller (st.storage slotOwner) = false) :
    ∃ data st', entrypoint st = .revert data st' := by
  obtain ⟨hsz4, hs⟩ := hsel
  simp only [slotOwner] at hnot
  erc20_src [hsz4, hs, hnot]
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

-- ============================================================================
-- The same statements, about executing the deployed bytes
--
-- `callResult Certified.runtime st n` is the machine after `n` steps of running the
-- runtime bytecode on the call described by `st`. Each theorem holds at every step count
-- at which that machine has halted; `onchain_halts` says there is one.
--
-- The model describes one call frame. When a frame reverts, the protocol discards its
-- storage writes and logs, so for a reverting call the only thing claimed is the revert.
-- ============================================================================

theorem sub_toNat_of_ge (a b : UInt256) (h : UInt256.ge a b = true) :
    (UInt256.sub a b).toNat + b.toNat = a.toNat := by
  simp only [UInt256.ge, UInt256.sub, UInt256.toNat, BitVec.le_def, BitVec.toNat_sub,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

theorem add_toNat_of_ge (a b : UInt256) (h : UInt256.ge (UInt256.add a b) a = true) :
    (UInt256.add a b).toNat = a.toNat + b.toNat := by
  simp only [UInt256.ge, UInt256.add, UInt256.toNat, BitVec.le_def, BitVec.toNat_add,
             decide_eq_true_eq] at h ⊢
  have := a.val.isLt
  have := b.val.isLt
  omega

/-- Every call to the deployed token halts (in the gas-free model). -/
theorem onchain_halts (st : EvmState) :
    ∃ n, (callResult Certified.runtime st n).halted.isSome = true :=
  bytecode_refines_source.halts st

/-- `balanceOf(a)` on the deployed bytes returns `balanceOf[a]` and leaves storage and logs
    untouched. -/
theorem onchain_balanceOf (st : EvmState) (hsel : CallsSelector st selBalanceOf)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 36 = true) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted =
        some (.returned (st.storage (balanceSlot (addr0 st))).toBytes32) ∧
    (callResult Certified.runtime st n).storage = st.storage ∧
    (callResult Certified.runtime st n).logs = st.logs := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_balanceOf st hsel hval hsz] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- `totalSupply()` on the deployed bytes returns slot 0 and leaves storage and logs
    untouched. -/
theorem onchain_totalSupply (st : EvmState) (hsel : CallsSelector st selTotalSupply)
    (hval : st.env.callvalue = 0) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted =
        some (.returned (st.storage slotTotalSupply).toBytes32) ∧
    (callResult Certified.runtime st n).storage = st.storage ∧
    (callResult Certified.runtime st n).logs = st.logs := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_totalSupply st hsel hval] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- `transfer(to, amount)` on the deployed bytes, between two different accounts with
    sufficient funds: returns `true`, debits the sender by `amount`, credits the recipient
    by `amount`, writes no other storage slot, and appends exactly one `Transfer` log. -/
theorem onchain_transfer (st : EvmState) (hsel : CallsSelector st selTransfer)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hslot : balanceSlot (addr0 st) ≠ balanceSlot st.env.caller)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = true)
    (hov : UInt256.ge (UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st))
      (st.storage (balanceSlot (addr0 st))) = true) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted = some (.returned (UInt256.toBytes32 1)) ∧
    (callResult Certified.runtime st n).storage (balanceSlot st.env.caller) =
        UInt256.sub (st.storage (balanceSlot st.env.caller)) (arg1 st) ∧
    (callResult Certified.runtime st n).storage (balanceSlot (addr0 st)) =
        UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st) ∧
    (∀ k, k ≠ balanceSlot st.env.caller → k ≠ balanceSlot (addr0 st) →
        (callResult Certified.runtime st n).storage k = st.storage k) ∧
    (callResult Certified.runtime st n).logs =
        st.logs ++ [{ topics := [topicTransfer, st.env.caller, addr0 st],
                      data := (arg1 st).toBytes32 }] := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_transfer st hsel hval hsz hfrom hto hslot hbal hov] at h
  obtain ⟨h1, h2, _, h4⟩ := h
  have hne := Ne.symm hslot
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [h2]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog, hne]
  · rw [h2]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog]
  · intro k hk1 hk2
    rw [h2]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog, hk1, hk2]
  · rw [h4]; simp [worldOf, EvmState.writeStorage, EvmState.emitLog]

/-- A successful `transfer` on the deployed bytes moves tokens and neither creates nor
    destroys them: the two balances sum to what they summed to before, as integers. -/
theorem onchain_transfer_conserves (st : EvmState) (hsel : CallsSelector st selTransfer)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hslot : balanceSlot (addr0 st) ≠ balanceSlot st.env.caller)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = true)
    (hov : UInt256.ge (UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st))
      (st.storage (balanceSlot (addr0 st))) = true) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    ((callResult Certified.runtime st n).storage (balanceSlot st.env.caller)).toNat +
      ((callResult Certified.runtime st n).storage (balanceSlot (addr0 st))).toNat =
    (st.storage (balanceSlot st.env.caller)).toNat +
      (st.storage (balanceSlot (addr0 st))).toNat := by
  obtain ⟨_, hf, ht, _, _⟩ := onchain_transfer st hsel hval hsz hfrom hto hslot hbal hov n hh
  rw [hf, ht]
  have h1 := sub_toNat_of_ge _ _ hbal
  have h2 := add_toNat_of_ge _ _ hov
  omega

/-- A successful `transfer` on the deployed bytes does not change `totalSupply`, as long as
    neither balance slot is the `totalSupply` slot (a Keccak-256 preimage of zero). -/
theorem onchain_transfer_preserves_totalSupply (st : EvmState)
    (hsel : CallsSelector st selTransfer) (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hslot : balanceSlot (addr0 st) ≠ balanceSlot st.env.caller)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = true)
    (hov : UInt256.ge (UInt256.add (st.storage (balanceSlot (addr0 st))) (arg1 st))
      (st.storage (balanceSlot (addr0 st))) = true)
    (hts1 : slotTotalSupply ≠ balanceSlot st.env.caller)
    (hts2 : slotTotalSupply ≠ balanceSlot (addr0 st)) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).storage slotTotalSupply = st.storage slotTotalSupply :=
  (onchain_transfer st hsel hval hsz hfrom hto hslot hbal hov n hh).2.2.2.1 _ hts1 hts2

/-- `transfer` of more than the sender's balance reverts on the deployed bytes with the
    insufficient-balance code. -/
theorem onchain_transfer_insufficient (st : EvmState) (hsel : CallsSelector st selTransfer)
    (hval : st.env.callvalue = 0)
    (hsz : UInt256.ge (UInt256.ofNat st.env.calldata.size) 68 = true)
    (hfrom : UInt256.isZero st.env.caller = false)
    (hto : UInt256.isZero (addr0 st) = false)
    (hbal : UInt256.ge (st.storage (balanceSlot st.env.caller)) (arg1 st) = false) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    (callResult Certified.runtime st n).halted =
        some (.reverted errInsufficientBal.toBytes32) := by
  have h := bytecode_refines_source.halted_eq st n hh
  rw [entrypoint_transfer_insufficient st hsel hval hsz hfrom hto hbal] at h
  exact h.1

/-- Access control on the deployed bytes: `mint` called by anyone but the stored owner
    reverts, whatever the arguments, value or calldata length. -/
theorem onchain_mint_unauthorized (st : EvmState) (hsel : CallsSelector st selMint)
    (hnot : UInt256.eq st.env.caller (st.storage slotOwner) = false) (n : Nat)
    (hh : (callResult Certified.runtime st n).halted.isSome = true) :
    ∃ data, (callResult Certified.runtime st n).halted = some (.reverted data) := by
  have h := bytecode_refines_source.halted_eq st n hh
  obtain ⟨data, st', he⟩ := entrypoint_mint_unauthorized st hsel hnot
  rw [he] at h
  exact ⟨data, h.1⟩

end Examples.ERC20
