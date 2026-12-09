/-
  Examples.ERC20 — Verified zero-heap Solidity-ABI ERC-20 Token in pure Lean 4.

  Storage layout (Solidity-compatible):
    slot 0 : totalSupply (uint256)
    slot 1 : balances    mapping(address => uint256)
    slot 2 : allowances  mapping(address => mapping(address => uint256))
    slot 3 : owner       (address; bound to CREATE deployer via --init-owner-slot 3)
    slot 4 : initialized (uint256; 0 -> 1 once via deployer-gated `initialize`)

  ABI Methods:
    name()                                      -> string ("LeanToken")
    symbol()                                    -> string ("LTKN")
    decimals()                                  -> uint8  (18)
    totalSupply()                               -> uint256
    balanceOf(address)                          -> uint256
    allowance(address,address)                  -> uint256
    initialize(address owner, uint256 supply)   -> bool
    mint(address to, uint256 amount)            -> bool
    transfer(address to, uint256 amount)        -> bool
    approve(address spender, uint256 amount)    -> bool
    transferFrom(address from, address to, uint256 amount) -> bool
-/
import LeanEVM

namespace Examples.ERC20

open LeanEVM
open LeanEVM.Runtime
open LeanEVM.ABI
open LeanEVM.Math

-- Storage slots
def slotTotalSupply : UInt256 := 0
def slotBalances    : UInt256 := 1
def slotAllowances  : UInt256 := 2
def slotOwner       : UInt256 := 3
def slotInitialized : UInt256 := 4

-- Error codes
def errZeroAddress      : UInt256 := 0x20
def errUnauthorized     : UInt256 := 0x21
def errAlreadyInit      : UInt256 := 0x22
def errInsufficientBal  : UInt256 := 0x23
def errInsufficientAllw : UInt256 := 0x24

-- Solidity 4-byte selectors (compile-time Keccak256)
def selName         : UInt256 := Keccak256.selector "name()"
def selSymbol       : UInt256 := Keccak256.selector "symbol()"
def selDecimals     : UInt256 := Keccak256.selector "decimals()"
def selTotalSupply  : UInt256 := Keccak256.selector "totalSupply()"
def selBalanceOf    : UInt256 := Keccak256.selector "balanceOf(address)"
def selAllowance    : UInt256 := Keccak256.selector "allowance(address,address)"
def selInitialize   : UInt256 := Keccak256.selector "initialize(address,uint256)"
def selMint         : UInt256 := Keccak256.selector "mint(address,uint256)"
def selTransfer     : UInt256 := Keccak256.selector "transfer(address,uint256)"
def selApprove      : UInt256 := Keccak256.selector "approve(address,uint256)"
def selTransferFrom : UInt256 := Keccak256.selector "transferFrom(address,address,uint256)"

-- Standard ERC-20 Event topic0 hashes
def topicTransfer : UInt256 := Keccak256.topic0 "Transfer(address,address,uint256)"
def topicApproval : UInt256 := Keccak256.topic0 "Approval(address,address,uint256)"

-- Packed short strings (zero-heap ABI return)
def packedName   : UInt256 := packShortStringWord "LeanToken"
def packedSymbol : UInt256 := packShortStringWord "LTKN"

def contractABI : ContractABI := {
  name := "LeanToken"
  methods := [
    { name := "name", outputs := [{ name := "", ty := "string" }], mutability := .view },
    { name := "symbol", outputs := [{ name := "", ty := "string" }], mutability := .view },
    { name := "decimals", outputs := [{ name := "", ty := "uint8" }], mutability := .view },
    { name := "totalSupply", outputs := [{ name := "", ty := "uint256" }], mutability := .view },
    { name := "balanceOf", inputs := [{ name := "account", ty := "address" }],
      outputs := [{ name := "", ty := "uint256" }], mutability := .view },
    { name := "allowance",
      inputs := [{ name := "owner", ty := "address" }, { name := "spender", ty := "address" }],
      outputs := [{ name := "", ty := "uint256" }], mutability := .view },
    { name := "initialize",
      inputs := [{ name := "owner", ty := "address" }, { name := "initialSupply", ty := "uint256" }],
      outputs := [{ name := "", ty := "bool" }] },
    { name := "mint",
      inputs := [{ name := "to", ty := "address" }, { name := "amount", ty := "uint256" }],
      outputs := [{ name := "", ty := "bool" }] },
    { name := "transfer",
      inputs := [{ name := "to", ty := "address" }, { name := "amount", ty := "uint256" }],
      outputs := [{ name := "", ty := "bool" }] },
    { name := "approve",
      inputs := [{ name := "spender", ty := "address" }, { name := "amount", ty := "uint256" }],
      outputs := [{ name := "", ty := "bool" }] },
    { name := "transferFrom",
      inputs := [{ name := "from", ty := "address" }, { name := "to", ty := "address" },
                 { name := "amount", ty := "uint256" }],
      outputs := [{ name := "", ty := "bool" }] }
  ]
  events := [
    { name := "Transfer", inputs := [
        { name := "from", ty := "address", indexed := true },
        { name := "to", ty := "address", indexed := true },
        { name := "value", ty := "uint256", indexed := false }
      ] },
    { name := "Approval", inputs := [
        { name := "owner", ty := "address", indexed := true },
        { name := "spender", ty := "address", indexed := true },
        { name := "value", ty := "uint256", indexed := false }
      ] }
  ]
}

/-- Internal transfer primitive: safe on self-transfer (`from == to`), emits ERC-20 `Transfer`. -/
def transferInternal (fromAddr toAddr amount : UInt256) : EvmM Unit := do
  require (!(UInt256.isZero fromAddr)) errZeroAddress
  require (!(UInt256.isZero toAddr)) errZeroAddress
  let fromSlot ← mappingSlot fromAddr slotBalances
  let fromBal ← sload fromSlot
  require (UInt256.ge fromBal amount) errInsufficientBal
  let newFromBal := UInt256.sub fromBal amount
  sstore fromSlot newFromBal
  let toSlot ← mappingSlot toAddr slotBalances
  let toBal ← sload toSlot
  let newToBal ← checkedAdd toBal amount
  sstore toSlot newToBal
  log3_1 topicTransfer fromAddr toAddr amount

def doName : EvmM Unit := do
  nonPayable
  returnShortString 9 packedName

def doSymbol : EvmM Unit := do
  nonPayable
  returnShortString 4 packedSymbol

def doDecimals : EvmM Unit := do
  nonPayable
  returnUint256 18

def doTotalSupply : EvmM Unit := do
  nonPayable
  let ts ← sload slotTotalSupply
  returnUint256 ts

def doBalanceOf : EvmM Unit := do
  nonPayable
  requireCalldataSize 36
  let acct ← argAddress 0
  let slot ← mappingSlot acct slotBalances
  let bal ← sload slot
  returnUint256 bal

def doAllowance : EvmM Unit := do
  nonPayable
  requireCalldataSize 68
  let owner ← argAddress 0
  let spender ← argAddress 1
  let slot ← mapping2Slot owner spender slotAllowances
  let allw ← sload slot
  returnUint256 allw

def doInitialize : EvmM Unit := do
  nonPayable
  requireCalldataSize 68
  let curOwner ← sload slotOwner
  let sender ← caller
  require (!(UInt256.isZero curOwner)) errUnauthorized
  require (UInt256.eq sender curOwner) errUnauthorized
  let isInit ← sload slotInitialized
  require (UInt256.isZero isInit) errAlreadyInit
  let initOwner ← argAddress 0
  let initSupply ← argWord 1
  require (!(UInt256.isZero initOwner)) errZeroAddress
  sstore slotInitialized 1
  sstore slotOwner initOwner
  sstore slotTotalSupply initSupply
  let balSlot ← mappingSlot initOwner slotBalances
  sstore balSlot initSupply
  log3_1 topicTransfer 0 initOwner initSupply
  returnBool true

def doMint : EvmM Unit := do
  nonPayable
  requireCalldataSize 68
  let isInit ← sload slotInitialized
  require (!(UInt256.isZero isInit)) errUnauthorized
  let curOwner ← sload slotOwner
  let sender ← caller
  require (!(UInt256.isZero curOwner)) errUnauthorized
  require (UInt256.eq sender curOwner) errUnauthorized
  let toAddr ← argAddress 0
  let amount ← argWord 1
  require (!(UInt256.isZero toAddr)) errZeroAddress
  let ts ← sload slotTotalSupply
  let newTs ← checkedAdd ts amount
  sstore slotTotalSupply newTs
  let toSlot ← mappingSlot toAddr slotBalances
  let toBal ← sload toSlot
  let newToBal ← checkedAdd toBal amount
  sstore toSlot newToBal
  log3_1 topicTransfer 0 toAddr amount
  returnBool true

def doTransfer : EvmM Unit := do
  nonPayable
  requireCalldataSize 68
  let sender ← caller
  let toAddr ← argAddress 0
  let amount ← argWord 1
  transferInternal sender toAddr amount
  returnBool true

def doApprove : EvmM Unit := do
  nonPayable
  requireCalldataSize 68
  let sender ← caller
  let spender ← argAddress 0
  let amount ← argWord 1
  require (!(UInt256.isZero spender)) errZeroAddress
  let slot ← mapping2Slot sender spender slotAllowances
  sstore slot amount
  log3_1 topicApproval sender spender amount
  returnBool true

def doTransferFrom : EvmM Unit := do
  nonPayable
  requireCalldataSize 100
  let spender ← caller
  let fromAddr ← argAddress 0
  let toAddr ← argAddress 1
  let amount ← argWord 2
  let allwSlot ← mapping2Slot fromAddr spender slotAllowances
  let curAllw ← sload allwSlot
  if !(UInt256.eq curAllw UInt256.maxValue) then
    require (UInt256.ge curAllw amount) errInsufficientAllw
    sstore allwSlot (UInt256.sub curAllw amount)
  transferInternal fromAddr toAddr amount
  returnBool true

/-- ERC-20 contract entrypoint compiled natively to Base Denim EVM bytecode. -/
def entrypoint : EvmM Unit := do
  requireCalldataSize 4
  let sel ← callSelector
  if UInt256.eq sel selTransfer then
    doTransfer
  else if UInt256.eq sel selBalanceOf then
    doBalanceOf
  else if UInt256.eq sel selApprove then
    doApprove
  else if UInt256.eq sel selTransferFrom then
    doTransferFrom
  else if UInt256.eq sel selAllowance then
    doAllowance
  else if UInt256.eq sel selTotalSupply then
    doTotalSupply
  else if UInt256.eq sel selMint then
    doMint
  else if UInt256.eq sel selInitialize then
    doInitialize
  else if UInt256.eq sel selName then
    doName
  else if UInt256.eq sel selSymbol then
    doSymbol
  else if UInt256.eq sel selDecimals then
    doDecimals
  else
    revertWith 0xdead

-- ============================================================================
-- Contract-Level Functional Correctness Proofs (`0 sorry`)
-- ============================================================================

/-- `transferInternal` NEVER modifies `totalSupply` (slot 0) assuming non-collision with slot 0. -/
theorem transferInternal_preserves_totalSupply
    (fromAddr toAddr amount : UInt256) (st st' : EvmState)
    (h1 : Keccak256.hashWord2 fromAddr slotBalances ≠ slotTotalSupply)
    (h2 : Keccak256.hashWord2 toAddr slotBalances ≠ slotTotalSupply)
    (hok : transferInternal fromAddr toAddr amount st = .ok () st') :
    st'.storage slotTotalSupply = st.storage slotTotalSupply := by
  unfold transferInternal at hok
  obtain ⟨_, s1, hq1, hok1⟩ := Verify.bind_eq_ok _ _ _ _ _ hok
  obtain ⟨_, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq1
  obtain ⟨_, s2, hq2, hok2⟩ := Verify.bind_eq_ok _ _ _ _ _ hok1
  obtain ⟨_, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq2
  obtain ⟨fs, s3, hfs, hok3⟩ := Verify.bind_eq_ok _ _ _ _ _ hok2
  obtain ⟨hfsEq, rfl⟩ : fs = Keccak256.hashWord2 fromAddr slotBalances ∧ s3 = _ := by
    unfold mappingSlot keccak256_2 at hfs; cases hfs; exact ⟨rfl, rfl⟩
  rw [← hfsEq] at h1
  obtain ⟨fb, s4, hfb, hok4⟩ := Verify.bind_eq_ok _ _ _ _ _ hok3
  unfold sload EvmState.readStorage at hfb; cases hfb
  obtain ⟨_, s5, hq3, hok5⟩ := Verify.bind_eq_ok _ _ _ _ _ hok4
  obtain ⟨_, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq3
  obtain ⟨_, s6, hs6, hok6⟩ := Verify.bind_eq_ok _ _ _ _ _ hok5
  unfold sstore at hs6; cases hs6
  obtain ⟨ts, s7, hts, hok7⟩ := Verify.bind_eq_ok _ _ _ _ _ hok6
  obtain ⟨htsEq, rfl⟩ : ts = Keccak256.hashWord2 toAddr slotBalances ∧
      s7 = s5.writeStorage fs ((s5.storage fs).sub amount) := by
    unfold mappingSlot keccak256_2 at hts; cases hts; exact ⟨rfl, rfl⟩
  rw [← htsEq] at h2
  obtain ⟨tb, s8, htb, hok8⟩ := Verify.bind_eq_ok _ _ _ _ _ hok7
  unfold sload EvmState.readStorage at htb; cases htb
  obtain ⟨ntb, s9, hntb, hok9⟩ := Verify.bind_eq_ok _ _ _ _ _ hok8
  obtain ⟨_, rfl⟩ := checkedAdd_no_overflow _ _ _ _ _ hntb
  obtain ⟨_, s10, hs10, hok10⟩ := Verify.bind_eq_ok _ _ _ _ _ hok9
  unfold sstore at hs10; cases hs10
  clear hok hok1 hok2 hok3 hok4 hok5 hok6 hok7 hok8 hok9 hq1 hq2 hq3 hntb hfs hts hfsEq htsEq
  unfold log3_1 at hok10; cases hok10
  simp only [EvmState.emitLog, EvmState.writeStorage]
  rw [beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h1)]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- `transferInternal` conserves the exact sum of balances `bal(from) + bal(to)` when
    `fromSlot ≠ toSlot`. -/
theorem transferInternal_conserves_balances
    (fromAddr toAddr amount : UInt256) (st st' : EvmState)
    (hdiff : Keccak256.hashWord2 fromAddr slotBalances ≠ Keccak256.hashWord2 toAddr slotBalances)
    (hok : transferInternal fromAddr toAddr amount st = .ok () st') :
    let fs := Keccak256.hashWord2 fromAddr slotBalances
    let ts := Keccak256.hashWord2 toAddr slotBalances
    (st'.storage fs).toNat + (st'.storage ts).toNat =
    (st.storage fs).toNat + (st.storage ts).toNat := by
  dsimp only
  unfold transferInternal at hok
  obtain ⟨_, s1, hq1, hok1⟩ := Verify.bind_eq_ok _ _ _ _ _ hok
  obtain ⟨_, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq1
  obtain ⟨_, s2, hq2, hok2⟩ := Verify.bind_eq_ok _ _ _ _ _ hok1
  obtain ⟨_, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq2
  obtain ⟨fs, s3, hfs, hok3⟩ := Verify.bind_eq_ok _ _ _ _ _ hok2
  obtain ⟨hfsEq, rfl⟩ : fs = Keccak256.hashWord2 fromAddr slotBalances ∧ s3 = _ := by
    unfold mappingSlot keccak256_2 at hfs; cases hfs; exact ⟨rfl, rfl⟩
  rw [← hfsEq] at hdiff ⊢
  obtain ⟨fb, s4, hfb, hok4⟩ := Verify.bind_eq_ok _ _ _ _ _ hok3
  unfold sload EvmState.readStorage at hfb; cases hfb
  obtain ⟨_, s5, hq3, hok5⟩ := Verify.bind_eq_ok _ _ _ _ _ hok4
  obtain ⟨hge, rfl⟩ := Verify.require_eq_ok _ _ _ _ hq3
  obtain ⟨_, s6, hs6, hok6⟩ := Verify.bind_eq_ok _ _ _ _ _ hok5
  unfold sstore at hs6; cases hs6
  obtain ⟨ts, s7, hts, hok7⟩ := Verify.bind_eq_ok _ _ _ _ _ hok6
  obtain ⟨htsEq, rfl⟩ : ts = Keccak256.hashWord2 toAddr slotBalances ∧
      s7 = s5.writeStorage fs ((s5.storage fs).sub amount) := by
    unfold mappingSlot keccak256_2 at hts; cases hts; exact ⟨rfl, rfl⟩
  rw [← htsEq] at hdiff ⊢
  obtain ⟨tb, s8, htb, hok8⟩ := Verify.bind_eq_ok _ _ _ _ _ hok7
  unfold sload EvmState.readStorage at htb; cases htb
  obtain ⟨ntb, s9, hntb, hok9⟩ := Verify.bind_eq_ok _ _ _ _ _ hok8
  obtain ⟨hsum, rfl⟩ := checkedAdd_no_overflow _ _ _ _ _ hntb
  obtain ⟨_, s10, hs10, hok10⟩ := Verify.bind_eq_ok _ _ _ _ _ hok9
  unfold sstore at hs10; cases hs10
  clear hok hok1 hok2 hok3 hok4 hok5 hok6 hok7 hok8 hok9 hq1 hq2 hq3 hntb hfs hts hfsEq htsEq
  unfold log3_1 at hok10; cases hok10
  have hne1 : (fs == ts) = false := beq_false_of_ne hdiff
  have hne2 : (ts == fs) = false := beq_false_of_ne (Ne.symm hdiff)
  simp only [EvmState.emitLog, EvmState.writeStorage, hne1, hne2, beq_self_eq_true,
             Bool.false_eq_true, ↓reduceIte] at hsum ⊢
  rw [hsum]
  simp only [UInt256.ge, UInt256.sub, UInt256.toNat, BitVec.le_def, BitVec.toNat_sub,
             decide_eq_true_eq] at hge ⊢
  have hfa := (s5.storage fs).val.isLt
  have ham := amount.val.isLt
  omega

end Examples.ERC20
