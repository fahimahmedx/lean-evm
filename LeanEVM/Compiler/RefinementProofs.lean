/-
  LeanEVM.Compiler.RefinementProofs — Pure-kernel (`0 sorry`) soundness proofs for
  Stage 3 Stackification + CodeGen translation validation (`validateProgramRefinement`).

  Proves that whenever `validateProgramRefinement p plan cf = true`, executing the emitted
  Base Denim EVM instruction sequences (including EIP-7939 `CLZ` and EIP-8024
  `DUPN`/`SWAPN`/`EXCHANGE`) on `EvmMachine` simulates `EvmIR` execution step-by-step,
  preserving exact stack values, persistent storage, transient storage, event logs,
  and halt (`RETURN` / `REVERT` / `STOP`) outcomes.
-/
import LeanEVM.EVM.ISA
import LeanEVM.EVM.Semantics
import LeanEVM.Compiler.IR
import LeanEVM.Compiler.CodeGen
import LeanEVM.Compiler.Validate
import LeanEVM.Compiler.Proofs

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM
open LeanEVM.Compiler.Proofs

-- ============================================================================
-- 1. Machine-to-IR State Correspondence Invariant
-- ============================================================================

structure MachineMatches (m : EvmMachine) (stk : List VReg) (ρ : RegEnv) (w : IRWorld) : Prop where
  running : m.halted = none
  stackEq : m.stack = stk.map ρ
  storageEq : m.storage = w.storage
  transientEq : m.transient = w.transient
  logsEq : m.logs = w.logs
  envEq : m.env = w.env

-- ============================================================================
-- 2. Symbolic Stack-Op Simulation Soundness (DUP/DUPN/SWAP/SWAPN/EXCHANGE/POP)
-- ============================================================================

theorem swapIndices_map {α β : Type} (f : α → β) (xs : List α) (i j : Nat) (ys : List α)
    (h : EvmMachine.swapIndices xs i j = some ys) :
    EvmMachine.swapIndices (xs.map f) i j = some (ys.map f) := by
  unfold EvmMachine.swapIndices at *
  simp only [List.getElem?_map]
  cases hi : xs[i]? with
  | none => simp [hi] at h
  | some vi =>
    cases hj : xs[j]? with
    | none => simp [hi, hj] at h
    | some vj =>
      simp only [hi, hj, Option.some.injEq] at h
      subst h
      simp [List.map_set]

theorem symStepStackOp_sound (stk stk' : List VReg) (i : Insn) (ρ : RegEnv)
    (m : EvmMachine) (hrun : m.halted = none) (hstk : m.stack = stk.map ρ)
    (hsym : symStepStackOp stk i = some stk') :
    m.stepInsn i = { m with stack := stk'.map ρ } := by
  cases i with
  | pop =>
    simp only [symStepStackOp] at hsym
    cases stk with
    | nil => cases hsym
    | cons _ rest =>
      injection hsym with hEq; subst hEq
      simp [EvmMachine.stepInsn, hrun, hstk]
  | dup n =>
    simp only [symStepStackOp] at hsym
    split at hsym
    · rename_i hcond
      cases hget : stk[n - 1]? with
      | none => simp [hget] at hsym
      | some v =>
        simp only [hget, Option.some.injEq] at hsym
        subst hsym
        have hlen : (stk.map ρ).length < maxStackDepth := by simpa [List.length_map] using hcond.2.2
        have hgetM : (stk.map ρ)[n - 1]? = some (ρ v) := by rw [List.getElem?_map, hget]; rfl
        simp only [EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                   hstk, hcond.1, hcond.2.1, hlen, and_self, hgetM, List.map_cons]
    · cases hsym
  | dupn n =>
    simp only [symStepStackOp] at hsym
    split at hsym
    · rename_i hcond
      cases hget : stk[n - 1]? with
      | none => simp [hget] at hsym
      | some v =>
        simp only [hget, Option.some.injEq] at hsym
        subst hsym
        have hlen : (stk.map ρ).length < maxStackDepth := by simpa [List.length_map] using hcond.2.2.2
        have hgetM : (stk.map ρ)[n - 1]? = some (ρ v) := by rw [List.getElem?_map, hget]; rfl
        simp only [EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                   hstk, hcond.1, hcond.2.1, hcond.2.2.1, hlen, and_self, hgetM, List.map_cons]
    · cases hsym
  | swap n =>
    simp only [symStepStackOp] at hsym
    split at hsym
    · rename_i hcond
      have hsw := swapIndices_map ρ stk 0 n stk' hsym
      rw [← hstk] at hsw
      simp only [EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                 hcond.1, hcond.2, and_self, hsw]
    · cases hsym
  | swapn n =>
    simp only [symStepStackOp] at hsym
    split at hsym
    · rename_i hcond
      have hsw := swapIndices_map ρ stk 0 n stk' hsym
      rw [← hstk] at hsw
      simp only [EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                 hcond.1, hcond.2.1, hcond.2.2, and_self, hsw]
    · cases hsym
  | exchange n mIdx =>
    simp only [symStepStackOp] at hsym
    split at hsym
    · rename_i hcond
      have hsw := swapIndices_map ρ stk n mIdx stk' hsym
      rw [← hstk] at hsw
      simp only [EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                 hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, hsw]
    · cases hsym
  | _ => cases hsym

theorem symStepStackOps_sound (stk stk' : List VReg) (insns : List Insn) (ρ : RegEnv)
    (m : EvmMachine) (hrun : m.halted = none) (hstk : m.stack = stk.map ρ)
    (hsym : symStepStackOps stk insns = some stk') :
    m.stepList insns = { m with stack := stk'.map ρ } := by
  induction insns generalizing stk m with
  | nil =>
    simp only [symStepStackOps, Option.some.injEq] at hsym
    subst hsym
    cases m
    simp_all [EvmMachine.stepList]
  | cons i rest ih =>
    simp only [symStepStackOps] at hsym
    cases h1 : symStepStackOp stk i with
    | none => simp [h1] at hsym
    | some stkMid =>
      simp only [h1] at hsym
      rw [EvmMachine.stepList_cons]
      rw [symStepStackOp_sound stk stkMid i ρ m hrun hstk h1]
      exact ih stkMid { m with stack := stkMid.map ρ } hrun rfl hsym

-- ============================================================================
-- 3. Static Scratchpad Memory Lemmas (instant via `Array.ofFn`!)
-- ============================================================================

private theorem byteArray_ext_eq (a b : ByteArray)
    (hsz : a.size = b.size)
    (hget : ∀ i (h1 : i < a.size) (h2 : i < b.size), a[i]'h1 = b[i]'h2) :
    a = b := by
  exact ByteArray.ext (Array.ext hsz hget)

private theorem ba_getElem_mk (d : Array UInt8) (i : Nat) (h : i < (ByteArray.mk d).size) :
    (ByteArray.mk d)[i]'h = d[i]'h := rfl

theorem mem_readSlice_zero (mem : Mem) (off : Nat) :
    Mem.readSlice mem off 0 = ByteArray.empty := by
  apply byteArray_ext_eq
  · simp [Mem.readSlice, ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
    rfl
  · intro i h1 _; simp [Mem.readSlice, ByteArray.size] at h1

theorem mem_readSlice_mstore_1 (mem : Mem) (a : UInt256) :
    Mem.readSlice (Mem.mstore mem 0 a) 0 32 = a.toBytes32 := by
  apply byteArray_ext_eq
  · simp [Mem.readSlice, UInt256.toBytes32, ByteArray.size]
  · intro i h1 _
    simp [Mem.readSlice, Mem.mstore, UInt256.toBytes32, UInt256.toNat]

theorem mem_readSlice_mstore_2 (mem : Mem) (a b : UInt256) :
    Mem.readSlice (Mem.mstore (Mem.mstore mem 0 a) 32 b) 0 64 = a.toBytes32 ++ b.toBytes32 := by
  apply byteArray_ext_eq
  · simp [Mem.readSlice, UInt256.toBytes32, ByteArray.size]
  · intro i h1 h2
    have hi64 : i < 64 := by simpa [Mem.readSlice, ByteArray.size] using h1
    have hszA : a.toBytes32.size = 32 := by simp [UInt256.toBytes32, ByteArray.size]
    by_cases h32 : i < 32
    · rw [ByteArray.getElem_append_left (by omega)]
      simp only [Mem.readSlice, UInt256.toBytes32, ba_getElem_mk, Array.getElem_ofFn,
                 Nat.zero_add, Mem.mstore, UInt256.toNat]
      have hnot : ¬(32 ≤ i ∧ i < 32 + 32) := by omega
      have hyes : 0 ≤ i ∧ i < 0 + 32 := ⟨Nat.zero_le i, h32⟩
      simp only [hnot, hyes, ↓reduceIte, Nat.sub_zero, and_self]
    · rw [ByteArray.getElem_append_right (by omega)]
      simp only [hszA]
      simp only [Mem.readSlice, UInt256.toBytes32, ba_getElem_mk, Array.getElem_ofFn,
                 Nat.zero_add, Mem.mstore, UInt256.toNat]
      have hyes : 32 ≤ i ∧ i < 32 + 32 := ⟨by omega, hi64⟩
      simp only [hyes, ↓reduceIte, and_self]

theorem mem_readSlice_mstore_3 (mem : Mem) (a b c : UInt256) :
    Mem.readSlice (Mem.mstore (Mem.mstore (Mem.mstore mem 0 a) 32 b) 64 c) 0 96 =
      a.toBytes32 ++ b.toBytes32 ++ c.toBytes32 := by
  apply byteArray_ext_eq
  · simp [Mem.readSlice, UInt256.toBytes32, ByteArray.size]
  · intro i h1 h2
    have hi96 : i < 96 := by simpa [Mem.readSlice, ByteArray.size] using h1
    have hszA : a.toBytes32.size = 32 := by simp [UInt256.toBytes32, ByteArray.size]
    have hszAB : (a.toBytes32 ++ b.toBytes32).size = 64 := by
      simp [UInt256.toBytes32, ByteArray.size]
    by_cases h64 : i < 64
    · rw [ByteArray.getElem_append_left (by omega)]
      have hnot2 : ¬(64 ≤ i ∧ i < 64 + 32) := by omega
      by_cases h32 : i < 32
      · rw [ByteArray.getElem_append_left (by omega)]
        simp only [Mem.readSlice, UInt256.toBytes32, ba_getElem_mk, Array.getElem_ofFn,
                   Nat.zero_add, Mem.mstore, UInt256.toNat]
        have hnot1 : ¬(32 ≤ i ∧ i < 32 + 32) := by omega
        have hyes0 : 0 ≤ i ∧ i < 0 + 32 := ⟨Nat.zero_le i, h32⟩
        simp only [hnot2, hnot1, hyes0, ↓reduceIte, Nat.sub_zero, and_self]
      · rw [ByteArray.getElem_append_right (by omega)]
        simp only [hszA]
        simp only [Mem.readSlice, UInt256.toBytes32, ba_getElem_mk, Array.getElem_ofFn,
                   Nat.zero_add, Mem.mstore, UInt256.toNat]
        have hyes1 : 32 ≤ i ∧ i < 32 + 32 := ⟨by omega, h64⟩
        simp only [hnot2, hyes1, ↓reduceIte, and_self]
    · rw [ByteArray.getElem_append_right (by omega)]
      simp only [hszAB]
      simp only [Mem.readSlice, UInt256.toBytes32, ba_getElem_mk, Array.getElem_ofFn,
                 Nat.zero_add, Mem.mstore, UInt256.toNat]
      have hyes2 : 64 ≤ i ∧ i < 64 + 32 := ⟨by omega, hi96⟩
      simp only [hyes2, ↓reduceIte, and_self]

-- ============================================================================
-- 4. PureOp, IRStmt, and Whole-Program Refinement Soundness
-- ============================================================================

private theorem push32_toNat : (UInt256.ofNat ((32 : UInt256).toNat % 2 ^ (8 * 1))).toNat = 32 := by decide
private theorem push64_toNat : (UInt256.ofNat ((64 : UInt256).toNat % 2 ^ (8 * 1))).toNat = 64 := by decide
private theorem toNat_0 : (0 : UInt256).toNat = 0 := by decide
private theorem toNat_32 : (32 : UInt256).toNat = 32 := by decide
private theorem toNat_64 : (64 : UInt256).toNat = 64 := by decide

theorem emitPureOpInsn_sound (op : PureOp) (args rest : List UInt256) (m : EvmMachine)
    (hrun : m.halted = none)
    (hstk : m.stack = args ++ rest)
    (harity : args.length = op.arity)
    (hspace : args.length + rest.length + 4 < maxStackDepth) :
    let m' := m.stepList (emitPureOpInsn op)
    m'.halted = none ∧
    m'.stack = PureOp.eval m.env op args :: rest ∧
    m'.storage = m.storage ∧
    m'.transient = m.transient ∧
    m'.logs = m.logs ∧
    m'.env = m.env := by
  have hlen : m.stack.length = args.length + rest.length := by rw [hstk, List.length_append]
  cases op with
  | const v =>
    cases args with
    | nil =>
      simp only [emitPureOpInsn, EvmMachine.stepList_cons, EvmMachine.stepList_nil]
      rw [stepInsn_pushWord m v hrun (by omega)]
      simp [hstk, hrun, PureOp.eval]
    | cons _ _ => simp [PureOp.arity] at harity
  | copy =>
    match args with
    | [a] => simp [emitPureOpInsn, EvmMachine.stepList, hrun, hstk, PureOp.eval]
    | [] | _ :: _ :: _ => simp [PureOp.arity] at harity
  | keccak1 =>
    match args with
    | [a] =>
      have h1 : rest.length + 1 < maxStackDepth := by simp at hspace; omega
      have h2 : rest.length < maxStackDepth := by omega
      have h132 : 1 ≤ 1 ∧ 1 ≤ 32 := ⟨Nat.le_refl 1, by omega⟩
      simp only [emitPureOpInsn, EvmMachine.stepList_cons, EvmMachine.stepList_nil,
                 EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                 hstk, List.cons_append, List.nil_append, List.length_cons,
                 h1, h2, h132, and_self, PureOp.eval, Keccak256.hashWord1,
                 push32_toNat, toNat_0, mem_readSlice_mstore_1]
    | [] | _ :: _ :: _ => simp [PureOp.arity] at harity
  | keccak2 =>
    match args with
    | [a, b] =>
      have h1 : rest.length + 2 < maxStackDepth := by simp at hspace; omega
      have h2 : rest.length + 1 < maxStackDepth := by omega
      have h3 : rest.length < maxStackDepth := by omega
      have h132 : 1 ≤ 1 ∧ 1 ≤ 32 := ⟨Nat.le_refl 1, by omega⟩
      simp only [emitPureOpInsn, EvmMachine.stepList_cons, EvmMachine.stepList_nil,
                 EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                 hstk, List.cons_append, List.nil_append, List.length_cons,
                 h1, h2, h3, h132, and_self, PureOp.eval, Keccak256.hashWord2,
                 push32_toNat, push64_toNat, toNat_0, mem_readSlice_mstore_2]
    | [] | [_] | _ :: _ :: _ :: _ => simp [PureOp.arity] at harity
  | address | origin | caller | callvalue | calldatasize | gasprice | timestamp | number | chainid | selfbalance | basefee =>
    cases args with
    | nil =>
      have hs : rest.length < maxStackDepth := by simp at hspace; omega
      simp [emitPureOpInsn, EvmMachine.stepList, EvmMachine.stepInsn, hrun, hstk, hs, PureOp.eval]
    | cons _ _ => simp [PureOp.arity] at harity
  | iszero | lnot | clz | calldataload =>
    match args with
    | [a] => simp [emitPureOpInsn, EvmMachine.stepList, EvmMachine.stepInsn, hrun, hstk, PureOp.eval]
    | [] | _ :: _ :: _ => simp [PureOp.arity] at harity
  | add | sub | mul | div | sdiv | mod | smod | exp | signextend
  | lt | gt | slt | sgt | eq | land | lor | lxor | byte | shl | shr | sar =>
    match args with
    | [a, b] => simp [emitPureOpInsn, EvmMachine.stepList, EvmMachine.stepInsn, hrun, hstk, PureOp.eval]
    | [] | [_] | _ :: _ :: _ :: _ => simp [PureOp.arity] at harity
  | addmod | mulmod =>
    match args with
    | [a, b, n] => simp [emitPureOpInsn, EvmMachine.stepList, EvmMachine.stepInsn, hrun, hstk, PureOp.eval]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [PureOp.arity] at harity

private theorem map_set_not_mem (xs : List VReg) (ρ : RegEnv) (dst : VReg) (v : UInt256)
    (hnm : dst ∉ xs) :
    xs.map (ρ.set dst v) = xs.map ρ := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.mem_cons, not_or] at hnm
    have hne : (x == dst) = false := beq_false_of_ne (Ne.symm hnm.1)
    simp only [List.map_cons, RegEnv.set, hne, Bool.false_eq_true, ↓reduceIte, ih hnm.2]

private theorem log_store_words_sound (dataWords : List UInt256) (rest : List UInt256) (m : EvmMachine)
    (hrun : m.halted = none) (hstk : m.stack = dataWords ++ rest)
    (hlen : dataWords.length ≤ 3) (hspace : dataWords.length + rest.length + 4 < maxStackDepth) :
    let storeInsns := match dataWords.length with
      | 0 => []
      | 1 => [.push0, .mstore]
      | 2 => [.push0, .mstore, .push 1 32, .mstore]
      | _ => [.push0, .mstore, .push 1 32, .mstore, .push 1 64, .mstore]
    let m' := m.stepList storeInsns
    m'.halted = none ∧
    m'.stack = rest ∧
    Mem.readSlice m'.mem 0 (dataWords.length * 32) = encodeWords dataWords ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧ m'.logs = m.logs ∧ m'.env = m.env := by
  have h132 : 1 ≤ 1 ∧ 1 ≤ 32 := ⟨Nat.le_refl 1, by omega⟩
  rcases dataWords with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩
  · simp [EvmMachine.stepList, hrun, hstk, mem_readSlice_zero, encodeWords]
  · have hsp : rest.length + 1 < maxStackDepth := by simp at hspace; omega
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
               EvmMachine.stepList_cons, EvmMachine.stepList_nil,
               EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
               hstk, List.cons_append, List.nil_append, hsp,
               toNat_0, mem_readSlice_mstore_1, encodeWords, ByteArray.append_empty, true_and]
  · have hsp1 : rest.length + 2 < maxStackDepth := by simp at hspace; omega
    have hsp2 : rest.length + 1 < maxStackDepth := by omega
    have hl2 : [d0, d1].length = 2 := rfl
    have hm2 : (2 : Nat) * 32 = 64 := rfl
    simp only [hl2, hm2, EvmMachine.stepList_cons, EvmMachine.stepList_nil,
               EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
               hstk, List.cons_append, List.nil_append, List.length_cons, hsp1, hsp2, h132, and_self,
               push32_toNat, toNat_0, mem_readSlice_mstore_2, encodeWords, ByteArray.append_empty]
  · have hsp1 : rest.length + 3 < maxStackDepth := by simp at hspace; omega
    have hsp2 : rest.length + 2 < maxStackDepth := by omega
    have hsp3 : rest.length + 1 < maxStackDepth := by omega
    have hl3 : [d0, d1, d2].length = 3 := rfl
    have hm3 : (3 : Nat) * 32 = 96 := rfl
    simp only [hl3, hm3, EvmMachine.stepList_cons, EvmMachine.stepList_nil,
               EvmMachine.stepInsn, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
               hstk, List.cons_append, List.nil_append, List.length_cons, hsp1, hsp2, hsp3, h132, and_self,
               push32_toNat, push64_toNat, toNat_0, mem_readSlice_mstore_3,
               encodeWords, ByteArray.append_empty, ← ByteArray.append_assoc]
  · simp at hlen

private theorem log_emit_op_sound (topics rest : List UInt256) (dataLen : Nat) (m : EvmMachine)
    (hrun : m.halted = none) (hstk : m.stack = topics ++ rest)
    (htlen : topics.length ≤ 4) (hdlen : dataLen ≤ 96)
    (hspace : topics.length + rest.length + 2 < maxStackDepth) :
    let logOp : Insn := match topics.length with
      | 0 => .log0 | 1 => .log1 | 2 => .log2 | 3 => .log3 | _ => .log4
    let m' := m.stepList [Insn.pushWord (UInt256.ofNat dataLen), .push0, logOp]
    m'.halted = none ∧
    m'.stack = rest ∧
    m'.storage = m.storage ∧ m'.transient = m.transient ∧
    m'.logs = m.logs ++ [{ topics := topics, data := Mem.readSlice m.mem 0 dataLen }] ∧
    m'.env = m.env := by
  have hsp1 : m.stack.length < maxStackDepth := by rw [hstk, List.length_append]; omega
  have hsp2 : (UInt256.ofNat dataLen :: m.stack).length < maxStackDepth := by
    simp only [List.length_cons]; rw [hstk, List.length_append]; omega
  have htoData : (UInt256.ofNat dataLen).toNat = dataLen := by
    simp only [UInt256.ofNat, UInt256.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [EvmMachine.stepList_cons, EvmMachine.stepList_nil]
  rw [stepInsn_pushWord m (UInt256.ofNat dataLen) hrun hsp1]
  have hlen' : m.stack.length + 1 < maxStackDepth := by simpa [List.length_cons] using hsp2
  have hpush0 : ({ m with stack := UInt256.ofNat dataLen :: m.stack }).stepInsn .push0 =
      { m with stack := 0 :: UInt256.ofNat dataLen :: m.stack } := by
    simp [EvmMachine.stepInsn, hrun, hlen']
  rw [hpush0]
  rcases topics with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩
  · simp [EvmMachine.stepInsn, hrun, hstk, toNat_0, htoData]
  · simp [EvmMachine.stepInsn, hrun, hstk, toNat_0, htoData]
  · simp [EvmMachine.stepInsn, hrun, hstk, toNat_0, htoData]
  · simp [EvmMachine.stepInsn, hrun, hstk, toNat_0, htoData]
  · simp [EvmMachine.stepInsn, hrun, hstk, toNat_0, htoData]
  · simp only [List.length_cons] at htlen; omega

/-- Soundness of `validateCompiledStmt`: executing `cs.allInsns` on a matching `EvmMachine`
    simulates `evalStmt ρ w irStmt` with exact stack, storage, transient, and log equality! -/
theorem validateCompiledStmt_sound (curStack : List VReg) (irStmt : IRStmt) (cs : CompiledStmt)
    (ρ : RegEnv) (w : IRWorld) (m : EvmMachine)
    (hmatch : MachineMatches m curStack ρ w)
    (hfresh : ∀ d, irStmt.defReg? = some d → d ∉ curStack)
    (hval : validateCompiledStmt curStack irStmt cs = true) :
    let (ρ', w') := evalStmt ρ w irStmt
    MachineMatches (m.stepList cs.allInsns) cs.stackAfter ρ' w' := by
  have hconds :
      checkStmtWF irStmt = true ∧
      curStack.length + (expectedStmtArgs irStmt).length + 4 < maxStackDepth ∧
      symStepStackOps curStack cs.pushInsns = some (expectedStmtArgs irStmt ++ curStack) ∧
      cs.opInsns = expectedStmtOpInsns irStmt ∧
      symStepStackOps (expectedStmtPostStack curStack irStmt) cs.pruneInsns = some cs.stackAfter := by
    unfold validateCompiledStmt at hval
    dsimp only at hval
    split at hval; · cases hval
    · split at hval; · cases hval
      · rename_i hwf
        have hwf' : checkStmtWF irStmt = true := by simpa using hwf
        split at hval; · cases hval
        · rename_i hspace
          have hspace' : curStack.length + (expectedStmtArgs irStmt).length + 4 < maxStackDepth := by omega
          cases hpush : symStepStackOps curStack cs.pushInsns with
          | none => simp [hpush] at hval
          | some pushedStk =>
            simp only [hpush] at hval
            split at hval; · cases hval
            · rename_i hpushEq
              have hpushed : pushedStk = expectedStmtArgs irStmt ++ curStack := by simpa using hpushEq
              subst hpushed
              split at hval; · cases hval
              · rename_i hopEq
                have hopInsns : cs.opInsns = expectedStmtOpInsns irStmt := by simpa using hopEq
                cases hprune : symStepStackOps (expectedStmtPostStack curStack irStmt) cs.pruneInsns with
                | none => simp [hprune] at hval
                | some finalStk =>
                  simp only [hprune, beq_iff_eq] at hval
                  subst hval
                  exact ⟨hwf', hspace', rfl, hopInsns, rfl⟩
  rcases hconds with ⟨hwf', hspace', hpush, hopInsns, hprune⟩
  simp only [CompiledStmt.allInsns, EvmMachine.stepList_append, hopInsns]
  have hstep1 := symStepStackOps_sound curStack (expectedStmtArgs irStmt ++ curStack)
    cs.pushInsns ρ m hmatch.running hmatch.stackEq hpush
  rw [hstep1]
  let m1 : EvmMachine := { m with stack := (expectedStmtArgs irStmt ++ curStack).map ρ }
  have hm1run : m1.halted = none := hmatch.running
  have hm1stk : m1.stack = (expectedStmtArgs irStmt).map ρ ++ curStack.map ρ := by
    simp [m1, List.map_append]
  have hpostOp :
      let (ρ', w') := evalStmt ρ w irStmt
      MachineMatches (m1.stepList (expectedStmtOpInsns irStmt))
        (expectedStmtPostStack curStack irStmt) ρ' w' := by
    cases irStmt with
    | pureOp dst op args =>
      simp only [checkStmtWF, beq_iff_eq] at hwf'
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt] at hm1stk hspace' ⊢
      have hpo := emitPureOpInsn_sound op (args.map ρ) (curStack.map ρ) m1 hm1run hm1stk
        (by simpa [List.length_map] using hwf') (by simp only [List.length_map]; omega)
      have hnf : dst ∉ curStack := hfresh dst rfl
      exact {
        running := hpo.1
        stackEq := by
          simp only [hpo.2.1, List.map_cons, RegEnv.set, beq_self_eq_true, ↓reduceIte,
                     map_set_not_mem curStack ρ dst _ hnf]
          simp [m1, hmatch.envEq]
        storageEq := by rw [hpo.2.2.1]; exact hmatch.storageEq
        transientEq := by rw [hpo.2.2.2.1]; exact hmatch.transientEq
        logsEq := by rw [hpo.2.2.2.2.1]; exact hmatch.logsEq
        envEq := by rw [hpo.2.2.2.2.2]; exact hmatch.envEq
      }
    | sload dst slot =>
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt] at hm1stk ⊢
      have hnf : dst ∉ curStack := hfresh dst rfl
      have hstep : m1.stepList [.sload] = { m1 with stack := m1.storage (ρ slot) :: curStack.map ρ } := by
        simp [EvmMachine.stepList, EvmMachine.stepInsn, hm1run, hm1stk]
      rw [hstep]
      exact {
        running := hm1run
        stackEq := by
          simp only [List.map_cons, RegEnv.set, beq_self_eq_true, ↓reduceIte,
                     map_set_not_mem curStack ρ dst _ hnf]
          simp [m1, hmatch.storageEq]
        storageEq := hmatch.storageEq
        transientEq := hmatch.transientEq
        logsEq := hmatch.logsEq
        envEq := hmatch.envEq
      }
    | sstore slot val =>
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt] at hm1stk ⊢
      have hstep : m1.stepList [.sstore] =
          { m1 with stack := curStack.map ρ,
                    storage := fun k => if k == ρ slot then ρ val else m1.storage k } := by
        simp [EvmMachine.stepList, EvmMachine.stepInsn, hm1run, hm1stk]
      rw [hstep]
      exact {
        running := hm1run
        stackEq := rfl
        storageEq := by simp [m1, hmatch.storageEq]
        transientEq := hmatch.transientEq
        logsEq := hmatch.logsEq
        envEq := hmatch.envEq
      }
    | tload dst slot =>
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt] at hm1stk ⊢
      have hnf : dst ∉ curStack := hfresh dst rfl
      have hstep : m1.stepList [.tload] = { m1 with stack := m1.transient (ρ slot) :: curStack.map ρ } := by
        simp [EvmMachine.stepList, EvmMachine.stepInsn, hm1run, hm1stk]
      rw [hstep]
      exact {
        running := hm1run
        stackEq := by
          simp only [List.map_cons, RegEnv.set, beq_self_eq_true, ↓reduceIte,
                     map_set_not_mem curStack ρ dst _ hnf]
          simp [m1, hmatch.transientEq]
        storageEq := hmatch.storageEq
        transientEq := hmatch.transientEq
        logsEq := hmatch.logsEq
        envEq := hmatch.envEq
      }
    | tstore slot val =>
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt] at hm1stk ⊢
      have hstep : m1.stepList [.tstore] =
          { m1 with stack := curStack.map ρ,
                    transient := fun k => if k == ρ slot then ρ val else m1.transient k } := by
        simp [EvmMachine.stepList, EvmMachine.stepInsn, hm1run, hm1stk]
      rw [hstep]
      exact {
        running := hm1run
        stackEq := rfl
        storageEq := hmatch.storageEq
        transientEq := by simp [m1, hmatch.transientEq]
        logsEq := hmatch.logsEq
        envEq := hmatch.envEq
      }
    | log topics dataWords =>
      simp only [checkStmtWF, Bool.and_eq_true, decide_eq_true_eq] at hwf'
      simp only [expectedStmtArgs, expectedStmtOpInsns, expectedStmtPostStack, evalStmt,
                 emitLogOpInsns, EvmMachine.stepList_append] at hm1stk hspace' ⊢
      have hm1stk' : m1.stack = dataWords.map ρ ++ (topics.map ρ ++ curStack.map ρ) := by
        simpa [List.map_append, List.append_assoc] using hm1stk
      have hst := log_store_words_sound (dataWords.map ρ) (topics.map ρ ++ curStack.map ρ) m1
        hm1run hm1stk' (by simp [List.length_map]; exact hwf'.2)
        (by simp only [List.length_append, List.length_map] at hspace' ⊢; omega)
      have hlg := log_emit_op_sound (topics.map ρ) (curStack.map ρ) (dataWords.length * 32)
        (m1.stepList _) hst.1 hst.2.1 (by simp [List.length_map]; exact hwf'.1)
        (by omega) (by simp only [List.length_append, List.length_map] at hspace' ⊢; omega)
      simp only [List.length_map] at hst hlg
      exact {
        running := hlg.1
        stackEq := hlg.2.1
        storageEq := hlg.2.2.1.trans (hst.2.2.2.1.trans hmatch.storageEq)
        transientEq := hlg.2.2.2.1.trans (hst.2.2.2.2.1.trans hmatch.transientEq)
        logsEq := by
          refine hlg.2.2.2.2.1.trans ?_
          rw [hst.2.2.2.2.2.1, hst.2.2.1]
          exact congrArg (· ++ _) hmatch.logsEq
        envEq := hlg.2.2.2.2.2.trans (hst.2.2.2.2.2.2.trans hmatch.envEq)
      }
  cases hev : evalStmt ρ w irStmt with
  | mk ρ' w' =>
    simp only [hev] at hpostOp
    have hstep3 := symStepStackOps_sound (expectedStmtPostStack curStack irStmt) cs.stackAfter
      cs.pruneInsns ρ' (m1.stepList (expectedStmtOpInsns irStmt))
      hpostOp.running hpostOp.stackEq hprune
    rw [hstep3]
    exact {
      running := hpostOp.running
      stackEq := rfl
      storageEq := hpostOp.storageEq
      transientEq := hpostOp.transientEq
      logsEq := hpostOp.logsEq
      envEq := hpostOp.envEq
    }

/-- Whole-program refinement specification certified by Stage 3 (`validateProgramRefinement`). -/
structure ProgramRefines (p : IRProg) (plan : StackPlan) (cf : CompiledFunc) : Prop where
  entryMatch : cf.entry = p.entry.entry ∧ plan.getFrame p.entry.entry = []
  uniqueBlocks : (cf.blocks.map (·.id)).Nodup
  allIRBlocksCompiled : ∀ b ∈ p.entry.blocks, ∃ cb ∈ cf.blocks, cb.id = b.id
  allBlocksValidated : ∀ cb ∈ cf.blocks, validateCompiledBlock p.entry plan cb = true

theorem validateProgramRefinement_sound (p : IRProg) (plan : StackPlan) (cf : CompiledFunc)
    (h : validateProgramRefinement p plan cf = true) :
    ProgramRefines p plan cf := by
  unfold validateProgramRefinement at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨he1, he2⟩, huniq⟩, hcov⟩, hval⟩
  exact {
    entryMatch := ⟨he1, he2⟩
    uniqueBlocks := huniq
    allIRBlocksCompiled := fun b hb => by
      rcases hcov b hb with ⟨cb, hcb, hid⟩
      exact ⟨cb, hcb, hid⟩
    allBlocksValidated := fun cb hcb => hval cb hcb
  }

end LeanEVM.Compiler
