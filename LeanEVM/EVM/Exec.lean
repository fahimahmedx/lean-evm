/-
  LeanEVM.EVM.Exec — Program-counter-level execution semantics of raw EVM bytecode.

  `Semantics.lean` gives the meaning of one non-control instruction on an `EvmMachine`.
  This file closes the loop to *bytes*: it fetches instructions out of a raw `ByteArray`
  with `decodeAt`, tracks the program counter, and gives `JUMP` / `JUMPI` their real
  semantics, including the consensus `JUMPDEST` validity analysis.

  Modeling notes (what the model does NOT cover):
  - Gas is not modeled. Every theorem stated against `run` is a partial-correctness
    statement: it describes the execution provided it does not run out of gas.
  - Opcodes outside the supported set (anything `decodeAt` rejects, and the instructions
    `stepInsn` does not implement) halt exceptionally. This is conservative: a refinement
    theorem that ends in a normal halt proves none of them were executed.
-/
import LeanEVM.EVM.Semantics
import LeanEVM.EVM.Bytecode

namespace LeanEVM.EVM

-- ============================================================================
-- 1. Consensus JUMPDEST analysis
-- ============================================================================

/-- Linear sweep over the code bytes, skipping only `PUSH1..PUSH32` immediates, collecting
    every position that holds `JUMPDEST` (`0x5b`) at an instruction boundary. `pc` is the
    position of the head byte; `skip` is how many immediate bytes remain to be skipped.

    This is the Yellow Paper analysis. EIP-8024 deliberately leaves it unchanged: the
    immediate byte of `DUPN` / `SWAPN` / `EXCHANGE` is swept as if it were an opcode, which
    is why that byte may never be `0x5b` or a `PUSH`. -/
def jumpDestsFrom : List UInt8 → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, pc, skip + 1 => jumpDestsFrom rest (pc + 1) skip
  | b :: rest, pc, 0 =>
    if b.toNat = 0x5b then pc :: jumpDestsFrom rest (pc + 1) 0
    else if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then jumpDestsFrom rest (pc + 1) (b.toNat - 0x5f)
    else jumpDestsFrom rest (pc + 1) 0

/-- All valid jump destinations of `code`. -/
def jumpDests (code : ByteArray) : List Nat :=
  jumpDestsFrom code.data.toList 0 0

/-- `pc` is a valid target for `JUMP` / `JUMPI` in `code`. -/
def isJumpDest (code : ByteArray) (pc : Nat) : Bool :=
  (jumpDests code).contains pc

-- ============================================================================
-- 2. Bytecode machine
-- ============================================================================

/-- Machine state plus program counter. -/
structure ExecState where
  m : EvmMachine
  pc : Nat := 0

/-- Instructions whose meaning does not depend on the program counter or the code. -/
def Insn.isStraight : Insn → Bool
  | .jump | .jumpi | .pc => false
  | _ => true

/-- One step of bytecode execution. -/
def step (code : ByteArray) (s : ExecState) : ExecState :=
  if s.m.halted.isSome then s
  else
    match decodeAt code s.pc with
    | none =>
      -- Running off the end of the code is `STOP`; anything else undecodable is exceptional.
      if s.pc ≥ code.size then
        { s with m := { s.m with halted := some (.returned ByteArray.empty) } }
      else { s with m := s.m.fail }
    | some (insn, next) =>
      match insn with
      | .jump =>
        match s.m.stack with
        | t :: rest =>
          if isJumpDest code t.toNat then { m := { s.m with stack := rest }, pc := t.toNat }
          else { s with m := s.m.fail }
        | _ => { s with m := s.m.fail }
      | .jumpi =>
        match s.m.stack with
        | t :: c :: rest =>
          if c != 0 then
            if isJumpDest code t.toNat then { m := { s.m with stack := rest }, pc := t.toNat }
            else { s with m := s.m.fail }
          else { m := { s.m with stack := rest }, pc := next }
        | _ => { s with m := s.m.fail }
      | .pc =>
        if s.m.stack.length < maxStackDepth then
          { m := { s.m with stack := UInt256.ofNat s.pc :: s.m.stack }, pc := next }
        else { s with m := s.m.fail }
      | i => { m := s.m.stepInsn i, pc := next }

/-- Run `n` steps. Halted states are fixed points, so this is also "run until halt, or `n`". -/
def run (code : ByteArray) (s : ExecState) : Nat → ExecState
  | 0 => s
  | n + 1 => run code (step code s) n

-- ============================================================================
-- 3. Basic facts
-- ============================================================================

theorem EvmMachine.stepInsn_of_halted (m : EvmMachine) (i : Insn) (h : m.halted.isSome = true) :
    m.stepInsn i = m := by
  unfold EvmMachine.stepInsn
  simp only [h, ↓reduceIte]

theorem EvmMachine.stepList_of_halted (m : EvmMachine) (insns : List Insn)
    (h : m.halted.isSome = true) : m.stepList insns = m := by
  induction insns with
  | nil => rfl
  | cons i rest ih => rw [EvmMachine.stepList_cons, EvmMachine.stepInsn_of_halted m i h, ih]

theorem EvmMachine.stepInsn_jumpdest (m : EvmMachine) (h : m.halted = none) :
    m.stepInsn .jumpdest = m := by
  simp [EvmMachine.stepInsn, h]

/-- If a straight-line run ends un-halted, it started un-halted. -/
theorem EvmMachine.running_of_stepList (m : EvmMachine) (insns : List Insn)
    (h : (m.stepList insns).halted = none) : m.halted = none := by
  cases hm : m.halted with
  | none => rfl
  | some x =>
    rw [EvmMachine.stepList_of_halted m insns (by simp [hm]), hm] at h
    cases h

theorem step_of_halted (code : ByteArray) (s : ExecState) (h : s.m.halted.isSome = true) :
    step code s = s := by
  unfold step
  simp only [h, ↓reduceIte]

theorem run_of_halted (code : ByteArray) (s : ExecState) (n : Nat) (h : s.m.halted.isSome = true) :
    run code s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, step_of_halted code s h, ih]

theorem run_add (code : ByteArray) (s : ExecState) (a b : Nat) :
    run code s (a + b) = run code (run code s a) b := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, run, run, ih]

/-- Execution is deterministic and halting is final: any two step counts at which the
    machine has halted see the same state. -/
theorem run_halted_unique (code : ByteArray) (s : ExecState) (n n' : Nat)
    (h : (run code s n).m.halted.isSome = true) (h' : (run code s n').m.halted.isSome = true) :
    run code s n = run code s n' := by
  rcases Nat.le_total n n' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, run_of_halted code _ d h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, run_of_halted code _ d h']

/-- A straight instruction executes exactly as `stepInsn` and falls through. -/
theorem step_straight (code : ByteArray) (s : ExecState) (i : Insn) (next : Nat)
    (hrun : s.m.halted = none) (hdec : decodeAt code s.pc = some (i, next))
    (hs : i.isStraight = true) :
    step code s = { m := s.m.stepInsn i, pc := next } := by
  unfold step
  simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdec]
  cases i <;> first | rfl | (simp [Insn.isStraight] at hs)

theorem step_jump (code : ByteArray) (s : ExecState) (next : Nat) (t : UInt256)
    (rest : List UInt256) (hrun : s.m.halted = none)
    (hdec : decodeAt code s.pc = some (.jump, next))
    (hstk : s.m.stack = t :: rest) (hjd : isJumpDest code t.toNat = true) :
    step code s = { m := { s.m with stack := rest }, pc := t.toNat } := by
  unfold step
  simp [hrun, hdec, hstk, hjd]

theorem step_jumpi_taken (code : ByteArray) (s : ExecState) (next : Nat) (t c : UInt256)
    (rest : List UInt256) (hrun : s.m.halted = none)
    (hdec : decodeAt code s.pc = some (.jumpi, next))
    (hstk : s.m.stack = t :: c :: rest) (hc : (c != 0) = true)
    (hjd : isJumpDest code t.toNat = true) :
    step code s = { m := { s.m with stack := rest }, pc := t.toNat } := by
  unfold step
  simp [hrun, hdec, hstk, hjd, hc]

theorem step_jumpi_fall (code : ByteArray) (s : ExecState) (next : Nat) (t c : UInt256)
    (rest : List UInt256) (hrun : s.m.halted = none)
    (hdec : decodeAt code s.pc = some (.jumpi, next))
    (hstk : s.m.stack = t :: c :: rest) (hc : (c != 0) = false) :
    step code s = { m := { s.m with stack := rest }, pc := next } := by
  unfold step
  simp [hrun, hdec, hstk, hc]

-- ============================================================================
-- 4. Matching a known instruction sequence against raw bytes
-- ============================================================================

/-- Decode `bytes` front to back and check it starts with exactly `insns`.
    Returns the number of bytes they occupy. -/
def matchBytes : List UInt8 → List Insn → Option Nat
  | _, [] => some 0
  | bs, i :: rest =>
    match decodeBytes bs with
    | some (i', len) =>
      if i' = i then (matchBytes (bs.drop len) rest).map (len + ·) else none
    | none => none

/-- Decode `code` sequentially from `pc` and check it yields exactly `insns`.
    Returns the PC just past the sequence. -/
def matchCode (code : ByteArray) (pc : Nat) (insns : List Insn) : Option Nat :=
  (matchBytes (code.data.toList.drop pc) insns).map (pc + ·)

theorem matchCode_nil (code : ByteArray) (pc : Nat) : matchCode code pc [] = some pc := by
  simp [matchCode, matchBytes]

theorem matchCode_cons (code : ByteArray) (pc endPc : Nat) (i : Insn) (rest : List Insn)
    (h : matchCode code pc (i :: rest) = some endPc) :
    ∃ next, decodeAt code pc = some (i, next) ∧ matchCode code next rest = some endPc := by
  simp only [matchCode, matchBytes] at h
  cases hd : decodeBytes (code.data.toList.drop pc) with
  | none => simp [hd] at h
  | some x =>
    obtain ⟨i', len⟩ := x
    simp only [hd] at h
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte, Option.map_map, List.drop_drop] at h
      refine ⟨pc + len, by simp [decodeAt, hd], ?_⟩
      simp only [matchCode]
      rw [← h]
      cases matchBytes (code.data.toList.drop (pc + len)) rest with
      | none => rfl
      | some k => simp [Nat.add_assoc]
    · simp [hi] at h

theorem matchCode_cons_intro (code : ByteArray) (pc next endPc : Nat) (i : Insn)
    (rest : List Insn) (hd : decodeAt code pc = some (i, next))
    (hr : matchCode code next rest = some endPc) :
    matchCode code pc (i :: rest) = some endPc := by
  simp only [decodeAt] at hd
  cases hb : decodeBytes (code.data.toList.drop pc) with
  | none => simp [hb] at hd
  | some x =>
    obtain ⟨i', len⟩ := x
    simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [matchCode] at hr
    simp only [matchCode, matchBytes, hb, ↓reduceIte, Option.map_map, List.drop_drop]
    rw [← hr]
    cases matchBytes (code.data.toList.drop (pc + len)) rest with
    | none => rfl
    | some k => simp [Nat.add_assoc]

theorem matchCode_append (code : ByteArray) :
    ∀ (xs ys : List Insn) (pc endPc : Nat),
      matchCode code pc (xs ++ ys) = some endPc →
      ∃ mid, matchCode code pc xs = some mid ∧ matchCode code mid ys = some endPc
  | [], _, pc, _, h => ⟨pc, matchCode_nil code pc, h⟩
  | x :: xs, ys, pc, endPc, h => by
    obtain ⟨next, hd, hrest⟩ := matchCode_cons code pc endPc x (xs ++ ys) h
    obtain ⟨mid, h1, h2⟩ := matchCode_append code xs ys next endPc hrest
    exact ⟨mid, matchCode_cons_intro code pc next mid x xs hd h1, h2⟩

/-- Running a straight-line sequence laid out at `pc` is `stepList`, and lands just past it. -/
theorem run_straight (code : ByteArray) :
    ∀ (insns : List Insn) (pc endPc : Nat) (m : EvmMachine),
      matchCode code pc insns = some endPc →
      (∀ i ∈ insns, i.isStraight = true) →
      (m.stepList insns).halted = none →
      run code { m := m, pc := pc } insns.length = { m := m.stepList insns, pc := endPc }
  | [], pc, endPc, m, hmc, _, _ => by
    rw [matchCode_nil, Option.some.injEq] at hmc
    subst hmc
    rfl
  | i :: rest, pc, endPc, m, hmc, hs, hh => by
    obtain ⟨next, hd, hrest⟩ := matchCode_cons code pc endPc i rest hmc
    rw [EvmMachine.stepList_cons] at hh
    have hm1 : (m.stepInsn i).halted = none := EvmMachine.running_of_stepList _ rest hh
    have hm0 : m.halted = none := by
      cases hm : m.halted with
      | none => rfl
      | some x =>
        rw [EvmMachine.stepInsn_of_halted m i (by simp [hm]), hm] at hm1
        cases hm1
    have hstep : step code { m := m, pc := pc } = { m := m.stepInsn i, pc := next } :=
      step_straight code { m := m, pc := pc } i next hm0 hd (hs i (List.mem_cons_self ..))
    show run code (step code { m := m, pc := pc }) rest.length = _
    rw [hstep, EvmMachine.stepList_cons]
    exact run_straight code rest next endPc (m.stepInsn i) hrest
      (fun j hj => hs j (List.mem_cons_of_mem _ hj)) hh

/-- Machine component of a straight-line run, with no assumption that it stays un-halted. -/
theorem run_straight_m (code : ByteArray) :
    ∀ (insns : List Insn) (pc endPc : Nat) (m : EvmMachine),
      matchCode code pc insns = some endPc →
      (∀ i ∈ insns, i.isStraight = true) →
      (run code { m := m, pc := pc } insns.length).m = m.stepList insns
  | [], _, _, _, _, _ => rfl
  | i :: rest, pc, endPc, m, hmc, hs => by
    obtain ⟨next, hd, hrest⟩ := matchCode_cons code pc endPc i rest hmc
    cases hm : m.halted with
    | some x =>
      have hh : m.halted.isSome = true := by simp [hm]
      rw [run_of_halted code _ _ hh, EvmMachine.stepList_of_halted m _ hh]
    | none =>
      have hstep : step code { m := m, pc := pc } = { m := m.stepInsn i, pc := next } :=
        step_straight code { m := m, pc := pc } i next hm hd (hs i (List.mem_cons_self ..))
      show (run code (step code { m := m, pc := pc }) rest.length).m = _
      rw [hstep, EvmMachine.stepList_cons]
      exact run_straight_m code rest next endPc (m.stepInsn i) hrest
        (fun j hj => hs j (List.mem_cons_of_mem _ hj))

end LeanEVM.EVM
