/-
  LeanEVM.EVM.Semantics — Formal small-step operational semantics of Base Denim EVM.

  Used by `RefinementProofs.lean` to prove that the certified code generator + stackifier
  preserves exact `EvmIR` semantics under Base Denim EVM execution (including EIP-7939 `CLZ`
  and EIP-8024 `DUPN`/`SWAPN`/`EXCHANGE`).
-/
import LeanEVM.Types
import LeanEVM.Keccak256
import LeanEVM.EVM.ISA

namespace LeanEVM.EVM

/-- Linear byte-addressed EVM memory model (functional map, 0-initialized). -/
abbrev Mem := Nat → UInt8

namespace Mem

def empty : Mem := fun _ => 0

def readByte (m : Mem) (addr : Nat) : UInt8 := m addr

def writeByte (m : Mem) (addr : Nat) (b : UInt8) : Mem :=
  fun k => if k == addr then b else m k

/-- Read `len` bytes from memory starting at `off`. -/
def readSlice (m : Mem) (off len : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin len) => m (off + i.val))

/-- Read a 32-byte big-endian word from memory at `off`. -/
def mload (m : Mem) (off : Nat) : UInt256 :=
  UInt256.ofBytesBE (readSlice m off 32)

/-- Write a 32-byte big-endian word `w` into memory at `off..off+31`. -/
def mstore (m : Mem) (off : Nat) (w : UInt256) : Mem :=
  fun k =>
    if off ≤ k ∧ k < off + 32 then
      let idx := k - off
      let shift := (31 - idx) * 8
      ((w.toNat >>> shift) &&& 0xff).toUInt8
    else
      m k

/-- Copy `len` bytes from `src` to `dst` (EIP-5656 `MCOPY`, overlap-safe snapshot semantics). -/
def mcopy (m : Mem) (dst src len : Nat) : Mem :=
  fun k =>
    if dst ≤ k ∧ k < dst + len then
      m (src + (k - dst))
    else
      m k

end Mem

/-- Halt outcome of an EVM execution. -/
inductive EvmHalt where
  | returned (data : ByteArray)
  | reverted (data : ByteArray)
  | exceptional

/-- Formal Base Denim EVM machine state for straight-line & block-level semantics. -/
structure EvmMachine where
  stack : List UInt256 := []
  mem : Mem := Mem.empty
  storage : UInt256 → UInt256 := fun _ => 0
  transient : UInt256 → UInt256 := fun _ => 0
  logs : List EvmLog := []
  env : EvmEnv := {}
  halted : Option EvmHalt := none

namespace EvmMachine

def fail (m : EvmMachine) : EvmMachine :=
  { m with halted := some .exceptional }

/-- Swap element at 0-based index `i` with element at 0-based index `j` (`i < j`). -/
def swapIndices {α : Type} (xs : List α) (i j : Nat) : Option (List α) :=
  match xs[i]?, xs[j]? with
  | some vi, some vj => some ((xs.set i vj).set j vi)
  | _, _ => none

/-- Small-step semantics of a single non-jump EVM instruction. -/
def stepInsn (m : EvmMachine) (i : Insn) : EvmMachine :=
  if m.halted.isSome then m
  else
    match i with
    | .stop => { m with halted := some (.returned ByteArray.empty) }
    | .invalid => m.fail
    | .jumpdest => m
    | .pop =>
      match m.stack with
      | _ :: rest => { m with stack := rest }
      | [] => m.fail
    | .push0 =>
      if m.stack.length < maxStackDepth then { m with stack := 0 :: m.stack }
      else m.fail
    | .push n val =>
      if 1 ≤ n ∧ n ≤ 32 ∧ m.stack.length < maxStackDepth then
        -- Mask value to `8 * n` bits matching big-endian PUSHn byte serialization
        let masked := UInt256.ofNat (val.toNat % (2 ^ (8 * n)))
        { m with stack := masked :: m.stack }
      else m.fail
    | .dup n =>
      if 1 ≤ n ∧ n ≤ 16 ∧ m.stack.length < maxStackDepth then
        match m.stack[n - 1]? with
        | some v => { m with stack := v :: m.stack }
        | none => m.fail
      else m.fail
    | .dupn n =>
      if 17 ≤ n ∧ n ≤ 235 ∧ isValidSingleImm (encodeSingle n) ∧ m.stack.length < maxStackDepth then
        match m.stack[n - 1]? with
        | some v => { m with stack := v :: m.stack }
        | none => m.fail
      else m.fail
    | .swap n =>
      if 1 ≤ n ∧ n ≤ 16 then
        match swapIndices m.stack 0 n with
        | some s' => { m with stack := s' }
        | none => m.fail
      else m.fail
    | .swapn n =>
      if 17 ≤ n ∧ n ≤ 235 ∧ isValidSingleImm (encodeSingle n) then
        match swapIndices m.stack 0 n with
        | some s' => { m with stack := s' }
        | none => m.fail
      else m.fail
    | .exchange n mIdx =>
      if 1 ≤ n ∧ n < mIdx ∧ n + mIdx ≤ 30 ∧ isValidPairImm (encodePair n mIdx) then
        match swapIndices m.stack n mIdx with
        | some s' => { m with stack := s' }
        | none => m.fail
      else m.fail
    -- Arithmetic
    | .add => match m.stack with | a :: b :: rest => { m with stack := UInt256.add a b :: rest } | _ => m.fail
    | .mul => match m.stack with | a :: b :: rest => { m with stack := UInt256.mul a b :: rest } | _ => m.fail
    | .sub => match m.stack with | a :: b :: rest => { m with stack := UInt256.sub a b :: rest } | _ => m.fail
    | .div => match m.stack with | a :: b :: rest => { m with stack := UInt256.div a b :: rest } | _ => m.fail
    | .sdiv => match m.stack with | a :: b :: rest => { m with stack := UInt256.sdiv a b :: rest } | _ => m.fail
    | .mod => match m.stack with | a :: b :: rest => { m with stack := UInt256.mod a b :: rest } | _ => m.fail
    | .smod => match m.stack with | a :: b :: rest => { m with stack := UInt256.smod a b :: rest } | _ => m.fail
    | .addmod => match m.stack with | a :: b :: n :: rest => { m with stack := UInt256.addmod a b n :: rest } | _ => m.fail
    | .mulmod => match m.stack with | a :: b :: n :: rest => { m with stack := UInt256.mulmod a b n :: rest } | _ => m.fail
    | .exp => match m.stack with | a :: b :: rest => { m with stack := UInt256.exp a b :: rest } | _ => m.fail
    | .signextend => match m.stack with | b :: x :: rest => { m with stack := UInt256.signextend b x :: rest } | _ => m.fail
    -- Comparisons & Bitwise (+ EIP-7939 CLZ)
    | .lt => match m.stack with | a :: b :: rest => { m with stack := UInt256.ofBool (UInt256.lt a b) :: rest } | _ => m.fail
    | .gt => match m.stack with | a :: b :: rest => { m with stack := UInt256.ofBool (UInt256.gt a b) :: rest } | _ => m.fail
    | .slt => match m.stack with | a :: b :: rest => { m with stack := UInt256.ofBool (UInt256.slt a b) :: rest } | _ => m.fail
    | .sgt => match m.stack with | a :: b :: rest => { m with stack := UInt256.ofBool (UInt256.sgt a b) :: rest } | _ => m.fail
    | .eq => match m.stack with | a :: b :: rest => { m with stack := UInt256.ofBool (UInt256.eq a b) :: rest } | _ => m.fail
    | .iszero => match m.stack with | a :: rest => { m with stack := UInt256.ofBool (UInt256.isZero a) :: rest } | _ => m.fail
    | .land => match m.stack with | a :: b :: rest => { m with stack := UInt256.land a b :: rest } | _ => m.fail
    | .lor => match m.stack with | a :: b :: rest => { m with stack := UInt256.lor a b :: rest } | _ => m.fail
    | .lxor => match m.stack with | a :: b :: rest => { m with stack := UInt256.lxor a b :: rest } | _ => m.fail
    | .lnot => match m.stack with | a :: rest => { m with stack := UInt256.lnot a :: rest } | _ => m.fail
    | .byte => match m.stack with | idx :: x :: rest => { m with stack := UInt256.byte idx x :: rest } | _ => m.fail
    | .shl => match m.stack with | sh :: v :: rest => { m with stack := UInt256.shl sh v :: rest } | _ => m.fail
    | .shr => match m.stack with | sh :: v :: rest => { m with stack := UInt256.shr sh v :: rest } | _ => m.fail
    | .sar => match m.stack with | sh :: v :: rest => { m with stack := UInt256.sar sh v :: rest } | _ => m.fail
    | .clz => match m.stack with | x :: rest => { m with stack := UInt256.clz x :: rest } | _ => m.fail
    -- Keccak256
    | .keccak256 =>
      match m.stack with
      | off :: len :: rest =>
        let slice := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := Keccak256.hashToWord slice :: rest }
      | _ => m.fail
    -- Environment
    | .address =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.selfAddress :: m.stack } else m.fail
    | .origin =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.origin :: m.stack } else m.fail
    | .caller =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.caller :: m.stack } else m.fail
    | .callvalue =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.callvalue :: m.stack } else m.fail
    | .calldatasize =>
      if m.stack.length < maxStackDepth then { m with stack := UInt256.ofNat m.env.calldata.size :: m.stack } else m.fail
    | .calldataload =>
      match m.stack with
      | off :: rest => { m with stack := UInt256.readWordAt m.env.calldata off.toNat :: rest }
      | _ => m.fail
    | .gasprice =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.gasPrice :: m.stack } else m.fail
    | .timestamp =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.timestamp :: m.stack } else m.fail
    | .number =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.blockNumber :: m.stack } else m.fail
    | .chainid =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.chainId :: m.stack } else m.fail
    | .selfbalance =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.selfBalance :: m.stack } else m.fail
    | .basefee =>
      if m.stack.length < maxStackDepth then { m with stack := m.env.baseFee :: m.stack } else m.fail
    -- Memory & Storage
    | .mload =>
      match m.stack with
      | off :: rest => { m with stack := Mem.mload m.mem off.toNat :: rest }
      | _ => m.fail
    | .mstore =>
      match m.stack with
      | off :: val :: rest => { m with stack := rest, mem := Mem.mstore m.mem off.toNat val }
      | _ => m.fail
    | .mstore8 =>
      match m.stack with
      | off :: val :: rest =>
        { m with stack := rest, mem := Mem.writeByte m.mem off.toNat (val.toNat &&& 0xff).toUInt8 }
      | _ => m.fail
    | .mcopy =>
      match m.stack with
      | dst :: src :: len :: rest =>
        { m with stack := rest, mem := Mem.mcopy m.mem dst.toNat src.toNat len.toNat }
      | _ => m.fail
    | .sload =>
      match m.stack with
      | slot :: rest => { m with stack := m.storage slot :: rest }
      | _ => m.fail
    | .sstore =>
      match m.stack with
      | slot :: val :: rest =>
        { m with stack := rest, storage := fun k => if k == slot then val else m.storage k }
      | _ => m.fail
    | .tload =>
      match m.stack with
      | slot :: rest => { m with stack := m.transient slot :: rest }
      | _ => m.fail
    | .tstore =>
      match m.stack with
      | slot :: val :: rest =>
        { m with stack := rest, transient := fun k => if k == slot then val else m.transient k }
      | _ => m.fail
    -- Logs
    | .log0 =>
      match m.stack with
      | off :: len :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, logs := m.logs ++ [{ topics := [], data }] }
      | _ => m.fail
    | .log1 =>
      match m.stack with
      | off :: len :: t0 :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, logs := m.logs ++ [{ topics := [t0], data }] }
      | _ => m.fail
    | .log2 =>
      match m.stack with
      | off :: len :: t0 :: t1 :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, logs := m.logs ++ [{ topics := [t0, t1], data }] }
      | _ => m.fail
    | .log3 =>
      match m.stack with
      | off :: len :: t0 :: t1 :: t2 :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, logs := m.logs ++ [{ topics := [t0, t1, t2], data }] }
      | _ => m.fail
    | .log4 =>
      match m.stack with
      | off :: len :: t0 :: t1 :: t2 :: t3 :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, logs := m.logs ++ [{ topics := [t0, t1, t2, t3], data }] }
      | _ => m.fail
    -- Return / Revert
    | .ret =>
      match m.stack with
      | off :: len :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, halted := some (.returned data) }
      | _ => m.fail
    | .revert =>
      match m.stack with
      | off :: len :: rest =>
        let data := Mem.readSlice m.mem off.toNat len.toNat
        { m with stack := rest, halted := some (.reverted data) }
      | _ => m.fail
    -- Opcodes requiring PC / external code context are handled by the bytecode stepper
    | _ => m.fail

/-- Execute a straight-line list of EVM instructions. -/
def stepList (m : EvmMachine) : List Insn → EvmMachine
  | [] => m
  | i :: rest => stepList (stepInsn m i) rest

theorem stepList_nil (m : EvmMachine) : stepList m [] = m := rfl

theorem stepList_cons (m : EvmMachine) (i : Insn) (rest : List Insn) :
    stepList m (i :: rest) = stepList (stepInsn m i) rest := rfl

theorem stepList_append (m : EvmMachine) (xs ys : List Insn) :
    stepList m (xs ++ ys) = stepList (stepList m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stepList_cons, ih]

end EvmMachine

end LeanEVM.EVM
