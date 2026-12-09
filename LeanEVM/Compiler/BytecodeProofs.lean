/-
  LeanEVM.Compiler.BytecodeProofs — Certified Base Denim EVM bytecode legality validator
  and its pure-kernel soundness theorem (`0 sorry`).

  Validates:
  1. Base Denim EIP-7954 contract size limits (`runtime ≤ 65536`, `initcode ≤ 131072`)
  2. Clean full-buffer disassembly via `decodeBytecode` (no truncated `PUSH` or EIP-8024 bytes)
  3. Every decoded instruction satisfies `Insn.isWellFormed` (including EIP-8024 `DUPN`/`SWAPN`/`EXCHANGE`
     depth bounds and `0x5b..0x7f` exclusion)
  4. Static jump-target safety: every `PUSH` immediately followed by `JUMP`/`JUMPI` targets a
     verified `JUMPDEST` PC at a genuine instruction boundary (never inside `PUSH` data!)
  5. Initcode deployment framing: `initcode == wrapInitcode runtime` (deterministic deployment wrapper).
-/
import LeanEVM.EVM.ISA
import LeanEVM.EVM.Bytecode
import LeanEVM.Compiler.Proofs

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM

/-- Check that every immediate `PUSH <target> ; JUMP/JUMPI` pair targets a valid `JUMPDEST` PC. -/
def checkStaticJumpTargets (decoded : List (Nat × Insn)) (jumpDests : List Nat) : Bool :=
  let rec go : List (Nat × Insn) → Bool
    | [] => true
    | [(_, _)] => true
    | (_, .push _ target) :: (_, .jump) :: rest =>
      jumpDests.contains target.toNat && go rest
    | (_, .push _ target) :: (_, .jumpi) :: rest =>
      jumpDests.contains target.toNat && go rest
    | _ :: rest => go rest
  go decoded

/-- Executable certified bytecode validator for Base Denim EVM. -/
def validateEvmBytecode (runtime : ByteArray) (initcode : ByteArray)
    (ownerSlot? : Option Nat := none) : Bool :=
  if runtime.size > maxRuntimeCodeSize then false
  else if initcode.size > maxInitCodeSize then false
  else if initcode != wrapInitcode runtime ownerSlot? then false
  else
    match decodeBytecode runtime with
    | none => false
    | some decoded =>
      let allWf := decoded.all fun (_, insn) => insn.isWellFormed
      let jds := collectJumpDests decoded
      allWf && checkStaticJumpTargets decoded jds

/-- Semantic specification of a valid Base Denim EVM bytecode pair. -/
structure ValidDenimBytecode (runtime initcode : ByteArray) (ownerSlot? : Option Nat := none) : Prop where
  runtimeWithinEIP7954 : runtime.size ≤ maxRuntimeCodeSize
  initcodeWithinEIP7954 : initcode.size ≤ maxInitCodeSize
  initWrapsRuntime : initcode = wrapInitcode runtime ownerSlot?
  decodedValid : ∃ decoded,
    decodeBytecode runtime = some decoded ∧
    (∀ p ∈ decoded, p.2.isWellFormed = true) ∧
    checkStaticJumpTargets decoded (collectJumpDests decoded) = true

/-- Pure-kernel soundness theorem: whenever `validateEvmBytecode` returns `true`,
    all Base Denim EIP-7954, EIP-8024, disassembly, and JUMPDEST invariants hold. -/
theorem validateEvmBytecode_sound (runtime initcode : ByteArray) (ownerSlot? : Option Nat := none)
    (h : validateEvmBytecode runtime initcode ownerSlot? = true) :
    ValidDenimBytecode runtime initcode ownerSlot? := by
  unfold validateEvmBytecode at h
  split at h
  · cases h
  · rename_i hrt
    split at h
    · cases h
    · rename_i hinit
      split at h
      · cases h
      · rename_i hwrap
        cases hdec : decodeBytecode runtime with
        | none => simp [hdec] at h
        | some decoded =>
          simp only [hdec, Bool.and_eq_true, List.all_eq_true] at h
          have hwrapEq : initcode = wrapInitcode runtime ownerSlot? := by
            simpa [bne_iff_ne] using hwrap
          exact {
            runtimeWithinEIP7954 := Nat.le_of_not_lt hrt
            initcodeWithinEIP7954 := Nat.le_of_not_lt hinit
            initWrapsRuntime := hwrapEq
            decodedValid := ⟨decoded, hdec, fun p hp => h.1 p hp, h.2⟩
          }

end LeanEVM.Compiler
