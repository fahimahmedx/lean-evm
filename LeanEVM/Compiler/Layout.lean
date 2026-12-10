/-
  LeanEVM.Compiler.Layout — Translation validator tying the emitted *bytes* to the
  structured `CompiledFunc` that Stage 3 validates.

  Stage 3 checks instruction sequences per block. Nothing there says where those
  sequences live in the final byte buffer, or that a pushed jump target is the address
  of the block it is supposed to reach. This validator checks exactly that, directly
  against the bytes, with the assembler left untrusted:

  - `LayoutCert` is the assembler's claim: the label width and the PC of every label.
  - `validateLayout` re-decodes the byte buffer at each claimed PC and checks it yields
    the block's instructions, that every jump target is a valid `JUMPDEST` per the
    consensus analysis (`EVM.jumpDests`), and that each pushed target really is that PC.

  Blocks are checked independently at their own start PC, so nothing is assumed about
  what sits between them.
-/
import LeanEVM.EVM.Exec
import LeanEVM.Compiler.CodeGen

namespace LeanEVM.Compiler

open LeanEVM
open LeanEVM.EVM

/-- The assembler's (untrusted) account of where it put things. -/
structure LayoutCert where
  /-- Bytes used by every `PUSH <label>` immediate. -/
  labelWidth : Nat
  /-- Label id ↦ PC of its `JUMPDEST`. -/
  labels : List (Nat × Nat)
  deriving Repr

def LayoutCert.pcOf (c : LayoutCert) (id : Nat) : Option Nat :=
  (c.labels.find? (·.1 == id)).map (·.2)

/-- The concrete instruction a `PUSH <label>` resolves to. -/
def labelPush (c : LayoutCert) (pc : Nat) : Insn :=
  .push c.labelWidth (UInt256.ofNat pc)

/-- Executing `labelPush c pc` pushes exactly `pc` (legal width, no truncation). -/
def labelPushOk (c : LayoutCert) (pc : Nat) : Bool :=
  decide (1 ≤ c.labelWidth) && decide (c.labelWidth ≤ 32) &&
  decide ((UInt256.ofNat ((UInt256.ofNat pc).toNat % 2 ^ (8 * c.labelWidth))).toNat = pc)

/-- Resolve a label to a PC that is a valid jump destination and can be pushed faithfully. -/
def resolveTarget (c : LayoutCert) (jds : List Nat) (id : Nat) : Option Nat :=
  match c.pcOf id with
  | some pc => if jds.contains pc && labelPushOk c pc then some pc else none
  | none => none

/-- Where a block starts and what precedes its statements: a labeled block starts with its
    `JUMPDEST`; the entry block may be unlabeled, in which case it starts at PC 0. -/
def blockStart (c : LayoutCert) (cf : CompiledFunc) (cb : CompiledBlock) :
    Option (Nat × List Insn) :=
  match c.pcOf cb.id with
  | some lp => some (lp, [.jumpdest])
  | none => if cb.id == cf.entry then some (0, []) else none

/-- Check the terminator's instructions sit at `pc` and its jump targets resolve. -/
def checkTermLayout (code : ByteArray) (c : LayoutCert) (jds : List Nat) (pc : Nat) :
    CompiledTerm → Bool
  | .jmp target _ shuffle =>
    match resolveTarget c jds target with
    | some tpc =>
      shuffle.all Insn.isStraight &&
      (matchCode code pc (shuffle ++ [labelPush c tpc, .jump])).isSome
    | none => false
  | .br _ condDup t _ tSh e _ eSh tramp =>
    match resolveTarget c jds t, resolveTarget c jds e, resolveTarget c jds tramp with
    | some tpc, some epc, some trpc =>
      condDup.isStraight && tSh.all Insn.isStraight && eSh.all Insn.isStraight &&
      (match matchCode code pc [condDup, labelPush c trpc, .jumpi] with
       | some p3 =>
         (matchCode code p3 (eSh ++ [labelPush c epc, .jump])).isSome &&
         (matchCode code trpc (.jumpdest :: (tSh ++ [labelPush c tpc, .jump]))).isSome
       | none => false)
    | _, _, _ => false
  | .evmReturn _ insns | .evmRevert _ insns | .evmStop insns | .unreach insns =>
    insns.all Insn.isStraight && (matchCode code pc insns).isSome

/-- Check one compiled block is present in `code` at its start PC. -/
def checkBlockLayout (code : ByteArray) (c : LayoutCert) (jds : List Nat) (cf : CompiledFunc)
    (cb : CompiledBlock) : Bool :=
  match blockStart c cf cb with
  | some (start, pre) =>
    let body := pre ++ cb.stmts.flatMap (·.allInsns)
    body.all Insn.isStraight &&
    (match matchCode code start body with
     | some termPc => checkTermLayout code c jds termPc cb.termCode
     | none => false)
  | none => false

/-- Stage 5 validator: `code` contains every compiled block where `c` says it is, every jump
    lands on a consensus-valid `JUMPDEST`, and execution starts in the entry block. -/
def validateLayout (cf : CompiledFunc) (code : ByteArray) (c : LayoutCert) : Bool :=
  cf.blocks.all (checkBlockLayout code c (jumpDests code) cf) &&
  (match cf.blocks.find? (·.id == cf.entry) with
   | some eb =>
     (match blockStart c cf eb with
      | some (start, _) => start == 0
      | none => false)
   | none => false)

end LeanEVM.Compiler
