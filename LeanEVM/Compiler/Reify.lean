/-
  LeanEVM.Compiler.Reify — Turn a certified compile into Lean constants and kernel-checked
  theorems about *that specific contract*.

  `compileEntrypointCertified_bytecode_refines` is a statement about every successful compile,
  but it takes an `Environment`, so it cannot by itself name the bytes of a particular
  contract inside Lean. `certified_contract N := decl` closes that gap:

  - runs the certified pipeline on `decl`;
  - defines `N.ir`, `N.plan`, `N.compiled`, `N.layout` and `N.runtime` (the bytes) as literals;
  - has the *kernel* re-run the Stage 3 and Stage 5 validators on those literals
    (`N.refinement_ok`, `N.layout_ok`), so no trust is placed in compiled Lean code;
  - concludes `N.bytecode_refines_ir : BytecodeRefinesIR N.ir N.runtime`;
  - emits one `@[ir_blocks]` lookup lemma per basic block of `N.ir`, for proving that the
    IR implements the source entrypoint (`Verify/Source.lean`).

  The literals are produced by the untrusted compiler; everything stated about them is
  checked by the kernel.
-/
import Lean
import LeanEVM.Compiler.Certify
import LeanEVM.Attr

namespace LeanEVM.Compiler

open Lean Elab Command Meta

/-- Reify words as the numeral `(n : UInt256)`, the form source code is written in, so that
    constants in a reified IR program and in the contract source agree syntactically. -/
instance : ToExpr UInt256 where
  toExpr w :=
    mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``UInt256) (mkRawNatLit w.toNat)
      (mkApp (mkConst ``UInt256.instOfNat) (mkRawNatLit w.toNat))
  toTypeExpr := mkConst ``UInt256

deriving instance ToExpr for PureOp
deriving instance ToExpr for IRStmt
deriving instance ToExpr for IRTerm
deriving instance ToExpr for IRBlock
deriving instance ToExpr for IRFunc
deriving instance ToExpr for IRProg
deriving instance ToExpr for StackPlan
deriving instance ToExpr for EVM.Insn
deriving instance ToExpr for CompiledStmt
deriving instance ToExpr for CompiledTerm
deriving instance ToExpr for CompiledBlock
deriving instance ToExpr for CompiledFunc
deriving instance ToExpr for LayoutCert

instance : ToExpr ByteArray where
  toExpr b := mkApp (mkConst ``ByteArray.mk) (toExpr b.data)
  toTypeExpr := mkConst ``ByteArray

/-- `certified_contract N := decl` — see the module docstring. -/
syntax (name := certifiedContract) "certified_contract " ident " := " ident : command

@[command_elab certifiedContract] def elabCertifiedContract : CommandElab := fun stx => do
  -- Fully qualified names; `_root_` keeps `elabCommand` from re-prefixing the namespace.
  let ns := (← getCurrNamespace) ++ stx[1].getId
  let rootIdent (n : Name) : Ident := mkIdent (`_root_ ++ n)
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[3]
  let res ←
    match compileEntrypointCertified (← getEnv) declName {} with
    | .ok r => pure r
    | .error e => throwError "certified_contract: {e}"
  let addDef (n : Name) (type value : Expr) : CommandElabM Unit := liftCoreM do
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := type, value := value,
      hints := .regular 0, safety := .safe }
  let irN := ns ++ `ir
  let planN := ns ++ `plan
  let compiledN := ns ++ `compiled
  let layoutN := ns ++ `layout
  let runtimeN := ns ++ `runtime
  addDef irN (mkConst ``IRProg) (toExpr res.optProg)
  addDef planN (mkConst ``StackPlan) (toExpr res.stackPlan)
  addDef compiledN (mkConst ``CompiledFunc) (toExpr res.compiledFunc)
  addDef layoutN (mkConst ``LayoutCert) (toExpr res.layoutCert)
  addDef runtimeN (mkConst ``ByteArray) (toExpr res.runtimeBytes)
  let ir := rootIdent irN
  let plan := rootIdent planN
  let compiled := rootIdent compiledN
  let layout := rootIdent layoutN
  let runtime := rootIdent runtimeN
  let refOk := rootIdent (ns ++ `refinement_ok)
  let layOk := rootIdent (ns ++ `layout_ok)
  elabCommand (← `(theorem $refOk :
      LeanEVM.Compiler.validateProgramRefinement $ir $plan $compiled = true := by decide +kernel))
  elabCommand (← `(theorem $layOk :
      LeanEVM.Compiler.validateLayout $compiled $runtime $layout = true := by decide +kernel))
  elabCommand (← `(theorem $(rootIdent (ns ++ `bytecode_refines_ir)) :
      LeanEVM.Compiler.BytecodeRefinesIR $ir $runtime :=
    LeanEVM.Compiler.bytecode_refines_ir $ir $plan $compiled $runtime $layout
      (LeanEVM.Compiler.validateProgramRefinement_sound $ir $plan $compiled $refOk) $layOk))
  elabCommand (← `(@[ir_blocks] theorem $(rootIdent (ns ++ `entry_block)) :
      (LeanEVM.Compiler.IRProg.entry $ir).entry = $(Syntax.mkNumLit (toString res.optProg.entry.entry)) := by
    decide +kernel))
  -- One lookup lemma per basic block, proved by kernel evaluation of `findBlock?`.
  for b in res.optProg.entry.blocks do
    let thmN := ns ++ Name.mkSimple s!"block_{b.id}"
    liftTermElabM do
      let lhs := mkApp2 (mkConst ``IRFunc.findBlock?)
        (mkApp (mkConst ``IRProg.entry) (mkConst irN)) (toExpr b.id)
      let rhs := toExpr (some b)
      let type ← mkEq lhs rhs
      let proof ← mkEqRefl rhs
      addDecl <| .thmDecl { name := thmN, levelParams := [], type := type, value := proof }
    elabCommand (← `(attribute [ir_blocks] $(rootIdent thmN)))

end LeanEVM.Compiler
