/-
  LeanEVM.Compiler.Reify — Turn a certified compile into Lean constants and kernel-checked
  theorems about *that specific contract*.

  `compileEntrypointCertified_bytecode_refines` is a statement about every successful compile,
  but it takes an `Environment`, so it cannot by itself name the bytes of a particular
  contract inside Lean. `certified_contract N := decl` closes that gap:

  - runs the certified pipeline on `decl`;
  - defines `N.ir`, `N.plan`, `N.compiled`, `N.layout` and `N.runtime` (the bytes) as literals;
  - has the *kernel* re-run the Stage 3 and Stage 5 validators on those literals
    (`N.refinement_ok`, `N.layout_ok`), so no trust is placed in compiled Lean code.
    Both validators are a per-block check over all blocks plus a small global condition,
    and the kernel runs them that way: one theorem per basic block, then one theorem that
    assembles them. The kernel keeps every intermediate term of a declaration alive until
    the declaration is done, so checking a 6 KB contract in a single declaration needs
    about 25 GB of memory; per block it needs a small fraction of that;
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

-- ============================================================================
-- The two whole-program validators, split into per-block kernel checks
-- ============================================================================

theorem all_nil_ok {α : Type} (p : α → Bool) : ([] : List α).all p = true := rfl

theorem all_cons_ok {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx, hxs]

/-- The part of `validateProgramRefinement` that is not a per-block check. -/
def refinementGlobalOk (p : IRProg) (plan : StackPlan) (cf : CompiledFunc) : Bool :=
  (cf.entry == p.entry.entry && plan.getFrame p.entry.entry == []) &&
  decide (cf.blocks.map (·.id)).Nodup &&
  p.entry.blocks.all fun b => cf.blocks.any (·.id == b.id)

theorem validateProgramRefinement_of_parts (p : IRProg) (plan : StackPlan) (cf : CompiledFunc)
    (hg : refinementGlobalOk p plan cf = true)
    (hb : cf.blocks.all (validateCompiledBlock p.entry plan) = true) :
    validateProgramRefinement p plan cf = true := by
  simp only [validateProgramRefinement, refinementGlobalOk, Bool.and_eq_true] at hg ⊢
  exact ⟨hg, hb⟩

/-- The part of `validateLayout` that is not a per-block check: execution starts in the
    entry block. -/
def layoutEntryOk (cf : CompiledFunc) (c : LayoutCert) : Bool :=
  match cf.blocks.find? (·.id == cf.entry) with
  | some eb =>
    (match blockStart c cf eb with
     | some (start, _) => start == 0
     | none => false)
  | none => false

theorem validateLayout_of_parts (cf : CompiledFunc) (code : ByteArray) (c : LayoutCert)
    (jds : List Nat) (hj : EVM.jumpDests code = jds)
    (hb : cf.blocks.all (checkBlockLayout code c jds cf) = true)
    (he : layoutEntryOk cf c = true) : validateLayout cf code c = true := by
  subst hj
  simp only [validateLayout, Bool.and_eq_true]
  exact ⟨hb, he⟩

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
  -- `b = true`, proved by having the kernel evaluate `b`.
  let addKernelTrue (n : Name) (b : Expr) : CommandElabM Unit := liftTermElabM do
    addDecl <| .thmDecl {
      name := n, levelParams := [], type := ← mkEq b (mkConst ``Bool.true),
      value := ← mkEqRefl (mkConst ``Bool.true) }
  let irN := ns ++ `ir
  let planN := ns ++ `plan
  let compiledN := ns ++ `compiled
  let layoutN := ns ++ `layout
  let runtimeN := ns ++ `runtime
  let jumpdestsN := ns ++ `jumpdests
  let cf := res.compiledFunc
  addDef irN (mkConst ``IRProg) (toExpr res.optProg)
  addDef planN (mkConst ``StackPlan) (toExpr res.stackPlan)
  addDef layoutN (mkConst ``LayoutCert) (toExpr res.layoutCert)
  addDef runtimeN (mkConst ``ByteArray) (toExpr res.runtimeBytes)
  addDef jumpdestsN (toTypeExpr (List Nat)) (toExpr (EVM.jumpDests res.runtimeBytes))
  -- `N.compiled` is `{ name, entry, blocks := [N.cblock_0, …] }`, one constant per block.
  let blockNs := (List.range cf.blocks.length).map fun i => ns ++ Name.mkSimple s!"cblock_{i}"
  for (b, n) in cf.blocks.zip blockNs do
    addDef n (mkConst ``CompiledBlock) (toExpr b)
  let blockT := mkConst ``CompiledBlock
  let nil := mkApp (mkConst ``List.nil [Level.zero]) blockT
  let cons (x xs : Expr) := mkApp3 (mkConst ``List.cons [Level.zero]) blockT x xs
  addDef compiledN (mkConst ``CompiledFunc)
    (mkApp3 (mkConst ``CompiledFunc.mk) (toExpr cf.name) (toExpr cf.entry)
      (blockNs.foldr (fun n acc => cons (mkConst n) acc) nil))
  let ir := rootIdent irN
  let plan := rootIdent planN
  let compiled := rootIdent compiledN
  let layout := rootIdent layoutN
  let runtime := rootIdent runtimeN
  let jumpdests := rootIdent jumpdestsN
  let refOk := rootIdent (ns ++ `refinement_ok)
  let layOk := rootIdent (ns ++ `layout_ok)
  -- `blocks.all pred = true`, from one kernel-checked theorem per block.
  let allBlocks (thm : Name) (stem : String) (pred : Expr) : CommandElabM Unit := do
    let hNs := (List.range cf.blocks.length).map fun i => ns ++ Name.mkSimple s!"{stem}_{i}"
    for (bn, hn) in blockNs.zip hNs do
      addKernelTrue hn (mkApp pred (mkConst bn))
    liftTermElabM do
      let (_, proof) := (blockNs.zip hNs).foldr
        (fun (bn, hn) (tail, proof) =>
          (cons (mkConst bn) tail,
           mkApp6 (mkConst ``all_cons_ok) blockT pred (mkConst bn) tail (mkConst hn) proof))
        (nil, mkApp2 (mkConst ``all_nil_ok) blockT pred)
      let blocks := mkApp (mkConst ``CompiledFunc.blocks) (mkConst compiledN)
      let type ← mkEq (mkApp3 (mkConst ``List.all [Level.zero]) blockT blocks pred)
        (mkConst ``Bool.true)
      addDecl <| .thmDecl { name := thm, levelParams := [], type := type, value := proof }
  -- Stage 3: stackify + code generation.
  allBlocks (ns ++ `refinement_blocks_ok) "refinement_block"
    (mkApp2 (mkConst ``validateCompiledBlock)
      (mkApp (mkConst ``IRProg.entry) (mkConst irN)) (mkConst planN))
  elabCommand (← `(theorem $(rootIdent (ns ++ `refinement_global_ok)) :
      LeanEVM.Compiler.refinementGlobalOk $ir $plan $compiled = true := by decide +kernel))
  elabCommand (← `(theorem $refOk :
      LeanEVM.Compiler.validateProgramRefinement $ir $plan $compiled = true :=
    LeanEVM.Compiler.validateProgramRefinement_of_parts $ir $plan $compiled
      $(rootIdent (ns ++ `refinement_global_ok)) $(rootIdent (ns ++ `refinement_blocks_ok))))
  -- Stage 5: layout of the emitted bytes.
  elabCommand (← `(theorem $(rootIdent (ns ++ `jumpdests_ok)) :
      LeanEVM.EVM.jumpDests $runtime = $jumpdests := by decide +kernel))
  allBlocks (ns ++ `layout_blocks_ok) "layout_block"
    (mkApp4 (mkConst ``checkBlockLayout) (mkConst runtimeN) (mkConst layoutN)
      (mkConst jumpdestsN) (mkConst compiledN))
  elabCommand (← `(theorem $(rootIdent (ns ++ `layout_entry_ok)) :
      LeanEVM.Compiler.layoutEntryOk $compiled $layout = true := by decide +kernel))
  elabCommand (← `(theorem $layOk :
      LeanEVM.Compiler.validateLayout $compiled $runtime $layout = true :=
    LeanEVM.Compiler.validateLayout_of_parts $compiled $runtime $layout $jumpdests
      $(rootIdent (ns ++ `jumpdests_ok)) $(rootIdent (ns ++ `layout_blocks_ok))
      $(rootIdent (ns ++ `layout_entry_ok))))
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
