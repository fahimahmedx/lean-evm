/-
  LeanEVM.Compiler.Optimize — Certified fixed-point SSA optimizer for `EvmIR`.

  Modeled on `aeyakovenko/lean-svm`'s `Optimize`:
  Every single transformation emits an atomic `OptStep` certificate into `OptProgramCert`,
  so `OptimizeProofs.validateOptProgram` can verify and prove semantic equivalence
  `evalIRProg rawProg = evalIRProg optProg` inside Lean's pure kernel (`0 sorry`).
-/
import LeanEVM.Compiler.IR
import Std.Data.HashMap

namespace LeanEVM.Compiler

open LeanEVM

/-- Atomic certified algebraic simplification rules (each backed by a `0 sorry` theorem in `Proofs.lean`). -/
inductive AlgRule where
  | addZeroR | addZeroL
  | subZeroR | subSelf
  | mulZeroR | mulZeroL | mulOneR | mulOneL
  | divOneR | divZeroR | modZeroR | modOneR
  | andZeroR | andZeroL | andSelf
  | orZeroR | orZeroL | orSelf
  | xorZeroR | xorZeroL | xorSelf
  | shlZeroL | shrZeroL
  | eqSelf | ltSelf | gtSelf
  deriving DecidableEq, Repr, BEq

/-- Atomic SSA optimization step certificate (verifiable independently by `validateOptStep`). -/
inductive OptStep where
  /-- Replace a pure env-independent op whose args are known local constants in `blkId` at `stmtIdx`
      with `.pureOp dst (.const val) []`. -/
  | constFold (blkId : BlockId) (stmtIdx : Nat) (val : UInt256)
  /-- Replace uses of `srcDst` after `stmtIdx` in `blkId` (where `stmt[stmtIdx]` is `srcDst := copy orig`
      and neither `srcDst` nor `orig` is redefined) with `orig`. -/
  | copyProp (blkId : BlockId) (stmtIdx : Nat)
  /-- Apply a proved algebraic identity at `(blkId, stmtIdx)` turning a pure op into `copy` or `const`. -/
  | algSimp (blkId : BlockId) (stmtIdx : Nat) (rule : AlgRule)
  /-- Remove a pure statement at `(blkId, stmtIdx)` whose `dst` is unused in the rest of `blkId`
      and not live across any other block (specifically: unused anywhere in the function). -/
  | dce (blkId : BlockId) (stmtIdx : Nat)
  /-- Fold `.br cond t tArgs e eArgs` in `blkId` into `.jmp` when `cond` is defined as `.const c`
      in `blkId` and never redefined. -/
  | branchFold (blkId : BlockId) (taken : Bool)
  /-- Remove an unreachable basic block `blkId ≠ entry` that is not targeted by any remaining block. -/
  | deadBlockElim (blkId : BlockId)
  deriving DecidableEq, Repr, BEq

/-- Whole-program optimization certificate: ordered sequence of atomic `OptStep`s. -/
structure OptProgramCert where
  steps : List OptStep
  deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Helper Queries on IRFunc / IRBlock (shared by Optimizer & Validator)
-- ============================================================================

/-- Replace the block with id `bid` in `f.blocks`. -/
def updateBlock (f : IRFunc) (bid : BlockId) (g : IRBlock → IRBlock) : IRFunc :=
  { f with blocks := f.blocks.map fun b => if b.id == bid then g b else b }

/-- Check whether `r` is referenced as a use anywhere in `stmts` or `term`. -/
def regUsedInStmts (r : VReg) (stmts : List IRStmt) : Bool :=
  stmts.any fun s => s.usedRegs.contains r

def regUsedInBlock (r : VReg) (b : IRBlock) : Bool :=
  regUsedInStmts r b.stmts || b.term.usedRegs.contains r

/-- Check whether `r` is used anywhere in `f`. -/
def regUsedInFunc (r : VReg) (f : IRFunc) : Bool :=
  f.blocks.any (regUsedInBlock r)

/-- Check whether `r` is defined (written) in `stmts`. -/
def regDefInStmts (r : VReg) (stmts : List IRStmt) : Bool :=
  stmts.any fun s => s.defReg? == some r

/-- Scan statements strictly before `idx` in a block to find the latest known constant value of `r`. -/
def lookupConstBefore (stmts : List IRStmt) (idx : Nat) (r : VReg) : Option UInt256 :=
  let rec go (xs : List IRStmt) (i : Nat) (cur : Option UInt256) : Option UInt256 :=
    match xs, i with
    | _, 0 => cur
    | [], _ => cur
    | s :: rest, i' + 1 =>
      let cur' :=
        match s with
        | .pureOp dst (.const v) [] => if dst == r then some v else cur
        | _ => if s.defReg? == some r then none else cur
      go rest i' cur'
  go stmts idx none

/-- Lookup the latest known constant value of `r` at the end of `stmts`. -/
def lookupConstAtEnd (stmts : List IRStmt) (r : VReg) : Option UInt256 :=
  lookupConstBefore stmts stmts.length r

/-- Apply a proved `AlgRule` to a statement `s` given preceding statements `prefixStmts`.
    Returns `some newStmt` iff the rule strictly matches! -/
def applyAlgRule? (prefixStmts : List IRStmt) (s : IRStmt) (rule : AlgRule) : Option IRStmt :=
  let isConst (r : VReg) (v : UInt256) : Bool :=
    lookupConstAtEnd prefixStmts r == some v
  match s, rule with
  | .pureOp dst .add [a, b], .addZeroR => if isConst b 0 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .add [a, b], .addZeroL => if isConst a 0 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .sub [a, b], .subZeroR => if isConst b 0 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .sub [a, b], .subSelf  => if a == b then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .mul [_, b], .mulZeroR => if isConst b 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .mul [a, _], .mulZeroL => if isConst a 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .mul [a, b], .mulOneR  => if isConst b 1 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .mul [a, b], .mulOneL  => if isConst a 1 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .div [a, b], .divOneR  => if isConst b 1 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .div [_, b], .divZeroR => if isConst b 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .mod [_, b], .modZeroR => if isConst b 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .mod [_, b], .modOneR  => if isConst b 1 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .land [_, b], .andZeroR => if isConst b 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .land [a, _], .andZeroL => if isConst a 0 then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .land [a, b], .andSelf  => if a == b then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .lor [a, b], .orZeroR   => if isConst b 0 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .lor [a, b], .orZeroL   => if isConst a 0 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .lor [a, b], .orSelf    => if a == b then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .lxor [a, b], .xorZeroR => if isConst b 0 then some (.pureOp dst .copy [a]) else none
  | .pureOp dst .lxor [a, b], .xorZeroL => if isConst a 0 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .lxor [a, b], .xorSelf  => if a == b then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .shl [a, b], .shlZeroL  => if isConst a 0 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .shr [a, b], .shrZeroL  => if isConst a 0 then some (.pureOp dst .copy [b]) else none
  | .pureOp dst .eq [a, b], .eqSelf     => if a == b then some (.pureOp dst (.const 1) []) else none
  | .pureOp dst .lt [a, b], .ltSelf     => if a == b then some (.pureOp dst (.const 0) []) else none
  | .pureOp dst .gt [a, b], .gtSelf     => if a == b then some (.pureOp dst (.const 0) []) else none
  | _, _ => none

/-- Substitute `oldReg ↦ newReg` in a tail of statements up to the first redefinition of either
    `oldReg` or `newReg`, and in `term` if neither was redefined in the tail. -/
def substCopyInTail (oldReg newReg : VReg) (tail : List IRStmt) (term : IRTerm) :
    List IRStmt × IRTerm :=
  let sub := fun r => if r == oldReg then newReg else r
  let rec go : List IRStmt → List IRStmt × Bool
    | [] => ([], true)
    | s :: rest =>
      let s' := s.substUses sub
      if s.defReg? == some oldReg || s.defReg? == some newReg then
        (s' :: rest, false)
      else
        let (r', cont) := go rest
        (s' :: r', cont)
  let (tail', substTerm) := go tail
  (tail', if substTerm then term.substUses sub else term)

/-- Apply one certified `OptStep` to `f`. Returns `some f'` iff all side-conditions hold!
    This function IS the authoritative step transformer AND is shared directly with the
    kernel-proved validator `validateOptStep`! -/
def applyOptStep? (f : IRFunc) (step : OptStep) : Option IRFunc :=
  -- Require unique block IDs in `f` so block lookup and block update coincide cleanly
  if !(f.blocks.map (·.id)).Nodup then none
  else
    match step with
    | .constFold bid idx val =>
      match f.findBlock? bid with
      | none => none
      | some blk =>
        if h : idx < blk.stmts.length then
          let pre := blk.stmts.take idx
          let stmt := blk.stmts[idx]
          let post := blk.stmts.drop (idx + 1)
          match stmt with
          | .pureOp dst op args =>
            if !op.isEnvIndependent then none
            else if args.length != op.arity then none
            else
              match args.mapM (lookupConstAtEnd pre) with
              | none => none
              | some argVals =>
                if PureOp.eval {} op argVals == val then
                  let blk' := { blk with stmts := pre ++ [.pureOp dst (.const val) []] ++ post }
                  some (updateBlock f bid (fun _ => blk'))
                else none
          | _ => none
        else none

    | .copyProp bid idx =>
      match f.findBlock? bid with
      | none => none
      | some blk =>
        if h : idx < blk.stmts.length then
          let pre := blk.stmts.take idx
          let stmt := blk.stmts[idx]
          let post := blk.stmts.drop (idx + 1)
          match stmt with
          | .pureOp dst .copy [src] =>
            let (post', term') := substCopyInTail dst src post blk.term
            let blk' := { blk with stmts := pre ++ [stmt] ++ post', term := term' }
            some (updateBlock f bid (fun _ => blk'))
          | _ => none
        else none

    | .algSimp bid idx rule =>
      match f.findBlock? bid with
      | none => none
      | some blk =>
        if h : idx < blk.stmts.length then
          let pre := blk.stmts.take idx
          let stmt := blk.stmts[idx]
          let post := blk.stmts.drop (idx + 1)
          match applyAlgRule? pre stmt rule with
          | none => none
          | some stmt' =>
            let blk' := { blk with stmts := pre ++ [stmt'] ++ post }
            some (updateBlock f bid (fun _ => blk'))
        else none

    | .dce bid idx =>
      match f.findBlock? bid with
      | none => none
      | some blk =>
        if h : idx < blk.stmts.length then
          let pre := blk.stmts.take idx
          let stmt := blk.stmts[idx]
          let post := blk.stmts.drop (idx + 1)
          match stmt with
          | .pureOp dst _ _ =>
            -- Safe whenever `dst` is never used anywhere in the entire function!
            if !regUsedInFunc dst f then
              let blk' := { blk with stmts := pre ++ post }
              some (updateBlock f bid (fun _ => blk'))
            else none
          | _ => none
        else none

    | .branchFold bid taken =>
      match f.findBlock? bid with
      | none => none
      | some blk =>
        match blk.term with
        | .br cond t tArgs e eArgs =>
          match lookupConstAtEnd blk.stmts cond with
          | none => none
          | some c =>
            if (c != 0) == taken then
              let term' := if taken then .jmp t tArgs else .jmp e eArgs
              let blk' := { blk with term := term' }
              some (updateBlock f bid (fun _ => blk'))
            else none
        | _ => none

    | .deadBlockElim bid =>
      if bid == f.entry then none
      else if f.blocks.any (fun b => b.id != bid && b.term.successors.contains bid) then none
      else if f.blocks.any (fun b => b.id == bid) then
        some { f with blocks := f.blocks.filter (·.id != bid) }
      else none

-- ============================================================================
-- Fixed-Point Optimizer Driver (produces optimized IR + OptProgramCert)
-- ============================================================================

private def allAlgRules : List AlgRule := [
  .addZeroR, .addZeroL, .subZeroR, .subSelf,
  .mulZeroR, .mulZeroL, .mulOneR, .mulOneL,
  .divOneR, .divZeroR, .modZeroR, .modOneR,
  .andZeroR, .andZeroL, .andSelf,
  .orZeroR, .orZeroL, .orSelf,
  .xorZeroR, .xorZeroL, .xorSelf,
  .shlZeroL, .shrZeroL,
  .eqSelf, .ltSelf, .gtSelf
]

private def runOnePass (f : IRFunc) : IRFunc × List OptStep := Id.run do
  let mut cur := f
  let mut steps : List OptStep := []

  -- 1. Constant folding & algebraic simplification
  for b in cur.blocks do
    let bid := b.id
    let mut idx := 0
    while idx < (cur.findBlock? bid |>.map (·.stmts.length) |>.getD 0) do
      let some blk := cur.findBlock? bid | break
      if h : idx < blk.stmts.length then
        let pre := blk.stmts.take idx
        let stmt := blk.stmts[idx]
        let mut did := false
        -- Try constant folding (skip already-.const)
        match stmt with
        | .pureOp _ (.const _) [] => pure ()
        | .pureOp _ op args =>
          if op.isEnvIndependent && args.length == op.arity then
            if let some argVals := args.mapM (lookupConstAtEnd pre) then
              let v := PureOp.eval {} op argVals
              let step := OptStep.constFold bid idx v
              if let some next := applyOptStep? cur step then
                cur := next
                steps := steps ++ [step]
                did := true
        | _ => pure ()
        -- Try algebraic simplification
        if !did then
          for rule in allAlgRules do
            if (applyAlgRule? pre stmt rule).isSome then
              let step := OptStep.algSimp bid idx rule
              if let some next := applyOptStep? cur step then
                cur := next
                steps := steps ++ [step]
                did := true
                break
        -- Try copy propagation
        if !did then
          match stmt with
          | .pureOp dst .copy [src] =>
            if dst != src then
              let post := blk.stmts.drop (idx + 1)
              let (post', term') := substCopyInTail dst src post blk.term
              if post' != post || term' != blk.term then
                let step := OptStep.copyProp bid idx
                if let some next := applyOptStep? cur step then
                  cur := next
                  steps := steps ++ [step]
          | _ => pure ()
      idx := idx + 1

  -- 2. Branch folding
  for b in cur.blocks do
    let bid := b.id
    if let some blk := cur.findBlock? bid then
      if let .br cond _ _ _ _ := blk.term then
        if let some c := lookupConstAtEnd blk.stmts cond then
          let step := OptStep.branchFold bid (c != 0)
          if let some next := applyOptStep? cur step then
            cur := next
            steps := steps ++ [step]

  -- 3. Dead code elimination (pure unused statements)
  for b in cur.blocks do
    let bid := b.id
    let mut idx := 0
    while idx < (cur.findBlock? bid |>.map (·.stmts.length) |>.getD 0) do
      let some blk := cur.findBlock? bid | break
      if h : idx < blk.stmts.length then
        match blk.stmts[idx] with
        | .pureOp dst _ _ =>
          if !regUsedInFunc dst cur then
            let step := OptStep.dce bid idx
            if let some next := applyOptStep? cur step then
              cur := next
              steps := steps ++ [step]
              continue -- don't increment idx since element was deleted
        | _ => pure ()
      idx := idx + 1

  -- 4. Dead block elimination
  let blockIds := cur.blocks.map (·.id)
  for bid in blockIds do
    let step := OptStep.deadBlockElim bid
    if let some next := applyOptStep? cur step then
      cur := next
      steps := steps ++ [step]

  return (cur, steps)

/-- Fixed-point certified SSA optimizer for an `IRProg`. Returns `(optProg, cert)`. -/
def optimizeProgramWithCert (p : IRProg) (maxIters : Nat := 12) : IRProg × OptProgramCert := Id.run do
  let mut cur := p.entry
  let mut allSteps : List OptStep := []
  for _ in [:maxIters] do
    let (next, passSteps) := runOnePass cur
    if passSteps.isEmpty then break
    cur := next
    allSteps := allSteps ++ passSteps
  return ({ p with entry := cur }, { steps := allSteps })

end LeanEVM.Compiler
