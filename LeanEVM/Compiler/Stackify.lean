/-
  LeanEVM.Compiler.Stackify — EVM Stackification & Slot Planning using Base Denim EIP-8024.

  Maps SSA `VReg`s directly onto the EVM stack using:
  - 1-byte `DUP1..DUP16` / `SWAP1..SWAP16` for shallow slots (depths 1..16)
  - 2-byte Base Denim EIP-8024 `DUPN`/`SWAPN`/`EXCHANGE` for deep slots (depths 17..235),
    eliminating "Stack Too Deep" without any memory spills or runtime heap!
  - Exact backward liveness analysis to compute minimal canonical `frameIn[b]` per basic block.
-/
import LeanEVM.Compiler.IR
import LeanEVM.EVM.ISA
import Std.Data.HashMap

namespace LeanEVM.Compiler

open LeanEVM.EVM

/-- Per-program stack plan: maps every block ID to its canonical incoming EVM stack layout
    (head = top of stack). -/
structure StackPlan where
  frameIn : List (BlockId × List VReg)
  deriving DecidableEq, Repr, BEq

def StackPlan.getFrame (plan : StackPlan) (bid : BlockId) : List VReg :=
  (plan.frameIn.find? (·.1 == bid)).map (·.2) |>.getD []

/-- Deduplicate a list preserving first occurrence order. -/
def dedupVRegs (xs : List VReg) : List VReg :=
  xs.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) []

/-- Compute VRegs used in `blk` before being defined in `blk` (upward-exposed uses)
    and VRegs defined in `blk` (params + stmt defs). -/
private def blockUseDef (b : IRBlock) : List VReg × List VReg := Id.run do
  let mut defs : List VReg := b.params
  let mut uses : List VReg := []
  for s in b.stmts do
    for r in s.usedRegs do
      if !defs.contains r && !uses.contains r then
        uses := uses ++ [r]
    if let some d := s.defReg? then
      if !defs.contains d then
        defs := defs ++ [d]
  for r in b.term.usedRegs do
    if !defs.contains r && !uses.contains r then
      uses := uses ++ [r]
  return (uses, defs)

/-- Compute exact fixed-point backward liveness across all basic blocks of `f`, producing a
    canonical `StackPlan` where:
    - Entry block has `frameIn[entry] = []` (clean contract entry stack).
    - Every other block `b` has `frameIn[b] = dedup (b.params ++ liveInWithoutParams)`. -/
def computeStackPlan (f : IRFunc) : StackPlan := Id.run do
  let mut useMap : Std.HashMap BlockId (List VReg) := {}
  let mut defMap : Std.HashMap BlockId (List VReg) := {}
  let mut liveIn : Std.HashMap BlockId (List VReg) := {}
  for b in f.blocks do
    let (u, d) := blockUseDef b
    useMap := useMap.insert b.id u
    defMap := defMap.insert b.id d
    liveIn := liveIn.insert b.id u

  -- Fixed-point backward liveness propagation:
  -- liveOut(b) = ⋃_{s ∈ succ(b)} (liveIn(s) \ s.params)
  -- liveIn(b)  = use(b) ∪ (liveOut(b) \ def(b))
  let mut changed := true
  let mut iters := 0
  while changed && iters < 256 do
    changed := false
    iters := iters + 1
    for b in f.blocks do
      let uses := useMap.getD b.id []
      let defs := defMap.getD b.id []
      let mut outRegs : List VReg := []
      for succId in b.term.successors do
        let sLive := liveIn.getD succId []
        let sParams := (f.findBlock? succId).map (·.params) |>.getD []
        for r in sLive do
          if !sParams.contains r && !outRegs.contains r then
            outRegs := outRegs ++ [r]
      let mut newIn := uses
      for r in outRegs do
        if !defs.contains r && !newIn.contains r then
          newIn := newIn ++ [r]
      let oldIn := liveIn.getD b.id []
      if newIn != oldIn then
        liveIn := liveIn.insert b.id newIn
        changed := true

  let frames := f.blocks.map fun b =>
    if b.id == f.entry then
      (b.id, [])
    else
      let extra := (liveIn.getD b.id []).filter fun r => !b.params.contains r
      (b.id, dedupVRegs (b.params ++ extra))
  return { frameIn := frames }

-- ============================================================================
-- Base Denim EIP-8024 Stack Shuffling
-- ============================================================================

/-- Find 0-based index of `r` in `stack`. -/
def findStackIdx? (stack : List VReg) (r : VReg) : Option Nat :=
  let rec go (xs : List VReg) (idx : Nat) : Option Nat :=
    match xs with
    | [] => none
    | x :: rest => if x == r then some idx else go rest (idx + 1)
  go stack 0

/-- Emit `DUP1..16` or Base Denim EIP-8024 `DUPN` for 0-based stack index `idx`. -/
def emitDupIdx (idx : Nat) : Except String Insn :=
  let depth := idx + 1
  if depth ≤ 16 then .ok (.dup depth)
  else if depth ≤ 235 then .ok (.dupn depth)
  else .error s!"stack depth {depth} exceeds Base Denim EIP-8024 DUPN limit (235)"

/-- Emit `SWAP1..16` or Base Denim EIP-8024 `SWAPN` for 1-based swap distance `dist`. -/
def emitSwapDist (dist : Nat) : Except String Insn :=
  if dist == 0 then .error "invalid SWAP distance 0"
  else if dist ≤ 16 then .ok (.swap dist)
  else if dist ≤ 235 then .ok (.swapn dist)
  else .error s!"swap distance {dist} exceeds Base Denim EIP-8024 SWAPN limit (235)"

/-- Swap two non-top indices `0 < p < q` using Base Denim `EXCHANGE p q` when `p + q ≤ 30`,
    otherwise a 3-instruction `SWAP`/`SWAPN` sequence. -/
def emitSwapPair (p q : Nat) : Except String (List Insn) := do
  if p == 0 then
    return [← emitSwapDist q]
  else if p < q && p + q ≤ 30 then
    return [.exchange p q]
  else
    let sp ← emitSwapDist p
    let sq ← emitSwapDist q
    return [sp, sq, sp]

/-- Count occurrences of `r` in `xs`. -/
private def countOcc (xs : List VReg) (r : VReg) : Nat :=
  xs.foldl (fun acc x => if x == r then acc + 1 else acc) 0

/-- Swap indices `0` and `dist` in a `List VReg` (mirroring EVM `SWAP`/`SWAPN`). -/
private def simSwapTop (xs : List VReg) (dist : Nat) : List VReg :=
  match xs[0]?, xs[dist]? with
  | some v0, some vd => (xs.set 0 vd).set dist v0
  | _, _ => xs

/--
  Zero-growth in-place stack shuffler from `cur` to `target`:
  1. Drops dead/excess items via `SWAP`/`POP` (shrinking stack immediately!)
  2. Duplicates any under-represented items via `DUP` until `cur` is an exact permutation of `target`
  3. Permutes in-place bottom-to-top using `SWAP1..16` (falling back to EIP-8024 `DUPN`/`SWAPN`
     only if live stack depth genuinely exceeds 16).

  Peak stack depth is strictly `max(cur.length, target.length)` — zero temporary stack bloat!
-/
def emitStackShuffle (cur target : List VReg) : Except String (List Insn) := do
  if cur == target then
    return []
  let k := cur.length
  let m := target.length
  if m == 0 then
    return List.replicate k Insn.pop
  if k == 0 then
    throw "cannot shuffle empty stack to non-empty target"
  if k > m && cur.drop (k - m) == target then
    return List.replicate (k - m) Insn.pop

  let mut out : List Insn := []
  let mut sim : List VReg := cur

  -- Phase 1: Drop every dead or over-represented VReg from `sim`
  let mut dropping := true
  while dropping do
    -- Prefer popping index 0 if excess; otherwise swap the shallowest excess item to top & pop
    let mut excessIdx? : Option Nat := none
    for i in [:sim.length] do
      let r := sim[i]!
      if countOcc sim r > countOcc target r then
        excessIdx? := some i
        break
    match excessIdx? with
    | none => dropping := false
    | some 0 =>
      out := out ++ [.pop]
      sim := sim.tail
    | some idx =>
      let sw ← emitSwapDist idx
      out := out ++ [sw, .pop]
      sim := (simSwapTop sim idx).tail

  -- Phase 2: Duplicate any VReg that appears more times in `target` than in `sim`
  for r in dedupVRegs target do
    let need := countOcc target r
    while countOcc sim r < need do
      match findStackIdx? sim r with
      | some idx =>
        let d ← emitDupIdx idx
        out := out ++ [d]
        sim := r :: sim
      | none =>
        throw s!"stack shuffle missing VReg v{r} in stack {sim}"

  -- Phase 3: In-place permutation (bottom-to-top, zero stack growth!)
  -- Fix `pos` from `m - 1` down to `1`; `pos = 0` is then forced equal to `target[0]`.
  for step in [:m - 1] do
    let pos := m - 1 - step
    let want := target[pos]!
    if sim[pos]! != want then
      -- Find an index `j < pos` holding `want`
      let mut found? : Option Nat := none
      for j in [:pos] do
        if sim[j]! == want then
          found? := some j
          break
      match found? with
      | none => throw s!"stack shuffle permutation invariant violated at pos {pos}"
      | some 0 =>
        let sw ← emitSwapDist pos
        out := out ++ [sw]
        sim := simSwapTop sim pos
      | some j =>
        let sw1 ← emitSwapDist j
        let sw2 ← emitSwapDist pos
        out := out ++ [sw1, sw2]
        sim := simSwapTop (simSwapTop sim j) pos

  return out

end LeanEVM.Compiler
