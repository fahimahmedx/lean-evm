/-
  LeanEVM.EVM.Peephole — Uncertified peephole optimizer for EVM assembly.

  NOTE: Modeled on `aeyakovenko/lean-svm`:
  - Enabled in default `build` mode for maximum bytecode/gas compactness.
  - Intentionally SKIPPED in `--certify` mode (`compileEntrypointCertified`) so that the
    emitted bytecode matches the kernel-certified pre-peephole assembly bit-for-bit.
-/
import LeanEVM.EVM.ISA

namespace LeanEVM.EVM

private def peepholePass (items : List AsmItem) : List AsmItem × Bool :=
  match items with
  | [] => ([], false)
  -- PUSH0 / PUSHn ; POP => []
  | .insn .push0 :: .insn .pop :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  | .insn (.push _ _) :: .insn .pop :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- DUPk ; POP => []
  | .insn (.dup _) :: .insn .pop :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  | .insn (.dupn _) :: .insn .pop :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- SWAP1 ; SWAP1 => []
  | .insn (.swap 1) :: .insn (.swap 1) :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- PUSH0 ; ADD => []  (since x + 0 = x)
  | .insn .push0 :: .insn .add :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- PUSH0 ; OR => []  (since x | 0 = x)
  | .insn .push0 :: .insn .lor :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- PUSH0 ; XOR => []  (since x ^ 0 = x)
  | .insn .push0 :: .insn .lxor :: rest =>
    let (r, _) := peepholePass rest
    (r, true)
  -- PUSH1 1 ; MUL => []
  | .insn (.push _ v) :: .insn .mul :: rest =>
    if v == UInt256.one then
      let (r, _) := peepholePass rest
      (r, true)
    else
      let (r, ch) := peepholePass (.insn .mul :: rest)
      (.insn (.push (Insn.minPushBytes v.toNat) v) :: r, ch)
  -- PUSH_LABEL L ; JUMP ; L: => L: (fallthrough elimination!)
  | .pushLabel l1 :: .insn .jump :: .label l2 :: rest =>
    if l1 == l2 then
      let (r, _) := peepholePass (.label l2 :: rest)
      (r, true)
    else
      let (r, ch) := peepholePass (.insn .jump :: .label l2 :: rest)
      (.pushLabel l1 :: r, ch)
  | x :: rest =>
    let (r, ch) := peepholePass rest
    (x :: r, ch)

/-- Fixed-point peephole optimizer over symbolic EVM assembly. -/
def peepholeOptimize (items : Array AsmItem) (maxIters : Nat := 16) : Array AsmItem :=
  let rec go (cur : List AsmItem) (fuel : Nat) : List AsmItem :=
    match fuel with
    | 0 => cur
    | fuel' + 1 =>
      let (next, changed) := peepholePass cur
      if changed then go next fuel' else next
  (go items.toList maxIters).toArray

end LeanEVM.EVM
