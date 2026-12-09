# lean-evm

Zero-dependency, native **Lean 4 → Base Denim (Amsterdam) EVM** optimizing compiler with certified translation validation, modeled on [`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm).

Compiles verified Lean 4 smart contracts directly from Lean's monomorphic LCNF (`Lean.Compiler.LCNF.monoExt`) to standard EVM deployment and runtime bytecode deployable on Base — with **no `solc`, no Yul, no C runtime, no external Lake dependencies, and zero runtime heap (`0 B`)**.

## Target: Base Denim (Amsterdam) EVM

- **EIP-7939 `CLZ` (`0x1e`)** — used directly by `LeanEVM.Math.isqrt` to seed Newton-Raphson square root
- **EIP-8024 `DUPN` (`0xe6`), `SWAPN` (`0xe7`), `EXCHANGE` (`0xe8`)** — 235-deep stack access with kernel-proved `0x5b..0x7f` `JUMPDEST`/`PUSH` exclusion safety, eliminating "Stack Too Deep" without memory spills
- **EIP-7954** — 65,536-byte runtime / 131,072-byte initcode size limits
- **Cancun / Shanghai** — `PUSH0` (`0x5f`), `TLOAD` (`0x5c`), `TSTORE` (`0x5d`), `MCOPY` (`0x5e`)
- **Zero runtime heap** — static scratchpad (`0x00..0x5f`, ≤ 96 bytes) for `KECCAK256`, `LOG0..LOG4`, `RETURN`, and `REVERT`

## Compiler Pipeline & Certified Translation Validation (`--certify`)

```text
Lean 4 source (+ functional correctness proofs)
  → Lean LCNF Mono (Lean.Compiler.LCNF.monoExt)
  → Lower to SSA EvmIR                     [Stage 1b: certifyLoweredProg]
  → Fixed-point SSA Optimizer              [Stage 2:  validateOptProgram]
  → Base Denim EIP-8024 Stackify & CodeGen [Stage 3:  validateProgramRefinement]
  → (Peephole — skipped under --certify)
  → Deterministic Assembler & Initcode     [Stage 4:  validateEvmBytecode]
```

Under `--certify`, `compileEntrypointCertified` skips uncertified peephole passes and gates emission on all four pure-kernel (`0 sorry`, `0 axiom`) validators, composed in `LeanEVM.Compiler.compileEntrypointCertified_certifies_all`:

1. **`LowerProofs.certifyLoweredProg_sound`** — unique block IDs, valid CFG targets/parameter arities, op arities, and ≤ 96 B static scratchpad (`0 B` heap).
2. **`OptimizeProofs.validateOptProgram_sound`** — exact semantic equivalence (`∀ w fuel, evalIRProg raw w fuel = evalIRProg opt w fuel`) across every atomic SSA optimization step (`constFold`, `copyProp`, 26 `algSimp` rules, `dce`, `branchFold`, `deadBlockElim`).
3. **`RefinementProofs.validateProgramRefinement_sound` / `validateCompiledStmt_sound`** — symbolic stack simulation and step-by-step correspondence between `EvmIR` and Base Denim `EvmMachine` semantics (preserving stack, storage, transient storage, and logs).
4. **`BytecodeProofs.validateEvmBytecode_sound`** — EIP-7954 size limits, clean full-buffer disassembly, EIP-8024 immediate legality, valid `JUMPDEST` targets, and deterministic initcode framing.

### Trust Boundary

Matching `aeyakovenko/lean-svm`, LCNF-to-`EvmIR` lowering and the formal `EVM.Semantics` model are part of the trusted computing base and are differentially tested against live Base Denim EVM execution via Foundry (`test/foundry/`).

## Usage

```bash
# Build compiler, proofs, and example contracts
lake build

# Certified build (pre-peephole, kernel-validated) + Ethereum ABI JSON
lake exe lean-evm build Examples.ERC20 Examples.ERC20.entrypoint \
  -o build/ERC20.hex --runtime build/ERC20.runtime.hex --certify
lake exe lean-evm abi Examples.ERC20 Examples.ERC20.contractABI \
  -o build/ERC20.abi.json

# Run full build, 0-sorry audit, certified compilation, and Foundry Base Denim tests
./scripts/build-and-test.sh
```

## Example Contracts & Verified Metrics (Live Base Mainnet Fork)

| Contract | Lean Proofs (`0 sorry`) | Certified Runtime | Certified Opt Steps | Heap | Gas vs `solc 0.8.30 --via-ir` |
|---|---|---:|---:|---:|---|
| `Examples.Counter` | `decrement_zero_reverts`, `increment_updates_slot` | 1,115 B | 12 | 0 B | `increment`: 27,514 vs 27,394 (+0.44%) |
| `Examples.ERC20` | `transferInternal_preserves_totalSupply`, `transferInternal_conserves_balances` | 3,527 B | 81 | 0 B | `transfer` (warm): 34,110 vs 34,080 (+0.09%) |
| `Examples.Amm` | `swap_k_monotonic` (solvency + $k' \ge k$) | 6,089 B | 44 | 0 B | `addLiquidity` (CLZ `isqrt`): **114,463 vs 117,588 (-2.66%)**; `swapAForB`: 35,063 vs 34,327 (+2.1%) |
