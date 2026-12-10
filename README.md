# lean-evm

A Lean 4 → EVM compiler for Base, with machine-checked proofs that the runtime bytecode it
emits behaves as the Lean source says. Modeled on
[`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm).

Contracts are written in Lean, compiled from Lean's monomorphic LCNF straight to EVM
bytecode (no `solc`, no Yul, no external Lake dependencies), and verified in the same file
they are written in.

## What is proven

For each of the three example contracts there is a theorem
`Examples.<C>.bytecode_refines_source`:

> For every prior state and every calldata, executing `Certified.runtime` (the exact bytes
> `lean-evm build --certify` writes) halts, and it returns or reverts with the same data,
> the same storage, the same transient storage and the same logs as the Lean function
> `entrypoint`.

It is the composition of two steps.

| Step | Theorem | Holds for |
|---|---|---|
| Lean source → optimized IR | `Examples.<C>.ir_refines_source` | Counter, ERC20, AMM. Proved per contract by symbolic execution, because the LCNF → IR lowering (`Compiler/Lower.lean`) is not verified. It is stated about the IR after optimization, so it does not rely on the optimizer being correct. |
| Optimized IR → bytes | `Certified.bytecode_refines_ir` | Counter, ERC20, AMM: the Lean kernel re-runs the code-generation and layout validators on the concrete bytes. The general statement, `compileEntrypointCertified_bytecode_refines`, holds for every `--certify` compile. |

Separately, `validateOptProgram_sound` proves that every `--certify` compile's optimizer
output is equivalent to its input.

"Executing the bytes" means the machine in `LeanEVM/EVM/Exec.lean`: a program counter over
the raw byte array, `JUMP` / `JUMPI` with jump-destination analysis, stack, memory,
storage, transient storage and logs.

Every declaration in `LeanEVM.*` and `Examples.*` depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no custom axiom
and no `native_decide`; `scripts/AxiomSweep.lean` checks this over the whole project.

### Properties of the deployed bytes

These are statements about running `Certified.runtime`, obtained by proving the property of
`entrypoint` and carrying it across `bytecode_refines_source`.

| Contract | Runtime | Theorems (`Examples.<C>.…`) |
|---|---:|---|
| Counter | 1,115 B | `onchain_get`, `onchain_increment`, `onchain_decrement_zero` (reverts at zero), `onchain_frame` (no call writes any slot but the counter) |
| ERC20 | 3,527 B | `onchain_balanceOf`, `onchain_totalSupply`, `onchain_transfer` (exact effect), `onchain_transfer_conserves` (the two balances sum to what they did), `onchain_transfer_preserves_totalSupply`, `onchain_transfer_insufficient` (reverts), `onchain_mint_unauthorized` (reverts for anyone but the owner). The three successful-`transfer` theorems are for a transfer between two different non-zero addresses; the `totalSupply` one also assumes neither balance slot is slot 0, which would take a Keccak-256 preimage and is not proved. |
| AMM | 6,089 B | `onchain_swapAForB_k`, `onchain_swapBForA_k`: a swap that returns never decreases `reserveA * reserveB`, for every caller, argument and prior state |

Each contract also has `onchain_halts`: every call terminates.

## What is not proven

- **The EVM model is this repository's own.** It is not derived from an existing formal
  EVM specification. It is tested against revm instead: the model and revm give the same
  success flag, return data and logs on 1,271 opcode-level programs, 27
  `DUPN` / `SWAPN` / `EXCHANGE` programs, and 1,400 random calls against the three compiled
  contracts (`test/foundry/test/Conformance.t.sol`). The tests do not cover `ADDRESS`,
  `ORIGIN`, `GASPRICE`, `TIMESTAMP`, `NUMBER`, `SELFBALANCE` or `BASEFEE`, do not tell a
  revert with empty data from an exceptional halt, and observe storage only through later
  calls. Opcodes the model does not implement halt exceptionally in the model.
- **Gas is not modeled.** "Halts" means halts given enough gas. On chain a call can also
  run out of gas, which reverts it.
- **One call frame.** There is no `CALL`, `DELEGATECALL`, `STATICCALL` or `CREATE`, so a
  contract cannot call another contract. The AMM example tracks its reserves as numbers
  and does not move tokens.
- **Static calls.** The model has no read-only context. Called through `STATICCALL`, a
  function that writes storage or logs fails on chain; the theorems describe a normal call.
- **Reverts.** For a reverting call the theorems claim the revert and its data. Discarding
  the frame's writes is the protocol's job and is not modeled.
- **Deployment.** The theorems are about runtime bytecode. The initcode wrapper is checked
  for well-formedness only, so compare the code at the deployed address with
  `build/<C>.runtime.hex`.
- **The lowering.** A new contract gets the IR → bytes theorem from `--certify`, but needs
  its own `ir_refines_source` proof to reach the source. `--certify` on the command line
  runs the validators as compiled code; `certified_contract` is what makes the kernel check
  them.

## Target

Base, Amsterdam (Denim) EVM.

- `PUSH0`, `TLOAD`, `TSTORE`, `MCOPY`.
- EIP-7939 `CLZ`, used by `LeanEVM.Math.isqrt`.
- EIP-8024 `DUPN`, `SWAPN`, `EXCHANGE`. The code generator uses `DUPN` / `SWAPN` when a
  value sits deeper than 16 slots. **As of 2026-12-10, `eth_call` on Base mainnet rejects
  `DUPN` as not activated**, while `CLZ` executes. None of the three examples contains an
  EIP-8024 opcode; a contract that does will not run on mainnet until they are activated.
- EIP-7954 code size limits (65,536 B runtime, 131,072 B initcode).
- No heap: memory use is a static scratchpad of at most 96 bytes.

## Usage

Requires [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`) and, for the tests, [Foundry](https://getfoundry.sh).

```bash
# Build the compiler and check every proof.
# About 2 minutes and 3.5 GB of memory per file on the machine it was developed on.
lake build

# Compile a contract, gated on all five validators, and write its ABI
lake exe lean-evm build Examples.ERC20 Examples.ERC20.entrypoint \
  -o build/ERC20.hex --runtime build/ERC20.runtime.hex --certify
lake exe lean-evm abi Examples.ERC20 Examples.ERC20.contractABI -o build/ERC20.abi.json

# Everything: build, axiom audit, certified compiles, proven bytes == shipped bytes,
# model-vs-revm conformance, Foundry tests
./scripts/build-and-test.sh
```

## Verifying a new contract

`Examples/Counter/Certified.lean` is the shortest complete example.

1. Write the contract as an `EvmM Unit` entrypoint (`Examples/Counter.lean`).
2. `certified_contract Certified := My.entrypoint` compiles it, defines `Certified.ir` and
   `Certified.runtime`, and has the kernel check `Certified.bytecode_refines_ir`.
3. Prove `ir_refines_source` with the `ir_symex` tactic, one `by_cases` per selector. A
   loop whose trip count depends on the input needs a summary proved by induction first
   (`Examples/Amm/Certified.lean`, the Newton square root).
4. `bytecode_refines_source` is then one line, and any property proved of the entrypoint
   transfers to the bytes (`Examples/Amm/Properties.lean`).

## Layout

| Path | Contents |
|---|---|
| `LeanEVM/Compiler/Lower.lean` | LCNF → SSA IR (unverified) |
| `LeanEVM/Compiler/Optimize*.lean` | IR optimizer and its equivalence proof |
| `LeanEVM/Compiler/Stackify.lean`, `CodeGen.lean`, `Validate.lean`, `RefinementProofs.lean` | Code generation and its validator |
| `LeanEVM/Compiler/Layout.lean`, `EndToEnd.lean` | Byte-layout validator and the IR → bytes theorem |
| `LeanEVM/Compiler/Reify.lean` | `certified_contract` |
| `LeanEVM/Compiler/SourceRefinement.lean` | Source ↔ IR refinement and the `ir_symex` tactic |
| `LeanEVM/EVM/Exec.lean`, `Semantics.lean`, `Bytecode.lean` | The EVM model |
| `LeanEVM/EVM/Conformance.lean` | Test-vector generator for the model-vs-revm tests |
| `LeanEVM/Runtime.lean`, `ABI.lean`, `Math.lean`, `Verify.lean` | What contracts are written against |
| `Examples/` | Counter, ERC20, AMM, each with `Certified.lean` |
| `test/foundry/` | Execution tests and the conformance replay |
