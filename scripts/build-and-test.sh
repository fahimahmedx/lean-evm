#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$HOME/.foundry/bin:$PATH"

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# Contracts with a source-to-bytes theorem (`Examples/<C>/Certified.lean`).
VERIFIED_CONTRACTS=(Counter ERC20 Amm)

echo "=== [1/7] Building LeanEVM, Examples, and lean-evm CLI ==="
lake build

echo "=== [2/7] Auditing kernel axioms ==="
# Every theorem listed here must depend on nothing but Lean's three standard axioms.
# In particular no `sorryAx` and no `Lean.ofReduceBool` (`native_decide`), which would put
# the compiler back in the trusted base.
AUDIT_SRC="$(mktemp)"
trap 'rm -f "$AUDIT_SRC"' EXIT
{
  echo "import LeanEVM"
  echo "import Examples"
  for t in \
    LeanEVM.Compiler.compileEntrypointCertified_certifies_all \
    LeanEVM.Compiler.compileEntrypointCertified_bytecode_refines \
    LeanEVM.Compiler.bytecode_refines_ir \
    LeanEVM.Compiler.bytecode_refines_source \
    LeanEVM.Compiler.validateOptProgram_sound \
    LeanEVM.Compiler.validateCompiledStmt_sound \
    LeanEVM.Compiler.validateEvmBytecode_sound \
    LeanEVM.Compiler.Proofs.encodeSingle_valid \
    LeanEVM.Compiler.Proofs.encodePair_sound \
    Examples.Counter.increment_updates_slot \
    Examples.ERC20.transferInternal_conserves_balances \
    Examples.Amm.swap_k_monotonic \
    Examples.Counter.onchain_halts \
    Examples.Counter.onchain_get \
    Examples.Counter.onchain_increment \
    Examples.Counter.onchain_decrement_zero \
    Examples.Counter.onchain_frame \
    Examples.ERC20.onchain_halts \
    Examples.ERC20.onchain_balanceOf \
    Examples.ERC20.onchain_totalSupply \
    Examples.ERC20.onchain_transfer \
    Examples.ERC20.onchain_transfer_conserves \
    Examples.ERC20.onchain_transfer_preserves_totalSupply \
    Examples.ERC20.onchain_transfer_insufficient \
    Examples.ERC20.onchain_mint_unauthorized \
    Examples.Amm.onchain_halts \
    Examples.Amm.onchain_swapAForB_k \
    Examples.Amm.onchain_swapBForA_k
  do
    echo "#print axioms $t"
  done
  for c in "${VERIFIED_CONTRACTS[@]}"; do
    echo "#print axioms Examples.$c.Certified.bytecode_refines_ir"
    echo "#print axioms Examples.$c.ir_refines_source"
    echo "#print axioms Examples.$c.bytecode_refines_source"
  done
} > "$AUDIT_SRC"
AXIOM_OUT="$(lake env lean "$AUDIT_SRC")"
echo "$AXIOM_OUT"
# Lean wraps long results over several lines; join them before parsing.
AXIOM_FLAT="$(echo "$AXIOM_OUT" | tr '\n' ' ')"
AUDITED="$(grep -c '^#print axioms' "$AUDIT_SRC")"
REPORTED="$(echo "$AXIOM_FLAT" | grep -oE "depends on axioms|does not depend on any axioms" | wc -l | tr -d ' ')"
if [ "$AUDITED" != "$REPORTED" ]; then
  echo "ERROR: asked about $AUDITED theorems, got $REPORTED answers."
  exit 1
fi
BAD_AXIOMS="$(echo "$AXIOM_FLAT" | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | sed 's/^ *//; s/ *$//' \
  | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' | sort -u || true)"
if [ -n "$BAD_AXIOMS" ]; then
  echo "ERROR: non-standard axioms in the audit: $BAD_AXIOMS"
  exit 1
fi
if echo "$AXIOM_OUT" | grep -qiE 'error|unknown'; then
  echo "ERROR: axiom audit did not elaborate."
  exit 1
fi
# The list above names the headline theorems, so that renaming or deleting one fails here.
# The sweep covers everything else: every declaration in LeanEVM.* and Examples.*.
lake env lean scripts/AxiomSweep.lean
if grep -rnE '^\s*(@\[[^]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\b' \
    --include='*.lean' LeanEVM/ Examples/ Main.lean; then
  echo "ERROR: found custom 'axiom' in Lean sources!"
  exit 1
fi
if grep -rnwE 'sorry|native_decide' --include='*.lean' LeanEVM/ Examples/ Main.lean | grep -vE '`0 sorry`|0 sorryAx'; then
  echo "ERROR: found 'sorry' or 'native_decide' in Lean sources!"
  exit 1
fi
echo "PASS: standard Lean axioms only (propext, Classical.choice, Quot.sound)."

echo ""
echo "=== [3/7] Running --certify native compilation & Ethereum ABI JSON generation ==="
mkdir -p build
lake exe lean-evm build Examples.Counter Examples.Counter.entrypoint \
  -o build/Counter.hex --runtime build/Counter.runtime.hex --certify
lake exe lean-evm abi Examples.Counter Examples.Counter.contractABI \
  -o build/Counter.abi.json

lake exe lean-evm build Examples.ERC20 Examples.ERC20.entrypoint \
  -o build/ERC20.hex --runtime build/ERC20.runtime.hex --init-owner-slot 3 --certify
lake exe lean-evm abi Examples.ERC20 Examples.ERC20.contractABI \
  -o build/ERC20.abi.json

lake exe lean-evm build Examples.Amm Examples.Amm.entrypoint \
  -o build/Amm.hex --runtime build/Amm.runtime.hex --certify
lake exe lean-evm abi Examples.Amm Examples.Amm.contractABI \
  -o build/Amm.abi.json

echo ""
echo "=== [4/7] Verifying deterministic bit-for-bit certified builds ==="
lake exe lean-evm build Examples.Amm Examples.Amm.entrypoint -o build/Amm.det.hex --certify >/dev/null
cmp -s build/Amm.hex build/Amm.det.hex
rm -f build/Amm.det.hex
echo "PASS: deterministic certified bytecode verified bit-for-bit."

echo ""
echo "=== [5/7] Checking the theorems are about the bytes the CLI ships ==="
# `Examples.<C>.Certified.runtime` is the constant the kernel-checked theorems talk about.
# It must be byte-for-byte the runtime code written by `lean-evm build --certify`.
for c in Counter ERC20 Amm; do
  PROVED_SRC="$(mktemp)"
  {
    echo "import Examples"
    echo "#eval IO.print (\"0x\" ++ LeanEVM.EVM.toHex Examples.$c.Certified.runtime)"
  } > "$PROVED_SRC"
  # `#eval` appends a newline; compare the hex digits only.
  PROVED_HEX="$(lake env lean "$PROVED_SRC" | tr -d '[:space:]')"
  SHIPPED_HEX="$(tr -d '[:space:]' < "build/$c.runtime.hex")"
  rm -f "$PROVED_SRC"
  if [ "${#PROVED_HEX}" -le 2 ] || [ "$PROVED_HEX" != "$SHIPPED_HEX" ]; then
    echo "ERROR: Examples.$c.Certified.runtime differs from build/$c.runtime.hex"
    exit 1
  fi
  echo "PASS: Examples.$c.Certified.runtime == build/$c.runtime.hex"
done

echo ""
echo "=== [6/7] Generating conformance vectors from the Lean EVM model ==="
mkdir -p build/vectors
lake exe lean-evm vectors-ops build/vectors/ops.txt
lake exe lean-evm vectors-ops build/vectors/eip8024.txt --eip8024
lake exe lean-evm vectors-contract Examples.Counter Examples.Counter.contractABI \
  build/Counter.runtime.hex build/vectors/Counter.txt --calls 400
lake exe lean-evm vectors-contract Examples.Amm Examples.Amm.contractABI \
  build/Amm.runtime.hex build/vectors/Amm.txt --calls 400
# Slot 3 is the ERC20 owner; preset it so `mint` is reachable.
lake exe lean-evm vectors-contract Examples.ERC20 Examples.ERC20.contractABI \
  build/ERC20.runtime.hex build/vectors/ERC20.txt --calls 600 \
  --preset 3 0x00000000000000000000000000000000000000000000000000000000000a11ce

echo ""
echo "=== [7/7] Running Foundry Base Denim (Amsterdam) execution & model-vs-revm tests ==="
(cd test/foundry && forge test --evm-version amsterdam -vv)

echo ""
echo "ALL CHECKS PASSED."
