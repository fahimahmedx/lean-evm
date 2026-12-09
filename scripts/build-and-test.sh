#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$HOME/.foundry/bin:$PATH"

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== [1/5] Building LeanEVM, Examples, and lean-evm CLI ==="
lake build

echo "=== [2/5] Auditing kernel axioms (0 sorryAx, 0 custom axioms) ==="
AXIOM_OUT="$(LEAN_PATH=.lake/build/lib/lean lean --stdin <<'EOF'
import LeanEVM
import Examples
#print axioms LeanEVM.Compiler.compileEntrypointCertified_certifies_all
#print axioms LeanEVM.Compiler.validateOptProgram_sound
#print axioms LeanEVM.Compiler.validateCompiledStmt_sound
#print axioms LeanEVM.Compiler.validateEvmBytecode_sound
#print axioms LeanEVM.Compiler.Proofs.encodeSingle_valid
#print axioms LeanEVM.Compiler.Proofs.encodePair_sound
#print axioms Examples.Counter.increment_updates_slot
#print axioms Examples.ERC20.transferInternal_conserves_balances
#print axioms Examples.Amm.swap_k_monotonic
EOF
)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -q "sorryAx"; then
  echo "ERROR: sorryAx detected in kernel axiom audit!"
  exit 1
fi
if grep -rnE '^\s*axiom\b' LeanEVM/ Examples/ Main.lean; then
  echo "ERROR: found custom 'axiom' in Lean sources!"
  exit 1
fi
echo "PASS: 0 sorryAx, 0 custom axioms (standard Lean axioms only)."

echo ""
echo "=== [3/5] Running --certify native compilation & Ethereum ABI JSON generation ==="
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
echo "=== [4/5] Verifying deterministic bit-for-bit certified builds ==="
lake exe lean-evm build Examples.Amm Examples.Amm.entrypoint -o build/Amm.det.hex --certify >/dev/null
cmp -s build/Amm.hex build/Amm.det.hex
rm -f build/Amm.det.hex
echo "PASS: deterministic certified bytecode verified bit-for-bit."

echo ""
echo "=== [5/5] Running Foundry Base Denim (Amsterdam) execution & differential tests ==="
(cd test/foundry && forge test --evm-version amsterdam -vv)

echo ""
echo "ALL CHECKS PASSED."
