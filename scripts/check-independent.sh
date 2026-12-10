#!/usr/bin/env bash
# Build KLIndep (independent bases), scan its sources and the frozen statement file for
# forbidden constructs, check that the frozen statement file is unchanged, and print the
# axioms of the main theorems and of the audit.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KLIndep
NEW="KLBase/StatementIndependent.lean KLIndep.lean KLIndep/*.lean"
echo "--- forbidden constructs in the new sources (expect none) ---"
grep -nE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b' $NEW \
  || echo "none"
echo "--- imports of the frozen statement file (expect Mathlib only) ---"
grep -E '^(public )?import' KLBase/StatementIndependent.lean
echo "--- KLBase/StatementIndependent.lean sha256 (expect 2b06be78...07f3a9) ---"
sha256sum KLBase/StatementIndependent.lean
echo "--- axioms ---"
lake env lean scripts/AxiomCheckIndependent.lean
