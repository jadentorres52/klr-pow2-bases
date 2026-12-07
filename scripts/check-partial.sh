#!/usr/bin/env bash
# Build KLBase (including the partial-strategy files), scan the new sources for forbidden
# constructs, check that the frozen statement files are unchanged, and print the axioms of
# the partial-strategy theorems.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KLBase
NEW="KLBase/StatementPartial.lean KLBase/Totalize.lean KLBase/PartialCodes.lean \
KLBase/TotalizeSimulation.lean KLBase/PartialVille.lean KLBase/PartialAudit.lean \
KLBase/PartialMain.lean"
echo "--- forbidden constructs in the new sources (expect none) ---"
grep -nE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b' $NEW \
  || echo "none"
echo "--- KLBase/Statement.lean sha256 (expect 7c720fe7...5141b) ---"
sha256sum KLBase/Statement.lean
echo "--- axioms ---"
lake env lean scripts/AxiomCheckPartial.lean
