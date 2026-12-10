#!/usr/bin/env bash
# Build KLIndep (independent bases), scan its sources and the frozen statement file for
# forbidden constructs, check that the frozen statement file is unchanged, and print the
# axioms of the main theorems and of the audit.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KLIndep
NEW="KLBase/StatementIndependent.lean KLBase/StatementIndependentGeneral.lean \
KLBase/StatementIndependentCoprime.lean KLBase/StatementIndependentMixed.lean \
KLBase/StatementIndependentRadical.lean KLIndep.lean KLIndep/*.lean KLIndep/Gen/*.lean \
KLIndep/Gen2/*.lean KLIndep/Gen3/*.lean KLIndep/Gen4/*.lean KLIndep/Budget/*.lean"
echo "--- forbidden constructs in the new sources (expect none) ---"
grep -nE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b' $NEW \
  || echo "none"
echo "--- imports of the frozen statement files (expect Mathlib only, resp. the first file) ---"
grep -E '^(public )?import' KLBase/StatementIndependent.lean KLBase/StatementIndependentGeneral.lean \
  KLBase/StatementIndependentCoprime.lean KLBase/StatementIndependentMixed.lean \
  KLBase/StatementIndependentRadical.lean
echo "--- sha256 (expect 2b06be78...07f3a9, 1702a2c0...28999d, 875f476f...ddfde16b, af9e92c2...cd0f954) ---"
sha256sum KLBase/StatementIndependent.lean KLBase/StatementIndependentGeneral.lean \
  KLBase/StatementIndependentCoprime.lean KLBase/StatementIndependentMixed.lean \
  KLBase/StatementIndependentRadical.lean
echo "--- axioms ---"
lake env lean scripts/AxiomCheckIndependent.lean
