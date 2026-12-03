#!/usr/bin/env bash
# Build the KLBase library, scan its sources and klr's for forbidden constructs,
# and print the axioms of the advertised theorems.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KLBase
echo "--- forbidden constructs in KLBase and Klr sources (expect none) ---"
grep -nE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b' \
  KLBase/*.lean KLBase.lean || echo "none in KLBase"
# klr: only code (docstrings contain the English word "admit")
grep -nE '^\s*(theorem|lemma|def|instance|axiom|@\[).*\b(sorry|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b|:= *sorry|by sorry' \
  Klr/*.lean Klr/Computability/*.lean Klr.lean || echo "none in Klr"
echo "--- axioms ---"
lake env lean scripts/AxiomCheck.lean
