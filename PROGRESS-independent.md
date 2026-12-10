# PROGRESS — independent bases (2 vs 3)

## Base point
- Tag `v2-audited` does not exist on origin (no tags at all). Branch `independent-bases` was cut from
  `ce52fcf` (main, "Merge pull request #2 from jadentorres52/audit-v2"), taken as the audited v2 state.
  `KLBase.combinedStatement` is present at KLBase/Combined.lean:41.

## State
- Phase 0 not started: no Lean toolchain (elan / lean v4.36.0 / Mathlib cache) is installed in this
  workspace yet. No new lemmas, no experiments, sorry count 0 (no new files).
- Citations in the brief (arXiv:2611.31004, arXiv:2611.39150) not yet verified against sources.

## Next steps
1. Install elan + toolchain v4.36.0, `lake exe cache get`, build the base development.
2. Phase 0: new files KLIndep/Expansion.lean (base-b expansions, convention: terminating expansion
   for b-adic rationals), KL_b / ML_b on reals, baseView agreement, free corollary.
3. Phase 2 experiment script (exact refinement of 2^-N and 3^-M grids) in scripts/independent/.

## Lemma tree / experiments / failed approaches
(none yet)
