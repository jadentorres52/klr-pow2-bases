# PROGRESS-general — Question 11.9 for all related bases r^a, r^c

Target (in `KLBase/StatementGeneral.lean`, imports only Mathlib):

```lean
KLBase.General.GeneralStatement : ∀ r a c, 2 ≤ r → 1 ≤ a → 1 ≤ c →
  ((∀ X : ℕ → Fin r, KLRandom (r^a) (baseView r a X) → KLRandom (r^c) (baseView r c X)) ↔ a ∣ c)
KLBase.General.MilestoneStatement :   -- bases 9 and 27 incomparable
  (∃ X : ℕ → Fin 3, KLRandom 9 (baseView 3 2 X) ∧ ¬KLRandom 27 (baseView 3 3 X)) ∧
  (∃ X : ℕ → Fin 3, KLRandom 27 (baseView 3 3 X) ∧ ¬KLRandom 9 (baseView 3 2 X))
```

## Setup

* Branch `general-bases` from `3a9eb47` (tag `v1-audited`). Never pushed to main.
* Lean 4.36.0 (toolchain tarball linked with `elan toolchain link`; elan downloads blocked),
  Mathlib `v4.36.0` built from source (`lake exe cache get` refused: cache host 403).
* New library `KLGen` (registered in `lakefile.toml`, root `KLGen.lean`).

## Architecture

Everything is reduced to base-`r` sequences `X : ℕ → Fin r` and *block-respecting*
base-`r` strategies, using the `q`-ary definitions of `KLBase.Statement` internally
(`KLGen.Agreement` proves they coincide with the restated ones in `StatementGeneral`).

| Module | Content | Status |
| --- | --- | --- |
| `KLGen.Agreement` | General ↔ KLBase definitions; `baseView 2 a` = binary view; `mainStatement_of_general` | done |
| `KLGen.Digits` | base-`r` digits, `pack`/`unpack`, words over `Fin r` | done |
| `KLGen.BlockRespecting` | `BlockRespecting a π` for `π : ScanRule r`, divisibility | done |
| `KLGen.Bridge` | `KLRandom (r^a) (baseView r a X) ↔ BlockRespectingRandom a X`; easy direction | done |
| `KLGen.Prefix`, `KLGen.QOpen` | prefixes, cylinders, averages, programs, bounded simulation, `MLTest r` | done |
| `KLGen.MLBridge` | `MLRandom (r^a) (baseView r a X) ↔ MLRandom r X` | done |
| `KLGen.AuditGeneral` | audit of the general definitions | done |
| `KLGen.Selection` | computable increasing subsequence | done |
| `KLGen.Splitting`, `BlockScheduler`, `BlockSplitting` | splitting over `r^c` letters | done |
| `KLGen.LM.*` (99 files) | `r`-ary Liu–Meng construction, constraints mod a prime `p ∣ r` | done |
| `KLGen.ResiduePools`, `KLGen.ResidueDescription` | residue-confined pools and ML tests over `Fin r` | done |
| `KLGen.ResidueConstruction` | `r`-ary Liu–Meng construction with residue confinement | done |
| `KLGen.Main` | assembly: `generalStatement`, `milestoneStatement`, `mainStatement_of_generalStatement` | done |

**Status (2026-12-05 14:24 UTC): complete. 0 sorries; `#print axioms` on `generalStatement`,
`milestoneStatement`, `mainStatement_of_generalStatement`: `[propext, Classical.choice, Quot.sound]`.**

### The `r`-ary Liu–Meng construction (port of klr, ~24k lines)

Fix a prime `p ∣ r`; constraints are linear equations over `ZMod p` on the residues
`(X k).val mod p`. Design decisions (departures from a literal port):

* Fair/forced: given a history, the next digit has a uniform residue (no rank drop) or a
  forced residue (rank drop); in both cases the quotient `(X k).val / p` is uniform given the
  residue (measure-preserving residue translations and quotient swaps).
* Measures: an affine block of rank `ρ` has measure `p^-ρ`; counting over digit assignments,
  fibres of `res^U` have size `(r/p)^|U|`.
* Normalization (Lemma 2) for `r` outcomes: reserve `(d+1)/2` (rational approximation),
  scale fractions by `1/(r-1)` (Jensen: preserves success and reserve), damp by the
  *realized* quadratic variation; klr's pathwise lemmas apply verbatim to realized returns.
  Absolute wager `h(v) = Σ_e |f(v)(e)|` (predictable).
* Support-wager bound (`StageWeights`): pathwise only for realized squares; the bound on
  `E Σ_{t: q_t ∈ G} h_t²` holds in expectation under laws for which reads of `G` are fair
  (old stage laws), which is the only place it is used.
* Forced steps: capital multiplier factors as (class average) × (fair within class);
  forced product ≤ `exp Σ h_t`.

## Lemma tree / sorry counts

```
generalStatement
├─ (⇐) klRandom_baseView_of_dvd ← klRandom_baseView_iff, BlockRespecting.of_dvd
└─ (⇒) exists_separation_of_not_dvd
   ├─ ResidueConstruction.exists_blockRespectingRandom_residues_not_mlRandom   [proved]
   ├─ KLBase.sharesBlock_of_not_dvd (reused)
   ├─ Selection.not_mlRandom_of_comp
   ├─ BlockSplitting.not_blockRespectingRandom_of_halves
   └─ klRandom_baseView_iff
```

## Approaches tried

* Black-box reduction to the binary construction: impossible for odd `p` (no uniform bit is a
  function of a uniform ternary digit; rejection sampling loses the constraint information).
  The `r`-ary construction is ported.

* Pathwise support-wager bound (binary klr) does not transfer to `r` outcomes: the pathwise
  budget controls realized squares `f(v)(X_q)²`, not `Σ_e f(v)(e)²`. Replaced by an
  expectation bound under laws fair on pool reads; the stage choice gets fairness from the
  prefix law because new pools lie above every old support (`StageChoice.fairOn_prefixLaw`).
* Syndromes are words with entries `< p` (`SparseSearch.words p k`), minimized by exhaustive
  search; measure bound `p^-rank ≤ 2^-rank` lets binary description programs be reused.
