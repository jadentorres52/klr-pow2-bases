# PROGRESS — powers-of-two case of Kjos-Hanssen's Question 11.9

Target (frozen in `KLBase/Statement.lean`):

```lean
KLBase.MainStatement : ∀ a c, 1 ≤ a → 1 ≤ c →
  ((∀ X, KLRandom (2^a) (baseView a X) → KLRandom (2^c) (baseView c X)) ↔ a ∣ c)
KLBase.MilestoneStatement :
  (∃ X, KLRandom 4 (baseView 2 X) ∧ ¬KLRandom 8 (baseView 3 X)) ∧
  (∃ X, KLRandom 8 (baseView 3 X) ∧ ¬KLRandom 4 (baseView 2 X))
```

## Setup

* klr commit: `4fbf8305a7b55e49d7cbb5e8c7ef3ef0abb0a1cf` (branch `pow2-base` holds this work).
* Lean 4.36.0, Mathlib tag `v4.36.0` (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
* `lake exe cache get` blocked (cache.mathlib.org refused by the proxy); Mathlib built from source.
* elan toolchain download blocked (releases.lean-lang.org); toolchain installed from the GitHub
  release tarball and linked with `elan toolchain link`.
* arXiv: rate-limited for WebFetch; shell access blocked.

## What klr provides (reused)

* `Klr.BettingStrategy`, `KolmogorovLovelandRandom`, `MartinLofRandom`, `fairCoin` (binary).
* Liu–Meng stage construction with an arbitrary per-stage coordinate predicate:
  `ConfinedStageConstruction.exists_sequence`, `BlockRandomness.ae_not_succeeds`.
* Pool machinery (`Pool.*`, `PoolConstruction.GoodPool`, `PoolAdvice.*`), shifted pool programs
  (`ParityPools.exists_shifted_program`).
* Description tests (`DescriptionBudget`, `AffineDescription`), parity template `ParityDescription`.
* Binary splitting machinery: clopen martingales (`SplittingClopen`), reserve (`SplittingReserve`),
  witness times and computable bets (`SplittingWitness`).
* Base four: `BaseFour.kolmogorovLovelandRandom_pairDigits_iff`, `PairRespectingRandom`.

## Architecture (new, in `KLBase/`)

Everything is reduced to binary sequences and *block-respecting* binary strategies.

1. `Statement` — q-ary KL/ML definitions, `baseView`, the two statements.
2. `Digits` — bits/digits, `pack`/`unpack`, computability, sums over digits = sums over words.
3. `BlockRespecting` — `BlockRespecting a π`, `BlockRespectingRandom a X`, divisibility inclusion,
   eventual reads respect blocks.
4. `Bridge` — `KLRandom (2^a) (baseView a X) ↔ BlockRespectingRandom a X`.
5. `MLBridge` — `MLRandom (2^a) (baseView a X) ↔ MartinLofRandom X` (measure preservation).
6. `BlockScheduler`, `BlockSplitting` — block-respecting splitting theorem: if
   `BlockRespectingRandom c X` then the even `c`-blocks or the odd `c`-blocks are ML random.
   New scheduler, *total* strategy built directly (clipped wagers), no partial totalization.
7. `ResiduePools`, `ResidueDescription`, `ResidueConstruction` — Liu–Meng construction against
   `a`-block-respecting strategies with stages alternating between residues `r` and `r+1` mod `M`.
8. `Selection` — nonrandomness of a computable increasing subsequence implies nonrandomness.
9. `Main` — assembly with `M = 2ac`, `r = c-1`.
10. `Audit`, `QMartinLof` — sanity theorems (incl. q-ary Ville inequality) and agreement with klr
    for q = 2, 4. `BlockReads` holds the eventual-read lemma for block-respecting scans.

## Lemma tree / sorry counts

Status 2026-12-03 20:50 UTC: **complete.** `lake build` passes (7979 jobs, Klr and KLBase are
default targets); 0 `sorry` in `KLBase/`; `#print axioms` on every advertised theorem gives
`[propext, Classical.choice, Quot.sound]` (`scripts/AxiomCheck.lean`, `scripts/check-klbase.sh`).
`KLBase/Statement.lean` frozen after the audit; sha256
`1dc7ce921d1cc88f943727672bdbb465d61a6c04c64453df19a1e075d9d511ab`.

2026-12-04: comment-only edit of `KLBase/Statement.lean` (the module docstring pointed to a
nonexistent `KLBase.Agreement`; it now points to the agreement theorems in `KLBase/Audit.lean`).
Definitions and statements are unchanged; new sha256
`7c720fe7b5a192fe7ba8195bf024b9c76659aba7d319e71063a4ded05af5141b`.
`scripts/AxiomCheck.lean` now covers every declaration listed in the preprint's table.

Preprint: `paper/klr-pow2-bases.tex` (LaTeX source of the written proof).

Sorry history: drafts were written with 0 `sorry` and compiled module by module once Mathlib
finished building; all errors were ordinary elaboration fixes (lemma names, rewrite directions,
an expensive `Computable` unification replaced by `of_eq`).

```
mainStatement
├─ (⇐) klRandom_baseView_of_dvd ← Bridge.klRandom_baseView_iff, BlockRespecting.of_dvd
└─ (⇒) exists_separation_of_not_dvd
   ├─ ResidueConstruction.exists_blockRespectingRandom_residues_not_martinLofRandom
   │  ├─ ResiduePools.exists_fixed_partitions_shifted_pools ← BlockRespecting.reads_iff
   │  ├─ Klr.ConfinedStageConstruction.exists_sequence, Klr.BlockRandomness.ae_not_succeeds
   │  └─ ResidueDescription.not_martinLofRandom_sel_of_blocks
   ├─ sharesBlock_of_not_dvd (coordinate lemma, M = 2ac, r = c-1)
   ├─ Selection.not_martinLofRandom_of_comp
   ├─ BlockSplitting.not_blockRespectingRandom_of_halves
   │  └─ BlockScheduler.not_blockRespectingRandom_of_bets + Klr.Splitting.{family,bet,ready,...}
   └─ Bridge.klRandom_baseView_iff
milestoneStatement ← exists_separation_of_not_dvd (a,c) = (2,3), (3,2)
```

## Approaches tried

* Splitting theorem over a finite alphabet: instead of porting MMNRS to `Fin q`, the needed instance
  is proved for block-respecting binary strategies (equivalent to `Fin (2^c)` strategies by the
  bridge). The residue classes are chosen (`M = 2ac`) so that the required split is exactly
  even/odd `c`-blocks; no general computable split is needed.
* klr's `SplittingScheduler` routes through partial-strategy totalization, whose filler queries
  break block structure. The block scheduler's queries are total and fresh on every history and
  its clipped rational capital is fair everywhere, so it is already a total strategy.
* The ML failure of the two `c`-block halves is not obtained from a compiler-length argument:
  the residue classes `≡ c-1` and `≡ c (mod 2ac)` fail projected description tests (as in klr's
  `ParityDescription`), and `Selection` lifts non-randomness from these computable subsequences
  to the block halves.
* arXiv full text of Kjos-Hanssen's paper could not be read (WebFetch rate-limited throughout,
  shell access blocked); the abstract was read through the arcxiv.org mirror. The MMNRS splitting
  theorem was checked in the authors' preprint (Theorem 12; APAL 138 (2006) 183–210).
