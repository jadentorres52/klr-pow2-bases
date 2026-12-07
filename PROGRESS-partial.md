# PROGRESS — KL randomness: partial versus total strategies over `Fin q`

Branch `partial-strategies`, from commit `3a9eb47` (tag `v1-audited`, created in the local
clone; the session's git proxy refused the tag push with HTTP 403, so the tag is not on the
remote). `KLBase/Statement.lean` (sha256 `7c720fe7…5141b`, unchanged) and all existing proofs
are untouched. New work is in new files; the only edit to an existing file is two import
lines appended to the library root `KLBase.lean`, so that `lake build` checks the new files.

## Status

2026-12-05 06:50 UTC: **complete.** `lake build KLBase` passes (7862 jobs); 0 `sorry` in the
new files; `#print axioms` on every advertised theorem gives
`[propext, Classical.choice, Quot.sound]` (`scripts/AxiomCheckPartial.lean`,
`scripts/check-partial.sh`). Lean 4.36.0, Mathlib `v4.36.0` (`fc4f59e5`).

## Targets (frozen in `KLBase/StatementPartial.lean`, imports only Mathlib + `KLBase.Statement`)

```lean
KLBase.PartialTotalStatement : ∀ q, 2 ≤ q → ∀ Y : ℕ → Fin q, PartialKLRandom q Y ↔ KLRandom q Y
KLBase.BinaryPartialTotalStatement : ∀ Y : ℕ → Fin 2, PartialKLRandom 2 Y ↔ KLRandom 2 Y
KLBase.MainStatementPartial : ∀ a c, 1 ≤ a → 1 ≤ c →
  ((∀ X, PartialKLRandom (2^a) (baseView a X) → PartialKLRandom (2^c) (baseView c X)) ↔ a ∣ c)
```

proved as `KLBase.partialTotalStatement`, `KLBase.binaryPartialTotalStatement` (milestone),
`KLBase.mainStatementPartial`; the hypothesis-free form is
`KLBase.partialKLRandom_iff_klRandom (q) (Y)`.

## Definitions (convention of Merkle–Miller–Nies–Reimann–Stephan, APAL 138 (2006), §2)

* `PartialScanRule q`: `query : List (Fin q) →. ℕ` with `Partrec query`; fresh: whenever it
  halts on `v` and on `v.take n` (`n < |v|`), the positions differ (MMNRS: `s(w) ∉ dom(w)`).
* `PartialScanRule.transcript π Y : ℕ → Part (List (Fin q))`: undefined once the scan diverges.
* `PartialStrategy q`: partial scan rule, `CapitalProcess q` (fair, nonnegative, initial 1),
  `approx : List (Fin q) → ℕ →. ℚ` with `Partrec` (num/den coding, as in
  `ComputableRealCapital`) and `|approx v n - capital v| ≤ 2⁻ⁿ` whenever it halts.
* `DefinedAt v`: the scan halts at `v` and every approximation of the capital after each of
  the `q` next digits halts (for `q = 2`: the scan rule and the stake function of MMNRS are
  defined at `v`).
* `Succeeds Y`: defined at every history along `Y`, and unbounded capital there. A strategy
  undefined at some history along `Y` fails on `Y`.
* `PartialKLRandom q Y`: no partial strategy succeeds on `Y`.

## Files

1. `StatementPartial` — definitions and the three statements.
2. `Totalize` — Merkle's parity scheduler for `Fin q` (codes `cq`, `cr`, active parity
   `side`): waits by reading fresh fillers of the inactive parity, replays cached digits,
   bets only on fresh positions of the active parity with factors `q·ℓ_e / Σℓ`,
   `ℓ_e = max(((approx + 1)/2) - 2^-(|v|+4)) 0`. Total, primitive recursive, fresh on every
   history; rational fair capital (`Totalize.strategy`).
3. `PartialCodes` — codes for a partial strategy; bounded runs `queryAt/approxAt/readyAt`.
4. `TotalizeSimulation` — source run, invariant `Good` (cache correct, cached positions are
   fillers or earlier source positions), `ratio_le_gain` (bet ≥ ratio·(1 - 2^-(k+2))),
   `reaches` (capital ≥ parity product·(1/2 + 2^-(k+1))), even/odd split of the shifted
   capital, `exists_strategy_succeeds`.
5. `PartialVille` — Ville's inequality for partial scans; direct proof that ML random ⇒
   partial-KL random (`MLRandom.partialKLRandom`, independent of the totalization).
6. `PartialAudit` — total ⇒ partial (`Strategy.toPartial`, `toPartial_succeeds_iff`),
   `not_partialKLRandom_of_computable`, `exists_partialStrategy_not_total`.
7. `PartialMain` — `partialKLRandom_iff_klRandom` (all `q`), the statements, the corollary
   `mainStatementPartial`.

Paper section (ready to insert): `paper/partial-strategies.tex`.

## Departures from the plan in the task

* The equivalence is proved for every `q` (`q = 0` vacuous, `q = 1` both sides true);
  `PartialTotalStatement` keeps the requested hypothesis `2 ≤ q`. The `q = 2` milestone is the
  instance `q = 2` of the general proof, so the milestone and completion coincide.
* Real-valued partial capital (needed so that total strategies are literally partial ones)
  forces the scheduler to bet with rational approximations; the shift `w = (d+1)/2 ≥ 1/2`
  makes the relative error of the bet at stage `k` at most `2^-(k+2)`, so the scheduler keeps
  at least half of the parity product.
* The ML audit is proved directly (Ville for partial scans), not via the equivalence.

## Setup notes

* `lake exe cache get`: cache host refused by the proxy (HTTP 403); Mathlib built from source
  (`lake build KLBase`, about one hour on 2 cores).
* Lean toolchain: GitHub release tarball `lean-4.36.0-linux.tar.zst`, extracted with Python
  `zstandard`, used directly (no elan).

## Status log

See `STATUS-partial.md`.
