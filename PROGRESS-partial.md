# PROGRESS — KL randomness: partial versus total strategies over `Fin q`

Branch `partial-strategies`, from commit `3a9eb47` (tag `v1-audited`, created locally; the
session's git proxy refused the tag push with HTTP 403, so the tag exists only in the local
clone). `KLBase/Statement.lean` and all existing proofs are untouched; everything is in new
files.

## Targets (frozen in `KLBase/StatementPartial.lean`, imports only Mathlib + `KLBase.Statement`)

```lean
KLBase.PartialTotalStatement : ∀ q, 2 ≤ q → ∀ Y : ℕ → Fin q, PartialKLRandom q Y ↔ KLRandom q Y
KLBase.BinaryPartialTotalStatement : ∀ Y : ℕ → Fin 2, PartialKLRandom 2 Y ↔ KLRandom 2 Y
KLBase.MainStatementPartial : ∀ a c, 1 ≤ a → 1 ≤ c →
  ((∀ X, PartialKLRandom (2^a) (baseView a X) → PartialKLRandom (2^c) (baseView c X)) ↔ a ∣ c)
```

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
* `Succeeds Y`: defined at every history along `Y`, and unbounded capital there. So a
  strategy fails on `Y` if it is undefined at some history along `Y`.
* `PartialKLRandom q Y`: no partial strategy succeeds on `Y`.

## Plan / architecture

1. `StatementPartial` — definitions and the three statements.
2. `Totalize` — Merkle's parity scheduler for `Fin q` (codes `cq`, `cr`, active parity
   `side`): waits by reading fresh fillers of the inactive parity, replays cached digits,
   bets only on fresh positions of the active parity with factors
   `q·ℓ_e / Σℓ`, `ℓ_e = max(((approx + 1)/2) - 2^-(|v|+4)) 0`. Total, primitive recursive,
   fresh on every history; rational fair capital.
3. `PartialCodes` — codes for a partial strategy; bounded runs `queryAt/approxAt/readyAt`.
4. `TotalizeSimulation` — source run, invariant (cache correct, cached positions are fillers
   or earlier source positions), stage reaching, the bet bound
   `gain ≥ ratio·(1 - 2^-(k+2))`, capital ≥ parity product·(1/2 + 2^-(k+1)), even/odd split
   of the shifted capital, `exists_strategy_succeeds`.
5. `PartialVille` — Ville's inequality for partial scans; direct proof that ML random ⇒
   partial-KL random (audit independent of the totalization).
6. `PartialAudit` — total ⇒ partial (`Strategy.toPartial`, same success set), computable
   sequences not partial-KL random, a genuinely partial strategy succeeding on a computable
   sequence.
7. `PartialMain` — `partialKLRandom_iff_klRandom` (all `q`), the q = 2 milestone,
   `mainStatementPartial`.

## Departures from the plan in the task

* The equivalence is proved for every `q` (for `q = 0, 1` both sides hold trivially or
  vacuously); `PartialTotalStatement` keeps the requested hypothesis `2 ≤ q`.
* Real-valued partial capital (needed so that total strategies are literally partial ones)
  forces the scheduler to bet with rational approximations; the shift `w = (d+1)/2 ≥ 1/2`
  makes the relative error of the bet at stage `k` at most `2^-(k+2)`, so the scheduler keeps
  at least half of the parity product.

## Current state

2026-12-05 06:15 UTC: all seven files drafted (no `sorry`), not yet compiled: Mathlib is being
built from source (`lake exe cache get` refused by the proxy, HTTP 403 on the cache host).
Next: compile `StatementPartial`, `Totalize`, `PartialCodes`, `TotalizeSimulation`,
`PartialVille`, `PartialAudit`, `PartialMain` in this order and fix elaboration errors;
then `scripts/check-partial.sh`. Paper section draft: `paper/partial-strategies.tex`.

## Status log

See `STATUS-partial.md`.
