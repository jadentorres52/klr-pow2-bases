# KL randomness in bases 2^a and 2^c (powers-of-two case of Question 11.9)

The `KLBase` library proves, for all `a, c ≥ 1`,

```lean
KLBase.mainStatement : KLBase.MainStatement
-- ∀ a c, 1 ≤ a → 1 ≤ c →
--   ((∀ X, KLRandom (2^a) (baseView a X) → KLRandom (2^c) (baseView c X)) ↔ a ∣ c)
```

and the milestone `KLBase.milestoneStatement` (bases 4 and 8 are incomparable).
All definitions used by the statements are in `KLBase/Statement.lean`, which
imports only Mathlib. A written proof, with a table matching its results to these
declarations, is in [`paper/klr-pow2-bases.tex`](../paper/klr-pow2-bases.tex).

## Definitions

* `baseView a X n` is the digit written by bits `a*n, …, a*n+a-1` of `X`, most
  significant first: the base-`2^a` expansion of the real with binary expansion `X`.
* `KLRandom q Y` (for `Y : ℕ → Fin q`): no total computable nonmonotonic strategy
  succeeds. A strategy has a computable fresh scan `List (Fin q) → ℕ`, a nonnegative
  capital process with `∑ d, C (v ++ [d]) = q * C v` and initial value one, and a
  uniformly computable real capital (one computable rational approximation scheme
  with error `2⁻ⁿ`). Success means unbounded capital. This is the klr convention,
  with the alphabet `Fin q`.
* `MLRandom q Y`: Martin-Löf randomness for the uniform product measure, with tests
  given by one c.e. predicate on `ℕ × List (Fin q)` and measures at most `2⁻ⁿ`.

## Proof outline

1. **Bridge** (`Bridge.lean`). `KLRandom (2^a) (baseView a X)` iff no
   *block-respecting* binary strategy succeeds on `X`: one that, whenever it has
   read a multiple of `a` bits, starts an aligned block of `a` positions and reads it
   in order (`BlockRespecting.lean`). A `2^a`-way fair bet is split into `a` conditional binary bets; a
   block-respecting strategy observed at block ends is a `2^a`-ary strategy, and its
   capital grows by at most `2^(a-1)` inside a block.
2. **Easy direction.** If `a ∣ c`, a `c`-block-respecting scan is `a`-block-respecting.
3. **Construction** (`BlockReads`, `ResiduePools`, `ResidueDescription`, `ResidueConstruction`).
   For `a ∤ c` put `M = 2ac`, `r = c - 1`. Positions `k ≡ r (mod M)` share their
   `a`-block with `k + 1`. The Liu–Meng construction, as formalized in klr with an
   arbitrary per-stage coordinate predicate, is run against all `a`-block-respecting
   strategies with even stages confined to `k ≡ r` and odd stages to `k ≡ r + 1`
   (mod `M`). Pools for the residue `r` are forced by two auxiliary scans; shifting
   them by one preserves the eventual-read events of block-respecting scans. Almost
   every sequence for the resulting law resists every `a`-block-respecting strategy,
   while both residue classes fail Martin-Löf tests built from the stage descriptions.
4. **Selection** (`Selection.lean`). A sequence with a computable increasing
   non-ML-random subsequence is not ML random. Residue `r` lies in the even
   `c`-blocks, residue `r + 1` in the odd `c`-blocks, so both `c`-block halves fail.
5. **Block splitting** (`BlockScheduler`, `BlockSplitting`). If no
   `c`-block-respecting strategy succeeds on `X`, its even `c`-blocks or its odd
   `c`-blocks are ML random. The finite clopen martingales, reserve and witness-time
   comparison are klr's; the scheduler reads whole blocks and is a total strategy
   on its own (clipped rational wagers), so no partial-strategy totalization is used.
   Via the bridges this is the even/odd splitting theorem over a `2^c`-letter
   alphabet (`KLBase.klRandom_even_or_odd`).
6. **Assembly** (`Main.lean`).

## Audit (`Audit.lean`, `QMartinLof.lean`)

* `not_klRandom_of_computable`: no computable sequence is KL random over `Fin q`, `q ≥ 2`.
* `exists_mlRandom`: ML-random sequences exist over every nonempty alphabet.
* `MLRandom.klRandom_of_neZero`: ML randomness implies KL randomness over every
  nonempty alphabet (q-ary Ville inequality); `MLRandom.klRandom` for bases `2^a`.
* `mlRandom_baseView_iff`: `X` is ML random iff its base-`2^a` view is.
* `klRandom_baseView_of_baseTwo`: KL randomness in base 2 implies it in base `2^a`.
* Agreement with klr: `klRandom_baseView_one_iff` (q = 2), `klRandom_baseView_two_iff`
  (q = 4, with `baseView_two_val` identifying the digits), `mlRandom_baseView_one_iff`.
