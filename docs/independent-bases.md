# KL randomness of reals in bases 2 and 3 is incomparable (branch `independent-bases`)

## Result

There is a real in [0,1) whose binary expansion is Kolmogorov–Loveland random while its ternary
expansion is not, and a real in [0,1) whose ternary expansion is KL random while its binary expansion
is not. This holds for total and for partial computable nonmonotonic strategies. It answers
Kjos-Hanssen's Remark 11.10 / Question 11.9 (arXiv:2611.39150) for the multiplicatively independent
bases 2 and 3, in both directions.

```lean
-- KLBase/StatementIndependent.lean (imports Mathlib only)
def IndependentStatement : Prop :=
  (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 x ∧ ¬KLReal 3 x) ∧
    (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 3 x ∧ ¬KLReal 2 x)

-- KLIndep/Main.lean
theorem KLBase.Independent.independentStatement : IndependentStatement
theorem KLBase.Independent.independentStatementPartial : IndependentStatementPartial
```

`KLReal b x := KLRandom b (expansion b x)`, where digit `n` (from 0) of `expansion b x` is
`⌊b^(n+1) x⌋₊ mod b` (for `x ∈ [0,1)`: the expansion not ending in `b - 1`s), and `KLRandom` is the
repository's KL randomness over `Fin q` (total computable nonmonotonic strategies with uniformly
computable fair capital; success = unbounded capital), copied verbatim from
`KLBase/StatementGeneral.lean`.

Corollaries (`KLIndep/Corollaries.lean`): for every `a ≥ 1`, KL in base `2^a` does not imply KL in
base 3, and KL in base `3^a` does not imply KL in base 2 (e.g. 4 ⇏ 3, 9 ⇏ 2).

**General theorem** (`KLBase/StatementIndependentGeneral.lean`, sha256 1702a2c0…28999d, which imports
only the first statement file; proof `KLIndep/MainGeneral.lean` from the generic development
`KLIndep/Gen/*.lean`): for `q ∈ {2, 3}` and every base `b ≥ 2` with `q ∤ b`, some real in `[0,1)` is
KL random in base `b` and not in base `q`, for total and for partial strategies. So every odd base
fails to imply base 2, and every base not divisible by 3 fails to imply base 3
(`exists_klReal_odd_not_two`, `exists_klReal_not_three`).

```lean
def IndependentGeneralStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], (q = 2 ∨ q = 3) → 2 ≤ b → ¬q ∣ b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x
theorem KLBase.Independent.independentGeneralStatement : IndependentGeneralStatement
```

The generic tower: `u = b²` satisfies `u = 1 + q^s y` with `q ∤ y` (`s ≥ 1`, and `s ≥ 3` when `q = 2`);
lifting the exponent gives `u^(q^k) = 1 + q^(s+k) (y + q z)`; with `rho 0 = s + 9`,
`rho (i+1) = b² q^(rho i) + s + 10`, `texp m = Σ_{i≤m} q^(rho i − s)` and `apos m = 2 texp m − 1`,
`b^(apos m + 1) mod q^(rho i + 1) = vfac i + q^(rho i) (y mod q)`, which puts every carry fraction of a
blind-spot shift in `[0.32, 0.68]`. The blocks are base-`b` Liu–Meng blocks over `Z/p` for the least
prime `p ∣ b`; the attacker stakes so that a right bet multiplies its capital by `(q + 1)/2` and a wrong
one by `1/2`.

## Checking

`scripts/check-independent.sh`: builds `KLIndep`, scans `KLIndep/` and the statement files for `sorry`,
`admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` (none), prints the imports and
sha256 of the frozen statement files (`StatementIndependent.lean`
2b06be7896082e599a5f108a59e38d408a80e76ec44cd43eece4cc473407f3a9, `StatementIndependentGeneral.lean`
1702a2c0588e00249d9650070b132d04159b905bd53c44219e89edda9528999d, `StatementIndependentCoprime.lean`
875f476f976a11a006a9b8fc06230b375123ababe023fe317f5a77a9ddfde16b, `StatementIndependentMixed.lean`
af9e92c28c171081ec90fd72c03bb7ea2ad4ae8bc93f8a9b1f0f8f1decd0f954, `StatementIndependentRadical.lean`
c7a6cf28d7949b7c25af390a986d1a4ccd07beedb52006ea2b7abb0715be9aed),
and runs `scripts/AxiomCheckIndependent.lean`. Every listed theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`. The build has no warnings in `KLIndep`.

## Audit of the definitions (all proved, `KLIndep/Main.lean`)

| statement | meaning | proof |
|---|---|---|
| `computableNotKLStatement` | computable reals are KL random in no base `b ≥ 2` | `KLIndep/ComputableReal.lean` |
| `mlBaseInvariantStatement` | `MLReal b x ↔ MLReal c x` for `b, c ≥ 2`, all real `x` | `KLIndep/MLInvariance.lean` |
| `mlImpliesKLStatement` | `MLReal b x → KLReal b x` | `KLGen.general_klRandom_of_mlRandom` |
| `expansionBaseViewStatement` | `expansion (b^k) x = baseView b k (expansion b x)` | `KLIndep/Expansion.lean` |
| `partialTotalRealStatement` | `PartialKLReal b x ↔ KLReal b x` | `KLBase.partialKLRandom_iff_klRandom` |
| `mlRealExistsStatement` | some `x ∈ [0,1)` is ML random in every base | ML-random `Fin 2` sequence + invariance |
| `klReal_two_iff_*`, `mlReal_two_iff_klr` | for `b = 2`: `KLBase.KLRandom`, `KLBase.PartialKLRandom` (also of `KLBase.baseView 1` of the bit sequence), klr's `KolmogorovLovelandRandom` / `MartinLofRandom` | `KLIndep/Agreement.lean`, KLBase/KLGen agreement lemmas |

The free corollary of Kjos-Hanssen's Cor. 1.3 is stated and proved in both forms
(`freeCorollaryStatement`, `freeCorollaryFourTwoStatement`).

## Proof of KL₂ ⇏ KL₃ (the converse is symmetric)

Full write-up: `docs/independent-attack.md`, section "Final design and complete proof".

1. **Tower** (`KLIndep/Tower.lean`). `rho 0 = 5`, `rho (i+1) = 2·3^(rho i) + 6`; `texp m = Σ_{i≤m} 3^(rho i − 1)`,
   `apos m = 2·texp m − 1`, so `2^(apos m + 1) = 4^(texp m)`. With `4^(3^k) ≡ 1 + 3^(k+1) (mod 3^(k+2))`:
   for `i ≤ m` and `e ∈ {1, 2, N−1, N−2}`, `N = 3^(rho i + 1)`, the fraction `e·2^(apos m + 1) mod N` lies in
   `[0.32 N, 0.68 N]` (`frac_bounds`).
2. **Measure** (`KLIndep/SetPools.lean`, `KLGen.ConfinedStageConstruction`). The binary Liu–Meng block
   law with every block support inside `{apos m}`; almost every `X` is KL random in base 2, and every
   block `n` has a program `p` and an affine code `c` with `2|p| + n + 1 ≤ rank c`.
3. **Attacker** (`KLIndep/Attack.lean`, `KLIndep/AttackStrategy.lean`): a total computable base-3
   strategy (`KLIndep.Attack.attacker : General.Strategy 3`). It reads every ternary digit except one
   blind spot `rho i`; it runs programs (`Code.evaln`) until an *eligible* code (valid, rank
   ≥ 2|p| + i + 10, nonzero columns among `{apos m : m ≥ i}`) leaves exactly one of the three hypotheses
   for the blind spot whose binary prefix is decided and satisfies the code; then it reads the blind spot
   and stakes half its capital on that hypothesis (capital `2^wins / 2^losses`).
4. **Hypotheses are shifts** (`KLIndep/Hypothesis.lean`): changing ternary digit `rho i` by `d` moves
   `x` by `d·3^−(rho i + 1)`; the binary digits of the shifted real at `apos m` are
   `X + ⌊2^(apos m + 1)·e/N⌋ + carry (mod 2)` (`KLIndep/Carry.lean`).
5. **Misleading codes are rare** (`KLIndep/ShiftCode.lean`, `KLIndep/RankBound.lean`,
   `KLIndep/Slice.lean`, `KLIndep/Prob23.lean`): couple each carry with a window of `apos m + 7` free
   digits; the carries are independent with probability ≤ 0.69 of any value, so a code of rank `r` is
   satisfied by a wrong hypothesis with probability ≤ 0.69^r. Since `2·0.69² < 1` this sums over all
   programs; Borel–Cantelli gives finitely many wrong bets almost surely (`ae_eventually_not_misled`).
6. **Every blind spot is resolved** (`KLIndep/Separation23.lean`): the true blocks with support beyond
   `rho i` are eventually examined and are satisfied only by the true hypothesis, almost surely.
7. **Conclusion** (`exists_kl2_not_kl3`, `exists_real_kl2_not_kl3`): infinitely many right bets and
   finitely many wrong ones make the capital unbounded, so the ternary expansion of
   `x = Σ X_n 2^−(n+1)` is not KL random, while its binary expansion `X` is.

KL₃ ⇏ KL₂ (`KLIndep/*32.lean`): ternary blocks modulo 3 on positions `apos3 m` with
`3^(apos3 m + 1) = 9^(texp2 m)`, `9^(2^k) ≡ 1 + 2^(k+3) (mod 2^(k+4))`, a binary attacker with blind
spots `rho2 i` (`rho2 0 = 8`, `rho2 (i+1) = 4·2^(rho2 i) + 10`), carry fractions near 1/2, capital
`3^wins / 2^(wins + losses)`.

## Coprime theorem (all coprime pairs)

`KLBase/StatementIndependentCoprime.lean` (imports only `KLBase.StatementIndependent`; proof
`KLIndep/MainCoprime.lean` from `KLIndep/Gen2/*.lean` and `KLIndep/Budget/*.lean`):

```lean
def IndependentCoprimeStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → Nat.Coprime q b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x
theorem KLBase.Independent.independentCoprimeStatement : IndependentCoprimeStatement
theorem KLBase.Independent.independentCoprimeStatementPartial : IndependentCoprimeStatementPartial
theorem KLBase.Independent.incomparableCoprimeStatement : IncomparableCoprimeStatement
```

So KL randomness of reals in base `b` and in base `q` are incomparable whenever `gcd(b, q) = 1`
(e.g. 4 and 3, 10 and 3, 9 and 2, 5 and 7, 10 and 21). It contains the general theorem
(`independentGeneralStatement_of_coprime`). Three changes to the `q ∈ {2, 3}` proof:

1. **Description budget `8q|p|`** (`KLIndep/Budget/`). The Liu–Meng rank is chosen in an eventual set
   of ranks `r`, and the reconstruction program has length `O(log r)`
   (`Klr.StageProgramLength`), so `K|p| + n + 1 ≤ rank` holds for any constant `K`
   (`eventually_programFor_stage_budgetK`). `exists_preparedK`, `result_of_preparedK`, `exists_stepK`
   and a copy of the dependent recursion (`KLGen.ConfinedStageRecursionK`) carry the extra bound
   through the classical choice of the blocks: `KLGen.ConfinedStageConstruction.exists_sequenceK`.
2. **Tower modulo a composite `q`** (`KLIndep/Gen2/Tower.lean`, `KLIndep/Gen2/Base.lean`). A base case
   `b^n = 1 + q^t W` with `t ≥ 2` and `gcd(W, q) = 1` exists for coprime `q, b`: with
   `u = b^φ(q²)`, lift the exponent at every prime `p ∣ q` (`lte_prime`) and take
   `n = ∏_{p ∣ q} p^(t e_p − s_p)`, `t = u − 1`. From `(1 + a)^q = 1 + q a + a² Q` the composite
   lifting `u^(q^k) = 1 + q^(t+k) (W + q z)` follows; `W mod q` is a unit, so a blind-spot shift by
   `j/q^(β+1)` (`0 < j < q`) has carry fraction `F/N` with `1/(2q) ≤ F/N ≤ 1 − 1/(2q)`
   (`frac_bounds`).
3. **Carry bound `λ = (4q − 1)/(4q)`** (`KLIndep/Gen2/Coupled.lean`): windows with at least `4q`
   values make each carry value have probability at most `λ`, so a code of rank `r` is satisfied by a
   wrong hypothesis with probability at most `λ^r`; eligible codes of programs `p` have rank at least
   `8q|p| + i + 10` and `2λ^(8q) < 1` (`two_lamQ_pow_lt`, from `(a+1)^(n+1) ≥ a^(n+1) + (n+1)a^n`),
   so the union over programs still converges.

## Base `b` against base `P b^k` (pairs with a common factor)

`KLBase/StatementIndependentMixed.lean` (imports only `KLBase.StatementIndependent`; sha256
af9e92c28c171081ec90fd72c03bb7ea2ad4ae8bc93f8a9b1f0f8f1decd0f954; proof `KLIndep/MainMixed.lean` from
`KLIndep/Gen3/*.lean`):

```lean
def IndependentMixedStatement : Prop :=
  ∀ (q b P k : ℕ) [NeZero q] [NeZero b], 2 ≤ P → 2 ≤ b → Nat.Coprime P b → q = P * b ^ k →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x
def IndependentRootStatement : Prop :=
  ∀ (q b P r x y : ℕ) [NeZero q] [NeZero b], 2 ≤ P → 2 ≤ r → 1 ≤ y → Nat.Coprime P r →
    b = r ^ y → q = P * r ^ x → ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ KLReal b z ∧ ¬KLReal q z
```

Instances with a common factor: KL₂ ⇏ KL₆ (`exists_klReal_two_not_six`), KL₄ ⇏ KL₆
(`exists_klReal_four_not_six`), KL₂ ⇏ KL₁₀, KL₂ ⇏ KL₁₂, KL₃ ⇏ KL₆, KL₈ ⇏ KL₁₂. For `k ≥ 1` the
tower telescopes (`KLIndep/Gen3/Tower.lean`): with `(b^k)^n = 1 + P^t W` (`gcd(W, P) = 1`, `t ≥ 2`)
and `P^c ≥ q`, the blind spots are `rho (i+1) = rho i + n P^(rho i + 1 − c − t)` and the block
positions `apos m = k (rho (m+1) + 1) − 1`, so
`b^(apos m + 1) = (b^k)^(rho i + 1) · ∏_{i ≤ j ≤ m} u^(P^(rho j + 1 − c − t))`. The factor
`(b^k)^(rho i + 1)` cancels against `q^(rho i + 1) = P^(rho i + 1) (b^k)^(rho i + 1)`, and the
product is `1 + P^(rho i + 1 − c) (W + P z)` modulo `P^(rho i + 1)`; a shift by `j / q^(rho i + 1)`,
`0 < j < q ≤ P^c`, has carry fraction `j / P^(rho i + 1) + j (W + P z) / P^c (mod 1)`, which lies in
`[1/(2M), 1 − 1/(2M)]` for `M = P^c`. Carry bound `(4M − 1)/(4M)`, description budget `8M|p|`.

## Radical criterion (all pairs with a prime of `q` not dividing `b`)

`KLBase/StatementIndependentRadical.lean` (imports only `KLBase.StatementIndependent`; sha256
c7a6cf28d7949b7c25af390a986d1a4ccd07beedb52006ea2b7abb0715be9aed; proof `KLIndep/MainRadical.lean` from
`KLIndep/Gen4/*.lean`):

```lean
def IndependentRadicalStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → (∃ p, p.Prime ∧ p ∣ q ∧ ¬p ∣ b) →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x
def InclusionRadicalStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    (∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) → ∀ p, p.Prime → p ∣ q → p ∣ b
```

Also `IncomparableRadicalStatement` (each base has a prime not dividing the other ⇒ incomparable,
e.g. `kl6_kl10_incomparable`) and the partial-strategy version. It contains the coprime theorem
(`independentCoprimeStatement_of_radical`) and the mixed theorem.

Proof: `q = P R` with `R = gcd(q, b^q)`, `P = q / R` coprime to `b`, `P ≥ 2`. For `R = 1` the
coprime theorem applies. For `R ≥ 2` (`KLIndep/Gen4/Tower.lean`): base cases `u = b^nb = 1 + P^t Wb`,
`ρ = R^nR = 1 + P^t WR` (common `t ≥ 2`), blind spots `rho i + 1 = nR gam i` with
`gam (i+1) = gam i + P^(nR gam i − c − t)`, and block positions `apos m + 1 = nb alpha m` where
`u^(alpha m) ≡ ρ^(gam (m+1)) (mod P^(rho m + 1))`. The exponent `alpha m` is a discrete logarithm
(`KLIndep/Gen4/DLog.lean`: `u^e ≡ 1 (mod P^H)` forces `P^(H−t) ∣ e`, so the `P^(H−t)` powers of `u`
fill the `P^(H−t)` residues `≡ 1 (mod P^t)`), found by a bounded search above a lower bound that
spaces the blocks and gives `R^(rho m + 1) ∣ b^(apos m + 1)`. For `i ≤ m`,
`D = b^(apos m + 1) / R^(rho i + 1)` satisfies `R^(rho i + 1) D ≡ ρ^(gam (m+1))`, hence
`D ≡ ρ^(gam (m+1) − gam i) ≡ 1 + P^(nR gam i − c) Y (mod P^(rho i + 1))` with `Y` a unit, which gives
carry fractions in `[1/(2M), 1 − 1/(2M)]`, `M = P^c ≥ q`.

## Scope

The blind-spot method now decides one direction for every pair in which some prime of `q` does not
divide `b`, and both directions when each base has a prime the other lacks. Open: `KL_b ⊆ KL_q`
when every prime of `q` divides `b` and `q` is not a power of `b`'s root, e.g. (6, 2), (6, 4),
(12, 18), (10, 4). There a base-`q` digit shift is a `b`-adic rational at the scale of the block
positions, and a short "twin" code (a true block with one syndrome bit flipped) would mislead the
attacker with probability one.
