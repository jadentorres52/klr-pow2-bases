# PROGRESS — independent bases (2 vs 3)

## Base point
- Tag `v2-audited` does not exist on origin (no tags at all). Branch `independent-bases` was cut from
  `ce52fcf` (main, "Merge pull request #2 from jadentorres52/audit-v2"), taken as the audited v2 state.
  `KLBase.combinedStatement` is at KLBase/Combined.lean:41.

## Toolchain
- Lean 4.36.0 installed from the GitHub release tarball (extracted with Python zstandard) and linked with
  `elan toolchain link leanprover/lean4:v4.36.0 /opt/lean/lean-4.36.0-linux` (per the user's instructions;
  release.lean-lang.org, reservoir.lean-lang.org and cache.mathlib.org are not reachable).
- Mathlib builds from source: `LEAN_NUM_THREADS=2 lake build` (log /tmp/lake-build.log); it stops when a
  session ends and resumes where it stopped. Progress 2026-12-10 18:30 UTC: ~2000 of ~7000 jobs.

## What is known (verified against sources, 2026-12-10)
- Liu–Meng, arXiv:2611.31004 (23 Nov 2026): parity blocks; pool of M = r^8 positions; J = M^3 candidates
  (S, B), |S| = r^2; syndrome = lexicographically first minimiser of an averaged wager sum; ML test via
  programs with noncomputable finite headers; Lemma 3 (pool sets H_i / L_i); fair/forced = rank drop;
  Lemma 2 normalisation Σh² ≤ 1/2; a.s. step by Borel–Cantelli + L² martingale convergence.
- Kjos-Hanssen, arXiv:2611.39150 (28 Nov 2026): Prop 1.2, Cor 1.3, Q 11.9, Rem 11.10 as quoted in the brief.
  Uses total strategies (Remark 2.3: partial = total in base 2). The free corollary is not stated there.
- BMN, arXiv:1104.4465 (Trans. AMS 368 (2016) 581–605): §3.3 cdf/mart correspondence, Thm 3.6, §3.4 Thm 3.7.
- BHKM, arXiv:0907.2324: Theorem 5 gives TMR = TPR (binary only); TIR ⊊ TMR; PMR ⊇ PPR ⊇ PIR ⊇ KLR.
- Schmidt, Pacific J. Math. 10 (1960) 661–672; Cassels, Colloq. Math. 7 (1959) 95–101: confirmed.
- arXiv:2610.13585 (Petrović, "How far is Kolmogorov–Loveland randomness from Martin-Löf randomness?"):
  read 2026-12-10; binary sequences only, nothing on base dependence.

## Phase 1 (literature, time box)
(a) Where BMN fails for adaptive strategies. The conversion runs martingale → measure μ_M → cdf f → base-k
    martingale mart^k(f), and success ⇔ D̲f(z) = ∞ (Thm 3.6) uses that every cylinder is an interval
    containing z. In (i)→(ii), (z, z+h) is cut into cylinders extending a prefix with capital ≥ c (savings);
    in (iii)→(i) a short interval around z lies in one cylinder. A non-monotonic strategy still defines a
    betting measure μ, but its transcript cylinders are unions of up to b^(#skipped) intervals spread over
    [0,1). Neither step applies: a large ratio μ(C)/λ(C) on a transcript cylinder C ∋ z says nothing about
    the slope of cdf(μ) on intervals around z. F4/F7 make this concrete: a band-first ternary reader
    concentrates all its gain on coarse digits whose cylinders are not intervals around z.
(b) Base invariance of injection, partial computable, partial permutation and partial injection randomness:
    no result found. Nies, Logic Blog 2011 (arXiv:1403.5721, Question 5.1) notes that matching partial
    computable randomness and permutation randomness with classes of functions would require base
    independence. Searches through 2026-12-10 found no resolution. TPR is base invariant only if BHKM
    Theorem 5 holds over b-ary alphabets (not checked). Recorded as open; no quick proof fell out.

## Phase 2 (experiments) — done; details in docs/independent-phase2.md
Scripts: scripts/independent/{crossbase,e1_prefix,e2_two_sided,e3_leakage,e4b_spread_skips,
e5_syndrome_spread,e6_strategies,e6b_strategies_dirB}.py; data in scripts/independent/out/.
- F1 prefix reader: total info = rank; no exactly fair regime below the band (boundary straddling).
- F2/F3 decorrelation: measured distortion ≤ 0.86·(r·2^{1−g}) (A), ≤ 0.95·(4r·2^{−g}) (B); two-sided
  ≤ 0.57·(r·2^{1−g} + 2^{1−g′}).
- F4 leakage: info on u skipped coarse digits close to min(u·log2 3, r) (exact for r = 6, u ≤ 2), independent of their distance above the band.
- F5 equidistribution: coarsest-u skip: TV 0.0027 at 3^u/2^r = 3.8 (r = 6); arbitrary skip sets: worst 0.44
  there, ≤ 0.022 at 3^u/2^r = 11.4.
- F6 syndrome averaging: corr_s has mean exactly 0; a guess targeting density φ of syndromes wins
  ≈ (1/3)((1−(1−φ)^3)/φ − 1) on them (φ = 7/8: +0.047), so "most syndromes are safe" is false.
- F7 reading orders: same total info; band-first puts it on coarse digits shared by most candidates
  (footprint 0.56 in A, 0.89 in B) versus 0.12 / 0.40 for the prefix reader.

## Main finding (Phase 3): blind-spot recognition — docs/independent-attack.md
- Theorem A (proof plan): if some prime factor of b′ does not divide b, the b-ary Liu–Meng measure
  (already in KLGen/LM) has a.e. point KL-random in base b but not in base b′. A base-b′ strategy
  leaves one digit unread, waits for the ML test to enumerate a block system, recognizes which of the b′
  hypotheses satisfies it, then bets on the blind spot. Instances: KL₂ ⇏ KL₃ and KL₃ ⇏ KL₂ (incomparable),
  KL₄ ⇏ KL₃, KL₂ ⇏ KL₆.
- Consequence: the brief's Phase 4 constructions fail in both directions (the leakage obstacle is fatal
  for any short-description block construction against an independent base), and they are not needed.
- Open lemmas: T (triangular bijection, elementary), C2 (carries ≈ independent Bernoulli across gaps),
  E (equidistribution of frac(b^z δ)), D (distinguishability), F (misleading codes, rank-exponential bound).
- Evidence: E7, E8 (scripts/independent/e7_recognition.py, e8_spread_blocks.py).

## Lemma tree
- [proved on paper] Lemma C: |ρ_s(C) − λ(C)| ≤ 2nr·2^{−c} for C a union of n intervals (A);
  ≤ 4nr·3^{−c} (B). Replaces the sketch's factor 2^r − 1 by r.
- [proved on paper] Lemma Q0: skipping exactly t_1..t_u: TV(syndrome, uniform) ≤ 2^{r/2+w−1}·3^{−u}.
- [proved on paper] Lemma S: syndrome averaging is exact for disjoint supports.
- [conjecture] Q: arbitrary skip sets, TV ≤ C·2^{r/2}·θ^{u − r·log_3 2} (route: Riesz products à la
  Cassels/Schmidt).
- [conjecture] F: fine-side info ≤ C·2^{−g′}.
- [open, main] Post-horizon control: window horizon n_i with a short description, plus a multiplicative bound
  on post-horizon reads (Lemma C + fine side; fine gap Δ_i ≥ r_i + i + O(1)).
- [planned] Phase 0 real-number layer: blocked on the toolchain.

## Approaches tried
- Sparsity over positions against leakage: fails (F7). The forced coarse digit is shared by most candidates.
- "Most syndromes are harmless" for leaked bets: false (F6, targeted guesses).
- Syndrome choice against a Ville potential: handles everything before the horizon (Lemma S). The open part
  is after the horizon.

## Result (2026-12-10 20:46Z): KL₂ ⇏ KL₃ is formalized
`KLIndep.Separation23.exists_real_kl2_not_kl3 : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 _ x ∧ ¬KLReal 3 _ x`
(axioms: propext, Classical.choice, Quot.sound; `lake build KLIndep` succeeds; no sorry).
Files: KLIndep/{Tower, Carry, Slice, RankBound, ShiftCode, Attack, AttackStrategy, Hypothesis,
AttackRun, Prob23, Separation23, SetPools}.lean. Proof as in docs/independent-attack.md ("Final design").
Literature check (2026-12-10): no resolution of Kjos-Hanssen's Remark 11.10 / Question 11.9 for independent
bases found after arXiv:2611.39150.

## Result (2026-12-10 20:55Z): KL₃ ⇏ KL₂ and incomparability, formalized
`KLIndep.Separation32.exists_real_kl3_not_kl2` and `KLIndep.kl2_kl3_incomparable` (KLIndep/Incomparable.lean),
axioms propext, Classical.choice, Quot.sound. Files: KLIndep/{Tower32, Attack32, AttackStrategy32, Hypothesis32,
AttackRun32, Prob32, Separation32}.lean (binary attacker; ternary blocks modulo 3 on positions apos3 m with
3^(apos3 m + 1) = 9^(texp2 m); 9^(2^k) ≡ 1 + 2^(k+3) mod 2^(k+4); carry fractions near 1/2; capital ×3/2 or ×1/2).

## Phase 0 audit and frozen statement (2026-12-10 21:20Z)
`KLBase/StatementIndependent.lean` (imports Mathlib only; sha256 2b06be78…07f3a9) restates KLRandom, PartialKLRandom,
MLRandom and baseView verbatim, defines `expansion b x` (digit n = ⌊b^(n+1) x⌋₊ mod b), `KLReal`, `PartialKLReal`,
`MLReal`, `ComputableReal`, and states the main theorem, the free corollary (both forms) and the audit. Proofs in
`KLIndep/Main.lean` (namespace `KLBase.Independent`), all with axioms propext, Classical.choice, Quot.sound
(`scripts/check-independent.sh`, `scripts/AxiomCheckIndependent.lean`):
- `independentStatement`, `independentStatementPartial`: 2 and 3 incomparable (total and partial strategies).
- `freeCorollaryStatement` (a ∤ c, reals in [0,1)), `freeCorollaryFourTwoStatement`.
- Audit: `computableNotKLStatement` (KLIndep/ComputableReal.lean: the expansion of a computable real is computable;
  b-adic case eventually 0, otherwise unbounded search with `Computable.find`), `mlBaseInvariantStatement`
  (KLIndep/MLInvariance.lean: a base-c test becomes a base-b test by covering each c-adic interval with b-adic
  intervals of length ≤ c^-m; shortest enumerated prefixes give disjoint cylinders; sequences writing a real in an
  interval of length 3/c^m have measure ≤ 4/c^m; level shift by 2), `mlImpliesKLStatement`,
  `expansionBaseViewStatement`, `partialTotalRealStatement`, `mlRealExistsStatement` (one x ∈ [0,1) ML-random in
  every base).
- b = 2: `klReal_two_iff_klRandom`, `klReal_two_iff_partialKLRandom`, `klReal_two_iff_klRandom_baseView`,
  `klReal_two_iff_partialKLRandom_baseView` (KLBase.KLRandom / PartialKLRandom (2^1) of KLBase.baseView 1 of the
  bit sequence), `klReal_two_iff_klr` (klr's KolmogorovLovelandRandom), `mlReal_two_iff_klr`.
- Agreement of the restated definitions with the originals: KLIndep/Agreement.lean.

## Result (2026-12-10 21:55Z): general theorem, attacker bases 2 and 3
`KLBase.Independent.independentGeneralStatement` (KLBase/StatementIndependentGeneral.lean, sha256 1702a2c0…28999d;
proof KLIndep/MainGeneral.lean): for q ∈ {2, 3} and every b ≥ 2 with q ∤ b, ∃ x ∈ [0,1), KL_b x ∧ ¬KL_q x (also
for partial strategies). Generic development KLIndep/Gen/{Tower, Attack, AttackStrategy, Hypothesis, AttackRun,
Prob, Separation}.lean: tower from LTE for u = b² = 1 + q^s y (s = exponent of q in b² − 1, found by
Nat.findGreatest), base-b Liu–Meng blocks over Z/p with p = minFac b, unique-witness verdict over q hypotheses
(countLast), capital ((q+1)/2)^wins / 2^losses. Axioms propext, Classical.choice, Quot.sound.
Literature re-checked 2026-12-10 21:56Z: nothing beyond arXiv:2611.39150 on KL base dependence.

## Result (2026-12-10 22:35Z): all coprime pairs
`KLBase.Independent.independentCoprimeStatement` (KLBase/StatementIndependentCoprime.lean, sha256 875f476f…ddfde16b,
imports only KLBase.StatementIndependent; proof KLIndep/MainCoprime.lean): for coprime q, b ≥ 2, ∃ x ∈ [0,1),
KL_b x ∧ ¬KL_q x (also partial strategies), hence KL_b and KL_q incomparable (`incomparableCoprimeStatement`).
Files: KLIndep/Budget/{Construction, Recursion}.lean (description budget K|p| for any K:
`exists_sequenceK`), KLIndep/Gen2/{Tower, Base, Coupled, Attack, AttackStrategy, Hypothesis, AttackRun, Prob,
Separation}.lean (tower modulo composite q from a base case b^n = 1 + q^t W, gcd(W, q) = 1, t ≥ 2; base case from
LTE at each prime of q; carry bound (4q−1)/(4q); budget K = 8q; 2·λ^(8q) < 1). Axioms propext, Classical.choice,
Quot.sound. Literature re-checked 2026-12-10 22:38Z: nothing after arXiv:2611.39150 on base dependence of KL.

## Result (2026-12-10 22:52Z): base b against base P·b^k, and common roots
`KLBase.Independent.independentMixedStatement` (KLBase/StatementIndependentMixed.lean, sha256 af9e92c2…cd0f954,
imports only KLBase.StatementIndependent; proof KLIndep/MainMixed.lean): for b ≥ 2, P ≥ 2 coprime to b, k ≥ 0,
∃ x ∈ [0,1), KL_b x ∧ ¬KL_(P b^k) x (also partial strategies); `independentRootStatement`: b = r^y, q = P r^x,
gcd(P, r) = 1 ⇒ KL_b ⇏ KL_q. Instances: KL₂ ⇏ KL₆, KL₄ ⇏ KL₆, KL₂ ⇏ KL₁₀, KL₃ ⇏ KL₆. Files: KLIndep/Gen3/*.lean
(telescoping tower without vfac: rho (i+1) = rho i + n P^(rho i + 1 − c − t), apos m = k (rho (m+1) + 1) − 1; carry
constant M = P^c ≥ q; A_modEq, frac_core, frac_bounds). Axioms propext, Classical.choice, Quot.sound.

## Result (2026-12-10 23:11Z): radical criterion
`KLBase.Independent.independentRadicalStatement` (KLBase/StatementIndependentRadical.lean, sha256 c7a6cf28…5be9aed,
imports only KLBase.StatementIndependent; proof KLIndep/MainRadical.lean): for q, b ≥ 2, if some prime of q does not
divide b then ∃ x ∈ [0,1), KL_b x ∧ ¬KL_q x (also partial strategies). Equivalently (`inclusionRadicalStatement`):
KL_b ⊆ KL_q on [0,1) forces rad(q) ⊆ rad(b). Incomparable when each base has a prime the other lacks
(`incomparableRadicalStatement`, e.g. 6 and 10). Files: KLIndep/Gen4/{DLog, Tower, Attack, AttackStrategy,
Hypothesis, AttackRun, Prob, Separation}.lean: q = P R with R = gcd(q, b^q); base cases u = b^nb, ρ = R^nR ≡ 1
(mod P^t); blind spots rho i + 1 = nR gam i, gam (i+1) = gam i + P^(nR gam i − c − t); block exponents alpha m =
discrete logarithm of ρ^(gam (m+1)) to base u modulo P^(rho m + 1) (bounded search, Nat.findGreatest, primrec),
above a sparsity bound; D_modEq, frac_bounds. Axioms propext, Classical.choice, Quot.sound.

## Scope of the blind-spot method (2026-12-10)
The misleading-code bound sums λ^rank over programs; the Liu–Meng construction gives rank ≥ 2|p| + n + 1,
so 2λ² < 1 is needed. Dirichlet: for any carry fraction u, some d < b′ has ‖d·u‖ ≤ 1/b′, so λ ≥ 1 − 1/b′ and
2λ² < 1 forces b′ ≤ 3. With the existing construction: KL_b ⇏ KL_3 for 3 ∤ b and KL_b ⇏ KL_2 for odd b are
reachable (towers via b² ≡ 1 (mod 3) with LTE, resp. b^ord ≡ 1 (mod 2^s)); formalized for b = 2, 3 and,
through KL_b ⇒ KL_(b^a), for b = 2^a, 3^a (KLIndep/Corollaries.lean). Larger attacker bases need a description
budget K|p| in the construction. Documentation: docs/independent-bases.md.

## Formalization plan for Theorem A (2 vs 3)
1. DONE KLIndep/Expansion.lean: digitNat, expansion, expansion_pow_eq_baseView.
2. DONE KLIndep/Real.lean: realOf, expansion_realOf, KLReal, MLReal, NotEventuallyTop.
   DONE KLIndep/FreeCorollary.lean: free_corollary (general a ∤ c) and free_corollary_four_two.
   TODO: computable reals are in no KL_b; ML_b independent of b; audits.
3. KLIndep/Supply.lean: PoolSupply for the nested-residue set A, by generalizing
   KLGen/ResiduePools.lean (`residueScan` → a scan of A; `augmented`, `limsup_gt_half`,
   `eventually_residue`). Plus a minimum-distance / weight-enumerator property for the chosen block
   matrices: add it to SparseCandidateList / SparseListConstruction (random sampling already gives it
   w.h.p.; the finite verifier must check it).
4. KLIndep/Carries.lean: digits of x + δ (Lemma T, carries, gaps); characters of the shifted point
   under the block law; Lemmas D and F.
5. KLIndep/Attack.lean: the reserved-tower recognizer as a total computable `Strategy`, using
   AffineDescription.run for the enumeration; Borel–Cantelli for errors; success a.s.
6. KLIndep/Main.lean: ∃ x ∈ [0,1), KLReal 2 x ∧ ¬KLReal 3 x, and the converse; statement frozen in
   KLBase/StatementIndependent.lean after the audit.

## Next steps
1. DONE converse KL₃ ⇏ KL₂ (2026-12-10 20:55Z).
2. DONE Phase 0 audit and freeze (2026-12-10 21:20Z).
3. DONE lint cleanup (no warnings in KLIndep).
4. DONE general theorem for attacker bases q ∈ {2, 3}, q ∤ b (2026-12-10 21:55Z).
5. DONE (2026-12-10 22:35Z), more generally than planned: every attacker base q coprime to b. Plan as it was:
   (a) Description budget K|p| instead of 2|p|. The budget in the Liu–Meng construction is an eventual
       statement in the rank r (Klr.StageProgramLength.eventually_programFor_stage_budget; program length is
       O(size r)), so it holds for every constant K; the constant 2 is hard-coded in StagePrepared.program_budget,
       StageOneStepDefs.budget, StageStep, StageRecursion, StageConstruction, ConfinedStageRecursion,
       ConfinedStageConstruction.exists_sequence. Plan: copies of these files under KLIndep/Budget/ with K.
   (b) Tower for M = q^(k(β+1)): u^(q^(kβ - s)) = 1 + q^(kβ) W mod q^(kβ+k) with q ∤ W (LTE), so every shift
       d·b′^-(β+1), 0 < d < b′, has carry fraction within 1/b′ − ε of an integer at worst: λ = 1 − 1/(2b′),
       and K with 2λ^K < 1. Generalize ShiftCode.law_coupledEvent_le from 69/100 to a general λ.
   Composite b′ with two distinct primes (6, 10, …) and pairs with every prime of b′ dividing b (6 → 2) stay open.
6. DONE (2026-12-10 22:52Z): q = P·b^k (KLIndep/Gen3) and common roots (b = r^y, q = P r^x).
7. DONE (2026-12-10 23:11Z): radical criterion (every pair with a prime of q not dividing b), KLIndep/Gen4.
8. OPEN: rad(q) ⊆ rad(b) with q not a power of a root of b, e.g. (b, q) = (6, 2), (6, 4), (12, 18), (10, 4): is
   KL_b ⊆ KL_q? Findings (2026-12-10 23:22Z):
   - Correction of the earlier note: a base-q blind spot at position B shifts the real by j/q^(B+1); at base-b
     position s the shift is b^(s+1) j / q^(B+1), with fractional part F_s(j) = (b^(s+1) j mod q^(B+1))/q^(B+1).
     For P = 1 it vanishes once q^(B+1) ∣ b^(s+1) (s + 1 ≥ k (B+1) where q ∣ b^k), so only a FINITE window of
     base-b positions (roughly k_lo B ≤ s < k (B+1)) carries information about the blind spot; positions inside the
     window get genuinely random carries (not a single deterministic change), so twin codes are harmless there
     (a fixed code is satisfied by a wrong hypothesis with probability ≤ λ^rank over the carries).
   - E9 (scripts/independent/e9_radical_windows.py): within the window, 25–57% of the positions s have all
     F_s(j), 0 < j < q, in [1/(2M), 1 − 1/(2M)] ((6,2) M=2: 31% at B = 800; (6,4) M=8: 50%; (12,18) M=40: 51%;
     (10,4): 57%; (6,12) M=32: 43%).
   - Obstruction for the existing pipeline: every block must sit inside one finite window, while the Liu–Meng rank
     at stage n is only "eventually large" (non-effective), so no computable assignment window ↦ stage exists. Two
     designs: (A) fixed computable blind spots B_i, blocks placed in windows chosen by the construction, attacker
     keeping all unresolved blind spots open in parallel (coarser open blind spots do not affect finer windows: the
     shift is an exact multiple of 6 at those scales; finer ones are handled by checking all their values);
     (B) adaptive blind spots: a reserve set R of never-read positions, the construction placing each block inside
     the window of some B ∈ R, the attacker choosing B from the code. Both need pools (KLIndep/SetPools.lean,
     KLGen PoolAdvice) inside a single finite window of unbounded size; the existing lemma gives pools inside an
     infinite computable set. Equidistribution of F_s(B) is not needed if the attacker only uses good columns and
     the construction confines blocks to good positions (computable), but the pool lemma for finite windows is.
   - Pool requirement (KLGen/LM/PoolConstruction.lean, GoodPool): a pool G of size M above z such that each of the
     first ℓ scans either reads all of G (on its fixed partition set H i, up to η) or misses ≥ τ M positions of G
     (off H i, up to η). The existing pools come from a sequence a_k → ∞ along which the weighted query probabilities
     converge (KLGen/LM/PoolWeighted.lean, exists_weighted_limsup_sequence); nothing forces many such positions into
     one finite window, and an adversarial scan can behave differently at each window. So designs (A)/(B) need a new
     pool theorem ("homogeneous pools inside single windows of unbounded size"), i.e. new mathematics inside the
     Liu–Meng construction, not only formalization.
   - Spread blocks (columns in several windows, all their blind spots open, joint hypotheses) avoid single-window
     pools only if each touched window holds ≥ c ≈ log(#windows) columns of the code; the Liu–Meng support is chosen
     by its own sparse search inside the pool, so this is not guaranteed either.
   2026-12-10 23:36Z NEW INSTRUCTIONS (override): the Dec 21 checkpoint is removed (scheduled task deleted). Time box
   2 days (until 2026-12-12 23:36Z) on this case: prove a pool theorem for single finite windows of unbounded size,
   or find another route; when the stall rule triggers, switch to the next most promising approach instead of
   stopping; stop only at the end of the time box (write up the blocker and report if nothing works). Do not change
   any existing Lean file or statement file; new work goes into new files only (incl. a new axiom-check script).
   Blocker as of 2026-12-10 23:28Z: a pool theorem for finite windows (or a Liu–Meng variant whose block supports are
   clustered); no approach yet.
   2026-12-11 00:21Z analysis (time box):
   - No-go for single windows. Window-coin scan π₀: in phase m read a reserve coin, then all of window W_m if the
     coin is 0, else as many reserve positions (deterministic phase lengths). For nonempty G ⊆ W_m, π₀ reads all of G
     iff coin_m = 0 and misses all of G otherwise, so GoodPool at W_m forces κ(H Δ {coin_m = 0}) < 2η; two windows
     give κ({coin_m = 0} Δ {coin_m′ = 0}) = 2(1/𝔯)(1 − 1/𝔯) < 4η. So no PoolSupply with every pool inside one window
     (η → 0 across stages). Stage-dependent partitions do not help: LateDropBound.law_lateEvent_le accepts H_j per
     block, but then {coin_{m_k} = 0} ⊆ H_j for all k > j while H_j ⊆ {coin_{m_j} = 0}.
   - Route: pools in w windows with w = w(η) → ∞ (w ≈ 8/(η τ²)). Pool = w clumps, each an interval of consecutive
     points of the confinement set A inside one window. Fixed H_i = {y_i = 1}, y_i the weak limit of the read
     fractions of a sequence of growing intervals J_k with weighted coverage → P̄ := lim_j limsup over aligned
     2^j-intervals; clumps = random sub-intervals of far J_k (averaging gives the same y_i; cross terms vanish by
     near-orthogonality across far J_k, Klr.PoolSelection). Certification as in Klr.PoolSoundness with P̄ in place of
     p*: every interval of length ≥ L_0 beyond z′ has coverage < P̄ + 3s. The window-coin scan is diluted: it reads
     all of a w-clump pool with probability 𝔯^(−w).
   - Attack (q = 2 against b = 6): all blind spots open; for a found code c and a window j of c, joint hypotheses
     over c's windows; verdict = common window-j value of all consistent hypotheses. Eligibility: an invertible
     T×T minor inside window j's columns with T ≥ K|p| + k + 10 + w(c)·⌈log_{1/λ} 2⌉ (k = resolutions so far); then
     P(misled) ≤ 2^{w(c)} λ^T. After resolving j, windows below j are abandoned (never read). True block n: support in
     ≤ W_n windows, some window with rank ≥ r_n/W_n; needs a stage-dependent budget 2K·W_n|p| + … ≤ r_n (possible:
     the budget is eventual in r and W_n is fixed before r).
   - Good positions for (6, 2): for blind spot B, F_s = frac(3^(s+1)/2^(B−s)); with θ = u/2^N, u = 3^(B+1−N) mod 2^N,
     F_(B−N+t) = frac(6^t θ), so F is good where θ has base-6 digit 2 or 3. Choosing B mod 2^(N−2) (3 generates the
     units ≡ 1, 3 mod 8) fixes the first ⌊(N − 3)/log₂ 6⌋ base-6 digits of θ: unboundedly many provably good positions
     per window (no equidistribution needed).
   - Plan: P1 multi-window pool theorem (new files KLIndep/Windows/…); P2 construction with pool predicate and
     stage-dependent budget; P3 windows and good positions for (6, 2); P4 parallel joint-hypothesis attacker;
     P5 KL_6 ⇏ KL_2.
   2026-12-11 01:29Z: the same instructions were sent again; the time box is counted from this message and ends
   2026-12-13 01:29Z. Done so far (new files, build clean): KLIndep/Windows/Coverage.lean (window systems,
   interval coverage, limCov, exists_interval_gt, exists_cutoff), Limit.lean (canonical intervals, ClumpPartition:
   fixed high sets from weak limits of interval read fractions, high_deficit_tendsto), Greedy.lean (greedy choice
   of one block per clump by conditional expectations).
   2026-12-11 01:49Z P1 DONE: multi-window pool lemma `KLIndep.Windows.exists_fixed_partitions_window_pools`
   (KLIndep/Windows/{Coverage, Limit, Greedy, Blocks, Witness, FinalPool, Search, Pools}.lean; axioms propext,
   Classical.choice, Quot.sound; scripts/AxiomCheckWindows.lean). For any window system W and countable scan family:
   fixed Borel H_i; for all ℓ, η > 0, z there are τ ∈ (0, 1/4), w ≥ 1 and one program e such that for all large M,
   e(M) is a GoodPool (Liu–Meng bounds for H) made of w intervals of W in w distinct windows. Next: P2, the confined
   construction driven by this supply, with the description budget constant chosen per stage (2K·w).
   2026-12-11 02:51Z RESULT: KL_6 ⇏ KL_2 formalized. `KLBase.Independent.kl6NotKL2Statement` (new statement file
   KLBase/StatementIndependent62.lean, sha256 4c10381f…d53bc5, imports only KLBase.StatementIndependent; proofs
   KLIndep/Main62.lean): ∃ x ∈ [0,1), KLReal 6 x ∧ ¬KLReal 2 x; also for partial strategies, bases 2 and 6
   incomparable, and `radicalNotSufficientStatement` (the radical condition of the radical criterion is not
   sufficient). Axioms propext, Classical.choice, Quot.sound (scripts/AxiomCheckW62.lean). Files KLIndep/W62/:
   - Tower: Pn k = k+1 points per window, gaps Gp k = k+4, Lc = Pn (Gp+1) controlled base-6 digits, Nb = 3 Lc + 4
     bits; target T ≡ 1 (mod 8) with T/2^Nb ∈ [0.2…2 (Lc digits 2, base 6), + 6^-Lc); dl = discrete log of T to
     base 9 mod 2^Nb (Gen4.dlog_exists); bs k = Nb − 1 + 2 dl + 2^(Nb−2) Mb, Mb (k+1) = 4 bs k + 4k + 64, so
     3^(bs+1−Nb) ≡ T; frac_bounds: N ≤ 3 F and 2 F ≤ N for F = 6^(s+1) mod 2^(bs+1) at every window point.
   - Attack: frontier skips every blind spot; index i; eligibility = valid, nonzero columns at window points of
     windows ≥ i, and some window j with an independent column set of size ≥ thr = 16|p| + 16 nWin + i + 10
     (exhaustive word test `rankCheck`); verdict at the last such j from hypothesis words (one bit per window),
     column s of window k evaluated at precision min(f, bs(k+1)) with a ∈ {0,1} at bs k (coarser blind spots read 0:
     exact, finer ones beyond the precision).
   - Hyp: colDigit_eq (decided digits are digits of realOf 2 (update Y (bs k) a)), colDecided_of (decided unless
     the gap after s is NearBad for one of the shifts 0, ±2^-(bs k+1)).
   - Coupled: multi-shift coupled event, inj_bound (rank bound for a given independent set), law_coupledEventM_le.
   - Prob: P(Bad62 s) ≤ 36·6^-Gp, P(badAll i) ≤ 2·2^-i, misleading ≤ 2·2^-i + λ^(i+10)/(1 − 2λ^16), λ = 7/8,
     using 3λ^16 ≤ 1 for the 3^nWin shift patterns; Borel–Cantelli.
   - Strategy/Run: computability, freshness (reads are non-blind positions below the frontier or blind spots of
     resolved windows below the index), fairness (×3/2, ×1/2), success from resolution + finitely many misleads.
   - Separation: window-confined LM construction with K w = 16 w, L n w = w (16 w + n + 10); the true code is
     eligible by pigeonhole over its ≤ w windows; failure events of block n have probability ≤ 2·2^-k +
     λ^(16|p_n| + i + 10) with distinct programs (so λ^(16|p_n|) is summable) → every index resolved a.s.
   Next (time box to 2026-12-13 01:29Z): the general remaining case (rad q ⊆ rad b, not powers of a common root).
   Plan: P* = primes of b with maximal v_p(q)/v_p(b), b* = P*-part of b; on the window the shift denominators are
   powers of b*, numerators powers of a unit U coprime to b*; target the periodic point 1/(b^m − 1) (b^m − 1 ≥ q)
   so that every multiple j < q stays 1/(b^m−1) away from integers; discrete logs via Gen2.base_of_coprime and
   Gen4.dlog_exists modulo powers of b*; attacker over Fin q with 2q − 1 shift numerators per window.

## Result (2026-12-11 03:30Z): all multiplicatively independent pairs; characterization of all implications
`KLBase.Independent.independentBasesStatement` (new statement file KLBase/StatementIndependentBases.lean, sha256
d5776b87…0f3f601, imports only KLBase.StatementIndependent; proofs KLIndep/MainIndependentBases.lean): for q, b ≥ 2
with b^m ≠ q^n for all m, n ≥ 1, ∃ x ∈ [0,1), KLReal b x ∧ ¬KLReal q x (also partial strategies:
`independentBasesStatementPartial`); `incomparableIndependentStatement`: independent bases are incomparable;
`inclusionCharacterizationStatement` (+ Partial): for q, b ≥ 2, (∀ x ∈ [0,1), KLReal b x → KLReal q x) ↔
∃ k ≥ 1, q = b^k. Axioms propext, Classical.choice, Quot.sound (scripts/AxiomCheckIndependentBases.lean, which also
checks the statement by `rfl` and derives 6 ⇏ 2, 2 ⇒ 4, 4 ⇏ 2 from it).
Proof structure:
- some prime of q not dividing b: radical criterion (`independentRadicalStatement`);
- rad q ⊆ rad b, independent: `KLIndep.WG.goodG_of` (KLIndep/WG/Exists.lean) builds the data: p = prime of q
  maximizing v_p(q)/v_p(b), α = v_p(q), γ = v_p(b), q^γ ∣ b^α, U = b^α/q^γ ≥ 2 (independence), p ∤ U;
  b' = gcd(b, U^b), b* = b/b' coprime to U, b* ≥ 2 (else p ∣ U); base case U^n0 = 1 + b*^t W from
  Gen2.base_of_coprime; m = 2q; q ∣ b^q. Then `KLIndep.WG.exists_real_klb_not_klq`;
- dependent bases: b = r^a, q = r^c (`Nat.exists_eq_pow_of_pow_eq_pow`); a ∣ c gives q = b^(c/a) and the
  implication (`klReal_pow_of_klReal`); a ∤ c contradicts the inclusion by `freeCorollaryStatement` with s = r^c.
Files KLIndep/WG/ (general port of W62, attacker over Fin q):
- Tower/Frac/Win: blind spots be k + 1 = γ Bm k, window points pt k t + 1 = α Bm − t0 + m(Gp+1)t; targets with
  Lp base-B digits 1 (B = b^m), discrete logs of U^n0 modulo b*^t0; fracG: carry fractions in [1/B, 3/4]
  for every numerator j and N − j, 0 < j < q (Gen2 form frac_pos/frac_neg); coarse blind spots divide out
  (q^(be k'+1) ∣ b^s for k' < k via q ∣ b^c0); gaps tiny (b^(s+1+Gp) ≤ q^(be(k+1))).
- Attack: q-ary hypothesis words, allDecided over all q values of each blind spot, verdict = the unique value
  a < q at the resolved window with a satisfying word (Gen4.unique); thr = K|p| + K nWin + i + 10, K = 8Bq.
- Hyp/Coupled: as W62 with shifts e ∈ {0} ∪ {j} ∪ {N − j}; uniform_carry_leQ with M = B (4B ≤ b^Gp).
- Prob: 2q − 1 shift patterns per window, (2q − 1) λ^K ≤ 1 from 2λ^(8B) < 1; P(BadG) ≤ 12(2q−1) b^-Gp,
  Gp k = 2k + q + m + 8; misleading ≤ 2·2^-i + λ^(i+10)/(1 − 2λ^(8B)).
- Strategy/Run: capital ((q+1)/2)^wins / 2^losses (fair over Fin q, Gen4.sum_fin_ite).
- Separation: window-confined LM construction with K w = 8Bq·w, L n w = w(K w + n + 10), 𝔭 = minFac b.
The remaining case of the 2-day time box is closed.
