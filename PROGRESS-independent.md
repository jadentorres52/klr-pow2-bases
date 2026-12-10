# PROGRESS — independent bases (2 vs 3)

## Base point
- Tag `v2-audited` does not exist on origin (no tags at all). Branch `independent-bases` was cut from
  `ce52fcf` (main, "Merge pull request #2 from jadentorres52/audit-v2"), taken as the audited v2 state.
  `KLBase.combinedStatement` is at KLBase/Combined.lean:41.

## Blocker
- No Lean toolchain. The session's network policy refuses `release.lean-lang.org` (toolchain downloads);
  Mathlib's cache host is `cache.mathlib.org` (Cache/Requests.lean at the pinned rev). Both must be allowed
  before Phase 0 or Phase 5 can compile. No Lean has been written or built on this branch.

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
- Not yet read: arXiv:2610.13585 ("How far is KL randomness from ML randomness?", Oct 2026).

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

## Next steps
1. Phase 3: write the stage argument with the stopped-capital potential; settle how n_i is described and
   whether the late-read event can be bounded under the final measure (Liu–Meng use κ and Lemma 3 for this).
2. Phase 0 once Lean is available: expansions, KL_b/ML_b on reals, baseView agreement, free corollary.
3. Formalise Lemma C (Walsh expansion over the row space; interval integrals of Rademacher products).
