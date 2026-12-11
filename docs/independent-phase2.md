# Independent bases 2 and 3: Phase 2 experiments and the lemmas they suggest

Branch `independent-bases`. Scripts in `scripts/independent/`; raw data in
`scripts/independent/out/*.json`. Every number below is exact up to float64
rounding of exact integer sums (all sums are integers below 2^53).

## Setup

`crossbase.py` builds the joint law of binary digits 1..N and ternary digits
1..M of a uniform x in [0,1) from the common refinement of the grids
2^-N·Z and 3^-M·Z. Lengths are scaled by 2^N·3^M, so every atom has integer
length; since gcd(2^N, 3^M) = 1 there are exactly 2^N + 3^M − 1 atoms
(N = 20, M = 12: 1,580,016 atoms). Digit i of base b is floor(b^i x) mod b.

Two directions:

* **A** (for "base 3 ⇏ base 2"): a rank-r parity system B·b_S = s on a band S
  of binary positions; a ternary reader.
* **B** (for "base 2 ⇏ base 3"): a rank-r system over Z/3 on a band of ternary
  positions; a binary reader.

Matrices are random with full rank on the finest r columns. "Info" at a
step is the expected information (bits) an informed bettor gains on the next
digit, i.e. log2(base) − H_ρ(next | transcript); it is the expected log-capital
gain of the Kelly bettor that knows the constraint.

## Findings

**F1. Prefix reader (E1, both directions).** The total info is the rank:
0.987, 1.979, 2.978, 3.978, 5.978 bits for r = 1, 2, 3, 4, 6 (A), and
r·log2 3 within 0.05 bits (B). It peaks at the digits that overlap the band.
Below the band the info decays by a factor 3 per ternary digit (A) or 2 per
bit (B), and the worst-case bias never vanishes: some transcripts always
straddle a band boundary and leave the next digit forced. There is no exactly
fair regime, only a regime where forced transcripts have small probability.

**F2. Coarse-side decorrelation: improved bound (proved, see Lemma C).** The
sketch's factor 2^r − 1 can be replaced by r. Measured distortion
max_C |ρ(C)/λ(C) − 1| over prefix cylinders, against r·2^{1−g} (A) and
4r·2^{−g} (B): the largest ratio is 0.86 (A) and 0.95 (B) over all runs.
The largest ratio measured/2^{1−g} in each run lies between 0.67 and 1.6 for
r = 1..6, so even the factor r is not visible in the data.

**F3. Two-sided reads (E2, A).** Reading ternary digits 1..a and b..12 only:
distortion ≤ r·2^{1−g} + 2^{1−g′} in all 132 cases where the bound is
below 1 (largest ratio 0.57), with g′ = (b−1)·log2 3 − f the fine gap
(f = finest band bit). Fine-only reads decorrelate far faster than 2^{−g′}
(2.4·10^-7 at g′ = 6.4): they skip every coarse digit, which is the
equidistribution regime (F5).

**F4. Coarse-digit leakage (E3).** Skip a set K of u coarse digits, read
everything else, bet on K. In A, the info on K is close to min(u·log2 3, r): for
r = 6 it is exact for u ≤ 2 and within 0.27 bits for u = 3, 4; for r ≤ 3 it
falls short by up to 0.9 bits. It does not depend on how far above the band K
lies: with r ≥ 4, skipping t_1 alone gives 1.585 bits, the same as skipping
t_7 just above the band. In B the same holds with exceptions caused by the 2-adic
structure of the shifts (r = 1, skipping bits 1..3: 0.62 of 1.585 bits).

**F5. Syndrome equidistribution (E4, E4′).** Read every digit except a skip
set K of u coarse digits; measure the total variation between the syndrome's
conditional law and uniform.
* K = {1..u} (the u coarsest digits): TV collapses once 3^u passes 2^r, e.g.
  r = 6: 0.52, 0.106, 0.0027, 0.0011 for u = 3, 4, 5, 6 (3^u/2^r = 0.42 .. 11).
* Arbitrary K ⊂ {1..7}: the worst set is much worse than the coarsest set
  (r = 6, u = 5: worst 0.44, median 0.060, coarsest 0.0027), but every set
  has TV ≤ 0.022 at u = 6 (3^u/2^r = 11.4) and ≤ 10^-4 at u = 7.

**F6. Leaked-digit bets across syndromes (E5, A).** λ is the average of the
ρ_s over all 2^r syndromes s, so corr_s = ρ_s(t_K = g) − 1/3 averages to
exactly 0 for every guessing rule g (measured: |mean| < 10^-13).
* A guess unrelated to the constraint: corr_s has standard deviation
  0.0025–0.0057 across syndromes.
* A guess that targets a set of syndromes of density φ wins on that set,
  close to the prediction (1/3)·((1 − (1 − φ)^3)/φ − 1):
  φ = 7/8 gives +0.038 to +0.048 against a prediction of +0.047 on 7/8 of the
  syndromes, and about −1/3 on the rest.
* Consequence: no bound of the form "for most syndromes every strategy gains
  little" can hold. Leakage must be controlled by choosing the syndrome
  against the strategies, as Liu–Meng choose theirs.

**F7. Reading orders against a sparse candidate list (E6, both directions).**
48 candidates per run (random supports in a pool, random systems and
syndromes). The footprint of a position is the average over candidates of the
probability that the next digit is near-forced (max conditional probability
≥ 0.9) when it is read.

| order | A: total info | A: max footprint | B: total info | B: max footprint |
|---|---|---|---|---|
| prefix | 1.89 | 0.12 (spread over t_8..t_12) | 3.15 | 0.40 (spread over bits 9..16) |
| band-first | 1.89 | 0.56 (at t_3) | 3.15 | 0.89 (at bit 6) |
| random | 1.89 | 0.38 (at t_7) | 3.15 | 0.89 (at bit 12) |

The total information is the same for every order (chain rule). The band-first
order moves all of it onto the few coarse digits read last, and the same
coarse digit is near-forced for most candidates. Sparsity of the candidate
list over positions does not touch this, as the brief predicted.

## Lemmas

**Lemma C (coarse decorrelation; proved).** Let the binary band have a rank-r
system that is invertible on its finest r positions c, c+1, …, c+r−1, and let
ρ_s = λ(· | B·b_S = s). For every set C that is a union of n intervals,

  |ρ_s(C) − λ(C)| ≤ 2·n·r·2^{−c}.

For a cylinder of ternary digits read down to depth m (n ≤ 3^m·λ(C)) this
gives |ρ_s(C)/λ(C) − 1| ≤ r·2^{1−g} with g = c − m·log2 3.

*Proof.* 1_{B b_S = s} = 2^{−r} Σ_{u ∈ F_2^r} (−1)^{u·s} w_{uB}, and
λ(B b_S = s) = 2^{−r}, so ρ_s(C) − λ(C) = Σ_{u≠0} ±∫_C w_{uB}. Row-reduce B to
[A | I_r] on the finest r columns; then the character w_T for the combination
of rows U ≠ ∅ has finest position c + max U − 1, and 2^{k−1} sets U have
max U = k. On any interval, ∫ w_T has absolute value at most 2^{1−i_max(T)}:
w_T has mean zero on each dyadic interval of length 2^{1−i_max}, and on such an
interval its running integral stays within 2^{−i_max} of 0, so the two partial
end pieces contribute at most 2^{1−i_max}. Summing,
Σ_{T≠0} 2^{1−i_max(T)} = 2·Σ_k 2^{k−1}·2^{−(c+k−1)} = 2r·2^{−c}. ∎

*Direction B (proved the same way).* For a Z/3 system invertible on ternary
positions c..c+r−1 and C a union of n intervals,
|ρ_s(C) − λ(C)| ≤ 4·n·r·3^{−c}. A character with finest position j
integrates to at most 2·3^{−j} over any interval (its running integral on one
triadic period traces an equilateral triangle of side 3^{−j}), and
2·3^{k−1} characters have finest pivot k.

Effect: with the factor 2^r − 1 a block needed a coarse gap of more than r
bits; with the factor r a gap of log2 r + O(1) bits suffices.

**Lemma Q0 (equidistribution when the coarsest digits are skipped; proved).**
Let the band have width w and rank r. Given any values of all ternary digits
except t_1..t_u, the syndrome is within total variation 2^{r/2+w−1}·3^{−u}
of uniform.

*Proof.* Given the other digits, x = y + k·3^{−u} with k uniform in
[0, 3^u). Each w_T is periodic with period P = 2^{1−i_min(T)} and has at most
2^{w} constant pieces per period. Since 2 is invertible modulo 3^u, the points
y + k·3^{−u} form a uniform grid of 3^u points modulo P, so the average of w_T
over them is within 2^w·3^{−u} of its integral, which is 0. Then
TV ≤ ½·(Σ_{T≠0} a_T²)^{1/2} ≤ ½·2^{r/2}·2^w·3^{−u} by Parseval over the
syndromes. ∎ (The data say the threshold is near 3^u ≈ 2^r, so the factor
2^w is loose.)

**Lemma S (syndrome averaging; exact).** If the block supports are disjoint,
λ(· | E_1(s_1), …, E_{j−1}(s_{j−1})) is the average over s of
λ(· | E_1(s_1), …, E_j(s)), for every event.

*Use.* Choose s_j to minimise Φ_j = Σ_{e≤j} ρ_j(max_{t≤n_j} X^e_t ≥ K_e), where
X^e is the capital of the e-th ternary strategy and
K_e = 2^{e+1+Σ_{i<e} r_i}, so that Ville's inequality gives
ρ_{e−1}(sup X^e ≥ K_e) ≤ 2^{−e−1}. By Lemma S, Φ never increases from one stage
to the next, except by the new strategy's term and by the late-success
probabilities in the window (n_{j−1}, n_j]. This controls every gain made
before the horizon, whatever its source: forced, leaked or merely biased
digits. No cross-base estimate enters this step. Two problems remain:
1. The ML test needs a short description of s_j, which forces a finite
   horizon n_j. This is why Liu–Meng work with horizons.
2. The late increments. A hitting probability is not stable under fair
   continuation: a strategy at capital K/2 at the horizon still reaches K with
   probability 1/2. So the potential should be the stopped-capital proxy
   E[min(1, X_{τ∧n}/K)] (τ = first time X ≥ K), which fair continuation does not
   increase. Its late increments are then bounded by the multiplicative
   distortion sup |dρ/dλ − 1| of the law of the post-horizon reads.
   Lemma C and F3 give such bounds when the post-horizon reads stay a gap away
   from the band on both sides. Two exceptions need separate control:
   * the event that a digit of block i's window (every ternary digit from
     position 1 down to the band plus Δ_i) is read after the horizon n_i. Its
     probability tends to 0 as n_i grows, because the window is finite;
   * fine reads that meet a boundary-straddling transcript. Conditioning on a
     syndrome of probability 2^{−r_i} costs a factor 2^{r_i}, so the fine gap must
     satisfy Δ_i ≥ r_i + i + O(1). That is a gap growing with the rank, as the
     brief anticipated.
   If the window argument goes through, transcripts that leave window digits
   unread forever need no separate equidistribution estimate, because after
   the horizon only fine digits are read. Conjecture Q below is the fallback if
   the late-read event cannot be made small with a short description of n_i.

**Conjecture Q (equidistribution for arbitrary skip sets).** There are
θ < 1 and C such that for every set K of u ternary positions coarser than the
band, and any values of the other digits,
TV(syndrome, uniform) ≤ C·2^{r/2}·θ^{u − r·log_3 2}.
Evidence: F5 (all 127 nonempty subsets of {1..7}, r = 2, 4, 6). Route: expand
w_T in exponentials. Averaging e(ℓx) over the skipped digits gives the product
Π_{j∈K} (1/3)|1 + e(ℓ3^{−j}) + e(2ℓ3^{−j})|. This is the Riesz-product structure
of Cassels (1959) and Schmidt (1960): the product is small unless ℓ·3^{−j} is
close to an integer for most j ∈ K, and for ℓ near 2^a·m that asks for many
zero ternary digits of 2^a·m in the positions of K.

**Conjecture F (fine side).** For reads that include every digit coarser
than the band, the expected info on digits finer than the band by g′ bits is
at most C·2^{−g′} (A: factor 3 per ternary digit; B: factor 2 per bit in E1).

## What this means for Phases 3 and 4

* The pre-horizon part of the stage argument needs no sparsity and no
  cross-base lemma once syndromes are chosen against a Ville-type potential
  (Lemma S). Whether a candidate list is needed at all is open. With a
  canonical matrix on a fixed band only the syndrome is chosen, and its
  description is the header plus an argmin.
* Leakage (F4, F6, F7) cannot be bounded by sparsity or by "most syndromes".
  Before the horizon it is paid for through the syndrome choice. After the
  horizon it has to be excluded through the window horizon (problem 2 above).
* Next target (Phase 3): make problem 2 precise, with a short description of
  n_i (header of O(i) bits: the stage-(i−1) probability of a late window read
  to precision 2^{−i}). Then prove the multiplicative post-horizon bound from
  Lemma C and its fine-side counterpart. Conjecture Q, an exponential-sum
  estimate of Schmidt type, is the fallback.
