# Blind-spot recognition: KL randomness in bases 2 and 3 is incomparable (proof plan)

Status (2026-12-10): mathematical argument with numerical support (E7, E8). The probabilistic lemmas
below still need complete proofs; nothing here is formalized yet. If the lemmas hold, this answers
Kjos-Hanssen's Remark 11.10 for 2 and 3 in both directions. With the repository's dependent-base
theorem, it answers his Question 11.9 for every pair (b, b′) in which b′ has a prime factor not dividing b.

## Statement

**Theorem A.** Let b, b′ ≥ 2 and suppose some prime factor of b′ does not divide b. There is a real
x ∈ [0,1) whose base-b expansion is KL-random while its base-b′ expansion is not.

Instances: (b, b′) = (2, 3) and (3, 2). So KL randomness in base 2 and in base 3 are incomparable.
More instances: (4, 3), using Kjos-Hanssen's measure ρ′ or the base-4 Liu–Meng measure, and (2, 6).

The measure is the b-ary Liu–Meng block law, which the repository already constructs over `Fin 𝔯`
(`KLGen.ConfinedStageConstruction.exists_sequence` with `KLGen.BlockRandomness`):

* disjoint affine blocks E_j = {B_j·X|S_j = s_j} over Z/𝔭, with 𝔭 a prime dividing b. Their supports
  S_j are confined by a pool-supply predicate, which we may use to make them sparse;
* ρ is uniform on the solution set inside each support, with independent uniform digits elsewhere;
* ρ-a.e. X is KL-random in base b (Liu–Meng; the repository proves it for 𝔯-ary digits);
* for every n there is a program p and an affine code c ∈ `AffineDescription.run p` with
  2|p| + n + 1 ≤ rank c and event c = E_n.

Nothing about base b′ entered the construction. The point is that base b′ sees the blocks anyway.

## Why base b′ can exploit the blocks

Changing a base-b′ digit at position β moves the real by d·b′^{−β}, with 0 < |d| < b′. When b′ has a
prime factor not dividing b, this amount has an infinite, purely periodic base-b expansion. Adding it
therefore scrambles every base-b digit finer than about β·log_b b′, through the carries. A reader that
has seen every base-b′ digit except one, the *blind spot* β, knows the real up to b′ hypotheses
x_0, …, x_{b′−1}. Their deep base-b digits differ pseudo-randomly. A block that x satisfies is
satisfied by the wrong hypotheses only with probability about 𝔭^{−r} each (Lemma D).

In base b itself the trick fails: changing one base-b digit changes no other digit, so a blind spot
carries no information about the block. That is what Liu–Meng's sparsity exploits, and the same
locality explains why base b^k is safe (Kjos-Hanssen, Prop. 1.2). This is F4/F7 of
docs/independent-phase2.md seen from the attacker's side: leakage is scale-free and cannot be diluted by
sparse candidate lists.

The reader does not know which block constraints hold, but it can recognize them. The ML test that
every support point fails enumerates the block systems through short programs. A reader that waits,
reading other digits at no stake, eventually sees the true system appear. The system is consistent with
exactly one hypothesis, and only then does the reader bet on the blind spot. Waiting costs nothing,
because a KL strategy may postpone any query indefinitely while it reads elsewhere.

## The strategy (base b′, total computable)

State, recomputable from the transcript: the frontier F (every b′-position ≤ F except the blind spot β
has been read), β, the number k of resolutions so far, and the capital.

At step n:
1. Run `AffineDescription.run` for n steps on all inputs of length ≤ n. Keep the valid codes c from
   inputs p with rank c ≥ 2|p| + θ_k, where θ_k = k + 10.
2. For each kept code c, and each v < b′, test whether the hypothesis x_v (transcript, with digit v at
   β) is *decided* by the transcript on the support of c. Here decided means the b′-cylinder of x_v at
   depth F lies inside a single base-b cylinder at the support's finest position. If some code has all
   hypotheses decided and is satisfied by exactly one of them, v*, then *resolve*: query β with half the
   capital on v* at fair odds. Set k ← k + 1, put the new blind spot at β ← F + 1, and continue the
   frontier past it.
3. Otherwise query F + 1 (skipping β) with zero stake.

Every step queries a fresh position. Queries and capital are computable functions of the transcript.
A correct resolution multiplies the capital by 1 + (b′ − 1)/2 ≥ 3/2; a wrong one halves it.

## Analysis under ρ

*Correct resolutions.* A code whose event contains x is satisfied by the true hypothesis. If it singles
out one hypothesis, that hypothesis is the true one. So only *misleading* codes, with x ∉ E(c) and
exactly one wrong hypothesis in E(c), can cause an error.

*Errors are finitely many (Lemma F).* Each code is examined during at most one blind-spot epoch: once
the frontier has passed its support with blind spot β, later blind spots lie below that support. By
Lemma F and the description budget,
  P(error at resolution k) ≤ Σ_{ℓ} 2^ℓ · (b′ − 1) · C·𝔭^{−α(2ℓ + θ_k)},
which is summable in k when α·log2 𝔭 > 1/2. By Borel–Cantelli, ρ-a.s. only finitely many resolutions
are wrong.

*Resolutions happen infinitely often (Lemma D).* Fix an epoch with blind spot β. Infinitely many
blocks lie below β. Block j's program halts at some finite time, the frontier eventually passes its
support, and by Lemma D it singles out the true hypothesis with probability ≥ 1 − (b′ − 1)·C·𝔭^{−r_j}
− (boundary terms), nearly independently across blocks. So every epoch ends ρ-a.s.

Therefore the capital tends to infinity ρ-a.s. The base-b′ expansion of ρ-a.e. x is not KL-random,
while its base-b expansion is KL-random by Liu–Meng. ∎ (modulo the lemmas)

## Lemmas to prove

Write δ = d·b′^{−β} (0 < |d| < b′), and let x + δ be computed mod 1.

* **Lemma T (triangular bijection; elementary).** Fix every base-b digit outside a finite set S. Then
  the map from the digits of x on S to the digits of x + δ on S is a bijection. It is triangular:
  process S from finest to coarsest; the carry into a position depends only on finer digits.
  Consequently, if x's digits on S are uniform given the digits outside S, so are those of x + δ.
  For a code whose support avoids every block support, P_ρ(x + δ ∈ E(c)) = 𝔭^{−rank c} exactly.
* **Lemma C2 (carries).** Assume the free gap below each position of the block supports has length
  ≥ g. Then the carries of x + δ at those positions are, up to total variation O(|S|·b^{−g}),
  independent Bernoulli(φ_z) with φ_z = frac(b^z·δ). Binary case: carries form a Markov chain that
  resets at every free position where x and δ agree, an event of probability 1/2.
* **Lemma E (equidistribution of φ_z).** When b′ has a prime factor not dividing b, the values
  frac(b^z δ) run through the residues (b^z d mod b′^β)/b′^β. A fixed proportion of these lie in
  [η, 1 − η], uniformly over positions spread on a support with large gaps. For b = 2, b′ = 3 the
  residues are equidistributed because 2 is a primitive root modulo every 3^β.
* **Lemma D (distinguishability).** From C2 and E, B_j·carry is anti-concentrated: each nontrivial
  character has absolute value ≤ Π_{z ∈ supp(uB_j)} |1 − (1 − ω)φ_z| ≤ (1 − c)^{w(uB_j)}. Liu–Meng's
  random matrices have minimum distance of order r²; on a smaller distance only the constant c changes.
  Hence P_ρ(x + δ ∈ E_j) ≤ 𝔭^{−r_j}(1 + o(1)).
* **Lemma F (misleading codes).** For every valid code c, P_ρ(x + δ ∈ E(c)) ≤ C·𝔭^{−α·rank c}, with
  α·log2 𝔭 > 1/2. Combine T on the part of the support outside the blocks with C2/D on the part inside.
  The worst case is a code that reuses a block's support and matrix with a different syndrome. There D
  gives 𝔭^{−r_j}(1 + o(1)) for each fixed syndrome.

## Proofs of Lemmas T, C2 and D

Positions are 1-indexed: digit_n(y) = ⌊bⁿy⌋ mod b.

**Lemma T.** Fix every base-b digit of x outside a finite set S. For t ∈ (Z/b)^S let x_t be the real
with digits t on S, and let y_t = x_t + δ mod 1. Then for s ∈ S,
  digit_s(y_t) = (t_s + δ_s + A_s + κ_s(t_{s′} : s′ ∈ S, s′ > s)) mod b,
where δ_s = digit_s(δ), A_s depends only on the fixed digits, and κ_s ∈ {0,1} is the carry
1[frac(b^s x_t) + frac(b^s δ) ≥ 1]. In particular t ↦ (digit_s(y_t))_{s∈S} is a triangular bijection.
*Proof.* ⌊b^s(x_t + δ)⌋ = ⌊b^s x_t⌋ + ⌊b^s δ⌋ + κ_s. Modulo b, ⌊b^s x_t⌋ ≡ t_s + (fixed digit terms),
because the digits t_{s′} with s′ < s enter with factors b^{s−s′}, which are multiples of b.
frac(b^s x_t) involves only digits finer than s. Subtracting the integer ⌊x_t + δ⌋ changes no digit.
Invert from the finest position of S to the coarsest. ∎

**Lemma C2 (coupling).** Let z_1, …, z_m be positions whose gaps G_i = {z_i+1, …, z_i+g} are pairwise
disjoint, with digits on ∪G_i i.i.d. uniform and independent of all other digits. Put
U_i = Σ_{k≤g} x_{z_i+k} b^{−k} and κ′_i = 1[U_i + φ_i ≥ 1], where φ_i = frac(b^{z_i}δ). Then the κ′_i
are independent, κ′_i is Bernoulli(φ′_i) with |φ′_i − φ_i| ≤ b^{−g}, the κ′_i are independent of every
digit outside ∪G_i, and P(κ_i ≠ κ′_i) ≤ b^{−g}.
*Proof.* frac(b^{z_i}x) = U_i + b^{−g}R_i with R_i ∈ [0,1). The two carries differ only when
U_i ∈ [1 − φ_i − b^{−g}, 1 − φ_i), which has probability ≤ b^{−g} because U_i is uniform on a grid of
mesh b^{−g}. Each κ′_i is a function of the digits in G_i alone. ∎
So the true carries are within total variation m·b^{−g} of independent Bernoulli(φ_i) variables that
are independent of the block digits.

**Lemma D.** Let block j have support S_j (each position with a free gap of length g below it) and
matrix B_j of rank r over Z/𝔭, and let x ∈ E_j. Then
  P_ρ(x + δ ∈ E_j) ≤ 𝔭^{−r} + max_{u≠0} Π_{s ∈ supp(uB_j)} |1 − φ_s + φ_s ω^{(uB_j)_s}| + |S_j|·b^{−g},
where ω = e^{2πi/𝔭}.
*Proof.* Addition with carry gives digit_s(x+δ) = digit_s(x) + δ_s + κ_s mod b, and 𝔭 | b, so
B_j·digit_{S_j}(x+δ) = s_j + B_j(δ_{S_j} + κ_{S_j}) mod 𝔭. Replace κ by κ′ (Lemma C2) and expand
1[B_j κ′ = −B_jδ] in characters of (Z/𝔭)^r. ∎
With φ_s ∈ [η, 1 − η] at every support position, each factor is ≤ 1 − c·η, so the middle term is
≤ (1 − cη)^{d_min(B_j)}.

**Lemma F (class codes).** Notation: A is the allowed position set of the design below; every block
support lies in A, and distinct points of A are at least g apart, so the gap G_s = {s+1, …, s+g} of a
point s ∈ A contains no point of A. Let K be the set of unread reserved digits strictly above the
code's coarsest position. Before using a code, the attacker reads at zero stake every reserved digit
that the code's support straddles. Let Δ = Σ_{i∈K} e_i·3^{−ρ_i} ≠ 0. For a code c = (S′, B′, s′) with
S′ ⊂ A and rank r′ over Z/𝔭,
  P_ρ(x + Δ ∈ E(c)) ≤ 𝔭^{−r′}·(1 + |S′|·𝔭·b^{−g} + Σ_{u≠0 aligned} (1 − c_η)^{|supp uB′|}),
where u is *aligned* when uB′ restricted to each block support is (the restriction of) a vector in
that block's row space, and vanishes on the free points of S′. Since u ↦ uB′ is injective, the
number of aligned u is at most Π_j 𝔭^{r_j} over the blocks meeting S′. Each aligned uB′ has support of
size ≥ d_min(B_j) for some j.
*Proof.* (1) By Lemma T, digit_s(x+Δ) = x_s + Δ_s + κ_s mod b on S′. (2) Couple κ_s to
κ′_s = 1[U_s + φ_s ≥ 1], with U_s built from G_s. The U_s are independent and uniform, and independent
of all digits at points of A, whether block or free. (3) Then
E[ω^{w·(x+Δ+κ′)}] = ω^{w·Δ}·E[ω^{w·x_{S′}}]·Π_s E[ω^{w_s κ′_s}] for w = uB′. The middle factor is 0
unless u is aligned, in which case it has modulus 1. Each carry factor is ≤ 1 − c_η, because φ_s(Δ) ∈ [η, 1−η]
by the design. Expanding the indicator of B′y = s′ in characters gives the bound for the coupled
event. (4) On {κ_s ≠ κ′_s}, which has probability ≤ b^{−g}, the r′ − 1 constraints of B′ not pinned
by s still hold with probability ≤ 𝔭^{−(r′−1)}(1 + …), by the same computation on S′ ∖ {s}. ∎
With d_min(B_j) ≥ r_j²/4 and r_j ≫ 1/c_η, the aligned sum is ≤ Σ_j 𝔭^{r_j}(1 − c_η)^{r_j²/4}, which is tiny.
Summing over the wrong shifts (≤ 3^{|K|}) and over class codes from programs p with
rank ≥ 2|p| + θ_k gives ≤ 3^{|K|}·2·𝔭^{−θ_k}/(1 − 2/𝔭²), which is summable for θ_k = 2k + 10.

**Construction-side requirements found while checking F.**
* Minimum distance: the chosen block matrices need d_min(B_j) ≳ r_j². Random r × r² matrices satisfy this
  with probability ≥ 1 − 2^r·e^{−r²/8}. But `SparseCandidateList` only guarantees sparsity and rank under
  large masks, which control *most* candidates for each mask, not the chosen one's distance. So Lemma 4 needs
  a third verified property, which the same counting argument gives, and the effective
  construction must check it.
* Confined supply: PoolSupply must hold for A. The repository already contains the needed trick in
  `KLGen/ResiduePools.lean` (`exists_fixed_partitions_residue_pools`, used by `ResidueConstruction`).
  It adds an auxiliary scan rule (`residueScan`) that reads exactly the target residue class,
  `augmented` puts it in front of the protected rules, and `limsup_gt_half` / `eventually_residue`
  then force the weak-limit subsequence, hence every pool, into the class. Replacing `residueScan` by
  a scan rule that reads the points of A in increasing order (A is computable and infinite) should give
  PoolSupply for A by the same proof. Blocks may straddle windows; the zero-stake sacrifice rule above
  handles that.

## Removing the number theory from Lemma E (revised plan)

Lemma E as stated needs the binary digits of d/3^β to be non-degenerate at the positions of an
*arbitrary* support. For a single blind spot just above the block, that is a question about the digits
of powers of 2 in base 3, which nobody can prove. Two changes avoid it:

1. **Reserved blind spots on a tower.** The attacker fixes in advance a computable, very sparse set of
   ternary positions ρ_1 < ρ_2 < … (say ρ_{k+1} = 3^{3ρ_k}). It never reads them except to resolve,
   reads every other position in order, and treats all unread reserved digits above a block as the
   unknowns: 3^k hypotheses for a block in window k. A resolution reads one reserved digit whose value
   is the same in every consistent hypothesis. Each window has one fresh reserved digit, so there are
   infinitely many resolutions.
2. **Supports in nested residue classes.** We choose the measure, through the pool supply A of
   `exists_sequence`. Let window k be the binary positions in [1.58ρ_k + g, 1.58ρ_{k+1} − g), and let
   A = ∪_k {z in window k : 2^z ≡ u_k (mod 3^{ρ_k})}, with units chosen nested, u_{k+1} ≡ u_k
   (mod 3^{ρ_k}). Points of window k are spaced P_k = 2·3^{ρ_k−1} apart (2 is a primitive root mod every
   3^m), and the tower makes ρ_{k+1} ≫ P_k, so each window holds very many of them. Nesting gives
   2^z ≡ u_k (mod 3^{ρ_k}) for every z ∈ A in window ≥ k. A block may therefore straddle windows. For a shift Δ_e = Σ_{i≤k} e_i·3^{−ρ_i} (e ≠ 0, |e_i| ≤ 2), every support position has the
   *same* carry probability φ(e) = frac(u_k·N_e/3^{ρ_k}) with N_e = Σ e_i 3^{ρ_k − ρ_i}. Choose u_{k+1}
   among the lifts u_k + 3^{ρ_k}t. Combinations not involving ρ_{k+1} keep their value, while those
   involving it move along a grid of mesh 3^{ρ_k − ρ_{k+1}}, so for each one at most a fraction ≈ 2η of
   the lifts is bad. With η_k = 5^{−k}/4, a good nested choice exists at every level. The only arithmetic used is that 2 is a primitive root mod 3^m (it is mod 9, hence mod all
   3^m).
   Direction 3 ⇏ 2: use binary reserved digits and ternary blocks. 3 generates the index-2 subgroup of
   (Z/2^ρ)^× (units ≡ 1, 3 mod 8), which is still large enough for the counting.

What remains to check for this design:
* PoolSupply for the confined supply. The supply must produce good pools of every large size M inside A n.
  Take A n = ∪_{k ≥ k(n)} (window k ∩ class_k) and let the pool program put each pool inside a single
  window large enough for M. This needs the computable-pool construction (Lemma 3) on an arbitrary
  infinite computable set of positions, which the existing proof should allow; not yet checked.
* Lemma F with characters. For a code c = (S′, B′, s′) and w = uB′, the character of the shifted point is
  (−1)^{w·δ}·E[(−1)^{w·x_{S′}}]·E[(−1)^{w·carries}], up to O(|S′|·2^{−g}) from carry chains crossing
  gaps. The middle factor vanishes unless w is zero on free positions and its restriction to each
  block support lies in that block's row space. Then the support of w has weight ≥ d_min(B_j), of order
  r_j², and the carry factor is ≤ (1 − 2η)^{d_min}. So
  P(x + δ ∈ E(c)) ≤ 𝔭^{−rank c} + (1 − 2η)^{d_min} + O(|S′|2^{−g}).
  The second term occurs only for codes aligned with a block, at most 2^{(r_j − θ)/2} per block, so the
  sum over codes converges once r_j ≫ 5^{k}. Liu–Meng's candidate matrices need a minimum-distance
  bound; Lemma 4's rank-under-masks property is close to this but not the same, so this is to be checked.

## Numerical evidence (exact engine, scripts/independent)

* E3: with r ≥ 4, a single skipped coarse ternary digit is determined by the block given all other
  digits (1.585 bits), however far above the band it lies.
* E7 (thin blocks, 6 contiguous bits): the true block singles out the true hypothesis with probability
  0.69–0.95 (rank 4), 0.95 (rank 6), plus about 5% boundary cases. Random false systems mislead with
  probability ≈ 2·2^{−r′} on average.
* E8 (spread supports, 8 positions over bits 5..17): distinguishability 0.56–0.81 for r = 3..5.
  Random false systems mislead with probability 0.8–1.3 × 2·2^{−r′}. The most misleading derived
  syndrome on the true support reaches 0.23 at r = 5: small supports with few gaps concentrate the
  carries, as Lemma C2 predicts. Lemma D needs gaps and rank, which the pool supply provides.

## What this changes in the plan

* Phase 4 as briefed cannot work in either direction. In "base 3 ⇏ base 2", binary parity blocks with
  short descriptions are exploitable by ternary strategies, and symmetrically for Z/3 blocks against
  binary strategies. The obstruction is exactly the coarse-digit leakage of Phase 3, which the
  attacker can turn into a win by waiting for the ML test.
* The separation comes from the existing constructions plus this attack: the binary measure gives
  KL₂ ⇏ KL₃, and the ternary measure from KLGen/LM with 𝔯 = 𝔭 = 3 gives KL₃ ⇏ KL₂.
* Formalization needs: the real-number layer (Phase 0); the attack strategy as a `Strategy`; Lemmas
  T, C2, E, D, F; and a Borel–Cantelli argument on top of `exists_sequence`.
* Still open after Theorem A: pairs where every prime of b′ divides b and b′ is not a power of b
  (e.g. 6 and 2, 6 and 3, 6 and 12). There the shift is a b-adic rational and the attack sees nothing.
