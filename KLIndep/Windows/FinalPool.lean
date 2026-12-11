module

public import KLIndep.Windows.Witness
public import KLGen.LM.PoolWitness

/-!
# Existence of multi-window pools with the limiting properties

`ClumpPartition.exists_final_pools`: for a protected prefix `ℓ`, a tolerance `δ` and a coverage
margin `s₀` (with the interval cutoff `hcut` of `WinSys.exists_cutoff`), there is a number `w`
of windows such that for every sufficiently large `M` some structured pool of `M` positions — `w`
intervals in `w` distinct windows beyond `m₁`, each of length at least `L₀` — has missed high-set
mass `< δ`, read fractions `δ`-close in `L¹` to the fixed limits, and finite weighted coverage
above `limCov - 7 s₀ - 2^-R`.
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen Filter MeasureTheory Klr.Pool
open scoped Topology BigOperators RealInnerProductSpace

variable {𝔯 : ℕ} [NeZero 𝔯]

/-- The positions of a list of (window, offset, length) triples. -/
def expand (W : WinSys) (T : List (ℕ × ℕ × ℕ)) : List ℕ :=
  T.flatMap fun x => W.interval x.1 x.2.1 x.2.2

/-- Structural conditions on a multi-window pool: `w` intervals in distinct windows `≥ m₁`, each
admissible and of length `≥ L₀`, with `M` positions in total. -/
def Structured (W : WinSys) (w L₀ m₁ M : ℕ) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  T.length = w ∧ (T.map Prod.fst).Nodup ∧
    (∀ x ∈ T, m₁ ≤ x.1 ∧ L₀ ≤ x.2.2 ∧ x.2.1 + x.2.2 ≤ (W.pts x.1).length) ∧
    (expand W T).length = M

/-- Block sizes `⌊M/w⌋` or `⌊M/w⌋ + 1` adding up to `M`. -/
def size (M w t : ℕ) : ℕ := M / w + if t < M % w then 1 else 0

theorem sum_size {w : ℕ} (hw : 0 < w) (M : ℕ) : ∑ t ∈ Finset.range w, size M w t = M := by
  unfold size
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hfilter : (Finset.range w).filter (fun t => t < M % w) = Finset.range (M % w) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h.trans (Nat.mod_lt M hw), h⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilter,
    Finset.card_range, smul_eq_mul, mul_one]
  exact Nat.div_add_mod M w

theorem size_ge (M w t : ℕ) : M / w ≤ size M w t := Nat.le_add_right _ _

theorem size_le (M w t : ℕ) : size M w t ≤ M / w + 1 := by
  unfold size; split_ifs <;> omega

/-- `|size / M - 1 / w| ≤ 1 / M`. -/
theorem abs_size_div_sub_le {w M : ℕ} (hw : 0 < w) (hM : 0 < M) (t : ℕ) :
    |(size M w t : ℝ) / M - 1 / w| ≤ 1 / M := by
  have h₁ : (M / w) * w ≤ M := Nat.div_mul_le_self M w
  have h₂ : M < (M / w + 1) * w := by
    have := Nat.lt_div_mul_add (a := M) hw; nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hlo : ((M / w : ℕ) : ℝ) * w ≤ M := by exact_mod_cast h₁
  have hhi : (M : ℝ) < ((M / w : ℕ) + 1) * w := by exact_mod_cast h₂
  have hs₁ : ((M / w : ℕ) : ℝ) ≤ size M w t := by exact_mod_cast size_ge M w t
  have hs₂ : (size M w t : ℝ) ≤ (M / w : ℕ) + 1 := by exact_mod_cast size_le M w t
  have hkey : |(size M w t : ℝ) * w - M| ≤ w := by
    rw [abs_le]; constructor <;> nlinarith
  have heq : (size M w t : ℝ) / M - 1 / w = ((size M w t : ℝ) * w - M) / (M * w) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < M * w), div_le_div_iff₀
    (by positivity) hMr]
  nlinarith

namespace ClumpPartition

variable {W : WinSys} {π : ℕ → ScanRule 𝔯} (D : ClumpPartition W π)

/-- The missed high-set mass of the pool positions. -/
noncomputable def missMass (i a : ℕ) : ℝ :=
  (uniformMeasure 𝔯).real (D.high i \ {Z | PoolQuery.Reads (π i) a Z})

/-- The deficit of the canonical interval `k` on the high set of scan `i`. -/
noncomputable def deficit (i k : ℕ) : ℝ :=
  (uniformMeasure 𝔯).real (D.high i) -
    ∫ Z in D.high i, PoolQuery.readFraction (π i) (D.J k).toFinset Z ∂(uniformMeasure 𝔯)

theorem missMass_nonneg (i a : ℕ) : 0 ≤ D.missMass i a := measureReal_nonneg

/-- The average coverage cost of the blocks of a canonical interval. -/
theorem avg_cost_C (p : ℕ → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) {Pb s₀ : ℝ}
    (hs₀ : 0 < s₀) {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) {a : ℝ} (ha : 0 ≤ a)
    (hgt : Pb - s₀ ≤ WinSys.cov p (D.J k)) (hsz : (s : ℝ) / D.len k ≤ s₀) :
    (∑ j ∈ Finset.range (D.nb k s), a * (Pb + 3 * s₀ - WinSys.cov p (D.blk k s j)) / (20 * s₀)) /
      D.nb k s ≤ a / 4 := by
  have hNr : (0 : ℝ) < D.nb k s := by exact_mod_cast D.nb_pos hs hsl
  have hcp := D.cov_pre p hs hsl
  have hcJ := D.cov_J_sub_le_pre p hp0 hp1 hs hsl
  have hpre : Pb - 2 * s₀ ≤ WinSys.cov p (D.pre k s) := by linarith
  have hsumcov : ∑ j ∈ Finset.range (D.nb k s), WinSys.cov p (D.blk k s j) =
      D.nb k s * WinSys.cov p (D.pre k s) := by
    rw [hcp, mul_div_cancel₀ _ hNr.ne']
  have hCsum : ∑ j ∈ Finset.range (D.nb k s), a * (Pb + 3 * s₀ - WinSys.cov p (D.blk k s j)) /
      (20 * s₀) =
        a / (20 * s₀) * (D.nb k s * (Pb + 3 * s₀) - D.nb k s * WinSys.cov p (D.pre k s)) := by
    rw [← hsumcov, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hCsum, div_le_iff₀ hNr]
  have hkey : (D.nb k s : ℝ) * (Pb + 3 * s₀) - D.nb k s * WinSys.cov p (D.pre k s) ≤
      5 * s₀ * D.nb k s := by nlinarith
  calc a / (20 * s₀) * (D.nb k s * (Pb + 3 * s₀) - D.nb k s * WinSys.cov p (D.pre k s))
      ≤ a / (20 * s₀) * (5 * s₀ * D.nb k s) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = a / 4 * D.nb k s := by field_simp; ring

/-- The average missed-mass cost of the blocks of a canonical interval. -/
theorem avg_cost_A (i : ℕ) {k s c : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) (hsc : s ≤ c + 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hdef : D.deficit i k ≤ θ / (2 * ((c : ℝ) + 1))) :
    (∑ j ∈ Finset.range (D.nb k s), ((D.blk k s j).map (D.missMass i)).sum) / D.nb k s ≤ θ := by
  have h := D.avg_high_miss_le i hs hsl
  change _ ≤ 2 * (s : ℝ) * D.deficit i k at h
  have h₁ : (s : ℝ) ≤ c + 1 := by exact_mod_cast hsc
  have h₂ : 2 * (s : ℝ) * D.deficit i k ≤ 2 * (s : ℝ) * (θ / (2 * ((c : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hdef (by positivity)
  have h₃ : 2 * (s : ℝ) * (θ / (2 * ((c : ℝ) + 1))) ≤ θ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact h.trans (h₂.trans h₃)

/-- The greedy block choice inside selected canonical intervals. -/
theorem pool_of_selection (ℓ R : ℕ) {δ s₀ θ : ℝ} (hδ : 0 < δ) (hs₀ : 0 < s₀) (hθ : 0 ≤ θ)
    {L₀ m₁ w M : ℕ} (hL₀ : 1 ≤ L₀) (hw : 0 < w) (hc : L₀ ≤ M / w)
    (hcut : ∀ m o L, m₁ ≤ m → o + L ≤ (W.pts m).length → L₀ ≤ L →
      WinSys.cov (Pool.weightedQueryProbability π) (W.interval m o L) <
        W.limCov (Pool.weightedQueryProbability π) + 3 * s₀)
    (hθw : θ * (10 * w * ((ℓ : ℝ) + 1)) ≤ δ)
    (hwℓ : 80 * ((ℓ : ℝ) + 1) ≤ 2 * (δ / 4) ^ 2 * w)
    (hMδ : 16 * (w : ℝ) / δ < M)
    (ks : ℕ → ℕ) (hmono : ∀ t t', t < t' → t' < w → ks t < ks t')
    (hwin : ∀ t < w, m₁ ≤ D.win (ks t))
    (hcovk : ∀ t < w, W.limCov (Pool.weightedQueryProbability π) - s₀ ≤
      WinSys.cov (Pool.weightedQueryProbability π) (D.J (ks t)))
    (hlen : ∀ t < w, M / w + 1 ≤ D.len (ks t))
    (hszlen : ∀ t < w, ((M / w : ℕ) + 1 : ℝ) / D.len (ks t) ≤ min s₀ (δ / 16))
    (hdef : ∀ t < w, ∀ i < ℓ, D.deficit i (ks t) ≤ θ / (2 * (((M / w : ℕ) : ℝ) + 1)))
    (havg : ∀ i < ℓ, ‖(w : ℝ)⁻¹ • ∑ t ∈ Finset.range w,
      (readL2 (π i) (D.J (ks t)) - D.limit i)‖ < δ / 4) :
    ∃ T : List (ℕ × ℕ × ℕ), Structured W w L₀ m₁ M T ∧
      (∀ i < ℓ, (uniformMeasure 𝔯).real {Z | Z ∈ D.high i ∧
        PoolQuery.readFraction (π i) (expand W T).toFinset Z < 1} < δ) ∧
      (∀ i < ℓ, (∫ Z, |PoolQuery.readFraction (π i) (expand W T).toFinset Z -
        D.representative i Z| ∂(uniformMeasure 𝔯)) < δ) ∧
      W.limCov (Pool.weightedQueryProbability π) - 7 * s₀ - (1 / 2) ^ R <
        Pool.finitePoolMass π R (expand W T).toFinset := by
  classical
  have hp0 := Pool.weightedQueryProbability_nonneg π
  have hp1 := Pool.weightedQueryProbability_le_one π
  have hc1 : 1 ≤ M / w := hL₀.trans hc
  have hMpos : 0 < M := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; simp [h] at hc1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hszpos : ∀ t, 0 < size M w t := fun t => lt_of_lt_of_le hc1 (size_ge M w t)
  have hsl : ∀ t < w, size M w t ≤ D.len (ks t) := fun t ht =>
    (size_le M w t).trans (hlen t ht)
  have hsum_sz : ∑ t ∈ Finset.range w, size M w t = M := sum_size hw M
  have hαsum : ∑ t ∈ Finset.range w, (size M w t : ℝ) / M = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hMr.ne']
    exact_mod_cast hsum_sz
  have hαle : ∀ t, (size M w t : ℝ) / M ≤ 2 / w := by
    intro t
    have h₁ : (size M w t : ℝ) ≤ (M / w : ℕ) + 1 := by exact_mod_cast size_le M w t
    have h₂ : ((M / w : ℕ) : ℝ) * w ≤ M := by exact_mod_cast Nat.div_mul_le_self M w
    have h₃ : (1 : ℝ) ≤ (M / w : ℕ) := by exact_mod_cast hc1
    rw [div_le_div_iff₀ hMr hwr]
    nlinarith
  set bsc : ℝ := 2 * (δ / 4) ^ 2 with hbscdef
  have hbsc : 0 < bsc := by positivity
  -- the greedy data
  let A : ℕ → ℕ → ℝ := fun t j =>
    (∑ i ∈ Finset.range ℓ, ((D.blk (ks t) (size M w t) j).map (D.missMass i)).sum) / (2 * δ)
  let C : ℕ → ℕ → ℝ := fun t j => (size M w t : ℝ) / M *
    (W.limCov (Pool.weightedQueryProbability π) + 3 * s₀ -
      WinSys.cov (Pool.weightedQueryProbability π) (D.blk (ks t) (size M w t) j)) / (20 * s₀)
  let α' : ℕ → ℝ := fun t => (size M w t : ℝ) / M / Real.sqrt bsc
  let d : ℕ → ℕ → ℕ → Lp ℝ 2 (uniformMeasure 𝔯) := fun i t j =>
    readL2 (π i) (D.blk (ks t) (size M w t) j) - readL2 (π i) (D.pre (ks t) (size M w t))
  let N : ℕ → ℕ := fun t => D.nb (ks t) (size M w t)
  have hN : ∀ t < w, 0 < N t := fun t ht => D.nb_pos (hszpos t) (hsl t ht)
  have hd0 : ∀ i t, ∑ j ∈ Finset.range (N t), d i t j = 0 := by
    intro i t
    simp only [d, N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    rcases Nat.eq_zero_or_pos (D.nb (ks t) (size M w t)) with h0 | hpos
    · simp [h0]
    · have hsl' : size M w t ≤ D.len (ks t) := (Nat.div_pos_iff.mp hpos).2
      rw [D.readL2_pre i (hszpos t) hsl', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_smul, sub_self]
  have hd2 : ∀ i t j, ‖d i t j‖ ≤ 2 := by
    intro i t j
    have h₁ := norm_readL2_le_one (π i) (D.blk (ks t) (size M w t) j)
    have h₂ := norm_readL2_le_one (π i) (D.pre (ks t) (size M w t))
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨ch, hch, hpot⟩ := exists_greedy_choice ℓ w N hN A C α' d hd0 hd2
  have hstep : ∀ t < w, stepBound ℓ N A C α' t ≤
      ℓ * θ / (2 * δ) + (size M w t : ℝ) / M / 4 +
        4 * ℓ * ((size M w t : ℝ) / M) ^ 2 / bsc := by
    intro t ht
    have hNr : (0 : ℝ) < N t := by exact_mod_cast hN t ht
    unfold stepBound
    rw [Finset.sum_add_distrib, add_div]
    have hA : (∑ j ∈ Finset.range (N t), A t j) / N t ≤ ℓ * θ / (2 * δ) := by
      have hi : ∀ i < ℓ, (∑ j ∈ Finset.range (N t),
          ((D.blk (ks t) (size M w t) j).map (D.missMass i)).sum) / N t ≤ θ :=
        fun i hi => D.avg_cost_A i (hszpos t) (hsl t ht) (size_le M w t) hθ (hdef t ht i hi)
      simp only [A]
      rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (2 * δ), ← div_div,
        Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc _ ≤ ∑ _i ∈ Finset.range ℓ, θ :=
            Finset.sum_le_sum fun i hi' => hi i (Finset.mem_range.mp hi')
        _ = ℓ * θ := by simp
    have hC : (∑ j ∈ Finset.range (N t), C t j) / N t ≤ (size M w t : ℝ) / M / 4 := by
      have h₁ : ((size M w t : ℕ) : ℝ) / D.len (ks t) ≤ s₀ := by
        have h := hszlen t ht
        have hs : ((size M w t : ℕ) : ℝ) ≤ (M / w : ℕ) + 1 := by exact_mod_cast size_le M w t
        have hl : (0 : ℝ) < D.len (ks t) := by
          exact_mod_cast lt_of_lt_of_le (hszpos t) (hsl t ht)
        calc _ ≤ (((M / w : ℕ) : ℝ) + 1) / D.len (ks t) :=
              div_le_div_of_nonneg_right hs hl.le
          _ ≤ _ := h.trans (min_le_left _ _)
      exact D.avg_cost_C _ hp0 hp1 hs₀ (hszpos t) (hsl t ht) (by positivity) (hcovk t ht) h₁
    have hα' : 4 * ℓ * α' t ^ 2 = 4 * ℓ * ((size M w t : ℝ) / M) ^ 2 / bsc := by
      simp only [α', div_pow (_ / _), Real.sq_sqrt hbsc.le]; ring
    rw [hα']
    linarith
  have htotal : ∑ t ∈ Finset.range w, stepBound ℓ N A C α' t ≤ 2 / 5 := by
    have h₁ : ∑ _t ∈ Finset.range w, (ℓ : ℝ) * θ / (2 * δ) ≤ 1 / 20 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀
        (by positivity)]
      nlinarith
    have h₂ : ∑ t ∈ Finset.range w, (size M w t : ℝ) / M / 4 = 1 / 4 := by
      rw [← Finset.sum_div, hαsum]
    have h₃ : ∑ t ∈ Finset.range w, 4 * ℓ * ((size M w t : ℝ) / M) ^ 2 / bsc ≤ 1 / 10 := by
      have hsq : ∑ t ∈ Finset.range w, ((size M w t : ℝ) / M) ^ 2 ≤ 2 / w := by
        calc _ ≤ ∑ t ∈ Finset.range w, 2 / w * ((size M w t : ℝ) / M) := by
              apply Finset.sum_le_sum
              intro t _
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hαle t) (by positivity)
          _ = 2 / w := by rw [← Finset.mul_sum, hαsum, mul_one]
      have : ∑ t ∈ Finset.range w, 4 * ℓ * ((size M w t : ℝ) / M) ^ 2 / bsc =
          4 * ℓ / bsc * ∑ t ∈ Finset.range w, ((size M w t : ℝ) / M) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [this]
      calc _ ≤ 4 * ℓ / bsc * (2 / w) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ 1 / 10 := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    calc _ ≤ ∑ t ∈ Finset.range w, ((ℓ : ℝ) * θ / (2 * δ) + (size M w t : ℝ) / M / 4 +
          4 * ℓ * ((size M w t : ℝ) / M) ^ 2 / bsc) :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 1 / 20 + 1 / 4 + 1 / 10 := by rw [h₂]; linarith
      _ = 2 / 5 := by norm_num
  have hpot' := hpot.trans htotal
  unfold potential at hpot'
  have hA0 : ∀ t, 0 ≤ A t (ch t) := by
    intro t
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i _
    apply List.sum_nonneg
    simp only [List.mem_map]
    rintro _ ⟨a, _, rfl⟩
    exact D.missMass_nonneg i a
  have hcutblk : ∀ t < w, WinSys.cov (Pool.weightedQueryProbability π)
      (D.blk (ks t) (size M w t) (ch t)) < W.limCov (Pool.weightedQueryProbability π) + 3 * s₀ :=
    fun t ht => hcut _ _ _ (hwin t ht) (D.valid_blk (hch t ht)) (hc.trans (size_ge M w t))
  have hC0 : ∀ t < w, 0 ≤ C t (ch t) := by
    intro t ht
    have := hcutblk t ht
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  have hAC0 : ∀ t ∈ Finset.range w, 0 ≤ A t (ch t) + C t (ch t) := fun t ht =>
    add_nonneg (hA0 t) (hC0 t (Finset.mem_range.mp ht))
  have hU0 : 0 ≤ ∑ i ∈ Finset.range ℓ, ‖∑ t ∈ Finset.range w, α' t • d i t (ch t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hACsum : ∑ t ∈ Finset.range w, (A t (ch t) + C t (ch t)) ≤ 2 / 5 := by linarith
  have hAsum : ∑ t ∈ Finset.range w, A t (ch t) ≤ 2 / 5 := by
    rw [Finset.sum_add_distrib] at hACsum
    have := Finset.sum_nonneg fun t ht => hC0 t (Finset.mem_range.mp ht)
    linarith
  have hCsum : ∑ t ∈ Finset.range w, C t (ch t) ≤ 2 / 5 := by
    rw [Finset.sum_add_distrib] at hACsum
    have := Finset.sum_nonneg fun t (_ : t ∈ Finset.range w) => hA0 t
    linarith
  have hU : ∀ i < ℓ, ‖∑ t ∈ Finset.range w, α' t • d i t (ch t)‖ ^ 2 ≤ 2 / 5 := by
    intro i hi
    have h := Finset.single_le_sum (f := fun i => ‖∑ t ∈ Finset.range w, α' t • d i t (ch t)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr hi)
    have := Finset.sum_nonneg hAC0
    linarith
  -- the pool
  set b : ℕ → List ℕ := fun t => D.blk (ks t) (size M w t) (ch t) with hbdef
  set G : List ℕ := (List.range w).flatMap b with hGdef
  set T : List (ℕ × ℕ × ℕ) := (List.range w).map
    (fun t => (D.win (ks t), D.off (ks t) + ch t * size M w t, size M w t)) with hTdef
  have hTG : expand W T = G := by
    simp only [hTdef, hGdef, expand, List.flatMap_map]; rfl
  have hblen : ∀ t < w, (b t).length = size M w t := fun t ht => D.length_blk (hch t ht)
  have hbnd : ∀ t, (b t).Nodup := fun t => W.nodup_interval _ _ _
  have hwin_ne : ∀ t < w, ∀ t' < w, t ≠ t' → D.win (ks t) ≠ D.win (ks t') := by
    intro t ht t' ht' hne h
    have h' := D.win_strictMono.injective h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hmono t t' hlt ht').ne h'
    · exact (hmono t' t hlt ht).ne h'.symm
  have hGnd : G.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun t _ => hbnd t, ?_⟩
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro t t' ht ht' hlt x hx hx'
    exact W.disjoint_pts (hwin_ne t (List.mem_range.mp ht) t' (List.mem_range.mp ht') hlt.ne)
      (W.mem_pts_of_mem_interval hx) (W.mem_pts_of_mem_interval hx')
  have hGlen : G.length = M := by
    rw [hGdef, length_flatMap_range, ← hsum_sz]
    exact Finset.sum_congr rfl fun t ht => hblen t (Finset.mem_range.mp ht)
  have hGne : G.toFinset.Nonempty := by
    apply List.toFinset_nonempty_iff _ |>.mpr
    intro h; rw [h] at hGlen; simp at hGlen; omega
  have hstruct : Structured W w L₀ m₁ M T := by
    refine ⟨by simp [hTdef], ?_, ?_, by rw [hTG, hGlen]⟩
    · simp only [hTdef, List.map_map]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro t ht t' ht' h
      by_contra hne
      exact hwin_ne t (List.mem_range.mp ht) t' (List.mem_range.mp ht') hne h
    · intro x hx
      simp only [hTdef, List.mem_map, List.mem_range] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨hwin t ht, hc.trans (size_ge M w t), D.valid_blk (hch t ht)⟩
  refine ⟨T, hstruct, ?_, ?_, ?_⟩
  · -- missed high-set mass
    intro i hi
    rw [hTG]
    refine (PoolQuery.high_miss_le_sum (π i) hGne (D.high i)).trans_lt ?_
    change ∑ a ∈ G.toFinset, D.missMass i a < δ
    rw [List.sum_toFinset _ hGnd, hGdef, sum_map_flatMap]
    have hle : ∀ t ∈ Finset.range w, ((b t).map (D.missMass i)).sum ≤ 2 * δ * A t (ch t) := by
      intro t _
      simp only [A, hbdef]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Finset.single_le_sum (f := fun i => ((D.blk (ks t) (size M w t) (ch t)).map
        (D.missMass i)).sum) (fun i _ => List.sum_nonneg (by
          simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; exact D.missMass_nonneg i a))
        (Finset.mem_range.mpr hi)
    calc _ ≤ ∑ t ∈ Finset.range w, 2 * δ * A t (ch t) := Finset.sum_le_sum hle
      _ = 2 * δ * ∑ t ∈ Finset.range w, A t (ch t) := by rw [Finset.mul_sum]
      _ < δ := by nlinarith
  · -- read fractions
    intro i hi
    rw [hTG]
    refine (D.integral_abs_sub_representative_le i G.toFinset).trans_lt ?_
    change ‖readL2 (π i) G - D.limit i‖ < δ
    set y := D.limit i with hy
    set α : ℕ → ℝ := fun t => (size M w t : ℝ) / M with hαdef
    have hread : readL2 (π i) G = ∑ t ∈ Finset.range w, α t • readL2 (π i) (b t) := by
      rw [hGdef, readL2_flatMap (π i) b w hGnd hbnd, ← hGdef, hGlen]
      exact Finset.sum_congr rfl fun t ht => by rw [hblen t (Finset.mem_range.mp ht)]
    have hy1 : ∑ t ∈ Finset.range w, α t • y = y := by
      rw [← Finset.sum_smul, hαsum, one_smul]
    set J : ℕ → Lp ℝ 2 (uniformMeasure 𝔯) := fun t => readL2 (π i) (D.J (ks t)) with hJdef
    set Pr : ℕ → Lp ℝ 2 (uniformMeasure 𝔯) :=
      fun t => readL2 (π i) (D.pre (ks t) (size M w t)) with hPrdef
    have hdecomp : readL2 (π i) G - y =
        (∑ t ∈ Finset.range w, α t • d i t (ch t)) +
        (∑ t ∈ Finset.range w, α t • (Pr t - J t)) +
        ((w : ℝ)⁻¹ • ∑ t ∈ Finset.range w, (J t - y)) +
        ∑ t ∈ Finset.range w, (α t - (w : ℝ)⁻¹) • (J t - y) := by
      conv_lhs => rw [hread, ← hy1]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [d, hPrdef, hbdef, hJdef]
      module
    have hnorm_d : ‖∑ t ∈ Finset.range w, α t • d i t (ch t)‖ < δ / 4 := by
      have hrel : ∑ t ∈ Finset.range w, α t • d i t (ch t) =
          Real.sqrt bsc • ∑ t ∈ Finset.range w, α' t • d i t (ch t) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [α', smul_smul, α]
        congr 1
        field_simp
      have hsq : ‖∑ t ∈ Finset.range w, α t • d i t (ch t)‖ ^ 2 < (δ / 4) ^ 2 := by
        rw [hrel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hbsc.le]
        have := hU i hi
        have hδ' : 0 < (δ / 4) ^ 2 := by positivity
        calc _ ≤ bsc * (2 / 5) := mul_le_mul_of_nonneg_left this hbsc.le
          _ < (δ / 4) ^ 2 := by rw [hbscdef]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hnorm_pre : ‖∑ t ∈ Finset.range w, α t • (Pr t - J t)‖ ≤ δ / 8 := by
      calc _ ≤ ∑ t ∈ Finset.range w, ‖α t • (Pr t - J t)‖ := norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.range w, α t * (δ / 8) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' := Finset.mem_range.mp ht
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [norm_sub_rev]
          refine (D.norm_readL2_J_sub_pre i (hszpos t) (hsl t ht')).trans ?_
          have hs : ((size M w t : ℕ) : ℝ) ≤ (M / w : ℕ) + 1 := by exact_mod_cast size_le M w t
          have hl : (0 : ℝ) < D.len (ks t) := by
            exact_mod_cast lt_of_lt_of_le (hszpos t) (hsl t ht')
          have h₁ : ((size M w t : ℕ) : ℝ) / D.len (ks t) ≤ δ / 16 :=
            (div_le_div_of_nonneg_right hs hl.le).trans ((hszlen t ht').trans (min_le_right _ _))
          rw [mul_div_assoc]
          linarith
        _ = δ / 8 := by rw [← Finset.sum_mul, hαsum, one_mul]
    have hnorm_avg := havg i hi
    have hnorm_dev : ‖∑ t ∈ Finset.range w, (α t - (w : ℝ)⁻¹) • (J t - y)‖ < δ / 8 := by
      have hy1' : ‖y‖ ≤ 1 := norm_le_one_of_ae_unitInterval (D.limit_nonneg i) (D.limit_le_one i)
      calc _ ≤ ∑ t ∈ Finset.range w, ‖(α t - (w : ℝ)⁻¹) • (J t - y)‖ := norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range w, 1 / (M : ℝ) * 2 := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_smul, Real.norm_eq_abs]
          apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
          · rw [← one_div]; exact abs_size_div_sub_le hw hMpos t
          · have := norm_readL2_le_one (π i) (D.J (ks t))
            exact (norm_sub_le _ _).trans (by linarith)
        _ = 2 * w / M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ < δ / 8 := by
          rw [div_lt_iff₀ hMr]
          rw [div_lt_iff₀ hδ] at hMδ
          linarith
    rw [hdecomp]
    calc _ ≤ ‖(∑ t ∈ Finset.range w, α t • d i t (ch t)) +
          (∑ t ∈ Finset.range w, α t • (Pr t - J t)) +
          ((w : ℝ)⁻¹ • ∑ t ∈ Finset.range w, (J t - y))‖ +
          ‖∑ t ∈ Finset.range w, (α t - (w : ℝ)⁻¹) • (J t - y)‖ := norm_add_le _ _
      _ ≤ ‖∑ t ∈ Finset.range w, α t • d i t (ch t)‖ +
          ‖∑ t ∈ Finset.range w, α t • (Pr t - J t)‖ +
          ‖(w : ℝ)⁻¹ • ∑ t ∈ Finset.range w, (J t - y)‖ +
          ‖∑ t ∈ Finset.range w, (α t - (w : ℝ)⁻¹) • (J t - y)‖ := by
        gcongr
        exact norm_add₃_le
      _ < δ := by linarith
  · -- weighted coverage
    set p := Pool.weightedQueryProbability π with hpdef
    have hcovG : W.limCov p - 5 * s₀ ≤ WinSys.cov p G := by
      rw [hGdef, cov_flatMap, ← hGdef, hGlen]
      have h₁ : ∑ t ∈ Finset.range w, C t (ch t) = (∑ t ∈ Finset.range w, (size M w t : ℝ) / M *
          (W.limCov p + 3 * s₀ - WinSys.cov p (b t))) / (20 * s₀) := by
        rw [Finset.sum_div]
      have h₂ : ∑ t ∈ Finset.range w, (size M w t : ℝ) / M *
          (W.limCov p + 3 * s₀ - WinSys.cov p (b t)) =
          (W.limCov p + 3 * s₀) - ∑ t ∈ Finset.range w, (size M w t : ℝ) / M *
            WinSys.cov p (b t) := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hαsum, one_mul]
      have h₃ : ∑ t ∈ Finset.range w, ((b t).length : ℝ) / M * WinSys.cov p (b t) =
          ∑ t ∈ Finset.range w, (size M w t : ℝ) / M * WinSys.cov p (b t) :=
        Finset.sum_congr rfl fun t ht => by rw [hblen t (Finset.mem_range.mp ht)]
      rw [h₁, h₂, div_le_iff₀ (by positivity)] at hCsum
      rw [h₃]
      linarith
    rw [hTG, Pool.finitePoolMass_eq_average, List.toFinset_card_of_nodup hGnd, hGlen,
      lt_div_iff₀ hMr]
    have hterm : ∀ a, p a - (1 / 2) ^ R ≤
        ∑ i ∈ Finset.range R, Pool.weight i * Pool.queryProbability (π i) a := by
      intro a; have := (Pool.weighted_query_truncation π a R).2; linarith
    have hcovsum : WinSys.cov p G * M = ∑ a ∈ G.toFinset, p a := by
      rw [WinSys.cov, hGlen, div_mul_cancel₀ _ hMr.ne', List.sum_toFinset _ hGnd]; rfl
    calc (W.limCov p - 7 * s₀ - (1 / 2) ^ R) * M < (WinSys.cov p G - (1 / 2) ^ R) * M := by
          apply mul_lt_mul_of_pos_right _ hMr; linarith
      _ = ∑ a ∈ G.toFinset, (p a - (1 / 2) ^ R) := by
          rw [sub_mul, hcovsum, Finset.sum_sub_distrib, Finset.sum_const,
            List.toFinset_card_of_nodup hGnd, hGlen, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hterm a

/-- Finite multi-window pools with the three limiting properties. The number `w` of windows is
chosen before the pool size. -/
theorem exists_final_pools (ℓ R : ℕ) {δ s₀ : ℝ} (hδ : 0 < δ) (hs₀ : 0 < s₀)
    {L₀ m₁ : ℕ} (hL₀ : 1 ≤ L₀)
    (hcut : ∀ m o L, m₁ ≤ m → o + L ≤ (W.pts m).length → L₀ ≤ L →
      WinSys.cov (Pool.weightedQueryProbability π) (W.interval m o L) <
        W.limCov (Pool.weightedQueryProbability π) + 3 * s₀) :
    ∃ w : ℕ, 1 ≤ w ∧ ∀ᶠ M in atTop, ∃ T : List (ℕ × ℕ × ℕ), Structured W w L₀ m₁ M T ∧
      (∀ i < ℓ, (uniformMeasure 𝔯).real {Z | Z ∈ D.high i ∧
        PoolQuery.readFraction (π i) (expand W T).toFinset Z < 1} < δ) ∧
      (∀ i < ℓ, (∫ Z, |PoolQuery.readFraction (π i) (expand W T).toFinset Z -
        D.representative i Z| ∂(uniformMeasure 𝔯)) < δ) ∧
      W.limCov (Pool.weightedQueryProbability π) - 7 * s₀ - (1 / 2) ^ R <
        Pool.finitePoolMass π R (expand W T).toFinset := by
  classical
  set δ₂ := δ / 4 with hδ₂
  have hδ₂pos : 0 < δ₂ := by positivity
  obtain ⟨w, hw⟩ := exists_nat_ge (max 1 (max (80 * ((ℓ : ℝ) + 1) / (2 * δ₂ ^ 2)) (8 / δ₂ ^ 2)))
  have hw1 : (1 : ℝ) ≤ w := (le_max_left _ _).trans hw
  have hwℓ : 80 * ((ℓ : ℝ) + 1) ≤ 2 * δ₂ ^ 2 * w := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hwsel : 8 ≤ δ₂ ^ 2 * w := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hwpos : 0 < w := by exact_mod_cast (show (0 : ℝ) < w by linarith)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hwpos
  refine ⟨w, hwpos, ?_⟩
  have hMlarge : ∀ᶠ M : ℕ in atTop, 16 * (w : ℝ) / δ < M :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop (L₀ * w), hMlarge] with M hML hMδ
  have hc : L₀ ≤ M / w := (Nat.le_div_iff_mul_le hwpos).mpr hML
  set c := M / w with hcdef
  set θ : ℝ := δ / (10 * w * ((ℓ : ℝ) + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθw : θ * (10 * w * ((ℓ : ℝ) + 1)) ≤ δ := by
    rw [hθdef, div_mul_cancel₀ _ (by positivity)]
  set Kc : ℕ := ⌈max (1 / s₀) (16 / δ)⌉₊ + 1 with hKcdef
  have hKcge : max (1 / s₀) (16 / δ) ≤ Kc := by
    have h₁ := Nat.le_ceil (max (1 / s₀) (16 / δ))
    have h₂ : (⌈max (1 / s₀) (16 / δ)⌉₊ : ℝ) ≤ Kc := by exact_mod_cast Nat.le_succ _
    linarith
  have hKcpos : (0 : ℝ) < Kc := by exact_mod_cast (show 0 < Kc by omega)
  have hKmin : (1 : ℝ) / Kc ≤ min s₀ (δ / 16) := by
    apply le_min
    · rw [div_le_iff₀ hKcpos]
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hKcge) hs₀.le
      rwa [mul_one_div_cancel hs₀.ne'] at this
    · rw [div_le_iff₀ hKcpos]
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hKcge) (show 0 ≤ δ / 16 by
        positivity)
      rw [show δ / 16 * (16 / δ) = 1 by field_simp] at this
      linarith
  let P : ℕ → Prop := fun k => m₁ ≤ D.win k ∧ 1 / ((k : ℝ) + 1) ≤ s₀ ∧
    (c + 1) * Kc ≤ D.len k ∧ ∀ i < ℓ, D.deficit i k ≤ θ / (2 * ((c : ℝ) + 1))
  have hP : ∀ᶠ k in atTop, P k := by
    have h₁ : ∀ᶠ k in atTop, m₁ ≤ D.win k :=
      (eventually_ge_atTop m₁).mono fun k hk => hk.trans (D.win_strictMono.id_le k)
    have h₂ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ s₀ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hs₀)).mono
        fun k hk => hk.le
    have h₃ : ∀ᶠ k in atTop, (c + 1) * Kc ≤ D.len k :=
      (eventually_ge_atTop ((c + 1) * Kc)).mono fun k hk => by have := D.len_ge k; omega
    have h₄ : ∀ᶠ k in atTop, ∀ i : Fin ℓ, D.deficit i k ≤ θ / (2 * ((c : ℝ) + 1)) :=
      Filter.eventually_all.mpr fun i =>
        ((D.high_deficit_tendsto i).eventually (gt_mem_nhds (by positivity))).mono
          fun k hk => hk.le
    filter_upwards [h₁, h₂, h₃, h₄] with k hk₁ hk₂ hk₃ hk₄
    exact ⟨hk₁, hk₂, hk₃, fun i hi => hk₄ ⟨i, hi⟩⟩
  obtain ⟨ks, hPks, hmono, hcross⟩ := exists_weak_seq
    (fun i k => readL2 (π i) (D.J k)) D.limit D.weak P hP ℓ
    (show 0 < δ₂ ^ 2 / 4 by positivity) w
  apply D.pool_of_selection ℓ R hδ hs₀ hθ.le hL₀ hwpos hc hcut hθw hwℓ hMδ ks hmono
    (fun t ht => (hPks t ht).1)
  · intro t ht
    have h := D.cov_gt (ks t)
    have h' := (hPks t ht).2.1
    change _ < WinSys.cov _ (D.J (ks t)) at h
    linarith
  · intro t ht
    have := (hPks t ht).2.2.1
    nlinarith
  · intro t ht
    have h₁ : (((c + 1) * Kc : ℕ) : ℝ) ≤ D.len (ks t) := by exact_mod_cast (hPks t ht).2.2.1
    push_cast at h₁
    have hc0 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    calc ((c : ℝ) + 1) / D.len (ks t) ≤ ((c : ℝ) + 1) / (((c : ℝ) + 1) * Kc) :=
          div_le_div_of_nonneg_left hc0.le (by positivity) h₁
      _ = 1 / Kc := by field_simp
      _ ≤ _ := hKmin
  · exact fun t ht => (hPks t ht).2.2.2
  · intro i hi
    have hF : (Finset.range w).Nonempty := Finset.nonempty_range_iff.mpr hwpos.ne'
    have hnorm : ∀ t ∈ Finset.range w, ‖readL2 (π i) (D.J (ks t)) - D.limit i‖ ≤ 2 := by
      intro t _
      have h₁ := norm_readL2_le_one (π i) (D.J (ks t))
      have h₂ := norm_le_one_of_ae_unitInterval (D.limit_nonneg i) (D.limit_le_one i)
      exact (norm_sub_le _ _).trans (by linarith)
    have hbound := norm_average_sq_le_of_inner_le
      (fun t => readL2 (π i) (D.J (ks t)) - D.limit i) (Finset.range w) hF
      (show 0 ≤ δ₂ ^ 2 / 4 by positivity) hnorm
      (fun t ht t' ht' hne => (hcross i hi t (Finset.mem_range.mp ht) t'
        (Finset.mem_range.mp ht') hne).le)
    rw [Finset.card_range] at hbound
    have hsq : ‖(w : ℝ)⁻¹ • ∑ t ∈ Finset.range w, (readL2 (π i) (D.J (ks t)) - D.limit i)‖ ^ 2 <
        δ₂ ^ 2 := by
      refine hbound.trans_lt ?_
      have : 4 / (w : ℝ) ≤ δ₂ ^ 2 / 2 := by
        rw [div_le_iff₀ hwr]; nlinarith
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

end ClumpPartition

end KLIndep.Windows
