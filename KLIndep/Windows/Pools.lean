module

public import KLIndep.Windows.Search
public import KLGen.LM.PoolConstruction

/-!
# The multi-window pool lemma

`exists_fixed_partitions_window_pools`: for a window system `W` and any countable family of
scans, there are fixed Borel sets `H i` such that for every protected prefix `ℓ`, tolerance `η`
and cutoff `z` there are a rational margin `τ`, a number `w` of windows and one program which,
on every sufficiently large input `M`, returns a pool of `M` positions satisfying the Liu–Meng
`GoodPool` bounds for `H`, and consisting of `w` intervals of `W` in `w` distinct windows.

Compared with `KLGen.PoolConstruction.exists_fixed_partitions_computable_pools`, the limits are
weak limits of interval read fractions, the soundness of the finite test uses the interval
coverage cutoff (`WinSys.exists_cutoff`) instead of a per-position one, and the halting argument
uses `ClumpPartition.exists_final_pools`. The number of windows `w` grows as `η → 0`; with a
bounded number of windows the statement is false (window-coin scans, see PROGRESS).
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen Filter MeasureTheory PoolAdvice
open scoped Topology BigOperators symmDiff

variable {𝔯 : ℕ} [NeZero 𝔯]

theorem WinSys.exists_window_beyond (W : WinSys) (z : ℕ) :
    ∃ m₁, ∀ m, m₁ ≤ m → ∀ a ∈ W.pts m, z ≤ a := by
  classical
  obtain ⟨m', -, hm'⟩ := W.large (z + 1) 0
  have hex : ∃ x ∈ W.pts m', z ≤ x := by
    by_contra h
    push Not at h
    have hsub : (W.pts m').toFinset ⊆ Finset.range z := by
      intro x hx; exact Finset.mem_range.mpr (h x (List.mem_toFinset.mp hx))
    have hnd : (W.pts m').Nodup := (W.sorted m').imp fun h => ne_of_lt h
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
    omega
  obtain ⟨x, hx, hzx⟩ := hex
  refine ⟨m' + 1, fun m hm a ha => hzx.trans (W.sep m' m (by omega) x hx a ha).le⟩

theorem covSum_expand (W : WinSys) (p : ℕ → ℝ) (T : List (ℕ × ℕ × ℕ)) :
    WinSys.covSum p (expand W T) =
      (T.map fun x => WinSys.covSum p (W.interval x.1 x.2.1 x.2.2)).sum := by
  induction T with
  | nil => simp [expand, WinSys.covSum]
  | cons x T ih =>
    simp only [expand, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [WinSys.covSum_append, ih]

theorem length_expand (W : WinSys) (T : List (ℕ × ℕ × ℕ)) :
    (expand W T).length = (T.map fun x => (W.interval x.1 x.2.1 x.2.2).length).sum := by
  induction T with
  | nil => simp [expand]
  | cons x T ih =>
    simp only [expand, List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append]
      at ih ⊢
    rw [ih]

theorem nodup_expand {W : WinSys} {w L₀ m₁ M : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (h : Structured W w L₀ m₁ M T) : (expand W T).Nodup := by
  obtain ⟨-, hnd, -, -⟩ := h
  refine List.nodup_flatMap.mpr ⟨fun x _ => W.nodup_interval _ _ _, ?_⟩
  have hpw : T.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hnd
  refine hpw.imp fun {x y} hxy a ha hb => ?_
  exact W.disjoint_pts hxy (W.mem_pts_of_mem_interval ha) (W.mem_pts_of_mem_interval hb)

/-- Admissible structured pools have coverage below the interval bound. -/
theorem cov_expand_lt {W : WinSys} (p : ℕ → ℝ) {w L₀ m₁ M : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (h : Structured W w L₀ m₁ M T) (hM : 0 < M) {B : ℝ}
    (hcut : ∀ m o L, m₁ ≤ m → o + L ≤ (W.pts m).length → L₀ ≤ L →
      WinSys.cov p (W.interval m o L) < B) :
    WinSys.cov p (expand W T) < B := by
  obtain ⟨-, -, hT, hlen⟩ := h
  have hlenx : ∀ x ∈ T, (W.interval x.1 x.2.1 x.2.2).length = x.2.2 := fun x hx =>
    W.length_interval (hT x hx).2.2
  have hle : ∀ x ∈ T, WinSys.covSum p (W.interval x.1 x.2.1 x.2.2) ≤
      B * (W.interval x.1 x.2.1 x.2.2).length := by
    intro x hx
    rcases Nat.eq_zero_or_pos x.2.2 with h0 | hpos
    · have : W.interval x.1 x.2.1 x.2.2 = [] := by
        rw [← List.length_eq_zero_iff, hlenx x hx, h0]
      simp [this, WinSys.covSum]
    · have hc := hcut x.1 x.2.1 x.2.2 (hT x hx).1 (hT x hx).2.2 (hT x hx).2.1
      have hl : (0 : ℝ) < (W.interval x.1 x.2.1 x.2.2).length := by
        rw [hlenx x hx]; exact_mod_cast hpos
      unfold WinSys.cov at hc
      rw [div_lt_iff₀ hl] at hc
      exact hc.le
  have hex : ∃ x ∈ T, WinSys.covSum p (W.interval x.1 x.2.1 x.2.2) <
      B * (W.interval x.1 x.2.1 x.2.2).length := by
    have hsum : (T.map fun x => (W.interval x.1 x.2.1 x.2.2).length).sum ≠ 0 := by
      rw [← length_expand, hlen]; omega
    obtain ⟨n, hn, hn0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hsum
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    refine ⟨x, hx, ?_⟩
    have hc := hcut x.1 x.2.1 x.2.2 (hT x hx).1 (hT x hx).2.2 (hT x hx).2.1
    have hl : (0 : ℝ) < (W.interval x.1 x.2.1 x.2.2).length := by
      exact_mod_cast Nat.pos_of_ne_zero hn0
    unfold WinSys.cov at hc
    rwa [div_lt_iff₀ hl] at hc
  have hsum := List.sum_lt_sum _ _ hle hex
  rw [← covSum_expand] at hsum
  have hB : (T.map fun x => B * ((W.interval x.1 x.2.1 x.2.2).length : ℝ)).sum = B * M := by
    rw [List.sum_map_mul_left, ← hlen, length_expand, Nat.cast_list_sum, List.map_map]
    rfl
  rw [hB] at hsum
  unfold WinSys.cov
  rw [hlen, div_lt_iff₀ (by exact_mod_cast hM)]
  linarith

/-- The finite weighted coverage of a pool is at most its full coverage. -/
theorem finite_weighted_le_cov (π : ℕ → ScanRule 𝔯) (R : ℕ) {G : List ℕ} (hG : G.Nodup) :
    (∑ i ∈ Finset.range R, (PoolAdvice.weight i : ℝ) *
      ∫ Z, PoolQuery.readFraction (π i) G.toFinset Z ∂(uniformMeasure 𝔯)) ≤
      WinSys.cov (Pool.weightedQueryProbability π) G := by
  have h := Pool.finitePoolMass_eq_average π R G.toFinset
  simp only [Pool.finitePoolMass] at h
  simp_rw [Pool.advice_weight_cast]
  rw [h, List.toFinset_card_of_nodup hG, WinSys.cov]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [WinSys.covSum, ← List.sum_toFinset _ hG]
  apply Finset.sum_le_sum
  intro a _
  exact sub_nonneg.mp (Pool.weighted_query_truncation π a R).1

/-- Final tests with room give an accepted finite horizon for a prescribed list. -/
theorem exists_accepted_list {π : ℕ → ScanRule 𝔯} {rules : List (ScanRule 𝔯)}
    (hπ : ∀ i < rules.length, rules[i]? = some (π i)) (A : Advice)
    (hℓ : A.protectedCount ≤ rules.length) (hε : 0 < (A.error : ℝ))
    {M : ℕ} {L : List ℕ} (hL : L.Nodup) (hlen : L.length = M)
    (hposition : ∀ b ∈ L, A.positionBound ≤ b)
    (hhigh : ∀ i < A.protectedCount,
      (uniformMeasure 𝔯).real {Z | Z ∈ highSet A i ∧
        PoolQuery.readFraction (π i) L.toFinset Z < 1} < 2 * (A.error : ℝ))
    (hdist : ∀ i < A.protectedCount,
      (∫ Z, |PoolQuery.readFraction (π i) L.toFinset Z - approx A i Z| ∂(uniformMeasure 𝔯)) <
        2 * (A.error : ℝ))
    (hweighted : (A.threshold : ℝ) < Pool.finitePoolMass π rules.length L.toFinset) :
    ∃ V : ℕ, Accepted rules A M (L, V) := by
  classical
  have hevHigh : ∀ᶠ V : ℕ in atTop, ∀ i : Fin A.protectedCount,
      (uniformMeasure 𝔯).real {Z | Z ∈ highSet A i ∧
        PoolQuery.readFractionBy (π i) L.toFinset V Z < 1} < 3 * (A.error : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (PoolQuery.tendsto_high_missBy (π i) L.toFinset (measurableSet_highSet A i)).eventually
      (p := fun x => x < 3 * (A.error : ℝ)) (gt_mem_nhds (by linarith [hhigh i i.isLt]))
  have hevDist : ∀ᶠ V : ℕ in atTop, ∀ i : Fin A.protectedCount,
      (∫ Z, |PoolQuery.readFraction (π i) L.toFinset Z -
        PoolQuery.readFractionBy (π i) L.toFinset V Z| ∂(uniformMeasure 𝔯)) < (A.error : ℝ) :=
    Filter.eventually_all.mpr fun i =>
      (PoolQuery.tendsto_readFractionBy_l1 (π i) L.toFinset).eventually (gt_mem_nhds hε)
  have hevWeight := (tendsto_weightedMass hπ A L hL).eventually (lt_mem_nhds hweighted)
  obtain ⟨V, hVhigh, hVdist, hVweighted⟩ := (hevHigh.and (hevDist.and hevWeight)).exists
  refine ⟨V, hlen, hL, hposition, ?_, ?_, by exact_mod_cast hVweighted⟩
  · intro i hi
    have hreal : (highMiss rules A L V i : ℝ) < 3 * (A.error : ℝ) := by
      rw [highMiss_eq_measureReal (hπ i (hi.trans_le hℓ)) A L hL V]
      exact hVhigh ⟨i, hi⟩
    exact_mod_cast hreal
  · intro i hi
    have hsmall : (∫ Z, |PoolQuery.readFractionBy (π i) L.toFinset V Z -
        PoolQuery.readFraction (π i) L.toFinset Z| ∂(uniformMeasure 𝔯)) < (A.error : ℝ) := by
      simpa only [abs_sub_comm] using hVdist ⟨i, hi⟩
    have htri := PoolSoundness.integral_abs_sub_le_add
      (PoolQuery.integrable_readFractionBy (π i) L.toFinset V)
      (PoolQuery.integrable_readFraction (π i) L.toFinset) (integrable_approx A i)
    have hreal : (distance rules A L V i : ℝ) < 3 * (A.error : ℝ) := by
      rw [distance_eq_integral (hπ i (hi.trans_le hℓ)) A L hL V]
      linarith [hdist i hi]
    exact_mod_cast hreal

/-- The multi-window pool lemma. -/
theorem exists_fixed_partitions_window_pools (W : WinSys) (π : ℕ → ScanRule 𝔯) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∃ w : ℕ, 1 ≤ w ∧ ∃ e : Nat.Partrec.Code,
          ∀ᶠ M in atTop, ∃ T : List (ℕ × ℕ × ℕ), encodePool (expand W T) ∈ e.eval M ∧
            PoolConstruction.GoodPool π H ℓ η z τ M (expand W T) ∧
            T.length = w ∧ (T.map Prod.fst).Nodup ∧
              ∀ x ∈ T, x.2.1 + x.2.2 ≤ (W.pts x.1).length := by
  classical
  obtain ⟨D⟩ := exists_clumpPartition W π
  refine ⟨D.high, D.measurableSet_high, ?_⟩
  intro ℓ η hη z
  set p := Pool.weightedQueryProbability π with hpdef
  have hp0 := Pool.weightedQueryProbability_nonneg π
  have hp1 := Pool.weightedQueryProbability_le_one π
  obtain ⟨τ, hτ0, hτ1, hmargin⟩ := D.exists_rational_margin ℓ (show 0 < η / 3 by positivity)
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ0
  obtain ⟨δ, hδ0, hδsmall⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (η / 4) (η * (τ : ℝ) / 24) by positivity)
  have hδq : (0 : ℚ) < δ := by exact_mod_cast hδ0
  have hδ₁ : (δ : ℝ) < η / 4 := hδsmall.trans_le (min_le_left _ _)
  have hδ₂ : (δ : ℝ) < η * (τ : ℝ) / 24 := hδsmall.trans_le (min_le_right _ _)
  have hhigh : 4 * (δ : ℝ) < η := by linarith
  have hlow : η / 3 + 8 * (δ : ℝ) / (τ : ℝ) < η := by
    have hdiv : 8 * (δ : ℝ) / (τ : ℝ) < η / 3 := by rw [div_lt_iff₀ hτr]; nlinarith
    linarith
  set s : ℝ := (1 / 2 : ℝ) ^ ℓ * (δ : ℝ) with hsdef
  have hs : 0 < s := by positivity
  set s₀ : ℝ := s / 4 with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  obtain ⟨L₁, m₁', hL₁, hcut₀⟩ := W.exists_cutoff p hp0 hp1 hs₀
  set L₀ : ℕ := ⌈(L₁ : ℝ) / s₀⌉₊ + 1 with hL₀def
  have hL₀ : 1 ≤ L₀ := by omega
  have hL₀cut : ∀ L, L₀ ≤ L → (L₁ : ℝ) ≤ s₀ * L := by
    intro L hL
    have h₁ := Nat.le_ceil ((L₁ : ℝ) / s₀)
    have h₂ : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    have h₃ : ((⌈(L₁ : ℝ) / s₀⌉₊ : ℕ) : ℝ) ≤ L₀ := by exact_mod_cast Nat.le_succ _
    have h₄ : (L₁ : ℝ) / s₀ ≤ L := by linarith
    rw [div_le_iff₀ hs₀] at h₄
    linarith
  obtain ⟨mz, hmz⟩ := W.exists_window_beyond z
  set m₁ := max m₁' mz with hm₁def
  have hcut : ∀ m o L, m₁ ≤ m → o + L ≤ (W.pts m).length → L₀ ≤ L →
      WinSys.cov p (W.interval m o L) < W.limCov p + 3 * s₀ :=
    fun m o L hm ho hL => hcut₀ m o L ((le_max_left _ _).trans hm) ho (hL₀cut L hL)
  have htail : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k < s / 4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨R, hRℓ, hRtail⟩ := ((eventually_ge_atTop ℓ).and htail).exists
  obtain ⟨γ, hγlow, hγhigh⟩ := exists_rat_btwn
    (show W.limCov p - 3 * s < W.limCov p - 2 * s by linarith)
  obtain ⟨A, hAz, hAℓ, hAδ, hAγ, hAtables⟩ := exists_approximating_advice ℓ z ℓ δ γ hδq
    (fun i => D.high i.val) (fun i => D.measurableSet_high i.val)
    (fun i => D.representative i.val) (fun i => D.measurable_representative i.val)
    (fun i Z => (D.representative_bounds i.val Z).1)
    (fun i Z => (D.representative_bounds i.val Z).2)
  set rules : List (ScanRule 𝔯) := List.ofFn (fun i : Fin R => π i) with hrules
  have hrlen : rules.length = R := List.length_ofFn
  have hπ : ∀ i < rules.length, rules[i]? = some (π i) := by
    intro i hi; rw [hrlen] at hi; simp [hrules, hi]
  have hℓR : A.protectedCount ≤ rules.length := by rw [hAℓ, hrlen]; exact hRℓ
  have herr : (A.error : ℝ) = δ := by rw [hAδ]
  have hthr : (A.threshold : ℝ) = γ := by rw [hAγ]
  have hpw : protectedWeight A * (A.error : ℝ) = s := by
    simp only [protectedWeight, hAℓ, herr, hsdef]
  obtain ⟨w, hw1, hfinal⟩ := D.exists_final_pools ℓ R (δ := (δ : ℝ)) hδ0 hs₀ hL₀ hcut
  have hposT : ∀ {M : ℕ} {T : List (ℕ × ℕ × ℕ)}, Structured W w L₀ m₁ M T →
      ∀ b ∈ expand W T, z ≤ b := by
    intro M T hstr b hb
    simp only [expand, List.mem_flatMap] at hb
    obtain ⟨x, hx, hbx⟩ := hb
    exact hmz x.1 ((le_max_right _ _).trans (hstr.2.2.1 x hx).1) b
      (W.mem_pts_of_mem_interval hbx)
  have hacc : ∀ᶠ M in atTop, ∃ C, AcceptedW W w L₀ m₁ rules A M C := by
    filter_upwards [hfinal] with M hM
    obtain ⟨T, hstr, hTh, hTd, hTw⟩ := hM
    have hnd := nodup_expand hstr
    have h₁ : ∀ i < A.protectedCount, (uniformMeasure 𝔯).real {Z | Z ∈ highSet A i ∧
        PoolQuery.readFraction (π i) (expand W T).toFinset Z < 1} < 2 * (A.error : ℝ) := by
      intro i hi
      rw [hAℓ] at hi
      have hsub : {Z | Z ∈ highSet A i ∧
          PoolQuery.readFraction (π i) (expand W T).toFinset Z < 1} ⊆
          (D.high i ∆ highSet A i) ∪ {Z | Z ∈ D.high i ∧
            PoolQuery.readFraction (π i) (expand W T).toFinset Z < 1} := by
        intro Z hZ
        by_cases hz : Z ∈ D.high i
        · exact Or.inr ⟨hz, hZ.2⟩
        · exact Or.inl (Or.inr ⟨hZ.1, hz⟩)
      have hle := (measureReal_mono hsub (measure_ne_top (uniformMeasure 𝔯) _)).trans
        (measureReal_union_le (μ := uniformMeasure 𝔯) _ _)
      have h₁ := (hAtables ⟨i, hi⟩).1
      rw [symmDiff_comm] at h₁
      rw [herr]
      linarith [hTh i hi]
    have h₂ : ∀ i < A.protectedCount, (∫ Z, |PoolQuery.readFraction (π i)
        (expand W T).toFinset Z - approx A i Z| ∂(uniformMeasure 𝔯)) < 2 * (A.error : ℝ) := by
      intro i hi
      rw [hAℓ] at hi
      have htri := PoolSoundness.integral_abs_sub_le_add
        (PoolQuery.integrable_readFraction (π i) (expand W T).toFinset)
        (D.integrable_representative i) (integrable_approx A i)
      have happ : (∫ Z, |D.representative i Z - approx A i Z| ∂(uniformMeasure 𝔯)) < δ := by
        simpa only [abs_sub_comm] using (hAtables ⟨i, hi⟩).2.2
      rw [herr]
      linarith [hTd i hi]
    have h₃ : (A.threshold : ℝ) < Pool.finitePoolMass π rules.length (expand W T).toFinset := by
      rw [hthr, hrlen]
      linarith
    obtain ⟨V, hV⟩ := exists_accepted_list hπ A hℓR (by rw [herr]; exact hδ0) hnd hstr.2.2.2
      (fun b hb => by rw [hAz]; exact hposT hstr b hb) h₁ h₂ h₃
    exact ⟨(T, V), hstr, hV⟩
  obtain ⟨e, he⟩ := exists_eventual_poolW_program W w L₀ m₁ rules A hacc
  refine ⟨τ, hτ0, hτ1, w, hw1, e, ?_⟩
  filter_upwards [he, eventually_ge_atTop 1] with M hM hM1
  obtain ⟨C, hCe, hstr, hA⟩ := hM
  refine ⟨C.1, hCe, ?_, hstr.1, hstr.2.1, fun x hx => (hstr.2.2.1 x hx).2.2⟩
  set G := expand W C.1 with hGdef
  have hnd : G.Nodup := hA.2.1
  have hbound : (∑ i ∈ Finset.range rules.length, (PoolAdvice.weight i : ℝ) *
      ∫ Z, PoolQuery.readFraction (π i) (G, C.2).1.toFinset Z ∂(uniformMeasure 𝔯)) ≤
      W.limCov p + 3 * s₀ :=
    (finite_weighted_le_cov π rules.length hnd).trans (cov_expand_lt p hstr hM1 hcut).le
  have hgap : W.limCov p + 3 * s₀ - (A.threshold : ℝ) <
      4 * protectedWeight A * (A.error : ℝ) := by
    rw [mul_assoc, hpw, hthr]; linarith
  refine ⟨hA.1, hnd, fun b hb => by have := hA.2.2.1 b hb; rwa [hAz] at this, ?_⟩
  intro i hi
  have hi' : i < A.protectedCount := by rwa [hAℓ]
  refine ⟨?_, ?_⟩
  · have hHapprox : (uniformMeasure 𝔯).real (D.high i ∆ highSet A i) < (A.error : ℝ) := by
      have := (hAtables ⟨i, hi⟩).1
      rw [symmDiff_comm, herr]; exact this
    have h := hA.high_failure_lt π hπ hℓR hi' hHapprox
    apply lt_of_le_of_lt (measureReal_mono (μ := uniformMeasure 𝔯) ?_) (h.trans (by
      rw [herr]; exact hhigh))
    intro Z hZ
    refine ⟨hZ.1, PoolQuery.readFraction_lt_one_of_exists_missed (π i) Z ?_⟩
    obtain ⟨b, hb, hmiss⟩ := hZ.2
    exact ⟨b, List.mem_toFinset.mpr hb, hmiss⟩
  · have hstrip : (uniformMeasure 𝔯).real {Z | 1 - 2 * (τ : ℝ) < D.representative i Z ∧
        D.representative i Z < 1} < η / 3 := by
      apply lt_of_le_of_lt (measureReal_mono (μ := uniformMeasure 𝔯) ?_) (hmargin i hi)
      intro Z hZ
      refine ⟨?_, hZ.1.le⟩
      change Z ∈ (Klr.Pool.clippedHighSet (D.limit i))ᶜ
      intro hh
      exact (ne_of_lt hZ.2) hh
    have happrox : (∫ Z, |approx A i Z - D.representative i Z| ∂(uniformMeasure 𝔯)) <
        (A.error : ℝ) := by rw [herr]; exact (hAtables ⟨i, hi⟩).2.2
    have h := hA.low_near_full_lt π hπ hℓR hbound hgap hi' (D.integrable_representative i)
      happrox hτr hstrip
    apply lt_of_le_of_lt (measureReal_mono (μ := uniformMeasure 𝔯) ?_)
      (h.trans (by rw [herr]; exact hlow))
    intro Z hZ
    refine ⟨D.representative_lt_one_on_low i hZ.1, ?_⟩
    apply PoolQuery.one_sub_lt_readFraction_of_missedCount_lt
    rw [List.toFinset_card_of_nodup hnd, hA.1]
    exact hZ.2

end KLIndep.Windows
