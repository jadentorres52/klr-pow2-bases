module

public import KLIndep.Windows.Blocks
public import KLIndep.Windows.Greedy
public import Klr.PoolSelection

/-!
# Finite multi-window pools with the limiting tests

For every protected prefix and tolerance there is a number `w` of windows such that, for all
sufficiently large pool sizes `M`, some pool made of `w` blocks — one block from each of `w`
canonical intervals in distinct windows — has all three limiting properties of the pool lemma:
small missed mass on the fixed high sets, read fractions `L¹`-close to the fixed limits, and
weighted coverage above `limCov - 7 s₀`.

The canonical intervals are selected along the weakly convergent sequence with nearly orthogonal
centered read fractions (the window-level analogue of `Klr.Pool.exists_finite_weak_samples`).
Inside each selected interval one block of the requested size is chosen greedily
(`exists_greedy_choice`): on average a block reproduces the read fraction, the missed mass and the
coverage of its interval, and the greedy choice keeps the cross terms of the centered sum
nonpositive in aggregate.
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen Filter MeasureTheory Klr.Pool
open scoped Topology BigOperators RealInnerProductSpace

variable {𝔯 : ℕ} [NeZero 𝔯]

/-- A weakly convergent family has finite samples, indexed by `t < w` in increasing order, that
satisfy any eventual side condition and have small pairwise centered inner products. -/
theorem exists_weak_seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → ℕ → E) (g : ℕ → E) (hu : ∀ i, WeaklyConverges (u i) (g i))
    (P : ℕ → Prop) (hP : ∀ᶠ n in atTop, P n) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) (w : ℕ) :
    ∃ ks : ℕ → ℕ, (∀ t < w, P (ks t)) ∧ (∀ t t', t < t' → t' < w → ks t < ks t') ∧
      ∀ i < ℓ, ∀ t < w, ∀ t' < w, t ≠ t' →
        ⟪u i (ks t) - g i, u i (ks t') - g i⟫ < ε := by
  induction w with
  | zero => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ w ih =>
    obtain ⟨ks, hP', hmono, hcross⟩ := ih
    have hcrossk : ∀ᶠ k : ℕ in atTop, ∀ i : Fin ℓ, ∀ t : Fin w,
        ⟪u i k - g i, u i (ks t) - g i⟫ < ε := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro t
      have ht : Tendsto (fun k => ⟪u i k - g i, u i (ks t) - g i⟫) atTop (𝓝 0) := by
        simpa only [inner_sub_left, sub_self] using
          (hu i (u i (ks t) - g i)).sub
            (tendsto_const_nhds (x := ⟪g i, u i (ks t) - g i⟫))
      exact ht.eventually (gt_mem_nhds hε)
    have hlarge : ∀ᶠ k : ℕ in atTop, ∀ t : Fin w, ks t < k :=
      Filter.eventually_all.mpr fun t => eventually_gt_atTop (ks t)
    obtain ⟨k, hPk, hk, hC⟩ := (hP.and (hlarge.and hcrossk)).exists
    refine ⟨fun t => if t < w then ks t else k, ?_, ?_, ?_⟩
    · intro t ht
      by_cases htw : t < w
      · simp only [htw, ite_true]; exact hP' t htw
      · simp only [htw, ite_false]; exact hPk
    · intro t t' htt' ht'
      by_cases ht'w : t' < w
      · simp only [show t < w by omega, ht'w, ite_true]; exact hmono t t' htt' ht'w
      · simp only [show t < w by omega, ht'w, ite_true, ite_false]; exact hk ⟨t, by omega⟩
    · intro i hi t ht t' ht' hne
      by_cases htw : t < w
      · by_cases ht'w : t' < w
        · simp only [htw, ht'w, ite_true]; exact hcross i hi t htw t' ht'w hne
        · simp only [htw, ht'w, ite_true, ite_false]
          rw [real_inner_comm]; exact hC ⟨i, hi⟩ ⟨t, htw⟩
      · have ht'w : t' < w := by omega
        simp only [htw, ht'w, ite_true, ite_false]
        exact hC ⟨i, hi⟩ ⟨t', ht'w⟩

/-- The missed high-set mass of a list of positions, summed over its members. -/
theorem sum_high_miss_eq (π : ScanRule 𝔯) {J : List ℕ} (hJ : J.Nodup)
    {H : Set (ℕ → Fin 𝔯)} (hH : MeasurableSet H) :
    (J.map fun a => (uniformMeasure 𝔯).real (H \ {Z | PoolQuery.Reads π a Z})).sum =
      J.length * ((uniformMeasure 𝔯).real H -
        ∫ Z in H, PoolQuery.readFraction π J.toFinset Z ∂(uniformMeasure 𝔯)) := by
  have hR : ∀ a, MeasurableSet {Z | PoolQuery.Reads π a Z} :=
    fun a => PoolQuery.measurableSet_reads π a
  have hone : ∀ a, (uniformMeasure 𝔯).real (H \ {Z | PoolQuery.Reads π a Z}) =
      (uniformMeasure 𝔯).real H -
        ∫ Z in H, PoolQuery.indicator π a Z ∂(uniformMeasure 𝔯) := by
    intro a
    have h₁ := measureReal_inter_add_sdiff (μ := uniformMeasure 𝔯) (s := H) (hR a)
    have h₂ : (∫ Z in H, PoolQuery.indicator π a Z ∂(uniformMeasure 𝔯)) =
        (uniformMeasure 𝔯).real (H ∩ {Z | PoolQuery.Reads π a Z}) := by
      rw [PoolQuery.indicator, setIntegral_indicator (hR a)]
      simp
    linarith
  have hint : ∀ a ∈ J.toFinset,
      IntegrableOn (PoolQuery.indicator π a) H (uniformMeasure 𝔯) :=
    fun a _ => (PoolQuery.integrable_indicator π a).integrableOn
  have hsum : (∫ Z in H, PoolQuery.readFraction π J.toFinset Z ∂(uniformMeasure 𝔯)) * J.length =
      ∑ a ∈ J.toFinset, ∫ Z in H, PoolQuery.indicator π a Z ∂(uniformMeasure 𝔯) := by
    rw [← integral_finsetSum _ hint, ← integral_mul_const]
    apply setIntegral_congr_fun hH
    intro Z _
    simp only [PoolQuery.readFraction, List.toFinset_card_of_nodup hJ]
    rcases Nat.eq_zero_or_pos J.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]; simp
    · field_simp
  rw [← List.sum_toFinset _ hJ]
  simp_rw [hone]
  rw [Finset.sum_sub_distrib, ← hsum]
  simp [List.toFinset_card_of_nodup hJ, mul_sub, mul_comm]

/-! ### Blocks of a canonical interval -/

namespace ClumpPartition

variable {W : WinSys} {π : ℕ → ScanRule 𝔯} (D : ClumpPartition W π)

/-- The number of blocks of size `s` in the canonical interval `k`. -/
def nb (k s : ℕ) : ℕ := D.len k / s

/-- Block `j` of size `s` of the canonical interval `k`. -/
def blk (k s j : ℕ) : List ℕ := W.interval (D.win k) (D.off k + j * s) s

/-- The union of the blocks. -/
def pre (k s : ℕ) : List ℕ := W.interval (D.win k) (D.off k) (D.nb k s * s)

/-- The rest of the canonical interval. -/
def tail (k s : ℕ) : List ℕ :=
  W.interval (D.win k) (D.off k + D.nb k s * s) (D.len k - D.nb k s * s)

theorem nb_mul_le (k s : ℕ) : D.nb k s * s ≤ D.len k := Nat.div_mul_le_self _ _

theorem J_eq_pre_append (k s : ℕ) : D.J k = D.pre k s ++ D.tail k s := by
  rw [J, pre, tail, ← W.interval_add, Nat.add_sub_cancel' (D.nb_mul_le k s)]

theorem nb_pos {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) : 0 < D.nb k s :=
  Nat.div_pos hsl hs

theorem len_le_two_mul {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) :
    (D.len k : ℝ) ≤ 2 * s * D.nb k s := by
  have h₁ : D.len k < (D.nb k s + 1) * s := by
    have := Nat.lt_div_mul_add (a := D.len k) hs
    simp only [nb]; nlinarith [Nat.div_mul_le_self (D.len k) s]
  have h₂ : D.len k ≤ 2 * s * D.nb k s := by
    have := D.nb_pos hs hsl; nlinarith
  exact_mod_cast h₂

theorem length_tail_lt {k s : ℕ} (hs : 0 < s) : (D.tail k s).length < s := by
  have hv : D.off k + D.nb k s * s + (D.len k - D.nb k s * s) ≤ (W.pts (D.win k)).length := by
    have := D.valid k; have := D.nb_mul_le k s; omega
  rw [tail, W.length_interval hv]
  have := Nat.lt_div_mul_add (a := D.len k) hs
  simp only [nb] at *; omega

theorem length_tail_le (k s : ℕ) : (D.tail k s).length ≤ D.len k := by
  simp only [tail, WinSys.interval, List.length_take]; omega

theorem valid_blk {k s j : ℕ} (hj : j < D.nb k s) :
    D.off k + j * s + s ≤ (W.pts (D.win k)).length := by
  have h₁ : (j + 1) * s ≤ D.nb k s * s := Nat.mul_le_mul_right _ hj
  have h₂ := D.nb_mul_le k s
  have h₃ := D.valid k
  nlinarith

theorem length_blk {k s j : ℕ} (hj : j < D.nb k s) : (D.blk k s j).length = s :=
  W.length_interval (D.valid_blk hj)

theorem valid_pre (k s : ℕ) : D.off k + D.nb k s * s ≤ (W.pts (D.win k)).length := by
  have := D.valid k; have := D.nb_mul_le k s; omega

theorem nodup_J' (k : ℕ) : (D.pre k 1 ++ D.tail k 1).Nodup := by
  rw [← D.J_eq_pre_append]; exact D.nodup_J k

theorem sum_blk (k s : ℕ) {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    ∑ j ∈ Finset.range (D.nb k s), ((D.blk k s j).map f).sum = ((D.pre k s).map f).sum := by
  rw [pre, W.sum_map_blocks]; rfl

/-- The read fraction of the union of the blocks is their average. -/
theorem readL2_pre (i : ℕ) {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) :
    readL2 (π i) (D.pre k s) =
      (D.nb k s : ℝ)⁻¹ • ∑ j ∈ Finset.range (D.nb k s), readL2 (π i) (D.blk k s j) :=
  readL2_blocks W (π i) (D.nb_pos hs hsl) hs (D.valid_pre k s)

/-- The coverage of the union of the blocks is their average. -/
theorem cov_pre (p : ℕ → ℝ) {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) :
    WinSys.cov p (D.pre k s) =
      (∑ j ∈ Finset.range (D.nb k s), WinSys.cov p (D.blk k s j)) / D.nb k s :=
  cov_blocks W p (D.nb_pos hs hsl) hs (D.valid_pre k s)

theorem pre_ne_nil {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) : D.pre k s ≠ [] := by
  intro h
  have h₁ := congrArg List.length h
  rw [pre, W.length_interval (D.valid_pre k s), List.length_nil] at h₁
  have h₂ := D.nb_pos hs hsl
  have h₃ : 0 < D.nb k s * s := Nat.mul_pos h₂ hs
  omega

/-- Dropping the tail moves the read fraction by at most `2 s / len`. -/
theorem norm_readL2_J_sub_pre (i : ℕ) {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) :
    ‖readL2 (π i) (D.J k) - readL2 (π i) (D.pre k s)‖ ≤ 2 * s / D.len k := by
  have hnd : (D.pre k s ++ D.tail k s).Nodup := by rw [← D.J_eq_pre_append]; exact D.nodup_J k
  have h := norm_readL2_append_sub (π i) hnd (D.pre_ne_nil hs hsl)
  rw [← D.J_eq_pre_append] at h
  have hlen : ((D.pre k s).length : ℝ) + (D.tail k s).length = D.len k := by
    rw [← D.length_J k, D.J_eq_pre_append k s, List.length_append]; push_cast; ring
  rw [hlen] at h
  have ht : ((D.tail k s).length : ℝ) ≤ s := by exact_mod_cast (D.length_tail_lt (k := k) hs).le
  have hlpos : (0 : ℝ) < D.len k := by
    exact_mod_cast (show 0 < D.len k by have := D.len_ge k; omega)
  refine h.trans ?_
  rw [div_le_div_iff_of_pos_right hlpos]
  linarith

/-- Dropping the tail lowers the coverage by at most `s / len`. -/
theorem cov_J_sub_le_pre (p : ℕ → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) {k s : ℕ}
    (hs : 0 < s) (hsl : s ≤ D.len k) :
    WinSys.cov p (D.J k) - s / D.len k ≤ WinSys.cov p (D.pre k s) := by
  have h := cov_append_le p hp hp1 (J := D.tail k s) (D.pre_ne_nil hs hsl)
  rw [← D.J_eq_pre_append] at h
  have hlen : ((D.pre k s).length : ℝ) + (D.tail k s).length = D.len k := by
    rw [← D.length_J k, D.J_eq_pre_append k s, List.length_append]; push_cast; ring
  rw [hlen] at h
  have ht : ((D.tail k s).length : ℝ) ≤ s := by exact_mod_cast (D.length_tail_lt (k := k) hs).le
  have hlpos : (0 : ℝ) < D.len k := by
    exact_mod_cast (show 0 < D.len k by have := D.len_ge k; omega)
  have : ((D.tail k s).length : ℝ) / D.len k ≤ s / D.len k :=
    div_le_div_of_nonneg_right ht hlpos.le
  linarith

/-- The average missed high-set mass of the blocks is at most `2 s` times the deficit. -/
theorem avg_high_miss_le (i : ℕ) {k s : ℕ} (hs : 0 < s) (hsl : s ≤ D.len k) :
    (∑ j ∈ Finset.range (D.nb k s),
        ((D.blk k s j).map fun a =>
          (uniformMeasure 𝔯).real (D.high i \ {Z | PoolQuery.Reads (π i) a Z})).sum) /
        D.nb k s ≤
      2 * s * ((uniformMeasure 𝔯).real (D.high i) -
        ∫ Z in D.high i, PoolQuery.readFraction (π i) (D.J k).toFinset Z ∂(uniformMeasure 𝔯)) := by
  set f : ℕ → ℝ := fun a => (uniformMeasure 𝔯).real (D.high i \ {Z | PoolQuery.Reads (π i) a Z})
  have hf0 : ∀ a, 0 ≤ f a := fun a => measureReal_nonneg
  rw [D.sum_blk k s f]
  have hJ := sum_high_miss_eq (π i) (D.nodup_J k) (D.measurableSet_high i)
  rw [D.length_J k] at hJ
  have hle : ((D.pre k s).map f).sum ≤ ((D.J k).map f).sum := by
    rw [D.J_eq_pre_append k s, List.map_append, List.sum_append]
    have : 0 ≤ ((D.tail k s).map f).sum :=
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; exact hf0 a)
    linarith
  have hnb : (0 : ℝ) < D.nb k s := by exact_mod_cast D.nb_pos hs hsl
  have htwo := D.len_le_two_mul hs hsl
  set def_ := (uniformMeasure 𝔯).real (D.high i) -
    ∫ Z in D.high i, PoolQuery.readFraction (π i) (D.J k).toFinset Z ∂(uniformMeasure 𝔯)
  have hlpos : (0 : ℝ) < D.len k := by
    exact_mod_cast (show 0 < D.len k by have := D.len_ge k; omega)
  have hdef : 0 ≤ def_ := by
    have : 0 ≤ ((D.J k).map f).sum :=
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; exact hf0 a)
    rw [hJ] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hlpos
  rw [div_le_iff₀ hnb]
  calc ((D.pre k s).map f).sum ≤ ((D.J k).map f).sum := hle
    _ = D.len k * def_ := hJ
    _ ≤ (2 * s * D.nb k s) * def_ := mul_le_mul_of_nonneg_right htwo hdef
    _ = _ := by ring

end ClumpPartition

end KLIndep.Windows
