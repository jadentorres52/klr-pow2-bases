module

public import KLIndep.Windows.Limit

/-!
# Blocks of an interval and pools made of blocks

An interval of length `q * L` is the concatenation of `q` blocks of length `L`; its read fraction
(as an `L²` vector) and its coverage are the averages of those of the blocks. A pool made of
one block from each of several windows has read fraction and coverage equal to the
size-weighted averages over its blocks. Cutting a short tail off an interval moves its read
fraction by at most twice the relative length of the tail.
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen Filter MeasureTheory
open scoped BigOperators

variable {𝔯 : ℕ} [NeZero 𝔯]

namespace WinSys

variable (W : WinSys)

theorem sum_map_blocks {E : Type*} [AddCommMonoid E] (f : ℕ → E) (m o L : ℕ) : ∀ q : ℕ,
    ((W.interval m o (q * L)).map f).sum =
      ∑ j ∈ Finset.range q, ((W.interval m (o + j * L) L).map f).sum
  | 0 => by simp [interval]
  | q + 1 => by
    rw [show (q + 1) * L = L + q * L by ring, W.interval_add, List.map_append, List.sum_append,
      sum_map_blocks f m (o + L) L q, Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [show o + L + j * L = o + (j + 1) * L by ring]

end WinSys

/-- The read fraction of a list without repetitions is its list average. -/
theorem readL2_eq (π : ScanRule 𝔯) {I : List ℕ} (hI : I.Nodup) :
    readL2 π I = (I.length : ℝ)⁻¹ • (I.map (Pool.queryL2 π)).sum := by
  rw [readL2, Pool.averageL2, List.toFinset_card_of_nodup hI, List.sum_toFinset _ hI]

theorem norm_sum_queryL2_le (π : ScanRule 𝔯) (I : List ℕ) :
    ‖(I.map (Pool.queryL2 π)).sum‖ ≤ I.length := by
  induction I with
  | nil => simp
  | cons a I ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans (by linarith [Pool.norm_queryL2_le_one π a])

/-- The read fraction of an interval made of `q` blocks is the average over the blocks. -/
theorem readL2_blocks (W : WinSys) (π : ScanRule 𝔯) {m o L q : ℕ}
    (hq : 0 < q) (hL : 0 < L) (hv : o + q * L ≤ (W.pts m).length) :
    readL2 π (W.interval m o (q * L)) =
      (q : ℝ)⁻¹ • ∑ j ∈ Finset.range q, readL2 π (W.interval m (o + j * L) L) := by
  have hlen : (W.interval m o (q * L)).length = q * L := W.length_interval hv
  have hblock : ∀ j ∈ Finset.range q, readL2 π (W.interval m (o + j * L) L) =
      (L : ℝ)⁻¹ • ((W.interval m (o + j * L) L).map (Pool.queryL2 π)).sum := by
    intro j hj
    have hj' : o + j * L + L ≤ (W.pts m).length := by
      have : (j + 1) * L ≤ q * L := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
      nlinarith
    rw [readL2_eq π (W.nodup_interval _ _ _), W.length_interval hj']
  rw [readL2_eq π (W.nodup_interval _ _ _), hlen, W.sum_map_blocks, Finset.sum_congr rfl hblock,
    ← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  field_simp

/-- Cutting a tail `B` off `A ++ B` moves the read fraction by at most `2 |B| / |A ++ B|`. -/
theorem norm_readL2_append_sub (π : ScanRule 𝔯) {I J : List ℕ} (hIJ : (I ++ J).Nodup)
    (hI : I ≠ []) :
    ‖readL2 π (I ++ J) - readL2 π I‖ ≤ 2 * J.length / (I.length + J.length) := by
  have hI' : I.Nodup := (List.nodup_append.mp hIJ).1
  rw [readL2_eq π hIJ, readL2_eq π hI', List.map_append, List.sum_append, List.length_append]
  set a : ℝ := (I.length : ℝ)
  set b : ℝ := (J.length : ℝ)
  have ha : 0 < a := by simp only [a]; exact_mod_cast List.length_pos_of_ne_nil hI
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set SI := (I.map (Pool.queryL2 π)).sum
  set SJ := (J.map (Pool.queryL2 π)).sum
  have hSI : ‖SI‖ ≤ a := norm_sum_queryL2_le π I
  have hSJ : ‖SJ‖ ≤ b := norm_sum_queryL2_le π J
  push_cast
  have hab : 0 < a + b := by linarith
  have hrw : (a + b)⁻¹ • (SI + SJ) - a⁻¹ • SI = (a + b)⁻¹ • SJ + ((a + b)⁻¹ - a⁻¹) • SI := by
    rw [smul_add, sub_smul]; abel
  rw [hrw]
  calc _ ≤ ‖(a + b)⁻¹ • SJ‖ + ‖((a + b)⁻¹ - a⁻¹) • SI‖ := norm_add_le _ _
    _ ≤ (a + b)⁻¹ * b + (a⁻¹ - (a + b)⁻¹) * a := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hab)]
        have hle : (a + b)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith)
        rw [abs_of_nonpos (by linarith)]
        gcongr
        · linarith
    _ = 2 * b / (a + b) := by field_simp; ring

/-! ### Coverage of blocks -/

theorem covSum_eq_sum_map (p : ℕ → ℝ) (I : List ℕ) : WinSys.covSum p I = (I.map p).sum := rfl

theorem cov_blocks (W : WinSys) (p : ℕ → ℝ) {m o L q : ℕ} (hq : 0 < q) (hL : 0 < L)
    (hv : o + q * L ≤ (W.pts m).length) :
    WinSys.cov p (W.interval m o (q * L)) =
      (∑ j ∈ Finset.range q, WinSys.cov p (W.interval m (o + j * L) L)) / q := by
  have hblock : ∀ j ∈ Finset.range q, WinSys.cov p (W.interval m (o + j * L) L) =
      ((W.interval m (o + j * L) L).map p).sum / L := by
    intro j hj
    have hj' : o + j * L + L ≤ (W.pts m).length := by
      have : (j + 1) * L ≤ q * L := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
      nlinarith
    rw [WinSys.cov, W.length_interval hj', covSum_eq_sum_map]
  rw [WinSys.cov, W.length_interval hv, covSum_eq_sum_map, W.sum_map_blocks,
    Finset.sum_congr rfl hblock, ← Finset.sum_div]
  push_cast
  field_simp

/-- Cutting a tail lowers the coverage by at most its relative length. -/
theorem cov_append_le (p : ℕ → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) {I J : List ℕ}
    (hI : I ≠ []) :
    WinSys.cov p (I ++ J) - J.length / (I.length + J.length) ≤ WinSys.cov p I := by
  have ha : (0 : ℝ) < I.length := by exact_mod_cast List.length_pos_of_ne_nil hI
  have hJ := WinSys.covSum_le_length p hp1 J
  have hI0 := WinSys.covSum_nonneg p hp I
  have hIle := WinSys.covSum_le_length p hp1 I
  unfold WinSys.cov
  rw [WinSys.covSum_append, List.length_append]
  push_cast
  set a : ℝ := (I.length : ℝ)
  set b : ℝ := (J.length : ℝ)
  set x := WinSys.covSum p I
  set y := WinSys.covSum p J
  have hb : 0 ≤ b := Nat.cast_nonneg _
  rw [← sub_div, div_le_div_iff₀ (by linarith) ha]
  nlinarith

/-! ### Pools made of blocks -/

theorem sum_map_flatMap {E : Type*} [AddCommMonoid E] (f : ℕ → E) (b : ℕ → List ℕ) (w : ℕ) :
    (((List.range w).flatMap b).map f).sum = ∑ t ∈ Finset.range w, ((b t).map f).sum := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

theorem length_flatMap_range (b : ℕ → List ℕ) (w : ℕ) :
    ((List.range w).flatMap b).length = ∑ t ∈ Finset.range w, (b t).length := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

theorem nodup_flatMap_range (b : ℕ → List ℕ) (w : ℕ) (hb : ∀ t, (b t).Nodup)
    (hdis : ∀ t t', t ≠ t' → List.Disjoint (b t) (b t')) :
    ((List.range w).flatMap b).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => hb t, ?_⟩
  exact (List.nodup_range).imp fun hne => hdis _ _ hne

theorem mem_flatMap_range {b : ℕ → List ℕ} {w a : ℕ} :
    a ∈ (List.range w).flatMap b ↔ ∃ t < w, a ∈ b t := by
  simp [List.mem_flatMap]

/-- The read fraction of a pool is the size-weighted average over its blocks. -/
theorem readL2_flatMap (π : ScanRule 𝔯) (b : ℕ → List ℕ) (w : ℕ)
    (hG : ((List.range w).flatMap b).Nodup) (hb : ∀ t, (b t).Nodup) :
    readL2 π ((List.range w).flatMap b) =
      ∑ t ∈ Finset.range w, (((b t).length : ℝ) / ((List.range w).flatMap b).length) •
        readL2 π (b t) := by
  rw [readL2_eq π hG, sum_map_flatMap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [readL2_eq π (hb t), smul_smul]
  by_cases h0 : (b t).length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp
  · congr 1
    field_simp

/-- The coverage of a pool is the size-weighted average over its blocks. -/
theorem cov_flatMap (p : ℕ → ℝ) (b : ℕ → List ℕ) (w : ℕ) :
    WinSys.cov p ((List.range w).flatMap b) =
      ∑ t ∈ Finset.range w, (((b t).length : ℝ) / ((List.range w).flatMap b).length) *
        WinSys.cov p (b t) := by
  rw [WinSys.cov, covSum_eq_sum_map, sum_map_flatMap, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [WinSys.cov, covSum_eq_sum_map]
  by_cases h0 : (b t).length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp
  · field_simp

end KLIndep.Windows
