module

public import KLIndep.Windows.Coverage
public import KLGen.LM.PoolQueryLimit
public import Klr.PoolPartitionRepresentative

/-!
# The fixed partitions of the multi-window pool lemma

For a family of scans, take the weight `p` to be the weighted query probability and a canonical
sequence of intervals `J k` (of growing length, in strictly increasing windows) whose coverage
tends to the interval coverage limit `limCov`. The read fractions of `J k` (one `L²` vector per
scan) have a common weakly convergent subsequence. The limits `y i` give the fixed Borel sets
`H i = {y i = 1}`; they are chosen once, before every finite-stage parameter, exactly as the
per-position limits of `KLGen.Pool.QueryPartition`.
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen Filter MeasureTheory Klr.Pool
open scoped Topology BigOperators ENNReal

variable {𝔯 : ℕ} [NeZero 𝔯]

namespace WinSys

variable (W : WinSys)

/-- A canonical sequence: interval `k` has length `k + 1`, the windows increase strictly, and the
coverage exceeds `limCov - 1 / (k + 1)`. -/
theorem exists_canonical {p : ℕ → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) :
    ∃ mk ok : ℕ → ℕ, StrictMono mk ∧ (∀ k, ok k + (k + 1) ≤ (W.pts (mk k)).length) ∧
      ∀ k : ℕ, W.limCov p - 1 / ((k : ℝ) + 1) < cov p (W.interval (mk k) (ok k) (k + 1)) := by
  have h : ∀ k m₀ : ℕ, ∃ m o, m₀ ≤ m ∧ o + (k + 1) ≤ (W.pts m).length ∧
      W.limCov p - 1 / ((k : ℝ) + 1) < cov p (W.interval m o (k + 1)) :=
    fun k m₀ => W.exists_interval_gt p hp hp1 (by omega) m₀ (by positivity)
  choose Mf Of hM hO hC using h
  let mk : ℕ → ℕ := fun k => Nat.rec (Mf 0 0) (fun k mk => Mf (k + 1) (mk + 1)) k
  let start : ℕ → ℕ := fun k => Nat.rec 0 (fun k _ => mk k + 1) k
  have hmk : ∀ k, mk k = Mf k (start k) := by
    intro k; cases k <;> rfl
  refine ⟨mk, fun k => Of k (start k), ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    have : mk (k + 1) = Mf (k + 1) (mk k + 1) := rfl
    have h' := hM (k + 1) (mk k + 1)
    omega
  · intro k
    rw [hmk k]
    exact hO k (start k)
  · intro k
    rw [hmk k]
    exact hC k (start k)

end WinSys

/-- The read fraction of a finite list of positions, as an `L²` vector. -/
noncomputable def readL2 (π : ScanRule 𝔯) (I : List ℕ) : Lp ℝ 2 (uniformMeasure 𝔯) :=
  Pool.averageL2 π I.toFinset

theorem readL2_nonneg (π : ScanRule 𝔯) (I : List ℕ) :
    ∀ᵐ Z ∂(uniformMeasure 𝔯), 0 ≤ readL2 π I Z := by
  filter_upwards [Pool.averageL2_coeFn π I.toFinset] with Z hZ
  rw [readL2, hZ]
  exact PoolQuery.readFraction_nonneg π _ Z

theorem readL2_le_one (π : ScanRule 𝔯) (I : List ℕ) :
    ∀ᵐ Z ∂(uniformMeasure 𝔯), readL2 π I Z ≤ 1 := by
  filter_upwards [Pool.averageL2_coeFn π I.toFinset] with Z hZ
  rw [readL2, hZ]
  exact PoolQuery.readFraction_le_one π _ Z

theorem norm_readL2_le_one (π : ScanRule 𝔯) (I : List ℕ) : ‖readL2 π I‖ ≤ 1 :=
  norm_le_one_of_ae_unitInterval (readL2_nonneg π I) (readL2_le_one π I)

/-- The weak limits along canonical intervals, with everything kept that later steps use. -/
structure ClumpPartition (W : WinSys) (π : ℕ → ScanRule 𝔯) where
  win : ℕ → ℕ
  off : ℕ → ℕ
  len : ℕ → ℕ
  win_strictMono : StrictMono win
  valid : ∀ k, off k + len k ≤ (W.pts (win k)).length
  len_ge : ∀ k, k + 1 ≤ len k
  cov_gt : ∀ k : ℕ, W.limCov (Pool.weightedQueryProbability π) - 1 / ((k : ℝ) + 1) <
    WinSys.cov (Pool.weightedQueryProbability π) (W.interval (win k) (off k) (len k))
  limit : ℕ → Lp ℝ 2 (uniformMeasure 𝔯)
  weak : ∀ i, WeaklyConverges (fun k => readL2 (π i) (W.interval (win k) (off k) (len k)))
    (limit i)
  limit_nonneg : ∀ i, ∀ᵐ Z ∂(uniformMeasure 𝔯), 0 ≤ limit i Z
  limit_le_one : ∀ i, ∀ᵐ Z ∂(uniformMeasure 𝔯), limit i Z ≤ 1

theorem exists_clumpPartition (W : WinSys) (π : ℕ → ScanRule 𝔯) :
    Nonempty (ClumpPartition W π) := by
  obtain ⟨mk, ok, hmk, hok, hcov⟩ := W.exists_canonical
    (p := Pool.weightedQueryProbability π) (Pool.weightedQueryProbability_nonneg π)
    (Pool.weightedQueryProbability_le_one π)
  obtain ⟨φ, g, hφ, hweak, hg0, hg1⟩ := exists_unitInterval_weak_limits
    (fun i k => readL2 (π i) (W.interval (mk k) (ok k) (k + 1)))
    (fun i k => readL2_nonneg (π i) _) (fun i k => readL2_le_one (π i) _)
  have hφk : ∀ k, k ≤ φ k := fun k => hφ.id_le k
  refine ⟨⟨mk ∘ φ, ok ∘ φ, fun k => φ k + 1, hmk.comp hφ, fun k => hok (φ k),
    fun k => by have := hφk k; omega, ?_, g, hweak, hg0, hg1⟩⟩
  intro k
  have h := hcov (φ k)
  have hle : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (hφk k) 1
  simp only [Function.comp_apply]
  linarith

namespace ClumpPartition

variable {W : WinSys} {π : ℕ → ScanRule 𝔯} (D : ClumpPartition W π)

/-- The canonical interval `k`. -/
def J (k : ℕ) : List ℕ := W.interval (D.win k) (D.off k) (D.len k)

theorem length_J (k : ℕ) : (D.J k).length = D.len k := W.length_interval (D.valid k)

theorem nodup_J (k : ℕ) : (D.J k).Nodup := W.nodup_interval _ _ _

/-- The fixed Borel representative. -/
noncomputable def representative (i : ℕ) : (ℕ → Fin 𝔯) → ℝ := clippedRepresentative (D.limit i)

/-- The fixed high set. -/
noncomputable def high (i : ℕ) : Set (ℕ → Fin 𝔯) := clippedHighSet (D.limit i)

/-- The fixed low set. -/
noncomputable def low (i : ℕ) : Set (ℕ → Fin 𝔯) := clippedLowSet (D.limit i)

theorem measurable_representative (i : ℕ) : Measurable (D.representative i) :=
  measurable_clippedRepresentative _

theorem representative_bounds (i : ℕ) (Z : ℕ → Fin 𝔯) :
    0 ≤ D.representative i Z ∧ D.representative i Z ≤ 1 :=
  clippedRepresentative_bounds _ Z

theorem representative_ae_eq (i : ℕ) :
    D.representative i =ᵐ[uniformMeasure 𝔯] D.limit i :=
  clippedRepresentative_ae_eq _ (D.limit_nonneg i) (D.limit_le_one i)

theorem measurableSet_high (i : ℕ) : MeasurableSet (D.high i) :=
  measurableSet_clippedHighSet _

theorem representative_lt_one_on_low (i : ℕ) {Z : ℕ → Fin 𝔯} (hZ : Z ∈ D.low i) :
    D.representative i Z < 1 :=
  clippedRepresentative_lt_one_on_low _ hZ

theorem integrable_representative (i : ℕ) :
    Integrable (D.representative i) (uniformMeasure 𝔯) :=
  (Klr.Pool.integrable_L2 (D.limit i)).congr (D.representative_ae_eq i).symm

/-- One positive rational margin for finitely many low sets. -/
theorem exists_rational_margin (ℓ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
      ∀ i < ℓ, (uniformMeasure 𝔯).real
        {Z | Z ∈ D.low i ∧ 1 - 2 * (τ : ℝ) ≤ D.representative i Z} < η :=
  exists_rational_clipped_low_margin D.limit D.limit_nonneg D.limit_le_one ℓ hη

/-- The average missed high-set mass of the canonical intervals tends to zero. -/
theorem high_deficit_tendsto (i : ℕ) :
    Tendsto (fun k => (uniformMeasure 𝔯).real (D.high i) -
      ∫ Z in D.high i, PoolQuery.readFraction (π i) (D.J k).toFinset Z ∂(uniformMeasure 𝔯))
      atTop (𝓝 0) := by
  have hae : D.high i =ᵐ[uniformMeasure 𝔯] highSet (D.limit i) :=
    clippedHighSet_ae_eq _ (D.limit_nonneg i) (D.limit_le_one i)
  have h := (D.weak i).high_deficit
  refine h.congr fun k => ?_
  have h₁ : (uniformMeasure 𝔯).real (highSet (D.limit i)) = (uniformMeasure 𝔯).real (D.high i) :=
    measureReal_congr hae.symm
  have h₂ : (∫ Z in highSet (D.limit i), readL2 (π i) (D.J k) Z ∂(uniformMeasure 𝔯)) =
      ∫ Z in D.high i, PoolQuery.readFraction (π i) (D.J k).toFinset Z ∂(uniformMeasure 𝔯) := by
    rw [setIntegral_congr_set hae.symm]
    exact setIntegral_congr_ae (D.measurableSet_high i)
      ((Pool.averageL2_coeFn (π i) (D.J k).toFinset).mono fun Z hZ _ => hZ)
  rw [h₁]
  exact congrArg (fun x => (uniformMeasure 𝔯).real (D.high i) - x) h₂

/-- The read fractions of pools approximate the fixed representatives in `L¹` as well as in
`L²`. -/
theorem integral_abs_sub_representative_le (i : ℕ) (G : Finset ℕ) :
    (∫ Z, |PoolQuery.readFraction (π i) G Z - D.representative i Z| ∂(uniformMeasure 𝔯)) ≤
      ‖Pool.averageL2 (π i) G - D.limit i‖ := by
  calc
    _ = ∫ Z, ‖(Pool.averageL2 (π i) G - D.limit i) Z‖ ∂(uniformMeasure 𝔯) := by
      apply integral_congr_ae
      filter_upwards [Pool.averageL2_coeFn (π i) G, D.representative_ae_eq i,
        Lp.coeFn_sub (Pool.averageL2 (π i) G) (D.limit i)] with Z hav hrep hsub
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hav, hrep, Real.norm_eq_abs]
    _ ≤ _ := Pool.integral_norm_le_L2_norm _

end ClumpPartition

end KLIndep.Windows
