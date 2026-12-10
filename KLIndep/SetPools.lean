module

public import KLGen.ResiduePools

/-!
# Pools confined to an arbitrary computable infinite set of positions (base `𝔯`)

A generalization of `KLGen.ResiduePools.exists_fixed_partitions_residue_pools`. Let `e : ℕ → ℕ`
be computable and strictly increasing, and `A = range e`. Two auxiliary scans reading exactly the
positions of `A`, in increasing order, are put in front of the protected scan rules. The weighted
query probability is then `≥ 3/4` on `A` and `≤ 1/4` off `A`, so the weak-limit subsequence of the
pool construction, and with it every sufficiently accurate good pool, lies in `A`.
-/

@[expose] public section

namespace KLIndep.SetPools

open KLBase KLGen
open Filter MeasureTheory PoolConstruction
open scoped Topology BigOperators

variable {𝔯 : ℕ} [NeZero 𝔯] {e : ℕ → ℕ}

/-- A computable scan reading the positions `e 0 < e 1 < ⋯` in order. -/
def setScan (𝔯 : ℕ) (e : ℕ → ℕ) (he : Computable e) (hmono : StrictMono e) : ScanRule 𝔯 where
  query v := e v.length
  computable_query := he.comp Computable.list_length
  fresh := by
    intro v n hn h
    simp only [List.length_take, Nat.min_eq_left hn.le] at h
    exact (hmono.injective h ▸ hn).ne rfl

variable (he : Computable e) (hmono : StrictMono e)

omit [NeZero 𝔯] in
theorem reads_setScan (k : ℕ) (Z : ℕ → Fin 𝔯) :
    PoolQuery.Reads (setScan 𝔯 e he hmono) k Z ↔ k ∈ Set.range e := by
  change (∃ t, e (inputPrefix Z t).length = k) ↔ _
  simp only [length_inputPrefix]
  rfl

theorem queryProbability_setScan (k : ℕ) [Decidable (k ∈ Set.range e)] :
    Pool.queryProbability (setScan 𝔯 e he hmono) k = if k ∈ Set.range e then 1 else 0 := by
  rw [Pool.queryProbability_eq_measureReal]
  by_cases hk : k ∈ Set.range e <;> simp [hk, reads_setScan he hmono]

/-- Two auxiliary scans followed by the given family. -/
def augmented (π : ℕ → ScanRule 𝔯) : ℕ → ScanRule 𝔯
  | 0 => setScan 𝔯 e he hmono
  | 1 => setScan 𝔯 e he hmono
  | i + 2 => π i

theorem weighted_set_lower (π : ℕ → ScanRule 𝔯) {k : ℕ} (hk : k ∈ Set.range e) :
    (3 / 4 : ℝ) ≤ Pool.weightedQueryProbability (augmented he hmono π) k := by
  classical
  have h := (Pool.weighted_query_truncation (augmented he hmono π) k 2).1
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_setScan he hmono,
    hk] at h
  linarith

theorem weighted_other_upper (π : ℕ → ScanRule 𝔯) {k : ℕ} (hk : k ∉ Set.range e) :
    Pool.weightedQueryProbability (augmented he hmono π) k ≤ (1 / 4 : ℝ) := by
  classical
  have h := (Pool.weighted_query_truncation (augmented he hmono π) k 2).2
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_setScan he hmono,
    hk] at h
  exact h

theorem limsup_gt_half (π : ℕ → ScanRule 𝔯) :
    (1 / 2 : ℝ) < Pool.weightedQueryLimsup (augmented he hmono π) := by
  obtain ⟨z, hz⟩ := Pool.exists_weighted_query_upper_cutoff (augmented he hmono π)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hu := hz (e z) (hmono.id_le z)
  have hl := weighted_set_lower he hmono π (k := e z) ⟨z, rfl⟩
  linarith

theorem eventually_mem (π : ℕ → ScanRule 𝔯) {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented he hmono π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented he hmono π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented he hmono π)))) :
    ∀ᶠ n : ℕ in atTop, Q.position n ∈ Set.range e := by
  have hev := hp.eventually (lt_mem_nhds (limsup_gt_half he hmono π))
  filter_upwards [hev] with n hn
  by_contra hother
  have h := weighted_other_upper he hmono π hother
  dsimp only [Function.comp_def] at hn
  linarith

/-- The first auxiliary scan has a full-measure high set. -/
theorem high_zero_measure (π : ℕ → ScanRule 𝔯) {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented he hmono π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented he hmono π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented he hmono π)))) :
    (uniformMeasure 𝔯).real (Q.high 0) = 1 := by
  classical
  have hq : (fun n => Pool.queryProbability (augmented he hmono π 0) (Q.position n))
      =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_mem he hmono π Q hp] with n hn
    simp [augmented, queryProbability_setScan he hmono, hn]
  have hi : (∫ Z, Q.limit 0 Z ∂uniformMeasure 𝔯) = 1 :=
    tendsto_nhds_unique (Q.queryProbability_tendsto 0)
      (tendsto_const_nhds.congr' hq.symm)
  have hrep : Q.representative 0 =ᵐ[uniformMeasure 𝔯] (fun _ => (1 : ℝ)) := by
    apply (integral_eq_iff_of_ae_le
      ((Klr.Pool.integrable_L2 (Q.limit 0)).congr (Q.representative_ae_eq 0).symm)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun Z => (Q.representative_bounds 0 Z).2)).mp
    rw [Q.integral_representative, hi]
    simp
  have hs : Q.high 0 =ᵐ[uniformMeasure 𝔯] Set.univ := by
    filter_upwards [hrep] with Z hZ
    change (Q.representative 0 Z = 1) ↔ (Z ∈ Set.univ)
    simp [hZ]
  rw [measureReal_congr hs]
  simp

/-- Every sufficiently accurate good pool for the augmented family lies in `A`. -/
theorem mem_of_goodPool {π : ℕ → ScanRule 𝔯} {H : ℕ → Set (ℕ → Fin 𝔯)}
    (hH : (uniformMeasure 𝔯).real (H 0) = 1) {ℓ z N : ℕ} {η : ℝ} {τ : ℚ} {G : List ℕ}
    (hη : η < 1) (hG : GoodPool (augmented he hmono π) H (ℓ + 2) η z τ N G) :
    ∀ b ∈ G, b ∈ Set.range e := by
  intro b hb
  by_contra hother
  have hh := (hG.2.2.2 0 (by omega)).1
  have hset : {Z | Z ∈ H 0 ∧ ∃ k ∈ G, ¬ PoolQuery.Reads (augmented he hmono π 0) k Z} = H 0 := by
    ext Z
    constructor
    · exact And.left
    · intro hZ
      exact ⟨hZ, b, hb, by simpa [augmented, reads_setScan he hmono] using hother⟩
  rw [hset, hH] at hh
  linarith

theorem strip_goodPool {π : ℕ → ScanRule 𝔯} {H : ℕ → Set (ℕ → Fin 𝔯)}
    {ℓ z N : ℕ} {η ε : ℝ} {τ : ℚ} {G : List ℕ} (hη : η ≤ ε)
    (hG : GoodPool (augmented he hmono π) H (ℓ + 2) η z τ N G) :
    GoodPool π (fun i => H (i + 2)) ℓ ε z τ N G := by
  refine ⟨hG.1, hG.2.1, hG.2.2.1, ?_⟩
  intro i hi
  have h := hG.2.2.2 (i + 2) (by omega)
  exact ⟨h.1.trans_le hη, h.2.trans_le hη⟩

include he hmono in
/-- **Pools in an arbitrary computable infinite set.** The fixed-advice search produces good pools
whose positions all lie in `range e`. -/
theorem exists_fixed_partitions_set_pools (π : ℕ → ScanRule 𝔯) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
          ∃ c : Nat.Partrec.Code, ∀ᶠ N : ℕ in atTop,
            ∃ G : List ℕ, PoolAdvice.encodePool G ∈ c.eval N ∧
              GoodPool π H ℓ η z τ N G ∧ ∀ b ∈ G, b ∈ Set.range e := by
  obtain ⟨a, Q, ha, hp, _⟩ := Pool.exists_weighted_queryPartition (augmented he hmono π)
  refine ⟨fun i => Q.high (i + 2), fun i => Q.measurableSet_high (i + 2), ?_⟩
  intro ℓ η hη z
  let ε := min η (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min hη (by norm_num)
  obtain ⟨P⟩ := PoolAdvice.exists_fixedParameters Q (ℓ + 2) hε z
  obtain ⟨c, hc⟩ := FixedParameters.exists_eventual_goodPool_program P ha hp
  refine ⟨P.margin, P.margin_pos, P.margin_lt_quarter, c, ?_⟩
  filter_upwards [hc] with N hN
  obtain ⟨G, hcode, hG⟩ := hN
  exact ⟨G, hcode, strip_goodPool he hmono (min_le_left _ _) hG,
    mem_of_goodPool he hmono (high_zero_measure he hmono π Q hp)
      ((min_le_right _ _).trans_lt (by norm_num)) hG⟩

end KLIndep.SetPools
