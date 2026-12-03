module

public import Klr.PoolConstruction
public import Klr.StageReconstruction
public import Klr.ParityPools
public import KLBase.BlockRespecting

/-!
# Common Borel partitions for pools in two adjacent residue classes

This generalizes `Klr.ParityPools`. Two auxiliary scans reading exactly the
positions congruent to `r` modulo `M` force the weighted pool construction to
select pools in that residue class. If every position `k ≡ r (mod M)` lies in
the same `a`-block as `k + 1`, then a block-respecting scan eventually reads
`k` exactly when it eventually reads `k + 1`, so shifting a completed pool by
one preserves both missed-position estimates and gives pools in the residue
class `r + 1`. The auxiliary scans are used only to select pools.
-/

@[expose] public section

namespace KLBase.ResiduePools

open Klr Filter MeasureTheory PoolConstruction
open scoped Topology BigOperators

variable {M r : ℕ}

/-- A computable scan reading the positions congruent to `r` modulo `M` in order. -/
def residueScan (M r : ℕ) (hM : 0 < M) : Klr.ScanRule where
  query v := r + M * v.length
  computable_query := Primrec.nat_add.to_comp.comp (Computable.const r)
    (Primrec.nat_mul.to_comp.comp (Computable.const M) Computable.list_length)
  fresh := by
    intro v n hn h
    simp only [List.length_take, Nat.min_eq_left hn.le] at h
    have := Nat.eq_of_mul_eq_mul_left hM (by omega : M * n = M * v.length)
    omega

theorem reads_residueScan (hr : r < M) (k : ℕ) (Z : Cantor) :
    PoolQuery.Reads (residueScan M r (lt_of_le_of_lt (Nat.zero_le _) hr)) k Z ↔ k % M = r := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  change (∃ t, r + M * (ScanRule.inputPrefix Z t).length = k) ↔ _
  simp only [ScanRule.inputPrefix, List.length_map, List.length_range]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro hk
    refine ⟨k / M, ?_⟩
    have := Nat.div_add_mod k M
    omega

theorem queryProbability_residueScan (hr : r < M) (k : ℕ) :
    Pool.queryProbability (residueScan M r (lt_of_le_of_lt (Nat.zero_le _) hr)) k =
      if k % M = r then 1 else 0 := by
  rw [Pool.queryProbability_eq_measureReal]
  by_cases hk : k % M = r <;> simp [hk, reads_residueScan hr]

/-- The two auxiliary weights sum to three quarters. -/
def augmented (hr : r < M) (π : ℕ → Klr.ScanRule) : ℕ → Klr.ScanRule
  | 0 => residueScan M r (lt_of_le_of_lt (Nat.zero_le _) hr)
  | 1 => residueScan M r (lt_of_le_of_lt (Nat.zero_le _) hr)
  | i + 2 => π i

theorem weighted_residue_lower (hr : r < M) (π : ℕ → Klr.ScanRule) {k : ℕ} (hk : k % M = r) :
    (3 / 4 : ℝ) ≤ Pool.weightedQueryProbability (augmented hr π) k := by
  have h := (Pool.weighted_query_truncation (augmented hr π) k 2).1
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_residueScan hr,
    hk] at h
  linarith

theorem weighted_other_upper (hr : r < M) (π : ℕ → Klr.ScanRule) {k : ℕ} (hk : k % M ≠ r) :
    Pool.weightedQueryProbability (augmented hr π) k ≤ (1 / 4 : ℝ) := by
  have h := (Pool.weighted_query_truncation (augmented hr π) k 2).2
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_residueScan hr,
    hk] at h
  exact h

theorem limsup_gt_half (hr : r < M) (π : ℕ → Klr.ScanRule) :
    (1 / 2 : ℝ) < Pool.weightedQueryLimsup (augmented hr π) := by
  obtain ⟨z, hz⟩ := Pool.exists_weighted_query_upper_cutoff (augmented hr π)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  have hzle : z ≤ r + M * z := le_add_left (Nat.le_mul_of_pos_left z hM)
  have hu := hz (r + M * z) hzle
  have hl := weighted_residue_lower hr π (k := r + M * z)
    (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
  linarith

theorem eventually_residue (hr : r < M) {π : ℕ → Klr.ScanRule} {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented hr π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented hr π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented hr π)))) :
    ∀ᶠ n : ℕ in atTop, Q.position n % M = r := by
  have he := hp.eventually (lt_mem_nhds (limsup_gt_half hr π))
  filter_upwards [he] with n hn
  by_contra hother
  have h := weighted_other_upper hr π hother
  dsimp only [Function.comp_def] at hn
  linarith

/-- The first auxiliary scan has a full-measure high set. -/
theorem high_zero_measure (hr : r < M) {π : ℕ → Klr.ScanRule} {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented hr π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented hr π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented hr π)))) :
    fairCoin.real (Q.high 0) = 1 := by
  have hq : (fun n => Pool.queryProbability (augmented hr π 0) (Q.position n))
      =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_residue hr Q hp] with n hn
    simp [augmented, queryProbability_residueScan hr, hn]
  have hi : (∫ Z, Q.limit 0 Z ∂fairCoin) = 1 :=
    tendsto_nhds_unique (Q.queryProbability_tendsto 0)
      (tendsto_const_nhds.congr' hq.symm)
  have hrep : Q.representative 0 =ᵐ[fairCoin] (fun _ => (1 : ℝ)) := by
    apply (integral_eq_iff_of_ae_le
      ((Pool.integrable_L2 (Q.limit 0)).congr (Q.representative_ae_eq 0).symm)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun Z => (Q.representative_bounds 0 Z).2)).mp
    rw [Q.integral_representative, hi]
    simp
  have hs : Q.high 0 =ᵐ[fairCoin] Set.univ := by
    filter_upwards [hrep] with Z hZ
    change (Q.representative 0 Z = 1) ↔ (Z ∈ Set.univ)
    simp [hZ]
  rw [measureReal_congr hs]
  simp

/-- Every sufficiently accurate good pool for the augmented family lies in the residue class. -/
theorem residue_of_goodPool (hr : r < M) {π : ℕ → Klr.ScanRule} {H : ℕ → Set Cantor}
    (hH : fairCoin.real (H 0) = 1) {ℓ z N : ℕ} {η : ℝ} {τ : ℚ} {G : List ℕ}
    (hη : η < 1) (hG : GoodPool (augmented hr π) H (ℓ + 2) η z τ N G) :
    ∀ b ∈ G, b % M = r := by
  intro b hb
  by_contra hother
  have hh := (hG.2.2.2 0 (by omega)).1
  have he : {Z | Z ∈ H 0 ∧ ∃ k ∈ G, ¬ PoolQuery.Reads (augmented hr π 0) k Z} = H 0 := by
    ext Z
    constructor
    · exact And.left
    · intro hZ
      exact ⟨hZ, b, hb, by simpa [augmented, reads_residueScan hr] using hother⟩
  rw [he, hH] at hh
  linarith

theorem strip_goodPool (hr : r < M) {π : ℕ → Klr.ScanRule} {H : ℕ → Set Cantor}
    {ℓ z N : ℕ} {η ε : ℝ} {τ : ℚ} {G : List ℕ} (hη : η ≤ ε)
    (hG : GoodPool (augmented hr π) H (ℓ + 2) η z τ N G) :
    GoodPool π (fun i => H (i + 2)) ℓ ε z τ N G := by
  refine ⟨hG.1, hG.2.1, hG.2.2.1, ?_⟩
  intro i hi
  have h := hG.2.2.2 (i + 2) (by omega)
  exact ⟨h.1.trans_le hη, h.2.trans_le hη⟩

/-- The fixed-advice search produces pools confined to the residue class. -/
theorem exists_fixed_partitions_residue_pools (hr : r < M) (π : ℕ → Klr.ScanRule) :
    ∃ H : ℕ → Set Cantor, (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
          ∃ e : Nat.Partrec.Code, ∀ᶠ N : ℕ in atTop,
            ∃ G : List ℕ, PoolAdvice.encodePool G ∈ e.eval N ∧
              GoodPool π H ℓ η z τ N G ∧ ∀ b ∈ G, b % M = r := by
  obtain ⟨a, Q, ha, hp, _⟩ := Pool.exists_weighted_queryPartition (augmented hr π)
  refine ⟨fun i => Q.high (i + 2), fun i => Q.measurableSet_high (i + 2), ?_⟩
  intro ℓ η hη z
  let ε := min η (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min hη (by norm_num)
  obtain ⟨P⟩ := PoolAdvice.exists_fixedParameters Q (ℓ + 2) hε z
  obtain ⟨e, he⟩ := FixedParameters.exists_eventual_goodPool_program P ha hp
  refine ⟨P.margin, P.margin_pos, P.margin_lt_quarter, e, ?_⟩
  filter_upwards [he] with N hN
  obtain ⟨G, hcode, hG⟩ := hN
  exact ⟨G, hcode, strip_goodPool hr (min_le_left _ _) hG,
    residue_of_goodPool hr (high_zero_measure hr Q hp)
      ((min_le_right _ _).trans_lt (by norm_num)) hG⟩

/-! ### Shifting pools by one inside a block -/

variable {a : ℕ}

/-- Positions congruent to `r` modulo `M` share their `a`-block with the next position. -/
def SharesBlock (a M r : ℕ) : Prop := ∀ k, k % M = r → (k + 1) / a = k / a

theorem reads_add_shift {π : Klr.ScanRule} (ha : 0 < a) (hπ : BlockRespecting a π)
    (hshare : SharesBlock a M r) {k e : ℕ} (hk : k % M = r) (he : e < 2) (Z : Cantor) :
    PoolQuery.Reads π (k + e) Z ↔ PoolQuery.Reads π k Z := by
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · simp
  · exact hπ.reads_iff ha (hshare k hk) Z

theorem missedCount_map_add {π : Klr.ScanRule} (ha : 0 < a) (hπ : BlockRespecting a π)
    (hshare : SharesBlock a M r) (G : List ℕ) (hG : ∀ k ∈ G, k % M = r) (e : ℕ) (he : e < 2)
    (Z : Cantor) :
    PoolQuery.missedCount π (G.map (· + e)).toFinset Z =
      PoolQuery.missedCount π G.toFinset Z := by
  classical
  have hm : (G.map (· + e)).toFinset = G.toFinset.image (· + e) := by
    ext k
    simp
  simp only [PoolQuery.missedCount, hm, Finset.filter_image]
  have heq : G.toFinset.filter (fun k => ¬ PoolQuery.Reads π (k + e) Z) =
      G.toFinset.filter (fun k => ¬ PoolQuery.Reads π k Z) := by
    apply Finset.filter_congr
    intro k hk
    exact not_congr (reads_add_shift ha hπ hshare (hG k (List.mem_toFinset.mp hk)) he Z)
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

theorem goodPool_map_add {π : ℕ → Klr.ScanRule} (ha : 0 < a)
    (hπ : ∀ i, BlockRespecting a (π i)) (hshare : SharesBlock a M r)
    {H : ℕ → Set Cantor} {ℓ z N : ℕ} {η : ℝ} {τ : ℚ} {G : List ℕ}
    (hG : GoodPool π H ℓ η z τ N G) (hres : ∀ k ∈ G, k % M = r) (e : ℕ) (he : e < 2) :
    GoodPool π H ℓ η z τ N (G.map (· + e)) := by
  refine ⟨by simpa using hG.1, hG.2.1.map (fun _ _ h => Nat.add_right_cancel h), ?_, ?_⟩
  · intro k hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
    exact (hG.2.2.1 b hb).trans (Nat.le_add_right _ _)
  · intro i hi
    have hreads : ∀ Z, (∃ k ∈ G.map (· + e), ¬ PoolQuery.Reads (π i) k Z) ↔
        ∃ k ∈ G, ¬ PoolQuery.Reads (π i) k Z := by
      intro Z
      constructor
      · rintro ⟨k, hk, hm⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
        exact ⟨b, hb, (not_congr (reads_add_shift ha (hπ i) hshare (hres b hb) he Z)).mp hm⟩
      · rintro ⟨k, hk, hm⟩
        exact ⟨k + e, List.mem_map.mpr ⟨k, hk, rfl⟩,
          (not_congr (reads_add_shift ha (hπ i) hshare (hres k hk) he Z)).mpr hm⟩
    simpa only [hreads, missedCount_map_add ha (hπ i) hshare G hres e he] using hG.2.2.2 i hi

/-- One fixed family of Borel partitions supplies pools in both residue classes
`r` and `r + 1`, the class being selected before the fixed pool program. -/
theorem exists_fixed_partitions_shifted_pools (hr : r + 1 < M) (ha : 0 < a)
    (π : ℕ → Klr.ScanRule) (hπ : ∀ i, BlockRespecting a (π i)) (hshare : SharesBlock a M r) :
    ∃ H : ℕ → Set Cantor, (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z e : ℕ, e < 2 →
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
          ∃ p : Nat.Partrec.Code, ∀ᶠ N : ℕ in atTop,
            ∃ G : List ℕ, PoolAdvice.encodePool G ∈ p.eval N ∧
              GoodPool π H ℓ η z τ N G ∧ ∀ b ∈ G, b % M = r + e := by
  obtain ⟨H, hH, hpool⟩ := exists_fixed_partitions_residue_pools (by omega : r < M) π
  refine ⟨H, hH, ?_⟩
  intro ℓ η hη z e he
  obtain ⟨τ, hτ, hτlt, p, hp⟩ := hpool ℓ η hη z
  obtain ⟨p', hp'⟩ := ParityPools.exists_shifted_program p e
  refine ⟨τ, hτ, hτlt, p', ?_⟩
  filter_upwards [hp] with N hN
  obtain ⟨G, hcode, hG, hGres⟩ := hN
  refine ⟨G.map (· + e), hp' N G hcode, goodPool_map_add ha hπ hshare hG hGres e he, ?_⟩
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have h := hGres k hk
  have hkM := Nat.div_add_mod k M
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : e < M), Nat.mod_eq_of_lt (by omega)]

end KLBase.ResiduePools
