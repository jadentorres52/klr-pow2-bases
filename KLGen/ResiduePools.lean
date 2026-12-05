module

public import KLGen.LM.PoolConstruction
public import KLGen.LM.StageReconstruction
public import KLGen.BlockRespecting
public import KLBase.ResiduePools

/-!
# Common Borel partitions for pools in two adjacent residue classes (base `𝔯`)

The base-`𝔯` counterpart of `KLBase.ResiduePools`. Two auxiliary scans reading
exactly the positions congruent to `ρ` modulo `M` force the weighted pool
construction to select pools in that residue class. If every position
`k ≡ ρ (mod M)` lies in the same `a`-block as `k + 1`, then a block-respecting
scan eventually reads `k` exactly when it eventually reads `k + 1`, so shifting
a completed pool by one preserves both missed-position estimates and gives
pools in the residue class `ρ + 1`.
-/

@[expose] public section

namespace KLGen

open KLBase

namespace BlockRespecting

variable {𝔯 a : ℕ} {π : ScanRule 𝔯}

theorem query_inputPrefix (h : BlockRespecting a π) (ha : 0 < a) (Z : ℕ → Fin 𝔯) (t : ℕ) :
    π.query (inputPrefix Z (a * (t / a))) % a = 0 ∧
      π.query (inputPrefix Z t) = π.query (inputPrefix Z (a * (t / a))) + t % a := by
  have hl : (inputPrefix Z (a * (t / a))).length % a = 0 := by
    simp [Nat.mul_mod_right]
  obtain ⟨h0, h1⟩ := h _ hl
  refine ⟨h0, ?_⟩
  have ht : t = a * (t / a) + t % a := (Nat.div_add_mod t a).symm
  conv_lhs => rw [ht, inputPrefix_add]
  rw [h1 _ (by simp; exact Nat.mod_lt _ ha)]
  simp

/-- A block-respecting scan eventually reads a position exactly when it
eventually reads any other position of the same block. -/
theorem reads_iff (h : BlockRespecting a π) (ha : 0 < a) {k k' : ℕ} (hk : k / a = k' / a)
    (Z : ℕ → Fin 𝔯) : PoolQuery.Reads π k Z ↔ PoolQuery.Reads π k' Z := by
  have key : ∀ {k k' : ℕ}, k / a = k' / a → PoolQuery.Reads π k Z → PoolQuery.Reads π k' Z := by
    intro k k' hk ⟨t, ht⟩
    obtain ⟨h0, h1⟩ := h.query_inputPrefix ha Z t
    set B := π.query (inputPrefix Z (a * (t / a))) with hB
    change π.query (inputPrefix Z t) = k at ht
    have hkB : k = B + t % a := by rw [← ht, h1]
    have hBk : B / a = k / a := by
      rw [hkB, Nat.add_div_of_dvd_right (Nat.dvd_of_mod_eq_zero h0), Nat.div_eq_of_lt
        (Nat.mod_lt _ ha), Nat.add_zero]
    have hk'B : k' = B + k' % a := by
      have e1 := Nat.div_add_mod k' a
      have e2 := Nat.div_add_mod B a
      have e3 : k' / a = B / a := hk.symm.trans hBk.symm
      rw [e3] at e1
      omega
    refine ⟨a * (t / a) + k' % a, ?_⟩
    obtain ⟨h0', h1'⟩ := h.query_inputPrefix ha Z (a * (t / a) + k' % a)
    have hd : (a * (t / a) + k' % a) / a = t / a := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), Nat.add_zero]
    have hm : (a * (t / a) + k' % a) % a = k' % a := by
      rw [Nat.mul_add_mod, Nat.mod_mod]
    change π.query (inputPrefix Z (a * (t / a) + k' % a)) = k'
    rw [h1', hd, hm, ← hB, ← hk'B]
  exact ⟨key hk, key hk.symm⟩

end BlockRespecting

namespace ResiduePools

open Filter MeasureTheory PoolConstruction
open scoped Topology BigOperators

variable {𝔯 : ℕ} [NeZero 𝔯] {M ρ : ℕ}

/-- A computable scan reading the positions congruent to `ρ` modulo `M` in order. -/
def residueScan (𝔯 M ρ : ℕ) (hM : 0 < M) : ScanRule 𝔯 where
  query v := ρ + M * v.length
  computable_query := Primrec.nat_add.to_comp.comp (Computable.const ρ)
    (Primrec.nat_mul.to_comp.comp (Computable.const M) Computable.list_length)
  fresh := by
    intro v n hn h
    simp only [List.length_take, Nat.min_eq_left hn.le] at h
    have := Nat.eq_of_mul_eq_mul_left hM (by omega : M * n = M * v.length)
    omega

theorem reads_residueScan (hρ : ρ < M) (k : ℕ) (Z : ℕ → Fin 𝔯) :
    PoolQuery.Reads (residueScan 𝔯 M ρ (lt_of_le_of_lt (Nat.zero_le _) hρ)) k Z ↔
      k % M = ρ := by
  change (∃ t, ρ + M * (inputPrefix Z t).length = k) ↔ _
  simp only [length_inputPrefix]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  · intro hk
    refine ⟨k / M, ?_⟩
    have := Nat.div_add_mod k M
    omega

theorem queryProbability_residueScan (hρ : ρ < M) (k : ℕ) :
    Pool.queryProbability (residueScan 𝔯 M ρ (lt_of_le_of_lt (Nat.zero_le _) hρ)) k =
      if k % M = ρ then 1 else 0 := by
  rw [Pool.queryProbability_eq_measureReal]
  by_cases hk : k % M = ρ <;> simp [hk, reads_residueScan hρ]

/-- Two auxiliary scans followed by the given family. -/
def augmented (hρ : ρ < M) (π : ℕ → ScanRule 𝔯) : ℕ → ScanRule 𝔯
  | 0 => residueScan 𝔯 M ρ (lt_of_le_of_lt (Nat.zero_le _) hρ)
  | 1 => residueScan 𝔯 M ρ (lt_of_le_of_lt (Nat.zero_le _) hρ)
  | i + 2 => π i

theorem weighted_residue_lower (hρ : ρ < M) (π : ℕ → ScanRule 𝔯) {k : ℕ} (hk : k % M = ρ) :
    (3 / 4 : ℝ) ≤ Pool.weightedQueryProbability (augmented hρ π) k := by
  have h := (Pool.weighted_query_truncation (augmented hρ π) k 2).1
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_residueScan hρ,
    hk] at h
  linarith

theorem weighted_other_upper (hρ : ρ < M) (π : ℕ → ScanRule 𝔯) {k : ℕ} (hk : k % M ≠ ρ) :
    Pool.weightedQueryProbability (augmented hρ π) k ≤ (1 / 4 : ℝ) := by
  have h := (Pool.weighted_query_truncation (augmented hρ π) k 2).2
  norm_num [Finset.sum_range_succ, augmented, Pool.weight, queryProbability_residueScan hρ,
    hk] at h
  exact h

theorem limsup_gt_half (hρ : ρ < M) (π : ℕ → ScanRule 𝔯) :
    (1 / 2 : ℝ) < Pool.weightedQueryLimsup (augmented hρ π) := by
  obtain ⟨z, hz⟩ := Pool.exists_weighted_query_upper_cutoff (augmented hρ π)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hρ
  have hzle : z ≤ ρ + M * z := le_add_left (Nat.le_mul_of_pos_left z hM)
  have hu := hz (ρ + M * z) hzle
  have hl := weighted_residue_lower hρ π (k := ρ + M * z)
    (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ])
  linarith

theorem eventually_residue (hρ : ρ < M) {π : ℕ → ScanRule 𝔯} {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented hρ π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented hρ π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented hρ π)))) :
    ∀ᶠ n : ℕ in atTop, Q.position n % M = ρ := by
  have he := hp.eventually (lt_mem_nhds (limsup_gt_half hρ π))
  filter_upwards [he] with n hn
  by_contra hother
  have h := weighted_other_upper hρ π hother
  dsimp only [Function.comp_def] at hn
  linarith

/-- The first auxiliary scan has a full-measure high set. -/
theorem high_zero_measure (hρ : ρ < M) {π : ℕ → ScanRule 𝔯} {a : ℕ → ℕ}
    (Q : Pool.QueryPartition (augmented hρ π) a)
    (hp : Tendsto (Pool.weightedQueryProbability (augmented hρ π) ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup (augmented hρ π)))) :
    (uniformMeasure 𝔯).real (Q.high 0) = 1 := by
  have hq : (fun n => Pool.queryProbability (augmented hρ π 0) (Q.position n))
      =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_residue hρ Q hp] with n hn
    simp [augmented, queryProbability_residueScan hρ, hn]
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

/-- Every sufficiently accurate good pool for the augmented family lies in the residue class. -/
theorem residue_of_goodPool (hρ : ρ < M) {π : ℕ → ScanRule 𝔯} {H : ℕ → Set (ℕ → Fin 𝔯)}
    (hH : (uniformMeasure 𝔯).real (H 0) = 1) {ℓ z N : ℕ} {η : ℝ} {τ : ℚ} {G : List ℕ}
    (hη : η < 1) (hG : GoodPool (augmented hρ π) H (ℓ + 2) η z τ N G) :
    ∀ b ∈ G, b % M = ρ := by
  intro b hb
  by_contra hother
  have hh := (hG.2.2.2 0 (by omega)).1
  have he : {Z | Z ∈ H 0 ∧ ∃ k ∈ G, ¬ PoolQuery.Reads (augmented hρ π 0) k Z} = H 0 := by
    ext Z
    constructor
    · exact And.left
    · intro hZ
      exact ⟨hZ, b, hb, by simpa [augmented, reads_residueScan hρ] using hother⟩
  rw [he, hH] at hh
  linarith

theorem strip_goodPool (hρ : ρ < M) {π : ℕ → ScanRule 𝔯} {H : ℕ → Set (ℕ → Fin 𝔯)}
    {ℓ z N : ℕ} {η ε : ℝ} {τ : ℚ} {G : List ℕ} (hη : η ≤ ε)
    (hG : GoodPool (augmented hρ π) H (ℓ + 2) η z τ N G) :
    GoodPool π (fun i => H (i + 2)) ℓ ε z τ N G := by
  refine ⟨hG.1, hG.2.1, hG.2.2.1, ?_⟩
  intro i hi
  have h := hG.2.2.2 (i + 2) (by omega)
  exact ⟨h.1.trans_le hη, h.2.trans_le hη⟩

/-- The fixed-advice search produces pools confined to the residue class. -/
theorem exists_fixed_partitions_residue_pools (hρ : ρ < M) (π : ℕ → ScanRule 𝔯) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
          ∃ e : Nat.Partrec.Code, ∀ᶠ N : ℕ in atTop,
            ∃ G : List ℕ, PoolAdvice.encodePool G ∈ e.eval N ∧
              GoodPool π H ℓ η z τ N G ∧ ∀ b ∈ G, b % M = ρ := by
  obtain ⟨a, Q, ha, hp, _⟩ := Pool.exists_weighted_queryPartition (augmented hρ π)
  refine ⟨fun i => Q.high (i + 2), fun i => Q.measurableSet_high (i + 2), ?_⟩
  intro ℓ η hη z
  let ε := min η (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min hη (by norm_num)
  obtain ⟨P⟩ := PoolAdvice.exists_fixedParameters Q (ℓ + 2) hε z
  obtain ⟨e, he⟩ := FixedParameters.exists_eventual_goodPool_program P ha hp
  refine ⟨P.margin, P.margin_pos, P.margin_lt_quarter, e, ?_⟩
  filter_upwards [he] with N hN
  obtain ⟨G, hcode, hG⟩ := hN
  exact ⟨G, hcode, strip_goodPool hρ (min_le_left _ _) hG,
    residue_of_goodPool hρ (high_zero_measure hρ Q hp)
      ((min_le_right _ _).trans_lt (by norm_num)) hG⟩

/-! ### Shifting pools by one inside a block -/

variable {a : ℕ}

theorem reads_add_shift {π : ScanRule 𝔯} (ha : 0 < a) (hπ : BlockRespecting a π)
    (hshare : KLBase.ResiduePools.SharesBlock a M ρ) {k e : ℕ} (hk : k % M = ρ) (he : e < 2)
    (Z : ℕ → Fin 𝔯) :
    PoolQuery.Reads π (k + e) Z ↔ PoolQuery.Reads π k Z := by
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · simp
  · exact hπ.reads_iff ha (hshare k hk) Z

theorem missedCount_map_add {π : ScanRule 𝔯} (ha : 0 < a) (hπ : BlockRespecting a π)
    (hshare : KLBase.ResiduePools.SharesBlock a M ρ) (G : List ℕ) (hG : ∀ k ∈ G, k % M = ρ)
    (e : ℕ) (he : e < 2) (Z : ℕ → Fin 𝔯) :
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

theorem goodPool_map_add {π : ℕ → ScanRule 𝔯} (ha : 0 < a)
    (hπ : ∀ i, BlockRespecting a (π i)) (hshare : KLBase.ResiduePools.SharesBlock a M ρ)
    {H : ℕ → Set (ℕ → Fin 𝔯)} {ℓ z N : ℕ} {η : ℝ} {τ : ℚ} {G : List ℕ}
    (hG : GoodPool π H ℓ η z τ N G) (hres : ∀ k ∈ G, k % M = ρ) (e : ℕ) (he : e < 2) :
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

/-- A pool program can be post-composed with a shift of all positions. -/
theorem exists_shifted_program (e : Nat.Partrec.Code) (c : ℕ) :
    ∃ e' : Nat.Partrec.Code, ∀ M G,
      PoolAdvice.encodePool G ∈ e.eval M →
      PoolAdvice.encodePool (G.map (· + c)) ∈ e'.eval M := by
  have hm : Computable (fun G : List ℕ => G.map (· + c)) :=
    (Primrec.list_map Primrec.id
      (Primrec.nat_add.comp Primrec.snd (Primrec.const c)).to₂).to_comp
  let f : ℕ → Part (List ℕ) := fun M =>
    (e.eval M).map (fun k => (StageReconstruction.decodePool k).map (· + c))
  have hf : Partrec f :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const e) Computable.id).map
      ((hm.comp StageReconstruction.computable_decodePool).comp Computable.snd)
  obtain ⟨e', he'⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨e', fun M G hG => ?_⟩
  rw [he']
  simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some]
  refine Part.mem_map_iff _ |>.mpr ⟨G.map (· + c), ?_, rfl⟩
  exact Part.mem_map_iff _ |>.mpr ⟨_, hG, by simp⟩

/-- One fixed family of Borel partitions supplies pools in both residue classes
`ρ` and `ρ + 1`, the class being selected before the fixed pool program. -/
theorem exists_fixed_partitions_shifted_pools (hρ : ρ + 1 < M) (ha : 0 < a)
    (π : ℕ → ScanRule 𝔯) (hπ : ∀ i, BlockRespecting a (π i))
    (hshare : KLBase.ResiduePools.SharesBlock a M ρ) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z e : ℕ, e < 2 →
        ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
          ∃ p : Nat.Partrec.Code, ∀ᶠ N : ℕ in atTop,
            ∃ G : List ℕ, PoolAdvice.encodePool G ∈ p.eval N ∧
              GoodPool π H ℓ η z τ N G ∧ ∀ b ∈ G, b % M = ρ + e := by
  obtain ⟨H, hH, hpool⟩ := exists_fixed_partitions_residue_pools (by omega : ρ < M) π
  refine ⟨H, hH, ?_⟩
  intro ℓ η hη z e he
  obtain ⟨τ, hτ, hτlt, p, hp⟩ := hpool ℓ η hη z
  obtain ⟨p', hp'⟩ := exists_shifted_program p e
  refine ⟨τ, hτ, hτlt, p', ?_⟩
  filter_upwards [hp] with N hN
  obtain ⟨G, hcode, hG, hGres⟩ := hN
  refine ⟨G.map (· + e), hp' N G hcode, goodPool_map_add ha hπ hshare hG hGres e he, ?_⟩
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have h := hGres k hk
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : e < M), Nat.mod_eq_of_lt (by omega)]

end ResiduePools

end KLGen
