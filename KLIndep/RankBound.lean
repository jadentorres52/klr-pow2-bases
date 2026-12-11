module

public import KLIndep.Slice
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The rank bound for carries

* `uniform_iInter`: events on pairwise disjoint finite coordinate sets are independent.
* `uniform_window`: a window of `g` digits takes the values in a set `V` with probability
  `#(V ∩ [0, b^g)) · b^(-g)`.
* `exists_injective_coords`: a surjective linear map `(Z/𝔭)^S → (Z/𝔭)^r` is injective on vectors
  supported in some `T ⊆ S` with `r ≤ |T|`.
* `rank_bound`: if `κ_s`, `s ∈ S`, depend on pairwise disjoint coordinate sets and take each value
  with probability at most `λ ≤ 1`, then `L κ = w` has probability at most `λ^r`.
-/

@[expose] public section

namespace KLIndep.RankBound

open MeasureTheory ProbabilityTheory KLBase KLGen KLIndep.Slice
open scoped ENNReal BigOperators

variable {𝔯 : ℕ} [NeZero 𝔯]

/-- **Independence** of events on pairwise disjoint coordinate sets. -/
theorem uniform_iInter {ι : Type*} (T : Finset ι) (G : ι → Finset ℕ)
    (hG : (T : Set ι).PairwiseDisjoint G) (E : ι → Set (ℕ → Fin 𝔯))
    (hE : ∀ i ∈ T, DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ E i) (G i : Set ℕ)) :
    uniformMeasure 𝔯 (⋂ i ∈ T, E i) = ∏ i ∈ T, uniformMeasure 𝔯 (E i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hG' : (T : Set ι).PairwiseDisjoint G := hG.subset (by simp)
    rw [Finset.prod_insert ha, ← ih hG' (fun i hi => hE i (Finset.mem_insert_of_mem hi))]
    have hset : (⋂ i ∈ insert a T, E i) = E a ∩ ⋂ i ∈ T, E i := by
      ext X; simp
    rw [hset]
    apply KLGen.uniformMeasure_inter_of_disjoint_support _ _ (G a) (T.biUnion G)
    · exact hE a (Finset.mem_insert_self a T)
    · intro X Y h
      simp only [Set.mem_iInter, eq_iff_iff]
      constructor
      · intro hX i hi
        have := hE i (Finset.mem_insert_of_mem hi)
          (fun n hn => h n (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩))
        simp only [eq_iff_iff] at this
        exact this.mp (hX i hi)
      · intro hY i hi
        have := hE i (Finset.mem_insert_of_mem hi)
          (fun n hn => h n (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩))
        simp only [eq_iff_iff] at this
        exact this.mpr (hY i hi)
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hG (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))

/-! ### Windows of digits -/

variable {b : ℕ}

theorem prefixVal_eq_sum (Y : ℕ → Fin b) (n : ℕ) :
    prefixVal b Y n = ∑ k : Fin n, (Y k : ℕ) * b ^ (n - 1 - k) := by
  induction n with
  | zero => simp [prefixVal]
  | succ n ih =>
    rw [prefixVal, ih, Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hk : (k : ℕ) < n := k.isLt
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
    ring

theorem prefixVal_eq_finFunction (Y : ℕ → Fin b) (n : ℕ) :
    prefixVal b Y n = (finFunctionFinEquiv (fun i : Fin n => Y (Fin.rev i)) : ℕ) := by
  rw [prefixVal_eq_sum, finFunctionFinEquiv_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- The value of the window of `g` digits after position `s`. -/
def winVal (X : ℕ → Fin b) (s g : ℕ) : ℕ := prefixVal b (tailSeq X (s + 1)) g

/-- The coordinates of that window. -/
def windowCoords (s g : ℕ) : Finset ℕ := Finset.Ico (s + 1) (s + 1 + g)

theorem window_dependsOn (s g : ℕ) (p : ℕ → Prop) :
    DependsOn (fun X : ℕ → Fin b => p (winVal X s g)) (windowCoords s g : Set ℕ) := by
  intro X Y h
  have : winVal X s g = winVal Y s g := by
    simp only [winVal, prefixVal_eq_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [tailSeq]
    rw [h (k + (s + 1)) (by simp [windowCoords]; omega)]
  simp only [this]

theorem window_lt [NeZero b] (X : ℕ → Fin b) (s g : ℕ) : winVal X s g < b ^ g := by
  rw [winVal, prefixVal_eq_finFunction]
  exact (finFunctionFinEquiv _).isLt

/-- **Windows are uniform.** -/
theorem uniform_window [NeZero b] (s g : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    uniformMeasure b {X | p (winVal X s g)} =
      ((Finset.range (b ^ g)).filter p).card * ((b : ℝ≥0∞)⁻¹) ^ g := by
  classical
  let e : Fin g → ℕ := fun i => s + 1 + (Fin.rev i : ℕ)
  have he : Function.Injective e := by
    intro i j h
    simp only [e] at h
    exact Fin.rev_injective (Fin.ext (by omega))
  let S : Set (Fin g → Fin b) := {d | p (finFunctionFinEquiv d)}
  have hfun : ∀ X : ℕ → Fin b,
      (fun i : Fin g => tailSeq X (s + 1) (Fin.rev i : ℕ)) = coordinateDigits e X := by
    intro X
    funext i
    simp only [tailSeq, coordinateDigits, e]
    congr 1
    omega
  have hset : {X | p (winVal X s g)} = {X | coordinateDigits e X ∈ S} := by
    ext X
    change p (winVal X s g) ↔ p (finFunctionFinEquiv (coordinateDigits e X))
    rw [winVal, prefixVal_eq_finFunction, hfun X]
  rw [hset, uniformMeasure_coordinate_event e he, Fintype.card_fin]
  congr 2
  have h1 : Nat.card S = Nat.card {v : Fin (b ^ g) // p v} :=
    Nat.card_congr ((finFunctionFinEquiv).subtypeEquiv (fun d => Iff.rfl))
  have hcard : (Finset.univ.filter (fun v : Fin (b ^ g) => p v)).card =
      ((Finset.range (b ^ g)).filter p).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.isLt, hw⟩
    · rintro ⟨hv, hp⟩; exact ⟨⟨v, hv⟩, hp, rfl⟩
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype, hcard]

/-- Counting the winVal values that carry. -/
theorem card_carry_le (B N F : ℕ) (hN : 0 < N) (hF : F ≤ N) :
    ((Finset.range B).filter (fun D => B * N ≤ D * N + F * B)).card * N ≤ F * B := by
  set M := (N - F) * B with hM
  have h4 : M + F * B = B * N := by
    rw [hM, ← Nat.add_mul, Nat.sub_add_cancel hF, mul_comm]
  set L := (M + N - 1) / N with hL
  have hLN : M ≤ L * N := by
    have := Nat.lt_div_mul_add (a := M + N - 1) hN
    rw [← hL] at this
    omega
  have hsub : (Finset.range B).filter (fun D => B * N ≤ D * N + F * B) ⊆ Finset.Ico L B := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_range] at hD
    simp only [Finset.mem_Ico]
    refine ⟨?_, hD.1⟩
    by_contra h
    push Not at h
    have h3 : D * N + N ≤ L * N := by
      have := Nat.mul_le_mul_right N (show D + 1 ≤ L by omega)
      rwa [Nat.add_mul, one_mul] at this
    have h5 : L * N ≤ M + N - 1 := Nat.div_mul_le_self _ _
    omega
  calc ((Finset.range B).filter (fun D => B * N ≤ D * N + F * B)).card * N
      ≤ (Finset.Ico L B).card * N := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = (B - L) * N := by rw [Nat.card_Ico]
    _ = B * N - L * N := Nat.sub_mul _ _ _
    _ ≤ F * B := by omega

theorem card_noCarry_le (B N F : ℕ) (hN : 0 < N) (hF : F ≤ N) :
    ((Finset.range B).filter (fun D => ¬ B * N ≤ D * N + F * B)).card * N ≤
      (N - F) * B + N := by
  set M := (N - F) * B with hM
  have h4 : M + F * B = B * N := by
    rw [hM, ← Nat.add_mul, Nat.sub_add_cancel hF, mul_comm]
  have hsub : (Finset.range B).filter (fun D => ¬ B * N ≤ D * N + F * B) ⊆
      Finset.range (M / N + 1) := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_range] at hD ⊢
    have h5 : D * N < M := by omega
    have h6 : D ≤ M / N := (Nat.le_div_iff_mul_le hN).mpr h5.le
    omega
  calc ((Finset.range B).filter (fun D => ¬ B * N ≤ D * N + F * B)).card * N
      ≤ (Finset.range (M / N + 1)).card * N :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = (M / N) * N + N := by rw [Finset.card_range, Nat.add_mul, one_mul]
    _ ≤ M + N := by
        have := Nat.div_mul_le_self M N
        omega

/-! ### Linear algebra -/

variable {𝔭 : ℕ} [Fact 𝔭.Prime]

/-- A surjective linear map is injective on the vectors supported in some large set of
coordinates. -/
theorem exists_injective_coords {S : Finset ℕ} {r : ℕ}
    (L : (S → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin r → ZMod 𝔭)) (hL : Function.Surjective L) :
    ∃ T ⊆ S, r ≤ T.card ∧ ∀ u v : S → ZMod 𝔭, (∀ s : S, s.val ∉ T → u s = v s) →
      L u = L v → u = v := by
  classical
  let vec : S → (Fin r → ZMod 𝔭) := fun s => L (Pi.single s 1)
  have hspan : Submodule.span (ZMod 𝔭) (Set.range vec) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hL y
    have hx : x = ∑ s, x s • Pi.single s (1 : ZMod 𝔭) := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    apply Submodule.sum_mem
    intro s _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ZMod 𝔭) vec
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  refine ⟨Finset.univ.image (fun k => (a k).val), ?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn
    obtain ⟨k, rfl⟩ := hn
    exact (a k).property
  · rw [Finset.card_image_of_injective (f := fun k => (a k).val) _
      (fun x y h => ha (Subtype.ext h)), Finset.card_univ]
    have h1 := finrank_range_le_card (R := ZMod 𝔭) (vec ∘ a)
    unfold Set.finrank at h1
    rw [hsp, hspan, finrank_top, Module.finrank_fin_fun] at h1
    exact h1
  · intro u v hoff huv
    have hd : ∀ s : S, s.val ∉ Finset.univ.image (fun k => (a k).val) → (u - v) s = 0 := by
      intro s hs
      simp [hoff s hs]
    have hLd : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hexp : L (u - v) = ∑ k, (u - v) (a k) • vec (a k) := by
      have hx : u - v = ∑ s, (u - v) s • Pi.single s (1 : ZMod 𝔭) := by
        ext t
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp_rw [map_smul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image a))]
      · rw [Finset.sum_image (fun x _ y _ h => ha h)]
      · intro s _ hs
        have hs' : s.val ∉ Finset.univ.image (fun k => (a k).val) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hs ⊢
          intro k hk
          exact hs k (Subtype.ext hk)
        rw [hd s hs', zero_smul]
    rw [hexp] at hLd
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun k => (u - v) (a k)) hLd
    funext s
    by_cases hs : s.val ∈ Finset.univ.image (fun k => (a k).val)
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨k, hk⟩ := hs
      have hsk : a k = s := Subtype.ext hk
      have := hzero k
      rw [hsk] at this
      exact sub_eq_zero.mp this
    · exact hoff s hs

/-- **Rank bound.** -/
theorem rank_bound {S : Finset ℕ} {r : ℕ}
    (L : (S → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin r → ZMod 𝔭)) (hL : Function.Surjective L)
    (G : ℕ → Finset ℕ) (hG : (S : Set ℕ).PairwiseDisjoint G)
    (κ : ℕ → (ℕ → Fin 𝔯) → ZMod 𝔭)
    (hκ : ∀ s ∈ S, ∀ z, DependsOn (fun X : ℕ → Fin 𝔯 => κ s X = z) (G s : Set ℕ))
    (lam : ℝ≥0∞) (hlam1 : lam ≤ 1)
    (hlam : ∀ s ∈ S, ∀ z, uniformMeasure 𝔯 {X | κ s X = z} ≤ lam) (w : Fin r → ZMod 𝔭) :
    uniformMeasure 𝔯 {X | L (fun s => κ s.val X) = w} ≤ lam ^ r := by
  classical
  obtain ⟨T, hTS, hrT, hinj⟩ := exists_injective_coords L hL
  set H := (S \ T).biUnion G
  set I := T.biUnion G
  have hHI : Disjoint H I := by
    rw [Finset.disjoint_biUnion_left]
    intro s hs
    rw [Finset.disjoint_biUnion_right]
    intro t ht
    have hsS := (Finset.mem_sdiff.mp hs).1
    have hst : s ≠ t := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ ht)
    exact hG hsS (hTS ht) hst
  have hdep_eq : ∀ s ∈ S, ∀ X Y : ℕ → Fin 𝔯, (∀ n ∈ G s, X n = Y n) → κ s X = κ s Y := by
    intro s hs X Y h
    have := hκ s hs (κ s X) (fun n hn => h n hn)
    simp only [eq_iff_iff, true_iff] at this
    exact this.symm
  have hE : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ {X | L (fun s => κ s.val X) = w})
      ((H ∪ I : Finset ℕ) : Set ℕ) := by
    intro X Y h
    have hκXY : (fun s : S => κ s.val X) = (fun s : S => κ s.val Y) := by
      funext s
      apply hdep_eq s.val s.property
      intro n hn
      apply h n
      by_cases hsT : s.val ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hsT, hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_sdiff.mpr ⟨s.property, hsT⟩, hn⟩)
    simp only [Set.mem_ofPred_eq, hκXY]
  have hsec : ∀ X, uniformMeasure 𝔯 (sec {X | L (fun s => κ s.val X) = w} I X) ≤ lam ^ T.card := by
    intro X
    by_cases hne : (sec {X | L (fun s => κ s.val X) = w} I X).Nonempty
    · obtain ⟨Y₀, hY₀⟩ := hne
      have hsub : sec {X | L (fun s => κ s.val X) = w} I X ⊆
          ⋂ t ∈ T, {Y | κ t Y = κ t (merge I X Y₀)} := by
        intro Y hY
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro t ht
        have hagree : (fun s : S => κ s.val (merge I X Y)) =
            (fun s : S => κ s.val (merge I X Y₀)) := by
          apply hinj
          · intro s hs
            apply hdep_eq s.val s.property
            intro n hn
            have hnI : n ∉ I := by
              intro hnI
              obtain ⟨t', ht', hnt'⟩ := Finset.mem_biUnion.mp hnI
              have hst : s.val ≠ t' := fun h => hs (h ▸ ht')
              exact Finset.disjoint_left.mp (hG s.property (hTS ht') hst) hn hnt'
            simp [merge, hnI]
          · exact hY.trans hY₀.symm
        have h1 := congrFun hagree ⟨t, hTS ht⟩
        simp only at h1
        have hmY : κ t (merge I X Y) = κ t Y := by
          apply hdep_eq t (hTS ht)
          intro n hn
          have : n ∈ I := Finset.mem_biUnion.mpr ⟨t, ht, hn⟩
          simp [merge, this]
        rw [← hmY, h1]
      calc uniformMeasure 𝔯 (sec {X | L (fun s => κ s.val X) = w} I X)
          ≤ uniformMeasure 𝔯 (⋂ t ∈ T, {Y | κ t Y = κ t (merge I X Y₀)}) := measure_mono hsub
        _ = ∏ t ∈ T, uniformMeasure 𝔯 {Y | κ t Y = κ t (merge I X Y₀)} := by
            apply uniform_iInter T G (hG.subset (by exact_mod_cast hTS))
            intro t ht
            exact hκ t (hTS ht) _
        _ ≤ ∏ _t ∈ T, lam := Finset.prod_le_prod (fun t ht => hlam t (hTS ht) _)
        _ = lam ^ T.card := Finset.prod_const _
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact bot_le
  have hb := slice_bound (K := ∅) hHI (Finset.disjoint_empty_left _) _ Set.univ hE
    (fun _ _ _ => rfl) MeasurableSet.univ _ hsec
  rw [Set.inter_univ, measure_univ, mul_one] at hb
  exact hb.trans (pow_le_pow_of_le_one bot_le hlam1 hrT)

end KLIndep.RankBound
