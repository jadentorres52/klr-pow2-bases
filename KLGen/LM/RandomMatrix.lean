module

public import Klr.RandomMatrixAlgebra
public import Klr.FiniteProbability
public import Klr.Affine

/-!
# Uniform matrices over `ZMod 𝔭` and rank failure

The probability space consists of all matrices over `ZMod 𝔭` with the uniform
counting probability. For every nonzero row functional, its evaluations on any
`N` selected columns are uniformly distributed in `(ZMod 𝔭)^N`. A union over the
`𝔭^r - 1` nonzero row functionals gives the rank-failure estimate
`(𝔭^r - 1) 𝔭^-N`. Since `𝔭 ≥ 2` the final estimates are stated with the base
`1/2`, exactly as in the binary case.
-/

@[expose] public section

namespace KLGen.RandomMatrix

open scoped BigOperators
open Klr Klr.FiniteProbability Klr.RandomMatrix

variable {𝔭 : ℕ} [hp : Fact 𝔭.Prime]

section Fiber

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 𝔭) V] [Module (ZMod 𝔭) W]
  [Fintype V] [Module.Finite (ZMod 𝔭) V] [Module.Finite (ZMod 𝔭) W]

/-- Every fiber of a surjective linear map has the same exact uniform counting probability. -/
theorem fiber_probability (D : V →ₗ[ZMod 𝔭] W)
    (hD : Function.Surjective D) (z : W) :
    probability {x | D x = z} = (1 / 𝔭 : ℝ) ^ Module.finrank (ZMod 𝔭) W := by
  have hd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top] at hd
  have hr : Module.finrank (ZMod 𝔭) W ≤ Module.finrank (ZMod 𝔭) V := by omega
  rw [probability_eq_card]
  change (Nat.card (Affine.Fiber D z) : ℝ) / Fintype.card V = _
  rw [Affine.card_fiber_of_surjective D hD z, Module.card_eq_pow_finrank (K := ZMod 𝔭)]
  simp only [Nat.card_zmod, ZMod.card, Nat.cast_pow]
  have hp0 : (0 : ℝ) < 𝔭 := by exact_mod_cast hp.out.pos
  have hpow : (𝔭 : ℝ) ^ Module.finrank (ZMod 𝔭) V =
      (𝔭 : ℝ) ^ (Module.finrank (ZMod 𝔭) V - Module.finrank (ZMod 𝔭) W) *
        (𝔭 : ℝ) ^ Module.finrank (ZMod 𝔭) W := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hpow, div_mul_eq_div_div, div_self (by positivity)]
  simp [div_pow]

end Fiber

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The sample space of all `r`-row matrices over `ZMod 𝔭` with columns indexed by `ι`. -/
abbrev ModMatrix (𝔭 : ℕ) (ι : Type*) (r : ℕ) := ι → (Fin r → ZMod 𝔭)

instance finiteModDual : Finite (Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭)) :=
  Finite.of_injective
    (fun φ : Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭) => (φ : (Fin r → ZMod 𝔭) → ZMod 𝔭))
    DFunLike.coe_injective

instance : NeZero 𝔭 := ⟨hp.out.ne_zero⟩

/-- A fixed nonzero row combination vanishes on all selected columns with
probability exactly `𝔭^(-T.card)`. -/
theorem annihilator_probability (φ : Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭))
    (hφ : φ ≠ 0) (T : Finset ι) :
    probability {B : ModMatrix 𝔭 ι r | evaluationMap φ T B = 0} =
      (1 / 𝔭 : ℝ) ^ T.card := by
  simpa using fiber_probability (evaluationMap φ T) (evaluationMap_surjective hφ T) 0

/-- There are exactly `𝔭^r - 1` nonzero row functionals. -/
theorem card_nonzero_dual :
    Nat.card {φ : Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭) // φ ≠ 0} = 𝔭 ^ r - 1 := by
  classical
  let _ := Fintype.ofFinite (Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Module.card_eq_pow_finrank (K := ZMod 𝔭)]
  simp [Subspace.dual_finrank_eq]

/-- The union bound for uniformly chosen matrices, on an arbitrary column set. -/
theorem restricted_failure_probability_le (T : Finset ι) :
    probability {B : ModMatrix 𝔭 ι r |
      ¬ Function.Surjective (restrictedMap B T (K := ZMod 𝔭))} ≤
        ((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ T.card := by
  classical
  let Φ := {φ : Module.Dual (ZMod 𝔭) (Fin r → ZMod 𝔭) // φ ≠ 0}
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have he : {B : ModMatrix 𝔭 ι r |
      ¬ Function.Surjective (restrictedMap B T (K := ZMod 𝔭))} =
      ⋃ φ : Φ, {B | evaluationMap φ.val T B = 0} := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, restricted_not_surjective_iff]
    exact ⟨fun ⟨φ, hφ, hB⟩ => ⟨⟨φ, hφ⟩, hB⟩,
      fun ⟨φ, hB⟩ => ⟨φ.val, φ.property, hB⟩⟩
  rw [he]
  calc
    _ ≤ ∑ φ : Φ, probability {B : ModMatrix 𝔭 ι r | evaluationMap φ.val T B = 0} :=
      probability_iUnion_le _
    _ = (Fintype.card Φ : ℝ) * (1 / 𝔭 : ℝ) ^ T.card := by
      calc
        _ = ∑ _φ : Φ, (1 / 𝔭 : ℝ) ^ T.card :=
          Finset.sum_congr rfl (fun φ _ => annihilator_probability φ.val φ.property T)
        _ = _ := by simp
    _ = _ := by rw [← Nat.card_eq_fintype_card, card_nonzero_dual]

/-- A matrix has full row rank when its column map is surjective. -/
def FullRowRank (B : ModMatrix 𝔭 ι r) : Prop :=
  Function.Surjective (columnMap B (K := ZMod 𝔭))

/-- The finite sample space of full-row-rank matrices. -/
abbrev FullRankMatrix (𝔭 : ℕ) [Fact 𝔭.Prime] (ι : Type*) [Fintype ι] (r : ℕ) :=
  ↥{B : ModMatrix 𝔭 ι r | FullRowRank B}

noncomputable instance fullRankMatrixFintype : Fintype (FullRankMatrix 𝔭 ι r) :=
  Fintype.ofFinite _

theorem failure_probability_le :
    probability {B : ModMatrix 𝔭 ι r | ¬ FullRowRank B} ≤
      ((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ Fintype.card ι := by
  simpa only [FullRowRank, restricted_univ_surjective_iff, Finset.card_univ] using
    (restricted_failure_probability_le (𝔭 := 𝔭) (r := r) (Finset.univ : Finset ι))

theorem full_rank_probability_ge :
    1 - ((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ Fintype.card ι ≤
      probability {B : ModMatrix 𝔭 ι r | FullRowRank B} := by
  have h := failure_probability_le (𝔭 := 𝔭) (ι := ι) (r := r)
  have hc := probability_compl {B : ModMatrix 𝔭 ι r | FullRowRank B}
  change probability {B : ModMatrix 𝔭 ι r | ¬ FullRowRank B} =
    1 - probability {B : ModMatrix 𝔭 ι r | FullRowRank B} at hc
  linarith

section Conditioning

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Uniformly sampling an event subtype is conditioning the uniform probability. -/
theorem probability_subtype' (A H : Set Ω) [Fintype H] :
    probability {x : H | x.val ∈ A} = probability (A ∩ H) / probability H := by
  classical
  let e : ↥{x : H | x.val ∈ A} ≃ ↥(A ∩ H) :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [probability_eq_card, probability_eq_card, probability_eq_card,
    Nat.card_congr e, Nat.card_eq_fintype_card (α := H)]
  symm
  exact div_div_div_cancel_right₀ (ne_of_gt (card_pos (Ω := Ω))) _ _

/-- Conditioning on an event of mass at least one half at most doubles probabilities. -/
theorem probability_subtype_le_two' (A H : Set Ω) [Fintype H]
    (hH : (1 / 2 : ℝ) ≤ probability H) :
    probability {x : H | x.val ∈ A} ≤ 2 * probability A := by
  rw [probability_subtype']
  apply (div_le_iff₀ (by linarith : 0 < probability H)).mpr
  have hi : probability (A ∩ H) ≤ probability A := probability_mono Set.inter_subset_left
  have hm := mul_le_mul_of_nonneg_left hH (probability_nonneg A)
  nlinarith

end Conditioning

/-- In the uniform full-rank matrix sample space, restricted rank failure costs at most
twice the unrestricted rank-failure estimate. -/
theorem full_rank_restricted_failure_probability_le (T : Finset ι)
    (hfull : (1 / 2 : ℝ) ≤ probability {B : ModMatrix 𝔭 ι r | FullRowRank B}) :
    probability {B : FullRankMatrix 𝔭 ι r |
      ¬ Function.Surjective (restrictedMap B.val T (K := ZMod 𝔭))} ≤
        2 * (((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ T.card) := by
  calc
    _ ≤ 2 * probability {B : ModMatrix 𝔭 ι r |
        ¬ Function.Surjective (restrictedMap B T (K := ZMod 𝔭))} :=
      probability_subtype_le_two' _ _ hfull
    _ ≤ _ := by gcongr; exact restricted_failure_probability_le T

/-- The rank-error expression loses at least one factor `2` per extra column. -/
theorem rank_error_le_pow (r n k : ℕ) (h : r + k ≤ n) :
    ((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k := by
  have hp2 : (2 : ℝ) ≤ 𝔭 := by exact_mod_cast hp.out.two_le
  have hp0 : (0 : ℝ) < 𝔭 := by linarith
  have hc : ((𝔭 ^ r - 1 : ℕ) : ℝ) ≤ (𝔭 : ℝ) ^ r := by
    have := Nat.sub_le (𝔭 ^ r) 1
    exact_mod_cast this
  calc
    _ ≤ (𝔭 : ℝ) ^ r * (1 / 𝔭 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (𝔭 : ℝ) ^ r * (1 / 𝔭 : ℝ) ^ (r + k) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hp0]; linarith) h)
        (by positivity)
    _ = (1 / 𝔭 : ℝ) ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel hp0.ne', one_pow, one_mul]
    _ ≤ (1 / 2 : ℝ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      exact one_div_le_one_div_of_le (by norm_num) hp2

theorem half_le_full_rank_probability
    (h : ((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ Fintype.card ι ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ probability {B : ModMatrix 𝔭 ι r | FullRowRank B} := by
  have hl := full_rank_probability_ge (𝔭 := 𝔭) (ι := ι) (r := r)
  linarith

theorem nonempty_fullRankMatrix
    (h : 0 < probability {B : ModMatrix 𝔭 ι r | FullRowRank B}) :
    Nonempty (FullRankMatrix 𝔭 ι r) := by
  have hc := probability_compl {B : ModMatrix 𝔭 ι r | FullRowRank B}
  have hb : probability ({B : ModMatrix 𝔭 ι r | FullRowRank B}ᶜ) < 1 := by linarith
  obtain ⟨B, hB⟩ := exists_not_mem_of_probability_lt_one _ hb
  exact ⟨B, by simpa using hB⟩

/-- One more column than rows suffices for full-rank mass at least one half. -/
theorem half_le_full_rank_probability_of_card (hm : r + 1 ≤ Fintype.card ι) :
    (1 / 2 : ℝ) ≤ probability {B : ModMatrix 𝔭 ι r | FullRowRank B} := by
  apply half_le_full_rank_probability
  simpa using rank_error_le_pow (𝔭 := 𝔭) r (Fintype.card ι) 1 hm

omit [DecidableEq ι] in
theorem nonempty_fullRankMatrix_of_card (hm : r + 1 ≤ Fintype.card ι) :
    Nonempty (FullRankMatrix 𝔭 ι r) := by
  classical
  apply nonempty_fullRankMatrix
  have h := half_le_full_rank_probability_of_card (𝔭 := 𝔭) (ι := ι) hm
  linarith

/-- With at least twice as many selected columns as rows, the full-rank conditioned
restriction fails with probability at most `2 * 2^(-r)`. -/
theorem full_rank_restricted_failure_probability_le_pow (T : Finset ι)
    (hfull : (1 / 2 : ℝ) ≤ probability {B : ModMatrix 𝔭 ι r | FullRowRank B})
    (hT : 2 * r ≤ T.card) :
    probability {B : FullRankMatrix 𝔭 ι r |
      ¬ Function.Surjective (restrictedMap B.val T (K := ZMod 𝔭))} ≤
        2 * (1 / 2 : ℝ) ^ r := by
  calc
    _ ≤ 2 * (((𝔭 ^ r - 1 : ℕ) : ℝ) * (1 / 𝔭 : ℝ) ^ T.card) :=
      full_rank_restricted_failure_probability_le T hfull
    _ ≤ _ := mul_le_mul_of_nonneg_left (rank_error_le_pow r T.card r (by omega))
      (by norm_num)

omit [DecidableEq ι] in
theorem full_rank_restricted_failure_probability_le_pow_of_card (T : Finset ι)
    (hm : r + 1 ≤ Fintype.card ι) (hT : 2 * r ≤ T.card) :
    probability {B : FullRankMatrix 𝔭 ι r |
      ¬ Function.Surjective (restrictedMap B.val T (K := ZMod 𝔭))} ≤
        2 * (1 / 2 : ℝ) ^ r := by
  classical
  exact full_rank_restricted_failure_probability_le_pow T
    (half_le_full_rank_probability_of_card hm) hT

end KLGen.RandomMatrix
