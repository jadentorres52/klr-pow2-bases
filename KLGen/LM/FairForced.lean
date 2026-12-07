module

public import KLGen.LM.Normalize
public import KLGen.LM.StoppingTranscript
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounded capital from fair steps and summable forced wagers, over `Fin 𝔯`

Let `N` be a positive capital with fractions `f(v)(e) = N(v e)/N(v) - 1`,
`|f| ≤ 1/2`, under an input law `μ` such that

* at *selected* histories the next digit is uniform (`FairLaw`), and
* at every history, digits with the same residue have equal mass (`ClassLaw`).

At a non-selected (forced) step the multiplier `1 + f(e)` factors as
`(1 + g(e)) · (1 + f(e))/(1 + g(e))`, where `g` is the average of `f` over the
residue class of `e`. The second factor is fair within the class, so the
*balanced* account is a nonnegative weighted martingale and is bounded almost
surely by a maximal inequality; the *forced* account is at most
`exp (Σ_forced Σ_e |f|)`. Almost-sure summability of the forced absolute wagers
therefore bounds the capital almost surely.
-/

@[expose] public section

namespace KLGen.FairForced

open MeasureTheory KLBase StoppingTranscript
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯]

/-- Selected histories have uniform children. -/
def FairLaw (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯) (select : List (Fin 𝔯) → Bool) : Prop :=
  ∀ v, select v = true → ∀ e : Fin 𝔯,
    μ (inputEvent π (v ++ [e])) = ((𝔯 : ℝ≥0∞)⁻¹) * μ (inputEvent π v)

/-- Children whose digits have the same residue have equal mass. -/
def ClassLaw (𝔭 : ℕ) (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯) : Prop :=
  ∀ v (e e' : Fin 𝔯), res 𝔭 e = res 𝔭 e' →
    μ (inputEvent π (v ++ [e])) = μ (inputEvent π (v ++ [e']))

theorem inputEvent_children_iUnion (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    ⋃ e : Fin 𝔯, inputEvent π (v ++ [e]) = inputEvent π v := by
  ext X
  simp only [Set.mem_iUnion, inputEvent, Set.mem_setOf_eq, List.length_append,
    List.length_singleton]
  constructor
  · rintro ⟨e, he⟩
    have ht := π.transcript_take X (m := v.length) (n := v.length + 1) (by omega)
    rw [he] at ht
    simpa using ht.symm
  · intro h
    refine ⟨X (π.query v), ?_⟩
    rw [ScanRule.transcript_succ, h]

theorem measure_children (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    ∑ e : Fin 𝔯, μ (inputEvent π (v ++ [e])) = μ (inputEvent π v) := by
  rw [← inputEvent_children_iUnion π v, measure_iUnion_fintype' μ]
  · intro e e' hne
    apply Set.disjoint_left.mpr
    intro X h₁ h₂
    change π.transcript X (v ++ [e]).length = v ++ [e] at h₁
    change π.transcript X (v ++ [e']).length = v ++ [e'] at h₂
    simp only [List.length_append, List.length_singleton] at h₁ h₂
    rw [h₁] at h₂
    exact hne (by simpa using h₂)
  · exact fun e => measurableSet_inputEvent π _

/-! ### Class averages -/

variable [Fact 𝔭.Prime] [hpr : Fact (𝔭 ∣ 𝔯)]

/-- The average of `f` over the residue class of `e`. -/
noncomputable def classAvg (𝔭 : ℕ) (f : Fin 𝔯 → ℝ) (e : Fin 𝔯) : ℝ :=
  (𝔭 / 𝔯 : ℝ) * ∑ e', if res 𝔭 e' = res 𝔭 e then f e' else 0

theorem card_class (e : Fin 𝔯) :
    ((Finset.univ.filter fun e' : Fin 𝔯 => res 𝔭 e' = res 𝔭 e).card : ℝ) = 𝔯 / 𝔭 := by
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  have h1 : (Finset.univ.filter fun e' : Fin 𝔯 => res 𝔭 e' = res 𝔭 e).card = 𝔯 / 𝔭 := by
    rw [← card_res_fiber hpr.out (res 𝔭 e), Fintype.card_subtype]
  rw [h1, Nat.cast_div hpr.out (by exact_mod_cast (Fact.out : 𝔭.Prime).ne_zero)]

/-- For a function of the residue class, averaging over classes does not change sums. -/
theorem sum_classAvg_mul (f c : Fin 𝔯 → ℝ) (hc : ∀ e e', res 𝔭 e = res 𝔭 e' → c e = c e') :
    ∑ e, classAvg 𝔭 f e * c e = ∑ e, f e * c e := by
  have hp0 : (𝔭 : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 𝔭.Prime).ne_zero
  have hr0 : (𝔯 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  calc ∑ e, classAvg 𝔭 f e * c e
      = (𝔭 / 𝔯 : ℝ) * ∑ e, ∑ e', (if res 𝔭 e' = res 𝔭 e then f e' * c e else 0) := by
        simp only [classAvg, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro e _
        apply Finset.sum_congr rfl; intro e' _
        split_ifs <;> ring
    _ = (𝔭 / 𝔯 : ℝ) * ∑ e', ∑ e, (if res 𝔭 e = res 𝔭 e' then f e' * c e' else 0) := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl; intro e' _
        apply Finset.sum_congr rfl; intro e _
        by_cases h : res 𝔭 e' = res 𝔭 e
        · rw [if_pos h, if_pos h.symm, hc e e' h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
    _ = (𝔭 / 𝔯 : ℝ) * ∑ e', (𝔯 / 𝔭 : ℝ) * (f e' * c e') := by
        congr 1
        apply Finset.sum_congr rfl; intro e' _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_class e']
    _ = ∑ e, f e * c e := by
        rw [← Finset.mul_sum, ← mul_assoc, div_mul_div_comm, mul_comm (𝔭 : ℝ),
          div_self (mul_ne_zero hr0 hp0), one_mul]

theorem abs_classAvg_le (f : Fin 𝔯 → ℝ) (e : Fin 𝔯) : |classAvg 𝔭 f e| ≤ ∑ e', |f e'| := by
  have hp : (0 : ℝ) ≤ 𝔭 / 𝔯 := by positivity
  have hp1 : (𝔭 / 𝔯 : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne 𝔯))]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne 𝔯)) hpr.out
  rw [classAvg, abs_mul, abs_of_nonneg hp]
  calc (𝔭 / 𝔯 : ℝ) * |∑ e', if res 𝔭 e' = res 𝔭 e then f e' else 0|
      ≤ 1 * ∑ e', |f e'| := by
        apply mul_le_mul hp1 _ (abs_nonneg _) zero_le_one
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ => ?_)
        split_ifs <;> simp
    _ = _ := one_mul _

theorem classAvg_ge (f : Fin 𝔯 → ℝ) (hf : ∀ e, -(1 / 2 : ℝ) ≤ f e) (e : Fin 𝔯) :
    -(1 / 2 : ℝ) ≤ classAvg 𝔭 f e := by
  have hp0 : (0 : ℝ) < 𝔭 := by exact_mod_cast (Fact.out : 𝔭.Prime).pos
  have hr0 : (0 : ℝ) < 𝔯 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne 𝔯)
  have hsum : (𝔯 / 𝔭 : ℝ) * (-(1 / 2)) ≤ ∑ e', (if res 𝔭 e' = res 𝔭 e then f e' else 0) := by
    calc (𝔯 / 𝔭 : ℝ) * (-(1 / 2))
        = ∑ e', (if res 𝔭 e' = res 𝔭 e then -(1 / 2 : ℝ) else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_class e]
      _ ≤ _ := Finset.sum_le_sum fun e' _ => by
          split_ifs
          · exact hf e'
          · exact le_refl _
  unfold classAvg
  calc -(1 / 2 : ℝ) = (𝔭 / 𝔯 : ℝ) * ((𝔯 / 𝔭) * (-(1 / 2))) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The two accounts -/

variable (select : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → Fin 𝔯 → ℝ)

/-- The multiplier of the balanced account. -/
noncomputable def balancedFactor (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℝ :=
  if select v then 1 + f v e else (1 + f v e) / (1 + classAvg 𝔭 (f v) e)

/-- The multiplier of the forced account. -/
noncomputable def forcedFactor (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℝ :=
  if select v then 1 else 1 + classAvg 𝔭 (f v) e

/-- A multiplicative account along a history. -/
noncomputable def account (φ : List (Fin 𝔯) → Fin 𝔯 → ℝ) : List (Fin 𝔯) → ℝ
  | v => (v.foldl (fun (p : List (Fin 𝔯) × ℝ) e => (p.1 ++ [e], p.2 * φ p.1 e)) ([], 1)).2

theorem account_foldl_prefix (φ : List (Fin 𝔯) → Fin 𝔯 → ℝ) (v : List (Fin 𝔯)) :
    (v.foldl (fun (p : List (Fin 𝔯) × ℝ) e => (p.1 ++ [e], p.2 * φ p.1 e)) ([], 1)).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v e ih => simp [List.foldl_append, ih]

@[simp] theorem account_nil (φ : List (Fin 𝔯) → Fin 𝔯 → ℝ) : account φ [] = 1 := rfl

theorem account_snoc (φ : List (Fin 𝔯) → Fin 𝔯 → ℝ) (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    account φ (v ++ [e]) = account φ v * φ v e := by
  simp only [account, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [account_foldl_prefix]

variable {select f}

theorem factor_eq (hf : ∀ v e, -(1 / 2 : ℝ) ≤ f v e) (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    1 + f v e = balancedFactor (𝔭 := 𝔭) select f v e * forcedFactor (𝔭 := 𝔭) select f v e := by
  unfold balancedFactor forcedFactor
  split_ifs
  · ring
  · have := classAvg_ge (𝔭 := 𝔭) (f v) (hf v) e
    have hne : 1 + classAvg 𝔭 (f v) e ≠ 0 := by linarith
    field_simp

theorem balancedFactor_nonneg (hf : ∀ v e, -(1 / 2 : ℝ) ≤ f v e) (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    0 ≤ balancedFactor (𝔭 := 𝔭) select f v e := by
  unfold balancedFactor
  have h1 : 0 ≤ 1 + f v e := by linarith [hf v e]
  split_ifs
  · exact h1
  · have := classAvg_ge (𝔭 := 𝔭) (f v) (hf v) e
    exact div_nonneg h1 (by linarith)

theorem forcedFactor_le_exp (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    forcedFactor (𝔭 := 𝔭) select f v e ≤
      Real.exp (if select v then 0 else ∑ e', |f v e'|) := by
  unfold forcedFactor
  split_ifs
  · simp
  · calc 1 + classAvg 𝔭 (f v) e ≤ ∑ e', |f v e'| + 1 := by
          have := abs_classAvg_le (𝔭 := 𝔭) (f v) e
          linarith [le_abs_self (classAvg 𝔭 (f v) e)]
      _ ≤ _ := Real.add_one_le_exp _

theorem forcedFactor_nonneg (hf : ∀ v e, -(1 / 2 : ℝ) ≤ f v e) (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    0 ≤ forcedFactor (𝔭 := 𝔭) select f v e := by
  unfold forcedFactor
  split_ifs
  · norm_num
  · have := classAvg_ge (𝔭 := 𝔭) (f v) (hf v) e
    linarith

/-- Capital-weighted mass is conserved by the balanced account. -/
theorem balanced_weightedBalance (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯)
    (hf : ∀ v e, -(1 / 2 : ℝ) ≤ f v e) (hsum : ∀ v, ∑ e, f v e = 0)
    (hfair : FairLaw μ π select) (hclass : ClassLaw 𝔭 μ π) (v : List (Fin 𝔯))
    (hfin : μ (inputEvent π v) ≠ ⊤) :
    ∑ e : Fin 𝔯, ENNReal.ofReal (balancedFactor (𝔭 := 𝔭) select f v e) *
      μ (inputEvent π (v ++ [e])) = μ (inputEvent π v) := by
  have hr0 : (𝔯 : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  have hrt : (𝔯 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 𝔯
  have hchild_fin : ∀ e, μ (inputEvent π (v ++ [e])) ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top hfin (measure_mono (by
      intro X hX
      rw [← inputEvent_children_iUnion π v]
      exact Set.mem_iUnion.mpr ⟨e, hX⟩))
  -- work with real masses
  set m : Fin 𝔯 → ℝ := fun e => (μ (inputEvent π (v ++ [e]))).toReal
  have hm : ∀ e, μ (inputEvent π (v ++ [e])) = ENNReal.ofReal (m e) := fun e =>
    (ENNReal.ofReal_toReal (hchild_fin e)).symm
  have hm0 : ∀ e, 0 ≤ m e := fun e => ENNReal.toReal_nonneg
  have htot : ∑ e, m e = (μ (inputEvent π v)).toReal := by
    rw [← measure_children μ π v, ENNReal.toReal_sum (fun e _ => hchild_fin e)]
  simp_rw [hm, ← ENNReal.ofReal_mul (balancedFactor_nonneg hf v _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (balancedFactor_nonneg hf v e)
    (hm0 e)), ← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← htot]
  unfold balancedFactor
  by_cases hs : select v = true
  · simp only [hs, if_true]
    -- all children have mass `m/𝔯`
    have hmeq : ∀ e, m e = (μ (inputEvent π v)).toReal / 𝔯 := by
      intro e
      simp only [m, hfair v hs e, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      ring
    simp only [hmeq, ← Finset.sum_mul, Finset.sum_add_distrib, hsum v, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr0' : (𝔯 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
    field_simp
    ring
  · simp only [hs, Bool.false_eq_true, if_false]
    -- regroup by residue classes
    have hc : ∀ e e', res 𝔭 e = res 𝔭 e' →
        m e / (1 + classAvg 𝔭 (f v) e) = m e' / (1 + classAvg 𝔭 (f v) e') := by
      intro e e' h
      have hm' : m e = m e' := by simp only [m, hclass v e e' h]
      have hg : classAvg 𝔭 (f v) e = classAvg 𝔭 (f v) e' := by
        unfold classAvg; simp only [h]
      rw [hm', hg]
    have hkey := sum_classAvg_mul (𝔭 := 𝔭) (f v) (fun e => m e / (1 + classAvg 𝔭 (f v) e)) hc
    have hpos : ∀ e, 1 + classAvg 𝔭 (f v) e ≠ 0 := fun e => by
      have := classAvg_ge (𝔭 := 𝔭) (f v) (hf v) e
      linarith
    calc ∑ e, (1 + f v e) / (1 + classAvg 𝔭 (f v) e) * m e
        = ∑ e, (1 + f v e) * (m e / (1 + classAvg 𝔭 (f v) e)) := by
          apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ e, m e / (1 + classAvg 𝔭 (f v) e) +
            ∑ e, f v e * (m e / (1 + classAvg 𝔭 (f v) e)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ e, m e / (1 + classAvg 𝔭 (f v) e) +
            ∑ e, classAvg 𝔭 (f v) e * (m e / (1 + classAvg 𝔭 (f v) e)) := by rw [hkey]
      _ = ∑ e, m e := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
          field_simp [hpos e]

/-! ### The maximal inequality for a weighted-balanced account -/

/-- The finite transcript subtree stopped as soon as the account exceeds `a`. -/
noncomputable def finiteHit (A : List (Fin 𝔯) → ℝ) (π : ScanRule 𝔯) (a : ℝ) :
    List (Fin 𝔯) → ℕ → Set (ℕ → Fin 𝔯)
  | v, 0 => if a < A v then inputEvent π v else ∅
  | v, n + 1 => if a < A v then inputEvent π v else ⋃ e : Fin 𝔯, finiteHit A π a (v ++ [e]) n

theorem finiteHit_bound (μ : Measure (ℕ → Fin 𝔯)) [IsFiniteMeasure μ] (A : List (Fin 𝔯) → ℝ)
    (π : ScanRule 𝔯)
    (hbal : ∀ v, ∑ e : Fin 𝔯, ENNReal.ofReal (A (v ++ [e])) * μ (inputEvent π (v ++ [e])) =
      ENNReal.ofReal (A v) * μ (inputEvent π v)) (a : ℝ) (v : List (Fin 𝔯)) (n : ℕ) :
    ENNReal.ofReal a * μ (finiteHit A π a v n) ≤ ENNReal.ofReal (A v) * μ (inputEvent π v) := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < A v
    · simp only [finiteHit, if_pos h]
      gcongr
    · simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < A v
    · simp only [finiteHit, if_pos h]
      gcongr
    · rw [finiteHit, if_neg h]
      calc ENNReal.ofReal a * μ (⋃ e : Fin 𝔯, finiteHit A π a (v ++ [e]) n)
          ≤ ENNReal.ofReal a * ∑ e : Fin 𝔯, μ (finiteHit A π a (v ++ [e]) n) := by
            gcongr
            exact measure_iUnion_fintype_le _ _
        _ = ∑ e : Fin 𝔯, ENNReal.ofReal a * μ (finiteHit A π a (v ++ [e]) n) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ e : Fin 𝔯, ENNReal.ofReal (A (v ++ [e])) * μ (inputEvent π (v ++ [e])) :=
            Finset.sum_le_sum fun e _ => ih (v ++ [e])
        _ = _ := hbal v

theorem mem_finiteHit_of_prefix (A : List (Fin 𝔯) → ℝ) (π : ScanRule 𝔯) (a : ℝ)
    (Y : ℕ → Fin 𝔯) (v : List (Fin 𝔯)) (n : ℕ) (hv : π.transcript Y v.length = v)
    (h : ∃ k ≤ n, a < A (π.transcript Y (v.length + k))) :
    Y ∈ finiteHit A π a v n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨k, hk, h⟩ := h
    have : k = 0 := by omega
    subst k
    have ha : a < A v := by simpa [hv] using h
    simp only [finiteHit, if_pos ha]
    exact hv
  | succ n ih =>
    by_cases ha : a < A v
    · simp only [finiteHit, if_pos ha]
      exact hv
    · obtain ⟨k, hk, h⟩ := h
      have hk0 : k ≠ 0 := by
        intro heq
        subst k
        exact ha (by simpa [hv] using h)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      let b := Y (π.query v)
      have hvb : π.transcript Y (v ++ [b]).length = v ++ [b] := by
        simp [KLBase.ScanRule.transcript_succ, hv, b]
      have hb : Y ∈ finiteHit A π a (v ++ [b]) n := by
        apply ih (v ++ [b]) hvb
        refine ⟨j, by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [finiteHit, if_neg ha]
      exact Set.mem_iUnion.mpr ⟨b, hb⟩

theorem finiteHit_mono (A : List (Fin 𝔯) → ℝ) (π : ScanRule 𝔯) (a : ℝ) (v : List (Fin 𝔯)) :
    Monotone (finiteHit A π a v) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v with
  | zero =>
    by_cases h : a < A v
    · simp [finiteHit, h]
    · simp only [finiteHit, if_neg h]
      exact Set.empty_subset _
  | succ n ih =>
    by_cases h : a < A v
    · simp [finiteHit, h]
    · rw [finiteHit, if_neg h, finiteHit, if_neg h]
      exact Set.iUnion_mono fun e => ih _

theorem exceeds_subset_iUnion (A : List (Fin 𝔯) → ℝ) (π : ScanRule 𝔯) (a : ℝ) :
    {Y | ∃ n, a < A (π.transcript Y n)} ⊆ ⋃ n, finiteHit A π a [] n := by
  rintro Y ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, mem_finiteHit_of_prefix A π a Y [] n (by simp)
    ⟨n, le_rfl, by simpa using hn⟩⟩

/-- A weighted-balanced nonnegative account starting at one is bounded almost surely. -/
theorem ae_bounded_of_weightedBalance (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    (A : List (Fin 𝔯) → ℝ) (π : ScanRule 𝔯) (hA0 : A [] = 1)
    (hbal : ∀ v, ∑ e : Fin 𝔯, ENNReal.ofReal (A (v ++ [e])) * μ (inputEvent π (v ++ [e])) =
      ENNReal.ofReal (A v) * μ (inputEvent π v)) :
    ∀ᵐ X ∂μ, ∃ B : ℝ, ∀ n, A (π.transcript X n) ≤ B := by
  rw [ae_iff]
  let Bad : Set (ℕ → Fin 𝔯) := {X | ¬∃ B : ℝ, ∀ n, A (π.transcript X n) ≤ B}
  have hbound (m : ℕ) : μ Bad ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    have hsub : Bad ⊆ ⋃ n, finiteHit A π ((2 : ℝ) ^ m) [] n := by
      intro X hX
      apply exceeds_subset_iUnion A π
      by_contra h
      apply hX
      refine ⟨(2 : ℝ) ^ m, fun n => ?_⟩
      exact le_of_not_gt (fun hn => h ⟨n, hn⟩)
    apply (measure_mono hsub).trans
    rw [(finiteHit_mono A π ((2 : ℝ) ^ m) []).measure_iUnion]
    apply iSup_le
    intro n
    have h := finiteHit_bound μ A π hbal ((2 : ℝ) ^ m) [] n
    have hev : inputEvent π ([] : List (Fin 𝔯)) = Set.univ := by
      ext X; simp [inputEvent]
    simp only [hA0, ENNReal.ofReal_one, hev, measure_univ, mul_one,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
    have hc : (1 / 2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ m = 1 := by
      rw [← mul_pow, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    calc
      _ = (1 / 2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ m * μ (finiteHit A π ((2 : ℝ) ^ m) [] n)) := by
        rw [← mul_assoc, hc, one_mul]
      _ ≤ (1 / 2 : ℝ≥0∞) ^ m * 1 := by gcongr
      _ = _ := mul_one _
  have hzero : μ Bad ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
      (Filter.Eventually.of_forall hbound)
  exact le_antisymm hzero bot_le

/-! ### The fair/forced criterion -/

/-- The forced absolute wager at a history. -/
noncomputable def forcedAmount (select : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → Fin 𝔯 → ℝ)
    (v : List (Fin 𝔯)) : ℝ :=
  if select v then 0 else ∑ e, |f v e|

theorem forcedAmount_nonneg (select : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → Fin 𝔯 → ℝ)
    (v : List (Fin 𝔯)) : 0 ≤ forcedAmount select f v := by
  unfold forcedAmount
  split_ifs
  · exact le_refl 0
  · positivity

/-- **Fair/forced criterion.** A positive capital whose fractions are at least `-1/2` and
sum to zero is almost surely bounded when selected steps are fair, children of the same
residue have equal mass, and the forced absolute wagers are almost surely summable. -/
theorem ae_bounded_capital (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    (π : ScanRule 𝔯) (N : List (Fin 𝔯) → ℝ) (hN0 : N [] = 1)
    (hNstep : ∀ v e, N (v ++ [e]) = N v * (1 + f v e))
    (hf : ∀ v e, -(1 / 2 : ℝ) ≤ f v e) (hsum : ∀ v, ∑ e, f v e = 0)
    (hfair : FairLaw μ π select) (hclass : ClassLaw 𝔭 μ π)
    (hforced : ∀ᵐ X ∂μ, Summable (fun n => forcedAmount select f (π.transcript X n))) :
    ∀ᵐ X ∂μ, ∃ B : ℝ, ∀ n, N (π.transcript X n) ≤ B := by
  obtain ⟨A, hA⟩ : ∃ A, A = account (balancedFactor (𝔭 := 𝔭) select f) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = account (forcedFactor (𝔭 := 𝔭) select f) := ⟨_, rfl⟩
  have hA0 : A [] = 1 := by rw [hA]; rfl
  have hF0' : F [] = 1 := by rw [hF]; rfl
  have hAs : ∀ v e, A (v ++ [e]) = A v * balancedFactor (𝔭 := 𝔭) select f v e := by
    intro v e; rw [hA]; exact account_snoc _ v e
  have hFs : ∀ v e, F (v ++ [e]) = F v * forcedFactor (𝔭 := 𝔭) select f v e := by
    intro v e; rw [hF]; exact account_snoc _ v e
  have hNAF : ∀ v, N v = A v * F v := by
    intro v
    induction v using List.reverseRecOn with
    | nil => rw [hN0, hA0, hF0', one_mul]
    | append_singleton v e ih =>
      rw [hNstep, ih, hAs, hFs, factor_eq (𝔭 := 𝔭) hf v e]
      ring
  have hA_nonneg : ∀ v, 0 ≤ A v := by
    intro v
    induction v using List.reverseRecOn with
    | nil => rw [hA0]; norm_num
    | append_singleton v e ih =>
      rw [hAs]
      exact mul_nonneg ih (balancedFactor_nonneg hf v e)
  have hF_nonneg : ∀ v, 0 ≤ F v := by
    intro v
    induction v using List.reverseRecOn with
    | nil => rw [hF0']; norm_num
    | append_singleton v e ih =>
      rw [hFs]
      exact mul_nonneg ih (forcedFactor_nonneg hf v e)
  have hbal : ∀ v, ∑ e : Fin 𝔯, ENNReal.ofReal (A (v ++ [e])) * μ (inputEvent π (v ++ [e])) =
      ENNReal.ofReal (A v) * μ (inputEvent π v) := by
    intro v
    simp only [hAs]
    simp_rw [ENNReal.ofReal_mul (hA_nonneg v), mul_assoc]
    rw [← Finset.mul_sum, balanced_weightedBalance μ π hf hsum hfair hclass v
      (measure_ne_top _ _)]
  have hFle : ∀ X n, F (π.transcript X n) ≤
      Real.exp (∑ t ∈ Finset.range n, forcedAmount select f (π.transcript X t)) := by
    intro X n
    induction n with
    | zero => simp [hF0']
    | succ n ih =>
      rw [ScanRule.transcript_succ, hFs, Finset.sum_range_succ, Real.exp_add]
      exact mul_le_mul ih (forcedFactor_le_exp _ _) (forcedFactor_nonneg hf _ _)
        (Real.exp_pos _).le
  filter_upwards [ae_bounded_of_weightedBalance μ A π hA0 hbal, hforced]
    with X hX hsumm
  obtain ⟨B, hB⟩ := hX
  let S := ∑' n, forcedAmount select f (π.transcript X n)
  refine ⟨max 0 B * Real.exp S, fun n => ?_⟩
  have hsum_le : (∑ t ∈ Finset.range n, forcedAmount select f (π.transcript X t)) ≤ S :=
    hsumm.sum_le_tsum _ (fun _ _ => forcedAmount_nonneg _ _ _)
  rw [hNAF]
  exact mul_le_mul ((hB n).trans (le_max_right _ _))
    ((hFle X n).trans (Real.exp_le_exp.mpr hsum_le)) (hF_nonneg _) (le_max_left _ _)

end KLGen.FairForced
