module

public import KLGen.LM.Normalize
public import Klr.StrategyCountability

/-!
# Countably many total computable strategies over `Fin 𝔯`

Two strategies with the same scan program and the same rational approximation
program are equal. Hence the strategies form a countable type, and a separate
null failure set for each of them suffices simultaneously for all of them.
-/

@[expose] public section

namespace KLGen

open MeasureTheory Filter KLBase
open scoped Topology

variable {𝔯 : ℕ}

/-- A uniformly vanishing rational error bound determines the real capital uniquely. -/
theorem capital_eq_of_common_approximation' {α : Type*} {d e : α → ℝ}
    (q : α → ℕ → ℚ)
    (hd : ∀ v n, |(q v n : ℝ) - d v| ≤ (1 / 2 : ℝ) ^ n)
    (he : ∀ v n, |(q v n : ℝ) - e v| ≤ (1 / 2 : ℝ) ^ n) : d = e := by
  funext v
  have hle (n : ℕ) : |d v - e v| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    calc
      |d v - e v| = |(d v - (q v n : ℝ)) + ((q v n : ℝ) - e v)| := by ring_nf
      _ ≤ |d v - (q v n : ℝ)| + |(q v n : ℝ) - e v| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n :=
        add_le_add (by simpa only [abs_sub_comm] using hd v n) (he v n)
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) (abs_nonneg _)))

theorem ScanRule.ext_query' {π τ : ScanRule 𝔯} (h : π.query = τ.query) : π = τ := by
  cases π
  cases τ
  cases h
  rfl

theorem CapitalProcess.ext_value' {d e : CapitalProcess 𝔯} (h : d.value = e.value) : d = e := by
  cases d
  cases e
  cases h
  rfl

/-- The total strategies over `Fin 𝔯` are countable. -/
instance countable_strategy : Countable (Strategy 𝔯) := by
  classical
  have := Klr.countable_computable_functions (α := List (Fin 𝔯)) (β := ℕ)
  have := Klr.countable_computable_functions (α := List (Fin 𝔯) × ℕ) (β := ℤ × ℕ)
  let data : Strategy 𝔯 →
      {f : List (Fin 𝔯) → ℕ // Computable f} ×
      {q : List (Fin 𝔯) × ℕ → ℤ × ℕ // Computable q} := fun s =>
    (⟨s.scan.query, s.scan.computable_query⟩,
      ⟨fun p => ((s.computable_capital.choose p.1 p.2).num,
          (s.computable_capital.choose p.1 p.2).den),
        s.computable_capital.choose_spec.1⟩)
  apply Function.Injective.countable (f := data)
  intro s t h
  have hscan : s.scan = t.scan :=
    ScanRule.ext_query' (congrArg (fun p => p.1.val) h)
  have hnd : ∀ v n, ((s.computable_capital.choose v n).num, (s.computable_capital.choose v n).den) =
      ((t.computable_capital.choose v n).num, (t.computable_capital.choose v n).den) :=
    fun v n => congrFun (congrArg (fun p => p.2.val) h) (v, n)
  have hq : ∀ v n, s.computable_capital.choose v n = t.computable_capital.choose v n := by
    intro v n
    have h1 := congrArg Prod.fst (hnd v n)
    have h2 := congrArg Prod.snd (hnd v n)
    exact Rat.ext h1 h2
  have hvalue : s.capital.value = t.capital.value := by
    apply capital_eq_of_common_approximation' s.computable_capital.choose
      s.computable_capital.choose_spec.2
    intro v n
    rw [hq v n]
    exact t.computable_capital.choose_spec.2 v n
  have hcapital : s.capital = t.capital := CapitalProcess.ext_value' hvalue
  cases s
  cases t
  cases hscan
  cases hcapital
  rfl

/-- A separate null success set for each strategy suffices for all of them at once. -/
theorem ae_klRandom_iff (μ : Measure (ℕ → Fin 𝔯)) :
    (∀ᵐ X ∂μ, KLRandom 𝔯 X) ↔ ∀ s : Strategy 𝔯, ∀ᵐ X ∂μ, ¬s.Succeeds X :=
  ae_all_iff

variable [NeZero 𝔯] [Fact (1 < 𝔯)]

/-- It suffices to defeat all the normalized strategies almost surely. -/
theorem ae_klRandom_of_normalized (μ : Measure (ℕ → Fin 𝔯))
    (h : ∀ s : Strategy 𝔯, ∀ᵐ X ∂μ, ¬s.normalize.Succeeds X) :
    ∀ᵐ X ∂μ, KLRandom 𝔯 X := by
  apply (ae_klRandom_iff μ).mpr
  intro s
  filter_upwards [h s] with X hX
  exact fun hs => hX (s.normalize_preserves_success hs)

end KLGen
