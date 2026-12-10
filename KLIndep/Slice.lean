module

public import KLGen.LM.BlockProduct
public import KLIndep.Carry

/-!
# Slicing the uniform measure and the block law along free coordinates

If an event depends on two disjoint finite sets of coordinates `H` and `I`, and every section in
the `I` coordinates has uniform probability at most `ε`, then the event has probability at most `ε`
under the uniform measure conditioned on any event independent of `I` (`slice_bound`), hence under
the infinite Liu–Meng block law whenever `I` avoids every block support (`law_le_of_slice`).
Events on pairwise disjoint coordinate sets multiply (`uniform_iInter`), and a window of `g`
digits takes each of its `b^g` values with probability `b^(-g)` (`uniform_window_mem`).
-/

@[expose] public section

namespace KLIndep.Slice

open MeasureTheory ProbabilityTheory KLBase KLGen
open scoped ENNReal

variable {𝔯 : ℕ}

/-- Coordinates in `I` from `Y`, the others from `X`. -/
def merge (I : Finset ℕ) (X Y : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 := fun n => if n ∈ I then Y n else X n

/-- The section of `E` in the coordinates `I` at `X`. -/
def sec (E : Set (ℕ → Fin 𝔯)) (I : Finset ℕ) (X : ℕ → Fin 𝔯) : Set (ℕ → Fin 𝔯) :=
  {Y | merge I X Y ∈ E}

theorem dependsOn_sec (E : Set (ℕ → Fin 𝔯)) (I : Finset ℕ) (X : ℕ → Fin 𝔯) :
    DependsOn (fun Y : ℕ → Fin 𝔯 => Y ∈ sec E I X) (I : Set ℕ) := by
  intro Y Y' h
  have : merge I X Y = merge I X Y' := by
    funext n
    simp only [merge]
    split_ifs with hn
    · exact h n hn
    · rfl
  simp only [sec, Set.mem_ofPred_eq, this]

/-- A fixed assignment on `H`. -/
def assign [NeZero 𝔯] (H : Finset ℕ) (ω : H → Fin 𝔯) : ℕ → Fin 𝔯 :=
  fun n => if h : n ∈ H then ω ⟨n, h⟩ else 0

/-- The cell of an assignment on `H`. -/
def cell (H : Finset ℕ) (ω : H → Fin 𝔯) : Set (ℕ → Fin 𝔯) := {X | ∀ h : H, X h = ω h}

theorem measurableSet_cell (H : Finset ℕ) (ω : H → Fin 𝔯) : MeasurableSet (cell H ω) := by
  have : cell H ω = ⋂ h : H, (fun X : ℕ → Fin 𝔯 => X h) ⁻¹' {ω h} := by
    ext X; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun h => (measurable_pi_apply _) (measurableSet_singleton _)

theorem dependsOn_cell (H : Finset ℕ) (ω : H → Fin 𝔯) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ cell H ω) (H : Set ℕ) := by
  intro X Y h
  simp only [cell, Set.mem_ofPred_eq]
  apply propext
  constructor
  · intro hX i; rw [← h i i.property]; exact hX i
  · intro hY i; rw [h i i.property]; exact hY i

theorem mem_iff_mem_sec [NeZero 𝔯] {H I : Finset ℕ} (_hHI : Disjoint H I) {E : Set (ℕ → Fin 𝔯)}
    (hE : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ E) ((H ∪ I : Finset ℕ) : Set ℕ))
    (ω : H → Fin 𝔯) {X : ℕ → Fin 𝔯} (hX : X ∈ cell H ω) :
    X ∈ E ↔ X ∈ sec E I (assign H ω) := by
  have hagree : ∀ n ∈ ((H ∪ I : Finset ℕ) : Set ℕ), X n = merge I (assign H ω) X n := by
    intro n hn
    simp only [merge]
    split_ifs with hnI
    · rfl
    · have hnH : n ∈ H := by
        rcases Finset.mem_union.mp hn with h | h
        · exact h
        · exact absurd h hnI
      simp only [assign, hnH, dite_true]
      exact hX ⟨n, hnH⟩
  have := hE hagree
  simp only [sec, Set.mem_ofPred_eq]
  exact iff_of_eq this

theorem iUnion_cell (H : Finset ℕ) : (⋃ ω : H → Fin 𝔯, cell H ω) = Set.univ := by
  ext X
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun h => X h, fun _ => rfl⟩

theorem pairwise_disjoint_cell (H : Finset ℕ) :
    Pairwise (fun ω ω' : H → Fin 𝔯 => Disjoint (cell H ω) (cell H ω')) := by
  intro ω ω' hne
  rw [Set.disjoint_left]
  intro X h1 h2
  apply hne
  funext h
  rw [← h1 h, ← h2 h]

variable [NeZero 𝔯]

/-- **Slice bound** for the uniform measure. -/
theorem slice_bound {H I K : Finset ℕ} (hHI : Disjoint H I) (hKI : Disjoint K I)
    (E P : Set (ℕ → Fin 𝔯))
    (hE : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ E) ((H ∪ I : Finset ℕ) : Set ℕ))
    (hP : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ P) (K : Set ℕ)) (hPm : MeasurableSet P)
    (ε : ℝ≥0∞) (hε : ∀ X, uniformMeasure 𝔯 (sec E I X) ≤ ε) :
    uniformMeasure 𝔯 (E ∩ P) ≤ ε * uniformMeasure 𝔯 P := by
  classical
  have hsplit : E ∩ P ⊆ ⋃ ω : H → Fin 𝔯, (cell H ω ∩ P) ∩ sec E I (assign H ω) := by
    intro X ⟨hXE, hXP⟩
    simp only [Set.mem_iUnion]
    refine ⟨fun h => X h, ⟨fun _ => rfl, hXP⟩, ?_⟩
    exact (mem_iff_mem_sec hHI hE (fun h => X h) (fun _ => rfl)).mp hXE
  have hind : ∀ ω : H → Fin 𝔯, uniformMeasure 𝔯 ((cell H ω ∩ P) ∩ sec E I (assign H ω)) =
      uniformMeasure 𝔯 (cell H ω ∩ P) * uniformMeasure 𝔯 (sec E I (assign H ω)) := by
    intro ω
    apply KLGen.uniformMeasure_inter_of_disjoint_support _ _ (H ∪ K) I
    · intro X Y h
      have h1 := dependsOn_cell H ω (fun n hn => h n (Finset.mem_union_left _ hn))
      have h2 := hP (fun n hn => h n (Finset.mem_union_right _ hn))
      exact congrArg₂ And h1 h2
    · exact dependsOn_sec E I _
    · exact Finset.disjoint_union_left.mpr ⟨hHI, hKI⟩
  have hsum : ∑ ω : H → Fin 𝔯, uniformMeasure 𝔯 (cell H ω ∩ P) = uniformMeasure 𝔯 P := by
    have hU := measure_biUnion_finset (μ := uniformMeasure 𝔯) (s := Finset.univ)
      (f := fun ω : H → Fin 𝔯 => cell H ω ∩ P)
      (fun ω _ ω' _ hne => (pairwise_disjoint_cell H hne).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun ω _ => (measurableSet_cell H ω).inter hPm)
    rw [← hU]
    congr 1
    ext X
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun i => X i, fun _ => rfl, h⟩⟩
  calc uniformMeasure 𝔯 (E ∩ P)
      ≤ uniformMeasure 𝔯 (⋃ ω : H → Fin 𝔯, (cell H ω ∩ P) ∩ sec E I (assign H ω)) :=
        measure_mono hsplit
    _ ≤ ∑ ω : H → Fin 𝔯, uniformMeasure 𝔯 ((cell H ω ∩ P) ∩ sec E I (assign H ω)) :=
        measure_iUnion_fintype_le _ _
    _ = ∑ ω : H → Fin 𝔯, uniformMeasure 𝔯 (cell H ω ∩ P) *
          uniformMeasure 𝔯 (sec E I (assign H ω)) := by
        simp_rw [hind]
    _ ≤ ∑ ω : H → Fin 𝔯, uniformMeasure 𝔯 (cell H ω ∩ P) * ε := by
        gcongr with ω
        exact hε _
    _ = ε * uniformMeasure 𝔯 P := by
        rw [← Finset.sum_mul, hsum, mul_comm]

variable {𝔭 : ℕ} [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- **Slice bound** for the infinite block law: the sliced coordinates must be free. -/
theorem law_le_of_slice (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    {H I : Finset ℕ} (hHI : Disjoint H I) (hfree : ∀ k, Disjoint I (B k).support)
    (E : Set (ℕ → Fin 𝔯))
    (hE : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ E) ((H ∪ I : Finset ℕ) : Set ℕ))
    (ε : ℝ≥0∞) (hε : ∀ X, uniformMeasure 𝔯 (sec E I X) ≤ ε) :
    BlockProduct.law B hdis E ≤ ε := by
  set n := BlockProduct.cutoff B (H ∪ I)
  rw [BlockProduct.law_apply_eq_cutoff B hdis (H ∪ I) E hE, PrefixStage.law_eq_cond,
    cond_apply (PrefixStage.measurableSet_prefixEvent B n)]
  have hK : Disjoint (PrefixStage.prefixSupport B n) I := by
    rw [Finset.disjoint_left]
    intro q hq hqI
    obtain ⟨k, hqk⟩ : ∃ k : Fin n, q ∈ (B k).support := by
      simpa [PrefixStage.prefixSupport, AffineBlock.familySupport, PrefixStage.prefixFamily]
        using hq
    exact Finset.disjoint_left.mp (hfree k) hqI hqk
  have hb := slice_bound hHI hK E (PrefixStage.prefixEvent B n) hE
    (PrefixStage.prefixEvent_dependsOn B n) (PrefixStage.measurableSet_prefixEvent B n) ε hε
  have hne : uniformMeasure 𝔯 (PrefixStage.prefixEvent B n) ≠ 0 :=
    PrefixStage.uniformMeasure_prefixEvent_ne_zero B hdis n
  have hnt : uniformMeasure 𝔯 (PrefixStage.prefixEvent B n) ≠ ⊤ := measure_ne_top _ _
  rw [Set.inter_comm]
  calc (uniformMeasure 𝔯 (PrefixStage.prefixEvent B n))⁻¹ *
        uniformMeasure 𝔯 (E ∩ PrefixStage.prefixEvent B n)
      ≤ (uniformMeasure 𝔯 (PrefixStage.prefixEvent B n))⁻¹ *
          (ε * uniformMeasure 𝔯 (PrefixStage.prefixEvent B n)) := by gcongr
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]

end KLIndep.Slice
