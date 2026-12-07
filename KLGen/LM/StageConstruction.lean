module

public import KLGen.LM.StageOneStep
public import KLGen.LM.StageRecursion

/-!
# The completed stage construction

The Borel partitions are fixed before any stage is chosen. For every finite
history, preparation supplies a candidate and a fixed reconstruction program;
the one-step theorem supplies its actual horizon, syndrome and short output.
Enlarging the requested cutoff separates the new block from every old support.
This discharges the extension premise of the global recursion.
-/

@[expose] public section

noncomputable section

namespace KLGen.StageConstruction

open MeasureTheory KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- A prescribed family of partitions with the ordinary pool contract supports
every finite stage, at any positive rational error. -/
theorem exists_step_of_pools (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (hpool : PoolConstruction.ComputablePools (fun i => (s i).normalize.scan) H)
    (old : ℕ → (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) (error : ℚ) (he : 0 < error) :
    ∃ C V, StageRecursion.Step s H old n z error C V := by
  let z' := max z ((PrefixStage.prefixSupport old n).sup id + 1)
  have hz : ∀ k < n, ∀ p ∈ (old k).support, p < z' := by
    intro k hk p hp
    have hmem : p ∈ PrefixStage.prefixSupport old n :=
      (PrefixStage.mem_prefixSupport old n p).mpr ⟨k, hk, hp⟩
    have hle : p ≤ (PrefixStage.prefixSupport old n).sup id :=
      Finset.le_sup (f := id) hmem
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
  obtain ⟨P⟩ := StagePrepared.prepared_of_pools s H hH hpool old hold n z' hz error he
  obtain ⟨C, V, hstep⟩ := P.to_step hold he hz
  refine ⟨C, V, { hstep with above := ?_ }⟩
  intro p hp
  exact (le_max_left z _).trans (hstep.above p hp)

/-- One fixed family of Borel partitions admits an actual, fully represented
extension after every disjoint finite history and beyond every requested cutoff. -/
theorem exists_fixed_partitions_steps (s : ℕ → (Strategy 𝔯)) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ old : ℕ → (AffineBlock 𝔯 𝔭),
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ n z : ℕ, ∃ C V,
          StageRecursion.Step s H old n z (Klr.StageErrorBudget.rational n) C V := by
  obtain ⟨H, hH, hpool⟩ := PoolConstruction.exists_fixed_partitions_computable_pools
    (fun i => (s i).normalize.scan)
  refine ⟨H, hH, ?_⟩
  intro old hold n z
  exact exists_step_of_pools s H hH hpool old hold n z (Klr.StageErrorBudget.rational n)
    (Klr.StageErrorBudget.rational_pos n)

/-- The actual infinite block sequence has every required estimate and one
short exact affine description at each Martin-Löf test level. -/
theorem exists_sequence (s : ℕ → (Strategy 𝔯)) :
    ∃ (H : ℕ → Set (ℕ → Fin 𝔯)) (B : ℕ → (AffineBlock 𝔯 𝔭)) (V : ℕ → ℕ),
      (∀ i, MeasurableSet (H i)) ∧
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ i, StageEstimates B (s i).normalize.scan
        (s i).wager V (H i) i) ∧
      ∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event := by
  obtain ⟨H, hH, hstep⟩ := exists_fixed_partitions_steps (𝔭 := 𝔭) s
  obtain ⟨B, V, hdis, hest, hprogram⟩ := StageRecursion.exists_sequence (𝔭 := 𝔭) s H hstep hH
  exact ⟨H, B, V, hH, hdis, hest, hprogram⟩

end KLGen.StageConstruction
