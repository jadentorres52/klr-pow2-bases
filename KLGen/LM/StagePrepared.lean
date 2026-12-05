module

public import KLGen.LM.StagePreHorizon
public import KLGen.LM.StageReconstruction
public import Klr.StageProgramLength
public import KLGen.LM.StagePrefixCode

/-!
# Fixing the program before selecting the final stage rank

The pool lemma and sparse-list estimates give good candidates at every
sufficiently large rank. The reconstruction compiler gives one fixed code
before the rank is selected, and the explicit pairing estimate gives another
eventual bound. Intersecting these two eventual sets chooses an actual
candidate meeting the short-description budget for every allowed horizon
advice. The Borel partitions are fixed before any stage data.
-/

@[expose] public section

noncomputable section

namespace KLGen.StagePrepared

open Filter MeasureTheory SparseListSearch KLBase
open scoped BigOperators

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The finite protected strategy list in the fixed program header. -/
def protectedRules (s : ℕ → (Strategy 𝔯)) (n : ℕ) : List (Strategy 𝔯) :=
  List.ofFn (fun i : Fin (n + 1) => s i)

@[simp] theorem length_protectedRules (s : ℕ → (Strategy 𝔯)) (n : ℕ) :
    (protectedRules s n).length = n + 1 := List.length_ofFn

/-- Concrete outputs and estimates selected at a rank large enough for the
already fixed reconstruction program. The syndrome remains to be computed. -/
structure Prepared (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
    (old : ℕ → (AffineBlock 𝔯 𝔭)) (n z : ℕ) (error : ℚ) where
  listError : ℚ
  density : ℚ
  listError_pos : 0 < listError
  density_pos : 0 < density
  density_lt : density < 1 / 4
  poolProgram : Nat.Partrec.Code
  program : Nat.Partrec.Code
  rank : ℕ
  pool : List ℕ
  candidates : CodeList
  goodPool : PoolConstruction.GoodPool (fun i => (s i).normalize.scan)
    H (n + 1) (listError : ℝ) z density (Klr.SparseParameters.blockSize rank) pool
  list_eval : candidates ∈ SparseListConstruction.construct 𝔭 density listError rank
  pool_eval : PoolAdvice.encodePool pool ∈ poolProgram.eval (Klr.SparseParameters.blockSize rank)
  index : Fin candidates.length
  rank_pos : 0 < rank
  index_lt : index.val < rank ^ 24
  program_correct : ∀ r q b,
    AffineDescription.run (AffineDescription.programFor program (Nat.pair r (Nat.pair q b))) =
      StageReconstruction.run 𝔭 (protectedRules s n) (StagePrefixCode.prefixHeader old n)
        poolProgram error density listError (r, (q, b))
  program_budget : ∀ b, b ≤ Klr.StageHorizon.adviceBound error (n + 1) →
    2 * (AffineDescription.programFor program (Nat.pair rank (Nat.pair index.val b))).length +
      n + 1 ≤ rank
  high_miss : ∀ a ≤ n, (∑ i : Fin (n + 1),
    (PrefixStage.law old a).real (StagePreHorizon.highMissInput (s i) (H i) pool)) < error
  scores : ∀ y : Fin rank → ZMod 𝔭,
    (∑ i : Fin (n + 1), StageChoice.wagerCost (PrefixStage.law old n) (s i)
      (StagePreHorizon.candidate (𝔯 := 𝔯) goodPool.1 goodPool.2.1 list_eval index y)) < error ∧
    ∀ a ≤ n, (∑ i : Fin (n + 1), (PrefixStage.law old a).real
      (StagePreHorizon.lowDropInput (s i) (H i)
        (StagePreHorizon.candidate (𝔯 := 𝔯) goodPool.1 goodPool.2.1 list_eval index y))) < error

/-- The entire finite-stage preparation exists without an effectiveness
assumption on the infinite sequence of stages or the enumeration of strategies. -/
theorem prepared_of_pools (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (hpool : PoolConstruction.ComputablePools (fun i => (s i).normalize.scan) H) :
    ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ (n z : ℕ), (∀ k < n, ∀ p ∈ (old k).support, p < z) → ∀ (error : ℚ), 0 < error →
          Nonempty (Prepared s H old n z error) := by
  have hstage := StagePreHorizon.eventual_candidates_of_pools (𝔭 := 𝔭) s H hH hpool
  intro old hold n z hz error he
  have heR : (0 : ℝ) < error := by exact_mod_cast he
  obtain ⟨η, hη, _, τ, hτ, hτlt, poolProgram, heventually⟩ :=
    hstage old hold n z hz (error : ℝ) heR
  obtain ⟨program, hprogram⟩ := StageReconstruction.exists_fixed_program (𝔭 := 𝔭)
    (protectedRules s n) (StagePrefixCode.prefixHeader old n) poolProgram error τ η
  have hlength := Klr.StageProgramLength.eventually_programFor_stage_budget
    program (Klr.StageHorizon.adviceBound error (n + 1)) n
  obtain ⟨r, hr, hbudget⟩ := (heventually.and hlength).exists
  obtain ⟨G, L, hG, hL, hGeval, q, hrpos, hq, hhigh, hscores⟩ := hr
  exact ⟨{
    listError := η
    density := τ
    listError_pos := hη
    density_pos := hτ
    density_lt := hτlt
    poolProgram := poolProgram
    program := program
    rank := r
    pool := G
    candidates := L
    goodPool := hG
    list_eval := hL
    pool_eval := hGeval
    index := q
    rank_pos := hrpos
    index_lt := hq
    program_correct := hprogram
    program_budget := fun b hb => hbudget q.val b hq hb
    high_miss := hhigh
    scores := hscores }⟩

/-- The original existence theorem, using the standard fixed partitions. -/
theorem exists_fixed_partitions_prepared (s : ℕ → (Strategy 𝔯)) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ (n z : ℕ), (∀ k < n, ∀ p ∈ (old k).support, p < z) → ∀ (error : ℚ), 0 < error →
          Nonempty (Prepared s H old n z error) := by
  obtain ⟨H, hH, hpool⟩ := PoolConstruction.exists_fixed_partitions_computable_pools
    (fun i => (s i).normalize.scan)
  exact ⟨H, hH, prepared_of_pools s H hH hpool⟩

end KLGen.StagePrepared
