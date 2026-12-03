module

public import KLBase.ResiduePools
public import KLBase.ResidueDescription
public import Klr.ConfinedStageConstruction
public import Klr.StageEnumeration
public import Klr.BlockRandomness

/-!
# Defeating block-respecting strategies with two nonrandom residue classes

The Liu–Meng stage construction is run against all `a`-block-respecting binary
strategies. At even stages the affine block uses only coordinates congruent to
`r` modulo `M`, at odd stages only coordinates congruent to `r + 1`. The
common Borel partitions supply both kinds of pools (`KLBase.ResiduePools`), so
the resulting law defeats every block-respecting strategy, while each of the
two residue classes fails its own Martin-Löf test (`KLBase.ResidueDescription`).

This generalizes `Klr.ParityConstruction` (the case `a = M = 2`, `r = 0`).
-/

@[expose] public section

noncomputable section

namespace KLBase.ResidueConstruction

open Klr MeasureTheory ResiduePools ResidueDescription

variable {a M r : ℕ}

/-- The complete stage construction with alternating residue supports. -/
theorem exists_sequence (ha : 0 < a) (hr : r + 1 < M) (hshare : SharesBlock a M r)
    (s : ℕ → BettingStrategy) (hs : ∀ i, BlockRespecting a (s i).scan) :
    ∃ (H : ℕ → Set Cantor) (B : ℕ → AffineBlock) (V : ℕ → ℕ),
      (∀ i, MeasurableSet (H i)) ∧
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ n, ∀ p ∈ (B n).support, p % M = r + n % 2) ∧
      (∀ i, StageEstimates B (s i).normalize.scan
        (s i).normalize.capital.wager V (H i) i) ∧
      ∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event c = (B n).event := by
  obtain ⟨H, hH, hpools⟩ := exists_fixed_partitions_shifted_pools hr ha
    (fun i => (s i).normalize.scan) (fun i => by
      rw [BettingStrategy.normalize_scan]
      exact hs i) hshare
  have hp : ConfinedStageConstruction.PoolSupply s H
      (fun n p => p % M = r + n % 2) := by
    intro n η hη z
    exact hpools (n + 1) η hη z (n % 2) (Nat.mod_lt _ (by decide))
  obtain ⟨B, V, hd, hc, he, hp⟩ :=
    ConfinedStageConstruction.exists_sequence s H hH (fun n p => p % M = r + n % 2) hp
  exact ⟨H, B, V, hH, hd, hc, he, hp⟩

/-- A classical covering enumeration of the block-respecting strategies. -/
theorem exists_surjective (a : ℕ) :
    ∃ s : ℕ → {t : BettingStrategy // BlockRespecting a t.scan}, Function.Surjective s := by
  classical
  let : Encodable {t : BettingStrategy // BlockRespecting a t.scan} := Encodable.ofCountable _
  have hidle : BlockRespecting a StageEnumeration.idle.scan := blockRespecting_monotone a
  let idle : {t : BettingStrategy // BlockRespecting a t.scan} := ⟨StageEnumeration.idle, hidle⟩
  let s (n : ℕ) : {t : BettingStrategy // BlockRespecting a t.scan} :=
    (Encodable.decode n).getD idle
  refine ⟨s, fun t => ⟨Encodable.encode t, ?_⟩⟩
  simp [s]

/-- Alternating residue blocks yield a sequence resisting every block-respecting
strategy while both residue classes fail Martin-Löf randomness. -/
theorem exists_blockRespectingRandom_residues_not_martinLofRandom
    (ha : 0 < a) (hr : r + 1 < M) (hshare : SharesBlock a M r) :
    ∃ X : Cantor, BlockRespectingRandom a X ∧
      ¬MartinLofRandom (sel M r X) ∧ ¬MartinLofRandom (sel M (r + 1) X) := by
  obtain ⟨s, hs⟩ := exists_surjective a
  obtain ⟨H, B, V, _, hdis, hres, hest, hprogram⟩ :=
    exists_sequence ha hr hshare (fun i => (s i).val) (fun i => (s i).property)
  have hfail : ∀ i, ∀ᵐ X ∂BlockProduct.law B hdis,
      ¬(s i).val.normalize.Succeeds X := by
    intro i
    exact BlockRandomness.ae_not_succeeds B hdis (s i).val.normalize
      (s i).val.normalize_wager_abs_le_half ((hest i).ae_summable_forcedWager hdis)
  have hall : ∀ᵐ X ∂BlockProduct.law B hdis,
      ∀ i, ¬(s i).val.normalize.Succeeds X := ae_all_iff.mpr hfail
  have hboth : ∀ᵐ X ∂BlockProduct.law B hdis,
      BlockRespectingRandom a X ∧
        ¬MartinLofRandom (sel M r X) ∧ ¬MartinLofRandom (sel M (r + 1) X) := by
    filter_upwards [hall, BlockProduct.ae_all_blocks B hdis] with X hX hblocks
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hsuccess
      obtain ⟨i, hi⟩ := hs ⟨t, ht⟩
      have he : (s i).val = t := congrArg Subtype.val hi
      exact hX i (he ▸ t.normalize_preserves_success hsuccess)
    · apply not_martinLofRandom_sel_of_blocks (by omega) B (fun n => 2 * n) (fun n => by omega)
        _ hprogram X hblocks
      intro n k hk
      have := hres (2 * n) k hk
      simpa using this
    · apply not_martinLofRandom_sel_of_blocks hr B (fun n => 2 * n + 1) (fun n => by omega)
        _ hprogram X hblocks
      intro n k hk
      have := hres (2 * n + 1) k hk
      simpa [Nat.add_mod] using this
  exact hboth.exists

end KLBase.ResidueConstruction
