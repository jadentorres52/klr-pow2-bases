module

public import KLGen.BlockRespecting
public import KLBase.ResiduePools
public import KLGen.ResiduePools
public import KLGen.ResidueDescription
public import KLGen.LM.ConfinedStageConstruction
public import KLGen.LM.StageEnumeration
public import KLGen.LM.BlockRandomness

/-!
# Defeating block-respecting base-`r` strategies with two nonrandom residue classes

The Liu–Meng stage construction, over the alphabet `Fin r` with affine
constraints over `ZMod p` on the residues modulo a prime `p ∣ r`, is run
against all `a`-block-respecting base-`r` strategies. At even stages the
affine block uses only coordinates congruent to `ρ` modulo `M`, at odd stages
only coordinates congruent to `ρ + 1`. The resulting law defeats every
block-respecting strategy, while each of the two residue classes fails its own
Martin-Löf test.
-/

@[expose] public section

noncomputable section

namespace KLGen.ResidueConstruction

open KLBase

/-- The digits of `X` in the residue class `ρ` modulo `M`. -/
def sel {r : ℕ} (M ρ : ℕ) (X : ℕ → Fin r) : ℕ → Fin r := fun n => X (M * n + ρ)

/-- The monotone scan reads whole aligned blocks. -/
theorem blockRespecting_monotone {r : ℕ} (a : ℕ) : BlockRespecting a (monotoneScan r) := by
  intro v hv
  refine ⟨by simpa [monotoneScan] using hv, fun w _ => ?_⟩
  simp [monotoneScan]

/-- A classical covering enumeration of the block-respecting strategies. -/
theorem exists_surjective {r : ℕ} [NeZero r] (a : ℕ) :
    ∃ s : ℕ → {t : Strategy r // BlockRespecting a t.scan}, Function.Surjective s := by
  classical
  let : Encodable {t : Strategy r // BlockRespecting a t.scan} := Encodable.ofCountable _
  let idle : {t : Strategy r // BlockRespecting a t.scan} :=
    ⟨StageEnumeration.idle, blockRespecting_monotone a⟩
  let s (n : ℕ) : {t : Strategy r // BlockRespecting a t.scan} :=
    (Encodable.decode n).getD idle
  refine ⟨s, fun t => ⟨Encodable.encode t, ?_⟩⟩
  simp [s]

/-- The complete stage construction with alternating residue supports. -/
theorem exists_sequence {r p a M ρ : ℕ} [NeZero r] [Fact (1 < r)] [Fact p.Prime] [Fact (p ∣ r)]
    (ha : 0 < a) (hρ : ρ + 1 < M) (hshare : KLBase.ResiduePools.SharesBlock a M ρ)
    (s : ℕ → Strategy r) (hs : ∀ i, BlockRespecting a (s i).scan) :
    ∃ (H : ℕ → Set (ℕ → Fin r)) (B : ℕ → AffineBlock r p) (V : ℕ → ℕ),
      (∀ i, MeasurableSet (H i)) ∧
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ n, ∀ q ∈ (B n).support, q % M = ρ + n % 2) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      ∀ n : ℕ, ∃ (q : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run q ∧ AffineCode.valid p c = true ∧
          2 * q.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event r p c = (B n).event := by
  obtain ⟨H, hH, hpools⟩ := KLGen.ResiduePools.exists_fixed_partitions_shifted_pools hρ ha
    (fun i => (s i).normalize.scan) (fun i => by
      rw [Strategy.normalize_scan]
      exact hs i) hshare
  have hp : ConfinedStageConstruction.PoolSupply s H (fun n q => q % M = ρ + n % 2) := by
    intro n η hη z
    exact hpools (n + 1) η hη z (n % 2) (Nat.mod_lt _ (by decide))
  obtain ⟨B, V, hd, hc, he, hq⟩ :=
    ConfinedStageConstruction.exists_sequence (𝔭 := p) s H hH (fun n q => q % M = ρ + n % 2) hp
  exact ⟨H, B, V, hH, hd, hc, he, hq⟩

/-- Alternating residue blocks yield a sequence resisting every block-respecting
strategy while both residue classes fail Martin-Löf randomness. -/
theorem exists_blockRespectingRandom_residues_not_mlRandom {r a M ρ : ℕ} [NeZero r]
    (hr : 2 ≤ r) (ha : 0 < a) (hρ : ρ + 1 < M) (hshare : ResiduePools.SharesBlock a M ρ) :
    ∃ X : ℕ → Fin r, BlockRespectingRandom a X ∧
      ¬MLRandom r (sel M ρ X) ∧ ¬MLRandom r (sel M (ρ + 1) X) := by
  haveI : Fact (1 < r) := ⟨hr⟩
  haveI : Fact (Nat.minFac r).Prime := ⟨Nat.minFac_prime (by omega)⟩
  haveI : Fact (Nat.minFac r ∣ r) := ⟨Nat.minFac_dvd r⟩
  obtain ⟨s, hs⟩ := exists_surjective (r := r) a
  obtain ⟨H, B, V, _, hdis, hres, hest, hprogram⟩ :=
    exists_sequence (p := Nat.minFac r) ha hρ hshare (fun i => (s i).val) (fun i => (s i).property)
  have hfail : ∀ i, ∀ᵐ X ∂BlockProduct.law B hdis, ¬(s i).val.normalize.Succeeds X := by
    intro i
    apply BlockRandomness.ae_not_succeeds B hdis (s i).val
    simp_rw [BlockRandomness.forcedWagers_eq]
    exact (hest i).ae_summable_forcedWager hdis
  have hall : ∀ᵐ X ∂BlockProduct.law B hdis, ∀ i, ¬(s i).val.normalize.Succeeds X :=
    MeasureTheory.ae_all_iff.mpr hfail
  have hboth : ∀ᵐ X ∂BlockProduct.law B hdis, BlockRespectingRandom a X ∧
      ¬MLRandom r (sel M ρ X) ∧ ¬MLRandom r (sel M (ρ + 1) X) := by
    filter_upwards [hall, BlockProduct.ae_all_blocks B hdis] with X hX hblocks
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hsuccess
      obtain ⟨i, hi⟩ := hs ⟨t, ht⟩
      have he : (s i).val = t := congrArg Subtype.val hi
      exact hX i (he ▸ t.normalize_preserves_success hsuccess)
    · exact ResidueDescription.not_mlRandom_sel_of_blocks (by omega) B (fun n => 2 * n)
        (fun n => by omega) (fun n k hk => by have := hres (2 * n) k hk; omega) hprogram X hblocks
    · exact ResidueDescription.not_mlRandom_sel_of_blocks hρ B (fun n => 2 * n + 1)
        (fun n => by omega) (fun n k hk => by have := hres (2 * n + 1) k hk; omega)
        hprogram X hblocks
  exact hboth.exists

end KLGen.ResidueConstruction
