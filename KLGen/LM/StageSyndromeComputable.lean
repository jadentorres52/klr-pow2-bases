module

public import KLGen.LM.StageFiniteScan

/-!
# Computable exact minimization over the finite syndrome space

The syndrome is recovered by finite search, not supplied as rank-many advice
bits. Ties retain the first minimizer in the explicit enumeration of words with
entries `< 𝔭`.
The computation is uniform in every parameter of the rational objective.
-/

@[expose] public section

namespace KLGen.StageSyndrome

open SparseSearch Klr.RationalComputability KLBase

variable {𝔭 : ℕ} [Fact 𝔭.Prime]

/-- The first index minimizing a rational cost on `0, ..., n`. -/
def minIndex (cost : ℕ → ℚ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if cost (minIndex cost n) ≤ cost (n + 1) then minIndex cost n else n + 1

theorem minIndex_le (cost : ℕ → ℚ) (n : ℕ) : minIndex cost n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [minIndex]; split <;> omega

theorem cost_minIndex_le (cost : ℕ → ℚ) (n k : ℕ) (hk : k ≤ n) :
    cost (minIndex cost n) ≤ cost k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    rw [minIndex]
    split_ifs with h
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h
      · exact ih (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · exact (le_of_lt (lt_of_not_ge h)).trans (ih (by omega))

/-- Exact rational comparison makes the bounded minimization computable. -/
theorem computable_minIndex {α : Type*} [Primcodable α] {cost : α → ℕ → ℚ}
    (hc : Computable₂ cost) :
    Computable (fun p : α × ℕ => minIndex (cost p.1) p.2) := by
  have ha : Computable (fun p : (α × ℕ) × (ℕ × ℕ) => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hp : Computable (fun p : (α × ℕ) × (ℕ × ℕ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hn : Computable (fun p : (α × ℕ) × (ℕ × ℕ) => p.2.1 + 1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)
  have hle := primrec_rat_le.decide.to_comp.comp (hc.comp ha hp) (hc.comp ha hn)
  have hs := Computable.cond hle hp hn
  apply (Computable.nat_rec Computable.snd (Computable.const 0) hs.to₂).of_eq
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih =>
    simpa only [Nat.rec_add_one, Bool.cond_decide, minIndex] using
      congrArg (fun k => if cost p.1 k ≤ cost p.1 (n + 1) then k else n + 1) ih

theorem length_words (k : ℕ) : (SparseSearch.words 𝔭 k).length = 𝔭 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SparseSearch.words, List.length_flatMap, List.length_map, ih, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul, pow_succ, mul_comm]

theorem length_words_pos (k : ℕ) : 0 < (SparseSearch.words 𝔭 k).length := by
  rw [length_words]
  exact pow_pos (Fact.out : 𝔭.Prime).pos k

/-- The finite syndrome word (entries `< 𝔭`) minimizing the supplied exact
rational objective. -/
def choose (𝔭 k : ℕ) (cost : List ℕ → ℚ) : List ℕ :=
  let ys := SparseSearch.words 𝔭 k
  ys.getD (minIndex (fun i => cost (ys.getD i [])) (ys.length - 1)) []

theorem choose_mem (k : ℕ) (cost : List ℕ → ℚ) : choose 𝔭 k cost ∈ SparseSearch.words 𝔭 k := by
  have hpos := length_words_pos (𝔭 := 𝔭) k
  have hk : minIndex (fun i => cost ((SparseSearch.words 𝔭 k).getD i []))
      ((SparseSearch.words 𝔭 k).length - 1) < (SparseSearch.words 𝔭 k).length :=
    lt_of_le_of_lt (minIndex_le _ _) (by omega)
  unfold choose
  rw [List.getD_eq_getElem _ [] hk]
  exact List.getElem_mem _

theorem choose_min (k : ℕ) (cost : List ℕ → ℚ) (y : List ℕ) (hy : y ∈ SparseSearch.words 𝔭 k) :
    cost (choose 𝔭 k cost) ≤ cost y := by
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hy
  have h := cost_minIndex_le (fun i => cost ((SparseSearch.words 𝔭 k).getD i []))
    ((SparseSearch.words 𝔭 k).length - 1) i (by omega)
  simpa only [choose, List.getD_eq_getElem _ [] hi, hiy] using h

/-- The minimizer is a total computation, even when the number of syndrome
digits and the entire rational objective vary with the reconstruction input. -/
theorem computable_choose {α : Type*} [Primcodable α] {k : α → ℕ}
    {cost : α → List ℕ → ℚ} (hk : Computable k) (hc : Computable₂ cost) :
    Computable (fun a => choose 𝔭 (k a) (cost a)) := by
  have hy := (SparseSearch.computable_words (𝔭 := 𝔭)).comp hk
  have hg := (Primrec.list_getD ([] : List ℕ)).to_comp.comp (hy.comp Computable.fst) Computable.snd
  have hf := hc.comp Computable.fst hg
  have hn := Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hy) (Computable.const 1)
  have hm := (computable_minIndex
    (cost := fun a i => cost a ((SparseSearch.words 𝔭 (k a)).getD i [])) hf).comp
    (Computable.id.pair hn)
  have h := (Primrec.list_getD ([] : List ℕ)).to_comp.comp hy hm
  exact h.of_eq fun _ => rfl

end KLGen.StageSyndrome
