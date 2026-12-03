module

public import Klr.MartinLof
public import Klr.ComputableNonrandom
public import Klr.PoolAdviceMeasure

/-!
# Nonrandomness passes from a computable subsequence to the whole sequence

If `e` is computable and strictly increasing and `fun n => W (e n)` fails a
Martin-Löf test, then `W` fails the pulled-back test. Its measure is not
larger, because injective coordinate selection preserves the fair product
measure, and it is effectively open: the generating words are the words whose
samples at the positions `e 0, e 1, …` are generating words of the original
test.
-/

@[expose] public section

namespace KLBase.Selection

open Klr MeasureTheory
open scoped ENNReal

variable {e : ℕ → ℕ}

/-- The number of sample positions `e i` falling below `N`. -/
def sampleLength (e : ℕ → ℕ) (N : ℕ) : ℕ := (List.range N).countP fun i => decide (e i < N)

/-- The bits of a finite word at the positions `e 0, e 1, …` lying inside it. -/
def sample (e : ℕ → ℕ) (τ : List Bool) : List Bool :=
  (List.range (sampleLength e τ.length)).map fun i => τ.getD (e i) false

@[simp] theorem length_sample (τ : List Bool) : (sample e τ).length = sampleLength e τ.length := by
  simp [sample]

theorem countP_range_lt (N k : ℕ) :
    (List.range N).countP (fun i => decide (i < k)) = min N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : N < k <;> simp [h] <;> omega

theorem sampleLength_apply (hmono : StrictMono e) (k : ℕ) : sampleLength e (e k) = k := by
  unfold sampleLength
  have hk : k ≤ e k := hmono.id_le k
  rw [List.countP_congr (q := fun i => decide (i < k)) (by
    intro i _
    simp [hmono.lt_iff_lt]), countP_range_lt, Nat.min_eq_right hk]

theorem lt_of_lt_sampleLength (hmono : StrictMono e) {N j : ℕ} (hj : j < sampleLength e N) :
    e j < N := by
  by_contra hle
  push Not at hle
  have hcount : sampleLength e N ≤ min N j := by
    unfold sampleLength
    rw [← countP_range_lt]
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi ⊢
    by_contra hij
    push Not at hij
    have := hmono.monotone hij
    omega
  omega

theorem sample_inputPrefix (hmono : StrictMono e) (V : Cantor) (k : ℕ) :
    sample e (ScanRule.inputPrefix V (e k)) = ScanRule.inputPrefix (fun n => V (e n)) k := by
  have hlen : sampleLength e (ScanRule.inputPrefix V (e k)).length = k := by
    rw [ScanRule.length_inputPrefix, sampleLength_apply hmono]
  unfold sample
  rw [hlen]
  change _ = (List.range k).map (fun n => V (e n))
  apply List.map_congr_left
  intro i hi
  exact ScanRule.getD_inputPrefix V (hmono (List.mem_range.mp hi))

theorem mem_cylinder_sample (hmono : StrictMono e) {V : Cantor} {τ : List Bool}
    (hV : V ∈ cylinder τ) : (fun n => V (e n)) ∈ cylinder (sample e τ) := by
  intro j hj
  have hj' : j < sampleLength e τ.length := by simpa using hj
  have hej := lt_of_lt_sampleLength hmono hj'
  show V (e j) = (sample e τ).getD j false
  rw [List.getD_eq_getElem _ _ hj]
  simp only [sample, List.getElem_map, List.getElem_range]
  exact (mem_cylinder.mp hV) (e j) hej

theorem computable_range_map {α β : Type*} [Primcodable α] [Primcodable β] {n : α → ℕ}
    {f : α → ℕ → β} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => (List.range (n a)).map (f a)) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × List β) => p.2 ++ [f a p.1]) :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec hn (Computable.const []) hstep).of_eq
  intro a
  induction n a with
  | zero => rfl
  | succ m ih => simp [List.range_succ, ih]

theorem computable_sampleLength (he : Computable e) : Computable (sampleLength e) := by
  have hstep : Computable₂ (fun (N : ℕ) (p : ℕ × ℕ) => p.2 + if e p.1 < N then 1 else 0) := by
    have hc : Computable (fun q : ℕ × (ℕ × ℕ) => decide (e q.2.1 < q.1)) :=
      Primrec.nat_lt.decide.to_comp.comp (he.comp (Computable.fst.comp Computable.snd))
        Computable.fst
    have hi : Computable (fun q : ℕ × (ℕ × ℕ) => if e q.2.1 < q.1 then 1 else 0) :=
      (Computable.cond hc (Computable.const 1) (Computable.const 0)).of_eq
        (fun q => by by_cases h : e q.2.1 < q.1 <;> simp [h])
    exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) hi).to₂
  apply (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq
  intro N
  have key : ∀ m, Nat.rec (motive := fun _ => ℕ) 0
      (fun i acc => acc + if e i < N then 1 else 0) m =
      (List.range m).countP (fun i => decide (e i < N)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.countP_append, ← ih]
      by_cases h : e m < N <;> simp [h]
  exact key N

theorem computable_sample (he : Computable e) : Computable (sample e) := by
  have hf : Computable₂ (fun (τ : List Bool) (i : ℕ) => τ.getD (e i) false) :=
    ((Primrec.list_getD false).to_comp.comp Computable.fst (he.comp Computable.snd)).to₂
  exact computable_range_map ((computable_sampleLength he).comp Computable.list_length) hf

theorem fairCoin_map_comp (hmono : StrictMono e) :
    fairCoin.map (fun V : Cantor => fun n => V (e n)) = fairCoin := by
  unfold fairCoin
  exact Measure.map_infinitePi_infinitePi_of_inj hmono.injective

/-- Nonrandomness of a computable increasing subsequence implies nonrandomness. -/
theorem not_martinLofRandom_of_comp (he : Computable e) (hmono : StrictMono e) {W : Cantor}
    (h : ¬MartinLofRandom (fun n => W (e n))) : ¬MartinLofRandom W := by
  obtain ⟨T, hT⟩ := (not_martinLofRandom_iff _).mp h
  let U : ℕ → Set Cantor := fun n =>
    cylinderUnion (fun τ => programAccepts T.code (n, sample e τ))
  have hU : IsUniformlyEffectivelyOpen U :=
    ⟨fun p => programAccepts T.code (p.1, sample e p.2),
      (programAccepts_re T.code).comp
        (Computable.fst.pair ((computable_sample he).comp Computable.snd)), fun n => rfl⟩
  have hmeas : Measurable (fun V : Cantor => fun n => V (e n)) := by fun_prop
  have hsub : ∀ n, U n ⊆ (fun V : Cantor => fun n => V (e n)) ⁻¹' T.level n := by
    rintro n V ⟨τ, hτ, hV⟩
    exact ⟨sample e τ, hτ, mem_cylinder_sample hmono hV⟩
  have hbound : ∀ n, fairCoin (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    calc fairCoin (U n) ≤ fairCoin ((fun V : Cantor => fun n => V (e n)) ⁻¹' T.level n) :=
          measure_mono (hsub n)
      _ = (fairCoin.map (fun V : Cantor => fun n => V (e n))) (T.level n) :=
          (Measure.map_apply hmeas (T.measurableSet_level n)).symm
      _ = fairCoin (T.level n) := by rw [fairCoin_map_comp hmono]
      _ ≤ _ := T.measure_le n
  apply not_martinLofRandom_of_uniform hU hbound
  intro n
  obtain ⟨s, hs, hWs⟩ := hT n
  refine ⟨ScanRule.inputPrefix W (e s.length), ?_, ScanRule.mem_cylinder_inputPrefix W _⟩
  change programAccepts T.code (n, sample e (ScanRule.inputPrefix W (e s.length)))
  rw [sample_inputPrefix hmono,
    (PoolAdvice.inputPrefix_eq_iff_mem_cylinder (fun n => W (e n)) s.length s rfl).mpr hWs]
  exact hs

end KLBase.Selection
