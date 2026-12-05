module

public import KLGen.QOpen

/-!
# Nonrandomness passes from a computable subsequence to the whole sequence

If `e` is computable and strictly increasing and `fun n => W (e n)` fails a
Martin-Löf test over `Fin r`, then `W` fails the pulled-back test. Its measure
is not larger, because injective coordinate selection preserves the uniform
product measure, and it is effectively open: the generating words are the
words whose samples at the positions `e 0, e 1, …` are generating words of the
original test.
-/

@[expose] public section

namespace KLGen.Selection

open KLBase MeasureTheory
open scoped ENNReal

variable {r : ℕ} [NeZero r] {e : ℕ → ℕ}

/-- The number of sample positions `e i` falling below `N`. -/
def sampleLength (e : ℕ → ℕ) (N : ℕ) : ℕ := (List.range N).countP fun i => decide (e i < N)

/-- The digits of a finite word at the positions `e 0, e 1, …` lying inside it. -/
def sample (e : ℕ → ℕ) (τ : List (Fin r)) : List (Fin r) :=
  (List.range (sampleLength e τ.length)).map fun i => τ.getD (e i) 0

@[simp] theorem length_sample (τ : List (Fin r)) :
    (sample e τ).length = sampleLength e τ.length := by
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

theorem sample_inputPrefix (hmono : StrictMono e) (V : ℕ → Fin r) (k : ℕ) :
    sample e (inputPrefix V (e k)) = inputPrefix (fun n => V (e n)) k := by
  have hlen : sampleLength e (inputPrefix V (e k)).length = k := by
    rw [length_inputPrefix, sampleLength_apply hmono]
  unfold sample
  rw [hlen]
  change _ = (List.range k).map (fun n => V (e n))
  apply List.map_congr_left
  intro i hi
  have hlt : e i < (inputPrefix V (e k)).length := by
    rw [length_inputPrefix]
    exact hmono (List.mem_range.mp hi)
  rw [List.getD_eq_getElem _ _ hlt, getElem_inputPrefix]

theorem mem_cylinder_sample (hmono : StrictMono e) {V : ℕ → Fin r} {τ : List (Fin r)}
    (hV : V ∈ cylinder τ) : (fun n => V (e n)) ∈ cylinder (sample e τ) := by
  intro j hj
  have hj' : j < sampleLength e τ.length := by simpa using hj
  have hej := lt_of_lt_sampleLength hmono hj'
  simp only [sample, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hej]
  exact hV (e j) hej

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

theorem computable_sample (he : Computable e) : Computable (sample (r := r) e) := by
  have hf : Computable₂ (fun (τ : List (Fin r)) (i : ℕ) => τ.getD (e i) 0) :=
    ((Primrec.list_getD 0).to_comp.comp Computable.fst (he.comp Computable.snd)).to₂
  exact computable_range_map ((computable_sampleLength he).comp Computable.list_length) hf

theorem uniformMeasure_map_comp (hmono : StrictMono e) :
    (uniformMeasure r).map (fun V : ℕ → Fin r => fun n => V (e n)) = uniformMeasure r := by
  unfold uniformMeasure
  exact Measure.map_infinitePi_infinitePi_of_inj hmono.injective

/-- Nonrandomness of a computable increasing subsequence implies nonrandomness. -/
theorem not_mlRandom_of_comp (he : Computable e) (hmono : StrictMono e) {W : ℕ → Fin r}
    (h : ¬MLRandom r (fun n => W (e n))) : ¬MLRandom r W := by
  rw [mlRandom_iff_tests] at h ⊢
  push Not at h ⊢
  obtain ⟨T, hT⟩ := h
  let U : ℕ → Set (ℕ → Fin r) := fun n =>
    cylinderUnion (fun τ => Klr.programAccepts T.code (n, sample e τ))
  have hU : IsUniformlyEffectivelyOpen U :=
    ⟨fun p => Klr.programAccepts T.code (p.1, sample e p.2),
      (Klr.programAccepts_re T.code).comp
        (Computable.fst.pair ((computable_sample he).comp Computable.snd)), fun n => rfl⟩
  have hmeas : Measurable (fun V : ℕ → Fin r => fun n => V (e n)) := by fun_prop
  have hsub : ∀ n, U n ⊆ (fun V : ℕ → Fin r => fun n => V (e n)) ⁻¹' T.level n := by
    rintro n V ⟨τ, hτ, hV⟩
    exact ⟨sample e τ, hτ, mem_cylinder_sample hmono hV⟩
  have hbound : ∀ n, uniformMeasure r (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    calc uniformMeasure r (U n)
        ≤ uniformMeasure r ((fun V : ℕ → Fin r => fun n => V (e n)) ⁻¹' T.level n) :=
          measure_mono (hsub n)
      _ = ((uniformMeasure r).map (fun V : ℕ → Fin r => fun n => V (e n))) (T.level n) :=
          (Measure.map_apply hmeas (measurableSet_programOpen T.code n)).symm
      _ = uniformMeasure r (T.level n) := by rw [uniformMeasure_map_comp hmono]
      _ ≤ _ := T.measure_le n
  obtain ⟨T', hT'⟩ := MLTest.exists_of_uniform hU hbound
  refine ⟨T', fun n => ?_⟩
  rw [hT' n]
  obtain ⟨s, hs, hWs⟩ := hT n
  refine ⟨inputPrefix W (e s.length), ?_, mem_cylinder_inputPrefix W _⟩
  change Klr.programAccepts T.code (n, sample e (inputPrefix W (e s.length)))
  rw [sample_inputPrefix hmono,
    (inputPrefix_eq_iff_mem_cylinder (fun n => W (e n)) s.length s rfl).mpr hWs]
  exact hs

end KLGen.Selection
