module

public import KLGen.LM.AffineDescription
public import KLGen.LM.StageCodeSearch

/-!
# Affine-description tests on a residue class of coordinates (base `𝔯`)

The base-`𝔯` counterpart of `KLBase.ResidueDescription`. A finite
truth-table check verifies that an affine AffineCode.event (residue equations modulo
`𝔭`) depends only on coordinates congruent to `ρ` modulo `M`; its pullback
to that class has the same uniform measure. The resulting Martin-Löf tests
use the original binary description strings, without an increase in
description length.
-/

@[expose] public section

namespace KLGen.ResidueDescription

open MeasureTheory AffineCode KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)] {M ρ : ℕ}

/-- The digits of a sequence in the residue class `ρ` modulo `M`. -/
def sel (M ρ : ℕ) (X : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 := fun n => X (M * n + ρ)

/-- Insert a sequence in the residue class `ρ` modulo `M`, with zeroes elsewhere. -/
def fill (M ρ : ℕ) (Y : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 :=
  fun k => if k % M = ρ then Y (k / M) else 0

/-- Retain the residue class `ρ` modulo `M`, with zeroes elsewhere. -/
def mask (M ρ : ℕ) (X : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 :=
  fun k => if k % M = ρ then X k else 0

theorem fill_sel (X : ℕ → Fin 𝔯) : fill M ρ (sel M ρ X) = mask M ρ X := by
  funext k
  simp only [fill, sel, mask]
  split_ifs with hk
  · congr 1
    rw [← hk]
    exact Nat.div_add_mod k M
  · rfl

theorem measurable_sel (M ρ : ℕ) : Measurable (sel (𝔯 := 𝔯) M ρ) := by
  unfold sel
  fun_prop

theorem measurable_fill (M ρ : ℕ) : Measurable (fill (𝔯 := 𝔯) M ρ) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk : k % M = ρ <;> simp only [fill, hk, ite_true, ite_false] <;> fun_prop

/-- Injective coordinate selection preserves the uniform product law. -/
theorem uniformMeasure_map_sel (hρ : ρ < M) :
    (uniformMeasure 𝔯).map (sel M ρ) = uniformMeasure 𝔯 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hρ
  unfold uniformMeasure sel
  exact Measure.map_infinitePi_infinitePi_of_inj (by
    intro i j hij
    change M * i + ρ = M * j + ρ at hij
    exact Nat.eq_of_mul_eq_mul_left hM (by omega))

/-- The finite version of `mask`. -/
def maskWord (M ρ : ℕ) (s : List (Fin 𝔯)) : List (Fin 𝔯) :=
  inputPrefix (mask M ρ (fun k => s.getD k 0)) s.length

/-- Spread a finite word over the residue class, with zeroes elsewhere. -/
def expandWord (M ρ : ℕ) (s : List (Fin 𝔯)) : List (Fin 𝔯) :=
  inputPrefix (fill M ρ (fun k => s.getD k 0)) (M * s.length)

@[simp] theorem length_maskWord (s : List (Fin 𝔯)) : (maskWord M ρ s).length = s.length := by
  simp [maskWord]

@[simp] theorem length_expandWord (s : List (Fin 𝔯)) :
    (expandWord M ρ s).length = M * s.length := by simp [expandWord]

theorem computable_maskWord (M ρ : ℕ) : Computable (maskWord (𝔯 := 𝔯) M ρ) := by
  have hc : PrimrecPred (fun p : List (Fin 𝔯) × ℕ => p.2 % M = ρ) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const M)) (Primrec.const ρ)
  have hg : Primrec (fun p : List (Fin 𝔯) × ℕ =>
      if p.2 % M = ρ then p.1.getD p.2 0 else 0) :=
    Primrec.ite hc ((Primrec.list_getD (0 : Fin 𝔯)).comp Primrec.fst Primrec.snd)
      (Primrec.const 0)
  have h := (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hg.to₂).to_comp
  exact h.of_eq fun s => by
    simp [maskWord, inputPrefix, mask, List.getD_eq_getElem?_getD]

theorem computable_expandWord (M ρ : ℕ) : Computable (expandWord (𝔯 := 𝔯) M ρ) := by
  have hc : PrimrecPred (fun p : List (Fin 𝔯) × ℕ => p.2 % M = ρ) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const M)) (Primrec.const ρ)
  have hg : Primrec (fun p : List (Fin 𝔯) × ℕ =>
      if p.2 % M = ρ then p.1.getD (p.2 / M) 0 else 0) :=
    Primrec.ite hc ((Primrec.list_getD (0 : Fin 𝔯)).comp Primrec.fst
      (Primrec.nat_div.comp Primrec.snd (Primrec.const M))) (Primrec.const 0)
  have h := (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const M) Primrec.list_length))
    hg.to₂).to_comp
  exact h.of_eq fun s => by
    simp [expandWord, inputPrefix, fill, List.getD_eq_getElem?_getD]

private theorem inputPrefix_congr (X Y : ℕ → Fin 𝔯) (n : ℕ)
    (h : ∀ k < n, X k = Y k) : inputPrefix X n = inputPrefix Y n := by
  unfold inputPrefix
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem maskWord_inputPrefix (X : ℕ → Fin 𝔯) (n : ℕ) :
    maskWord M ρ (inputPrefix X n) = inputPrefix (mask M ρ X) n := by
  unfold maskWord
  rw [length_inputPrefix]
  apply inputPrefix_congr
  intro k hk
  simp only [mask]
  split_ifs
  · exact ScanRule.getD_inputPrefix X hk
  · rfl

theorem expandWord_inputPrefix (X : ℕ → Fin 𝔯) (n : ℕ) :
    expandWord M ρ (inputPrefix X n) = inputPrefix (fill M ρ X) (M * n) := by
  unfold expandWord
  rw [length_inputPrefix]
  apply inputPrefix_congr
  intro k hk
  simp only [fill]
  split_ifs
  · have hd : k / M < n := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp at hk
      · exact (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm]; exact hk)
    exact ScanRule.getD_inputPrefix X hd
  · rfl

theorem fill_mem_cylinder_expandWord {X : ℕ → Fin 𝔯} {s : List (Fin 𝔯)}
    (hX : X ∈ KLBase.cylinder s) : fill M ρ X ∈ KLBase.cylinder (expandWord M ρ s) := by
  intro k hk
  have hk' : k < M * s.length := by simpa using hk
  rw [← List.getD_eq_getElem _ 0 hk]
  change fill M ρ X k =
    (inputPrefix (fill M ρ (fun j => s.getD j 0)) (M * s.length)).getD k 0
  rw [ScanRule.getD_inputPrefix _ hk']
  simp only [fill]
  split_ifs
  · have hd : k / M < s.length := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp at hk'
      · exact (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm]; exact hk')
    rw [hX (k / M) hd, List.getD_eq_getElem _ 0 hd]
  · rfl

variable (𝔭) in
/-- A finite exhaustive check that deleting the other residue classes preserves acceptance. -/
def supported (M ρ : ℕ) (c : Data) : Bool :=
  (KLGen.words 𝔯 (AffineCode.width c)).all
    (fun s => decide (AffineCode.accepts 𝔭 c s = AffineCode.accepts 𝔭 c (maskWord M ρ s)))

theorem supported_eq_true (c : Data) :
    supported (𝔯 := 𝔯) 𝔭 M ρ c = true ↔
      ∀ s : List (Fin 𝔯), s.length = AffineCode.width c →
        AffineCode.accepts 𝔭 c s = AffineCode.accepts 𝔭 c (maskWord M ρ s) := by
  simp [supported, List.all_eq_true, KLGen.mem_words_iff]

theorem computable_supported (M ρ : ℕ) : Computable (supported (𝔯 := 𝔯) 𝔭 M ρ) := by
  have ht : Computable (fun p : Data × List (Fin 𝔯) =>
      decide (AffineCode.accepts 𝔭 p.1 p.2 = AffineCode.accepts 𝔭 p.1 (maskWord M ρ p.2))) :=
    Primrec.eq.decide.to_comp.comp (AffineCode.computable_accepts (𝔯 := 𝔯) (𝔭 := 𝔭))
      ((AffineCode.computable_accepts (𝔯 := 𝔯) (𝔭 := 𝔭)).comp Computable.fst
        ((computable_maskWord M ρ).comp Computable.snd))
  exact Klr.SparseSearch.computable_list_all
    ((KLGen.computable_words (r := 𝔯)).comp AffineCode.computable_width) ht.to₂

/-- The finite filter implies the corresponding invariance of the infinite event. -/
theorem event_mask_iff {c : Data} (hs : supported (𝔯 := 𝔯) 𝔭 M ρ c = true) (X : ℕ → Fin 𝔯) :
    X ∈ AffineCode.event 𝔯 𝔭 c ↔ mask M ρ X ∈ AffineCode.event 𝔯 𝔭 c := by
  have h := (supported_eq_true c).mp hs (inputPrefix X (AffineCode.width c))
    (length_inputPrefix X (AffineCode.width c))
  rw [maskWord_inputPrefix] at h
  rw [← AffineCode.accepts_inputPrefix_iff (𝔭 := 𝔭) le_rfl X,
    ← AffineCode.accepts_inputPrefix_iff (𝔭 := 𝔭) le_rfl (mask M ρ X)]
  exact iff_of_eq (congrArg (fun q : Bool => q = true) h)

/-- Event equality suffices for the filter. -/
theorem supported_of_event_eq {c : Data} {B : AffineBlock 𝔯 𝔭}
    (he : AffineCode.event 𝔯 𝔭 c = B.event) (hB : ∀ k ∈ B.support, k % M = ρ) :
    supported (𝔯 := 𝔯) 𝔭 M ρ c = true := by
  apply (supported_eq_true c).mpr
  intro s hs
  let X : ℕ → Fin 𝔯 := fun k => s.getD k 0
  have hp : inputPrefix X (AffineCode.width c) = s := by
    rw [← hs]
    exact StageCodeSearch.inputPrefix_getD s
  rw [← hp, maskWord_inputPrefix]
  apply Bool.eq_iff_iff.mpr
  rw [AffineCode.accepts_inputPrefix_iff (𝔭 := 𝔭) le_rfl X,
    AffineCode.accepts_inputPrefix_iff (𝔭 := 𝔭) le_rfl (mask M ρ X), he]
  apply iff_of_eq
  apply B.dependsOn_event
  intro k hk
  simp [mask, hB k hk]

variable (𝔯 𝔭) in
/-- The event on the residue class obtained by zero filling the other coordinates. -/
def selEvent (M ρ : ℕ) (c : Data) : Set (ℕ → Fin 𝔯) := fill M ρ ⁻¹' AffineCode.event 𝔯 𝔭 c

theorem measurableSet_selEvent (c : Data) : MeasurableSet (selEvent 𝔯 𝔭 M ρ c) :=
  (AffineCode.measurableSet_event c).preimage (measurable_fill M ρ)

theorem event_eq_preimage_selEvent {c : Data} (hs : supported (𝔯 := 𝔯) 𝔭 M ρ c = true) :
    AffineCode.event 𝔯 𝔭 c = sel M ρ ⁻¹' selEvent 𝔯 𝔭 M ρ c := by
  ext X
  change X ∈ AffineCode.event 𝔯 𝔭 c ↔ fill M ρ (sel M ρ X) ∈ AffineCode.event 𝔯 𝔭 c
  rw [fill_sel]
  exact event_mask_iff hs X

/-- Deleting irrelevant coordinates preserves the exact probability. -/
theorem uniformMeasure_selEvent (hρ : ρ < M) {c : Data}
    (hs : supported (𝔯 := 𝔯) 𝔭 M ρ c = true) :
    uniformMeasure 𝔯 (selEvent 𝔯 𝔭 M ρ c) = uniformMeasure 𝔯 (AffineCode.event 𝔯 𝔭 c) := by
  rw [event_eq_preimage_selEvent hs,
    ← Measure.map_apply (measurable_sel M ρ) (measurableSet_selEvent c),
    uniformMeasure_map_sel hρ]

theorem cylinderUnion_expanded_accepts (hM : 0 < M) (c : Data) :
    cylinderUnion (fun s : List (Fin 𝔯) => AffineCode.accepts 𝔭 c (expandWord M ρ s) = true) =
      selEvent 𝔯 𝔭 M ρ c := by
  ext X
  constructor
  · rintro ⟨s, hs, hX⟩
    exact AffineCode.cylinder_subset_event hs (fill_mem_cylinder_expandWord hX)
  · intro hX
    refine ⟨inputPrefix X (AffineCode.width c), ?_, mem_cylinder_inputPrefix _ _⟩
    change AffineCode.accepts 𝔭 c (expandWord M ρ (inputPrefix X (AffineCode.width c))) = true
    rw [expandWord_inputPrefix]
    exact (AffineCode.accepts_inputPrefix_iff (𝔭 := 𝔭)
      (Nat.le_mul_of_pos_left _ hM) (fill M ρ X)).mpr hX

variable (𝔭) in
/-- The finite postprocessing check keeps the original program and rank budget. -/
def check (M ρ : ℕ) (a : ℕ × List Bool × List (Fin 𝔯)) (c : Data) : Bool :=
  supported (𝔯 := 𝔯) 𝔭 M ρ c && AffineDescription.check 𝔭 (a.1, a.2.1, expandWord M ρ a.2.2) c

theorem check_eq_true (a : ℕ × List Bool × List (Fin 𝔯)) (c : Data) :
    check 𝔭 M ρ a c = true ↔ supported (𝔯 := 𝔯) 𝔭 M ρ c = true ∧ AffineCode.valid 𝔭 c = true ∧
      2 * a.2.1.length + a.1 + 1 ≤ AffineCode.rank c ∧ AffineCode.accepts 𝔭 c (expandWord M ρ a.2.2) = true := by
  simp [check, AffineDescription.check_eq_true]

theorem computable_check (M ρ : ℕ) : Computable₂ (check (𝔯 := 𝔯) 𝔭 M ρ) := by
  have ht : Computable (fun a : ℕ × List Bool × List (Fin 𝔯) =>
      (a.1, a.2.1, expandWord M ρ a.2.2)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      ((computable_expandWord M ρ).comp (Computable.snd.comp Computable.snd)))
  exact Primrec.and.to_comp.comp ((computable_supported (𝔭 := 𝔭) M ρ).comp Computable.snd)
    ((AffineDescription.computable_check (𝔯 := 𝔯) (𝔭 := 𝔭)).comp (ht.comp Computable.fst)
      Computable.snd)

variable (𝔯 𝔭) in
/-- The cylinder enumeration for the test on the residue class. -/
def W (M ρ : ℕ) (a : ℕ × List Bool × List (Fin 𝔯)) : Prop :=
  ∃ c : Data, c ∈ AffineDescription.run a.2.1 ∧ supported (𝔯 := 𝔯) 𝔭 M ρ c = true ∧
    AffineCode.valid 𝔭 c = true ∧ 2 * a.2.1.length + a.1 + 1 ≤ AffineCode.rank c ∧
    AffineCode.accepts 𝔭 c (expandWord M ρ a.2.2) = true

theorem rePred_W (M ρ : ℕ) : REPred (W 𝔯 𝔭 M ρ) := by
  let accept (a : ℕ × List Bool × List (Fin 𝔯)) : Part Unit :=
    (AffineDescription.run a.2.1).bind fun c =>
      if check 𝔭 M ρ a c then Part.some () else Part.none
  have hp : Computable (fun a : ℕ × List Bool × List (Fin 𝔯) => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hfilter : Partrec (fun p : (ℕ × List Bool × List (Fin 𝔯)) × Data =>
      if check 𝔭 M ρ p.1 p.2 then Part.some () else Part.none) := by
    have ht : Partrec (fun _ : (ℕ × List Bool × List (Fin 𝔯)) × Data => Part.some ()) :=
      (Computable.const ()).partrec
    have hf : Partrec (fun _ : (ℕ × List Bool × List (Fin 𝔯)) × Data =>
        (Part.none : Part Unit)) := Partrec.none
    have hc := Partrec.cond (c := fun p : (ℕ × List Bool × List (Fin 𝔯)) × Data =>
      check 𝔭 M ρ p.1 p.2) (computable_check (𝔯 := 𝔯) (𝔭 := 𝔭) M ρ) ht hf
    exact hc.of_eq fun p => by cases check 𝔭 M ρ p.1 p.2 <;> rfl
  have he : Partrec accept := (AffineDescription.partrec_run.comp hp).bind
    (g := fun a c => if check 𝔭 M ρ a c then Part.some () else Part.none) hfilter.to₂
  apply he.dom_re.of_eq
  intro a
  simp only [accept, Part.dom_iff_mem, Part.mem_bind_iff]
  constructor
  · rintro ⟨u, c, hc, hu⟩
    have hcheck : check 𝔭 M ρ a c = true := by
      cases hh : check 𝔭 M ρ a c <;> simp [hh] at hu ⊢
    exact ⟨c, hc, (check_eq_true a c).mp hcheck⟩
  · rintro ⟨c, hc, hs, hv, hr, ha⟩
    refine ⟨(), c, hc, ?_⟩
    simp [(check_eq_true a c).mpr ⟨hs, hv, hr, ha⟩]

theorem cylinderUnion_W_eq (hM : 0 < M) {n : ℕ} {p : List Bool} {c : Data}
    (hc : c ∈ AffineDescription.run p) (hs : supported (𝔯 := 𝔯) 𝔭 M ρ c = true)
    (hv : AffineCode.valid 𝔭 c = true) (hr : 2 * p.length + n + 1 ≤ AffineCode.rank c) :
    cylinderUnion (fun s => W 𝔯 𝔭 M ρ (n, p, s)) = selEvent 𝔯 𝔭 M ρ c := by
  rw [← cylinderUnion_expanded_accepts hM c]
  congr 1
  funext s
  apply propext
  constructor
  · rintro ⟨d, hd, _, _, _, ha⟩
    have hdc : d = c := Part.mem_unique hd hc
    simpa only [hdc] using ha
  · intro ha
    exact ⟨c, hc, hs, hv, hr, ha⟩

/-- Each original program retains precisely its original description-measure budget. -/
theorem per_program_bound (hρ : ρ < M) (n : ℕ) (p : List Bool) :
    uniformMeasure 𝔯 (cylinderUnion (fun s => W 𝔯 𝔭 M ρ (n, p, s))) ≤
      (1 / 2 : ℝ≥0∞) ^ (2 * p.length + n + 1) := by
  classical
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hρ
  by_cases h : ∃ c : Data, c ∈ AffineDescription.run p ∧ supported (𝔯 := 𝔯) 𝔭 M ρ c = true ∧
      AffineCode.valid 𝔭 c = true ∧ 2 * p.length + n + 1 ≤ AffineCode.rank c
  · obtain ⟨c, hc, hs, hv, hrk⟩ := h
    rw [cylinderUnion_W_eq hM hc hs hv hrk, uniformMeasure_selEvent hρ hs]
    exact AffineDescription.uniformMeasure_event_le hv hrk
  · have hempty : cylinderUnion (fun s => W 𝔯 𝔭 M ρ (n, p, s)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨s, ⟨c, hc, hs, hv, hrk, _⟩, _⟩
      exact h ⟨c, hc, hs, hv, hrk⟩
    rw [hempty, measure_empty]
    positivity

theorem not_mlRandom_sel_of_descriptions (hρ : ρ < M) (X : ℕ → Fin 𝔯)
    (hX : ∀ n, ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
      supported (𝔯 := 𝔯) 𝔭 M ρ c = true ∧ AffineCode.valid 𝔭 c = true ∧
      2 * p.length + n + 1 ≤ AffineCode.rank c ∧ X ∈ AffineCode.event 𝔯 𝔭 c) :
    ¬MLRandom 𝔯 (sel M ρ X) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hρ
  apply not_mlRandom_of_descriptions (rePred_W (𝔯 := 𝔯) (𝔭 := 𝔭) M ρ) (per_program_bound hρ)
  intro n
  obtain ⟨p, c, hc, hs, hv, hrk, hmem⟩ := hX n
  refine ⟨p, ?_⟩
  rw [cylinderUnion_W_eq hM hc hs hv hrk]
  change fill M ρ (sel M ρ X) ∈ AffineCode.event 𝔯 𝔭 c
  rw [fill_sel]
  exact (event_mask_iff hs X).mp hmem

/-- Infinitely many stages confined to the residue class, each with an exact
short affine description, make that residue class fail a Martin-Löf test. -/
theorem not_mlRandom_sel_of_blocks (hρ : ρ < M) (B : ℕ → AffineBlock 𝔯 𝔭)
    (stage : ℕ → ℕ) (hstage : ∀ n, n ≤ stage n)
    (hconf : ∀ n, ∀ k ∈ (B (stage n)).support, k % M = ρ)
    (hprogram : ∀ j, ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
      AffineCode.valid 𝔭 c = true ∧ 2 * p.length + j + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B j).event)
    (X : ℕ → Fin 𝔯) (hX : ∀ j, X ∈ (B j).event) :
    ¬MLRandom 𝔯 (sel M ρ X) := by
  apply not_mlRandom_sel_of_descriptions (𝔭 := 𝔭) hρ X
  intro n
  obtain ⟨p, c, hc, hv, hrk, he⟩ := hprogram (stage n)
  refine ⟨p, c, hc, supported_of_event_eq he (hconf n), hv, ?_, ?_⟩
  · have := hstage n
    omega
  · rw [he]
    exact hX _

end KLGen.ResidueDescription
