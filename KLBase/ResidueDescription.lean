module

public import Klr.AffineDescription
public import Klr.StageCodeSearch
public import Klr.ParityDescription

/-!
# Affine-description tests on a residue class of coordinates

This generalizes `Klr.ParityDescription` from the two parity classes to the
residue class `r` modulo `M`. A finite truth-table check verifies that an
affine event depends only on coordinates congruent to `r` modulo `M`; its
pullback to that class has the same fair-coin measure. The resulting
Martin-Löf tests use the original description strings, without a compiler
or an increase in description length.
-/

@[expose] public section

namespace KLBase.ResidueDescription

open Klr MeasureTheory AffineCode SparseSearch
open scoped ENNReal

variable {M r : ℕ}

/-- The coordinates of a binary sequence congruent to `r` modulo `M`. -/
def sel (M r : ℕ) (X : Cantor) : Cantor := fun n => X (M * n + r)

/-- Insert a sequence in the residue class `r` modulo `M`, with zeroes elsewhere. -/
def fill (M r : ℕ) (Y : Cantor) : Cantor :=
  fun k => if k % M = r then Y (k / M) else false

/-- Retain the residue class `r` modulo `M`, with zeroes elsewhere. -/
def mask (M r : ℕ) (X : Cantor) : Cantor :=
  fun k => if k % M = r then X k else false

theorem fill_sel (X : Cantor) : fill M r (sel M r X) = mask M r X := by
  funext k
  simp only [fill, sel, mask]
  split_ifs with hk
  · congr 1
    rw [← hk]
    exact Nat.div_add_mod k M
  · rfl

theorem sel_fill (hr : r < M) (X : Cantor) : sel M r (fill M r X) = X := by
  funext n
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  have hm : (M * n + r) % M = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hd : (M * n + r) / M = n := by
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr, Nat.add_zero]
  simp [sel, fill, hm, hd]

theorem measurable_sel (M r : ℕ) : Measurable (sel M r) := by
  unfold sel
  fun_prop

theorem measurable_fill (M r : ℕ) : Measurable (fill M r) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k % M = r <;> simp only [fill, hk, ite_true, ite_false] <;> fun_prop

/-- Injective coordinate selection preserves the fair product law. -/
theorem fairCoin_map_sel (hr : r < M) : fairCoin.map (sel M r) = fairCoin := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  unfold fairCoin sel
  exact Measure.map_infinitePi_infinitePi_of_inj (by
    intro i j hij
    change M * i + r = M * j + r at hij
    exact Nat.eq_of_mul_eq_mul_left hM (by omega))

/-- The finite version of `mask`. -/
def maskWord (M r : ℕ) (s : List Bool) : List Bool :=
  ScanRule.inputPrefix (mask M r (fun k => s.getD k false)) s.length

/-- Spread a finite word over the residue class, with zeroes elsewhere. -/
def expandWord (M r : ℕ) (s : List Bool) : List Bool :=
  ScanRule.inputPrefix (fill M r (fun k => s.getD k false)) (M * s.length)

@[simp] theorem length_maskWord (s : List Bool) : (maskWord M r s).length = s.length := by
  simp [maskWord]

@[simp] theorem length_expandWord (s : List Bool) :
    (expandWord M r s).length = M * s.length := by simp [expandWord]

theorem computable_maskWord (M r : ℕ) : Computable (maskWord M r) := by
  have hc : PrimrecPred (fun p : List Bool × ℕ => p.2 % M = r) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const M)) (Primrec.const r)
  have hg : Primrec (fun p : List Bool × ℕ =>
      if p.2 % M = r then p.1.getD p.2 false else false) :=
    Primrec.ite hc ((Primrec.list_getD false).comp Primrec.fst Primrec.snd) (Primrec.const false)
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hg.to₂).to_comp

theorem computable_expandWord (M r : ℕ) : Computable (expandWord M r) := by
  have hc : PrimrecPred (fun p : List Bool × ℕ => p.2 % M = r) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const M)) (Primrec.const r)
  have hg : Primrec (fun p : List Bool × ℕ =>
      if p.2 % M = r then p.1.getD (p.2 / M) false else false) :=
    Primrec.ite hc ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_div.comp Primrec.snd (Primrec.const M))) (Primrec.const false)
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const M) Primrec.list_length))
    hg.to₂).to_comp

private theorem inputPrefix_congr (X Y : Cantor) (n : ℕ)
    (h : ∀ k < n, X k = Y k) : ScanRule.inputPrefix X n = ScanRule.inputPrefix Y n := by
  unfold ScanRule.inputPrefix
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem maskWord_inputPrefix (X : Cantor) (n : ℕ) :
    maskWord M r (ScanRule.inputPrefix X n) = ScanRule.inputPrefix (mask M r X) n := by
  unfold maskWord
  rw [ScanRule.length_inputPrefix]
  apply inputPrefix_congr
  intro k hk
  simp only [mask]
  split_ifs
  · exact ScanRule.getD_inputPrefix X hk
  · rfl

theorem expandWord_inputPrefix (X : Cantor) (n : ℕ) :
    expandWord M r (ScanRule.inputPrefix X n) = ScanRule.inputPrefix (fill M r X) (M * n) := by
  unfold expandWord
  rw [ScanRule.length_inputPrefix]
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

theorem fill_mem_cylinder_expandWord {X : Cantor} {s : List Bool}
    (hX : X ∈ cylinder s) : fill M r X ∈ cylinder (expandWord M r s) := by
  intro k hk
  have hk' : k < M * s.length := by simpa using hk
  change fill M r X k =
    (ScanRule.inputPrefix (fill M r (fun j => s.getD j false)) (M * s.length)).getD k false
  rw [ScanRule.getD_inputPrefix _ hk']
  simp only [fill]
  split_ifs
  · have hd : k / M < s.length := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp at hk'
      · exact (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm]; exact hk')
    exact (mem_cylinder.mp hX) (k / M) hd
  · rfl

/-- A finite exhaustive check that deleting the other residue classes preserves acceptance. -/
def supported (M r : ℕ) (c : Data) : Bool :=
  (words (width c)).all (fun s => decide (accepts c s = accepts c (maskWord M r s)))

theorem supported_eq_true (c : Data) :
    supported M r c = true ↔
      ∀ s : List Bool, s.length = width c → accepts c s = accepts c (maskWord M r s) := by
  simp [supported, List.all_eq_true, mem_words_iff]

theorem computable_supported (M r : ℕ) : Computable (supported M r) := by
  have ht : Computable (fun p : Data × List Bool =>
      decide (accepts p.1 p.2 = accepts p.1 (maskWord M r p.2))) :=
    Primrec.eq.decide.to_comp.comp computable_accepts
      (computable_accepts.comp Computable.fst ((computable_maskWord M r).comp Computable.snd))
  exact computable_list_all (computable_words.comp computable_width) ht.to₂

/-- The finite filter implies the corresponding invariance of the infinite event. -/
theorem event_mask_iff {c : Data} (hs : supported M r c = true) (X : Cantor) :
    X ∈ event c ↔ mask M r X ∈ event c := by
  have h := (supported_eq_true c).mp hs (ScanRule.inputPrefix X (width c))
    (ScanRule.length_inputPrefix X (width c))
  rw [maskWord_inputPrefix] at h
  rw [← StageFiniteProbability.accepts_code_inputPrefix c (width c) le_rfl X,
    ← StageFiniteProbability.accepts_code_inputPrefix c (width c) le_rfl (mask M r X)]
  exact iff_of_eq (congrArg (fun q : Bool => q = true) h)

/-- Event equality suffices for the filter. -/
theorem supported_of_event_eq {c : Data} {B : AffineBlock}
    (he : event c = B.event) (hB : ∀ k ∈ B.support, k % M = r) :
    supported M r c = true := by
  apply (supported_eq_true c).mpr
  intro s hs
  let X : Cantor := fun k => s.getD k false
  have hp : ScanRule.inputPrefix X (width c) = s := by
    rw [← hs]
    exact StageCodeSearch.inputPrefix_getD s
  rw [← hp, maskWord_inputPrefix]
  apply Bool.eq_iff_iff.mpr
  rw [StageFiniteProbability.accepts_code_inputPrefix c (width c) le_rfl X,
    StageFiniteProbability.accepts_code_inputPrefix c (width c) le_rfl (mask M r X), he]
  apply iff_of_eq
  apply B.dependsOn_event
  intro k hk
  simp [mask, hB k hk]

/-- The event on the residue class obtained by zero filling the other coordinates. -/
def selEvent (M r : ℕ) (c : Data) : Set Cantor := fill M r ⁻¹' event c

theorem measurableSet_selEvent (c : Data) : MeasurableSet (selEvent M r c) :=
  (measurableSet_event c).preimage (measurable_fill M r)

theorem event_eq_preimage_selEvent {c : Data} (hs : supported M r c = true) :
    event c = sel M r ⁻¹' selEvent M r c := by
  ext X
  change X ∈ event c ↔ fill M r (sel M r X) ∈ event c
  rw [fill_sel]
  exact event_mask_iff hs X

/-- Deleting irrelevant coordinates preserves the exact probability. -/
theorem fairCoin_selEvent (hr : r < M) {c : Data} (hs : supported M r c = true) :
    fairCoin (selEvent M r c) = fairCoin (event c) := by
  rw [event_eq_preimage_selEvent hs,
    ← Measure.map_apply (measurable_sel M r) (measurableSet_selEvent c), fairCoin_map_sel hr]

theorem cylinderUnion_expanded_accepts (hM : 0 < M) (c : Data) :
    cylinderUnion (fun s => accepts c (expandWord M r s) = true) = selEvent M r c := by
  ext X
  constructor
  · rintro ⟨s, hs, hX⟩
    exact cylinder_subset_event hs (fill_mem_cylinder_expandWord hX)
  · intro hX
    refine ⟨ScanRule.inputPrefix X (width c), ?_, ScanRule.mem_cylinder_inputPrefix _ _⟩
    change accepts c (expandWord M r (ScanRule.inputPrefix X (width c))) = true
    rw [expandWord_inputPrefix]
    exact (StageFiniteProbability.accepts_code_inputPrefix c (M * width c)
      (Nat.le_mul_of_pos_left _ hM) (fill M r X)).mpr hX

/-- The finite postprocessing check keeps the original program and rank budget. -/
def check (M r : ℕ) (a : ℕ × List Bool × List Bool) (c : Data) : Bool :=
  supported M r c && AffineDescription.check (a.1, a.2.1, expandWord M r a.2.2) c

theorem check_eq_true (a : ℕ × List Bool × List Bool) (c : Data) :
    check M r a c = true ↔ supported M r c = true ∧ valid c = true ∧
      2 * a.2.1.length + a.1 + 1 ≤ rank c ∧ accepts c (expandWord M r a.2.2) = true := by
  simp [check, AffineDescription.check_eq_true]

theorem computable_check (M r : ℕ) : Computable₂ (check M r) := by
  have ht : Computable (fun a : ℕ × List Bool × List Bool =>
      (a.1, a.2.1, expandWord M r a.2.2)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      ((computable_expandWord M r).comp (Computable.snd.comp Computable.snd)))
  exact Primrec.and.to_comp.comp ((computable_supported M r).comp Computable.snd)
    (AffineDescription.computable_check.comp (ht.comp Computable.fst) Computable.snd)

/-- The cylinder enumeration for the test on the residue class. -/
def W (M r : ℕ) (a : ℕ × List Bool × List Bool) : Prop :=
  ∃ c : Data, c ∈ AffineDescription.run a.2.1 ∧ supported M r c = true ∧ valid c = true ∧
    2 * a.2.1.length + a.1 + 1 ≤ rank c ∧ accepts c (expandWord M r a.2.2) = true

theorem rePred_W (M r : ℕ) : REPred (W M r) := by
  let accept (a : ℕ × List Bool × List Bool) : Part Unit :=
    (AffineDescription.run a.2.1).bind fun c =>
      if check M r a c then Part.some () else Part.none
  have hp : Computable (fun a : ℕ × List Bool × List Bool => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hfilter : Partrec (fun p : (ℕ × List Bool × List Bool) × Data =>
      if check M r p.1 p.2 then Part.some () else Part.none) := by
    have ht : Partrec (fun _ : (ℕ × List Bool × List Bool) × Data => Part.some ()) :=
      (Computable.const ()).partrec
    have hf : Partrec (fun _ : (ℕ × List Bool × List Bool) × Data =>
        (Part.none : Part Unit)) := Partrec.none
    have hc := Partrec.cond (c := fun p : (ℕ × List Bool × List Bool) × Data =>
      check M r p.1 p.2) (computable_check M r) ht hf
    exact hc.of_eq fun p => by cases check M r p.1 p.2 <;> rfl
  have he : Partrec accept := (AffineDescription.partrec_run.comp hp).bind
    (g := fun a c => if check M r a c then Part.some () else Part.none) hfilter.to₂
  apply he.dom_re.of_eq
  intro a
  simp only [accept, Part.dom_iff_mem, Part.mem_bind_iff]
  constructor
  · rintro ⟨u, c, hc, hu⟩
    have hcheck : check M r a c = true := by
      cases hh : check M r a c <;> simp [hh] at hu ⊢
    exact ⟨c, hc, (check_eq_true a c).mp hcheck⟩
  · rintro ⟨c, hc, hs, hv, hr, ha⟩
    refine ⟨(), c, hc, ?_⟩
    simp [(check_eq_true a c).mpr ⟨hs, hv, hr, ha⟩]

theorem cylinderUnion_W_eq (hM : 0 < M) {n : ℕ} {p : List Bool} {c : Data}
    (hc : c ∈ AffineDescription.run p) (hs : supported M r c = true) (hv : valid c = true)
    (hr : 2 * p.length + n + 1 ≤ rank c) :
    cylinderUnion (fun s => W M r (n, p, s)) = selEvent M r c := by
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
theorem per_program_bound (hr : r < M) (n : ℕ) (p : List Bool) :
    fairCoin (cylinderUnion (fun s => W M r (n, p, s))) ≤
      (1 / 2 : ℝ≥0∞) ^ (2 * p.length + n + 1) := by
  classical
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  by_cases h : ∃ c : Data, c ∈ AffineDescription.run p ∧ supported M r c = true ∧
      valid c = true ∧ 2 * p.length + n + 1 ≤ rank c
  · obtain ⟨c, hc, hs, hv, hrk⟩ := h
    rw [cylinderUnion_W_eq hM hc hs hv hrk, fairCoin_selEvent hr hs, fairCoin_event c hv]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hrk
  · have hempty : cylinderUnion (fun s => W M r (n, p, s)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨s, ⟨c, hc, hs, hv, hrk, _⟩, _⟩
      exact h ⟨c, hc, hs, hv, hrk⟩
    rw [hempty, measure_empty]
    positivity

theorem not_martinLofRandom_sel_of_descriptions (hr : r < M) (X : Cantor)
    (hX : ∀ n, ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
      supported M r c = true ∧ valid c = true ∧
      2 * p.length + n + 1 ≤ rank c ∧ X ∈ event c) :
    ¬MartinLofRandom (sel M r X) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  apply not_martinLofRandom_of_descriptions (rePred_W M r) (per_program_bound hr)
  intro n
  obtain ⟨p, c, hc, hs, hv, hrk, hmem⟩ := hX n
  refine ⟨p, ?_⟩
  rw [cylinderUnion_W_eq hM hc hs hv hrk]
  change fill M r (sel M r X) ∈ event c
  rw [fill_sel]
  exact (event_mask_iff hs X).mp hmem

/-- Infinitely many stages confined to the residue class, each with an exact
short affine description, make that residue class fail a Martin-Löf test. -/
theorem not_martinLofRandom_sel_of_blocks (hr : r < M) (B : ℕ → AffineBlock)
    (stage : ℕ → ℕ) (hstage : ∀ n, n ≤ stage n)
    (hconf : ∀ n, ∀ k ∈ (B (stage n)).support, k % M = r)
    (hprogram : ∀ j, ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
      valid c = true ∧ 2 * p.length + j + 1 ≤ rank c ∧ event c = (B j).event)
    (X : Cantor) (hX : ∀ j, X ∈ (B j).event) :
    ¬MartinLofRandom (sel M r X) := by
  apply not_martinLofRandom_sel_of_descriptions hr X
  intro n
  obtain ⟨p, c, hc, hv, hrk, he⟩ := hprogram (stage n)
  refine ⟨p, c, hc, supported_of_event_eq he (hconf n), hv, ?_, ?_⟩
  · have := hstage n
    omega
  · rw [he]
    exact hX _

end KLBase.ResidueDescription
