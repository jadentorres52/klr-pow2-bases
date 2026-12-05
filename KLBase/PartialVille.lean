module

public import KLBase.PartialCodes
public import KLBase.QMartinLof

/-!
# Martin-Löf randomness implies KL randomness against partial strategies

A partial scan reaches a history `v` only on the inputs that agree with `v` at the
`|v|` distinct positions it reads, so this event has probability at most `q^-|v|`
(it is empty when the scan rule diverges on a prefix of `v`). The stopping argument of
`KLBase.QMartinLof` then gives Ville's inequality for partial scans, and halting
approximations of the capital give a Martin-Löf test covering the success set of a
partial strategy.

This is a direct sanity check of the definitions of `KLBase.StatementPartial`: it does
not use the totalization theorem.
-/

@[expose] public section

namespace KLBase

open MeasureTheory Klr
open Nat.Partrec (Code)
open scoped ENNReal

variable {q : ℕ}

namespace PartialScanRule

@[simp] theorem transcript_zero (π : PartialScanRule q) (Y : ℕ → Fin q) :
    π.transcript Y 0 = Part.some [] := rfl

theorem transcript_succ (π : PartialScanRule q) (Y : ℕ → Fin q) (n : ℕ) :
    π.transcript Y (n + 1) =
      (π.transcript Y n).bind fun v => (π.query v).map fun i => v ++ [Y i] := rfl

theorem mem_transcript_succ {π : PartialScanRule q} {Y : ℕ → Fin q} {n : ℕ}
    {w : List (Fin q)} :
    w ∈ π.transcript Y (n + 1) ↔ ∃ v ∈ π.transcript Y n, ∃ i ∈ π.query v, v ++ [Y i] = w := by
  rw [transcript_succ, Part.mem_bind_iff]
  simp only [Part.mem_map_iff]

theorem length_of_mem_transcript {π : PartialScanRule q} {Y : ℕ → Fin q} {n : ℕ}
    {v : List (Fin q)} (h : v ∈ π.transcript Y n) : v.length = n := by
  induction n generalizing v with
  | zero =>
    rw [transcript_zero, Part.mem_some_iff] at h
    simp [h]
  | succ n ih =>
    obtain ⟨u, hu, i, -, rfl⟩ := mem_transcript_succ.mp h
    simp [ih hu]

theorem take_mem_transcript {π : PartialScanRule q} {Y : ℕ → Fin q} {n : ℕ}
    {v : List (Fin q)} (h : v ∈ π.transcript Y n) {j : ℕ} (hj : j ≤ n) :
    v.take j ∈ π.transcript Y j := by
  induction n generalizing v with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ n ih =>
    obtain ⟨u, hu, i, -, rfl⟩ := mem_transcript_succ.mp h
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · rw [List.take_append_of_le_length (by rw [length_of_mem_transcript hu]; omega)]
      exact ih hu (by omega)
    · have hjn : j = n + 1 := by omega
      subst hjn
      rw [List.take_of_length_le (by simp [length_of_mem_transcript hu])]
      exact h

/-- A history is reached on `Y` exactly when each of its digits is the digit of `Y` at the
position the scan rule chooses after the preceding digits. -/
theorem mem_transcript_iff (π : PartialScanRule q) (Y : ℕ → Fin q) (v : List (Fin q)) :
    v ∈ π.transcript Y v.length ↔
      ∀ i (hi : i < v.length), ∃ p ∈ π.query (v.take i), Y p = v[i] := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v e ih =>
    have hlen : (v ++ [e]).length = v.length + 1 := by simp
    have hL : v ++ [e] ∈ π.transcript Y (v ++ [e]).length ↔
        ∃ u ∈ π.transcript Y v.length, ∃ i ∈ π.query u, u ++ [Y i] = v ++ [e] := by
      rw [hlen]
      exact mem_transcript_succ
    rw [hL]
    constructor
    · rintro ⟨u, hu, p, hp, hpu⟩
      obtain ⟨huv, he⟩ := List.append_inj hpu (length_of_mem_transcript hu)
      rw [huv] at hu hp
      have he' : Y p = e := by simpa using he
      intro i hi
      rcases Nat.lt_or_ge i v.length with hlt | hge
      · obtain ⟨p', hp', hY⟩ := (ih.mp hu) i hlt
        refine ⟨p', ?_, ?_⟩
        · rwa [List.take_append_of_le_length hlt.le]
        · rw [List.getElem_append_left hlt]
          exact hY
      · obtain rfl : i = v.length := by
          have : i < v.length + 1 := by simpa using hi
          omega
        refine ⟨p, ?_, ?_⟩
        · rwa [List.take_append_of_le_length (le_refl _), List.take_length]
        · simpa using he'
    · intro h
      have h1 : ∀ i (hi : i < v.length), ∃ p ∈ π.query (v.take i), Y p = v[i] := by
        intro i hi
        obtain ⟨p, hp, hY⟩ := h i (by simp only [List.length_append, List.length_singleton]; omega)
        refine ⟨p, by rwa [List.take_append_of_le_length hi.le] at hp, ?_⟩
        rw [List.getElem_append_left hi] at hY
        exact hY
      obtain ⟨p, hp, hY⟩ := h v.length (by simp)
      refine ⟨v, ih.mpr h1, p, ?_, ?_⟩
      · rwa [List.take_append_of_le_length (le_refl _), List.take_length] at hp
      · rw [List.getElem_concat_length rfl] at hY
        rw [hY]

/-- A partial scan reaches a fixed history with probability at most `q^-|v|`. -/
theorem uniformMeasure_reach_le [NeZero q] (π : PartialScanRule q) (v : List (Fin q)) :
    uniformMeasure q {Y | v ∈ π.transcript Y v.length} ≤ ((q : ℝ≥0∞)⁻¹) ^ v.length := by
  classical
  by_cases hdom : ∀ i : Fin v.length, (π.query (v.take i.val)).Dom
  · let p : Fin v.length → ℕ := fun i => (π.query (v.take i.val)).get (hdom i)
    have hne : ∀ i j : Fin v.length, i.val < j.val → p i ≠ p j := by
      intro i j hij
      have hf := π.fresh (v.take j.val) i.val
        (by rw [List.length_take, Nat.min_eq_left j.isLt.le]; exact hij)
      rw [List.take_take, Nat.min_eq_left hij.le] at hf
      exact hf _ (Part.get_mem _) _ (Part.get_mem _)
    have hinj : Function.Injective p := by
      intro i j hij
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (hne i j h hij)
      · exact h
      · exact False.elim (hne j i h hij.symm)
    have hevent : {Y : ℕ → Fin q | v ∈ π.transcript Y v.length} =
        (fun Y : ℕ → Fin q => fun i : Fin v.length => Y (p i)) ⁻¹'
          {fun i : Fin v.length => v[i.val]} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      rw [mem_transcript_iff]
      constructor
      · intro h i
        obtain ⟨p', hp', hY⟩ := h i.val i.isLt
        rw [show p i = p' from Part.get_eq_of_mem hp' _]
        exact hY
      · intro h i hi
        exact ⟨p ⟨i, hi⟩, Part.get_mem _, h ⟨i, hi⟩⟩
    rw [hevent]
    let f : (ℕ → Fin q) → (Fin v.length → Fin q) := fun Y i => Y (p i)
    have hf : Measurable f := by fun_prop
    change uniformMeasure q (f ⁻¹' {fun i : Fin v.length => v[i.val]}) ≤ _
    rw [← Measure.map_apply hf (measurableSet_singleton _)]
    change (Measure.infinitePi (fun _ : ℕ => digitMeasure q)).map f _ ≤ _
    rw [Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi,
      Measure.pi_singleton]
    simp [digitMeasure_singleton]
  · have hempty : {Y : ℕ → Fin q | v ∈ π.transcript Y v.length} = ∅ := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      push Not at hdom
      obtain ⟨i, hi⟩ := hdom
      obtain ⟨p', hp', -⟩ := (mem_transcript_iff π Y v).mp h i.val i.isLt
      exact hi (Part.dom_iff_mem.mpr ⟨p', hp'⟩)
    rw [hempty, measure_empty]
    exact zero_le

/-! ### Ville's inequality for partial scans -/

/-- Inputs on which the capital ever strictly exceeds `a` along the partial scan. -/
def exceeds (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ) : Set (ℕ → Fin q) :=
  {Y | ∃ n, ∃ v ∈ π.transcript Y n, a < d.value v}

/-- The finite transcript subtree stopped as soon as capital exceeds `a`. -/
noncomputable def finiteHit (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ) :
    List (Fin q) → ℕ → Set (ℕ → Fin q)
  | v, 0 => if a < d.value v then {Y | v ∈ π.transcript Y v.length} else ∅
  | v, n + 1 => if a < d.value v then {Y | v ∈ π.transcript Y v.length}
      else ⋃ e : Fin q, finiteHit d π a (v ++ [e]) n

theorem finiteHit_bound [NeZero q] (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ)
    (v : List (Fin q)) (n : ℕ) :
    ENNReal.ofReal a * uniformMeasure q (finiteHit d π a v n) ≤
      ENNReal.ofReal (d.value v) * ((q : ℝ≥0∞)⁻¹) ^ v.length := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · simp only [finiteHit, ite_eq_left h]
      gcongr
      exact π.uniformMeasure_reach_le v
    · simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp only [finiteHit, ite_eq_left h]
      gcongr
      exact π.uniformMeasure_reach_le v
    · rw [finiteHit, ite_eq_right h]
      calc ENNReal.ofReal a * uniformMeasure q (⋃ e : Fin q, finiteHit d π a (v ++ [e]) n)
          ≤ ENNReal.ofReal a * ∑ e : Fin q, uniformMeasure q (finiteHit d π a (v ++ [e]) n) := by
            gcongr
            exact measure_iUnion_fintype_le _ _
        _ = ∑ e : Fin q, ENNReal.ofReal a * uniformMeasure q (finiteHit d π a (v ++ [e]) n) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ e : Fin q, ENNReal.ofReal (d.value (v ++ [e])) *
              ((q : ℝ≥0∞)⁻¹) ^ (v ++ [e]).length :=
            Finset.sum_le_sum fun e _ => ih (v ++ [e])
        _ = _ := by simpa using d.weighted_children v

theorem finiteHit_subset_exceeds (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ)
    (v : List (Fin q)) (n : ℕ) : finiteHit d π a v n ⊆ exceeds d π a := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · intro Y hY
      have hv : v ∈ π.transcript Y v.length := by simpa [finiteHit, h] using hY
      exact ⟨v.length, v, hv, h⟩
    · simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · intro Y hY
      have hv : v ∈ π.transcript Y v.length := by simpa [finiteHit, h] using hY
      exact ⟨v.length, v, hv, h⟩
    · rw [finiteHit, ite_eq_right h]
      exact Set.iUnion_subset fun e => ih _

theorem mem_finiteHit_of_prefix (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ)
    (Y : ℕ → Fin q) (v : List (Fin q)) (n : ℕ) (hv : v ∈ π.transcript Y v.length)
    (h : ∃ k ≤ n, ∃ w ∈ π.transcript Y (v.length + k), a < d.value w) :
    Y ∈ finiteHit d π a v n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨k, hk, w, hw, h⟩ := h
    have hk0 : k = 0 := by omega
    subst hk0
    have hwv : w = v := Part.mem_unique hw hv
    subst hwv
    simpa [finiteHit, h] using hv
  | succ n ih =>
    by_cases ha : a < d.value v
    · simpa [finiteHit, ha] using hv
    · obtain ⟨k, hk, w, hw, h⟩ := h
      have hk0 : k ≠ 0 := by
        rintro rfl
        have hwv : w = v := Part.mem_unique hw hv
        subst hwv
        exact ha h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hb := take_mem_transcript hw (j := v.length + 1) (by omega)
      obtain ⟨u, hu, i, -, hub⟩ := mem_transcript_succ.mp hb
      have huv : u = v := Part.mem_unique hu hv
      rw [huv] at hub
      have hb' : v ++ [Y i] ∈ π.transcript Y (v ++ [Y i]).length := by
        rw [hub, length_of_mem_transcript hb]
        exact hb
      have hmem := ih (v ++ [Y i]) hb'
        ⟨j, by omega, w, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hw, h⟩
      rw [finiteHit, ite_eq_right ha]
      exact Set.mem_iUnion.mpr ⟨Y i, hmem⟩

theorem finiteHit_mono (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ)
    (v : List (Fin q)) : Monotone (finiteHit d π a v) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v <;> simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp [finiteHit, h]
    · rw [finiteHit, ite_eq_right h, finiteHit, ite_eq_right h]
      exact Set.iUnion_mono fun e => ih _

theorem exceeds_eq_iUnion_finiteHit (d : CapitalProcess q) (π : PartialScanRule q) (a : ℝ) :
    exceeds d π a = ⋃ n, finiteHit d π a [] n := by
  ext Y
  constructor
  · rintro ⟨n, w, hw, h⟩
    exact Set.mem_iUnion.mpr ⟨n, mem_finiteHit_of_prefix d π a Y [] n (by simp)
      ⟨n, le_rfl, w, by simpa using hw, h⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact finiteHit_subset_exceeds d π a [] n hn

/-- **Ville's inequality** for partial scans over `Fin q`. -/
theorem measure_exceeds_pow_le [NeZero q] (d : CapitalProcess q) (π : PartialScanRule q)
    (m : ℕ) : uniformMeasure q (exceeds d π ((2 : ℝ) ^ m)) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  rw [exceeds_eq_iUnion_finiteHit, (finiteHit_mono d π ((2 : ℝ) ^ m) []).measure_iUnion]
  apply iSup_le
  intro n
  have h := finiteHit_bound d π ((2 : ℝ) ^ m) [] n
  simp only [d.initial, ENNReal.ofReal_one, List.length_nil, pow_zero, mul_one,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
  have hc : (1 / 2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ m = 1 := by
    rw [← mul_pow, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc
    _ = (1 / 2 : ℝ≥0∞) ^ m *
        ((2 : ℝ≥0∞) ^ m * uniformMeasure q (finiteHit d π ((2 : ℝ) ^ m) [] n)) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) ^ m * 1 := by gcongr
    _ = _ := mul_one _

end PartialScanRule

/-! ### The Martin-Löf test -/

namespace PartialMLTest

open Totalize Klr.RationalComputability

/-- Within `t` steps, the input word `w` determines a run of the scan rule reaching `v`. -/
def reachesWithin (cq : Code) (t : ℕ) (v w : List (Fin q)) : Bool :=
  (List.range v.length).all fun i =>
    ((queryAt cq (v.take i) t).map fun p => decide (w[p]? = v[i]?)).getD false

theorem reachesWithin_eq_true (cq : Code) (t : ℕ) (v w : List (Fin q)) :
    reachesWithin cq t v w = true ↔
      ∀ i < v.length, ∃ p, queryAt cq (v.take i) t = some p ∧ w[p]? = v[i]? := by
  simp only [reachesWithin, List.all_eq_true, List.mem_range]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  cases queryAt cq (v.take i) t with
  | none => simp
  | some p => simp

theorem primrec_two_pow : Primrec (fun n : ℕ => (2 : ℚ) ^ n) := by
  have h := Primrec.nat_iterate (α := ℕ) (β := ℚ) Primrec.id (Primrec.const 1)
    (primrec_rat_mul.comp Primrec.snd (Primrec.const (2 : ℚ))).to₂
  apply h.of_eq
  intro n
  simp [mul_right_iterate_apply]

theorem primrec_reachesWithin (cq : Code) :
    Primrec (fun p : ℕ × (List (Fin q) × List (Fin q)) => reachesWithin cq p.1 p.2.1 p.2.2) := by
  have hq : Primrec (fun a : (ℕ × (List (Fin q) × List (Fin q))) × ℕ =>
      queryAt cq (a.1.2.1.take a.2) a.1.1) :=
    (primrec_queryAt cq).comp
      ((Primrec.list_take.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.fst.comp Primrec.fst))
  have hcmp : Primrec (fun b : ((ℕ × (List (Fin q) × List (Fin q))) × ℕ) × ℕ =>
      decide (b.1.1.2.2[b.2]? = b.1.1.2.1[b.1.2]?)) :=
    Primrec.eq.decide.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))) Primrec.snd)
      (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))) (Primrec.snd.comp Primrec.fst))
  have hbody : Primrec₂ (fun (a : ℕ × (List (Fin q) × List (Fin q))) (i : ℕ) =>
      ((queryAt cq (a.2.1.take i) a.1).map fun p => decide (a.2.2[p]? = a.2.1[i]?)).getD
        false) :=
    (Primrec.option_getD.comp (Primrec.option_map hq hcmp.to₂) (Primrec.const false)).to₂
  exact Primrec.list_all
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))) hbody

/-- The acceptance test of the Martin-Löf test at level `m`: within `t` steps the input
word `w` reaches `v`, and the approximation of the capital at `v` exceeds `2^m + 1`. -/
def accepts (cq cr : Code) (p : (ℕ × List (Fin q)) × (List (Fin q) × ℕ)) : Bool :=
  reachesWithin cq p.2.2 p.2.1 p.1.2 &&
    ((approxRun cr p.2.1 0 p.2.2).map fun x => !decide (x ≤ (2 : ℚ) ^ p.1.1 + 1)).getD false

theorem primrec_accepts (cq cr : Code) : Primrec (accepts (q := q) cq cr) := by
  have hreach : Primrec (fun p : (ℕ × List (Fin q)) × (List (Fin q) × ℕ) =>
      reachesWithin cq p.2.2 p.2.1 p.1.2) :=
    (primrec_reachesWithin cq).comp
      ((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)))
  have happrox : Primrec (fun p : (ℕ × List (Fin q)) × (List (Fin q) × ℕ) =>
      approxRun cr p.2.1 0 p.2.2) :=
    (primrec_approxRun cr).comp
      (((Primrec.fst.comp Primrec.snd).pair (Primrec.const 0)).pair
        (Primrec.snd.comp Primrec.snd))
  have hcmp : Primrec (fun b : ((ℕ × List (Fin q)) × (List (Fin q) × ℕ)) × ℚ =>
      !decide (b.2 ≤ (2 : ℚ) ^ b.1.1.1 + 1)) :=
    Primrec.not.comp (primrec_rat_le.decide.comp Primrec.snd
      (primrec_rat_add.comp (primrec_two_pow.comp (Primrec.fst.comp (Primrec.fst.comp
        Primrec.fst))) (Primrec.const 1)))
  exact Primrec.and.comp hreach
    (Primrec.option_getD.comp (Primrec.option_map happrox hcmp.to₂) (Primrec.const false))

/-- The levels of the Martin-Löf test. -/
def testSet (cq cr : Code) (m : ℕ) : Set (ℕ → Fin q) :=
  {Y | ∃ w, (∃ b : List (Fin q) × ℕ, accepts cq cr ((m, w), b) = true) ∧ Y ∈ cylinder w}

theorem testSet_uniform (cq cr : Code) :
    IsUniformlyEffectivelyOpen (testSet (q := q) cq cr) := by
  have hc : ComputablePred (fun p : (ℕ × List (Fin q)) × (List (Fin q) × ℕ) =>
      accepts cq cr p = true) :=
    ComputablePred.computable_iff.mpr ⟨accepts cq cr, (primrec_accepts cq cr).to_comp, rfl⟩
  exact ⟨fun p => ∃ b, accepts cq cr (p, b) = true, rePred_exists hc.to_re, fun m => rfl⟩

end PartialMLTest

open PartialMLTest Totalize in
/-- **Audit.** Martin-Löf randomness implies KL randomness against partial strategies,
over every nonempty alphabet. -/
theorem MLRandom.partialKLRandom [NeZero q] {Y : ℕ → Fin q} (hY : MLRandom q Y) :
    PartialKLRandom q Y := by
  intro s hs
  obtain ⟨cq, hcq⟩ := exists_query_code s.scan
  obtain ⟨cr, hcr⟩ := exists_approx_code s
  -- the test covers the inputs on which the capital exceeds `2^m`
  have hsub : ∀ m, testSet cq cr m ⊆
      PartialScanRule.exceeds s.capital s.scan ((2 : ℝ) ^ m) := by
    rintro m Z ⟨w, ⟨⟨v, t⟩, hacc⟩, hZ⟩
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨hreach, hval⟩ := hacc
    have hv : v ∈ s.scan.transcript Z v.length := by
      apply (PartialScanRule.mem_transcript_iff _ Z v).mpr
      intro i hi
      obtain ⟨p, hp, hw⟩ := (reachesWithin_eq_true cq t v w).mp hreach i hi
      refine ⟨p, mem_query_of_queryAt hcq hp, ?_⟩
      rw [List.getElem?_eq_getElem hi] at hw
      obtain ⟨hpw, hwp⟩ := List.getElem?_eq_some_iff.mp hw
      rw [hZ p hpw, hwp]
    cases hx : approxRun cr v 0 t with
    | none => simp [hx] at hval
    | some x =>
      simp only [hx, Option.map_some, Option.getD_some, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le] at hval
      have herr := s.approx_le v 0 x (mem_approx_of_approxRun hcr hx)
      simp only [pow_zero] at herr
      have hxv := (abs_le.mp herr).2
      have hcast : (2 : ℝ) ^ m + 1 < (x : ℝ) := by exact_mod_cast hval
      exact ⟨v.length, v, hv, by linarith⟩
  have hbound : ∀ m, uniformMeasure q (testSet cq cr m) ≤ (1 / 2 : ℝ≥0∞) ^ m := fun m =>
    (measure_mono (hsub m)).trans (PartialScanRule.measure_exceeds_pow_le _ _ m)
  obtain ⟨m, hm⟩ := hY (testSet cq cr) (testSet_uniform cq cr) hbound
  apply hm
  -- the capital along `Y` exceeds `2^m + 2` at some reached history `v`
  obtain ⟨n, v, hv, hbig⟩ := hs.2 ((2 : ℝ) ^ m + 2)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [PartialScanRule.transcript_zero, Part.mem_some_iff] at hv
    subst hv
    rw [s.capital.initial] at hbig
    have : (0 : ℝ) < 2 ^ m := by positivity
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨u, hu, i, -, rfl⟩ := PartialScanRule.mem_transcript_succ.mp hv
  -- the capital at `v = u ++ [Y i]` has a halting approximation, since `s` is defined at `u`
  obtain ⟨u', hu', hdef⟩ := hs.1 k
  have huu : u' = u := Part.mem_unique hu' hu
  rw [huu] at hdef
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp (hdef.2 (Y i) 0)
  obtain ⟨t₀, ht₀⟩ := approxRun_complete hcr hx
  have hlen : (u ++ [Y i]).length = k + 1 := by
    rw [List.length_append, List.length_singleton, PartialScanRule.length_of_mem_transcript hu]
  have hvlen : u ++ [Y i] ∈ s.scan.transcript Y (u ++ [Y i]).length := by
    rw [hlen]
    exact hv
  have hreach := (PartialScanRule.mem_transcript_iff _ Y _).mp hvlen
  -- halting times and positions of the queries along `v`
  have hq : ∀ j : Fin (u ++ [Y i]).length, ∃ tp : ℕ × ℕ,
      queryAt cq ((u ++ [Y i]).take j.val) tp.1 = some tp.2 ∧
        Y tp.2 = (u ++ [Y i])[j.val] := by
    intro j
    obtain ⟨p, hp, hYp⟩ := hreach j.val j.isLt
    obtain ⟨t, ht⟩ := queryAt_complete hcq hp
    exact ⟨(t, p), ht, hYp⟩
  choose tp htp using hq
  classical
  let T := max t₀ (Finset.univ.sup fun j => (tp j).1)
  let N := Finset.univ.sup (fun j => (tp j).2) + 1
  let w := (List.range N).map Y
  refine ⟨w, ⟨⟨u ++ [Y i], T⟩, ?_⟩, fun j hj => by simp [w]⟩
  simp only [accepts, Bool.and_eq_true]
  refine ⟨(reachesWithin_eq_true cq T _ w).mpr fun j hj => ?_, ?_⟩
  · let jj : Fin (u ++ [Y i]).length := ⟨j, hj⟩
    refine ⟨(tp jj).2, queryAt_mono
      ((Finset.le_sup (f := fun j => (tp j).1) (Finset.mem_univ jj)).trans
        (le_max_right _ _)) (htp jj).1, ?_⟩
    have hpN : (tp jj).2 < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (tp j).2) (Finset.mem_univ jj))
    rw [List.getElem?_eq_getElem (by simpa [w] using hpN), List.getElem?_eq_getElem hj]
    simp only [w, List.getElem_map, List.getElem_range]
    exact congrArg some (htp jj).2
  · have hT : approxRun cr (u ++ [Y i]) 0 T = some x := approxRun_mono (le_max_left _ _) ht₀
    rw [hT]
    simp only [Option.map_some, Option.getD_some, Bool.not_eq_true', decide_eq_false_iff_not,
      not_le]
    have herr := s.approx_le _ 0 x hx
    simp only [pow_zero] at herr
    have hxv := (abs_le.mp herr).1
    have : (2 : ℝ) ^ m + 1 < (x : ℝ) := by linarith
    exact_mod_cast this

end KLBase
