module

public import KLBase.QAry
public import KLBase.MLBridge
public import Klr.EffectiveSearch
public import Klr.EffectiveScan
public import Klr.ComputableRational
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Martin-Löf randomness implies KL randomness over every finite alphabet

This ports the binary argument of `Klr.MLImpliesKL` to the alphabet `Fin q`.
The digits read along a fixed finite transcript are queried at fixed distinct
positions, so the transcript has probability `q^-n`; fairness then gives the
maximal inequality (Ville's inequality) for adaptive strategies, and a
computable approximation of the capital gives a Martin-Löf test covering the
success set of any strategy.
-/

@[expose] public section

namespace KLBase

open Klr MeasureTheory
open scoped ENNReal

variable {q : ℕ}

theorem digitMeasure_singleton (d : Fin q) : digitMeasure q {d} = (q : ℝ≥0∞)⁻¹ := by
  simp [digitMeasure, Measure.count_singleton]

namespace ScanRule

theorem query_take_ne (π : ScanRule q) (v : List (Fin q)) {m n : ℕ}
    (hmn : m < n) (hn : n ≤ v.length) : π.query (v.take m) ≠ π.query (v.take n) := by
  have hlen : (v.take n).length = n := by simp [List.length_take, hn]
  have h := π.fresh (v.take n) m (by rw [hlen]; exact hmn)
  simpa [List.take_take, Nat.min_eq_left hmn.le] using h

theorem query_take_injective (π : ScanRule q) (v : List (Fin q)) :
    Function.Injective (fun i : Fin v.length => π.query (v.take i.val)) := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact False.elim (π.query_take_ne v hij j.isLt.le h)
  · exact hij
  · exact False.elim (π.query_take_ne v hij i.isLt.le h.symm)

theorem getElem_transcript (π : ScanRule q) (Y : ℕ → Fin q) {n i : ℕ} (hi : i < n) :
    (π.transcript Y n)[i]'(by simpa using hi) = Y (π.query (π.transcript Y i)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · simp only [transcript_succ]
      rw [List.getElem_append_left (by simpa using hlt)]
      exact ih hlt
    · simp only [transcript_succ]
      rw [List.getElem_append_right (by simp)]
      simp

theorem transcript_eq_take_of_agrees (π : ScanRule q) (Y : ℕ → Fin q) (v : List (Fin q))
    (hY : ∀ i (hi : i < v.length), Y (π.query (v.take i)) = v[i]) {n : ℕ}
    (hn : n ≤ v.length) : π.transcript Y n = v.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < v.length := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    rw [transcript_succ, ih (Nat.le_of_succ_le hn), hY n hlt]
    exact List.take_concat_get' v n hlt

theorem transcript_eq_iff (π : ScanRule q) (Y : ℕ → Fin q) (v : List (Fin q)) :
    π.transcript Y v.length = v ↔ ∀ i (hi : i < v.length), Y (π.query (v.take i)) = v[i] := by
  constructor
  · intro h i hi
    have ht : π.transcript Y i = v.take i := by rw [← h, π.transcript_take Y hi.le]
    rw [← ht, ← π.getElem_transcript Y (n := v.length) hi]
    exact List.getElem_of_eq h _
  · intro h
    simpa using π.transcript_eq_take_of_agrees Y v h le_rfl

theorem transcript_event_eq_preimage (π : ScanRule q) (v : List (Fin q)) :
    {Y : ℕ → Fin q | π.transcript Y v.length = v} =
      (fun Y : ℕ → Fin q => fun i : Fin v.length => Y (π.query (v.take i.val))) ⁻¹'
        {fun i : Fin v.length => v[i.val]} := by
  ext Y
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  rw [transcript_eq_iff]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem measurableSet_transcript (π : ScanRule q) (v : List (Fin q)) :
    MeasurableSet {Y : ℕ → Fin q | π.transcript Y v.length = v} := by
  rw [transcript_event_eq_preimage]
  exact (by fun_prop : Measurable (fun Y : ℕ → Fin q => fun i : Fin v.length =>
    Y (π.query (v.take i.val)))) (measurableSet_singleton _)

/-- A finite transcript has the probability of a word of the same length. -/
theorem uniformMeasure_transcript [NeZero q] (π : ScanRule q) (v : List (Fin q)) :
    uniformMeasure q {Y | π.transcript Y v.length = v} = ((q : ℝ≥0∞)⁻¹) ^ v.length := by
  rw [transcript_event_eq_preimage]
  let f : (ℕ → Fin q) → (Fin v.length → Fin q) := fun Y i => Y (π.query (v.take i.val))
  have hf : Measurable f := by fun_prop
  change uniformMeasure q (f ⁻¹' {fun i : Fin v.length => v[i.val]}) = _
  rw [← Measure.map_apply hf (measurableSet_singleton _)]
  change (Measure.infinitePi (fun _ : ℕ => digitMeasure q)).map f _ = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (π.query_take_injective v),
    Measure.infinitePi_eq_pi, Measure.pi_singleton]
  simp [digitMeasure_singleton]

end ScanRule

/-! ### The maximal inequality -/

namespace CapitalProcess

/-- Inputs on which the capital ever strictly exceeds a threshold. -/
def exceeds (d : CapitalProcess q) (π : ScanRule q) (a : ℝ) : Set (ℕ → Fin q) :=
  {Y | ∃ n, a < d.value (π.transcript Y n)}

/-- The finite transcript subtree stopped as soon as capital exceeds `a`. -/
noncomputable def finiteHit (d : CapitalProcess q) (π : ScanRule q) (a : ℝ) :
    List (Fin q) → ℕ → Set (ℕ → Fin q)
  | v, 0 => if a < d.value v then {Y | π.transcript Y v.length = v} else ∅
  | v, n + 1 => if a < d.value v then {Y | π.transcript Y v.length = v}
      else ⋃ e : Fin q, finiteHit d π a (v ++ [e]) n

theorem weighted_children [NeZero q] (d : CapitalProcess q) (v : List (Fin q)) :
    ∑ e : Fin q, ENNReal.ofReal (d.value (v ++ [e])) * ((q : ℝ≥0∞)⁻¹) ^ (v.length + 1) =
      ENNReal.ofReal (d.value v) * ((q : ℝ≥0∞)⁻¹) ^ v.length := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun e _ => d.nonneg _), d.fair,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, pow_succ]
  calc (q : ℝ≥0∞) * ENNReal.ofReal (d.value v) * ((q : ℝ≥0∞)⁻¹ ^ v.length * (q : ℝ≥0∞)⁻¹)
      = ENNReal.ofReal (d.value v) * (q : ℝ≥0∞)⁻¹ ^ v.length * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) := by
        ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top q), mul_one]

theorem finiteHit_bound [NeZero q] (d : CapitalProcess q) (π : ScanRule q) (a : ℝ)
    (v : List (Fin q)) (n : ℕ) :
    ENNReal.ofReal a * uniformMeasure q (d.finiteHit π a v n) ≤
      ENNReal.ofReal (d.value v) * ((q : ℝ≥0∞)⁻¹) ^ v.length := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · simp only [finiteHit, if_pos h, π.uniformMeasure_transcript]
      gcongr
    · simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp only [finiteHit, if_pos h, π.uniformMeasure_transcript]
      gcongr
    · rw [finiteHit, if_neg h]
      calc ENNReal.ofReal a * uniformMeasure q (⋃ e : Fin q, d.finiteHit π a (v ++ [e]) n)
          ≤ ENNReal.ofReal a * ∑ e : Fin q, uniformMeasure q (d.finiteHit π a (v ++ [e]) n) := by
            gcongr
            exact measure_iUnion_fintype_le _ _
        _ = ∑ e : Fin q, ENNReal.ofReal a * uniformMeasure q (d.finiteHit π a (v ++ [e]) n) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ e : Fin q, ENNReal.ofReal (d.value (v ++ [e])) *
              ((q : ℝ≥0∞)⁻¹) ^ (v ++ [e]).length :=
            Finset.sum_le_sum fun e _ => ih (v ++ [e])
        _ = _ := by simpa using d.weighted_children v

theorem finiteHit_subset_exceeds (d : CapitalProcess q) (π : ScanRule q) (a : ℝ)
    (v : List (Fin q)) (n : ℕ) : d.finiteHit π a v n ⊆ d.exceeds π a := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · intro Y hY
      have hv : π.transcript Y v.length = v := by simpa [finiteHit, h] using hY
      exact ⟨v.length, by simpa [hv] using h⟩
    · simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · intro Y hY
      have hv : π.transcript Y v.length = v := by simpa [finiteHit, h] using hY
      exact ⟨v.length, by simpa [hv] using h⟩
    · rw [finiteHit, if_neg h]
      exact Set.iUnion_subset fun e => ih _

theorem mem_finiteHit_of_prefix (d : CapitalProcess q) (π : ScanRule q) (a : ℝ)
    (Y : ℕ → Fin q) (v : List (Fin q)) (n : ℕ) (hv : π.transcript Y v.length = v)
    (h : ∃ k ≤ n, a < d.value (π.transcript Y (v.length + k))) :
    Y ∈ d.finiteHit π a v n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨k, hk, h⟩ := h
    have : k = 0 := by omega
    subst k
    have ha : a < d.value v := by simpa [hv] using h
    simpa [finiteHit, ha] using hv
  | succ n ih =>
    by_cases ha : a < d.value v
    · simpa [finiteHit, ha] using hv
    · obtain ⟨k, hk, h⟩ := h
      have hk0 : k ≠ 0 := by
        intro heq
        subst k
        exact ha (by simpa [hv] using h)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      let b := Y (π.query v)
      have hvb : π.transcript Y (v ++ [b]).length = v ++ [b] := by
        simp [KLBase.ScanRule.transcript_succ, hv, b]
      have hb : Y ∈ d.finiteHit π a (v ++ [b]) n := by
        apply ih (v ++ [b]) hvb
        refine ⟨j, by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [finiteHit, if_neg ha]
      exact Set.mem_iUnion.mpr ⟨b, hb⟩

theorem finiteHit_mono (d : CapitalProcess q) (π : ScanRule q) (a : ℝ) (v : List (Fin q)) :
    Monotone (d.finiteHit π a v) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v <;> simp [finiteHit, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp [finiteHit, h]
    · rw [finiteHit, if_neg h, finiteHit, if_neg h]
      exact Set.iUnion_mono fun e => ih _

theorem exceeds_eq_iUnion_finiteHit (d : CapitalProcess q) (π : ScanRule q) (a : ℝ) :
    d.exceeds π a = ⋃ n, d.finiteHit π a [] n := by
  ext Y
  constructor
  · rintro ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, d.mem_finiteHit_of_prefix π a Y [] n (by simp)
      ⟨n, le_rfl, by simpa using hn⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact d.finiteHit_subset_exceeds π a [] n hn

/-- **Ville's inequality** for adaptive strategies over `Fin q`. -/
theorem measure_exceeds_pow_le [NeZero q] (d : CapitalProcess q) (π : ScanRule q) (m : ℕ) :
    uniformMeasure q (d.exceeds π ((2 : ℝ) ^ m)) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  rw [d.exceeds_eq_iUnion_finiteHit, (d.finiteHit_mono π ((2 : ℝ) ^ m) []).measure_iUnion]
  apply iSup_le
  intro n
  have h := d.finiteHit_bound π ((2 : ℝ) ^ m) [] n
  simp only [d.initial, ENNReal.ofReal_one, List.length_nil, pow_zero, mul_one,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
  have hc : (1 / 2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ m = 1 := by
    rw [← mul_pow, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc
    _ = (1 / 2 : ℝ≥0∞) ^ m *
        ((2 : ℝ≥0∞) ^ m * uniformMeasure q (d.finiteHit π ((2 : ℝ) ^ m) [] n)) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) ^ m * 1 := by gcongr
    _ = _ := mul_one _

end CapitalProcess

/-! ### Effective transcript events -/

namespace QEffectiveScan

/-- A finite input word determines every queried digit of a finite transcript. -/
def agrees (π : ScanRule q) (v s : List (Fin q)) : Bool :=
  EffectiveScan.boundedAll (fun i => decide (π.query (v.take i) < s.length) &&
    decide (s[π.query (v.take i)]? = v[i]?)) v.length

theorem agrees_eq_true (π : ScanRule q) (v s : List (Fin q)) :
    agrees π v s = true ↔ ∀ i < v.length,
      π.query (v.take i) < s.length ∧ s[π.query (v.take i)]? = v[i]? := by
  simp only [agrees, EffectiveScan.boundedAll_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem computable_agrees (π : ScanRule q) :
    Computable (fun p : List (Fin q) × List (Fin q) => agrees π p.1 p.2) := by
  have hq : Computable (fun p : (List (Fin q) × List (Fin q)) × ℕ =>
      π.query (p.1.1.take p.2)) :=
    π.computable_query.comp (Primrec.list_take.to_comp.comp Computable.snd
      (Computable.fst.comp Computable.fst))
  have hlen : Computable (fun p : (List (Fin q) × List (Fin q)) × ℕ => p.1.2.length) :=
    Computable.list_length.comp (Computable.snd.comp Computable.fst)
  have hs : Computable (fun p : (List (Fin q) × List (Fin q)) × ℕ =>
      p.1.2[π.query (p.1.1.take p.2)]?) :=
    Computable.list_getElem?.comp (Computable.snd.comp Computable.fst) hq
  have hv : Computable (fun p : (List (Fin q) × List (Fin q)) × ℕ => p.1.1[p.2]?) :=
    Computable.list_getElem?.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hp : Computable₂ (fun p : List (Fin q) × List (Fin q) => fun i =>
      decide (π.query (p.1.take i) < p.2.length) &&
        decide (p.2[π.query (p.1.take i)]? = p.1[i]?)) := by
    have hc := Primrec.and.to_comp.comp
      (Primrec.nat_lt.decide.to_comp.comp hq hlen)
      (Primrec.eq.decide.to_comp.comp hs hv)
    exact hc.of_eq fun _ => rfl
  have hc := (EffectiveScan.computable_boundedAll hp).comp
    (Computable.id.pair (Computable.list_length.comp Computable.fst))
  exact hc.of_eq fun _ => rfl

theorem transcript_of_agrees (π : ScanRule q) (v s : List (Fin q)) (h : agrees π v s = true)
    {Y : ℕ → Fin q} (hY : Y ∈ cylinder s) : π.transcript Y v.length = v := by
  apply (π.transcript_eq_iff Y v).mpr
  intro i hi
  obtain ⟨hq, hb⟩ := (agrees_eq_true π v s).mp h i hi
  rw [hY _ hq]
  rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hi] at hb
  exact Option.some_injective _ hb

theorem exists_prefix_agrees (π : ScanRule q) (Y : ℕ → Fin q) (v : List (Fin q))
    (hv : π.transcript Y v.length = v) :
    ∃ s : List (Fin q), Y ∈ cylinder s ∧ agrees π v s = true := by
  classical
  let N := (Finset.univ : Finset (Fin v.length)).sup
    (fun i => π.query (v.take i.val)) + 1
  refine ⟨(List.range N).map Y, ?_, ?_⟩
  · intro i hi
    simp
  · rw [agrees_eq_true]
    intro i hi
    have hq : π.query (v.take i) < N := by
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin v.length =>
        π.query (v.take j.val)) (Finset.mem_univ ⟨i, hi⟩))
    refine ⟨by simpa using hq, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hq), List.getElem?_eq_getElem hi]
    simp only [List.getElem_map, List.getElem_range]
    rw [(π.transcript_eq_iff Y v).mp hv i hi]

/-- Input events specified by a condition on some finite adaptive transcript. -/
def openEvent (π : ScanRule q) (R : ℕ × List (Fin q) → Prop) (m : ℕ) : Set (ℕ → Fin q) :=
  {Y | ∃ v, R (m, v) ∧ π.transcript Y v.length = v}

theorem openEvent_uniform (π : ScanRule q) {R : ℕ × List (Fin q) → Prop}
    (hR : ComputablePred R) : IsUniformlyEffectivelyOpen (openEvent π R) := by
  classical
  obtain ⟨r, hr, rfl⟩ := ComputablePred.computable_iff.mp hR
  let acc : (ℕ × List (Fin q)) × List (Fin q) → Bool := fun p =>
    r (p.1.1, p.2) && agrees π p.2 p.1.2
  have hacc : Computable acc := by
    have hleft : Computable (fun p : (ℕ × List (Fin q)) × List (Fin q) => (p.1.1, p.2)) :=
      (Computable.fst.comp Computable.fst).pair Computable.snd
    have hright : Computable (fun p : (ℕ × List (Fin q)) × List (Fin q) => (p.2, p.1.2)) :=
      Computable.snd.pair (Computable.snd.comp Computable.fst)
    exact (Primrec.and.to_comp.comp (hr.comp hleft) ((computable_agrees π).comp hright)).of_eq
      fun _ => rfl
  have hacc' : ComputablePred (fun p => acc p = true) :=
    ComputablePred.computable_iff.mpr ⟨acc, hacc, rfl⟩
  refine ⟨fun p => ∃ v, acc (p, v) = true, rePred_exists hacc'.to_re, fun m => ?_⟩
  ext Y
  constructor
  · rintro ⟨v, hR, hv⟩
    obtain ⟨s, hYs, hs⟩ := exists_prefix_agrees π Y v hv
    refine ⟨s, ⟨v, ?_⟩, hYs⟩
    simp only [acc, Bool.and_eq_true]
    exact ⟨hR, hs⟩
  · rintro ⟨s, ⟨v, h⟩, hYs⟩
    simp only [acc, Bool.and_eq_true] at h
    exact ⟨v, h.1, transcript_of_agrees π v s h.2 hYs⟩

end QEffectiveScan

/-! ### ML randomness implies KL randomness -/

private theorem computable_two_pow_rat : Computable (fun n : ℕ => (2 : ℚ) ^ n) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2 * 2) :=
    (RationalComputability.primrec_rat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 2)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const 1) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [id_eq, Nat.rec_add_one, pow_succ] using congrArg (· * 2) ih

/-- **Audit.** Martin-Löf randomness implies KL randomness over every nonempty alphabet. -/
theorem MLRandom.klRandom_of_neZero [NeZero q] {Y : ℕ → Fin q} (hY : MLRandom q Y) :
    KLRandom q Y := by
  intro s hs
  obtain ⟨r, hr, herror⟩ := s.computable_capital
  have hc₀ := (RationalComputability.computable_rat_of_numDen hr).comp
    (Computable.id.pair (Computable.const 0))
  have hc : Computable (fun v : List (Fin q) => r v 0) := hc₀.of_eq (fun _ => rfl)
  let R : ℕ × List (Fin q) → Prop := fun p => (2 : ℚ) ^ p.1 + 1 < r p.2 0
  have hR : ComputablePred R := by
    have hq₀ := hc.comp (Computable.snd : Computable (fun p : ℕ × List (Fin q) => p.2))
    have hp₀ := computable_two_pow_rat.comp
      (Computable.fst : Computable (fun p : ℕ × List (Fin q) => p.1))
    have ht₀ := RationalComputability.primrec_rat_add.to_comp.comp hp₀ (Computable.const 1)
    have hbool₀ := RationalComputability.primrec_rat_le.computablePred.decide.comp
      (hq₀.pair ht₀)
    have hbool : Computable (fun p : ℕ × List (Fin q) =>
        decide (r p.2 0 ≤ (2 : ℚ) ^ p.1 + 1)) := hbool₀.of_eq (fun _ => rfl)
    have hle : ComputablePred (fun p : ℕ × List (Fin q) => r p.2 0 ≤ (2 : ℚ) ^ p.1 + 1) :=
      hbool.computablePred
    exact hle.not.of_eq (fun _ => not_le)
  let U := QEffectiveScan.openEvent s.scan R
  have hU : IsUniformlyEffectivelyOpen U := QEffectiveScan.openEvent_uniform s.scan hR
  have hbound : ∀ m, uniformMeasure q (U m) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    apply (measure_mono (show U m ⊆ s.capital.exceeds s.scan ((2 : ℝ) ^ m) from ?_)).trans
      (s.capital.measure_exceeds_pow_le s.scan m)
    rintro Z ⟨v, hv, hZ⟩
    have he := herror v 0
    simp only [pow_zero] at he
    have hqv : (2 : ℝ) ^ m + 1 < (r v 0 : ℝ) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr (show (2 : ℚ) ^ m + 1 < r v 0 from hv)
      simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hcast
    have hd : (2 : ℝ) ^ m < s.capital.value v := by
      have he' := (abs_le.mp he).2
      linarith
    exact ⟨v.length, by simpa only [hZ] using hd⟩
  obtain ⟨m, hm⟩ := hY U hU hbound
  apply hm
  obtain ⟨n, hn⟩ := hs ((2 : ℝ) ^ m + 2)
  let v := s.scan.transcript Y n
  have he := herror v 0
  simp only [pow_zero] at he
  have hqv : (2 : ℝ) ^ m + 1 < (r v 0 : ℝ) := by
    have he' := (abs_le.mp he).1
    change (2 : ℝ) ^ m + 2 < s.capital.value v at hn
    linarith
  refine ⟨v, ?_, ?_⟩
  · change (2 : ℚ) ^ m + 1 < r v 0
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hqv
  · simp [v]

end KLBase
