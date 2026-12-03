module

public import KLBase.Bridge
public import KLBase.MLBridge
public import KLBase.Selection
public import KLBase.Main
public import Klr.MLImpliesKL
public import Klr.BaseFour

/-!
# Sanity checks on the definitions of `KLBase.Statement`

* Computable sequences are not KL random over any alphabet with at least two letters.
* Martin-Löf random sequences exist over every nonempty alphabet.
* Martin-Löf randomness implies KL randomness in every base `2^a`.
* A binary sequence is Martin-Löf random iff its base-`2^a` view is.
* KL randomness in base 2 implies KL randomness in every base `2^a`.
-/

@[expose] public section

namespace KLBase

open Klr MeasureTheory
open scoped ENNReal

/-! ### Computable sequences are not KL random -/

/-- Reading the digits in their natural order. -/
def monotoneScan (q : ℕ) : ScanRule q where
  query := List.length
  computable_query := Computable.list_length
  fresh := by
    intro v n hn
    simp only [List.length_take, Nat.min_eq_left hn.le]
    omega

theorem monotoneScan_transcript {q : ℕ} (Y : ℕ → Fin q) (n : ℕ) :
    (monotoneScan q).transcript Y n = (List.range n).map Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [KLBase.ScanRule.transcript_succ, ih]
    simp [monotoneScan, List.range_succ]

theorem computable_natPow_rat (q : ℕ) : Computable (fun n : ℕ => (q : ℚ) ^ n) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2 * q) :=
    (RationalComputability.primrec_rat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const (q : ℚ))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const 1) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [id_eq, Nat.rec_add_one, pow_succ] using congrArg (· * (q : ℚ)) ih

/-- The capital of the strategy betting everything on the known next digit. -/
def predictValue {q : ℕ} (Y : ℕ → Fin q) (v : List (Fin q)) : ℚ :=
  if v = (List.range v.length).map Y then (q : ℚ) ^ v.length else 0

theorem snoc_eq_map_range_iff {q : ℕ} (Y : ℕ → Fin q) (v : List (Fin q)) (d : Fin q) :
    v ++ [d] = (List.range (v ++ [d]).length).map Y ↔
      v = (List.range v.length).map Y ∧ d = Y v.length := by
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton]
  constructor
  · intro h
    exact ⟨List.append_inj_left' h (by simp), by simpa using List.append_inj_right' h (by simp)⟩
  · rintro ⟨h1, rfl⟩
    rw [← h1]

theorem predictValue_fair {q : ℕ} (Y : ℕ → Fin q) (v : List (Fin q)) :
    ∑ d : Fin q, predictValue Y (v ++ [d]) = q * predictValue Y v := by
  classical
  by_cases hv : v = (List.range v.length).map Y
  · have hval : predictValue Y v = (q : ℚ) ^ v.length := if_pos hv
    have hd : ∀ d : Fin q, predictValue Y (v ++ [d]) =
        if d = Y v.length then (q : ℚ) ^ (v.length + 1) else 0 := by
      intro d
      unfold predictValue
      by_cases hdY : d = Y v.length
      · rw [if_pos ((snoc_eq_map_range_iff Y v d).mpr ⟨hv, hdY⟩), if_pos hdY]
        simp
      · rw [if_neg (fun h => hdY ((snoc_eq_map_range_iff Y v d).mp h).2), if_neg hdY]
    rw [Finset.sum_congr rfl (fun d _ => hd d), hval]
    simp [pow_succ, mul_comm]
  · have hval : predictValue Y v = 0 := if_neg hv
    have hd : ∀ d : Fin q, predictValue Y (v ++ [d]) = 0 := by
      intro d
      unfold predictValue
      rw [if_neg (fun h => hv ((snoc_eq_map_range_iff Y v d).mp h).1)]
    simp [hval, hd]

theorem computable_predictValue {q : ℕ} {Y : ℕ → Fin q} (hY : Computable Y) :
    Computable (predictValue Y) := by
  have hpre : Computable (fun v : List (Fin q) => (List.range v.length).map Y) :=
    Selection.computable_range_map Computable.list_length (hY.comp Computable.snd).to₂
  have he : Computable (fun v : List (Fin q) => decide (v = (List.range v.length).map Y)) :=
    Primrec.eq.decide.to_comp.comp Computable.id hpre
  exact (Computable.cond he ((computable_natPow_rat q).comp Computable.list_length)
    (Computable.const 0)).of_eq (fun v => by
      unfold predictValue
      by_cases h : v = (List.range v.length).map Y
      · rw [if_pos h, decide_eq_true h]
        rfl
      · rw [if_neg h, decide_eq_false h]
        rfl)

/-- **Audit.** No computable sequence is KL random over an alphabet with at least two letters. -/
theorem not_klRandom_of_computable {q : ℕ} (hq : 2 ≤ q) {Y : ℕ → Fin q} (hY : Computable Y) :
    ¬KLRandom q Y := by
  intro hR
  let d : CapitalProcess q :=
    { value := fun v => (predictValue Y v : ℝ)
      initial := by simp [predictValue]
      nonneg := fun v => by
        unfold predictValue
        split_ifs <;> positivity
      fair := fun v => by
        have := predictValue_fair Y v
        exact_mod_cast this }
  let s : Strategy q :=
    { scan := monotoneScan q
      capital := d
      computable_capital := ⟨fun v _ => predictValue Y v,
        RationalComputability.primrec_rat_numDen.to_comp.comp
          ((computable_predictValue hY).comp Computable.fst), fun v n => by simp [d]⟩ }
  apply hR s
  intro bound
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt bound (show (1 : ℝ) < q by exact_mod_cast hq)
  refine ⟨n, ?_⟩
  change bound < (predictValue Y ((monotoneScan q).transcript Y n) : ℝ)
  rw [monotoneScan_transcript]
  have hp : predictValue Y ((List.range n).map Y) = (q : ℚ) ^ n := by
    unfold predictValue
    rw [if_pos (by simp)]
    simp
  rw [hp]
  exact_mod_cast hn

/-! ### Martin-Löf random sequences exist -/

instance uniformMeasure.isProbabilityMeasure (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (uniformMeasure q) := by
  unfold uniformMeasure
  infer_instance

/-- The uniformly effectively open sequence enumerated by a program code. -/
def codeOpen (q : ℕ) (c : Nat.Partrec.Code) (n : ℕ) : Set (ℕ → Fin q) :=
  {Y | ∃ v, programAccepts c (n, v) ∧ Y ∈ cylinder v}

theorem ae_mlRandom (q : ℕ) [NeZero q] : ∀ᵐ Y ∂uniformMeasure q, MLRandom q Y := by
  have key : ∀ c : Nat.Partrec.Code, ∀ᵐ Y ∂uniformMeasure q,
      (∀ n, uniformMeasure q (codeOpen q c n) ≤ (1 / 2 : ℝ≥0∞) ^ n) → ∃ n, Y ∉ codeOpen q c n := by
    intro c
    by_cases hb : ∀ n, uniformMeasure q (codeOpen q c n) ≤ (1 / 2 : ℝ≥0∞) ^ n
    · have hnull : uniformMeasure q {Y | ∀ n, Y ∈ codeOpen q c n} = 0 := by
        apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (1 / 2 : ℝ≥0∞)) (by norm_num)
        intro n
        simpa using (measure_mono (show {Y | ∀ n, Y ∈ codeOpen q c n} ⊆ codeOpen q c n
          from fun _ h => h n)).trans (hb n)
      have hae : ∀ᵐ Y ∂uniformMeasure q, ¬∀ n, Y ∈ codeOpen q c n := by
        simpa only [ae_iff, not_not] using hnull
      filter_upwards [hae] with Y hY _
      push Not at hY
      exact hY
    · exact Filter.Eventually.of_forall fun Y h => absurd h hb
  filter_upwards [ae_all_iff.mpr key] with Y hY
  intro U hU hbound
  obtain ⟨W, hW, hUW⟩ := hU
  obtain ⟨c, hc⟩ := exists_programAccepts hW
  have hUc : ∀ n, U n = codeOpen q c n := by
    intro n
    rw [hUW n]
    ext Y
    simp [codeOpen, hc]
  obtain ⟨n, hn⟩ := hY c (fun n => by rw [← hUc n]; exact hbound n)
  exact ⟨n, by rw [hUc n]; exact hn⟩

/-- **Audit.** Martin-Löf random sequences exist over every nonempty alphabet. -/
theorem exists_mlRandom (q : ℕ) [NeZero q] : ∃ Y : ℕ → Fin q, MLRandom q Y :=
  (ae_mlRandom q).exists

/-! ### Martin-Löf randomness implies KL randomness in bases `2^a` -/

/-- **Audit.** Martin-Löf randomness implies KL randomness, in every base `2^a`. -/
theorem MLRandom.klRandom {a : ℕ} (ha : 0 < a) {Y : ℕ → Fin (2 ^ a)}
    (hY : MLRandom (2 ^ a) Y) : KLRandom (2 ^ a) Y := by
  rw [← baseView_unview ha Y] at hY ⊢
  have hX := (mlRandom_baseView_iff ha _).mp hY
  exact (klRandom_baseView_iff ha _).mpr
    (BlockRespectingRandom.of_kolmogorovLovelandRandom a hX.kolmogorovLovelandRandom)

/-- **Audit.** A binary sequence is Martin-Löf random iff its base-`2^a` view is. -/
theorem mlRandom_baseView_iff_baseView_one {a : ℕ} (ha : 0 < a) (X : Cantor) :
    MLRandom (2 ^ a) (baseView a X) ↔ MLRandom (2 ^ 1) (baseView 1 X) := by
  rw [mlRandom_baseView_iff ha, mlRandom_baseView_iff one_pos]

/-- **Audit.** KL randomness in base 2 implies KL randomness in every base `2^a`. -/
theorem klRandom_baseView_of_baseTwo {a : ℕ} (ha : 0 < a) (X : Cantor)
    (h : KLRandom (2 ^ 1) (baseView 1 X)) : KLRandom (2 ^ a) (baseView a X) :=
  klRandom_baseView_of_dvd one_pos ha (one_dvd a) X h

/-! ### Agreement with the definitions of the `klr` repository -/

/-- For `q = 2` the KL definition is klr's binary KL randomness. -/
theorem klRandom_baseView_one_iff (X : Cantor) :
    KLRandom (2 ^ 1) (baseView 1 X) ↔ KolmogorovLovelandRandom X := by
  rw [klRandom_baseView_iff one_pos, blockRespectingRandom_one_iff]

/-- For `q = 4` the KL definition is klr's base-four KL randomness of `pairDigits`. -/
theorem klRandom_baseView_two_iff (X : Cantor) :
    KLRandom (2 ^ 2) (baseView 2 X) ↔
      BaseFour.KolmogorovLovelandRandom (BaseFour.pairDigits X) := by
  rw [klRandom_baseView_iff two_pos, blockRespectingRandom_two_iff,
    BaseFour.kolmogorovLovelandRandom_pairDigits_iff]

/-- For `q = 2` the ML definition is klr's Martin-Löf randomness. -/
theorem mlRandom_baseView_one_iff (X : Cantor) :
    MLRandom (2 ^ 1) (baseView 1 X) ↔ MartinLofRandom X :=
  mlRandom_baseView_iff one_pos X

/-- For `q = 4`, the digits of `baseView 2` are those of klr's `pairDigits`,
read as `2 * first bit + second bit`. -/
theorem baseView_two_val (X : Cantor) (n : ℕ) :
    (baseView 2 X n).val = 2 * (if (BaseFour.pairDigits X n).1 then 1 else 0) +
      (if (BaseFour.pairDigits X n).2 then 1 else 0) := by
  simp only [baseView, BaseFour.pairDigits, List.range_succ, List.range_zero,
    List.map_nil, List.map_cons, List.nil_append, List.singleton_append, bitsVal_cons,
    List.length_cons, List.length_nil, bitsVal_nil, Nat.add_zero]
  by_cases h0 : X (2 * n) = true <;> by_cases h1 : X (2 * n + 1) = true <;> simp [h0, h1]

end KLBase
