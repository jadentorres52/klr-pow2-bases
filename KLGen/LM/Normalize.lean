module

public import KLGen.Prefix
public import Klr.NormalizationSuccess
public import Klr.EffectiveNormalization
public import Klr.ComputableRational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities

/-!
# Effective normalization of strategies over `r` outcomes (Lemma 2 of Liu–Meng)

Every total computable-real strategy over `Fin 𝔯` (`𝔯 ≥ 2`) is replaced, with
the same scan, by a computable rational strategy with positive capital whose
fractions `f(v)(e) = N(v e)/N(v) - 1` satisfy `|f| ≤ 1/2`, whose *realized*
squared fractions sum to at most `1/2` along every input, and which succeeds
wherever the original strategy succeeds.

The construction has three steps:

1. a rational fair approximation `R` of `(d + 1)/2` with `R ≥ 1/4`;
2. the scaled realized returns `x(v,e) = (R(v e)/R(v) - 1)/(𝔯 - 1)`, which lie in
   `(-1, 1)`; by the weighted AM–GM inequality `1 + y/(𝔯-1) ≥ (1+y)^(1/(𝔯-1))`,
   so the scaled capital keeps a positive reserve and stays unbounded;
3. damping by the realized quadratic variation `Q`, `f = x/(2(1+Q))`, to which
   the pathwise estimates of `Klr.Normalization` and `Klr.NormalizationSuccess`
   apply verbatim.

The absolute wager used by the construction is `absWager v = Σ_e |f(v)(e)|`; it is
a computable rational function of the history.
-/

@[expose] public section

namespace KLGen

open KLBase Klr.RationalComputability

variable {𝔯 : ℕ} [NeZero 𝔯]

/-! ### Rational approximation with a reserve -/

/-- A uniformly computable rational approximation to a real capital process. -/
structure CapitalApproximation (d : CapitalProcess 𝔯) where
  value : List (Fin 𝔯) → ℕ → ℚ
  computable_value : Computable (fun p : List (Fin 𝔯) × ℕ => value p.1 p.2)
  error : ∀ v n, |(value v n : ℝ) - d.value v| ≤ (1 / 2 : ℝ) ^ n

/-- Some rational approximation of a uniformly computable capital process. -/
noncomputable def CapitalApproximation.ofComputable (d : CapitalProcess 𝔯)
    (hd : ComputableRealCapital d.value) : CapitalApproximation d where
  value := Classical.choose hd
  computable_value := computable_rat_of_numDen (Classical.choose_spec hd).1
  error := (Classical.choose_spec hd).2

namespace CapitalApproximation

variable {d : CapitalProcess 𝔯} (q : CapitalApproximation d)

/-- The approximate value of `d` after `v ++ [e]`, at precision `|v| + 3`. -/
def childValue (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℚ := q.value (v ++ [e]) (v.length + 3)

/-- The centred approximate additive stake of `(d + 1)/2` on digit `e`. -/
def stake (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℚ :=
  (q.childValue v e - (((List.finRange 𝔯).map (q.childValue v)).sum) / 𝔯) / 2

theorem listSum_finRange (f : Fin 𝔯 → ℚ) : ((List.finRange 𝔯).map f).sum = ∑ e, f e := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem stake_sum (v : List (Fin 𝔯)) : ∑ e : Fin 𝔯, q.stake v e = 0 := by
  have hr0 : (𝔯 : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  simp only [stake, listSum_finRange, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

def reserveStep (p : List (Fin 𝔯) × ℚ) (e : Fin 𝔯) : List (Fin 𝔯) × ℚ :=
  (p.1 ++ [e], p.2 + q.stake p.1 e)

def reserveAccount (v : List (Fin 𝔯)) : List (Fin 𝔯) × ℚ := v.foldl q.reserveStep ([], 1)

def reserveValue (v : List (Fin 𝔯)) : ℚ := (q.reserveAccount v).2

@[simp] theorem reserveAccount_snoc (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    q.reserveAccount (v ++ [e]) = q.reserveStep (q.reserveAccount v) e := by
  simp [reserveAccount, List.foldl_append]

theorem reserveAccount_prefix (v : List (Fin 𝔯)) : (q.reserveAccount v).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v e ih => simp [reserveStep, ih]

@[simp] theorem reserveValue_nil : q.reserveValue [] = 1 := rfl

theorem reserveValue_snoc (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    q.reserveValue (v ++ [e]) = q.reserveValue v + q.stake v e := by
  simp [reserveValue, reserveStep, reserveAccount_prefix]

/-- The target capital `(d + 1)/2`. -/
noncomputable def target (d : CapitalProcess 𝔯) (v : List (Fin 𝔯)) : ℝ := (d.value v + 1) / 2

theorem stake_error (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    |(q.stake v e : ℝ) - (target d (v ++ [e]) - target d v)| ≤ (1 / 2 : ℝ) ^ (v.length + 3) := by
  have hr0 : (𝔯 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  have hrpos : (0 : ℝ) < 𝔯 := by positivity
  -- the error of each child approximation
  have herr (e' : Fin 𝔯) : |(q.childValue v e' : ℝ) - d.value (v ++ [e'])| ≤
      (1 / 2 : ℝ) ^ (v.length + 3) := q.error (v ++ [e']) (v.length + 3)
  -- the average error
  have havg : |(∑ e', (q.childValue v e' : ℝ)) / 𝔯 - d.value v| ≤ (1 / 2 : ℝ) ^ (v.length + 3) := by
    have hd : d.value v = (∑ e', d.value (v ++ [e'])) / 𝔯 := by
      rw [d.fair v]; field_simp
    rw [hd, ← sub_div, abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos, ← Finset.sum_sub_distrib]
    calc |∑ e', ((q.childValue v e' : ℝ) - d.value (v ++ [e']))|
        ≤ ∑ e', |(q.childValue v e' : ℝ) - d.value (v ++ [e'])| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e' : Fin 𝔯, (1 / 2 : ℝ) ^ (v.length + 3) := Finset.sum_le_sum fun e' _ => herr e'
      _ = (1 / 2 : ℝ) ^ (v.length + 3) * 𝔯 := by simp [mul_comm]
  have hstake : (q.stake v e : ℝ) - (target d (v ++ [e]) - target d v) =
      (((q.childValue v e : ℝ) - d.value (v ++ [e])) -
        ((∑ e', (q.childValue v e' : ℝ)) / 𝔯 - d.value v)) / 2 := by
    simp only [stake, target, listSum_finRange]
    push_cast
    ring
  rw [hstake, abs_div, abs_two]
  have h1 := herr e
  have h2 := havg
  calc |((q.childValue v e : ℝ) - d.value (v ++ [e])) -
        ((∑ e', (q.childValue v e' : ℝ)) / 𝔯 - d.value v)| / 2
      ≤ (|(q.childValue v e : ℝ) - d.value (v ++ [e])| +
          |(∑ e', (q.childValue v e' : ℝ)) / 𝔯 - d.value v|) / 2 := by
        gcongr; exact abs_sub _ _
    _ ≤ ((1 / 2 : ℝ) ^ (v.length + 3) + (1 / 2 : ℝ) ^ (v.length + 3)) / 2 := by gcongr
    _ = (1 / 2 : ℝ) ^ (v.length + 3) := by ring

theorem reserve_error_geometric (v : List (Fin 𝔯)) :
    |(q.reserveValue v : ℝ) - target d v| ≤ (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ v.length) := by
  induction v using List.reverseRecOn with
  | nil => simp [target, d.initial]
  | append_singleton v e ih =>
    have heq : (q.reserveValue (v ++ [e]) : ℝ) - target d (v ++ [e]) =
        ((q.reserveValue v : ℝ) - target d v) +
          ((q.stake v e : ℝ) - (target d (v ++ [e]) - target d v)) := by
      rw [reserveValue_snoc]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |(q.reserveValue v : ℝ) - target d v| +
          |(q.stake v e : ℝ) - (target d (v ++ [e]) - target d v)| := abs_add_le _ _
      _ ≤ (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ v.length) + (1 / 2 : ℝ) ^ (v.length + 3) :=
        add_le_add ih (q.stake_error v e)
      _ = _ := by
        simp only [List.length_append, List.length_singleton, pow_add]
        ring

theorem reserve_error (v : List (Fin 𝔯)) : |(q.reserveValue v : ℝ) - target d v| ≤ (1 / 4 : ℝ) := by
  have hg := q.reserve_error_geometric v
  have hp : 0 ≤ (1 / 2 : ℝ) ^ v.length := by positivity
  linarith

theorem reserve_lower (v : List (Fin 𝔯)) : (1 / 4 : ℚ) ≤ q.reserveValue v := by
  have h := (abs_le.mp (q.reserve_error v)).1
  have hd := d.nonneg v
  have hr : (1 / 4 : ℝ) ≤ (q.reserveValue v : ℝ) := by
    unfold target at h
    linarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hr

theorem reserve_fair (v : List (Fin 𝔯)) :
    ∑ e : Fin 𝔯, q.reserveValue (v ++ [e]) = 𝔯 * q.reserveValue v := by
  simp only [reserveValue_snoc, Finset.sum_add_distrib, q.stake_sum, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem computable_childValue :
    Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => q.childValue p.1 p.2) := by
  have hp : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => (p.1 ++ [p.2], p.1.length + 3)) :=
    (Computable.list_concat.comp Computable.fst Computable.snd).pair
      (Primrec.nat_add.to_comp.comp (Computable.list_length.comp Computable.fst)
        (Computable.const 3))
  exact (q.computable_value.comp hp).of_eq fun _ => rfl

theorem computable_stake : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => q.stake p.1 p.2) := by
  have hsum : Computable (fun v : List (Fin 𝔯) =>
      ((List.finRange 𝔯).map (q.childValue v)).sum) :=
    Klr.PoolAdvice.computable_list_sum (Computable.const (List.finRange 𝔯))
      q.computable_childValue.to₂
  exact (primrec_rat_div.to_comp.comp (primrec_rat_sub.to_comp.comp q.computable_childValue
    (primrec_rat_div.to_comp.comp (hsum.comp Computable.fst) (Computable.const (𝔯 : ℚ))))
    (Computable.const 2)).of_eq fun _ => rfl

theorem computable_reserveValue : Computable q.reserveValue := by
  have hstep : Computable₂ q.reserveStep :=
    ((Computable.list_concat.comp (Computable.fst.comp Computable.fst) Computable.snd).pair
      (primrec_rat_add.to_comp.comp (Computable.snd.comp Computable.fst)
        (q.computable_stake.comp ((Computable.fst.comp Computable.fst).pair
          Computable.snd)))).of_eq fun _ => rfl
  exact (Computable.snd.comp (Klr.computable_list_foldl q.reserveStep hstep ([], 1))).of_eq
    fun _ => rfl

theorem reserve_unbounded {π : ScanRule 𝔯} {X : ℕ → Fin 𝔯}
    (hs : ∀ bound : ℝ, ∃ n, bound < d.value (π.transcript X n)) :
    ∀ bound : ℝ, ∃ n, bound < (q.reserveValue (π.transcript X n) : ℝ) := by
  intro B
  obtain ⟨n, hn⟩ := hs (2 * B)
  refine ⟨n, ?_⟩
  have he := (abs_le.mp (q.reserve_error (π.transcript X n))).1
  unfold target at he
  linarith

end CapitalApproximation

/-! ### Rational reserved capital and its normalization -/

/-- A computable rational fair capital process with a fixed positive reserve. -/
structure ReservedRationalCapital (𝔯 : ℕ) [NeZero 𝔯] where
  value : List (Fin 𝔯) → ℚ
  initial : value [] = 1
  fair : ∀ v, ∑ e : Fin 𝔯, value (v ++ [e]) = 𝔯 * value v
  lower : ∀ v, (1 / 4 : ℚ) ≤ value v
  computable_value : Computable value

def CapitalApproximation.reserve {d : CapitalProcess 𝔯} (q : CapitalApproximation d) :
    ReservedRationalCapital 𝔯 where
  value := q.reserveValue
  initial := q.reserveValue_nil
  fair := q.reserve_fair
  lower := q.reserve_lower
  computable_value := q.computable_reserveValue

namespace ReservedRationalCapital

variable (R : ReservedRationalCapital 𝔯)

theorem positive (v : List (Fin 𝔯)) : 0 < R.value v := by
  have := R.lower v
  linarith

/-- The scaled realized return on digit `e`. -/
def ret (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℚ := (R.value (v ++ [e]) / R.value v - 1) / (𝔯 - 1)

variable [Fact (1 < 𝔯)]

theorem one_lt_r : (1 : ℚ) < 𝔯 := by exact_mod_cast (Fact.out : 1 < 𝔯)

theorem ret_sum (v : List (Fin 𝔯)) : ∑ e : Fin 𝔯, R.ret v e = 0 := by
  have hv := ne_of_gt (R.positive v)
  have hr1 : (𝔯 : ℚ) - 1 ≠ 0 := by linarith [(one_lt_r (𝔯 := 𝔯))]
  simp only [ret, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, R.fair v,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_div_assoc, div_self hv, mul_one, sub_self, zero_div]

theorem ret_gt (v : List (Fin 𝔯)) (e : Fin 𝔯) : -1 < R.ret v e := by
  have hv := R.positive v
  have he := R.positive (v ++ [e])
  have hr1 : (0 : ℚ) < 𝔯 - 1 := by linarith [(one_lt_r (𝔯 := 𝔯))]
  have h1 : -1 < R.value (v ++ [e]) / R.value v - 1 := by
    have : 0 < R.value (v ++ [e]) / R.value v := div_pos he hv
    linarith
  rw [ret, lt_div_iff₀ hr1]
  have h2 : (2 : ℚ) ≤ 𝔯 := by exact_mod_cast (Fact.out : 1 < 𝔯)
  have : -1 * (𝔯 - 1 : ℚ) ≤ -1 := by linarith
  linarith

theorem ret_lt (v : List (Fin 𝔯)) (e : Fin 𝔯) : R.ret v e < 1 := by
  have hv := R.positive v
  have hr1 : (0 : ℚ) < 𝔯 - 1 := by linarith [(one_lt_r (𝔯 := 𝔯))]
  -- the other children have positive value
  have hother : R.value (v ++ [e]) < 𝔯 * R.value v := by
    rw [← R.fair v]
    have hpos : ∀ e' ∈ Finset.univ.erase e, 0 < R.value (v ++ [e']) :=
      fun e' _ => R.positive _
    have hne : (Finset.univ.erase e).Nonempty := by
      have h2 : 1 < Fintype.card (Fin 𝔯) := by simpa using (Fact.out : 1 < 𝔯)
      obtain ⟨e', he'⟩ := Fintype.exists_ne_of_one_lt_card h2 e
      exact ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have := Finset.sum_pos hpos hne
    linarith
  have h1 : R.value (v ++ [e]) / R.value v - 1 < 𝔯 - 1 := by
    have : R.value (v ++ [e]) / R.value v < 𝔯 := by
      rw [div_lt_iff₀ hv]; linarith
    linarith
  rw [ret, div_lt_one hr1]
  exact h1

theorem abs_ret_lt (v : List (Fin 𝔯)) (e : Fin 𝔯) : |R.ret v e| < 1 :=
  abs_lt.mpr ⟨R.ret_gt v e, R.ret_lt v e⟩

/-- Transcript, accumulated squared realized returns, and normalized capital. -/
abbrev NormalizationState (𝔯 : ℕ) := List (Fin 𝔯) × (ℚ × ℚ)

def normalizationStep (p : NormalizationState 𝔯) (e : Fin 𝔯) : NormalizationState 𝔯 :=
  (p.1 ++ [e], p.2.1 + (R.ret p.1 e) ^ 2, p.2.2 * (1 + R.ret p.1 e / (2 * (1 + p.2.1))))

def normalizationAccount (v : List (Fin 𝔯)) : NormalizationState 𝔯 :=
  v.foldl R.normalizationStep ([], 0, 1)

/-- The realized quadratic variation of the scaled returns along `v`. -/
def variation (v : List (Fin 𝔯)) : ℚ := (R.normalizationAccount v).2.1

/-- The normalized capital. -/
def normalizedValue (v : List (Fin 𝔯)) : ℚ := (R.normalizationAccount v).2.2

/-- The normalized fraction wagered on digit `e`. -/
def normalizedFraction (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℚ :=
  R.ret v e / (2 * (1 + R.variation v))

@[simp] theorem normalizationAccount_snoc (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    R.normalizationAccount (v ++ [e]) = R.normalizationStep (R.normalizationAccount v) e := by
  simp [normalizationAccount, List.foldl_append]

theorem normalizationAccount_prefix (v : List (Fin 𝔯)) : (R.normalizationAccount v).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v e ih => simp [normalizationStep, ih]

@[simp] theorem variation_nil : R.variation [] = 0 := rfl

theorem variation_snoc (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    R.variation (v ++ [e]) = R.variation v + (R.ret v e) ^ 2 := by
  simp [variation, normalizationStep, normalizationAccount_prefix]

theorem variation_nonneg (v : List (Fin 𝔯)) : 0 ≤ R.variation v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v e ih => rw [variation_snoc]; positivity

theorem normalizedFraction_abs_le_half (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    |R.normalizedFraction v e| ≤ (1 / 2 : ℚ) := by
  have hq := R.variation_nonneg v
  have hf := (R.abs_ret_lt v e).le
  have hd : 0 < 2 * (1 + R.variation v) := by positivity
  rw [normalizedFraction, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  linarith

theorem normalizedFraction_sum (v : List (Fin 𝔯)) : ∑ e : Fin 𝔯, R.normalizedFraction v e = 0 := by
  simp only [normalizedFraction, ← Finset.sum_div, R.ret_sum, zero_div]

@[simp] theorem normalizedValue_nil : R.normalizedValue [] = 1 := rfl

theorem normalizedValue_snoc (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    R.normalizedValue (v ++ [e]) = R.normalizedValue v * (1 + R.normalizedFraction v e) := by
  simp [normalizedValue, normalizationStep, normalizedFraction, variation,
    normalizationAccount_prefix]

theorem normalizedValue_positive (v : List (Fin 𝔯)) : 0 < R.normalizedValue v := by
  induction v using List.reverseRecOn with
  | nil => norm_num
  | append_singleton v e ih =>
    rw [normalizedValue_snoc]
    apply mul_pos ih
    obtain ⟨hl, _⟩ := abs_le.mp (R.normalizedFraction_abs_le_half v e)
    linarith

theorem normalizedValue_fair (v : List (Fin 𝔯)) :
    ∑ e : Fin 𝔯, R.normalizedValue (v ++ [e]) = 𝔯 * R.normalizedValue v := by
  simp only [normalizedValue_snoc, mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
    R.normalizedFraction_sum, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem computable_ret : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => R.ret p.1 p.2) := by
  have hv : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => R.value (p.1 ++ [p.2])) :=
    R.computable_value.comp (Computable.list_concat.comp Computable.fst Computable.snd)
  have hv0 : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => R.value p.1) :=
    R.computable_value.comp Computable.fst
  exact (primrec_rat_div.to_comp.comp (primrec_rat_sub.to_comp.comp
    (primrec_rat_div.to_comp.comp hv hv0) (Computable.const 1))
    (Computable.const ((𝔯 : ℚ) - 1))).of_eq fun _ => rfl

theorem computable_normalizationStep : Computable₂ R.normalizationStep := by
  have hret : Computable (fun p : NormalizationState 𝔯 × Fin 𝔯 => R.ret p.1.1 p.2) :=
    by
      have h1 : Computable (fun p : NormalizationState 𝔯 × Fin 𝔯 => (p.1.1, p.2)) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have h := R.computable_ret.comp h1
      exact h
  have hq : Computable (fun p : NormalizationState 𝔯 × Fin 𝔯 => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hc : Computable (fun p : NormalizationState 𝔯 × Fin 𝔯 => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have h1 : Computable (fun p : NormalizationState 𝔯 × Fin 𝔯 => p.1.1 ++ [p.2]) :=
    Computable.list_concat.comp (Computable.fst.comp Computable.fst) Computable.snd
  have h2 := primrec_rat_add.to_comp.comp hq (primrec_rat_mul.to_comp.comp hret hret)
  have h3 := primrec_rat_mul.to_comp.comp hc (primrec_rat_add.to_comp.comp (Computable.const 1)
    (primrec_rat_div.to_comp.comp hret (primrec_rat_mul.to_comp.comp (Computable.const 2)
      (primrec_rat_add.to_comp.comp (Computable.const 1) hq))))
  exact (h1.pair (h2.pair h3)).of_eq fun p => by simp [normalizationStep, sq]

theorem computable_normalizedValue : Computable R.normalizedValue :=
  (Computable.snd.comp (Computable.snd.comp
    (Klr.computable_list_foldl R.normalizationStep R.computable_normalizationStep
      ([], 0, 1)))).of_eq fun _ => rfl

/-- The normalized capital as a capital process. -/
def normalizedCapital : CapitalProcess 𝔯 where
  value v := (R.normalizedValue v : ℝ)
  initial := by simp
  nonneg v := Rat.cast_nonneg.mpr (R.normalizedValue_positive v).le
  fair v := by exact_mod_cast R.normalizedValue_fair v

/-- The normalized strategy with a given scan. -/
def normalizedStrategy (π : ScanRule 𝔯) : Strategy 𝔯 where
  scan := π
  capital := R.normalizedCapital
  computable_capital := by
    refine ⟨fun v _ => R.normalizedValue v, ?_, fun v n => by simp [normalizedCapital]⟩
    exact primrec_rat_numDen.to_comp.comp (R.computable_normalizedValue.comp Computable.fst)

/-! ### Preservation of success -/

/-- The scaled realized return along an input. -/
noncomputable def pathReturn (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (t : ℕ) : ℝ :=
  R.ret (π.transcript X t) (X (π.query (π.transcript X t)))

theorem variation_transcript (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) :
    (R.variation (π.transcript X n) : ℝ) = Klr.quadraticVariation (R.pathReturn π X) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ScanRule.transcript_succ, variation_snoc, Klr.quadraticVariation_succ, ← ih]
    push_cast
    rfl

theorem normalized_product (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) :
    (R.normalizedValue (π.transcript X n) : ℝ) =
      Klr.multiplicativeCapital (Klr.normalizedWager (R.pathReturn π X)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ScanRule.transcript_succ, normalizedValue_snoc, Klr.multiplicativeCapital_succ, ← ih]
    push_cast
    congr 2
    rw [normalizedFraction, Klr.normalizedWager, ← variation_transcript]
    push_cast
    rfl

/-- The reserve capital is a power-mean lower bound for the scaled capital. -/
theorem reserve_pow_le_scaled (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) :
    (R.value (π.transcript X n) : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) ≤
      Klr.multiplicativeCapital (R.pathReturn π X) n := by
  have hr1 : (1 : ℝ) < 𝔯 := by exact_mod_cast (Fact.out : 1 < 𝔯)
  have hk : (0 : ℝ) < 𝔯 - 1 := by linarith
  induction n with
  | zero => simp [R.initial]
  | succ n ih =>
    rw [ScanRule.transcript_succ, Klr.multiplicativeCapital_succ]
    set v := π.transcript X n
    set e := X (π.query v)
    have hv := R.positive v
    have he := R.positive (v ++ [e])
    -- the ratio `ρ = R(v e)/R(v)` and the AM–GM step `ρ^(1/k) ≤ 1 + (ρ - 1)/k`
    set ρ : ℝ := (R.value (v ++ [e]) : ℝ) / R.value v
    have hρ : 0 ≤ ρ := by positivity
    have hstep : ρ ^ ((1 : ℝ) / (𝔯 - 1)) ≤ 1 + (R.pathReturn π X n) := by
      have hw : (1 : ℝ) / (𝔯 - 1) + (1 - 1 / (𝔯 - 1)) = 1 := by ring
      have hw1 : 0 ≤ (1 : ℝ) / (𝔯 - 1) := by positivity
      have hw2 : 0 ≤ 1 - (1 : ℝ) / (𝔯 - 1) := by
        have hr2 : (2 : ℝ) ≤ 𝔯 := by exact_mod_cast (Fact.out : 1 < 𝔯)
        rw [sub_nonneg, div_le_one hk]; linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hρ zero_le_one hw
      rw [Real.one_rpow, mul_one] at hamgm
      have hret : (R.pathReturn π X n : ℝ) = (ρ - 1) / (𝔯 - 1) := by
        simp only [pathReturn, ret, ρ, v, e]
        push_cast
        ring
      rw [hret]
      calc ρ ^ ((1 : ℝ) / (𝔯 - 1)) ≤ 1 / (𝔯 - 1) * ρ + (1 - 1 / (𝔯 - 1)) * 1 := hamgm
        _ = 1 + (ρ - 1) / (𝔯 - 1) := by field_simp; ring
    have hsplit : (R.value (v ++ [e]) : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) =
        (R.value v : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) * ρ ^ ((1 : ℝ) / (𝔯 - 1)) := by
      rw [← Real.mul_rpow (by positivity) hρ]
      congr 1
      simp only [ρ]
      field_simp
    rw [hsplit]
    have h1 : 0 ≤ (R.value v : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) := by positivity
    have h2 : 0 ≤ ρ ^ ((1 : ℝ) / (𝔯 - 1)) := by positivity
    calc (R.value v : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) * ρ ^ ((1 : ℝ) / (𝔯 - 1))
        ≤ Klr.multiplicativeCapital (R.pathReturn π X) n * (1 + R.pathReturn π X n) :=
          mul_le_mul ih hstep h2 ((Real.rpow_nonneg (by positivity) _).trans ih)

theorem normalization_preserves_success (π : ScanRule 𝔯) {X : ℕ → Fin 𝔯}
    (hs : ∀ bound : ℝ, ∃ n, bound < (R.value (π.transcript X n) : ℝ)) :
    (R.normalizedStrategy π).Succeeds X := by
  have hr1 : (1 : ℝ) < 𝔯 := by exact_mod_cast (Fact.out : 1 < 𝔯)
  have hk : (0 : ℝ) < 𝔯 - 1 := by linarith
  set x := R.pathReturn π X
  have hx : ∀ t, |x t| < 1 := fun t => by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr (R.abs_ret_lt (π.transcript X t)
      (X (π.query (π.transcript X t))))
    rw [Rat.cast_abs, Rat.cast_one] at h1
    exact h1
  set δ : ℝ := (1 / 4 : ℝ) ^ ((1 : ℝ) / (𝔯 - 1))
  have hδ : 0 < δ := by positivity
  have hreserve : ∀ n, δ ≤ Klr.multiplicativeCapital x n := by
    intro n
    refine le_trans ?_ (R.reserve_pow_le_scaled π X n)
    apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
    have h1 := (Rat.cast_le (K := ℝ)).mpr (R.lower (π.transcript X n))
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h1
  have hunb : ¬ BddAbove (Set.range (Klr.multiplicativeCapital x)) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := hs ((max M 1) ^ (𝔯 - 1 : ℝ))
    have hle := (R.reserve_pow_le_scaled π X n).trans (hM (Set.mem_range_self n))
    have hle' : (R.value (π.transcript X n) : ℝ) ^ ((1 : ℝ) / (𝔯 - 1)) ≤ max M 1 :=
      hle.trans (le_max_left _ _)
    have hpos : (0 : ℝ) ≤ R.value (π.transcript X n) := by
      exact Rat.cast_nonneg.mpr (R.positive _).le
    have := Real.rpow_le_rpow (by positivity) hle' (by linarith : (0 : ℝ) ≤ 𝔯 - 1)
    rw [← Real.rpow_mul hpos, one_div, inv_mul_cancel₀ (ne_of_gt hk), Real.rpow_one] at this
    linarith
  have hnorm := Klr.normalization_preserves_unbounded_capital x δ hx hδ hreserve hunb
  intro bound
  by_contra hcon
  push Not at hcon
  apply hnorm
  refine ⟨bound, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← R.normalized_product π X n]
  exact hcon n

/-! ### Square budget and absolute wagers -/

/-- The realized normalized fraction along an input. -/
noncomputable def pathFraction (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (t : ℕ) : ℝ :=
  R.normalizedFraction (π.transcript X t) (X (π.query (π.transcript X t)))

theorem pathFraction_eq (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (t : ℕ) :
    R.pathFraction π X t = Klr.normalizedWager (R.pathReturn π X) t := by
  simp only [pathFraction, normalizedFraction, Klr.normalizedWager, ← variation_transcript]
  push_cast
  rfl

/-- Pathwise realized square budget. -/
theorem pathFraction_sq_sum_le (π : ScanRule 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) :
    (∑ t ∈ Finset.range n, (R.pathFraction π X t) ^ 2) ≤ (1 / 2 : ℝ) := by
  simp only [pathFraction_eq]
  apply Klr.sum_normalizedWager_sq_le_half
  intro t
  have h1 := (Rat.cast_le (K := ℝ)).mpr (R.abs_ret_lt (π.transcript X t)
    (X (π.query (π.transcript X t)))).le
  rw [Rat.cast_abs, Rat.cast_one] at h1
  have h : |(R.pathReturn π X t)| ≤ 1 := h1
  exact (sq_le_one_iff_abs_le_one _).mpr h

/-- The absolute wager: the sum of the absolute normalized fractions. -/
def absWager (v : List (Fin 𝔯)) : ℚ := ((List.finRange 𝔯).map fun e => |R.normalizedFraction v e|).sum

theorem absWager_eq (v : List (Fin 𝔯)) : R.absWager v = ∑ e, |R.normalizedFraction v e| := by
  rw [absWager, ← List.ofFn_eq_map, List.sum_ofFn]

theorem absWager_nonneg (v : List (Fin 𝔯)) : 0 ≤ R.absWager v := by
  rw [absWager_eq]
  positivity

theorem abs_normalizedFraction_le_absWager (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    |R.normalizedFraction v e| ≤ R.absWager v := by
  rw [absWager_eq]
  exact Finset.single_le_sum (fun e' _ => abs_nonneg (R.normalizedFraction v e'))
    (Finset.mem_univ e)

/-- Cauchy–Schwarz: the squared absolute wager is at most `𝔯` times the sum of squares. -/
theorem absWager_sq_le (v : List (Fin 𝔯)) :
    (R.absWager v) ^ 2 ≤ 𝔯 * ∑ e, (R.normalizedFraction v e) ^ 2 := by
  rw [absWager_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 𝔯 => (1 : ℚ))
    (fun e => |R.normalizedFraction v e|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  exact hcs

theorem computable_normalizedFraction :
    Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => R.normalizedFraction p.1 p.2) := by
  have hq : Computable R.variation :=
    (Computable.fst.comp (Computable.snd.comp
      (Klr.computable_list_foldl R.normalizationStep R.computable_normalizationStep
        ([], 0, 1)))).of_eq fun _ => rfl
  exact (primrec_rat_div.to_comp.comp R.computable_ret
    (primrec_rat_mul.to_comp.comp (Computable.const 2)
      (primrec_rat_add.to_comp.comp (Computable.const 1) (hq.comp Computable.fst)))).of_eq
    fun _ => rfl

theorem computable_absWager : Computable R.absWager := by
  have habs : Computable (fun p : List (Fin 𝔯) × Fin 𝔯 => |R.normalizedFraction p.1 p.2|) :=
    ((primrec_rat_max.to_comp.comp Computable.id primrec_rat_neg.to_comp).comp
      R.computable_normalizedFraction).of_eq fun p => (abs_eq_max_neg).symm
  exact (Klr.PoolAdvice.computable_list_sum (Computable.const (List.finRange 𝔯))
    habs.to₂).of_eq fun _ => rfl

end ReservedRationalCapital

end KLGen

/-! ### Normalized strategies -/

namespace KLBase.Strategy

variable {𝔯 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)]

/-- The reserved rational capital of a strategy. -/
noncomputable def reserved (s : Strategy 𝔯) : KLGen.ReservedRationalCapital 𝔯 :=
  (KLGen.CapitalApproximation.ofComputable s.capital s.computable_capital).reserve

/-- **Lemma 2 for `𝔯` outcomes.** The normalized strategy. -/
noncomputable def normalize (s : Strategy 𝔯) : Strategy 𝔯 :=
  s.reserved.normalizedStrategy s.scan

@[simp] theorem normalize_scan (s : Strategy 𝔯) : s.normalize.scan = s.scan := rfl

theorem normalize_preserves_success (s : Strategy 𝔯) {X : ℕ → Fin 𝔯} (hs : s.Succeeds X) :
    s.normalize.Succeeds X :=
  s.reserved.normalization_preserves_success s.scan
    ((KLGen.CapitalApproximation.ofComputable s.capital s.computable_capital).reserve_unbounded hs)

/-- The absolute wager of the normalized strategy. -/
noncomputable def absWager (s : Strategy 𝔯) (v : List (Fin 𝔯)) : ℝ := (s.reserved.absWager v : ℝ)

theorem absWager_nonneg (s : Strategy 𝔯) (v : List (Fin 𝔯)) : 0 ≤ s.absWager v := by
  unfold absWager
  exact_mod_cast s.reserved.absWager_nonneg v

theorem normalize_value (s : Strategy 𝔯) (v : List (Fin 𝔯)) :
    s.normalize.capital.value v = (s.reserved.normalizedValue v : ℝ) := rfl

/-- The scaled absolute wager `(1/𝔯) Σ_e |f(v)(e)|` of the normalized strategy, as a
computable rational function of the history. -/
noncomputable def wagerQ (s : Strategy 𝔯) (v : List (Fin 𝔯)) : ℚ := s.reserved.absWager v / 𝔯

/-- The scaled absolute wager as a real number. -/
noncomputable def wager (s : Strategy 𝔯) (v : List (Fin 𝔯)) : ℝ := (s.wagerQ v : ℝ)

theorem wagerQ_nonneg (s : Strategy 𝔯) (v : List (Fin 𝔯)) : 0 ≤ s.wagerQ v := by
  unfold wagerQ
  have := s.reserved.absWager_nonneg v
  positivity

theorem wager_nonneg (s : Strategy 𝔯) (v : List (Fin 𝔯)) : 0 ≤ s.wager v := by
  unfold wager
  exact_mod_cast s.wagerQ_nonneg v

theorem wagerQ_le_half (s : Strategy 𝔯) (v : List (Fin 𝔯)) : s.wagerQ v ≤ 1 / 2 := by
  unfold wagerQ
  have h : s.reserved.absWager v ≤ 𝔯 * (1 / 2) := by
    rw [KLGen.ReservedRationalCapital.absWager_eq]
    calc ∑ e, |s.reserved.normalizedFraction v e| ≤ ∑ _e : Fin 𝔯, (1 / 2 : ℚ) :=
          Finset.sum_le_sum fun e _ => s.reserved.normalizedFraction_abs_le_half v e
      _ = 𝔯 * (1 / 2) := by simp
  have hr : (0 : ℚ) < 𝔯 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne 𝔯)
  rw [div_le_iff₀ hr]
  linarith

theorem abs_wager_le_half (s : Strategy 𝔯) (v : List (Fin 𝔯)) : |s.wager v| ≤ 1 / 2 := by
  rw [abs_of_nonneg (s.wager_nonneg v)]
  unfold wager
  have h1 := (Rat.cast_le (K := ℝ)).mpr (s.wagerQ_le_half v)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h1

theorem abs_wagerQ_le_half (s : Strategy 𝔯) (v : List (Fin 𝔯)) :
    |(s.wagerQ v : ℝ)| ≤ 1 / 2 := s.abs_wager_le_half v

theorem computable_wagerQ (s : Strategy 𝔯) : Computable s.wagerQ :=
  (Klr.RationalComputability.primrec_rat_div.to_comp.comp s.reserved.computable_absWager
    (Computable.const (𝔯 : ℚ))).of_eq fun _ => rfl

/-- The total absolute fraction is `𝔯` times the scaled wager. -/
theorem sum_abs_fraction_eq (s : Strategy 𝔯) (v : List (Fin 𝔯)) :
    ∑ e, |((s.reserved.normalizedFraction v e : ℚ) : ℝ)| = 𝔯 * s.wager v := by
  have hr : (𝔯 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  have h : ((s.reserved.absWager v : ℚ) : ℝ) = ∑ e, |((s.reserved.normalizedFraction v e : ℚ) : ℝ)| := by
    rw [KLGen.ReservedRationalCapital.absWager_eq]
    push_cast
    rfl
  unfold wager wagerQ
  rw [← h]
  push_cast
  field_simp

/-- Cauchy–Schwarz for the scaled wager: `w(v)² ≤ (1/𝔯) Σ_e f(v)(e)²`. -/
theorem wager_sq_le (s : Strategy 𝔯) (v : List (Fin 𝔯)) :
    (s.wager v) ^ 2 ≤ (𝔯 : ℝ)⁻¹ * ∑ e, ((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2 := by
  have hr : (0 : ℝ) < 𝔯 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne 𝔯)
  have hcs := s.reserved.absWager_sq_le v
  have hcs' : ((s.reserved.absWager v : ℚ) : ℝ) ^ 2 ≤
      𝔯 * ∑ e, ((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2 := by exact_mod_cast hcs
  unfold wager wagerQ
  push_cast
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc ((s.reserved.absWager v : ℚ) : ℝ) ^ 2 ≤ 𝔯 * ∑ e, ((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2 :=
        hcs'
    _ = (𝔯 : ℝ)⁻¹ * (∑ e, ((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2) * 𝔯 ^ 2 := by
        field_simp

end KLBase.Strategy
