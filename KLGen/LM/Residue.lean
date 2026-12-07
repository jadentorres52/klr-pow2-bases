module

public import KLGen.Prefix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Residues of base-`𝔯` digits modulo a prime `𝔭 ∣ 𝔯`

A base-`𝔯` digit `e` is written `e = 𝔭 * (e / 𝔭) + e % 𝔭`; its *residue* is
`e % 𝔭 ∈ ZMod 𝔭` and its *quotient* is `e / 𝔭 < 𝔯 / 𝔭`. For a uniform digit the
residue is uniform and, given the residue, the quotient is uniform.

The affine blocks of the `𝔯`-ary Liu–Meng construction impose linear equations
over `ZMod 𝔭` on residues only. Two families of measure-preserving maps of the
uniform measure are used in the fair/forced analysis:

* `shift a` adds `a` to the residue of a digit and keeps its quotient;
* `Equiv.swap e e'` with equal residues exchanges two digits of one residue class.
-/

@[expose] public section

namespace KLGen

open MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ}

/-- The residue modulo `𝔭` of a base-`𝔯` digit. -/
def res (𝔭 : ℕ) (e : Fin 𝔯) : ZMod 𝔭 := (e.val : ZMod 𝔭)

theorem res_eq_iff [NeZero 𝔭] (e e' : Fin 𝔯) : res 𝔭 e = res 𝔭 e' ↔ e.val % 𝔭 = e'.val % 𝔭 := by
  unfold res
  rw [ZMod.natCast_eq_natCast_iff']

/-- The digit with the quotient of `e` and the residue of `e` shifted by `a`. -/
def shiftVal (𝔭 : ℕ) [NeZero 𝔭] (a : ZMod 𝔭) (e : ℕ) : ℕ := 𝔭 * (e / 𝔭) + (e % 𝔭 + a.val) % 𝔭

theorem shiftVal_lt [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (a : ZMod 𝔭) (e : Fin 𝔯) :
    shiftVal 𝔭 a e.val < 𝔯 := by
  have hp : 0 < 𝔭 := Nat.pos_of_ne_zero (NeZero.ne 𝔭)
  obtain ⟨k, rfl⟩ := hpr
  have he : e.val / 𝔭 < k := by
    rw [Nat.div_lt_iff_lt_mul hp]
    exact lt_of_lt_of_eq e.isLt (Nat.mul_comm 𝔭 k)
  have hm : (e.val % 𝔭 + a.val) % 𝔭 < 𝔭 := Nat.mod_lt _ hp
  unfold shiftVal
  calc 𝔭 * (e.val / 𝔭) + (e.val % 𝔭 + a.val) % 𝔭 < 𝔭 * (e.val / 𝔭) + 𝔭 := by omega
    _ = 𝔭 * (e.val / 𝔭 + 1) := by ring
    _ ≤ 𝔭 * k := Nat.mul_le_mul_left 𝔭 he

/-- Shift the residue of a digit by `a`, keeping its quotient. -/
def shift [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (a : ZMod 𝔭) (e : Fin 𝔯) : Fin 𝔯 :=
  ⟨shiftVal 𝔭 a e.val, shiftVal_lt hpr a e⟩

theorem shiftVal_div [NeZero 𝔭] (a : ZMod 𝔭) (e : ℕ) : shiftVal 𝔭 a e / 𝔭 = e / 𝔭 := by
  have hp : 0 < 𝔭 := Nat.pos_of_ne_zero (NeZero.ne 𝔭)
  unfold shiftVal
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.add_zero]

theorem shiftVal_mod [NeZero 𝔭] (a : ZMod 𝔭) (e : ℕ) :
    shiftVal 𝔭 a e % 𝔭 = (e % 𝔭 + a.val) % 𝔭 := by
  have hp : 0 < 𝔭 := Nat.pos_of_ne_zero (NeZero.ne 𝔭)
  unfold shiftVal
  rw [Nat.mul_add_mod, Nat.mod_mod]

theorem res_shift [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (a : ZMod 𝔭) (e : Fin 𝔯) :
    res 𝔭 (shift hpr a e) = res 𝔭 e + a := by
  unfold res shift
  simp only
  rw [← ZMod.natCast_mod (shiftVal 𝔭 a e.val), shiftVal_mod, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_mod, ZMod.natCast_zmod_val]

theorem shift_zero [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (e : Fin 𝔯) : shift hpr 0 e = e := by
  apply Fin.ext
  simp only [shift, shiftVal, ZMod.val_zero, Nat.add_zero, Nat.mod_mod]
  exact Nat.div_add_mod e.val 𝔭

theorem shift_shift [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (a b : ZMod 𝔭) (e : Fin 𝔯) :
    shift hpr b (shift hpr a e) = shift hpr (a + b) e := by
  have hp : 0 < 𝔭 := Nat.pos_of_ne_zero (NeZero.ne 𝔭)
  apply Fin.ext
  simp only [shift]
  rw [show shiftVal 𝔭 b (shiftVal 𝔭 a e.val) =
      𝔭 * (shiftVal 𝔭 a e.val / 𝔭) + (shiftVal 𝔭 a e.val % 𝔭 + b.val) % 𝔭 from rfl,
    shiftVal_div, shiftVal_mod]
  unfold shiftVal
  congr 1
  rw [ZMod.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Shifting residues is a bijection of the digits. -/
def shiftEquiv [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (a : ZMod 𝔭) : Fin 𝔯 ≃ Fin 𝔯 where
  toFun := shift hpr a
  invFun := shift hpr (-a)
  left_inv e := by rw [shift_shift, add_neg_cancel, shift_zero]
  right_inv e := by rw [shift_shift, neg_add_cancel, shift_zero]

theorem digitMeasure_map_equiv [NeZero 𝔯] (σ : Fin 𝔯 ≃ Fin 𝔯) :
    (digitMeasure 𝔯).map σ = digitMeasure 𝔯 := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have : σ ⁻¹' {d} = {σ.symm d} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [this, digitMeasure_singleton, digitMeasure_singleton]

/-- A coordinatewise bijection of the digits preserves the uniform measure. -/
theorem uniformMeasure_map_pi_equiv [NeZero 𝔯] (σ : ℕ → Fin 𝔯 ≃ Fin 𝔯) :
    (uniformMeasure 𝔯).map (fun X n => σ n (X n)) = uniformMeasure 𝔯 := by
  unfold uniformMeasure
  rw [Measure.infinitePi_map_pi (fun _ => digitMeasure 𝔯) (fun n => measurable_of_countable (σ n))]
  simp only [digitMeasure_map_equiv]

theorem measurable_pi_equiv [NeZero 𝔯] (σ : ℕ → Fin 𝔯 ≃ Fin 𝔯) :
    Measurable (fun (X : ℕ → Fin 𝔯) n => σ n (X n)) := by
  apply measurable_pi_lambda
  intro n
  exact (measurable_of_countable (σ n)).comp (measurable_pi_apply n)

/-- Additivity of a measure over a finite disjoint measurable family. -/
theorem measure_iUnion_fintype' {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    {f : ι → Set α} (hn : Pairwise (Function.onFun Disjoint f)) (h : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i, f i) = ∑ i, μ (f i) := by
  rw [measure_iUnion hn h, tsum_fintype]

/-- Casting an exact quotient to `ℝ≥0∞`. -/
theorem natCast_div_of_dvd' {a b : ℕ} (hb : b ≠ 0) (h : b ∣ a) :
    ((a / b : ℕ) : ℝ≥0∞) = (a : ℝ≥0∞) / b := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb), Nat.cast_mul, mul_comm,
    ENNReal.mul_div_cancel_right (by exact_mod_cast hb) (ENNReal.natCast_ne_top b)]

/-! ### Fibres of the residue map -/

theorem card_res_fiber [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (s : ZMod 𝔭) :
    Fintype.card {e : Fin 𝔯 // res 𝔭 e = s} = 𝔯 / 𝔭 := by
  have hp : 0 < 𝔭 := Nat.pos_of_ne_zero (NeZero.ne 𝔭)
  obtain ⟨k, rfl⟩ := hpr
  rw [Nat.mul_div_cancel_left _ hp]
  -- the fibre is `{𝔭 * j + s.val : j < k}`
  let f : Fin k → {e : Fin (𝔭 * k) // res 𝔭 e = s} := fun j =>
    ⟨⟨𝔭 * j.val + s.val, by
      have := ZMod.val_lt s
      calc 𝔭 * j.val + s.val < 𝔭 * j.val + 𝔭 := by omega
        _ = 𝔭 * (j.val + 1) := by ring
        _ ≤ 𝔭 * k := Nat.mul_le_mul_left 𝔭 j.isLt⟩, by
      unfold res
      simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg (fun x => x.val.val) h
      simp only [f] at h'
      exact Fin.ext (by
        have : 𝔭 * i.val = 𝔭 * j.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hp this)
    · intro ⟨e, he⟩
      have hes : e.val % 𝔭 = s.val := by
        have := congrArg ZMod.val he
        unfold res at this
        rwa [ZMod.val_natCast] at this
      have hq : e.val / 𝔭 < k := by
        rw [Nat.div_lt_iff_lt_mul hp]
        exact lt_of_lt_of_eq e.isLt (Nat.mul_comm 𝔭 k)
      refine ⟨⟨e.val / 𝔭, hq⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      simp only [f]
      rw [← hes]
      exact Nat.div_add_mod e.val 𝔭
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

theorem card_res_fiber_mul [NeZero 𝔭] (hpr : 𝔭 ∣ 𝔯) (s : ZMod 𝔭) :
    Fintype.card {e : Fin 𝔯 // res 𝔭 e = s} * 𝔭 = 𝔯 := by
  rw [card_res_fiber hpr s]
  exact Nat.div_mul_cancel hpr

end KLGen
