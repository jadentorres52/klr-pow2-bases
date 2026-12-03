module

public import KLBase.Statement
public import Klr.SparseSearchRank
public import Klr.Betting

/-!
# Bits, digits, and grouping binary words into base-`2^a` digits

`digitBits a d` lists the `a` bits of a digit `d : Fin (2^a)`, most significant
first, and `toDigit a w` reads a word back as a digit. `unpack` flattens a
digit word into bits and `pack` groups a bit word into complete digits,
omitting an unfinished last digit. All maps are computable.
-/

@[expose] public section

namespace KLBase

open Klr

/-! ### Elementary arithmetic -/

theorem mul_add_lt_inj {a x y r s : ℕ} (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hr
  have hx : (a * x + r) / a = x := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hy : (a * y + s) / a = y := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hxy : x = y := by rw [← hx, ← hy, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem div_lt_div_of_lt_of_mod_eq {a n m : ℕ} (hnm : n < m) (hmod : n % a = m % a) :
    n / a < m / a := by
  by_contra hle
  push Not at hle
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.div_add_mod m a
  have h3 : a * (m / a) ≤ a * (n / a) := Nat.mul_le_mul_left a hle
  omega

/-! ### Bits of a number -/

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

@[simp] theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = (if b then 2 ^ l.length else 0) + bitsVal l := rfl

/-- The `k` lowest bits of `n`, the most significant one first. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decide (n / 2 ^ k % 2 = 1) :: bitsOf k n

@[simp] theorem bitsOf_zero (n : ℕ) : bitsOf 0 n = [] := rfl

@[simp] theorem bitsOf_succ (k n : ℕ) :
    bitsOf (k + 1) n = decide (n / 2 ^ k % 2 = 1) :: bitsOf k n := rfl

@[simp] theorem length_bitsOf (k n : ℕ) : (bitsOf k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

theorem bitsVal_bitsOf (k n : ℕ) : bitsVal (bitsOf k n) = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [bitsOf_succ, bitsVal_cons, length_bitsOf, ih, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h] <;> omega

theorem bitsOf_add_mul (k n m : ℕ) : bitsOf k (n + 2 ^ k * m) = bitsOf k n := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have h2 : n + 2 ^ (k + 1) * m = n + 2 ^ k * (2 * m) := by ring
    have h1 : (n + 2 ^ k * (2 * m)) / 2 ^ k % 2 = n / 2 ^ k % 2 := by
      rw [Nat.add_mul_div_left _ _ (by positivity)]
      omega
    rw [bitsOf_succ, bitsOf_succ, h2, h1, ih]

theorem bitsOf_bitsVal (l : List Bool) : bitsOf l.length (bitsVal l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hlt := bitsVal_lt l
    have hP : 0 < 2 ^ l.length := by positivity
    rw [List.length_cons, bitsOf_succ, bitsVal_cons]
    cases b
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.div_eq_of_lt hlt,
        Nat.zero_mod, ih]
      simp
    · simp only [ite_true]
      have hd : (2 ^ l.length + bitsVal l) / 2 ^ l.length = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ hP, Nat.div_eq_of_lt hlt]
      rw [hd, show 2 ^ l.length + bitsVal l = bitsVal l + 2 ^ l.length * 1 by ring,
        bitsOf_add_mul, ih]
      simp

/-! ### Digits -/

/-- The digit written by a word of bits, reduced modulo `2^a` so that it is total. -/
def toDigit (a : ℕ) (w : List Bool) : Fin (2 ^ a) :=
  ⟨bitsVal w % 2 ^ a, Nat.mod_lt _ (by positivity)⟩

/-- The `a` bits of a digit, most significant first. -/
def digitBits (a : ℕ) (d : Fin (2 ^ a)) : List Bool := bitsOf a d.val

@[simp] theorem length_digitBits (a : ℕ) (d : Fin (2 ^ a)) : (digitBits a d).length = a :=
  length_bitsOf _ _

@[simp] theorem toDigit_digitBits (a : ℕ) (d : Fin (2 ^ a)) : toDigit a (digitBits a d) = d := by
  ext
  simp [toDigit, digitBits, bitsVal_bitsOf, Nat.mod_eq_of_lt d.isLt]

theorem digitBits_toDigit {a : ℕ} {w : List Bool} (hw : w.length = a) :
    digitBits a (toDigit a w) = w := by
  subst hw
  simp only [digitBits, toDigit, Nat.mod_eq_of_lt (bitsVal_lt w)]
  exact bitsOf_bitsVal w

theorem digitBits_injective (a : ℕ) : Function.Injective (digitBits a) := by
  intro d e h
  rw [← toDigit_digitBits a d, h, toDigit_digitBits]

theorem toDigit_inj {a : ℕ} {w u : List Bool} (hw : w.length = a) (hu : u.length = a)
    (h : toDigit a w = toDigit a u) : w = u := by
  rw [← digitBits_toDigit hw, h, digitBits_toDigit hu]

/-- The bits of `X` forming digit `n` of its base-`2^a` view. -/
def window (a : ℕ) (X : ℕ → Bool) (n : ℕ) : List Bool :=
  (List.range a).map fun j => X (a * n + j)

@[simp] theorem length_window (a : ℕ) (X : ℕ → Bool) (n : ℕ) : (window a X n).length = a := by
  simp [window]

theorem baseView_eq_toDigit (a : ℕ) (X : ℕ → Bool) (n : ℕ) :
    baseView a X n = toDigit a (window a X n) := by
  ext
  have h := bitsVal_lt (window a X n)
  rw [length_window] at h
  simp only [baseView, toDigit, window] at h ⊢
  rw [Nat.mod_eq_of_lt h]

@[simp] theorem digitBits_baseView (a : ℕ) (X : ℕ → Bool) (n : ℕ) :
    digitBits a (baseView a X n) = window a X n := by
  rw [baseView_eq_toDigit, digitBits_toDigit (length_window a X n)]

/-! ### Computability of the digit maps -/

theorem bitsOf_eq_map (k n : ℕ) :
    bitsOf k n = ((List.range k).reverse.map fun j => decide (n / 2 ^ j % 2 = 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, ih]

/-- Horner's rule for `bitsVal`. -/
def hornerStep (acc : ℕ) (b : Bool) : ℕ := 2 * acc + if b then 1 else 0

theorem foldl_hornerStep (acc : ℕ) (l : List Bool) :
    l.foldl hornerStep acc = acc * 2 ^ l.length + bitsVal l := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp [hornerStep] <;> ring

theorem bitsVal_eq_foldl (l : List Bool) : bitsVal l = l.foldl hornerStep 0 := by
  rw [foldl_hornerStep]
  simp

theorem primrec_bitsVal : Primrec bitsVal := by
  have hs : Primrec₂ hornerStep := by
    have hb : Primrec (fun p : ℕ × Bool => if p.2 then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const 1)
        (Primrec.const 0)
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) hb).to₂.of_eq
      (fun acc b => by cases b <;> rfl)
  have hf : Primrec (fun l : List Bool => l.foldl hornerStep 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) (hs.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact hf.of_eq fun l => (bitsVal_eq_foldl l).symm

theorem primrec_toDigit (a : ℕ) : Primrec (toDigit a) := by
  have hv : Primrec (fun w : List Bool => bitsVal w % 2 ^ a) :=
    Primrec.nat_mod.comp primrec_bitsVal (Primrec.const (2 ^ a))
  exact Primrec.fin_val_iff.mp hv

theorem primrec_digitBits (a : ℕ) : Primrec (digitBits a) := by
  let table : List (ℕ × ℕ) := (List.range a).reverse.map fun j => (j, 2 ^ j)
  have hm : Primrec (fun n : ℕ => table.map fun p => decide (n / p.2 % 2 = 1)) :=
    Primrec.list_map (Primrec.const table)
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
        (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)).to₂
  have hb : Primrec (fun n : ℕ => bitsOf a n) :=
    hm.of_eq fun n => by simp [table, bitsOf_eq_map, List.map_map, Function.comp_def]
  exact hb.comp Primrec.fin_val

/-! ### Grouping and flattening -/

/-- Flatten a word of digits into its bits. -/
def unpack (a : ℕ) (v : List (Fin (2 ^ a))) : List Bool := (v.map (digitBits a)).flatten

/-- Group a word of bits into complete digits; an unfinished last digit is omitted. -/
def pack (a : ℕ) (v : List Bool) : List (Fin (2 ^ a)) :=
  (List.range (v.length / a)).map fun k => toDigit a ((v.drop (a * k)).take a)

variable {a : ℕ}

@[simp] theorem unpack_nil : unpack a [] = [] := rfl

@[simp] theorem unpack_cons (d : Fin (2 ^ a)) (v : List (Fin (2 ^ a))) :
    unpack a (d :: v) = digitBits a d ++ unpack a v := rfl

theorem unpack_append (v w : List (Fin (2 ^ a))) :
    unpack a (v ++ w) = unpack a v ++ unpack a w := by
  simp [unpack]

@[simp] theorem unpack_snoc (v : List (Fin (2 ^ a))) (d : Fin (2 ^ a)) :
    unpack a (v ++ [d]) = unpack a v ++ digitBits a d := by
  simp [unpack]

@[simp] theorem length_unpack (v : List (Fin (2 ^ a))) : (unpack a v).length = a * v.length := by
  induction v with
  | nil => rfl
  | cons d v ih => simp only [unpack_cons, List.length_append, length_digitBits, ih,
      List.length_cons]; ring

@[simp] theorem length_pack (v : List Bool) : (pack a v).length = v.length / a := by
  simp [pack]

theorem take_drop_unpack_append (v : List (Fin (2 ^ a))) (w : List Bool) {k : ℕ}
    (hk : k < v.length) :
    ((unpack a v ++ w).drop (a * k)).take a = digitBits a (v[k]'hk) := by
  induction v generalizing k with
  | nil => exact absurd hk (by simp)
  | cons d v ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, unpack_cons, List.append_assoc,
        List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    | succ k =>
      have hk' : k < v.length := by simpa using hk
      simp only [unpack_cons, List.append_assoc, List.getElem_cons_succ]
      rw [show a * (k + 1) = (digitBits a d).length + a * k by simp; ring,
        ← List.drop_drop, List.drop_left]
      exact ih hk'

theorem drop_unpack_append (v : List (Fin (2 ^ a))) (w : List Bool) (k : ℕ) :
    (unpack a v ++ w).drop (a * v.length + k) = w.drop k := by
  rw [← List.drop_drop, ← length_unpack, List.drop_left]

/-- Packing a word that starts with complete digits. -/
theorem pack_unpack_append (ha : 0 < a) (v : List (Fin (2 ^ a))) (w : List Bool) :
    pack a (unpack a v ++ w) = v ++ pack a w := by
  apply List.ext_getElem
  · simp only [length_pack, List.length_append, length_unpack]
    rw [Nat.mul_add_div ha]
  · intro k hk₁ hk₂
    simp only [pack, List.getElem_map, List.getElem_range]
    by_cases hk : k < v.length
    · rw [List.getElem_append_left hk, take_drop_unpack_append v w hk, toDigit_digitBits]
    · push Not at hk
      have hk' : k - v.length < (pack a w).length := by
        rw [length_pack]
        simp only [List.length_append, length_pack] at hk₂
        omega
      rw [List.getElem_append_right hk]
      simp only [pack, List.getElem_map, List.getElem_range]
      congr 2
      rw [show a * k = a * v.length + a * (k - v.length) by
        rw [← Nat.mul_add]; congr 1; omega, drop_unpack_append]

@[simp] theorem pack_nil : pack a [] = [] := by simp [pack]

theorem pack_of_length_lt {w : List Bool} (hw : w.length < a) : pack a w = [] := by
  simp [pack, Nat.div_eq_of_lt hw]

theorem pack_of_length_eq (ha : 0 < a) {w : List Bool} (hw : w.length = a) :
    pack a w = [toDigit a w] := by
  apply List.ext_getElem
  · simp [hw, Nat.div_self ha]
  · intro k hk₁ hk₂
    have hk : k = 0 := by simpa using hk₂
    subst hk
    simp [pack, List.take_of_length_le (le_of_eq hw)]

@[simp] theorem pack_unpack (ha : 0 < a) (v : List (Fin (2 ^ a))) : pack a (unpack a v) = v := by
  simpa using pack_unpack_append ha v []

theorem pack_unpack_append_short (ha : 0 < a) (v : List (Fin (2 ^ a))) {w : List Bool}
    (hw : w.length < a) : pack a (unpack a v ++ w) = v := by
  rw [pack_unpack_append ha, pack_of_length_lt hw, List.append_nil]

theorem pack_unpack_append_digit (ha : 0 < a) (v : List (Fin (2 ^ a))) {w : List Bool}
    (hw : w.length = a) : pack a (unpack a v ++ w) = v ++ [toDigit a w] := by
  rw [pack_unpack_append ha, pack_of_length_eq ha hw]

theorem pack_unpack_append_digitBits (ha : 0 < a) (v : List (Fin (2 ^ a))) (d : Fin (2 ^ a)) :
    pack a (unpack a v ++ digitBits a d) = v ++ [d] := by
  rw [pack_unpack_append_digit ha v (length_digitBits a d), toDigit_digitBits]

theorem take_unpack (v : List (Fin (2 ^ a))) (n : ℕ) :
    (unpack a v).take (a * n) = unpack a (v.take n) := by
  induction v generalizing n with
  | nil => simp
  | cons d v ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show a * (n + 1) = (digitBits a d).length + a * n by simp; ring, unpack_cons,
        List.take_append, List.take_of_length_le (by simp), Nat.add_sub_cancel_left, ih,
        List.take_succ_cons, unpack_cons]

theorem pack_take (ha : 0 < a) (v : List Bool) (n : ℕ) :
    pack a (v.take n) = (pack a v).take (n / a) := by
  apply List.ext_getElem
  · simp only [length_pack, List.length_take]
    rcases le_total n v.length with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.div_le_div_right h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.div_le_div_right h)]
  · intro k hk₁ hk₂
    simp only [pack, List.getElem_take, List.getElem_map, List.getElem_range]
    congr 1
    have hk : a * k + a ≤ n := by
      simp only [length_pack, List.length_take] at hk₁
      have : k < n / a := lt_of_lt_of_le hk₁ (Nat.div_le_div_right (Nat.min_le_left _ _))
      have h1 := Nat.div_add_mod n a
      have h2 : a * (k + 1) ≤ a * (n / a) := Nat.mul_le_mul_left a this
      rw [Nat.mul_succ] at h2
      omega
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- Every bit word is a sequence of complete digits followed by a short remainder. -/
theorem exists_unpack_append (ha : 0 < a) (v : List Bool) :
    ∃ u w, v = unpack a u ++ w ∧ w.length < a := by
  suffices h : ∀ n (v : List Bool), v.length = n → ∃ u w, v = unpack a u ++ w ∧ w.length < a from
    h _ v rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih v hv
  by_cases hlt : v.length < a
  · exact ⟨[], v, by simp, hlt⟩
  · push Not at hlt
    obtain ⟨u, w, hy, hw⟩ := ih (v.drop a).length (by simp; omega) (v.drop a) rfl
    refine ⟨toDigit a (v.take a) :: u, w, ?_, hw⟩
    rw [unpack_cons, digitBits_toDigit (by simp; omega), List.append_assoc, ← hy,
      List.take_append_drop]

theorem computable_unpack (a : ℕ) : Computable (unpack a) :=
  (Primrec.list_flatten.comp
    (Primrec.list_map Primrec.id ((primrec_digitBits a).comp Primrec.snd).to₂)).to_comp

theorem computable_pack (a : ℕ) : Computable (pack a) := by
  have hf : Primrec (fun p : List Bool × ℕ => toDigit a ((p.1.drop (a * p.2)).take a)) :=
    (primrec_toDigit a).comp (Primrec.list_take.comp (Primrec.const a)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.snd) Primrec.fst))
  exact (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const a))) hf.to₂).to_comp

/-! ### Sums over digits and over words -/

open Klr.SparseSearch in
theorem nodup_words (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.Nodup.append (ih.map (fun _ _ h => List.cons.inj h |>.2))
      (ih.map (fun _ _ h => List.cons.inj h |>.2))
    intro s hs ht
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hs
    obtain ⟨w, _, hw⟩ := List.mem_map.mp ht
    rw [← hu] at hw
    exact Bool.false_ne_true (List.cons.inj hw |>.1).symm

open Klr.SparseSearch in
@[simp] theorem length_words (n : ℕ) : (words n).length = 2 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words, ih, pow_succ]; omega

open Klr.SparseSearch in
theorem nodup_map_toDigit_words (a : ℕ) : ((words a).map (toDigit a)).Nodup := by
  apply List.Nodup.map_on _ (nodup_words a)
  intro w hw u hu h
  exact toDigit_inj ((mem_words_iff a w).mp hw) ((mem_words_iff a u).mp hu) h

open Klr.SparseSearch in
theorem toFinset_map_toDigit_words (a : ℕ) :
    ((words a).map (toDigit a)).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro d
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨digitBits a d, (mem_words_iff a _).mpr (length_digitBits a d), toDigit_digitBits a d⟩

open Klr.SparseSearch in
/-- A sum over all digits is a sum over all words of `a` bits. -/
theorem sum_fin_eq_sum_words {M : Type*} [AddCommMonoid M] (a : ℕ) (g : Fin (2 ^ a) → M) :
    ∑ d : Fin (2 ^ a), g d = ((words a).map fun w => g (toDigit a w)).sum := by
  rw [← toFinset_map_toDigit_words a, List.sum_toFinset _ (nodup_map_toDigit_words a),
    List.map_map]
  rfl

open Klr.SparseSearch in
theorem sum_words_eq_sum_fin {M : Type*} [AddCommMonoid M] (a : ℕ) (f : List Bool → M) :
    ((words a).map f).sum = ∑ d : Fin (2 ^ a), f (digitBits a d) := by
  rw [sum_fin_eq_sum_words]
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [digitBits_toDigit ((mem_words_iff a w).mp hw)]

open Klr.SparseSearch in
theorem sum_words_succ {M : Type*} [AddCommMonoid M] (r : ℕ) (f : List Bool → M) :
    ((words (r + 1)).map f).sum =
      ((words r).map fun w => f (false :: w)).sum + ((words r).map fun w => f (true :: w)).sum := by
  simp [words, List.map_append, List.map_map, Function.comp_def]

open Klr.SparseSearch in
/-- Iterated binary fairness. -/
theorem sum_words_capital (d : Klr.CapitalProcess) (u : List Bool) (r : ℕ) :
    ((words r).map fun w => d.value (u ++ w)).sum = 2 ^ r * d.value u := by
  induction r generalizing u with
  | zero => simp [words]
  | succ r ih =>
    rw [sum_words_succ]
    have h₀ := ih (u ++ [false])
    have h₁ := ih (u ++ [true])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₀ h₁
    rw [h₀, h₁, pow_succ]
    have hf := d.fair u
    linear_combination (2 ^ r : ℝ) * hf

end KLBase
