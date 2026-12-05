module

public import KLBase.StatementGeneral

/-!
# Base-`r` digits and grouping words into base-`r^a` digits

`digitDigits r a d` lists the `a` base-`r` digits of `d : Fin (r^a)`, most
significant first, and `toDigit r a w` reads a word back as a digit. `unpack`
flattens a word of base-`r^a` digits into base-`r` digits and `pack` groups a
word of base-`r` digits into complete base-`r^a` digits, omitting an
unfinished last digit. All maps are computable.
-/

@[expose] public section

namespace KLGen

open KLBase.General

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

/-! ### Digits of a number -/

variable {r : ℕ}

@[simp] theorem digitsVal_nil : digitsVal r [] = 0 := rfl

@[simp] theorem digitsVal_cons (d : Fin r) (l : List (Fin r)) :
    digitsVal r (d :: l) = d.val * r ^ l.length + digitsVal r l := rfl

/-- The `k` lowest base-`r` digits of `n`, the most significant one first. -/
def digitsOf (r : ℕ) [NeZero r] : ℕ → ℕ → List (Fin r)
  | 0, _ => []
  | k + 1, n => ⟨n / r ^ k % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩ :: digitsOf r k n

variable [NeZero r]

theorem r_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)

@[simp] theorem digitsOf_zero (n : ℕ) : digitsOf r 0 n = [] := rfl

@[simp] theorem digitsOf_succ (k n : ℕ) :
    digitsOf r (k + 1) n = ⟨n / r ^ k % r, Nat.mod_lt _ r_pos⟩ :: digitsOf r k n := rfl

@[simp] theorem length_digitsOf (k n : ℕ) : (digitsOf r k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

theorem digitsVal_digitsOf (k n : ℕ) : digitsVal r (digitsOf r k n) = n % r ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [digitsOf_succ, digitsVal_cons, length_digitsOf, ih]
    simp only
    rw [Nat.mod_pow_succ, Nat.mul_comm]
    ring

theorem digitsOf_add_mul (k n m : ℕ) : digitsOf r k (n + r ^ k * m) = digitsOf r k n := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have h2 : n + r ^ (k + 1) * m = n + r ^ k * (r * m) := by ring
    have h1 : (n + r ^ k * (r * m)) / r ^ k % r = n / r ^ k % r := by
      rw [Nat.add_mul_div_left _ _ (pow_pos r_pos k)]
      simp [Nat.add_mul_mod_self_left]
    rw [digitsOf_succ, digitsOf_succ, h2, ih]
    congr 1
    exact Fin.ext h1

theorem digitsOf_digitsVal (l : List (Fin r)) : digitsOf r l.length (digitsVal r l) = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hlt := digitsVal_lt r l
    have hP : 0 < r ^ l.length := pow_pos r_pos _
    rw [List.length_cons, digitsOf_succ, digitsVal_cons]
    have hd : (d.val * r ^ l.length + digitsVal r l) / r ^ l.length = d.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [show d.val * r ^ l.length + digitsVal r l = digitsVal r l + r ^ l.length * d.val by ring,
      digitsOf_add_mul, ih]
    congr 1
    apply Fin.ext
    simp only
    rw [show digitsVal r l + r ^ l.length * d.val = d.val * r ^ l.length + digitsVal r l by ring,
      hd, Nat.mod_eq_of_lt d.isLt]

/-! ### Digits of `Fin (r^a)` -/

/-- The digit written by a word of base-`r` digits, reduced modulo `r^a` so that it is total. -/
def toDigit (r a : ℕ) [NeZero r] (w : List (Fin r)) : Fin (r ^ a) :=
  ⟨digitsVal r w % r ^ a, Nat.mod_lt _ (pow_pos r_pos a)⟩

/-- The `a` base-`r` digits of a base-`r^a` digit, most significant first. -/
def digitDigits (r a : ℕ) [NeZero r] (d : Fin (r ^ a)) : List (Fin r) := digitsOf r a d.val

@[simp] theorem length_digitDigits (a : ℕ) (d : Fin (r ^ a)) :
    (digitDigits r a d).length = a :=
  length_digitsOf _ _

@[simp] theorem toDigit_digitDigits (a : ℕ) (d : Fin (r ^ a)) :
    toDigit r a (digitDigits r a d) = d := by
  ext
  simp [toDigit, digitDigits, digitsVal_digitsOf, Nat.mod_eq_of_lt d.isLt]

theorem digitDigits_toDigit {a : ℕ} {w : List (Fin r)} (hw : w.length = a) :
    digitDigits r a (toDigit r a w) = w := by
  subst hw
  have h := digitsVal_lt r w
  simp only [digitDigits, toDigit, Nat.mod_eq_of_lt h]
  exact digitsOf_digitsVal w

theorem digitDigits_injective (a : ℕ) : Function.Injective (digitDigits r a) := by
  intro d e h
  rw [← toDigit_digitDigits a d, h, toDigit_digitDigits]

theorem toDigit_inj {a : ℕ} {w u : List (Fin r)} (hw : w.length = a) (hu : u.length = a)
    (h : toDigit r a w = toDigit r a u) : w = u := by
  rw [← digitDigits_toDigit hw, h, digitDigits_toDigit hu]

/-- The digits of `X` forming digit `n` of its base-`r^a` view. -/
def window (a : ℕ) (X : ℕ → Fin r) (n : ℕ) : List (Fin r) :=
  (List.range a).map fun j => X (a * n + j)

@[simp] theorem length_window (a : ℕ) (X : ℕ → Fin r) (n : ℕ) : (window a X n).length = a := by
  simp [window]

theorem baseView_eq_toDigit (a : ℕ) (X : ℕ → Fin r) (n : ℕ) :
    baseView r a X n = toDigit r a (window a X n) := by
  ext
  have h := digitsVal_lt r (window a X n)
  rw [length_window] at h
  simp only [baseView, toDigit, window] at h ⊢
  rw [Nat.mod_eq_of_lt h]

@[simp] theorem digitDigits_baseView (a : ℕ) (X : ℕ → Fin r) (n : ℕ) :
    digitDigits r a (baseView r a X n) = window a X n := by
  rw [baseView_eq_toDigit, digitDigits_toDigit (length_window a X n)]

/-! ### Computability of the digit maps -/

theorem digitsOf_eq_map (k n : ℕ) :
    digitsOf r k n = ((List.range k).reverse.map fun j =>
      (⟨n / r ^ j % r, Nat.mod_lt _ r_pos⟩ : Fin r)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, ih]

/-- Horner's rule for `digitsVal`. -/
def hornerStep (r : ℕ) (acc : ℕ) (d : Fin r) : ℕ := r * acc + d.val

theorem foldl_hornerStep (acc : ℕ) (l : List (Fin r)) :
    l.foldl (hornerStep r) acc = acc * r ^ l.length + digitsVal r l := by
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons, ih, digitsVal_cons, List.length_cons, pow_succ]
    simp only [hornerStep]
    ring

theorem digitsVal_eq_foldl (l : List (Fin r)) : digitsVal r l = l.foldl (hornerStep r) 0 := by
  rw [foldl_hornerStep]
  simp

theorem primrec_digitsVal : Primrec (digitsVal r) := by
  have hs : Primrec₂ (hornerStep r) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r) Primrec.fst)
      (Primrec.fin_val.comp Primrec.snd)).to₂
  have hf : Primrec (fun l : List (Fin r) => l.foldl (hornerStep r) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) (hs.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact hf.of_eq fun l => (digitsVal_eq_foldl l).symm

theorem primrec_toDigit (a : ℕ) : Primrec (toDigit r a) := by
  have hv : Primrec (fun w : List (Fin r) => digitsVal r w % r ^ a) :=
    Primrec.nat_mod.comp primrec_digitsVal (Primrec.const (r ^ a))
  exact Primrec.fin_val_iff.mp hv

theorem primrec_digitDigits (a : ℕ) : Primrec (digitDigits r a) := by
  let table : List (ℕ × ℕ) := (List.range a).reverse.map fun j => (j, r ^ j)
  have hdig : Primrec (fun p : ℕ × (ℕ × ℕ) => (p.1 / p.2.2 % r : ℕ)) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.const r)
  have hdig' : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      (⟨p.1 / p.2.2 % r, Nat.mod_lt _ r_pos⟩ : Fin r)) :=
    Primrec.fin_val_iff.mp hdig
  have hm : Primrec (fun n : ℕ => table.map fun p =>
      (⟨n / p.2 % r, Nat.mod_lt _ r_pos⟩ : Fin r)) :=
    Primrec.list_map (Primrec.const table) hdig'.to₂
  have hb : Primrec (fun n : ℕ => digitsOf r a n) :=
    hm.of_eq fun n => by simp [table, digitsOf_eq_map, List.map_map, Function.comp_def]
  exact hb.comp Primrec.fin_val

/-! ### Grouping and flattening -/

/-- Flatten a word of base-`r^a` digits into its base-`r` digits. -/
def unpack (r a : ℕ) [NeZero r] (v : List (Fin (r ^ a))) : List (Fin r) :=
  (v.map (digitDigits r a)).flatten

/-- Group a word of base-`r` digits into complete base-`r^a` digits; an unfinished
last digit is omitted. -/
def pack (r a : ℕ) [NeZero r] (v : List (Fin r)) : List (Fin (r ^ a)) :=
  (List.range (v.length / a)).map fun k => toDigit r a ((v.drop (a * k)).take a)

variable {a : ℕ}

@[simp] theorem unpack_nil : unpack r a [] = [] := rfl

@[simp] theorem unpack_cons (d : Fin (r ^ a)) (v : List (Fin (r ^ a))) :
    unpack r a (d :: v) = digitDigits r a d ++ unpack r a v := rfl

theorem unpack_append (v w : List (Fin (r ^ a))) :
    unpack r a (v ++ w) = unpack r a v ++ unpack r a w := by
  simp [unpack]

@[simp] theorem unpack_snoc (v : List (Fin (r ^ a))) (d : Fin (r ^ a)) :
    unpack r a (v ++ [d]) = unpack r a v ++ digitDigits r a d := by
  simp [unpack]

@[simp] theorem length_unpack (v : List (Fin (r ^ a))) :
    (unpack r a v).length = a * v.length := by
  induction v with
  | nil => rfl
  | cons d v ih => simp only [unpack_cons, List.length_append, length_digitDigits, ih,
      List.length_cons]; ring

@[simp] theorem length_pack (v : List (Fin r)) : (pack r a v).length = v.length / a := by
  simp [pack]

theorem take_drop_unpack_append (v : List (Fin (r ^ a))) (w : List (Fin r)) {k : ℕ}
    (hk : k < v.length) :
    ((unpack r a v ++ w).drop (a * k)).take a = digitDigits r a (v[k]'hk) := by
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
      rw [show a * (k + 1) = (digitDigits r a d).length + a * k by simp; ring,
        ← List.drop_drop, List.drop_left]
      exact ih hk'

theorem drop_unpack_append (v : List (Fin (r ^ a))) (w : List (Fin r)) (k : ℕ) :
    (unpack r a v ++ w).drop (a * v.length + k) = w.drop k := by
  rw [← List.drop_drop, ← length_unpack, List.drop_left]

/-- Packing a word that starts with complete digits. -/
theorem pack_unpack_append (ha : 0 < a) (v : List (Fin (r ^ a))) (w : List (Fin r)) :
    pack r a (unpack r a v ++ w) = v ++ pack r a w := by
  apply List.ext_getElem
  · simp only [length_pack, List.length_append, length_unpack]
    rw [Nat.mul_add_div ha]
  · intro k hk₁ hk₂
    simp only [pack, List.getElem_map, List.getElem_range]
    by_cases hk : k < v.length
    · rw [List.getElem_append_left hk, take_drop_unpack_append v w hk, toDigit_digitDigits]
    · push Not at hk
      have hk' : k - v.length < (pack r a w).length := by
        rw [length_pack]
        simp only [List.length_append, length_pack] at hk₂
        omega
      rw [List.getElem_append_right hk]
      simp only [pack, List.getElem_map, List.getElem_range]
      congr 2
      rw [show a * k = a * v.length + a * (k - v.length) by
        rw [← Nat.mul_add]; congr 1; omega, drop_unpack_append]

@[simp] theorem pack_nil : pack r a [] = [] := by simp [pack]

theorem pack_of_length_lt {w : List (Fin r)} (hw : w.length < a) : pack r a w = [] := by
  simp [pack, Nat.div_eq_of_lt hw]

theorem pack_of_length_eq (ha : 0 < a) {w : List (Fin r)} (hw : w.length = a) :
    pack r a w = [toDigit r a w] := by
  apply List.ext_getElem
  · simp [hw, Nat.div_self ha]
  · intro k hk₁ hk₂
    have hk : k = 0 := by simpa using hk₂
    subst hk
    simp [pack, List.take_of_length_le (le_of_eq hw)]

@[simp] theorem pack_unpack (ha : 0 < a) (v : List (Fin (r ^ a))) :
    pack r a (unpack r a v) = v := by
  simpa using pack_unpack_append ha v []

theorem pack_unpack_append_short (ha : 0 < a) (v : List (Fin (r ^ a))) {w : List (Fin r)}
    (hw : w.length < a) : pack r a (unpack r a v ++ w) = v := by
  rw [pack_unpack_append ha, pack_of_length_lt hw, List.append_nil]

theorem pack_unpack_append_digit (ha : 0 < a) (v : List (Fin (r ^ a))) {w : List (Fin r)}
    (hw : w.length = a) : pack r a (unpack r a v ++ w) = v ++ [toDigit r a w] := by
  rw [pack_unpack_append ha, pack_of_length_eq ha hw]

theorem pack_unpack_append_digitDigits (ha : 0 < a) (v : List (Fin (r ^ a)))
    (d : Fin (r ^ a)) :
    pack r a (unpack r a v ++ digitDigits r a d) = v ++ [d] := by
  rw [pack_unpack_append_digit ha v (length_digitDigits a d), toDigit_digitDigits]

theorem take_unpack (v : List (Fin (r ^ a))) (n : ℕ) :
    (unpack r a v).take (a * n) = unpack r a (v.take n) := by
  induction v generalizing n with
  | nil => simp
  | cons d v ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show a * (n + 1) = (digitDigits r a d).length + a * n by simp; ring, unpack_cons,
        List.take_append, List.take_of_length_le (by simp), Nat.add_sub_cancel_left, ih,
        List.take_succ_cons, unpack_cons]

theorem pack_take (ha : 0 < a) (v : List (Fin r)) (n : ℕ) :
    pack r a (v.take n) = (pack r a v).take (n / a) := by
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

/-- Every word is a sequence of complete digits followed by a short remainder. -/
theorem exists_unpack_append (ha : 0 < a) (v : List (Fin r)) :
    ∃ u w, v = unpack r a u ++ w ∧ w.length < a := by
  suffices h : ∀ n (v : List (Fin r)), v.length = n →
      ∃ u w, v = unpack r a u ++ w ∧ w.length < a from h _ v rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih v hv
  by_cases hlt : v.length < a
  · exact ⟨[], v, by simp, hlt⟩
  · push Not at hlt
    obtain ⟨u, w, hy, hw⟩ := ih (v.drop a).length (by simp; omega) (v.drop a) rfl
    refine ⟨toDigit r a (v.take a) :: u, w, ?_, hw⟩
    rw [unpack_cons, digitDigits_toDigit (by simp; omega), List.append_assoc, ← hy,
      List.take_append_drop]

theorem computable_unpack (a : ℕ) : Computable (unpack r a) :=
  (Primrec.list_flatten.comp
    (Primrec.list_map Primrec.id ((primrec_digitDigits a).comp Primrec.snd).to₂)).to_comp

theorem computable_pack (a : ℕ) : Computable (pack r a) := by
  have hf : Primrec (fun p : List (Fin r) × ℕ => toDigit r a ((p.1.drop (a * p.2)).take a)) :=
    (primrec_toDigit a).comp (Primrec.list_take.comp (Primrec.const a)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.snd) Primrec.fst))
  exact (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const a))) hf.to₂).to_comp

/-! ### Words of a fixed length -/

/-- All words of length `n` over `Fin r`. -/
def words (r : ℕ) : ℕ → List (List (Fin r))
  | 0 => [[]]
  | n + 1 => ((List.finRange r).map fun d => (words r n).map (d :: ·)).flatten

theorem mem_words_iff (n : ℕ) (w : List (Fin r)) : w ∈ words r n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [words, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨l, ⟨d, rfl⟩, hl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      simp [(ih u).mp hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons d u =>
        exact ⟨_, ⟨d, rfl⟩, List.mem_map.mpr ⟨u, (ih u).mpr (by simpa using hw), rfl⟩⟩

theorem nodup_words (n : ℕ) : (words r n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words]
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl
      exact ih.map (fun _ _ h => List.cons.inj h |>.2)
    · rw [List.pairwise_map]
      apply (List.nodup_finRange r).pairwise_of_forall_ne
      intro d _ e _ hde
      rw [List.disjoint_iff_ne]
      intro s hs t ht hst
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hs
      obtain ⟨w, _, hw⟩ := List.mem_map.mp ht
      rw [← hu, ← hw] at hst
      exact hde (List.cons.inj hst).1

@[simp] theorem length_words (n : ℕ) : (words r n).length = r ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.length_flatten, List.map_map, Function.comp_def, List.length_map, ih]
    rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, pow_succ]
    ring

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin r) → M) :
    ((words r (n + 1)).map f).sum = ∑ d : Fin r, ((words r n).map fun w => f (d :: w)).sum := by
  simp only [words, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem computable_words : Computable (words r) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × List (List (Fin r))) =>
      ((List.finRange r).map fun d => p.2.map (d :: ·)).flatten) := by
    have hm : Primrec (fun l : List (List (Fin r)) =>
        ((List.finRange r).map fun d => l.map (d :: ·)).flatten) :=
      Primrec.list_flatten.comp (Primrec.list_map (Primrec.const (List.finRange r))
        (Primrec.list_map Primrec.fst
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
    exact (hm.to_comp.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const [[]]) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq, Nat.rec_add_one] at ih ⊢
    rw [ih]
    rfl

theorem nodup_map_toDigit_words (a : ℕ) : ((words r a).map (toDigit r a)).Nodup := by
  apply List.Nodup.map_on _ (nodup_words a)
  intro w hw u hu h
  exact toDigit_inj ((mem_words_iff a w).mp hw) ((mem_words_iff a u).mp hu) h

theorem toFinset_map_toDigit_words (a : ℕ) :
    ((words r a).map (toDigit r a)).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro d
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨digitDigits r a d, (mem_words_iff a _).mpr (length_digitDigits a d),
    toDigit_digitDigits a d⟩

/-- A sum over all base-`r^a` digits is a sum over all words of `a` base-`r` digits. -/
theorem sum_fin_eq_sum_words {M : Type*} [AddCommMonoid M] (a : ℕ) (g : Fin (r ^ a) → M) :
    ∑ d : Fin (r ^ a), g d = ((words r a).map fun w => g (toDigit r a w)).sum := by
  rw [← toFinset_map_toDigit_words a, List.sum_toFinset _ (nodup_map_toDigit_words a),
    List.map_map]
  rfl

theorem sum_words_eq_sum_fin {M : Type*} [AddCommMonoid M] (a : ℕ) (f : List (Fin r) → M) :
    ((words r a).map f).sum = ∑ d : Fin (r ^ a), f (digitDigits r a d) := by
  rw [sum_fin_eq_sum_words]
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [digitDigits_toDigit ((mem_words_iff a w).mp hw)]

end KLGen
