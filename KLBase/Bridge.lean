module

public import KLBase.QAry
public import KLBase.Digits
public import KLBase.BlockRespecting
public import Klr.ComputableRational
public import Klr.PoolAdviceComputable

/-!
# Base-`2^a` KL randomness is block-respecting binary KL randomness

A strategy over the alphabet `Fin (2^a)` is simulated by a binary strategy
that reads the `a` bits of each digit consecutively and splits the
`2^a`-way bet into `a` successive conditional binary bets. Conversely a
block-respecting binary strategy, observed only at complete digits, is a
strategy over `Fin (2^a)`; between digits its capital can grow at most by a
factor `2^(a-1)`, so success is preserved in both directions.
-/

@[expose] public section

namespace KLBase

open Klr Klr.SparseSearch

variable {a : ℕ}

/-! ### Arithmetic of positions inside a digit -/

/-- The number of bits needed to complete the current digit. -/
def rest (a n : ℕ) : ℕ := (a - n % a) % a

theorem rest_mul_add (ha : 0 < a) (m j : ℕ) (hj : j < a) :
    rest a (a * m + j) = if j = 0 then 0 else a - j := by
  unfold rest
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  split_ifs with h
  · subst h; simp
  · exact Nat.mod_eq_of_lt (by omega)

theorem rest_succ_mul_add (ha : 0 < a) (m j : ℕ) (hj : j < a) :
    rest a (a * m + j + 1) + 1 = a - j := by
  unfold rest
  rw [Nat.add_assoc, Nat.mul_add_mod]
  by_cases h : j + 1 < a
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : j + 1 = a := by omega
    rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    omega

/-! ### Scans over `Fin (2^a)` as block-respecting binary scans -/

namespace ScanRule

/-- Read each digit query as `a` consecutive bit queries. -/
def toBinary (ha : 0 < a) (π : ScanRule (2 ^ a)) : Klr.ScanRule where
  query v := a * π.query (pack a v) + v.length % a
  computable_query :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const a)
        (π.computable_query.comp (computable_pack a)))
      (Primrec.nat_mod.to_comp.comp Computable.list_length (Computable.const a))
  fresh := by
    intro v n hn he
    simp only [List.length_take, Nat.min_eq_left hn.le, pack_take ha] at he
    obtain ⟨hq, hm⟩ := mul_add_lt_inj (Nat.mod_lt _ ha) (Nat.mod_lt _ ha) he
    have hl : n / a < (pack a v).length := by
      rw [length_pack]
      exact div_lt_div_of_lt_of_mod_eq hn hm
    exact π.fresh (pack a v) (n / a) hl hq

theorem toBinary_query_unpack_append (ha : 0 < a) (π : ScanRule (2 ^ a))
    (v : List (Fin (2 ^ a))) {w : List Bool} (hw : w.length < a) :
    (π.toBinary ha).query (unpack a v ++ w) = a * π.query v + w.length := by
  change a * π.query (pack a (unpack a v ++ w)) + (unpack a v ++ w).length % a = _
  rw [pack_unpack_append_short ha v hw]
  simp [Nat.mod_eq_of_lt hw]

theorem toBinary_blockRespecting (ha : 0 < a) (π : ScanRule (2 ^ a)) :
    BlockRespecting a (π.toBinary ha) := by
  intro v hv
  obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha v
  have hw0 : w.length = 0 := by
    simp only [List.length_append, length_unpack, Nat.mul_add_mod, Nat.mod_eq_of_lt hw] at hv
    exact hv
  have : w = [] := List.eq_nil_of_length_eq_zero hw0
  subst this
  simp only [List.append_nil]
  refine ⟨?_, fun x hx => ?_⟩
  · have := π.toBinary_query_unpack_append ha u (w := []) ha
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at this
    rw [this, Nat.mul_mod_right]
  · rw [π.toBinary_query_unpack_append ha u hx]
    have := π.toBinary_query_unpack_append ha u (w := []) ha
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at this
    rw [this]

theorem toBinary_transcript_digit (ha : 0 < a) (π : ScanRule (2 ^ a)) (X : Cantor) (n : ℕ)
    (hn : (π.toBinary ha).transcript X (a * n) = unpack a (π.transcript (baseView a X) n))
    (j : ℕ) (hj : j ≤ a) :
    (π.toBinary ha).transcript X (a * n + j) =
      unpack a (π.transcript (baseView a X) n) ++
        (List.range j).map fun i => X (a * π.query (π.transcript (baseView a X) n) + i) := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [← Nat.add_assoc, Klr.ScanRule.transcript_succ, ih (by omega),
      π.toBinary_query_unpack_append ha _ (by simp; omega)]
    simp [List.range_succ]

theorem toBinary_transcript (ha : 0 < a) (π : ScanRule (2 ^ a)) (X : Cantor) (n : ℕ) :
    (π.toBinary ha).transcript X (a * n) = unpack a (π.transcript (baseView a X) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := π.toBinary_transcript_digit ha X n ih a le_rfl
    rw [show a * (n + 1) = a * n + a by ring, h, transcript_succ, unpack_snoc,
      digitBits_baseView]
    rfl

end ScanRule

/-! ### Splitting a fair bet over `Fin (2^a)` into binary bets -/

/-- The conditional capital given the bits of the current unfinished digit. -/
noncomputable def splitValue (a : ℕ) {α : Type*} [DivisionRing α]
    (d : List (Fin (2 ^ a)) → α) (v : List Bool) : α :=
  ((words (rest a v.length)).map fun w => d (pack a (v ++ w))).sum / 2 ^ rest a v.length

theorem splitValue_unpack (ha : 0 < a) {α : Type*} [DivisionRing α]
    (d : List (Fin (2 ^ a)) → α) (u : List (Fin (2 ^ a))) :
    splitValue a d (unpack a u) = d u := by
  have hr : rest a (a * u.length) = 0 := by
    rw [← Nat.add_zero (a * u.length), rest_mul_add ha _ _ ha]
    simp
  simp [splitValue, length_unpack, hr, words, pack_unpack ha]

theorem splitValue_nonneg (d : List (Fin (2 ^ a)) → ℝ) (hd : ∀ v, 0 ≤ d v) (v : List Bool) :
    0 ≤ splitValue a d v := by
  unfold splitValue
  apply div_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact hd _

theorem splitValue_fair (ha : 0 < a) (d : CapitalProcess (2 ^ a)) (v : List Bool) :
    splitValue a d.value (v ++ [false]) + splitValue a d.value (v ++ [true]) =
      2 * splitValue a d.value v := by
  obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha v
  have hlen : (unpack a u ++ w).length = a * u.length + w.length := by simp
  have hlen' (b : Bool) : (unpack a u ++ w ++ [b]).length = a * u.length + w.length + 1 := by
    rw [List.length_append, List.length_append, length_unpack, List.length_singleton]
  have hr' : rest a (a * u.length + w.length + 1) + 1 = a - w.length :=
    rest_succ_mul_add ha _ _ hw
  set r := rest a (a * u.length + w.length + 1) with hr
  have hsum : ((words (r + 1)).map fun x => d.value (pack a (unpack a u ++ w ++ x))).sum =
      2 ^ r * (splitValue a d.value (unpack a u ++ w ++ [false]) +
        splitValue a d.value (unpack a u ++ w ++ [true])) := by
    rw [sum_words_succ]
    simp only [splitValue, hlen', ← hr]
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases hw0 : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero hw0
    subst this
    simp only [List.length_nil, Nat.sub_zero] at hr'
    simp only [List.append_nil] at hsum ⊢
    rw [splitValue_unpack ha]
    rw [hr'] at hsum
    have hfair : ((words a).map fun x => d.value (pack a (unpack a u ++ x))).sum =
        2 ^ a * d.value u := by
      rw [sum_words_eq_sum_fin a (fun x => d.value (pack a (unpack a u ++ x)))]
      simp only [pack_unpack_append_digitBits ha u]
      rw [d.fair u]
      push_cast
      ring
    rw [hfair] at hsum
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    have h2a : (2 : ℝ) ^ a = 2 ^ r * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h2a] at hsum
    have := mul_left_cancel₀ h2 (hsum.symm.trans
      (show (2 : ℝ) ^ r * 2 * d.value u = 2 ^ r * (2 * d.value u) by ring))
    linarith
  · have hrv : rest a (unpack a u ++ w).length = r + 1 := by
      rw [hlen, rest_mul_add ha _ _ hw, ite_eq_right_iff.mpr (fun h => absurd h hw0)]
      omega
    have hv : splitValue a d.value (unpack a u ++ w) =
        ((words (r + 1)).map fun x => d.value (pack a (unpack a u ++ w ++ x))).sum /
          2 ^ (r + 1) := by
      simp only [splitValue, hrv]
    rw [hv, hsum, pow_succ]
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp

namespace CapitalProcess

/-- The binary capital process of a base-`2^a` capital process. -/
noncomputable def toBinary (ha : 0 < a) (d : CapitalProcess (2 ^ a)) : Klr.CapitalProcess where
  value := splitValue a d.value
  initial := by
    simpa [unpack] using (splitValue_unpack ha d.value []).trans d.initial
  nonneg := splitValue_nonneg d.value d.nonneg
  fair := splitValue_fair ha d

@[simp] theorem toBinary_value_unpack (ha : 0 < a) (d : CapitalProcess (2 ^ a))
    (u : List (Fin (2 ^ a))) : (d.toBinary ha).value (unpack a u) = d.value u :=
  splitValue_unpack ha d.value u

end CapitalProcess

theorem splitValue_rat_cast (q : List (Fin (2 ^ a)) → ℚ) (v : List Bool) :
    ((splitValue a q v : ℚ) : ℝ) = splitValue a (fun u => (q u : ℝ)) v := by
  simp [splitValue, Rat.cast_list_sum, List.map_map, Function.comp_def]

theorem computable_splitValue {r : List (Fin (2 ^ a)) → ℕ → ℚ}
    (hr : Computable (fun p : List (Fin (2 ^ a)) × ℕ => r p.1 p.2)) :
    Computable (fun p : List Bool × ℕ => splitValue a (fun u => r u p.2) p.1) := by
  have hlen : Computable (fun p : List Bool × ℕ => rest a p.1.length) := by
    unfold rest
    exact Primrec.nat_mod.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (Computable.const a)
        (Primrec.nat_mod.to_comp.comp (Computable.list_length.comp Computable.fst)
          (Computable.const a))) (Computable.const a)
  have hterm : Computable₂ (fun (p : List Bool × ℕ) (w : List Bool) =>
      r (pack a (p.1 ++ w)) p.2) :=
    (hr.comp (((computable_pack a).comp (Computable.list_append.comp
      (Computable.fst.comp Computable.fst) Computable.snd)).pair
        (Computable.snd.comp Computable.fst))).to₂
  have hs := PoolAdvice.computable_list_sum (computable_words.comp hlen) hterm
  have hd : Computable (fun p : List Bool × ℕ => (2 : ℚ) ^ rest a p.1.length) := by
    apply (RationalComputability.primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp (computable_words.comp hlen))).of_eq
    intro p
    simp only [PoolAdvice.length_words, Nat.cast_pow, Nat.cast_ofNat]
  exact (RationalComputability.primrec_rat_div.to_comp.comp hs hd).of_eq fun p => rfl

theorem abs_sum_map_sub_le {β : Type*} (l : List β) (f g : β → ℝ) (ε : ℝ)
    (h : ∀ x ∈ l, |f x - g x| ≤ ε) :
    |(l.map f).sum - (l.map g).sum| ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    calc |f x + (l.map f).sum - (g x + (l.map g).sum)|
        = |(f x - g x) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ |f x - g x| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ ε + l.length * ε := add_le_add hx hl
      _ = ((l.length + 1 : ℕ) : ℝ) * ε := by push_cast; ring

theorem ComputableRealCapital.toBinary {d : List (Fin (2 ^ a)) → ℝ}
    (hd : ComputableRealCapital d) : Klr.ComputableRealCapital (splitValue a d) := by
  obtain ⟨r, hr, herr⟩ := hd
  refine ⟨fun v n => splitValue a (fun u => r u n) v, ?_, ?_⟩
  · exact RationalComputability.primrec_rat_numDen.to_comp.comp
      (computable_splitValue (RationalComputability.computable_rat_of_numDen hr))
  · intro v n
    rw [splitValue_rat_cast]
    unfold splitValue
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _),
      div_le_iff₀ (by positivity)]
    have h := abs_sum_map_sub_le (words (rest a v.length))
      (fun w => (r (pack a (v ++ w)) n : ℝ)) (fun w => d (pack a (v ++ w))) ((1 / 2 : ℝ) ^ n)
      (fun w _ => herr _ n)
    rw [length_words] at h
    push_cast at h
    linarith

namespace Strategy

/-- The block-respecting binary simulation of a base-`2^a` strategy. -/
noncomputable def toBinary (ha : 0 < a) (s : Strategy (2 ^ a)) : Klr.BettingStrategy where
  scan := s.scan.toBinary ha
  capital := s.capital.toBinary ha
  computable_capital := s.computable_capital.toBinary

theorem toBinary_blockRespecting (ha : 0 < a) (s : Strategy (2 ^ a)) :
    BlockRespecting a (s.toBinary ha).scan :=
  s.scan.toBinary_blockRespecting ha

theorem toBinary_succeeds (ha : 0 < a) (s : Strategy (2 ^ a)) {X : Cantor}
    (hs : s.Succeeds (baseView a X)) : (s.toBinary ha).Succeeds X := by
  intro bound
  obtain ⟨n, hn⟩ := hs bound
  refine ⟨a * n, ?_⟩
  change bound < (s.capital.toBinary ha).value ((s.scan.toBinary ha).transcript X (a * n))
  rw [ScanRule.toBinary_transcript, CapitalProcess.toBinary_value_unpack]
  exact hn

end Strategy

/-! ### Block-respecting binary strategies as base-`2^a` strategies -/

/-- A block-respecting binary scan observed at complete digits. -/
def ofBinaryScan (ha : 0 < a) (π : Klr.ScanRule) (hπ : BlockRespecting a π) :
    ScanRule (2 ^ a) where
  query v := π.query (unpack a v) / a
  computable_query := Primrec.nat_div.to_comp.comp
    (π.computable_query.comp (computable_unpack a)) (Computable.const a)
  fresh := by
    intro v n hn he
    have h₁ := (hπ (unpack a (v.take n)) (by simp [Nat.mul_mod_right])).1
    have h₂ := (hπ (unpack a v) (by simp [Nat.mul_mod_right])).1
    have hq : π.query (unpack a (v.take n)) = π.query (unpack a v) := by
      have e1 := Nat.div_add_mod (π.query (unpack a (v.take n))) a
      have e2 := Nat.div_add_mod (π.query (unpack a v)) a
      change π.query (unpack a (v.take n)) / a = π.query (unpack a v) / a at he
      rw [he, h₁] at e1
      rw [h₂] at e2
      omega
    have hl : a * n < (unpack a v).length := by
      rw [length_unpack]
      exact Nat.mul_lt_mul_of_pos_left hn ha
    apply π.fresh (unpack a v) (a * n) hl
    rwa [take_unpack]

theorem ofBinaryScan_transcript (ha : 0 < a) (π : Klr.ScanRule) (hπ : BlockRespecting a π)
    (X : Cantor) (n : ℕ) :
    π.transcript X (a * n) = unpack a ((ofBinaryScan ha π hπ).transcript (baseView a X) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    set v := (ofBinaryScan ha π hπ).transcript (baseView a X) n with hv
    have hlen : (unpack a v).length % a = 0 := by simp [Nat.mul_mod_right]
    obtain ⟨h0, hblock⟩ := hπ (unpack a v) hlen
    have inner : ∀ j ≤ a, π.transcript X (a * n + j) =
        unpack a v ++ (List.range j).map fun i => X (π.query (unpack a v) + i) := by
      intro j hj
      induction j with
      | zero => simpa using ih
      | succ j ihj =>
        rw [← Nat.add_assoc, Klr.ScanRule.transcript_succ, ihj (by omega),
          hblock _ (by simp; omega)]
        simp [List.range_succ]
    have hq : a * (π.query (unpack a v) / a) = π.query (unpack a v) := by
      have := Nat.div_add_mod (π.query (unpack a v)) a
      omega
    rw [show a * (n + 1) = a * n + a by ring, inner a le_rfl, KLBase.ScanRule.transcript_succ,
      unpack_snoc, digitBits_baseView]
    congr 1
    simp only [window]
    change _ = (List.range a).map fun j => X (a * (π.query (unpack a v) / a) + j)
    rw [hq]

/-- A binary capital process observed at complete digits. -/
noncomputable def ofBinaryCapital (d : Klr.CapitalProcess) : CapitalProcess (2 ^ a) where
  value v := d.value (unpack a v)
  initial := d.initial
  nonneg v := d.nonneg _
  fair v := by
    simp only [unpack_snoc]
    rw [← sum_words_eq_sum_fin a (fun w => d.value (unpack a v ++ w)), sum_words_capital]
    push_cast
    ring

theorem computableRealCapital_ofBinary {d : List Bool → ℝ}
    (hd : Klr.ComputableRealCapital d) :
    ComputableRealCapital (fun v : List (Fin (2 ^ a)) => d (unpack a v)) := by
  obtain ⟨r, hr, herr⟩ := hd
  refine ⟨fun v n => r (unpack a v) n, ?_, fun v n => herr (unpack a v) n⟩
  have hp := ((computable_unpack a).comp (Computable.fst (α := List (Fin (2 ^ a))) (β := ℕ))).pair
    (Computable.snd (α := List (Fin (2 ^ a))) (β := ℕ))
  exact (hr.comp hp).of_eq fun _ => rfl

/-- The base-`2^a` strategy of a block-respecting binary strategy. -/
noncomputable def ofBinary (ha : 0 < a) (s : Klr.BettingStrategy)
    (hs : BlockRespecting a s.scan) : Strategy (2 ^ a) where
  scan := ofBinaryScan ha s.scan hs
  capital := ofBinaryCapital s.capital
  computable_capital := computableRealCapital_ofBinary s.computable_capital

theorem capital_transcript_add_le (s : Klr.BettingStrategy) (X : Cantor) (m j : ℕ) :
    s.capital.value (s.scan.transcript X (m + j)) ≤
      2 ^ j * s.capital.value (s.scan.transcript X m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Klr.ScanRule.transcript_succ]
    calc s.capital.value (s.scan.transcript X (m + j) ++ _)
        ≤ 2 * s.capital.value (s.scan.transcript X (m + j)) := s.capital.successor_le _ _
      _ ≤ 2 * (2 ^ j * s.capital.value (s.scan.transcript X m)) := by gcongr
      _ = 2 ^ (j + 1) * s.capital.value (s.scan.transcript X m) := by ring

/-- Unbounded capital is already unbounded at the ends of complete digits. -/
theorem succeeds_iff_blocks (ha : 0 < a) (s : Klr.BettingStrategy) (X : Cantor) :
    s.Succeeds X ↔ ∀ bound : ℝ, ∃ n,
      bound < s.capital.value (s.scan.transcript X (a * n)) := by
  constructor
  · intro hs bound
    obtain ⟨t, ht⟩ := hs (2 ^ a * max bound 0)
    refine ⟨t / a, ?_⟩
    have hmax := le_max_left bound (0 : ℝ)
    have hnonneg := le_max_right bound (0 : ℝ)
    have htdec : t = a * (t / a) + t % a := (Nat.div_add_mod t a).symm
    have hle := capital_transcript_add_le s X (a * (t / a)) (t % a)
    rw [← htdec] at hle
    have hpow : (2 : ℝ) ^ (t % a) ≤ 2 ^ a :=
      pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ ha).le
    have hcap := s.capital.nonneg (s.scan.transcript X (a * (t / a)))
    by_contra hcon
    push Not at hcon
    have : s.capital.value (s.scan.transcript X t) ≤ 2 ^ a * max bound 0 := by
      calc s.capital.value (s.scan.transcript X t)
          ≤ 2 ^ (t % a) * s.capital.value (s.scan.transcript X (a * (t / a))) := hle
        _ ≤ 2 ^ a * s.capital.value (s.scan.transcript X (a * (t / a))) := by gcongr
        _ ≤ 2 ^ a * max bound 0 := by gcongr; exact hcon.trans hmax
    linarith
  · intro hs bound
    obtain ⟨n, hn⟩ := hs bound
    exact ⟨a * n, hn⟩

theorem ofBinary_succeeds_iff (ha : 0 < a) (s : Klr.BettingStrategy)
    (hs : BlockRespecting a s.scan) (X : Cantor) :
    (ofBinary ha s hs).Succeeds (baseView a X) ↔ s.Succeeds X := by
  rw [succeeds_iff_blocks ha]
  change (∀ bound : ℝ, ∃ n, bound < s.capital.value
    (unpack a ((ofBinaryScan ha s.scan hs).transcript (baseView a X) n))) ↔ _
  simp only [ofBinaryScan_transcript ha s.scan hs X]

/-- **Bridge.** KL randomness of the base-`2^a` view is exactly resistance to
block-respecting binary strategies. -/
theorem klRandom_baseView_iff (ha : 0 < a) (X : Cantor) :
    KLRandom (2 ^ a) (baseView a X) ↔ BlockRespectingRandom a X := by
  constructor
  · intro hX s hs hsucc
    exact hX (ofBinary ha s hs) ((ofBinary_succeeds_iff ha s hs X).mpr hsucc)
  · intro hX s hsucc
    exact hX (s.toBinary ha) (s.toBinary_blockRespecting ha) (s.toBinary_succeeds ha hsucc)

end KLBase
