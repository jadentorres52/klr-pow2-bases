module

public import Klr.PoolQuery
public import Klr.PairRespecting

/-!
# Binary scans that read whole blocks of `a` consecutive positions

A block-respecting scan starts a block at a multiple of `a` whenever the
number of answers read so far is a multiple of `a`, and then reads the rest
of that block in increasing order, whatever the answers are. These are
exactly the binary simulations of strategies over the alphabet `Fin (2^a)`
(see `KLBase.Bridge`).
-/

@[expose] public section

namespace KLBase

open Klr

/-- A binary scan reading whole aligned blocks of `a` consecutive positions. -/
def BlockRespecting (a : ℕ) (π : Klr.ScanRule) : Prop :=
  ∀ v : List Bool, v.length % a = 0 →
    π.query v % a = 0 ∧ ∀ w : List Bool, w.length < a → π.query (v ++ w) = π.query v + w.length

/-- Resistance to every binary strategy whose scan is block-respecting. -/
def BlockRespectingRandom (a : ℕ) (X : Cantor) : Prop :=
  ∀ s : BettingStrategy, BlockRespecting a s.scan → ¬s.Succeeds X

theorem blockRespecting_one (π : Klr.ScanRule) : BlockRespecting 1 π := by
  intro v _
  refine ⟨Nat.mod_one _, fun w hw => ?_⟩
  have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  simp

theorem blockRespecting_monotone (a : ℕ) : BlockRespecting a ScanRule.monotone := by
  intro v hv
  refine ⟨hv, fun w _ => ?_⟩
  simp [ScanRule.monotone]

theorem blockRespectingRandom_one_iff (X : Cantor) :
    BlockRespectingRandom 1 X ↔ KolmogorovLovelandRandom X :=
  ⟨fun h s => h s (blockRespecting_one s.scan), fun h s _ => h s⟩

theorem blockRespecting_two_iff (π : Klr.ScanRule) :
    BlockRespecting 2 π ↔ π.PairRespecting := by
  constructor
  · intro h v hv
    refine ⟨(h v hv).1, fun b => ?_⟩
    simpa using (h v hv).2 [b] (by simp)
  · intro h v hv
    refine ⟨(h v hv).1, fun w hw => ?_⟩
    match w, hw with
    | [], _ => simp
    | [b], _ => simpa using (h v hv).2 b

theorem blockRespectingRandom_two_iff (X : Cantor) :
    BlockRespectingRandom 2 X ↔ PairRespectingRandom X := by
  unfold BlockRespectingRandom PairRespectingRandom BettingStrategy.PairRespecting
  simp only [blockRespecting_two_iff]

/-- Reading aligned blocks of length `c` is reading aligned blocks of any
length `a` dividing `c`. -/
theorem BlockRespecting.of_dvd {a c : ℕ} (hc : 0 < c) (hac : a ∣ c) {π : Klr.ScanRule}
    (h : BlockRespecting c π) : BlockRespecting a π := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hac hc
  intro v hv
  let u := v.take (c * (v.length / c))
  let x := v.drop (c * (v.length / c))
  have huv : u ++ x = v := List.take_append_drop _ _
  have hdiv := Nat.div_add_mod v.length c
  have hu : u.length = c * (v.length / c) := by
    simp only [u, List.length_take]
    exact Nat.min_eq_left (by omega)
  have hx : x.length = v.length % c := by
    simp only [x, List.length_drop]
    omega
  have hum : u.length % c = 0 := by rw [hu]; exact Nat.mul_mod_right _ _
  have hxa : x.length % a = 0 := by
    rw [hx, Nat.mod_mod_of_dvd _ hac]
    exact hv
  have hxlt : x.length < c := by rw [hx]; exact Nat.mod_lt _ hc
  obtain ⟨hq, hblock⟩ := h u hum
  have hqv : π.query v = π.query u + x.length := by
    rw [← huv]
    exact hblock x hxlt
  have hxc : x.length + a ≤ c := by
    obtain ⟨k, hk⟩ := hac
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hxa
    rw [hk] at hxlt ⊢
    rw [hm] at hxlt ⊢
    have : m < k := Nat.lt_of_mul_lt_mul_left hxlt
    have : a * m + a = a * (m + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_left a this
  refine ⟨?_, fun w hw => ?_⟩
  · rw [hqv]
    have h1 : π.query u % a = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero hq).trans' hac)
    omega
  · rw [hqv, ← huv, List.append_assoc, hblock (x ++ w) (by simp; omega)]
    simp only [List.length_append]
    omega

theorem BlockRespectingRandom.of_dvd {a c : ℕ} (hc : 0 < c) (hac : a ∣ c) {X : Cantor}
    (h : BlockRespectingRandom a X) : BlockRespectingRandom c X :=
  fun s hs => h s (hs.of_dvd hc hac)

theorem BlockRespectingRandom.of_kolmogorovLovelandRandom (a : ℕ) {X : Cantor}
    (h : KolmogorovLovelandRandom X) : BlockRespectingRandom a X :=
  fun s _ => h s

/-! ### Eventual reads respect blocks -/

theorem inputPrefix_add (Z : Cantor) (t j : ℕ) :
    ScanRule.inputPrefix Z (t + j) =
      ScanRule.inputPrefix Z t ++ (List.range j).map fun i => Z (t + i) := by
  simp [ScanRule.inputPrefix, List.range_add, List.map_map, Function.comp_def]

namespace BlockRespecting

variable {a : ℕ} {π : Klr.ScanRule}

theorem query_inputPrefix (h : BlockRespecting a π) (ha : 0 < a) (Z : Cantor) (t : ℕ) :
    π.query (ScanRule.inputPrefix Z (a * (t / a))) % a = 0 ∧
      π.query (ScanRule.inputPrefix Z t) =
        π.query (ScanRule.inputPrefix Z (a * (t / a))) + t % a := by
  have hl : (ScanRule.inputPrefix Z (a * (t / a))).length % a = 0 := by
    simp [ScanRule.inputPrefix, Nat.mul_mod_right]
  obtain ⟨h0, h1⟩ := h _ hl
  refine ⟨h0, ?_⟩
  have ht : t = a * (t / a) + t % a := (Nat.div_add_mod t a).symm
  conv_lhs => rw [ht, inputPrefix_add]
  rw [h1 _ (by simp; exact Nat.mod_lt _ ha)]
  simp

/-- A block-respecting scan eventually reads a position exactly when it
eventually reads any other position of the same block. -/
theorem reads_iff (h : BlockRespecting a π) (ha : 0 < a) {k k' : ℕ} (hk : k / a = k' / a)
    (Z : Cantor) : PoolQuery.Reads π k Z ↔ PoolQuery.Reads π k' Z := by
  have key : ∀ {k k' : ℕ}, k / a = k' / a → PoolQuery.Reads π k Z → PoolQuery.Reads π k' Z := by
    intro k k' hk ⟨t, ht⟩
    obtain ⟨h0, h1⟩ := h.query_inputPrefix ha Z t
    set B := π.query (ScanRule.inputPrefix Z (a * (t / a))) with hB
    change π.query (ScanRule.inputPrefix Z t) = k at ht
    have hkB : k = B + t % a := by rw [← ht, h1]
    have hBk : B / a = k / a := by
      rw [hkB, Nat.add_div_of_dvd_right (Nat.dvd_of_mod_eq_zero h0), Nat.div_eq_of_lt
        (Nat.mod_lt _ ha), Nat.add_zero]
    have hk'B : k' = B + k' % a := by
      have := Nat.div_add_mod k' a
      have := Nat.div_add_mod B a
      rw [hk, ← hBk] at *
      omega
    refine ⟨a * (t / a) + k' % a, ?_⟩
    obtain ⟨h0', h1'⟩ := h.query_inputPrefix ha Z (a * (t / a) + k' % a)
    have hd : (a * (t / a) + k' % a) / a = t / a := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), Nat.add_zero]
    have hm : (a * (t / a) + k' % a) % a = k' % a := by
      rw [Nat.mul_add_mod, Nat.mod_mod]
    change π.query (ScanRule.inputPrefix Z (a * (t / a) + k' % a)) = k'
    rw [h1', hd, hm, ← hB, ← hk'B]
  exact ⟨key hk, key hk.symm⟩

end BlockRespecting

end KLBase
