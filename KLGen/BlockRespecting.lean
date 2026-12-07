module

public import KLBase.QAry

/-!
# Base-`r` scans that read whole blocks of `a` consecutive positions

A block-respecting scan starts a block at a multiple of `a` whenever the
number of digits read so far is a multiple of `a`, and then reads the rest of
that block in increasing order, whatever the answers are. These are exactly
the base-`r` simulations of strategies over the alphabet `Fin (r^a)`
(see `KLGen.Bridge`).
-/

@[expose] public section

namespace KLGen

open KLBase

variable {r : ℕ}

/-- A base-`r` scan reading whole aligned blocks of `a` consecutive positions. -/
def BlockRespecting (a : ℕ) (π : ScanRule r) : Prop :=
  ∀ v : List (Fin r), v.length % a = 0 →
    π.query v % a = 0 ∧ ∀ w : List (Fin r), w.length < a → π.query (v ++ w) = π.query v + w.length

/-- Resistance to every base-`r` strategy whose scan is block-respecting. -/
def BlockRespectingRandom (a : ℕ) (X : ℕ → Fin r) : Prop :=
  ∀ s : Strategy r, BlockRespecting a s.scan → ¬s.Succeeds X

theorem blockRespecting_one (π : ScanRule r) : BlockRespecting 1 π := by
  intro v _
  refine ⟨Nat.mod_one _, fun w hw => ?_⟩
  have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  simp

theorem blockRespectingRandom_one_iff (X : ℕ → Fin r) :
    BlockRespectingRandom 1 X ↔ KLRandom r X :=
  ⟨fun h s => h s (blockRespecting_one s.scan), fun h s _ => h s⟩

/-- Reading aligned blocks of length `c` is reading aligned blocks of any
length `a` dividing `c`. -/
theorem BlockRespecting.of_dvd {a c : ℕ} (hc : 0 < c) (hac : a ∣ c) {π : ScanRule r}
    (h : BlockRespecting c π) : BlockRespecting a π := by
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
    have hmk : m < k := Nat.lt_of_mul_lt_mul_left hxlt
    calc a * m + a = a * (m + 1) := by ring
      _ ≤ a * k := Nat.mul_le_mul_left a hmk
  refine ⟨?_, fun w hw => ?_⟩
  · have h1 : π.query u % a = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans hac (Nat.dvd_of_mod_eq_zero hq))
    rw [hqv, Nat.add_mod, h1, hxa]
    simp
  · rw [hqv, ← huv, List.append_assoc, hblock (x ++ w) (by simp; omega)]
    simp only [List.length_append]
    omega

theorem BlockRespectingRandom.of_dvd {a c : ℕ} (hc : 0 < c) (hac : a ∣ c) {X : ℕ → Fin r}
    (h : BlockRespectingRandom a X) : BlockRespectingRandom c X :=
  fun s hs => h s (hs.of_dvd hc hac)

theorem BlockRespectingRandom.of_klRandom (a : ℕ) {X : ℕ → Fin r}
    (h : KLRandom r X) : BlockRespectingRandom a X :=
  fun s _ => h s

end KLGen
