module

public import KLBase.Statement
public import KLBase.Bridge
public import KLBase.BlockSplitting
public import KLBase.ResidueConstruction
public import KLBase.Selection
public import KLBase.MLBridge

/-!
# Base dependence of KL randomness for powers of two

For `a, c ≥ 1`, KL randomness in base `2^a` implies KL randomness in base
`2^c` exactly when `a ∣ c`.

* If `a ∣ c`, a block-respecting scan with block length `c` is block-respecting
  with block length `a`, so `KLBase.Bridge` gives the implication.
* If `a ∤ c`, positions `k ≡ c - 1 (mod 2ac)` share their `a`-block with
  `k + 1` but lie at the end of an even `c`-block, while `k + 1` starts the
  following odd `c`-block. The Liu–Meng construction with even stages on the
  first residue class and odd stages on the second gives a sequence resisting
  every `a`-block-respecting strategy whose two residue classes are not
  Martin-Löf random; both `c`-block halves then fail Martin-Löf randomness, and
  block splitting refutes KL randomness in base `2^c`.
-/

@[expose] public section

namespace KLBase

open Klr

/-- The easy direction: digits of `c` bits are groups of digits of `a` bits. -/
theorem klRandom_baseView_of_dvd {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : a ∣ c)
    (X : Cantor) (h : KLRandom (2 ^ a) (baseView a X)) : KLRandom (2 ^ c) (baseView c X) :=
  (klRandom_baseView_iff hc X).mpr (((klRandom_baseView_iff ha X).mp h).of_dvd hc hac)

/-- Coordinate lemma: positions `≡ c - 1 (mod 2ac)` share their `a`-block with the
next position when `a ∤ c`. -/
theorem sharesBlock_of_not_dvd {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : ¬a ∣ c) :
    ResiduePools.SharesBlock a (2 * a * c) (c - 1) := by
  intro k hk
  have hdec := Nat.div_add_mod k (2 * a * c)
  rw [hk] at hdec
  set t := k / (2 * a * c)
  have h1 : k + 1 = a * (2 * c * t) + c := by
    have : 2 * a * c * t = a * (2 * c * t) := by ring
    omega
  have h2 : k = a * (2 * c * t) + (c - 1) := by
    have : 2 * a * c * t = a * (2 * c * t) := by ring
    omega
  rw [h1, h2, Nat.mul_add_div ha, Nat.mul_add_div ha]
  congr 1
  have hc1 : c - 1 + 1 = c := by omega
  have := Nat.succ_div_of_not_dvd (a := c - 1) (b := a) (by rw [hc1]; exact hac)
  rw [hc1] at this
  exact this

theorem target_false_residue {a c : ℕ} (hc : 0 < c) (X : Cantor) :
    (fun t => BlockScheduler.target c false X (a * c * t + (c - 1))) =
      ResidueDescription.sel (2 * a * c) (c - 1) X := by
  funext t
  simp only [BlockScheduler.target, BlockScheduler.targetPos, ResidueDescription.sel]
  congr 1
  have hlt : c - 1 < c := by omega
  have hd : (a * c * t + (c - 1)) / c = a * t := by
    rw [show a * c * t = c * (a * t) by ring, Nat.mul_add_div hc, Nat.div_eq_of_lt hlt]
    simp
  have hm : (a * c * t + (c - 1)) % c = c - 1 := by
    rw [show a * c * t = c * (a * t) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hd, hm]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  ring

theorem target_true_residue {a c : ℕ} (hc : 0 < c) (X : Cantor) :
    (fun t => BlockScheduler.target c true X (a * c * t)) =
      ResidueDescription.sel (2 * a * c) (c - 1 + 1) X := by
  funext t
  simp only [BlockScheduler.target, BlockScheduler.targetPos, ResidueDescription.sel]
  congr 1
  have hd : (a * c * t) / c = a * t := by
    rw [show a * c * t = c * (a * t) by ring, Nat.mul_div_cancel_left _ hc]
  have hm : (a * c * t) % c = 0 := by
    rw [show a * c * t = c * (a * t) by ring, Nat.mul_mod_right]
  rw [hd, hm]
  simp only [ite_true]
  have hc1 : c - 1 + 1 = c := by omega
  rw [hc1]
  ring

/-- The hard direction: if `a ∤ c`, some sequence is KL random in base `2^a`
but not in base `2^c`. -/
theorem exists_separation_of_not_dvd {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : ¬a ∣ c) :
    ∃ X : Cantor, KLRandom (2 ^ a) (baseView a X) ∧ ¬KLRandom (2 ^ c) (baseView c X) := by
  have ha2 : 2 ≤ a := by
    by_contra h
    have : a = 1 := by omega
    subst this
    exact hac (one_dvd c)
  have hr : c - 1 + 1 < 2 * a * c := by
    have : 2 * 2 * c ≤ 2 * a * c := Nat.mul_le_mul_right c (by omega)
    omega
  obtain ⟨X, hX, h0, h1⟩ :=
    ResidueConstruction.exists_blockRespectingRandom_residues_not_martinLofRandom ha hr
      (sharesBlock_of_not_dvd ha hc hac)
  refine ⟨X, (klRandom_baseView_iff ha X).mpr hX, ?_⟩
  rw [klRandom_baseView_iff hc X]
  apply BlockSplitting.not_blockRespectingRandom_of_halves hc X
  · apply Selection.not_martinLofRandom_of_comp (e := fun t => a * c * t + (c - 1))
    · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (a * c)) Primrec.id)
        (Primrec.const (c - 1))).to_comp
    · intro s t hst
      have : a * c * s < a * c * t := Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos ha hc)
      simp only
      omega
    · rw [target_false_residue hc X]
      exact h0
  · apply Selection.not_martinLofRandom_of_comp (e := fun t => a * c * t)
    · exact (Primrec.nat_mul.comp (Primrec.const (a * c)) Primrec.id).to_comp
    · intro s t hst
      exact Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos ha hc)
    · rw [target_true_residue hc X]
      exact h1

/-! ### The splitting theorem over the alphabet `Fin (2^c)` -/

theorem baseView_target_false {c : ℕ} (hc : 0 < c) (X : Cantor) (n : ℕ) :
    baseView c (BlockScheduler.target c false X) n = baseView c X (2 * n) := by
  rw [baseView_eq_toDigit, baseView_eq_toDigit]
  congr 1
  unfold window
  apply List.map_congr_left
  intro j hj
  have hj' : j < c := List.mem_range.mp hj
  simp only [BlockScheduler.target, BlockScheduler.targetPos]
  congr 1
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem baseView_target_true {c : ℕ} (hc : 0 < c) (X : Cantor) (n : ℕ) :
    baseView c (BlockScheduler.target c true X) n = baseView c X (2 * n + 1) := by
  rw [baseView_eq_toDigit, baseView_eq_toDigit]
  congr 1
  unfold window
  apply List.map_congr_left
  intro j hj
  have hj' : j < c := List.mem_range.mp hj
  simp only [BlockScheduler.target, BlockScheduler.targetPos]
  congr 1
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  simp only [ite_true]
  ring

/-- **Splitting theorem over a `2^c`-letter alphabet** (even/odd split): if a
sequence of digits is KL random over `Fin (2^c)`, then its even-indexed or its
odd-indexed digits form a Martin-Löf random sequence over `Fin (2^c)`. -/
theorem klRandom_even_or_odd {c : ℕ} (hc : 0 < c) (Y : ℕ → Fin (2 ^ c))
    (hY : KLRandom (2 ^ c) Y) :
    MLRandom (2 ^ c) (fun n => Y (2 * n)) ∨ MLRandom (2 ^ c) (fun n => Y (2 * n + 1)) := by
  set X := unview c Y
  have hYX : baseView c X = Y := baseView_unview hc Y
  have h0 : (fun n => Y (2 * n)) = baseView c (BlockScheduler.target c false X) := by
    funext n
    rw [baseView_target_false hc, hYX]
  have h1 : (fun n => Y (2 * n + 1)) = baseView c (BlockScheduler.target c true X) := by
    funext n
    rw [baseView_target_true hc, hYX]
  rw [← hYX, klRandom_baseView_iff hc] at hY
  rw [h0, h1, mlRandom_baseView_iff hc, mlRandom_baseView_iff hc]
  exact BlockSplitting.blockRespectingRandom_even_or_odd hc X hY

/-- **Main theorem.** -/
theorem mainStatement : MainStatement := by
  intro a c ha hc
  constructor
  · intro h
    by_contra hac
    obtain ⟨X, hX, hnX⟩ := exists_separation_of_not_dvd ha hc hac
    exact hnX (h X hX)
  · intro hac X hX
    exact klRandom_baseView_of_dvd ha hc hac X hX

/-- **Milestone.** Bases 4 and 8 are incomparable. -/
theorem milestoneStatement : MilestoneStatement :=
  ⟨exists_separation_of_not_dvd (a := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num),
    exists_separation_of_not_dvd (a := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num)⟩

end KLBase
