module

public import KLBase.StatementGeneral
public import KLGen.Agreement
public import KLGen.Bridge
public import KLGen.BlockSplitting
public import KLGen.Selection
public import KLGen.ResidueConstruction
public import KLBase.Main

/-!
# Base dependence of KL randomness for all related bases

For `r ≥ 2` and `a, c ≥ 1`, KL randomness in base `r^a` implies KL randomness
in base `r^c` for every base-`r` sequence exactly when `a ∣ c`.

* If `a ∣ c`, a block-respecting scan with block length `c` is block-respecting
  with block length `a`, so `KLGen.Bridge` gives the implication.
* If `a ∤ c`, positions `k ≡ c - 1 (mod 2ac)` share their `a`-block with
  `k + 1` but lie at the end of an even `c`-block, while `k + 1` starts the
  following odd `c`-block. The `r`-ary Liu–Meng construction with even stages on
  the first residue class and odd stages on the second gives a sequence resisting
  every `a`-block-respecting strategy whose two residue classes are not
  Martin-Löf random; both `c`-block halves then fail Martin-Löf randomness, and
  block splitting refutes KL randomness in base `r^c`.
-/

@[expose] public section

namespace KLGen

open KLBase KLBase.General KLGen.BlockScheduler KLGen.ResidueConstruction

variable {r : ℕ} [NeZero r]

theorem target_false_residue {a c : ℕ} (hc : 0 < c) (X : ℕ → Fin r) :
    (fun t => target c false X (a * c * t + (c - 1))) = sel (2 * a * c) (c - 1) X := by
  funext t
  simp only [target, KLBase.BlockScheduler.targetPos, sel]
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

theorem target_true_residue {a c : ℕ} (hc : 0 < c) (X : ℕ → Fin r) :
    (fun t => target c true X (a * c * t)) = sel (2 * a * c) (c - 1 + 1) X := by
  funext t
  simp only [target, KLBase.BlockScheduler.targetPos, sel]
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

/-- The hard direction: if `a ∤ c`, some base-`r` sequence is KL random in base
`r^a` but not in base `r^c`. -/
theorem exists_separation_of_not_dvd (hr : 2 ≤ r) {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hac : ¬a ∣ c) :
    ∃ X : ℕ → Fin r, KLBase.KLRandom (r ^ a) (baseView r a X) ∧
      ¬KLBase.KLRandom (r ^ c) (baseView r c X) := by
  have ha2 : 2 ≤ a := by
    by_contra h
    have : a = 1 := by omega
    subst this
    exact hac (one_dvd c)
  have hρ : c - 1 + 1 < 2 * a * c := by
    have : 2 * 2 * c ≤ 2 * a * c := Nat.mul_le_mul_right c (by omega)
    omega
  obtain ⟨X, hX, h0, h1⟩ :=
    exists_blockRespectingRandom_residues_not_mlRandom (r := r) hr ha hρ
      (KLBase.sharesBlock_of_not_dvd ha hc hac)
  refine ⟨X, (klRandom_baseView_iff ha X).mpr hX, ?_⟩
  rw [klRandom_baseView_iff hc X]
  apply BlockSplitting.not_blockRespectingRandom_of_halves hc X
  · apply Selection.not_mlRandom_of_comp (e := fun t => a * c * t + (c - 1))
    · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (a * c)) Primrec.id)
        (Primrec.const (c - 1))).to_comp
    · intro s t hst
      have : a * c * s < a * c * t := Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos ha hc)
      simp only
      omega
    · rw [target_false_residue hc X]
      exact h0
  · apply Selection.not_mlRandom_of_comp (e := fun t => a * c * t)
    · exact (Primrec.nat_mul.comp (Primrec.const (a * c)) Primrec.id).to_comp
    · intro s t hst
      exact Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos ha hc)
    · rw [target_true_residue hc X]
      exact h1

end KLGen

namespace KLBase.General

open KLGen

/-- **General theorem.** -/
theorem generalStatement : GeneralStatement := by
  intro r a c hr ha hc
  have : NeZero r := ⟨by omega⟩
  constructor
  · intro h
    by_contra hac
    obtain ⟨X, hX, hnX⟩ := KLGen.exists_separation_of_not_dvd hr ha hc hac
    rw [← general_klRandom_iff] at hX hnX
    exact hnX (h X hX)
  · intro hac X hX
    rw [general_klRandom_iff] at hX ⊢
    exact KLGen.klRandom_baseView_of_dvd ha hc hac X hX

/-- **Milestone.** Bases 9 and 27 are incomparable. -/
theorem milestoneStatement : MilestoneStatement := by
  have h1 := KLGen.exists_separation_of_not_dvd (r := 3) (by norm_num) (a := 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := KLGen.exists_separation_of_not_dvd (r := 3) (by norm_num) (a := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨X, hX, hnX⟩ := h1
  obtain ⟨Y, hY, hnY⟩ := h2
  refine ⟨⟨X, ?_, ?_⟩, ⟨Y, ?_, ?_⟩⟩
  · rw [general_klRandom_iff]; exact hX
  · rw [general_klRandom_iff]; exact hnX
  · rw [general_klRandom_iff]; exact hY
  · rw [general_klRandom_iff]; exact hnY

/-- The general statement at `r = 2` gives the powers-of-two statement. -/
theorem mainStatement_of_generalStatement : KLBase.MainStatement :=
  mainStatement_of_general generalStatement

end KLBase.General
