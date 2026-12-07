module

public import KLGen.Agreement
public import KLGen.MLBridge
public import KLGen.Bridge
public import KLBase.Audit

/-!
# Sanity checks on the definitions of `KLBase.StatementGeneral`

* Computable sequences are not KL random over any alphabet with at least two letters.
* Martin-Löf random sequences exist over every nonempty alphabet.
* Martin-Löf randomness implies KL randomness over every nonempty alphabet.
* A base-`r` sequence is Martin-Löf random iff its base-`r^a` view is.
* KL randomness in base `r` implies KL randomness in every base `r^a`.
* For `r = 2` the definitions agree with those of `KLBase.Statement`
  (`KLGen.general_klRandom_iff`, `KLGen.general_mlRandom_iff`,
  `KLGen.general_baseView_two`), and the general statement implies
  `KLBase.MainStatement` (`KLGen.mainStatement_of_general`).
-/

@[expose] public section

namespace KLGen

open KLBase

/-- No computable sequence is KL random over an alphabet with at least two letters. -/
theorem general_not_klRandom_of_computable {q : ℕ} (hq : 2 ≤ q) {Y : ℕ → Fin q}
    (hY : Computable Y) : ¬General.KLRandom q Y := by
  rw [general_klRandom_iff]
  exact not_klRandom_of_computable hq hY

/-- Martin-Löf random sequences exist over every nonempty alphabet. -/
theorem general_exists_mlRandom (q : ℕ) [NeZero q] : ∃ Y : ℕ → Fin q, General.MLRandom q Y :=
  exists_mlRandom q

/-- Martin-Löf randomness implies KL randomness over every nonempty alphabet. -/
theorem general_klRandom_of_mlRandom {q : ℕ} [NeZero q] {Y : ℕ → Fin q}
    (hY : General.MLRandom q Y) : General.KLRandom q Y := by
  rw [general_klRandom_iff]
  exact MLRandom.klRandom_of_neZero hY

/-- A base-`r` sequence is Martin-Löf random iff its base-`r^a` view is. -/
theorem general_mlRandom_baseView_iff {r a : ℕ} [NeZero r] (ha : 0 < a) (X : ℕ → Fin r) :
    General.MLRandom (r ^ a) (General.baseView r a X) ↔ General.MLRandom r X :=
  mlRandom_baseView_iff ha X

/-- KL randomness in base `r` implies KL randomness in every base `r^a`. -/
theorem general_klRandom_baseView_of_klRandom {r a : ℕ} [NeZero r] (ha : 0 < a)
    (X : ℕ → Fin r) (h : General.KLRandom r X) :
    General.KLRandom (r ^ a) (General.baseView r a X) := by
  rw [general_klRandom_iff] at h ⊢
  rw [klRandom_baseView_iff ha]
  exact BlockRespectingRandom.of_klRandom a h

/-- The base-`r^1` view is the sequence itself, up to the identification `r^1 = r`. -/
theorem general_baseView_one_val {r : ℕ} (X : ℕ → Fin r) (n : ℕ) :
    (General.baseView r 1 X n).val = (X n).val := by
  simp [General.baseView, General.digitsVal]

end KLGen
