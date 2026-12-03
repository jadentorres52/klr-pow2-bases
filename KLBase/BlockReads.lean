module

public import Klr.PoolQuery
public import KLBase.BlockRespecting

/-!
# Eventual reads of block-respecting scans

On every prescribed answer sequence, a block-respecting scan eventually reads
a position exactly when it eventually reads every other position of the same
block. This is the property used to shift pools inside blocks.
-/

@[expose] public section

namespace KLBase

open Klr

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
      have e1 := Nat.div_add_mod k' a
      have e2 := Nat.div_add_mod B a
      have e3 : k' / a = B / a := hk.symm.trans hBk.symm
      rw [e3] at e1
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
