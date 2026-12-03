module

public import KLBase.Statement

/-!
# Elementary facts about scans and capital over the alphabet `Fin q`
-/

@[expose] public section

namespace KLBase

namespace ScanRule

variable {q : ℕ}

@[simp] theorem transcript_zero (π : ScanRule q) (Y : ℕ → Fin q) : π.transcript Y 0 = [] := rfl

@[simp] theorem transcript_succ (π : ScanRule q) (Y : ℕ → Fin q) (n : ℕ) :
    π.transcript Y (n + 1) = π.transcript Y n ++ [Y (π.query (π.transcript Y n))] := rfl

@[simp] theorem length_transcript (π : ScanRule q) (Y : ℕ → Fin q) (n : ℕ) :
    (π.transcript Y n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem transcript_prefix (π : ScanRule q) (Y : ℕ → Fin q) {m n : ℕ} (h : m ≤ n) :
    π.transcript Y m <+: π.transcript Y n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem transcript_take (π : ScanRule q) (Y : ℕ → Fin q) {m n : ℕ} (h : m ≤ n) :
    (π.transcript Y n).take m = π.transcript Y m := by
  obtain ⟨t, ht⟩ := π.transcript_prefix Y h
  rw [← ht, ← π.length_transcript Y m]
  simp

theorem query_ne_of_lt (π : ScanRule q) (Y : ℕ → Fin q) {m n : ℕ} (h : m < n) :
    π.query (π.transcript Y m) ≠ π.query (π.transcript Y n) := by
  have hf := π.fresh (π.transcript Y n) m (by simpa using h)
  simpa [π.transcript_take Y h.le] using hf

theorem query_injective (π : ScanRule q) (Y : ℕ → Fin q) :
    Function.Injective (fun n => π.query (π.transcript Y n)) := by
  intro m n h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (π.query_ne_of_lt Y hlt h)
  · exact heq
  · exact False.elim (π.query_ne_of_lt Y hgt h.symm)

end ScanRule

namespace CapitalProcess

variable {q : ℕ}

theorem successor_le (d : CapitalProcess q) (v : List (Fin q)) (b : Fin q) :
    d.value (v ++ [b]) ≤ q * d.value v := by
  rw [← d.fair v]
  exact Finset.single_le_sum (fun e _ => d.nonneg (v ++ [e])) (Finset.mem_univ b)

end CapitalProcess

end KLBase
