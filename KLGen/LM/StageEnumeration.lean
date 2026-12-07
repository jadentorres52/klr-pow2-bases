module

public import KLGen.LM.StrategyCountability

/-!
# A classical enumeration of every total betting strategy

Only a countable covering enumeration is needed by the stage construction.
Each finite protected list contains individually computable strategies; no
effective enumeration of all total programs is claimed or used.
-/

@[expose] public section

namespace KLGen.StageEnumeration

open KLBase

variable {𝔯 : ℕ}

/-- A strategy which scans in order and never changes its unit capital. -/
def idle : (Strategy 𝔯) where
  scan := (monotoneScan 𝔯)
  capital := {
    value := fun _ => 1
    initial := rfl
    nonneg := fun _ => by norm_num
    fair := fun _ => by simp }
  computable_capital := by
    refine ⟨fun _ _ => 1, Computable.const ((1 : ℚ).num, (1 : ℚ).den), ?_⟩
    intro v n
    simp

/-- The genuinely countable total-strategy type has a surjective natural
enumeration, chosen classically. This is not an effective program listing. -/
theorem exists_surjective : ∃ s : ℕ → (Strategy 𝔯), Function.Surjective s := by
  classical
  let : Encodable (Strategy 𝔯) := Encodable.ofCountable (Strategy 𝔯)
  let s (n : ℕ) : (Strategy 𝔯) := (Encodable.decode n).getD idle
  refine ⟨s, fun t => ⟨Encodable.encode t, ?_⟩⟩
  simp [s]

end KLGen.StageEnumeration
