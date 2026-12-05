module

public import KLGen.BlockScheduler
public import KLGen.Bridge
public import KLGen.MLBridge

/-!
# Splitting block-respecting KL randomness along even and odd blocks, over `Fin r`

The analogue, for strategies over the alphabet `Fin (r^c)` (equivalently
block-respecting base-`r` strategies with block length `c`), of the even/odd
instance of the splitting theorem of Merkle, Miller, Nies, Reimann and Stephan:
if no block-respecting strategy succeeds on `X`, then the digits of the even
`c`-blocks or the digits of the odd `c`-blocks form a Martin-Löf random
sequence. Via the bridges this is the even/odd splitting theorem over an
`r^c`-letter alphabet (`KLGen.klRandom_even_or_odd`).
-/

@[expose] public section

namespace KLGen.BlockSplitting

open KLBase KLGen.Splitting KLGen.BlockScheduler

variable {r : ℕ} [NeZero r]

theorem not_random_of_witness_comparison {c : ℕ} (hc : 0 < c) (side : Bool) (X : ℕ → Fin r)
    (O T : MLTest r) (hO : O.Fails (oracle c side X)) (hT : T.Fails (target c side X))
    (hcomp : ∀ N, ∃ m ≥ N,
      witnessTime T (target c side X) hT m ≤ witnessTime O (oracle c side X) hO m) :
    ¬BlockRespectingRandom c X := by
  let d := family T (witnessTime O (oracle c side X) hO)
  apply BlockScheduler.not_blockRespectingRandom_of_bets hc
    (primrec_ready O.code).to_comp (computable_bet O.code T.code) side (ready_mono O.code) X
    d.reserveValue d.stake d.reserveValue_nil d.reserve_positive d.stake_sum
    d.reserveValue_snoc
  · exact eventually_ready O (oracle c side X) hO
  · intro m n hready e
    exact bet_correct O T (oracle c side X) hO m (inputPrefix (target c side X) n)
      (by simpa only [length_inputPrefix] using hready) e
  · exact reserve_unbounded O T _ _ hO hT hcomp

/-- **Block splitting.** If no block-respecting strategy with block length `c`
succeeds on `X`, then the even blocks or the odd blocks of `X` are ML random. -/
theorem blockRespectingRandom_even_or_odd {c : ℕ} (hc : 0 < c) (X : ℕ → Fin r)
    (hX : BlockRespectingRandom c X) :
    MLRandom r (target c false X) ∨ MLRandom r (target c true X) := by
  classical
  by_contra h
  obtain ⟨he, ho⟩ := not_or.mp h
  rw [mlRandom_iff_tests] at he ho
  push Not at he ho
  obtain ⟨E, hE⟩ := he
  obtain ⟨O, hO⟩ := ho
  have horacleOdd : oracle c false X = target c true X := rfl
  have horacleEven : oracle c true X = target c false X := rfl
  rcases witness_comparison (witnessTime E (target c false X) hE)
    (witnessTime O (target c true X) hO) with hcomp | hcomp
  · exact not_random_of_witness_comparison hc false X O E
      (by simpa only [horacleOdd] using hO) hE (by simpa only [horacleOdd] using hcomp) hX
  · exact not_random_of_witness_comparison hc true X E O
      (by simpa only [horacleEven] using hE) hO (by simpa only [horacleEven] using hcomp) hX

/-- Two failing block halves refute block-respecting randomness. -/
theorem not_blockRespectingRandom_of_halves {c : ℕ} (hc : 0 < c) (X : ℕ → Fin r)
    (h0 : ¬MLRandom r (target c false X)) (h1 : ¬MLRandom r (target c true X)) :
    ¬BlockRespectingRandom c X := fun hX =>
  (blockRespectingRandom_even_or_odd hc X hX).elim h0 h1

theorem baseView_target_false {c : ℕ} (hc : 0 < c) (X : ℕ → Fin r) (n : ℕ) :
    General.baseView r c (target c false X) n = General.baseView r c X (2 * n) := by
  rw [baseView_eq_toDigit, baseView_eq_toDigit]
  congr 1
  unfold window
  apply List.map_congr_left
  intro j hj
  have hj' : j < c := List.mem_range.mp hj
  simp only [target, KLBase.BlockScheduler.targetPos]
  congr 1
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem baseView_target_true {c : ℕ} (hc : 0 < c) (X : ℕ → Fin r) (n : ℕ) :
    General.baseView r c (target c true X) n = General.baseView r c X (2 * n + 1) := by
  rw [baseView_eq_toDigit, baseView_eq_toDigit]
  congr 1
  unfold window
  apply List.map_congr_left
  intro j hj
  have hj' : j < c := List.mem_range.mp hj
  simp only [target, KLBase.BlockScheduler.targetPos]
  congr 1
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  simp only [ite_true]
  ring

end KLGen.BlockSplitting

namespace KLGen

open KLBase KLGen.BlockSplitting KLGen.BlockScheduler

/-- **Splitting theorem over an `r^c`-letter alphabet** (even/odd split): if a
sequence of digits is KL random over `Fin (r^c)`, then its even-indexed or its
odd-indexed digits form a Martin-Löf random sequence over `Fin (r^c)`. -/
theorem klRandom_even_or_odd {r c : ℕ} [NeZero r] (hc : 0 < c) (Y : ℕ → Fin (r ^ c))
    (hY : KLBase.KLRandom (r ^ c) Y) :
    MLRandom (r ^ c) (fun n => Y (2 * n)) ∨ MLRandom (r ^ c) (fun n => Y (2 * n + 1)) := by
  set X := unview r c Y
  have hYX : General.baseView r c X = Y := baseView_unview hc Y
  have h0 : (fun n => Y (2 * n)) = General.baseView r c (target c false X) := by
    funext n
    rw [baseView_target_false hc, hYX]
  have h1 : (fun n => Y (2 * n + 1)) = General.baseView r c (target c true X) := by
    funext n
    rw [baseView_target_true hc, hYX]
  rw [← hYX, klRandom_baseView_iff hc] at hY
  rw [h0, h1, mlRandom_baseView_iff hc, mlRandom_baseView_iff hc]
  exact blockRespectingRandom_even_or_odd hc X hY

end KLGen
