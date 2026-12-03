module

public import KLBase.BlockScheduler
public import Klr.SplittingWitness

/-!
# Splitting block-respecting KL randomness along even and odd blocks

This is the analogue, for strategies over the alphabet `Fin (2^c)` (equivalently
block-respecting binary strategies with block length `c`), of the even/odd
instance of the splitting theorem of Merkle, Miller, Nies, Reimann and Stephan:
if no block-respecting strategy succeeds on `X`, then the bits of the even
`c`-blocks or the bits of the odd `c`-blocks form a Martin-Löf random sequence.

The finite clopen martingales, the reserve, and the witness-time comparison
are those of `Klr.Splitting`; only the scheduler is new.
-/

@[expose] public section

namespace KLBase.BlockSplitting

open Klr Klr.Splitting BlockScheduler

theorem ready_mono (code : Nat.Partrec.Code) :
    ∀ s m n, m ≤ n → Splitting.ready code s n = true → Splitting.ready code s m = true := by
  intro s m n hmn h
  rw [Splitting.ready_iff] at h ⊢
  intro k hk
  exact h k (lt_of_lt_of_le hk (SmallMartingales.cutoff_mono hmn))

theorem not_random_of_witness_comparison {c : ℕ} (hc : 0 < c) (side : Bool) (X : Cantor)
    (O T : MartinLofTest) (hO : O.Fails (oracle c side X)) (hT : T.Fails (target c side X))
    (hcomp : ∀ N, ∃ m ≥ N,
      witnessTime T (target c side X) hT m ≤ witnessTime O (oracle c side X) hO m) :
    ¬BlockRespectingRandom c X := by
  let d := family T (witnessTime O (oracle c side X) hO)
  apply BlockScheduler.not_blockRespectingRandom_of_bets hc side
    (primrec_ready O.code).to_comp (computable_bet O.code T.code) (ready_mono O.code) X
    d.reserveValue d.stake d.reserveValue_nil d.reserve_positive d.stake_legal
    d.reserveValue_snoc
  · exact eventually_ready O (oracle c side X) hO
  · intro m n hready
    exact bet_correct O T (oracle c side X) hO m
      (ScanRule.inputPrefix (target c side X) n)
      (by simpa only [ScanRule.length_inputPrefix] using hready)
  · exact reserve_unbounded O T _ _ hO hT hcomp

/-- **Block splitting.** If no block-respecting strategy with block length `c`
succeeds on `X`, then the even blocks or the odd blocks of `X` are ML random. -/
theorem blockRespectingRandom_even_or_odd {c : ℕ} (hc : 0 < c) (X : Cantor)
    (hX : BlockRespectingRandom c X) :
    MartinLofRandom (target c false X) ∨ MartinLofRandom (target c true X) := by
  classical
  by_contra h
  obtain ⟨he, ho⟩ := not_or.mp h
  obtain ⟨E, hE⟩ := (not_martinLofRandom_iff _).mp he
  obtain ⟨O, hO⟩ := (not_martinLofRandom_iff _).mp ho
  have horacleOdd : oracle c false X = target c true X := rfl
  have horacleEven : oracle c true X = target c false X := rfl
  rcases witness_comparison (witnessTime E (target c false X) hE)
    (witnessTime O (target c true X) hO) with hcomp | hcomp
  · exact not_random_of_witness_comparison hc false X O E
      (by simpa only [horacleOdd] using hO) hE (by simpa only [horacleOdd] using hcomp) hX
  · exact not_random_of_witness_comparison hc true X E O
      (by simpa only [horacleEven] using hE) hO (by simpa only [horacleEven] using hcomp) hX

/-- Two failing block halves refute block-respecting randomness. -/
theorem not_blockRespectingRandom_of_halves {c : ℕ} (hc : 0 < c) (X : Cantor)
    (h0 : ¬MartinLofRandom (target c false X)) (h1 : ¬MartinLofRandom (target c true X)) :
    ¬BlockRespectingRandom c X := fun hX =>
  (blockRespectingRandom_even_or_odd hc X hX).elim h0 h1

end KLBase.BlockSplitting
