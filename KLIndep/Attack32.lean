module

public import KLIndep.Tower32
public import KLIndep.Attack

/-!
# The base-2 attacker against ternary blocks

The mirror image of `KLIndep.Attack`: a total computable nonmonotonic base-2 strategy whose blind
spots are the binary positions `rho2 i`. Its hypotheses are the two values of the blind-spot bit;
it compares their ternary prefixes with ternary codes modulo `3` whose nonzero columns are points
`apos3 m` with `m ≥ i`. A bet stakes half the capital, so a won bet multiplies the capital by `3/2`
and a lost one by `1/2`.
-/

@[expose] public section

namespace KLIndep.Attack32

open KLBase KLGen KLGen.AffineCode KLIndep.Tower
open KLIndep.Attack (prog codeAt firstSome St St.t St.f St.i St.D St.wins St.losses init)

/-- Column `j` of `c` is nonzero modulo `3`. -/
def colNonzero (c : Data) (j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r j % 3 = 0)) (rank c)

/-- `j = apos3 m` for some `m ≥ i`. -/
def isPoint (i j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun m => !(decide (i ≤ m) && decide (apos3 m = j))) (j + 1)

/-- Eligibility of a code found by a program of length `len` for the blind-spot index `i`. -/
def eligible (c : Data) (len i : ℕ) : Bool :=
  valid 3 c && (decide (2 * len + i + 10 ≤ rank c) &&
    Klr.EffectiveScan.boundedAll (fun j => !colNonzero c j || isPoint i j) (width c))

/-- The value of a list of binary digits, most significant first. -/
def val2 (D : List ℕ) : ℕ := D.foldl (fun a d => 2 * a + d) 0

/-- The ternary digits `0, …, w - 1` of `K`, most significant first. -/
def tritsOf (w K : ℕ) : List ℕ := (List.range w).map (fun j => K / 3 ^ (w - 1 - j) % 3)

/-- The integer part of `3^w` times the left end of the binary cylinder of `D`. -/
def lowTer (D : List ℕ) (f w : ℕ) : ℕ := 3 ^ w * val2 D / 2 ^ f

/-- The ternary prefix of length `w` is constant on the binary cylinder of `D`. -/
def decided (D : List ℕ) (f w : ℕ) : Bool :=
  decide (3 ^ w * (val2 D + 1) ≤ (lowTer D f w + 1) * 2 ^ f)

/-- The code is satisfied by the ternary prefix of hypothesis `D`. -/
def sat (c : Data) (D : List ℕ) (f : ℕ) : Bool :=
  SparseSearch.mapsTo 3 c (tritsOf (width c) (lowTer D f (width c))) (syndrome c)

/-- The unique true one among two booleans. -/
def pick2 : Bool × Bool → Option ℕ
  | (true, false) => some 0
  | (false, true) => some 1
  | _ => none

/-- The verdict of a code on the two hypotheses for the bit at `β`. -/
def verdict (c : Data) (D : List ℕ) (f β : ℕ) : Option ℕ :=
  if decided (D.set β 0) f (width c) && decided (D.set β 1) f (width c) then
    pick2 (sat c (D.set β 0) f, sat c (D.set β 1) f)
  else none

/-- The verdict of program `m` at time `t`. -/
def candidate (t i f : ℕ) (D : List ℕ) (m : ℕ) : Option ℕ :=
  match codeAt t m with
  | none => none
  | some c => if eligible c (prog m).length i then verdict c D f (rho2 i) else none

/-- The first verdict among programs `0, …, n - 1`. -/
def searchUpTo (t i f : ℕ) (D : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => firstSome (searchUpTo t i f D n) (candidate t i f D n)

/-- The search at time `t`. -/
def search (t i f : ℕ) (D : List ℕ) : Option ℕ := searchUpTo t i f D t

/-- The bet decision in a state. -/
def decision (s : St) : Option ℕ :=
  if rho2 s.i < s.f then search s.t s.i s.f s.D else none

/-- The position read in a state. -/
def queryOf (s : St) : ℕ :=
  match decision s with
  | some _ => rho2 s.i
  | none => if s.f = rho2 s.i then s.f + 1 else s.f

/-- The state after reading bit `d`. -/
def update (s : St) (d : Fin 2) : St :=
  match decision s with
  | some h => (s.t + 1, s.f, s.f, s.D.set (rho2 s.i) d.val,
      if d.val = h then s.wins + 1 else s.wins, if d.val = h then s.losses else s.losses + 1)
  | none =>
    if s.f = rho2 s.i then (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses)
    else (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses)

/-- The state after a history of bits. -/
def stateOf (v : List (Fin 2)) : St := v.foldl update init

end KLIndep.Attack32
