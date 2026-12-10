module

public import KLIndep.Tower
public import KLGen.LM.AffineDescription
public import KLGen.LM.SparseSearchRank
public import Klr.EffectiveNormalization

/-!
# The base-3 attacker

A total computable nonmonotonic base-3 strategy. Its state records the number of steps `t`, the
frontier `f`, the index `i` of the blind spot `rho i`, the digits read so far by position
(`D`, of length `f`, with a dummy digit at the blind spot), and its numbers of won and lost bets.
The positions read so far are exactly `[0, f) \ {rho i}`.

At each step, if the blind spot lies below the frontier, the attacker runs the first `t` programs
for `t` steps each, and looks for a halting code that is *eligible* for `i` (valid, rank at least
`2 |p| + i + 10`, every nonzero column a point `apos m` with `m ≥ i`) and whose *verdict* singles
out one of the three values of the blind-spot digit: all three hypotheses have a decided binary
prefix of the code's width, and exactly one of them satisfies the code. It then reads the blind spot
and stakes half its capital on that value; the next blind spot is `rho f`. Otherwise it reads the
frontier (skipping the blind spot) at zero stake.
-/

@[expose] public section

namespace KLIndep.Attack

open KLBase KLGen KLGen.AffineCode KLIndep.Tower

/-- The program with index `m`. -/
def prog (m : ℕ) : List Bool := (Encodable.decode m).getD []

/-- The code output by program `prog m` within `t` steps. -/
def codeAt (t m : ℕ) : Option Data :=
  (Nat.Partrec.Code.evaln t (Klr.AffineDescription.programCode (prog m))
    (Klr.AffineDescription.programInput (prog m))).map AffineDescription.decodeOutput

/-- Column `j` of `c` is nonzero modulo `2`. -/
def colNonzero (c : Data) (j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r j % 2 = 0)) (rank c)

/-- `j = apos m` for some `m ≥ i`. -/
def isPoint (i j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun m => !(decide (i ≤ m) && decide (apos m = j))) (j + 1)

/-- Eligibility of a code found by a program of length `len` for the blind-spot index `i`. -/
def eligible (c : Data) (len i : ℕ) : Bool :=
  valid 2 c && (decide (2 * len + i + 10 ≤ rank c) &&
    Klr.EffectiveScan.boundedAll (fun j => !colNonzero c j || isPoint i j) (width c))

/-- The value of a list of base-3 digits, most significant first. -/
def val3 (D : List ℕ) : ℕ := D.foldl (fun a d => 3 * a + d) 0

/-- The binary digits `0, …, w - 1` of `K`, most significant first. -/
def bitsOf (w K : ℕ) : List ℕ := (List.range w).map (fun j => K / 2 ^ (w - 1 - j) % 2)

/-- The integer part of `2^w` times the left end of the ternary cylinder of `D`. -/
def lowBin (D : List ℕ) (f w : ℕ) : ℕ := 2 ^ w * val3 D / 3 ^ f

/-- The binary prefix of length `w` is constant on the ternary cylinder of `D` (of length `f`). -/
def decided (D : List ℕ) (f w : ℕ) : Bool :=
  decide (2 ^ w * (val3 D + 1) ≤ (lowBin D f w + 1) * 3 ^ f)

/-- The code is satisfied by the binary prefix of hypothesis `D`. -/
def sat (c : Data) (D : List ℕ) (f : ℕ) : Bool :=
  SparseSearch.mapsTo 2 c (bitsOf (width c) (lowBin D f (width c))) (syndrome c)

/-- The unique true one among three booleans. -/
def pick3 : Bool × Bool × Bool → Option ℕ
  | (true, false, false) => some 0
  | (false, true, false) => some 1
  | (false, false, true) => some 2
  | _ => none

/-- The verdict of a code on the three hypotheses for the digit at `β`. -/
def verdict (c : Data) (D : List ℕ) (f β : ℕ) : Option ℕ :=
  if decided (D.set β 0) f (width c) && decided (D.set β 1) f (width c) &&
      decided (D.set β 2) f (width c) then
    pick3 (sat c (D.set β 0) f, sat c (D.set β 1) f, sat c (D.set β 2) f)
  else none

/-- The verdict of program `m` at time `t`. -/
def candidate (t i f : ℕ) (D : List ℕ) (m : ℕ) : Option ℕ :=
  match codeAt t m with
  | none => none
  | some c => if eligible c (prog m).length i then verdict c D f (rho i) else none

/-- The first of two options. -/
def firstSome : Option ℕ → Option ℕ → Option ℕ
  | some h, _ => some h
  | none, o => o

/-- The first verdict among programs `0, …, n - 1`. -/
def searchUpTo (t i f : ℕ) (D : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => firstSome (searchUpTo t i f D n) (candidate t i f D n)

/-- The search at time `t`. -/
def search (t i f : ℕ) (D : List ℕ) : Option ℕ := searchUpTo t i f D t

/-- The state: steps, frontier, blind-spot index, digits by position, wins, losses. -/
abbrev St := ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ

abbrev St.t (s : St) : ℕ := s.1
abbrev St.f (s : St) : ℕ := s.2.1
abbrev St.i (s : St) : ℕ := s.2.2.1
abbrev St.D (s : St) : List ℕ := s.2.2.2.1
abbrev St.wins (s : St) : ℕ := s.2.2.2.2.1
abbrev St.losses (s : St) : ℕ := s.2.2.2.2.2

def init : St := (0, 0, 0, [], 0, 0)

/-- The bet decision in a state. -/
def decision (s : St) : Option ℕ :=
  if rho s.i < s.f then search s.t s.i s.f s.D else none

/-- The position read in a state. -/
def queryOf (s : St) : ℕ :=
  match decision s with
  | some _ => rho s.i
  | none => if s.f = rho s.i then s.f + 1 else s.f

/-- The state after reading digit `d`. -/
def update (s : St) (d : Fin 3) : St :=
  match decision s with
  | some h => (s.t + 1, s.f, s.f, s.D.set (rho s.i) d.val,
      if d.val = h then s.wins + 1 else s.wins, if d.val = h then s.losses else s.losses + 1)
  | none =>
    if s.f = rho s.i then (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses)
    else (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses)

/-- The state after a history of digits. -/
def stateOf (v : List (Fin 3)) : St := v.foldl update init

end KLIndep.Attack
