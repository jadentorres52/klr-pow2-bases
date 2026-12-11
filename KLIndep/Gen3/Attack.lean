module

public import KLIndep.Gen3.Tower
public import KLGen.LM.AffineDescription
public import KLGen.LM.SparseSearchRank
public import Klr.EffectiveNormalization

/-!
# The base-`q` attacker against base-`b` blocks, for a general attacker base

A total computable nonmonotonic base-`q` strategy (any `q ≥ 2`), aimed at base-`b` affine blocks
over `Z/𝔭`. Its state records the number of steps `t`, the frontier `f`, the index `i` of the
blind spot `rho q b i`, the digits read so far by position (`D`, of length `f`, with a dummy digit
at the blind spot), and its numbers of won and lost bets. The positions read so far are exactly
`[0, f) \ {rho q b i}`.

At each step, if the blind spot lies below the frontier, the attacker runs the first `t` programs
for `t` steps each, and looks for a halting code that is *eligible* for `i` (valid, rank at least
`8 M |p| + i + 10` with `M = Mq q b`, every nonzero column a point `apos q b m` with `m ≥ i`)
and whose *verdict*
singles out one of the `q` values of the blind-spot digit: all `q` hypotheses have a decided
base-`b` prefix of the code's width, and exactly one of them satisfies the code. It then reads the
blind spot and stakes on that value; the next blind spot is `rho q b f`. Otherwise it reads the
frontier (skipping the blind spot) at zero stake.
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen3

open KLBase KLGen KLGen.AffineCode

/-- The program with index `m`. -/
def prog (m : ℕ) : List Bool := (Encodable.decode m).getD []

/-- The code output by program `prog m` within `t` steps. -/
def codeAt (t m : ℕ) : Option Data :=
  (Nat.Partrec.Code.evaln t (Klr.AffineDescription.programCode (prog m))
    (Klr.AffineDescription.programInput (prog m))).map AffineDescription.decodeOutput

/-- Column `j` of `c` is nonzero modulo `𝔭`. -/
def colNonzero (𝔭 : ℕ) (c : Data) (j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r j % 𝔭 = 0)) (rank c)

/-- `j = apos q b m` for some `m ≥ i`. -/
def isPoint (q b i j : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll (fun m => !(decide (i ≤ m) && decide (apos q b m = j))) (j + 1)

/-- Eligibility of a code found by a program of length `len` for the blind-spot index `i`. -/
def eligible (q b 𝔭 : ℕ) (c : Data) (len i : ℕ) : Bool :=
  valid 𝔭 c && (decide (8 * Mq q b * len + i + 10 ≤ rank c) &&
    Klr.EffectiveScan.boundedAll (fun j => !colNonzero 𝔭 c j || isPoint q b i j) (width c))

/-- The value of a list of base-`q` digits, most significant first. -/
def valq (q : ℕ) (D : List ℕ) : ℕ := D.foldl (fun a d => q * a + d) 0

/-- The base-`b` digits `0, …, w - 1` of `K`, most significant first. -/
def digitsOf (b w K : ℕ) : List ℕ := (List.range w).map (fun j => K / b ^ (w - 1 - j) % b)

/-- The integer part of `b^w` times the left end of the base-`q` cylinder of `D`. -/
def lowB (q b : ℕ) (D : List ℕ) (f w : ℕ) : ℕ := b ^ w * valq q D / q ^ f

/-- The base-`b` prefix of length `w` is constant on the base-`q` cylinder of `D` (of length
`f`). -/
def decided (q b : ℕ) (D : List ℕ) (f w : ℕ) : Bool :=
  decide (b ^ w * (valq q D + 1) ≤ (lowB q b D f w + 1) * q ^ f)

/-- The code is satisfied by the base-`b` prefix of hypothesis `D`. -/
def sat (q b 𝔭 : ℕ) (c : Data) (D : List ℕ) (f : ℕ) : Bool :=
  SparseSearch.mapsTo 𝔭 c (digitsOf b (width c) (lowB q b D f (width c))) (syndrome c)

/-- The number of `h < n` with `p h`, and the last of them. -/
def countLast (p : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if p n then ((countLast p n).1 + 1, n) else countLast p n

/-- The unique `h < n` with `p h`, if there is exactly one. -/
def unique (p : ℕ → Bool) (n : ℕ) : Option ℕ :=
  if (countLast p n).1 = 1 then some (countLast p n).2 else none

/-- The verdict of a code on the `q` hypotheses for the digit at `β`. -/
def verdict (q b 𝔭 : ℕ) (c : Data) (D : List ℕ) (f β : ℕ) : Option ℕ :=
  if Klr.EffectiveScan.boundedAll (fun h => decided q b (D.set β h) f (width c)) q then
    unique (fun h => sat q b 𝔭 c (D.set β h) f) q
  else none

/-- The verdict of program `m` at time `t`. -/
def candidate (q b 𝔭 t i f : ℕ) (D : List ℕ) (m : ℕ) : Option ℕ :=
  match codeAt t m with
  | none => none
  | some c => if eligible q b 𝔭 c (prog m).length i then verdict q b 𝔭 c D f (rho q b i) else none

/-- The first of two options. -/
def firstSome : Option ℕ → Option ℕ → Option ℕ
  | some h, _ => some h
  | none, o => o

/-- The first verdict among programs `0, …, n - 1`. -/
def searchUpTo (q b 𝔭 t i f : ℕ) (D : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => firstSome (searchUpTo q b 𝔭 t i f D n) (candidate q b 𝔭 t i f D n)

/-- The search at time `t`. -/
def search (q b 𝔭 t i f : ℕ) (D : List ℕ) : Option ℕ := searchUpTo q b 𝔭 t i f D t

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
def decision (q b 𝔭 : ℕ) (s : St) : Option ℕ :=
  if rho q b s.i < s.f then search q b 𝔭 s.t s.i s.f s.D else none

/-- The position read in a state. -/
def queryOf (q b 𝔭 : ℕ) (s : St) : ℕ :=
  match decision q b 𝔭 s with
  | some _ => rho q b s.i
  | none => if s.f = rho q b s.i then s.f + 1 else s.f

/-- The state after reading digit `d`. -/
def update (q b 𝔭 : ℕ) (s : St) (d : Fin q) : St :=
  match decision q b 𝔭 s with
  | some h => (s.t + 1, s.f, s.f, s.D.set (rho q b s.i) d.val,
      if d.val = h then s.wins + 1 else s.wins, if d.val = h then s.losses else s.losses + 1)
  | none =>
    if s.f = rho q b s.i then (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses)
    else (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses)

/-- The state after a history of digits. -/
def stateOf (q b 𝔭 : ℕ) (v : List (Fin q)) : St := v.foldl (update q b 𝔭) init

/-! ### The unique witness -/

theorem countLast_spec (p : ℕ → Bool) (n : ℕ) :
    (countLast p n).1 = ((Finset.range n).filter (fun h => p h = true)).card ∧
      (0 < (countLast p n).1 → (countLast p n).2 < n ∧ p (countLast p n).2 = true ∧
        ∀ h < n, p h = true → h ≤ (countLast p n).2) := by
  induction n with
  | zero => simp [countLast]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n = true
    · have e : countLast p (n + 1) = ((countLast p n).1 + 1, n) := by simp [countLast, hp]
      rw [e, ite_eq_left hp, Finset.card_insert_of_notMem (by simp)]
      exact ⟨by rw [h1], fun _ => ⟨by omega, hp, fun h hh _ => by omega⟩⟩
    · have e : countLast p (n + 1) = countLast p n := by simp [countLast, hp]
      rw [e, ite_eq_right hp]
      refine ⟨h1, fun hpos => ?_⟩
      obtain ⟨a, b, c⟩ := h2 hpos
      refine ⟨by omega, b, fun h hh hph => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · exact c h hlt hph
      · exact absurd hph hp

/-- `unique` returns the only witness below `n`. -/
theorem unique_spec {p : ℕ → Bool} {n h : ℕ} (hu : unique p n = some h) :
    h < n ∧ p h = true ∧ ∀ h' < n, p h' = true → h' = h := by
  unfold unique at hu
  split_ifs at hu with hc
  simp only [Option.some.injEq] at hu
  subst hu
  obtain ⟨h1, h2⟩ := countLast_spec p n
  obtain ⟨ha, hb, hc'⟩ := h2 (by omega)
  refine ⟨ha, hb, fun h' hh' hp' => ?_⟩
  rw [hc] at h1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1.symm
  have hmem1 : h' ∈ (Finset.range n).filter (fun h => p h = true) := by simp [hh', hp']
  have hmem2 : (countLast p n).2 ∈ (Finset.range n).filter (fun h => p h = true) := by
    simp [ha, hb]
  rw [hx] at hmem1 hmem2
  simp only [Finset.mem_singleton] at hmem1 hmem2
  rw [hmem1, hmem2]

/-- If exactly one `h < n` satisfies `p`, `unique` returns it. -/
theorem unique_eq_of {p : ℕ → Bool} {n y : ℕ} (hy : y < n) (hs : ∀ h < n, p h = true ↔ h = y) :
    unique p n = some y := by
  obtain ⟨h1, h2⟩ := countLast_spec p n
  have hfilter : (Finset.range n).filter (fun h => p h = true) = {y} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hh, hp⟩
      exact (hs h hh).mp hp
    · rintro rfl
      exact ⟨hy, (hs h hy).mpr rfl⟩
  rw [hfilter, Finset.card_singleton] at h1
  obtain ⟨ha, hb, _⟩ := h2 (by omega)
  have : (countLast p n).2 = y := (hs _ ha).mp hb
  unfold unique
  rw [h1, this]
  rfl

end KLIndep.Gen3
