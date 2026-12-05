module

public import KLGen.Prefix
public import Klr.PoolAdvice

/-!
# Finite advice and the three finite pool tests

All functions in this file act on finite answer words. A scan is fed the
successive prefixes of that word; these are not the scan's input-space
transcripts. The finite advice is chosen once, before the requested pool size.
The associated computability and exhaustive-search theorems are in
`PoolAdviceComputable` and `PoolSearch`.
-/

@[expose] public section

namespace KLGen.PoolAdvice

open KLBase

variable {𝔯 : ℕ} [NeZero 𝔯]

/-- A fixed finite list of total scans has a total query dispatcher. Indices
outside the list are harmlessly assigned the constant-zero query. -/
def query : List (ScanRule 𝔯) → ℕ → List (Fin 𝔯) → ℕ
  | [], _, _ => 0
  | π :: _, 0, s => π.query s
  | _ :: ps, i + 1, s => query ps i s

theorem query_of_getElem? {rules : List (ScanRule 𝔯)} {i : ℕ} {π : (ScanRule 𝔯)}
    (hi : rules[i]? = some π) (s : List (Fin 𝔯)) : query rules i s = π.query s := by
  induction rules generalizing i with
  | nil => simp at hi
  | cons ρ rules ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst ρ; rfl
    | succ i => exact ih (by simpa using hi)

/-- One Boolean table and one rational table, indexed by encodings of finite prefixes. -/
abbrev Table := Klr.PoolAdvice.Table

/-- Exactly the finite data hard-coded into a pool search (shared with the binary case). -/
abbrev Advice := Klr.PoolAdvice.Advice

/-- The clopen approximation is determined by one finite prefix. -/
def highTable (A : Advice) (i : ℕ) (s : List (Fin 𝔯)) : Bool :=
  ((A.tables.getD i ([], [])).1).getD (Encodable.encode (s.take A.depth)) false

/-- The rational-valued cylinder approximation uses the same finite prefix. -/
def approxTable (A : Advice) (i : ℕ) (s : List (Fin 𝔯)) : ℚ :=
  ((A.tables.getD i ([], [])).2).getD (Encodable.encode (s.take A.depth)) 0

/-- Whether a fixed scan queries a position in its first `V` steps. -/
def readsBefore (rules : List (ScanRule 𝔯)) (i a V : ℕ) (s : List (Fin 𝔯)) : Bool :=
  (List.range V).any fun t => decide (query rules i (s.take t) = a)

theorem readsBefore_eq_true (rules : List (ScanRule 𝔯)) (i a V : ℕ) (s : List (Fin 𝔯)) :
    readsBefore rules i a V s = true ↔
      ∃ t < V, query rules i (s.take t) = a := by
  simp [readsBefore, List.any_eq_true]

/-- Fraction of the listed pool read by the finite horizon. Repetitions count
with multiplicity here; the acceptance predicate separately checks nodup. -/
def finiteReads (rules : List (ScanRule 𝔯)) (i : ℕ) (G : List ℕ) (V : ℕ)
    (s : List (Fin 𝔯)) : ℚ :=
  (G.countP (fun a => readsBefore rules i a V s) : ℚ) / G.length

/-- Exact uniform expectation of a rational function of `n` uniform digits. -/
def average (n : ℕ) (f : List (Fin 𝔯) → ℚ) : ℚ := KLGen.average 𝔯 n f

/-- Common cylinder depth for advice and the finite scan computation. -/
def testDepth (A : Advice) (V : ℕ) : ℕ := max V A.depth

/-- Finite approximation to the measure of the high-set points missing a
member of the pool. -/
def highMiss (rules : List (ScanRule 𝔯)) (A : Advice) (G : List ℕ) (V i : ℕ) : ℚ :=
  average (testDepth A V) fun s =>
    if highTable A i s && decide (finiteReads rules i G V s < 1) then 1 else 0

/-- Exact finite L1 distance from the rational cylinder advice. -/
def distance (rules : List (ScanRule 𝔯)) (A : Advice) (G : List ℕ) (V i : ℕ) : ℚ :=
  average (testDepth A V) fun s =>
    |finiteReads rules i G V s - approxTable A i s|

/-- The paper numbers scans from one; our zero-based scan i has weight
`(1/2)^(i+1)`. -/
def weight (i : ℕ) : ℚ := Klr.PoolAdvice.weight i

/-- Weighted finite-time read mass of all D fixed scans. -/
def weightedMass (rules : List (ScanRule 𝔯)) (A : Advice) (G : List ℕ) (V : ℕ) : ℚ :=
  ((List.range rules.length).map fun i =>
    weight i * average (testDepth A V) (finiteReads rules i G V)).sum

/-- A candidate is a finite pool and a finite scan horizon. -/
abbrev Candidate := Klr.PoolAdvice.Candidate

/-- The exact mathematical specification of the finite checker. This contains
no limiting functions, Borel sets, convergence moduli, or oracle calls. -/
def Accepted (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ) (C : Candidate) : Prop :=
  C.1.length = M ∧ C.1.Nodup ∧
  (∀ a ∈ C.1, A.positionBound ≤ a) ∧
  (∀ i < A.protectedCount, highMiss rules A C.1 C.2 i < 3 * A.error) ∧
  (∀ i < A.protectedCount, distance rules A C.1 C.2 i < 3 * A.error) ∧
  A.threshold < weightedMass rules A C.1 C.2

/-- The exact prefix interpretation of the finite high-set advice. -/
def highSet (A : Advice) (i : ℕ) : Set (ℕ → Fin 𝔯) :=
  {Z | highTable A i (inputPrefix Z A.depth) = true}

/-- The exact prefix interpretation of the finite rational advice. -/
def approx (A : Advice) (i : ℕ) (Z : (ℕ → Fin 𝔯)) : ℝ :=
  approxTable A i (inputPrefix Z A.depth)

end KLGen.PoolAdvice
