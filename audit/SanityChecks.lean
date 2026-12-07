import KLBase
import KLGen

/-!
# Sanity checks on the definitions of `StatementGeneral` and `StatementPartial`

Independent audit of commit 590f256 (branch `combined`).
Check with `lake build && lake env lean audit/SanityChecks.lean`.

The statements are written for this audit; the proofs may use the repository's lemmas
(the kernel checks them).
-/

namespace AuditSanity

open KLBase

/-! ### Digit grouping of `General.baseView` -/

theorem digitsVal_snoc (r : ℕ) (l : List (Fin r)) (d : Fin r) :
    General.digitsVal r (l ++ [d]) = General.digitsVal r l * r + d.val := by
  induction l with
  | nil => simp [General.digitsVal]
  | cons e l ih =>
    simp only [List.cons_append, General.digitsVal, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem digitsVal_range_map (r : ℕ) (g : ℕ → Fin r) (m : ℕ) :
    General.digitsVal r ((List.range m).map g) =
      ∑ j ∈ Finset.range m, (g j).val * r ^ (m - 1 - j) := by
  induction m with
  | zero => simp [General.digitsVal]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, digitsVal_snoc, ih,
      Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp

/-- Digit `n` of the base-`r^a` view is `Σ_{j<a} X(a n + j) · r^(a-1-j)`: digits
`a n, …, a n + a - 1`, most significant first. -/
theorem baseView_val (r a : ℕ) (X : ℕ → Fin r) (n : ℕ) :
    (General.baseView r a X n).val =
      ∑ j ∈ Finset.range a, (X (a * n + j)).val * r ^ (a - 1 - j) :=
  digitsVal_range_map r (fun j => X (a * n + j)) a

example (X : ℕ → Fin 3) (n : ℕ) :
    (General.baseView 3 2 X n).val = 3 * (X (2 * n)).val + (X (2 * n + 1)).val := by
  rw [baseView_val]
  simp [Finset.sum_range_succ]
  ring

/-! ### Undefinedness never counts as success -/

variable {q : ℕ}

theorem not_succeeds_of_transcript_undefined (s : PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ)
    (h : ¬(s.scan.transcript Y n).Dom) : ¬s.Succeeds Y := by
  rintro ⟨hdef, -⟩
  obtain ⟨v, hv, -⟩ := hdef n
  exact h (Part.dom_iff_mem.mpr ⟨v, hv⟩)

theorem not_succeeds_of_not_definedAt (s : PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ)
    (v : List (Fin q)) (hv : v ∈ s.scan.transcript Y n) (h : ¬s.DefinedAt v) :
    ¬s.Succeeds Y := by
  rintro ⟨hdef, -⟩
  obtain ⟨v', hv', hd⟩ := hdef n
  rw [Part.mem_unique hv hv'] at h
  exact h hd

/-- Scan rule undefined at a reached history: failure. -/
theorem not_succeeds_of_query_undefined (s : PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ)
    (v : List (Fin q)) (hv : v ∈ s.scan.transcript Y n) (h : ¬(s.scan.query v).Dom) :
    ¬s.Succeeds Y :=
  not_succeeds_of_not_definedAt s Y n v hv fun hd => h hd.1

/-- Stake (capital after some next digit) undefined at a reached history: failure. -/
theorem not_succeeds_of_stake_undefined (s : PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ)
    (v : List (Fin q)) (hv : v ∈ s.scan.transcript Y n) (d : Fin q) (m : ℕ)
    (h : ¬(s.approx (v ++ [d]) m).Dom) : ¬s.Succeeds Y :=
  not_succeeds_of_not_definedAt s Y n v hv fun hd => h (hd.2 d m)

/-- A strategy whose scan rule never halts succeeds on nothing, whatever its capital. -/
theorem not_succeeds_of_query_nowhere (s : PartialStrategy q)
    (h : ∀ v, ¬(s.scan.query v).Dom) (Y : ℕ → Fin q) : ¬s.Succeeds Y :=
  not_succeeds_of_query_undefined s Y 0 [] (Part.mem_some _) (h [])

/-! ### Partial-strategy KL randomness implies total-strategy KL randomness, directly -/

/-- A total strategy viewed as a partial one (constructed here independently). -/
noncomputable def embed (s : Strategy q) : PartialStrategy q where
  scan :=
    { query := fun v => Part.some (s.scan.query v)
      partrec_query := s.scan.computable_query
      fresh := by
        intro v n hn i hi j hj
        rw [Part.mem_some_iff] at hi hj
        subst hi
        subst hj
        exact s.scan.fresh v n hn }
  capital := s.capital
  approx := fun v n => Part.some (Classical.choose s.computable_capital v n)
  partrec_approx :=
    (Classical.choose_spec s.computable_capital).1.partrec.of_eq fun _ =>
      (Part.map_some _ _).symm
  approx_le := by
    intro v n x hx
    rw [Part.mem_some_iff] at hx
    subst hx
    exact (Classical.choose_spec s.computable_capital).2 v n

theorem embed_transcript (s : Strategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (embed s).scan.transcript Y n = Part.some (s.scan.transcript Y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((embed s).scan.transcript Y n).bind
        (fun v => ((embed s).scan.query v).map fun i => v ++ [Y i]) = _
    rw [ih, Part.bind_some]
    show (Part.some (s.scan.query (s.scan.transcript Y n))).map _ = _
    rw [Part.map_some]
    rfl

theorem embed_succeeds (s : Strategy q) (Y : ℕ → Fin q) (h : s.Succeeds Y) :
    (embed s).Succeeds Y := by
  refine ⟨fun n => ⟨s.scan.transcript Y n, ?_, trivial, fun _ _ => trivial⟩, fun bound => ?_⟩
  · rw [embed_transcript]
    exact Part.mem_some _
  · obtain ⟨n, hn⟩ := h bound
    exact ⟨n, s.scan.transcript Y n, by rw [embed_transcript]; exact Part.mem_some _, hn⟩

/-- **Direct** proof: KL random against partial strategies ⇒ KL random against total ones. -/
theorem klRandom_of_partialKLRandom {Y : ℕ → Fin q} (h : PartialKLRandom q Y) :
    KLRandom q Y ∧ General.KLRandom q Y := by
  have hK : KLRandom q Y := fun s hs => h (embed s) (embed_succeeds s Y hs)
  exact ⟨hK, (KLGen.general_klRandom_iff Y).mpr hK⟩

/-! ### Computable sequences are not KL random (any alphabet, every definition) -/

theorem computable_not_random {q : ℕ} (hq : 2 ≤ q) {Y : ℕ → Fin q} (hY : Computable Y) :
    ¬KLRandom q Y ∧ ¬General.KLRandom q Y ∧ ¬PartialKLRandom q Y :=
  ⟨not_klRandom_of_computable hq hY, KLGen.general_not_klRandom_of_computable hq hY,
    not_partialKLRandom_of_computable hq hY⟩

/-- The base-`r^a` view of a computable sequence is computable. -/
theorem computable_baseView {r a : ℕ} [NeZero r] {X : ℕ → Fin r} (hX : Computable X) :
    Computable (General.baseView r a X) := by
  have hidx : Computable (fun p : ℕ × ℕ => a * p.1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.fst)
      Primrec.snd).to_comp
  have hw : Computable (fun n : ℕ => (List.range a).map fun j => X (a * n + j)) :=
    KLBase.Selection.computable_range_map (Computable.const a) (hX.comp hidx).to₂
  exact ((KLGen.primrec_toDigit (r := r) a).to_comp.comp hw).of_eq fun n =>
    (KLGen.baseView_eq_toDigit a X n).symm

/-- In every base `r^a` (`r ≥ 2`, `a ≥ 1`) the view of a computable sequence is not KL
random, for total and for partial strategies. -/
theorem computable_view_not_random {r a : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) {X : ℕ → Fin r}
    (hX : Computable X) :
    ¬General.KLRandom (r ^ a) (General.baseView r a X) ∧
      ¬PartialKLRandom (r ^ a) (General.baseView r a X) := by
  haveI : NeZero r := ⟨by omega⟩
  have hq : 2 ≤ r ^ a := le_trans hr (Nat.le_self_pow (by omega) r)
  have hc := computable_baseView (a := a) hX
  exact ⟨(computable_not_random hq hc).2.1, (computable_not_random hq hc).2.2⟩

/-! ### Martin-Löf randomness -/

theorem exists_mlRandom (q : ℕ) [NeZero q] :
    (∃ Y : ℕ → Fin q, General.MLRandom q Y) ∧ ∃ Y : ℕ → Fin q, MLRandom q Y :=
  ⟨KLGen.general_exists_mlRandom q, KLBase.exists_mlRandom q⟩

theorem mlRandom_imp_klRandom {q : ℕ} [NeZero q] {Y : ℕ → Fin q} (hY : General.MLRandom q Y) :
    General.KLRandom q Y ∧ KLRandom q Y ∧ PartialKLRandom q Y :=
  ⟨KLGen.general_klRandom_of_mlRandom hY, MLRandom.klRandom_of_neZero hY,
    MLRandom.partialKLRandom hY⟩

theorem mlRandom_view_iff {r a : ℕ} [NeZero r] (ha : 1 ≤ a) (X : ℕ → Fin r) :
    General.MLRandom (r ^ a) (General.baseView r a X) ↔ General.MLRandom r X :=
  KLGen.general_mlRandom_baseView_iff (by omega) X

/-! ### Non-degeneracy of every notion in every base -/

theorem nondegenerate_alphabet {q : ℕ} (hq : 2 ≤ q) :
    (∃ Y : ℕ → Fin q, General.KLRandom q Y ∧ KLRandom q Y ∧ PartialKLRandom q Y) ∧
      ∃ Y : ℕ → Fin q, ¬General.KLRandom q Y ∧ ¬KLRandom q Y ∧ ¬PartialKLRandom q Y := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨Y, hY⟩ := (exists_mlRandom q).1
  refine ⟨⟨Y, mlRandom_imp_klRandom hY⟩, ⟨fun _ => ⟨0, by omega⟩, ?_⟩⟩
  have h := computable_not_random hq (Computable.const (⟨0, by omega⟩ : Fin q))
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem nondegenerate_views {r a : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) :
    (∃ X : ℕ → Fin r, PartialKLRandom (r ^ a) (General.baseView r a X) ∧
        General.KLRandom (r ^ a) (General.baseView r a X)) ∧
      ∃ X : ℕ → Fin r, ¬PartialKLRandom (r ^ a) (General.baseView r a X) ∧
        ¬General.KLRandom (r ^ a) (General.baseView r a X) := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨X, hX⟩ := (exists_mlRandom r).1
  have hv := (mlRandom_view_iff ha X).mpr hX
  refine ⟨⟨X, (mlRandom_imp_klRandom hv).2.2, (mlRandom_imp_klRandom hv).1⟩,
    ⟨fun _ => ⟨0, by omega⟩, ?_⟩⟩
  have h := computable_view_not_random hr ha (Computable.const (⟨0, by omega⟩ : Fin r))
  exact ⟨h.2, h.1⟩

end AuditSanity

#print axioms AuditSanity.baseView_val
#print axioms AuditSanity.not_succeeds_of_stake_undefined
#print axioms AuditSanity.not_succeeds_of_query_nowhere
#print axioms AuditSanity.klRandom_of_partialKLRandom
#print axioms AuditSanity.computable_not_random
#print axioms AuditSanity.computable_view_not_random
#print axioms AuditSanity.exists_mlRandom
#print axioms AuditSanity.mlRandom_imp_klRandom
#print axioms AuditSanity.mlRandom_view_iff
#print axioms AuditSanity.nondegenerate_alphabet
#print axioms AuditSanity.nondegenerate_views
