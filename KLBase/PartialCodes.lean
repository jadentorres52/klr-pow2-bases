module

public import KLBase.StatementPartial
public import KLBase.Totalize

/-!
# Program codes for partial strategies

A partial strategy is given by partial recursive functions; we fix program codes `cq` for
its scan rule and `cr` for its capital approximations, and relate the bounded runs used by
the scheduler of `KLBase.Totalize` (`queryAt`, `approxAt`, `readyAt`) to the partial
functions themselves.
-/

@[expose] public section

namespace KLBase.Totalize

open Nat.Partrec (Code)

variable {q : ℕ}

/-! ### Codes for a partial strategy -/

theorem exists_query_code (π : PartialScanRule q) :
    ∃ cq : Code, ∀ v : List (Fin q), cq.eval (Encodable.encode v) = π.query v := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp π.partrec_query
  refine ⟨c, fun v => ?_⟩
  rw [hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
  exact Part.map_id' (fun n => Encodable.encode_nat n) _

theorem exists_approx_code (s : PartialStrategy q) :
    ∃ cr : Code, ∀ (v : List (Fin q)) (n : ℕ),
      cr.eval (Encodable.encode (v, n)) =
        (s.approx v n).map fun x => Encodable.encode (x.num, x.den) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp s.partrec_approx
  refine ⟨c, fun v n => ?_⟩
  rw [hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_map]
  rfl

section Codes

variable {s : PartialStrategy q} {cq cr : Code}

/-- `cq` computes the scan rule of `s`. -/
def QueryCode (s : PartialStrategy q) (cq : Code) : Prop :=
  ∀ v : List (Fin q), cq.eval (Encodable.encode v) = s.scan.query v

/-- `cr` computes the capital approximations of `s`. -/
def ApproxCode (s : PartialStrategy q) (cr : Code) : Prop :=
  ∀ (v : List (Fin q)) (n : ℕ), cr.eval (Encodable.encode (v, n)) =
    (s.approx v n).map fun x => Encodable.encode (x.num, x.den)

theorem mem_query_of_queryAt (hcq : QueryCode s cq) {v : List (Fin q)} {t p : ℕ}
    (h : queryAt cq v t = some p) : p ∈ s.scan.query v := by
  rw [← hcq v]
  exact Code.evaln_sound h

theorem queryAt_complete (hcq : QueryCode s cq) {v : List (Fin q)} {p : ℕ}
    (h : p ∈ s.scan.query v) : ∃ t, queryAt cq v t = some p := by
  rw [← hcq v] at h
  exact Code.evaln_complete.mp h

theorem queryAt_mono {v : List (Fin q)} {t t' p : ℕ} (htt : t ≤ t')
    (h : queryAt cq v t = some p) : queryAt cq v t' = some p :=
  Code.evaln_mono htt h

/-- The approximation of the capital at `v` at precision `n`, run for `t` steps. -/
def approxRun (cr : Code) (v : List (Fin q)) (n t : ℕ) : Option ℚ :=
  (cr.evaln t (Encodable.encode (v, n))).map decodeRat

theorem approxAt_eq_approxRun (cr : Code) (v : List (Fin q)) (t : ℕ) (d : Fin q) :
    approxAt cr v t d = approxRun cr (v ++ [d]) (precision v) t := rfl

theorem mem_approx_of_approxRun (hcr : ApproxCode s cr) {v : List (Fin q)} {n t : ℕ}
    {x : ℚ} (h : approxRun cr v n t = some x) : x ∈ s.approx v n := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := Code.evaln_sound hk
  rw [hcr] at hmem
  obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp hmem
  rw [decodeRat_encode]
  exact hy

theorem approxRun_complete (hcr : ApproxCode s cr) {v : List (Fin q)} {n : ℕ} {x : ℚ}
    (h : x ∈ s.approx v n) : ∃ t, approxRun cr v n t = some x := by
  have hmem : Encodable.encode (x.num, x.den) ∈ cr.eval (Encodable.encode (v, n)) := by
    rw [hcr]
    exact (Part.mem_map_iff _).mpr ⟨x, h, rfl⟩
  obtain ⟨t, ht⟩ := Code.evaln_complete.mp hmem
  refine ⟨t, ?_⟩
  simp only [approxRun]
  rw [Option.mem_def.mp ht, Option.map_some, decodeRat_encode]

theorem approxRun_mono {v : List (Fin q)} {n t t' : ℕ} {x : ℚ} (htt : t ≤ t')
    (h : approxRun cr v n t = some x) : approxRun cr v n t' = some x := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨k, Code.evaln_mono htt hk, rfl⟩

theorem primrec_approxRun (cr : Code) :
    Primrec (fun p : (List (Fin q) × ℕ) × ℕ => approxRun cr p.1.1 p.1.2 p.2) :=
  Primrec.option_map
    (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const cr)).pair (Primrec.encode.comp Primrec.fst)))
    (primrec_decodeRat.comp Primrec.snd).to₂

theorem mem_approx_of_approxAt (hcr : ApproxCode s cr) {v : List (Fin q)} {t : ℕ}
    {d : Fin q} {x : ℚ} (h : approxAt cr v t d = some x) :
    x ∈ s.approx (v ++ [d]) (precision v) := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := Code.evaln_sound hk
  rw [hcr] at hmem
  obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp hmem
  rw [decodeRat_encode]
  exact hy

theorem approxAt_complete (hcr : ApproxCode s cr) {v : List (Fin q)} {d : Fin q}
    (h : (s.approx (v ++ [d]) (precision v)).Dom) : ∃ t x, approxAt cr v t d = some x := by
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
  have hmem : Encodable.encode (x.num, x.den) ∈
      cr.eval (Encodable.encode (v ++ [d], precision v)) := by
    rw [hcr]
    exact (Part.mem_map_iff _).mpr ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := Code.evaln_complete.mp hmem
  refine ⟨t, x, ?_⟩
  simp only [approxAt]
  rw [Option.mem_def.mp ht, Option.map_some, decodeRat_encode]

theorem approxAt_mono {v : List (Fin q)} {t t' : ℕ} {d : Fin q} {x : ℚ} (htt : t ≤ t')
    (h : approxAt cr v t d = some x) : approxAt cr v t' d = some x := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨k, Code.evaln_mono htt hk, rfl⟩

theorem readyAt_eq_some_iff {v : List (Fin q)} {t p : ℕ} :
    readyAt cq cr v t = some p ↔
      queryAt cq v t = some p ∧ ∀ d, ∃ x, approxAt cr v t d = some x := by
  unfold readyAt
  constructor
  · intro h
    split at h
    · rename_i hall
      refine ⟨h, fun d => ?_⟩
      have hd := List.all_eq_true.mp hall d (List.mem_finRange d)
      exact Option.isSome_iff_exists.mp hd
    · simp at h
  · rintro ⟨hq, hd⟩
    rw [ite_eq_left (List.all_eq_true.mpr fun d _ => Option.isSome_iff_exists.mpr (hd d)), hq]

theorem readyAt_mono {v : List (Fin q)} {t t' p : ℕ} (htt : t ≤ t')
    (h : readyAt cq cr v t = some p) : readyAt cq cr v t' = some p := by
  obtain ⟨hq, hd⟩ := readyAt_eq_some_iff.mp h
  refine readyAt_eq_some_iff.mpr ⟨queryAt_mono htt hq, fun d => ?_⟩
  obtain ⟨x, hx⟩ := hd d
  exact ⟨x, approxAt_mono htt hx⟩

end Codes

end KLBase.Totalize
