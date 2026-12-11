module

public import KLIndep.Windows.FinalPool
public import KLGen.LM.PoolAcceptance
public import Klr.EffectiveNormalization

/-!
# The pool-producing program for multi-window pools

A candidate is a list of (window, offset, length) triples together with a finite horizon. The
finite verifier checks the structural conditions of `Structured` and the three exact rational
tests of `KLGen.PoolAdvice.Accepted` on the expanded pool. The exhaustive search over candidates
is one partial-recursive program whose only input is the requested pool size; it outputs the
expanded pool.
-/

@[expose] public section

namespace KLIndep.Windows

open KLBase KLGen PoolAdvice

variable {𝔯 : ℕ} [NeZero 𝔯]

theorem expand_eq_foldl (W : WinSys) (T : List (ℕ × ℕ × ℕ)) :
    expand W T = T.foldl (fun acc x => acc ++ W.interval x.1 x.2.1 x.2.2) [] := by
  have h : ∀ (T : List (ℕ × ℕ × ℕ)) (acc : List ℕ),
      T.foldl (fun acc x => acc ++ W.interval x.1 x.2.1 x.2.2) acc = acc ++ expand W T := by
    intro T
    induction T with
    | nil => simp [expand]
    | cons x T ih => intro acc; simp [ih, expand, List.flatMap_cons]
  rw [h T []]; simp

theorem computable_interval (W : WinSys) :
    Computable (fun x : ℕ × ℕ × ℕ => W.interval x.1 x.2.1 x.2.2) := by
  have hp : Computable (fun x : ℕ × ℕ × ℕ => W.pts x.1) := W.computable_pts.comp Computable.fst
  have hd : Computable (fun x : ℕ × ℕ × ℕ => (W.pts x.1).drop x.2.1) :=
    Primrec.list_drop.to_comp.comp (Computable.fst.comp Computable.snd) hp
  exact Primrec.list_take.to_comp.comp (Computable.snd.comp Computable.snd) hd

theorem computable_expand (W : WinSys) : Computable (expand W) := by
  have hstep : Computable₂ (fun (acc : List ℕ) (x : ℕ × ℕ × ℕ) =>
      acc ++ W.interval x.1 x.2.1 x.2.2) :=
    Computable.list_append.comp Computable.fst ((computable_interval W).comp Computable.snd)
  exact (Klr.computable_list_foldl _ hstep []).of_eq fun T => (expand_eq_foldl W T).symm

/-- The structural test. -/
def structCheck (W : WinSys) (w L₀ m₁ M : ℕ) (T : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (T.length = w) && nodupCheck (T.map Prod.fst) &&
    T.all (fun x => decide (m₁ ≤ x.1) && decide (L₀ ≤ x.2.2) &&
      decide (x.2.1 + x.2.2 ≤ (W.pts x.1).length)) &&
    decide ((expand W T).length = M)

theorem structCheck_eq_true (W : WinSys) (w L₀ m₁ M : ℕ) (T : List (ℕ × ℕ × ℕ)) :
    structCheck W w L₀ m₁ M T = true ↔ Structured W w L₀ m₁ M T := by
  simp only [structCheck, Bool.and_eq_true, decide_eq_true_eq, nodupCheck_eq_true,
    List.all_eq_true, Structured, and_assoc]

theorem computable_structCheck (W : WinSys) (w L₀ m₁ : ℕ) :
    Computable₂ (structCheck W w L₀ m₁) := by
  have hT : Computable (fun p : ℕ × List (ℕ × ℕ × ℕ) => p.2) := Computable.snd
  have h₁ := Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hT) (Computable.const w)
  have h₂ := computable_nodupCheck.comp
    ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp.comp hT)
  have hx : Computable₂ (fun (_ : ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) =>
      decide (m₁ ≤ x.1) && decide (L₀ ≤ x.2.2) &&
        decide (x.2.1 + x.2.2 ≤ (W.pts x.1).length)) := by
    have hx1 : Computable (fun q : (ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hx2 : Computable (fun q : (ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => q.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hx3 : Computable (fun q : (ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => q.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have ha := Primrec.nat_le.decide.to_comp.comp (Computable.const m₁) hx1
    have hb := Primrec.nat_le.decide.to_comp.comp (Computable.const L₀) hx3
    have hc := Primrec.nat_le.decide.to_comp.comp (Primrec.nat_add.to_comp.comp hx2 hx3)
      (Computable.list_length.comp (W.computable_pts.comp hx1))
    exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp ha hb) hc
  have h₃ := Klr.SparseSearch.computable_list_all hT hx
  have h₄ := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp ((computable_expand W).comp hT)) Computable.fst
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h₁ h₂) h₃) h₄

/-- A multi-window candidate: triples and a finite horizon. -/
abbrev WCandidate := List (ℕ × ℕ × ℕ) × ℕ

/-- The complete finite verifier. -/
def checkW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ)
    (C : WCandidate) : Bool :=
  structCheck W w L₀ m₁ M C.1 && check rules A M (expand W C.1, C.2)

/-- Its mathematical specification. -/
def AcceptedW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ)
    (C : WCandidate) : Prop :=
  Structured W w L₀ m₁ M C.1 ∧ Accepted rules A M (expand W C.1, C.2)

theorem checkW_eq_true (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice)
    (M : ℕ) (C : WCandidate) :
    checkW W w L₀ m₁ rules A M C = true ↔ AcceptedW W w L₀ m₁ rules A M C := by
  simp only [checkW, AcceptedW, Bool.and_eq_true, structCheck_eq_true, check_eq_true]

theorem computable_checkW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) :
    Computable₂ (checkW W w L₀ m₁ rules A) := by
  have hM : Computable (fun q : ℕ × WCandidate => q.1) := Computable.fst
  have hT : Computable (fun q : ℕ × WCandidate => q.2.1) := Computable.fst.comp Computable.snd
  have hV : Computable (fun q : ℕ × WCandidate => q.2.2) := Computable.snd.comp Computable.snd
  have h₁ := (computable_structCheck W w L₀ m₁).comp hM hT
  have h₂ := (computable_check rules A).comp hM (((computable_expand W).comp hT).pair hV)
  exact Primrec.and.to_comp.comp h₁ h₂

/-- One trial of the exhaustive search. -/
def trialW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M n : ℕ) :
    Option WCandidate :=
  (@Encodable.decode WCandidate (inferInstance : Primcodable WCandidate).toEncodable n).bind
    fun C => if checkW W w L₀ m₁ rules A M C then some C else none

theorem computable_trialW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) :
    Computable₂ (trialW W w L₀ m₁ rules A) := by
  have hf : Computable₂ (fun M C => if checkW W w L₀ m₁ rules A M C then some C else none) := by
    have h := Computable.cond (computable_checkW W w L₀ m₁ rules A)
      (Computable.option_some.comp Computable.snd) (Computable.const none)
    exact h.of_eq fun _ => by simp [Bool.cond_eq_ite]
  exact Computable.bind_decode_iff.mpr hf

/-- The exhaustive search. -/
def searchW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ) :
    Part WCandidate :=
  Nat.rfindOpt (trialW W w L₀ m₁ rules A M)

theorem searchW_spec {W : WinSys} {w L₀ m₁ : ℕ} {rules : List (ScanRule 𝔯)} {A : Advice}
    {M : ℕ} {C : WCandidate} (hC : C ∈ searchW W w L₀ m₁ rules A M) :
    AcceptedW W w L₀ m₁ rules A M C := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hC
  simp only [trialW, Option.mem_bind_iff] at hn
  obtain ⟨B, _, hB⟩ := hn
  split_ifs at hB with hv
  · have he : B = C := Option.mem_some_iff.mp hB
    exact (checkW_eq_true W w L₀ m₁ rules A M C).mp (he ▸ hv)
  · simp at hB

theorem searchW_dom (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ)
    {C : WCandidate} (hC : AcceptedW W w L₀ m₁ rules A M C) :
    (searchW W w L₀ m₁ rules A M).Dom := by
  apply Nat.rfindOpt_dom.mpr
  refine ⟨@Encodable.encode WCandidate (inferInstance : Primcodable WCandidate).toEncodable C,
    C, ?_⟩
  simp only [trialW, Encodable.encodek, Option.bind_some]
  rw [(checkW_eq_true W w L₀ m₁ rules A M C).mpr hC]
  exact Option.mem_some_self C

/-- The pool-producing partial function. -/
def poolW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) (M : ℕ) :
    Part (List ℕ) :=
  (searchW W w L₀ m₁ rules A M).map fun C => expand W C.1

theorem partrec_poolW (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯)) (A : Advice) :
    Partrec (poolW W w L₀ m₁ rules A) :=
  (Partrec.rfindOpt (computable_trialW W w L₀ m₁ rules A)).map
    ((computable_expand W).comp (Computable.fst.comp Computable.snd))

/-- One fixed program that eventually returns accepted multi-window pools. -/
theorem exists_eventual_poolW_program (W : WinSys) (w L₀ m₁ : ℕ) (rules : List (ScanRule 𝔯))
    (A : Advice) (h : ∀ᶠ M in Filter.atTop, ∃ C, AcceptedW W w L₀ m₁ rules A M C) :
    ∃ e : Nat.Partrec.Code, ∀ᶠ M in Filter.atTop, ∃ C : WCandidate,
      encodePool (expand W C.1) ∈ e.eval M ∧ AcceptedW W w L₀ m₁ rules A M C := by
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp (partrec_poolW W w L₀ m₁ rules A)
  refine ⟨e, ?_⟩
  filter_upwards [h] with M hM
  obtain ⟨C₀, hC₀⟩ := hM
  obtain ⟨C, hC⟩ := Part.dom_iff_mem.mp (searchW_dom W w L₀ m₁ rules A M hC₀)
  refine ⟨C, ?_, searchW_spec hC⟩
  have hmem : expand W C.1 ∈ poolW W w L₀ m₁ rules A M := Part.mem_map _ hC
  rw [he]
  simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some]
  exact Part.mem_map encodePool hmem

end KLIndep.Windows
