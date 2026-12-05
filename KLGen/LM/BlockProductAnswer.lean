module

public import KLGen.LM.BlockProduct

/-!
# Fair and class-uniform next answers under the infinite block law

Parent and child transcript events depend on finitely many coordinates. Their
probabilities under the constructed infinite law therefore agree with one
sufficiently late finite stage. At that stage the affine next-answer theorem
applies, including after partial rank loss. The statements are mass identities,
valid also for null parent events:

* at every query, children whose digits have the same residue have equal mass;
* at a query that is not forced (no block loses rank there), every child has a
  `1/𝔯` share of the parent mass.
-/

@[expose] public section

namespace KLGen.BlockProductAnswer

open MeasureTheory ProbabilityTheory KLBase AffineAnswer StoppingTranscript
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- A query is forced when its own block loses unread rank at that query. -/
def forced (B : ℕ → AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Prop :=
  ∃ k, π.query v ∈ (B k).support ∧ (B k).remainingRank π (v ++ [0]) < (B k).remainingRank π v

/-- The child transcript also specifies the next queried input digit. -/
theorem inputEvent_snoc (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (b : Fin 𝔯) :
    inputEvent π (v ++ [b]) = inputEvent π v ∩ digitEvent (π.query v) b := by
  ext X
  constructor
  · intro h
    change π.transcript X (v ++ [b]).length = v ++ [b] at h
    simp only [List.length_append, List.length_singleton] at h
    have ht := π.transcript_take X (m := v.length) (n := v.length + 1) (by omega)
    rw [h] at ht
    have hp : π.transcript X v.length = v := by simpa using ht.symm
    rw [ScanRule.transcript_succ, hp] at h
    have hb : X (π.query v) = b := by simpa using List.append_cancel_left h
    exact ⟨hp, hb⟩
  · rintro ⟨hp, hb⟩
    change π.transcript X v.length = v at hp
    change X (π.query v) = b at hb
    change π.transcript X (v ++ [b]).length = v ++ [b]
    simp only [List.length_append, List.length_singleton, ScanRule.transcript_succ, hp, hb]

theorem inputEvent_snoc_subset (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (b : Fin 𝔯) :
    inputEvent π (v ++ [b]) ⊆ inputEvent π v := by
  rw [inputEvent_snoc]
  exact Set.inter_subset_left

/-- The other members of a finite prefix, with one selected block removed. -/
def otherPrefix (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) :
    {i : Fin n // i.val ≠ k} → AffineBlock 𝔯 𝔭 :=
  fun i => B i.val.val

theorem prefixEvent_eq_otherPrefix (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) (hk : k < n) :
    PrefixStage.prefixEvent B n =
      AffineBlock.familyEvent (otherPrefix B n k) ∩ (B k).event := by
  ext X
  rw [PrefixStage.mem_prefixEvent]
  change (∀ j < n, X ∈ (B j).event) ↔
    (∀ i : {i : Fin n // i.val ≠ k}, X ∈ (B i.val.val).event) ∧ X ∈ (B k).event
  constructor
  · intro h
    exact ⟨fun i => h i.val.val i.val.isLt, h k hk⟩
  · rintro ⟨h, hkX⟩ j hj
    by_cases he : j = k
    · simpa [he] using hkX
    · exact h ⟨⟨j, hj⟩, he⟩

theorem prefixEvent_inter_inputEvent (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) (hk : k < n)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    PrefixStage.prefixEvent B n ∩ inputEvent π v = history (otherPrefix B n k) (B k) π v := by
  rw [prefixEvent_eq_otherPrefix B n k hk]
  rfl

/-- Stage masses of a child transcript are the scaled uniform masses of the history. -/
theorem law_child_eq (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) (hk : k < n) (π : ScanRule 𝔯)
    (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    PrefixStage.law B n (inputEvent π (v ++ [e])) =
      (uniformMeasure 𝔯 (PrefixStage.prefixEvent B n))⁻¹ *
        uniformMeasure 𝔯 (history (otherPrefix B n k) (B k) π v ∩ digitEvent (π.query v) e) := by
  rw [PrefixStage.law_eq_cond, cond_apply (PrefixStage.measurableSet_prefixEvent B n),
    inputEvent_snoc, ← Set.inter_assoc, prefixEvent_inter_inputEvent B n k hk]

theorem law_parent_eq (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) (hk : k < n) (π : ScanRule 𝔯)
    (v : List (Fin 𝔯)) :
    PrefixStage.law B n (inputEvent π v) =
      (uniformMeasure 𝔯 (PrefixStage.prefixEvent B n))⁻¹ *
        uniformMeasure 𝔯 (history (otherPrefix B n k) (B k) π v) := by
  rw [PrefixStage.law_eq_cond, cond_apply (PrefixStage.measurableSet_prefixEvent B n),
    prefixEvent_inter_inputEvent B n k hk]

/-- At a finite prefix stage, same-residue children have equal mass. -/
theorem prefix_child_mass_class (B : ℕ → AffineBlock 𝔯 𝔭) (n k : ℕ) (hk : k < n)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (e e' : Fin 𝔯) (hres : res 𝔭 e = res 𝔭 e') :
    PrefixStage.law B n (inputEvent π (v ++ [e])) =
      PrefixStage.law B n (inputEvent π (v ++ [e'])) := by
  rw [law_child_eq B n k hk, law_child_eq B n k hk,
    mass_next_digit_class (otherPrefix B n k) (B k) π v e e' hres]

/-- The finite-prefix child identity, with the queried block isolated from all others. -/
theorem prefix_child_mass_of_no_rank_drop (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (n k : ℕ) (hk : k < n) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ (B k).support)
    (hnodrop : ¬(B k).remainingRank π (v ++ [0]) < (B k).remainingRank π v) (e : Fin 𝔯) :
    PrefixStage.law B n (inputEvent π (v ++ [e])) =
      ((𝔯 : ℝ≥0∞)⁻¹) * PrefixStage.law B n (inputEvent π v) := by
  rw [law_child_eq B n k hk, law_parent_eq B n k hk,
    mass_next_digit_of_no_rank_drop (otherPrefix B n k) (B k) (fun i => hdis i.property)
      π v hq hnodrop e]
  ring

/-- The finite-prefix child identity for a query outside every block. -/
theorem prefix_child_mass_of_free (B : ℕ → AffineBlock 𝔯 𝔭)
    (n : ℕ) (hn : 0 < n) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hfree : ∀ k, π.query v ∉ (B k).support) (e : Fin 𝔯) :
    PrefixStage.law B n (inputEvent π (v ++ [e])) =
      ((𝔯 : ℝ≥0∞)⁻¹) * PrefixStage.law B n (inputEvent π v) := by
  rw [law_child_eq B n 0 hn, law_parent_eq B n 0 hn,
    mass_next_digit_of_free (otherPrefix B n 0) (B 0) π v (hfree 0)
      (fun i => hfree i.val.val) e]
  ring

/-- The finite coordinates needed to distinguish a parent transcript and its children. -/
def nextSupport (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Finset ℕ :=
  insert (π.query v) (π.queriedPositions v)

theorem parent_dependsOn_nextSupport (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ inputEvent π v) (nextSupport π v : Set ℕ) :=
  (π.dependsOn_inputEvent v).mono (by intro q hq; exact Finset.mem_insert_of_mem hq)

theorem child_dependsOn_nextSupport (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (b : Fin 𝔯) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ inputEvent π (v ++ [b])) (nextSupport π v : Set ℕ) := by
  simpa only [nextSupport, π.queriedPositions_snoc] using π.dependsOn_inputEvent (v ++ [b])

theorem parent_mass_eq_stage (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (n : ℕ)
    (hn : BlockProduct.cutoff B (nextSupport π v) ≤ n) :
    BlockProduct.law B hdis (inputEvent π v) = PrefixStage.law B n (inputEvent π v) :=
  BlockProduct.law_apply_eq_stage B hdis (nextSupport π v) (inputEvent π v)
    (parent_dependsOn_nextSupport π v) n hn

theorem child_mass_eq_stage (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (b : Fin 𝔯)
    (n : ℕ) (hn : BlockProduct.cutoff B (nextSupport π v) ≤ n) :
    BlockProduct.law B hdis (inputEvent π (v ++ [b])) =
      PrefixStage.law B n (inputEvent π (v ++ [b])) :=
  BlockProduct.law_apply_eq_stage B hdis (nextSupport π v) (inputEvent π (v ++ [b]))
    (child_dependsOn_nextSupport π v b) n hn

/-- Under the infinite law, children with the same residue always have equal mass. -/
theorem child_mass_class (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (e e' : Fin 𝔯) (hres : res 𝔭 e = res 𝔭 e') :
    BlockProduct.law B hdis (inputEvent π (v ++ [e])) =
      BlockProduct.law B hdis (inputEvent π (v ++ [e'])) := by
  let n := max (BlockProduct.cutoff B (nextSupport π v)) 1
  rw [child_mass_eq_stage B hdis π v e n (Nat.le_max_left _ _),
    child_mass_eq_stage B hdis π v e' n (Nat.le_max_left _ _)]
  exact prefix_child_mass_class B n 0 (lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
    π v e e' hres

/-- Under the infinite law, a block query with no rank drop gives each child a `1/𝔯` share. -/
theorem child_mass_of_no_rank_drop_in_block (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (k : ℕ) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hq : π.query v ∈ (B k).support)
    (hnodrop : ¬(B k).remainingRank π (v ++ [0]) < (B k).remainingRank π v) (e : Fin 𝔯) :
    BlockProduct.law B hdis (inputEvent π (v ++ [e])) =
      ((𝔯 : ℝ≥0∞)⁻¹) * BlockProduct.law B hdis (inputEvent π v) := by
  let n := max (BlockProduct.cutoff B (nextSupport π v)) (k + 1)
  rw [child_mass_eq_stage B hdis π v e n (Nat.le_max_left _ _),
    parent_mass_eq_stage B hdis π v n (Nat.le_max_left _ _)]
  exact prefix_child_mass_of_no_rank_drop B hdis n k
    (lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right _ _)) π v hq hnodrop e

/-- A query outside all blocks is fair under the infinite law, including null histories. -/
theorem child_mass_of_free (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hfree : ∀ k, π.query v ∉ (B k).support) (e : Fin 𝔯) :
    BlockProduct.law B hdis (inputEvent π (v ++ [e])) =
      ((𝔯 : ℝ≥0∞)⁻¹) * BlockProduct.law B hdis (inputEvent π v) := by
  let n := max (BlockProduct.cutoff B (nextSupport π v)) 1
  rw [child_mass_eq_stage B hdis π v e n (Nat.le_max_left _ _),
    parent_mass_eq_stage B hdis π v n (Nat.le_max_left _ _)]
  exact prefix_child_mass_of_free B n
    (lt_of_lt_of_le (by omega : 0 < 1) (Nat.le_max_right _ _)) π v hfree e

/-- Every non-forced query obeys the exact fair child-mass identity for the constructed
infinite block law. -/
theorem child_mass_of_not_forced (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hnot : ¬forced B π v) (e : Fin 𝔯) :
    BlockProduct.law B hdis (inputEvent π (v ++ [e])) =
      ((𝔯 : ℝ≥0∞)⁻¹) * BlockProduct.law B hdis (inputEvent π v) := by
  classical
  by_cases hmem : ∃ k, π.query v ∈ (B k).support
  · obtain ⟨k, hk⟩ := hmem
    apply child_mass_of_no_rank_drop_in_block B hdis k π v hk _ e
    intro hdrop
    exact hnot ⟨k, hk, hdrop⟩
  · exact child_mass_of_free B hdis π v (fun k hk => hmem ⟨k, hk⟩) e

end KLGen.BlockProductAnswer
