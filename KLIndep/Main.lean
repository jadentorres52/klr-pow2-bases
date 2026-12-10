module

public import KLIndep.Incomparable
public import KLIndep.Agreement
public import KLIndep.ComputableReal
public import KLIndep.MLInvariance

/-!
# Proofs of the statements of `KLBase/StatementIndependent.lean`

* `independentStatement`, `independentStatementPartial`: KL randomness of reals in bases 2 and 3
  is incomparable, for total and for partial computable strategies.
* `freeCorollaryStatement`, `freeCorollaryFourTwoStatement`: the free corollary of
  Kjos-Hanssen's Corollary 1.3, in both forms.
* Audit: `computableNotKLStatement`, `mlBaseInvariantStatement`, `mlImpliesKLStatement`,
  `expansionBaseViewStatement`, `partialTotalRealStatement`, `mlRealExistsStatement`.
* Audit for `b = 2`: KL randomness of a real in base 2 is `KLBase.KLRandom` and
  `KLBase.PartialKLRandom` of its binary expansion, both as a `Fin 2`-sequence and as the
  base-`2^1` view of a binary sequence, and klr's `KolmogorovLovelandRandom` of that binary
  sequence (`klReal_two_iff_*`); likewise for Martin-Löf randomness (`mlReal_two_iff_klr`).
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-! ### The main statement -/

/-- **KL randomness of reals in bases 2 and 3 is incomparable.** -/
theorem independentStatement : IndependentStatement := by
  obtain ⟨⟨x, hx0, hx1, hx2, hx3⟩, ⟨y, hy0, hy1, hy3, hy2⟩⟩ := kl2_kl3_incomparable
  exact ⟨⟨x, hx0, hx1, (indep_klReal_iff 2 x).mpr hx2, fun h => hx3 ((indep_klReal_iff 3 x).mp h)⟩,
    ⟨y, hy0, hy1, (indep_klReal_iff 3 y).mpr hy3, fun h => hy2 ((indep_klReal_iff 2 y).mp h)⟩⟩

/-- **Partial and total strategies give the same KL randomness of reals.** -/
theorem partialTotalRealStatement : PartialTotalRealStatement := by
  intro b _ _ x
  rw [indep_partialKLReal_iff, indep_klReal_iff]

/-- **KL randomness of reals in bases 2 and 3 is incomparable, for partial strategies.** -/
theorem independentStatementPartial : IndependentStatementPartial := by
  obtain ⟨⟨x, hx0, hx1, hx2, hx3⟩, ⟨y, hy0, hy1, hy3, hy2⟩⟩ := independentStatement
  have p2 := partialTotalRealStatement 2 le_rfl
  have p3 := partialTotalRealStatement 3 (by norm_num)
  exact ⟨⟨x, hx0, hx1, (p2 x).mpr hx2, fun h => hx3 ((p3 x).mp h)⟩,
    ⟨y, hy0, hy1, (p3 y).mpr hy3, fun h => hy2 ((p2 y).mp h)⟩⟩

/-! ### The free corollary -/

/-- **Free corollary, general form.** -/
theorem freeCorollaryStatement : FreeCorollaryStatement := by
  intro r _ a c hr ha hc hac s _ ⟨h1, h2⟩
  have hr0 : 0 < r := by omega
  have hgen := General.generalStatement r a c hr ha hc
  have hnot : ¬∀ X : ℕ → Fin r, General.KLRandom (r ^ a) (General.baseView r a X) →
      General.KLRandom (r ^ c) (General.baseView r c X) := fun h => hac (hgen.mp h)
  push Not at hnot
  obtain ⟨X, hXa, hXc⟩ := hnot
  have hnet := notEventuallyTop_of_klRandom_baseView hr ha X hXa
  have hX : KLIndep.expansion r hr0 (realOf r X) = X := expansion_realOf hr X hnet
  have hx0 : 0 ≤ realOf r X := realOf_nonneg hr X
  have hx1 : realOf r X < 1 := by
    obtain ⟨m, _, hm⟩ := hnet 0
    exact realOf_lt_one hr X ⟨m, hm⟩
  have hea : KLReal (r ^ a) (realOf r X) := by
    rw [indep_klReal_iff]
    unfold KLIndep.KLReal
    rw [expansion_pow_eq_baseView r hr0 a, hX]
    exact hXa
  have hec := h2 _ hx0 hx1 (h1 _ hx0 hx1 hea)
  rw [indep_klReal_iff] at hec
  unfold KLIndep.KLReal at hec
  rw [expansion_pow_eq_baseView r hr0 c, hX] at hec
  exact hXc hec

/-- **Free corollary, bases 4 and 2.** -/
theorem freeCorollaryFourTwoStatement : FreeCorollaryFourTwoStatement := by
  intro s _
  have h := freeCorollaryStatement 2 2 1 le_rfl (by norm_num) le_rfl (by norm_num) s
  simpa using h

/-! ### Audit -/

/-- **Audit: computable reals are KL random in no base.** -/
theorem computableNotKLStatement : ComputableNotKLStatement := by
  intro b _ hb x hx
  rw [indep_klReal_iff]
  exact ComputableReals.not_klReal_of_computableReal b hb hx

/-- **Audit: Martin-Löf randomness of reals does not depend on the base.** -/
theorem mlBaseInvariantStatement : MLBaseInvariantStatement := by
  intro b c _ _ hb hc x
  rw [indep_mlReal_iff, indep_mlReal_iff]
  exact MLInvariance.mlReal_iff hb hc x

/-- **Audit: Martin-Löf randomness implies KL randomness, in every base.** -/
theorem mlImpliesKLStatement : MLImpliesKLStatement := by
  intro b _ x h
  exact (indep_klRandom_iff _).mpr
    (KLGen.general_klRandom_of_mlRandom ((indep_mlRandom_iff _).mp h))

/-- **Audit: base-`b^k` expansions are `baseView`s of base-`b` expansions.** -/
theorem expansionBaseViewStatement : ExpansionBaseViewStatement := by
  intro b _ k x
  rw [indep_baseView_eq]
  exact expansion_pow_eq_baseView b (Nat.pos_of_ne_zero (NeZero.ne b)) k x

/-- **Audit: Martin-Löf random reals exist, and are random in every base at once.** -/
theorem mlRealExistsStatement : MLRealExistsStatement := by
  obtain ⟨X, hX⟩ := KLGen.general_exists_mlRandom 2
  have hKL := KLGen.general_klRandom_of_mlRandom hX
  have hnet : NotEventuallyTop 2 X := by
    intro n
    by_contra hcon
    push Not at hcon
    have hconst : ∀ m, n ≤ m → X m = X n := by
      intro m hm
      have h1 := hcon m hm
      have h2 := hcon n le_rfl
      apply Fin.ext
      have := (X m).isLt
      have := (X n).isLt
      omega
    exact KLGen.general_not_klRandom_of_computable le_rfl
      (computable_of_eventually_const _ n _ hconst) hKL
  have hx1 : realOf 2 X < 1 := by
    obtain ⟨m, _, hm⟩ := hnet 0
    exact realOf_lt_one le_rfl X ⟨m, hm⟩
  refine ⟨realOf 2 X, realOf_nonneg le_rfl X, hx1, ?_⟩
  intro b _ hb
  rw [indep_mlReal_iff]
  have h2 : KLIndep.MLReal 2 (by norm_num) (realOf 2 X) := by
    unfold KLIndep.MLReal
    rw [expansion_realOf le_rfl X hnet]
    exact hX
  exact (MLInvariance.mlReal_iff le_rfl hb _).mp h2

/-! ### Audit for `b = 2`: agreement with `KLBase` and `klr` on binary expansions -/

/-- The binary expansion of `x` as a sequence of bits. -/
noncomputable def binaryExpansion (x : ℝ) : ℕ → Bool := fun n => decide ((expansion 2 x n : ℕ) = 1)

/-- The base-`2^1` view of the bit sequence is the binary expansion. -/
theorem baseView_one_binaryExpansion (x : ℝ) :
    KLBase.baseView 1 (binaryExpansion x) = expansion 2 x := by
  funext n
  apply Fin.ext
  have h := (expansion 2 x n).isLt
  simp only [KLBase.baseView, binaryExpansion, List.range_one, List.map_cons, List.map_nil,
    Nat.add_zero, KLBase.bitsVal, List.length_nil, pow_zero]
  by_cases h1 : (expansion 2 x n : ℕ) = 1
  · simp [h1]
  · have h0 : (expansion 2 x n : ℕ) = 0 := by omega
    simp [h0]

/-- **Audit (`b = 2`)**: KL randomness of a real in base 2 is `KLBase.KLRandom` of its binary
expansion. -/
theorem klReal_two_iff_klRandom (x : ℝ) : KLReal 2 x ↔ KLBase.KLRandom 2 (expansion 2 x) :=
  (indep_klRandom_iff _).trans (KLGen.general_klRandom_iff _)

/-- **Audit (`b = 2`)**: KL randomness of a real in base 2 is `KLBase.PartialKLRandom` of its
binary expansion. -/
theorem klReal_two_iff_partialKLRandom (x : ℝ) :
    KLReal 2 x ↔ KLBase.PartialKLRandom 2 (expansion 2 x) :=
  (indep_klRandom_iff _).trans (partialKLRandom_iff_general_klRandom 2 _).symm

/-- **Audit (`b = 2`)**: the same for the base-`2^1` view of the bit sequence, as in
`KLBase.MainStatement`. -/
theorem klReal_two_iff_klRandom_baseView (x : ℝ) :
    KLReal 2 x ↔ KLBase.KLRandom (2 ^ 1) (KLBase.baseView 1 (binaryExpansion x)) := by
  rw [baseView_one_binaryExpansion]
  exact klReal_two_iff_klRandom x

/-- **Audit (`b = 2`)**: the same for partial strategies, as in `KLBase.MainStatementPartial`. -/
theorem klReal_two_iff_partialKLRandom_baseView (x : ℝ) :
    KLReal 2 x ↔ KLBase.PartialKLRandom (2 ^ 1) (KLBase.baseView 1 (binaryExpansion x)) := by
  rw [baseView_one_binaryExpansion]
  exact klReal_two_iff_partialKLRandom x

/-- **Audit (`b = 2`)**: KL randomness of a real in base 2 is klr's binary KL randomness of its
bit sequence. -/
theorem klReal_two_iff_klr (x : ℝ) :
    KLReal 2 x ↔ Klr.KolmogorovLovelandRandom (binaryExpansion x) :=
  (klReal_two_iff_klRandom_baseView x).trans (KLBase.klRandom_baseView_one_iff _)

/-- **Audit (`b = 2`)**: Martin-Löf randomness of a real in base 2 is klr's Martin-Löf randomness
of its bit sequence. -/
theorem mlReal_two_iff_klr (x : ℝ) :
    MLReal 2 x ↔ Klr.MartinLofRandom (binaryExpansion x) := by
  have h := KLBase.mlRandom_baseView_one_iff (binaryExpansion x)
  rw [baseView_one_binaryExpansion] at h
  exact h

end KLBase.Independent
