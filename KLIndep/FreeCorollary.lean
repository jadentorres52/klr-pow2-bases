module

public import KLIndep.Real
public import KLGen.Main
public import KLGen.AuditGeneral

/-!
# The free corollary for reals (Phase 0)

For `r ≥ 2` and `a ∤ c`, no base `s` sits between `r^a` and `r^c`: there is no `s` such that
KL randomness in base `r^a` implies it in base `s` and KL randomness in base `s` implies it in
base `r^c`. In particular (`r = 2, a = 2, c = 1`) no base sits between 4 and 2; for `s = 3`,
either base 4 does not imply base 3 or base 3 does not imply base 2.
-/

@[expose] public section


namespace KLIndep

open KLBase.General

/-- A sequence that is eventually constant is computable. -/
theorem computable_of_eventually_const {q : ℕ} (Z : ℕ → Fin q) (N : ℕ) (c : Fin q)
    (h : ∀ n, N ≤ n → Z n = c) : Computable Z := by
  let L : List (Fin q) := List.ofFn (fun i : Fin N => Z i)
  have hZ : Z = fun n => (L[n]?).getD c := by
    funext n
    by_cases hn : n < N
    · simp [L, hn]
    · simp [L, hn, h n (by omega)]
  rw [hZ]
  exact (Computable.list_getElem?.comp (Computable.const L) Computable.id).option_getD
    (Computable.const c)

/-- If the base-`r^a` view of `X` is KL-random, `X` does not end in top digits. -/
theorem notEventuallyTop_of_klRandom_baseView {r a : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a)
    (X : ℕ → Fin r) (hX : KLRandom (r ^ a) (baseView r a X)) : NotEventuallyTop r X := by
  intro n
  by_contra hcon
  push Not at hcon
  have htop : ∀ m, n ≤ m → X m = X n := by
    intro m hm
    have h1 := hcon m hm
    have h2 := hcon n le_rfl
    apply Fin.ext
    have := (X m).isLt
    have := (X n).isLt
    omega
  have hconst : ∀ k, n ≤ k → baseView r a X k = baseView r a X n := by
    intro k hk
    apply Fin.ext
    simp only [baseView]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [htop (a * k + j) (by nlinarith), htop (a * n + j) (by nlinarith)]
  have hq : 2 ≤ r ^ a := by
    calc 2 ≤ r := hr
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ a := Nat.pow_le_pow_right (by omega) ha
  exact KLGen.general_not_klRandom_of_computable hq
    (computable_of_eventually_const _ n _ hconst) hX

/-- **Free corollary for reals.** If `a ∤ c`, no base `s` satisfies both "KL in base `r^a` implies
KL in base `s`" and "KL in base `s` implies KL in base `r^c`". -/
theorem free_corollary (r a c : ℕ) (hr : 2 ≤ r) (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : ¬ a ∣ c)
    (s : ℕ) (hs : 0 < s) :
    ¬((∀ x : ℝ, KLReal (r ^ a) (pow_pos (by omega) a) x → KLReal s hs x) ∧
      (∀ x : ℝ, KLReal s hs x → KLReal (r ^ c) (pow_pos (by omega) c) x)) := by
  rintro ⟨h1, h2⟩
  have hgen := generalStatement r a c hr ha hc
  have hnot : ¬∀ X : ℕ → Fin r, KLRandom (r ^ a) (baseView r a X) →
      KLRandom (r ^ c) (baseView r c X) := fun h => hac (hgen.mp h)
  push Not at hnot
  obtain ⟨X, hXa, hXc⟩ := hnot
  have hr0 : 0 < r := by omega
  have hX : expansion r hr0 (realOf r X) = X :=
    expansion_realOf hr X (notEventuallyTop_of_klRandom_baseView hr ha X hXa)
  have hea : expansion (r ^ a) (pow_pos hr0 a) (realOf r X) = baseView r a X := by
    rw [expansion_pow_eq_baseView r hr0 a, hX]
  have hec : expansion (r ^ c) (pow_pos hr0 c) (realOf r X) = baseView r c X := by
    rw [expansion_pow_eq_baseView r hr0 c, hX]
  apply hXc
  have := h2 _ (h1 _ (show KLReal (r ^ a) _ (realOf r X) by
    unfold KLReal; rw [hea]; exact hXa))
  unfold KLReal at this
  rwa [hec] at this

/-- The instance named in the brief: no base sits between 4 and 2. With `s = 3`: base 4 does not
imply base 3, or base 3 does not imply base 2. -/
theorem free_corollary_four_two (s : ℕ) (hs : 0 < s) :
    ¬((∀ x : ℝ, KLReal 4 (by norm_num) x → KLReal s hs x) ∧
      (∀ x : ℝ, KLReal s hs x → KLReal 2 (by norm_num) x)) := by
  have := free_corollary 2 2 1 le_rfl (by norm_num) le_rfl (by norm_num) s hs
  simpa using this

end KLIndep
