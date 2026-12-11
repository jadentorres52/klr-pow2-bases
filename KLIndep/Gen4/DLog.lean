module

public import KLIndep.Gen3.Tower

/-!
# Discrete logarithms in `1 + P^t ℤ` modulo `P^H`

For `P ≥ 2`, `t ≥ 2` and `u = 1 + P^t W` with `W` coprime to `P` (any `P`, not necessarily prime):

* `dvd_of_pow_modEq_one`: `u^e ≡ 1 (mod P^H)` implies `P^(H - t) ∣ e` (by induction on `H`, from
  `u^(P^(H-t)) = 1 + P^H (W + P z)` and `(1 + P^H Y)^f ≡ 1 + f P^H Y (mod P^(H+1))`);
* `dlog_exists`: every `T ≡ 1 (mod P^t)` is `u^d` modulo `P^H` for some `d < P^(H - t)`: the powers
  `u^d`, `d < P^(H-t)`, are distinct modulo `P^H` and all lie among the `P^(H-t)` residues
  `1 + P^t k`, `k < P^(H-t)`.
-/

@[expose] public section

namespace KLIndep.Gen4

/-- `u^e ≡ 1 (mod P^H)` forces `P^(H - t) ∣ e`. -/
theorem dvd_of_pow_modEq_one {P t W : ℕ} (hP : 1 ≤ P) (ht : 2 ≤ t) (hW : Nat.Coprime W P) {H : ℕ}
    (hH : t ≤ H) {e : ℕ} (he : (1 + P ^ t * W) ^ e ≡ 1 [MOD P ^ H]) : P ^ (H - t) ∣ e := by
  induction H, hH using Nat.le_induction generalizing e with
  | base => simp
  | succ H hH ih =>
    have he' : (1 + P ^ t * W) ^ e ≡ 1 [MOD P ^ H] :=
      he.of_dvd (Nat.pow_dvd_pow P (Nat.le_succ H))
    obtain ⟨f, rfl⟩ := ih he'
    obtain ⟨z, hz⟩ := Gen3.lte_gen P t W ht (H - t)
    rw [show t + (H - t) = H by omega] at hz
    set Y := W + P * z with hY
    obtain ⟨Q, hQ⟩ := Gen2.one_add_pow_eq (P ^ H * Y) f
    rw [pow_mul, hz, hQ] at he
    -- `1 + f P^H Y + (P^H Y)^2 Q ≡ 1 (mod P^(H+1))`
    have h2 : P ^ (H + 1) ∣ (P ^ H * Y) ^ 2 * Q := by
      have : P ^ (H + 1) ∣ (P ^ H) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_dvd_pow P (by omega)
      exact Dvd.dvd.mul_right (by rw [mul_pow]; exact Dvd.dvd.mul_right this _) _
    have h3 : P ^ (H + 1) ∣ f * (P ^ H * Y) := by
      have h4 := (Nat.modEq_iff_dvd' (by omega)).mp he.symm
      rw [show 1 + f * (P ^ H * Y) + (P ^ H * Y) ^ 2 * Q - 1 =
        f * (P ^ H * Y) + (P ^ H * Y) ^ 2 * Q by omega] at h4
      exact (Nat.dvd_add_left h2).mp h4
    have h5 : P ∣ f * Y := by
      rw [pow_succ, show f * (P ^ H * Y) = P ^ H * (f * Y) by ring] at h3
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) H) h3
    have hYc : Nat.Coprime Y P := (Nat.coprime_add_mul_left_left _ _ _).mpr hW
    have h6 : P ∣ f := hYc.symm.dvd_of_dvd_mul_right h5
    rw [show H + 1 - t = (H - t) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul_left _ h6

/-- **Discrete logarithms**: every `T ≡ 1 (mod P^t)` is a power `u^d`, `d < P^(H - t)`,
modulo `P^H`. -/
theorem dlog_exists {P t W H : ℕ} (hP : 2 ≤ P) (ht : 2 ≤ t) (hW : Nat.Coprime W P)
    (hH : t ≤ H) {T : ℕ} (hT : T ≡ 1 [MOD P ^ t]) :
    ∃ d < P ^ (H - t), (1 + P ^ t * W) ^ d ≡ T [MOD P ^ H] := by
  classical
  set u := 1 + P ^ t * W with hu
  set K := P ^ (H - t) with hK
  have hPt : 2 ≤ P ^ t := (Nat.pow_le_pow_left hP t).trans' (by
    calc 2 ≤ 2 ^ 1 := le_rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hPH : P ^ H = P ^ t * K := by rw [hK, ← pow_add]; congr 1; omega
  have hK0 : 0 < K := pow_pos (by omega) _
  have hu1 : u ≡ 1 [MOD P ^ t] := by
    rw [hu]
    exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨W, by omega⟩).symm
  have hcop : Nat.Coprime u (P ^ H) := by
    apply Nat.Coprime.pow_right
    rw [hu]
    have : Nat.Coprime (1 + P * (P ^ (t - 1) * W)) P := by
      rw [Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left P
    rwa [show P * (P ^ (t - 1) * W) = P ^ t * W by
      rw [← mul_assoc, ← pow_succ']; congr 2; omega] at this
  -- injectivity of `d ↦ u^d mod P^H` below `K`
  have hinj : Set.InjOn (fun d => u ^ d % P ^ H) (Finset.range K : Set ℕ) := by
    intro d hd d' hd' hdd
    simp only [Finset.coe_range, Set.mem_Iio] at hd hd'
    have key : ∀ x y, x < K → y < K → x ≤ y → u ^ x % P ^ H = u ^ y % P ^ H → x = y := by
      intro x y hx hy hxy hxy'
      have h1 : u ^ x * u ^ (y - x) ≡ u ^ x * 1 [MOD P ^ H] := by
        rw [← pow_add, Nat.add_sub_cancel' hxy, mul_one]
        exact hxy'.symm
      have h2 := Nat.ModEq.cancel_left_of_coprime
        (Nat.Coprime.pow_left x hcop).symm.gcd_eq_one h1
      have h3 := dvd_of_pow_modEq_one (by omega) ht hW hH h2
      have h4 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
      omega
    rcases le_total d d' with h | h
    · exact key d d' hd hd' h hdd
    · exact (key d' d hd' hd h hdd.symm).symm
  -- the residues `1 + P^t k`, `k < K`
  set S := (Finset.range K).image (fun d => u ^ d % P ^ H)
  set S' := (Finset.range K).image (fun k => 1 + P ^ t * k)
  have hcardS : S.card = K := by
    change ((Finset.range K).image (fun d => u ^ d % P ^ H)).card = K
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcardS' : S'.card = K := by
    have hinj' : Function.Injective (fun k => 1 + P ^ t * k) := fun a b h => by
      have : P ^ t * a = P ^ t * b := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    change ((Finset.range K).image (fun k => 1 + P ^ t * k)).card = K
    rw [Finset.card_image_of_injective _ hinj', Finset.card_range]
  have hmem : ∀ x, x ≡ 1 [MOD P ^ t] → x % P ^ H ∈ S' := by
    intro x hx
    have h1 : x % P ^ H ≡ 1 [MOD P ^ t] :=
      (Nat.mod_modEq x (P ^ H)).of_dvd (Dvd.intro K hPH.symm) |>.trans hx
    have h2 : x % P ^ H % P ^ t = 1 := by
      rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    have h3 : x % P ^ H < P ^ t * K := lt_of_lt_of_eq (Nat.mod_lt _ (pow_pos (by omega) _)) hPH
    simp only [S', Finset.mem_image, Finset.mem_range]
    refine ⟨x % P ^ H / P ^ t, ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul h3
    · have := Nat.div_add_mod (x % P ^ H) (P ^ t)
      omega
  have hsub : S ⊆ S' := by
    intro y hy
    simp only [S, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨d, _, rfl⟩ := hy
    exact hmem _ (by simpa using hu1.pow d)
  have heq : S = S' := Finset.eq_of_subset_of_card_le hsub (by rw [hcardS, hcardS'])
  have hT' := hmem T hT
  rw [← heq] at hT'
  simp only [S, Finset.mem_image, Finset.mem_range] at hT'
  obtain ⟨d, hd, hdT⟩ := hT'
  exact ⟨d, hd, hdT⟩

end KLIndep.Gen4
