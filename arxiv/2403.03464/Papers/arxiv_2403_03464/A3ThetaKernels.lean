module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.A3ThetaReduction

/-!
# Explicit Level-12 Theta Kernel Evaluations for $(\widehat{\mathfrak{sl}}_4)_2$

This module evaluates the five 24-term Weyl–Kac theta kernels `a3ThetaKernel` appearing in the
level-2 even-coset and $\omega_0$-coset character reductions from
`Papers.arxiv_2403_03464.A3ThetaReduction`, expressing each kernel as an explicit cubic
polynomial in the one-variable level-12 theta constants `theta12 0 τ` through `theta12 6 τ`.

## Main declarations

* `Papers.arxiv_2403_03464.a3ThetaKernel_2000`,
  `Papers.arxiv_2403_03464.a3ThetaKernel_0020`,
  `Papers.arxiv_2403_03464.a3ThetaKernel_0101`: explicit level-12 theta-constant formulas for
  the three even-coset Weyl–Kac theta kernels.
* `Papers.arxiv_2403_03464.a3ThetaKernel_1100`,
  `Papers.arxiv_2403_03464.a3ThetaKernel_0011`: explicit level-12 theta-constant formulas for
  the two $\omega_0$-coset Weyl–Kac theta kernels.

## Source correspondence

* Section 2.4 (`\ref{th:sl4strfun}`): explicit level-12 theta-constant evaluation of the five
  level-2 $(\widehat{\mathfrak{sl}}_4)_2$ Weyl–Kac theta kernels.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

open PaperLib

private noncomputable abbrev A3LR := AffineKacMoody.longRootSublattice a3Base

private lemma neg_one_zpow_eq_ite (k : ℤ) : (-1 : ℂ) ^ k = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with hk | hk
  · simp only [hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk
    rw [show m + m = 2 * m by omega, zpow_mul]; norm_num
  · simp only [Int.not_even_iff_odd.mpr hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num

private def fin6PermFun : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  | 3 => ![2, 1, 0] | 4 => ![1, 2, 0] | 5 => ![2, 0, 1]

private def fin6SignInt : Fin 6 → ℤ := ![1, -1, -1, -1, 1, 1]

private def fin4SignFun : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private lemma fin6ToPerm_eq_fun (a : Fin 6) (i : Fin 3) :
    D3SignedPerm.fin6ToPerm a i = fin6PermFun a i := by fin_cases a <;> fin_cases i <;> decide

private lemma fin6ToPerm_sign_eq (a : Fin 6) :
    (Equiv.Perm.sign (D3SignedPerm.fin6ToPerm a) : ℤ) = fin6SignInt a := by
  fin_cases a <;> decide

private lemma fin4ToSigns_eq_fun (b : Fin 4) (i : Fin 3) :
    D3SignedPerm.fin4ToSigns b i = fin4SignFun b i := by fin_cases b <;> fin_cases i <;> decide

private noncomputable def d3Fin64Equiv : Fin 6 × Fin 4 ≃ D3SignedPerm :=
  Equiv.ofBijective D3SignedPerm.ofFin6Fin4 <| by
    refine (Fintype.bijective_iff_injective_and_card D3SignedPerm.ofFin6Fin4).mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hp : ∀ i, fin6PermFun a₁ i = fin6PermFun a₂ i := fun i ↦ by
        rw [← fin6ToPerm_eq_fun, ← fin6ToPerm_eq_fun]
        simpa using congrFun (congrArg (fun g : D3SignedPerm ↦ (g.perm : Fin 3 → Fin 3)) h) i
      have hs : ∀ i, fin4SignFun b₁ i = fin4SignFun b₂ i := fun i ↦ by
        rw [← fin4ToSigns_eq_fun, ← fin4ToSigns_eq_fun]
        simpa using congrFun (congrArg D3SignedPerm.signs h) i
      have ha : a₁ = a₂ := by
        fin_cases a₁ <;> fin_cases a₂ <;>
          (first | rfl | exact absurd (hp 0) (by decide) | exact absurd (hp 1) (by decide))
      have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;>
          (first | rfl | exact absurd (hs 0) (by decide) | exact absurd (hs 1) (by decide))
      exact Prod.ext ha hb
    · simp [card_d3SignedPerm]

private lemma d3Fin64Equiv_apply (p : Fin 6 × Fin 4) :
    d3Fin64Equiv p = D3SignedPerm.ofFin6Fin4 p := rfl

private def thIdx (k : ℤ) : Fin 7 :=
  ⟨if k.natAbs % 12 ≤ 6 then k.natAbs % 12 else 12 - k.natAbs % 12, by split_ifs <;> omega⟩

private def tsCoeff (k : ℤ) : ℤ :=
  let s₁ : ℤ := if (k.natAbs / 12) % 2 = 0 then 1 else -1
  if k.natAbs % 12 = 6 then 0 else if k.natAbs % 12 < 6 then s₁ else -s₁

private lemma natAbs_div12_rat (k : ℤ) :
    ((k.natAbs : ℕ) : ℚ) =
      ((k.natAbs % 12 : ℕ) : ℚ) + 12 * (((k.natAbs / 12 : ℕ) : ℤ) : ℚ) := by
  rw [Int.cast_natCast]
  have hq : ((k.natAbs % 12 + 12 * (k.natAbs / 12) : ℕ) : ℚ) = ((k.natAbs : ℕ) : ℚ) := by
    exact_mod_cast (show k.natAbs % 12 + 12 * (k.natAbs / 12) = k.natAbs by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq
  exact hq.symm

private lemma mod12_sub_rat {r : ℕ} (hr : r < 12) :
    (r : ℚ) = -(((12 - r : ℕ) : ℚ)) + 12 := by
  have hq : (((12 - r) + r : ℕ) : ℚ) = 12 := by
    exact_mod_cast (show (12 - r) + r = 12 by omega)
  push_cast at hq; linarith

private lemma theta12_int_eq (k : ℤ) (τ : UpperHalfPlane) :
    theta12 (k : ℚ) τ = theta12 (((thIdx k : ℕ) : ℚ)) τ := by
  have habs : theta12 (k : ℚ) τ = theta12 ((k.natAbs : ℕ) : ℚ) τ := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, theta12_neg]
  rw [habs, natAbs_div12_rat, theta12_add_zsmul_twelve]
  simp only [thIdx]; split_ifs with hle
  · rfl
  · rw [mod12_sub_rat (Nat.mod_lt _ (by decide)), theta12_add_twelve, theta12_neg]

private lemma theta12Sign_int_eq (k : ℤ) (τ : UpperHalfPlane) :
    theta12Sign (k : ℚ) τ = (tsCoeff k : ℂ) * theta12Sign (((thIdx k : ℕ) : ℚ)) τ := by
  have habs : theta12Sign (k : ℚ) τ = theta12Sign ((k.natAbs : ℕ) : ℚ) τ := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, theta12Sign_neg]
  rw [habs, natAbs_div12_rat, theta12Sign_add_zsmul_twelve, neg_one_zpow_eq_ite]
  have hev : Even ((k.natAbs / 12 : ℕ) : ℤ) ↔ (k.natAbs / 12) % 2 = 0 := by
    rw [Int.even_natCast, Nat.even_iff]
  simp only [hev, tsCoeff, thIdx]
  by_cases h6 : k.natAbs % 12 = 6
  · simp [h6, theta12Sign_six]
  · by_cases hlt : k.natAbs % 12 < 6
    · have hle : k.natAbs % 12 ≤ 6 := by omega
      simp only [h6, hlt, hle, ↓reduceIte]; split_ifs <;> simp
    · have hnle : ¬ k.natAbs % 12 ≤ 6 := by omega
      simp only [h6, hlt, hnle, ↓reduceIte]
      rw [mod12_sub_rat (Nat.mod_lt _ (by decide)), theta12Sign_add_twelve, theta12Sign_neg]
      split_ifs <;> simp

private lemma c_eq_of_d3_even {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    {n : Fin 3 → ℤ} (hev : Even (n 0 + n 1 + n 2)) :
    c (fun j ↦ (n j : ℚ)) =
      if n 0 % 2 = 0 ∧ n 1 % 2 = 0 ∧ n 2 % 2 = 0 then
        if (n 0 + n 1 + n 2) % 4 = 0 then c ![0, 0, 0] else c ![2, 0, 0]
      else c ![1, 1, 0] := by
  have hc_g (g : D3SignedPerm) (v : Fin 3 → ℚ) : c (g • v) = c v := by
    rw [← a3WeylGroupEquiv_smul]; exact hc_weyl _ v
  split_ifs with hall h4
  · rcases hall with ⟨h0, h1, h2⟩
    have hmem : (fun j ↦ ((n j / 2 : ℤ) : ℚ)) ∈ A3LR :=
      (mem_longRootSublattice_a3_iff _).mpr
        ⟨fun j ↦ n j / 2, fun _ ↦ rfl, ⟨(n 0 + n 1 + n 2) / 4, by dsimp only; omega⟩⟩
    have hdiv (j : Fin 3) : (2 : ℚ) * ((n j / 2 : ℤ) : ℚ) = (n j : ℚ) := by
      fin_cases j
      · exact_mod_cast (show 2 * (n 0 / 2) = n 0 by omega)
      · exact_mod_cast (show 2 * (n 1 / 2) = n 1 by omega)
      · exact_mod_cast (show 2 * (n 2 / 2) = n 2 by omega)
    have hvec : (fun j ↦ (n j : ℚ)) = ![0, 0, 0] + (2 : ℤ) • (fun j ↦ ((n j / 2 : ℤ) : ℚ)) := by
      ext j; fin_cases j <;> simp <;> linarith [hdiv 0, hdiv 1, hdiv 2]
    rw [hvec]; exact hc_per _ _ hmem
  · rcases hall with ⟨h0, h1, h2⟩; obtain ⟨t, ht⟩ := hev
    have hmem : (fun j ↦ ((n j / 2 - (![1, 0, 0] : Fin 3 → ℤ) j : ℤ) : ℚ)) ∈ A3LR :=
      (mem_longRootSublattice_a3_iff _).mpr ⟨fun j ↦ n j / 2 - (![1, 0, 0] : Fin 3 → ℤ) j,
        fun _ ↦ rfl, ⟨(n 0 / 2 + n 1 / 2 + n 2 / 2 - 1) / 2, by simp; omega⟩⟩
    have hdiv (j : Fin 3) : (2 : ℚ) * ((n j / 2 : ℤ) : ℚ) = (n j : ℚ) := by
      fin_cases j
      · exact_mod_cast (show 2 * (n 0 / 2) = n 0 by omega)
      · exact_mod_cast (show 2 * (n 1 / 2) = n 1 by omega)
      · exact_mod_cast (show 2 * (n 2 / 2) = n 2 by omega)
    have hvec : (fun j ↦ (n j : ℚ)) = ![2, 0, 0] +
        (2 : ℤ) • (fun j ↦ ((n j / 2 - (![1, 0, 0] : Fin 3 → ℤ) j : ℤ) : ℚ)) := by
      ext j; fin_cases j <;> simp <;> linarith [hdiv 0, hdiv 1, hdiv 2]
    rw [hvec]; exact hc_per _ _ hmem
  · obtain ⟨t, ht⟩ := hev
    have hstd (m : Fin 3 → ℤ) (h0 : m 0 % 2 = 1) (h1 : m 1 % 2 = 1) (h2 : m 2 % 2 = 0) :
        c (fun j ↦ (m j : ℚ)) = c ![1, 1, 0] := by
      let q : Fin 3 → ℤ := ![(m 0 - 1) / 2, (m 1 - 1) / 2, m 2 / 2]
      by_cases hqev : Even (q 0 + q 1 + q 2)
      · have hvec : (fun j ↦ (m j : ℚ)) = ![1, 1, 0] + (2 : ℤ) • (fun j ↦ (q j : ℚ)) := by
          ext j; fin_cases j
          · have hq : (1 : ℚ) + 2 * (q 0 : ℚ) = (m 0 : ℚ) := by
              exact_mod_cast (by simp [q]; omega : (1 : ℤ) + 2 * q 0 = m 0)
            simp [hq]
          · have hq : (1 : ℚ) + 2 * (q 1 : ℚ) = (m 1 : ℚ) := by
              exact_mod_cast (by simp [q]; omega : (1 : ℤ) + 2 * q 1 = m 1)
            simp [hq]
          · have hq : (2 : ℚ) * (q 2 : ℚ) = (m 2 : ℚ) := by
              exact_mod_cast (by simp [q]; omega : (2 : ℤ) * q 2 = m 2)
            simp [hq]
        rw [hvec]; exact hc_per _ _ ((mem_longRootSublattice_a3_iff _).mpr ⟨q, fun _ ↦ rfl, hqev⟩)
      · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (0, 2))]
        let q' : Fin 3 → ℤ := ![(-m 0 - 1) / 2, (m 1 - 1) / 2, (-m 2) / 2]
        have hq'ev : Even (q' 0 + q' 1 + q' 2) := by
          rw [Int.not_even_iff_odd] at hqev; obtain ⟨s, hs⟩ := hqev
          exact ⟨(q' 0 + q' 1 + q' 2) / 2, by simp [q, q'] at hs ⊢; omega⟩
        have hvec : D3SignedPerm.ofFin6Fin4 (0, 2) • (fun j ↦ (m j : ℚ)) =
            ![1, 1, 0] + (2 : ℤ) • (fun j ↦ (q' j : ℚ)) := by
          ext j; fin_cases j
          · have hq : (1 : ℚ) + 2 * (q' 0 : ℚ) = -(m 0 : ℚ) := by
              exact_mod_cast (by simp [q']; omega : (1 : ℤ) + 2 * q' 0 = -m 0)
            simp [hq]
          · have hq : (1 : ℚ) + 2 * (q' 1 : ℚ) = (m 1 : ℚ) := by
              exact_mod_cast (by simp [q']; omega : (1 : ℤ) + 2 * q' 1 = m 1)
            simp [hq]
          · have hq : (2 : ℚ) * (q' 2 : ℚ) = -(m 2 : ℚ) := by
              exact_mod_cast (by simp [q']; omega : (2 : ℤ) * q' 2 = -m 2)
            simp [hq]
        rw [hvec]; exact hc_per _ _ ((mem_longRootSublattice_a3_iff _).mpr ⟨q', fun _ ↦ rfl, hq'ev⟩)
    rcases (show (n 0 % 2 = 1 ∧ n 1 % 2 = 1 ∧ n 2 % 2 = 0) ∨
        (n 0 % 2 = 1 ∧ n 1 % 2 = 0 ∧ n 2 % 2 = 1) ∨
        (n 0 % 2 = 0 ∧ n 1 % 2 = 1 ∧ n 2 % 2 = 1) by omega) with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact hstd n h0 h1 h2
    · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (1, 0)),
        show D3SignedPerm.ofFin6Fin4 (1, 0) • (fun j ↦ (n j : ℚ)) =
          fun j ↦ ((![n 0, n 2, n 1] : Fin 3 → ℤ) j : ℚ) by
        ext j; match j with
        | 0 => simp [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
        | 1 => simp
        | 2 => simp]
      exact hstd ![n 0, n 2, n 1] h0 h2 h1
    · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (3, 0)),
        show D3SignedPerm.ofFin6Fin4 (3, 0) • (fun j ↦ (n j : ℚ)) =
          fun j ↦ ((![n 2, n 1, n 0] : Fin 3 → ℤ) j : ℚ) by
        ext j; match j with
        | 0 => simp
        | 1 => simp [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
        | 2 => simp]
      exact hstd ![n 2, n 1, n 0] h2 h1 h0

private lemma c_eq_of_d3_omega0 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    {a : Fin 3 → ℤ} (hodd : ∀ j, a j % 2 = 1) (hsum : (a 0 + a 1 + a 2) % 4 = 1) :
    c (fun j ↦ (a j : ℚ) / 2) =
      if (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 16 = 3 then
        c ![1 / 2, 1 / 2, -1 / 2]
      else c ![3 / 2, 1 / 2, 1 / 2] := by
  have hc_g (g : D3SignedPerm) (v : Fin 3 → ℚ) : c (g • v) = c v := by
    rw [← a3WeylGroupEquiv_smul]; exact hc_weyl _ v
  have hstd (b : Fin 3 → ℤ) (hb0 : b 0 % 4 = 1) (hb1 : b 1 % 4 = 1) (hb2 : b 2 % 4 = 3) :
      c (fun j ↦ (b j : ℚ) / 2) =
        if (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) % 16 = 3 then
          c ![1 / 2, 1 / 2, -1 / 2]
        else c ![3 / 2, 1 / 2, 1 / 2] := by
    let m : Fin 3 → ℤ := ![(b 0 - 1) / 4, (b 1 - 1) / 4, (b 2 + 1) / 4]
    have hm0 : b 0 = 1 + 4 * m 0 := by simp [m]; omega
    have hm1 : b 1 = 1 + 4 * m 1 := by simp [m]; omega
    have hm2 : b 2 = -1 + 4 * m 2 := by simp [m]; omega
    have hsq : (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) % 16 = if Even (m 0 + m 1 + m 2) then 3 else 11 := by
      rw [show b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 =
          3 + 8 * (m 0 + m 1 - m 2) + 16 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) by
        rw [hm0, hm1, hm2]; ring]
      split_ifs with hev
      · obtain ⟨t, ht⟩ := hev; omega
      · rw [Int.not_even_iff_odd] at hev; obtain ⟨t, ht⟩ := hev; omega
    rw [hsq]
    by_cases hev : Even (m 0 + m 1 + m 2)
    · simp only [hev, ↓reduceIte]
      have hvec : (fun j ↦ (b j : ℚ) / 2) =
          ![1 / 2, 1 / 2, -1 / 2] + (2 : ℤ) • (fun j ↦ (m j : ℚ)) := by
        ext j; fin_cases j <;> simp [hm0, hm1, hm2] <;> ring
      rw [hvec]; exact hc_per _ _ ((mem_longRootSublattice_a3_iff _).mpr ⟨m, fun _ ↦ rfl, hev⟩)
    · simp only [hev, ↓reduceIte, show (11 : ℤ) ≠ 3 by decide]
      rw [← hc_g (D3SignedPerm.ofFin6Fin4 (0, 2)) ![3 / 2, 1 / 2, 1 / 2],
        show D3SignedPerm.ofFin6Fin4 (0, 2) • (![3 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) =
          ![-3 / 2, 1 / 2, -1 / 2] by ext j; fin_cases j <;> simp <;> ring]
      let m' : Fin 3 → ℤ := ![m 0 + 1, m 1, m 2]
      have hm'ev : Even (m' 0 + m' 1 + m' 2) := by
        rw [Int.not_even_iff_odd] at hev; obtain ⟨t, ht⟩ := hev
        exact ⟨t + 1, by simp [m']; omega⟩
      have hvec : (fun j ↦ (b j : ℚ) / 2) =
          ![-3 / 2, 1 / 2, -1 / 2] + (2 : ℤ) • (fun j ↦ (m' j : ℚ)) := by
        ext j; fin_cases j <;> simp [m', hm0, hm1, hm2] <;> ring
      rw [hvec]; exact hc_per _ _ ((mem_longRootSublattice_a3_iff _).mpr ⟨m', fun _ ↦ rfl, hm'ev⟩)
  have h0 := hodd 0; have h1 := hodd 1; have h2 := hodd 2
  rcases (show (a 0 % 4 = 1 ∧ a 1 % 4 = 1 ∧ a 2 % 4 = 3) ∨
      (a 0 % 4 = 1 ∧ a 1 % 4 = 3 ∧ a 2 % 4 = 1) ∨
      (a 0 % 4 = 3 ∧ a 1 % 4 = 1 ∧ a 2 % 4 = 1) ∨
      (a 0 % 4 = 3 ∧ a 1 % 4 = 3 ∧ a 2 % 4 = 3) by omega) with
    ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
  · exact hstd a r0 r1 r2
  · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (1, 0)),
      show D3SignedPerm.ofFin6Fin4 (1, 0) • (fun j ↦ (a j : ℚ) / 2) =
        fun j ↦ ((![a 0, a 2, a 1] : Fin 3 → ℤ) j : ℚ) / 2 by
      ext j; match j with
      | 0 => simp [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
      | 1 => simp
      | 2 => simp,
      hstd ![a 0, a 2, a 1] r0 r2 r1]
    simp [show a 0 ^ 2 + a 2 ^ 2 + a 1 ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 by ring]
  · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (3, 0)),
      show D3SignedPerm.ofFin6Fin4 (3, 0) • (fun j ↦ (a j : ℚ) / 2) =
        fun j ↦ ((![a 2, a 1, a 0] : Fin 3 → ℤ) j : ℚ) / 2 by
      ext j; match j with
      | 0 => simp
      | 1 => simp [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
      | 2 => simp,
      hstd ![a 2, a 1, a 0] r2 r1 r0]
    simp [show a 2 ^ 2 + a 1 ^ 2 + a 0 ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 by ring]
  · rw [← hc_g (D3SignedPerm.ofFin6Fin4 (0, 3)),
      show D3SignedPerm.ofFin6Fin4 (0, 3) • (fun j ↦ (a j : ℚ) / 2) =
        fun j ↦ ((![-a 0, -a 1, a 2] : Fin 3 → ℤ) j : ℚ) / 2 by
      ext j; fin_cases j <;> simp <;> ring,
      hstd ![-a 0, -a 1, a 2] (by simp; omega) (by simp; omega) r2]; simp

private def d3RhoAct (a : Fin 6) (b : Fin 4) (i : Fin 3) : ℤ :=
  fin4SignFun b i * (![2, 1, 0] : Fin 3 → ℤ) (fin6PermFun a i)

private lemma d3Fin64Equiv_sign (a : Fin 6) (b : Fin 4) :
    ((d3Fin64Equiv (a, b)).sign : ℤ) = fin6SignInt a := by
  rw [d3Fin64Equiv_apply, D3SignedPerm.sign_def, D3SignedPerm.ofFin6Fin4_perm, fin6ToPerm_sign_eq]

private lemma d3Fin64Equiv_smul_rho (a : Fin 6) (b : Fin 4) :
    d3Fin64Equiv (a, b) • (![2, 1, 0] : Fin 3 → ℚ) = fun i ↦ (d3RhoAct a b i : ℚ) := by
  ext i
  rw [d3Fin64Equiv_apply, D3SignedPerm.smul_apply, D3SignedPerm.ofFin6Fin4_signs,
    D3SignedPerm.ofFin6Fin4_perm, fin6ToPerm_eq_fun, fin4ToSigns_eq_fun, d3RhoAct, Int.cast_mul]
  congr 1
  generalize fin6PermFun a i = j
  fin_cases j <;> simp

private def sort3 (a b c : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  let p₁ := if a ≤ b then (a, b) else (b, a)
  let p₂ := if p₁.2 ≤ c then (p₁.2, c) else (c, p₁.2)
  let p₃ := if p₁.1 ≤ p₂.1 then (p₁.1, p₂.1) else (p₂.1, p₁.1)
  (p₃.1, p₃.2, p₂.2)

private lemma mul_sort3 (f : Fin 7 → ℂ) (a b c : Fin 7) :
    f (sort3 a b c).1 * f (sort3 a b c).2.1 * f (sort3 a b c).2.2 = f a * f b * f c := by
  simp only [sort3]; split_ifs <;> ring

private abbrev MonomEntry := Fin 3 × Fin 7 × Fin 7 × Fin 7 × ℤ
private abbrev CodeEntry := Fin 3 × ℤ × Fin 7 × Fin 7 × Fin 7 × ℤ

private def addMonom (c : Fin 3) (t : Fin 7 × Fin 7 × Fin 7) (w : ℤ) :
    List MonomEntry → List MonomEntry
  | [] => if w = 0 then [] else [(c, t.1, t.2.1, t.2.2, w)]
  | (c', i, j, k, w') :: rest =>
    if c = c' ∧ i = t.1 ∧ j = t.2.1 ∧ k = t.2.2 then
      if w + w' = 0 then rest else (c', i, j, k, w + w') :: rest
    else (c', i, j, k, w') :: addMonom c t w rest

private noncomputable def evalMonoms (cv : Fin 3 → ℂ) (f : Fin 7 → ℂ) (L : List MonomEntry) : ℂ :=
  (L.map fun m ↦ (m.2.2.2.2 : ℂ) * cv m.1 * f m.2.1 * f m.2.2.1 * f m.2.2.2.1).sum / 2

private lemma evalMonoms_addMonom (cv : Fin 3 → ℂ) (f : Fin 7 → ℂ)
    (c : Fin 3) (t : Fin 7 × Fin 7 × Fin 7) (w : ℤ) (L : List MonomEntry) :
    evalMonoms cv f (addMonom c t w L) =
      evalMonoms cv f L + (w : ℂ) * cv c * f t.1 * f t.2.1 * f t.2.2 / 2 := by
  induction L with
  | nil => simp only [addMonom, evalMonoms]; split_ifs with hw <;> simp [hw]
  | cons hd tl ih =>
    rcases hd with ⟨c', i, j, k, w'⟩
    simp only [addMonom]; split_ifs with heq h0
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      simp only [evalMonoms, List.map_cons, List.sum_cons]
      have hw : (w : ℂ) + (w' : ℂ) = 0 := by exact_mod_cast h0
      linear_combination -(cv c * f t.1 * f t.2.1 * f t.2.2 / 2) * hw
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      simp only [evalMonoms, List.map_cons, List.sum_cons, Int.cast_add]; ring
    · simp only [evalMonoms, List.map_cons, List.sum_cons] at ih ⊢; linear_combination ih

private def collectTh : List CodeEntry → List MonomEntry
  | [] => []
  | (c, s, i, j, k, _) :: rest => addMonom c (sort3 i j k) s (collectTh rest)

private def collectTs : List CodeEntry → List MonomEntry
  | [] => []
  | (c, s, i, j, k, ts) :: rest => addMonom c (sort3 i j k) (s * ts) (collectTs rest)

private def subMonoms (L acc : List MonomEntry) : List MonomEntry :=
  L.foldl (fun a m ↦ addMonom m.1 (sort3 m.2.1 m.2.2.1 m.2.2.2.1) (-m.2.2.2.2) a) acc

private lemma evalMonoms_subMonoms (cv : Fin 3 → ℂ) (f : Fin 7 → ℂ) (L acc : List MonomEntry) :
    evalMonoms cv f (subMonoms L acc) = evalMonoms cv f acc - evalMonoms cv f L := by
  induction L generalizing acc with
  | nil => simp [subMonoms, evalMonoms]
  | cons hd tl ih =>
    rcases hd with ⟨c, i, j, k, w⟩
    simp only [subMonoms, List.foldl_cons] at ih ⊢
    rw [ih, evalMonoms_addMonom]
    have hmul := mul_sort3 f i j k
    simp only [evalMonoms, List.map_cons, List.sum_cons, Int.cast_neg]
    linear_combination -(w : ℂ) * cv c / 2 * hmul

private lemma evalCodeList_eq_collect (cv : Fin 3 → ℂ) (th ts : Fin 7 → ℂ) (L : List CodeEntry) :
    (L.map fun e ↦ (e.2.1 : ℂ) * cv e.1 *
      ((th e.2.2.1 * th e.2.2.2.1 * th e.2.2.2.2.1 +
        (e.2.2.2.2.2 : ℂ) * ts e.2.2.1 * ts e.2.2.2.1 * ts e.2.2.2.2.1) / 2)).sum =
    evalMonoms cv th (collectTh L) + evalMonoms cv ts (collectTs L) := by
  induction L with
  | nil => simp [collectTh, collectTs, evalMonoms]
  | cons hd tl ih =>
    rcases hd with ⟨c, s, i, j, k, t⟩
    simp only [List.map_cons, List.sum_cons, collectTh, collectTs, ih, evalMonoms_addMonom]
    have h1 := mul_sort3 th i j k; have h2 := mul_sort3 ts i j k
    push_cast
    linear_combination -(s : ℂ) * cv c / 2 * h1 - (s : ℂ) * (t : ℂ) * cv c / 2 * h2

private def fin64List : List (Fin 6 × Fin 4) :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).flatMap fun a ↦ ([0, 1, 2, 3] : List (Fin 4)).map (a, ·)

private lemma sum_fin6_fin4_eq_list (f : Fin 6 × Fin 4 → ℂ) :
    (∑ a : Fin 6, ∑ b : Fin 4, f (a, b)) = (fin64List.map f).sum := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_four, fin64List, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
  ring

private def evenCode (m : Fin 3 → ℤ) (p : Fin 6 × Fin 4) : CodeEntry :=
  let r := d3RhoAct p.1 p.2
  let d := fun i ↦ m i - r i
  let t := fun i ↦ 3 * r i - 2 * m i
  let cIdx : Fin 3 :=
    if d 0 % 2 = 0 ∧ d 1 % 2 = 0 ∧ d 2 % 2 = 0 then
      if (d 0 + d 1 + d 2) % 4 = 0 then 0 else 1
    else 2
  (cIdx, fin6SignInt p.1, thIdx (t 0), thIdx (t 1), thIdx (t 2),
    tsCoeff (t 0) * tsCoeff (t 1) * tsCoeff (t 2))

private def omega0Code (m : Fin 3 → ℤ) (p : Fin 6 × Fin 4) : CodeEntry :=
  let r := d3RhoAct p.1 p.2
  let d := fun i ↦ m i - 2 * r i
  let t := fun i ↦ 3 * r i - m i
  let cIdx : Fin 3 := if (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) % 16 = 3 then 0 else 1
  (cIdx, fin6SignInt p.1, thIdx (t 0), thIdx (t 1), thIdx (t 2),
    tsCoeff (t 0) * tsCoeff (t 1) * tsCoeff (t 2))

private lemma a3ThetaKernel_eq_monoms_of_code (c : (Fin 3 → ℚ) → ℂ) (v : Fin 3 → ℚ)
    (τ : UpperHalfPlane) (cv : Fin 3 → ℂ) (code : Fin 6 × Fin 4 → CodeEntry)
    (target : List MonomEntry)
    (hth : subMonoms target (collectTh (fin64List.map code)) = [])
    (hts : collectTs (fin64List.map code) = [])
    (hterm : ∀ a b,
      (fin6SignInt a : ℂ) * c (v - fun i ↦ (d3RhoAct a b i : ℚ)) *
        AffineKacMoody.affineThetaFunction a3Base 12
          ((3 : ℤ) • (fun i ↦ (d3RhoAct a b i : ℚ)) - (2 : ℤ) • v) τ 0 =
      let e := code (a, b)
      (e.2.1 : ℂ) * cv e.1 *
        ((theta12 (e.2.2.1 : ℚ) τ * theta12 (e.2.2.2.1 : ℚ) τ * theta12 (e.2.2.2.2.1 : ℚ) τ +
          (e.2.2.2.2.2 : ℂ) * theta12Sign (e.2.2.1 : ℚ) τ * theta12Sign (e.2.2.2.1 : ℚ) τ *
            theta12Sign (e.2.2.2.2.1 : ℚ) τ) / 2)) :
    a3ThetaKernel c v τ = evalMonoms cv (fun i : Fin 7 ↦ theta12 (i : ℚ) τ) target := by
  let _ : Fintype a3RootPairing.weylGroup := AffineKacMoody.fintypeWeylGroup (P := a3RootPairing)
  let th : Fin 7 → ℂ := fun i ↦ theta12 (i : ℚ) τ
  let ts : Fin 7 → ℂ := fun i ↦ theta12Sign (i : ℚ) τ
  rw [a3ThetaKernel_def,
    ← Fintype.sum_equiv (d3Fin64Equiv.trans a3WeylGroupEquiv) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hpoint (a : Fin 6) (b : Fin 4) :
      ((TauCeti.weylSign a3RootPairing a3Base
          ((d3Fin64Equiv.trans a3WeylGroupEquiv) (a, b)) : ℤ) : ℂ) *
        c (v - ((d3Fin64Equiv.trans a3WeylGroupEquiv) (a, b)) •
          TauCeti.weylVector a3RootPairing a3Base) *
        AffineKacMoody.affineThetaFunction a3Base 12
          ((3 : ℤ) • (((d3Fin64Equiv.trans a3WeylGroupEquiv) (a, b)) •
            TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • v) τ 0 =
      let e := code (a, b)
      (e.2.1 : ℂ) * cv e.1 *
        ((th e.2.2.1 * th e.2.2.2.1 * th e.2.2.2.2.1 +
          (e.2.2.2.2.2 : ℂ) * ts e.2.2.1 * ts e.2.2.2.1 * ts e.2.2.2.2.1) / 2) := by
    simp only [Equiv.trans_apply, a3WeylGroupEquiv_smul, weylSign_a3WeylGroupEquiv,
      a3Base_weylVector, d3Fin64Equiv_sign, d3Fin64Equiv_smul_rho]
    exact hterm a b
  simp_rw [hpoint]
  let G : CodeEntry → ℂ := fun e ↦ (e.2.1 : ℂ) * cv e.1 *
    ((th e.2.2.1 * th e.2.2.2.1 * th e.2.2.2.2.1 +
      (e.2.2.2.2.2 : ℂ) * ts e.2.2.1 * ts e.2.2.2.1 * ts e.2.2.2.2.1) / 2)
  change (∑ a : Fin 6, ∑ b : Fin 4, (G ∘ code) (a, b)) = _
  rw [sum_fin6_fin4_eq_list (G ∘ code), ← List.map_map, evalCodeList_eq_collect, hts]
  have hsub := evalMonoms_subMonoms cv th target (collectTh (fin64List.map code))
  rw [hth] at hsub
  simp only [evalMonoms, List.map_nil, List.sum_nil, zero_div, add_zero] at hsub ⊢
  exact sub_eq_zero.mp hsub.symm

private lemma a3ThetaKernel_even_eq_monoms {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (m : Fin 3 → ℤ) (hodd : (m 0 + m 1 + m 2) % 2 = 1) (τ : UpperHalfPlane)
    (target : List MonomEntry)
    (hth : subMonoms target (collectTh (fin64List.map (evenCode m))) = [])
    (hts : collectTs (fin64List.map (evenCode m)) = []) :
    a3ThetaKernel c (fun j ↦ (m j : ℚ)) τ =
      evalMonoms ![c ![0, 0, 0], c ![2, 0, 0], c ![1, 1, 0]]
        (fun i : Fin 7 ↦ theta12 (i : ℚ) τ) target := by
  refine a3ThetaKernel_eq_monoms_of_code c _ τ _ (evenCode m) target hth hts fun a b ↦ ?_
  have hev : Even ((m 0 - d3RhoAct a b 0) + (m 1 - d3RhoAct a b 1) + (m 2 - d3RhoAct a b 2)) := by
    have hpar : (d3RhoAct a b 0 + d3RhoAct a b 1 + d3RhoAct a b 2) % 2 = 1 := by
      fin_cases a <;> fin_cases b <;> decide
    exact ⟨((m 0 - d3RhoAct a b 0) + (m 1 - d3RhoAct a b 1) + (m 2 - d3RhoAct a b 2)) / 2, by omega⟩
  rw [show (fun j ↦ (m j : ℚ)) - (fun i ↦ (d3RhoAct a b i : ℚ)) =
      fun i ↦ ((m i - d3RhoAct a b i : ℤ) : ℚ) by ext i; simp,
    c_eq_of_d3_even hc_per hc_weyl hev,
    show (3 : ℤ) • (fun i ↦ (d3RhoAct a b i : ℚ)) - (2 : ℤ) • (fun j ↦ (m j : ℚ)) =
      fun i ↦ ((3 * d3RhoAct a b i - 2 * m i : ℤ) : ℚ) by ext i; simp,
    affineThetaFunction_a3_twelve_zero]
  simp only [theta12_int_eq, theta12Sign_int_eq, evenCode]
  split_ifs <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_mul] <;>
    ring

private lemma a3ThetaKernel_omega0_eq_monoms {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (m : Fin 3 → ℤ) (hodd : ∀ j, m j % 2 = 1) (hsum : (m 0 + m 1 + m 2) % 4 = 3)
    (τ : UpperHalfPlane) (target : List MonomEntry)
    (hth : subMonoms target (collectTh (fin64List.map (omega0Code m))) = [])
    (hts : collectTs (fin64List.map (omega0Code m)) = []) :
    a3ThetaKernel c (fun j ↦ (m j : ℚ) / 2) τ =
      evalMonoms ![c ![1 / 2, 1 / 2, -1 / 2], c ![3 / 2, 1 / 2, 1 / 2], 0]
        (fun i : Fin 7 ↦ theta12 (i : ℚ) τ) target := by
  refine a3ThetaKernel_eq_monoms_of_code c _ τ _ (omega0Code m) target hth hts fun a b ↦ ?_
  have hd_odd : ∀ j, (m j - 2 * d3RhoAct a b j) % 2 = 1 := fun j ↦ by have := hodd j; omega
  have hd_sum : ((m 0 - 2 * d3RhoAct a b 0) + (m 1 - 2 * d3RhoAct a b 1) +
      (m 2 - 2 * d3RhoAct a b 2)) % 4 = 1 := by
    have hpar : (d3RhoAct a b 0 + d3RhoAct a b 1 + d3RhoAct a b 2) % 2 = 1 := by
      fin_cases a <;> fin_cases b <;> decide
    omega
  rw [show (fun j ↦ (m j : ℚ) / 2) - (fun i ↦ (d3RhoAct a b i : ℚ)) =
      fun i ↦ ((m i - 2 * d3RhoAct a b i : ℤ) : ℚ) / 2 by ext i; simp; ring,
    c_eq_of_d3_omega0 hc_per hc_weyl hd_odd hd_sum,
    show (3 : ℤ) • (fun i ↦ (d3RhoAct a b i : ℚ)) - (2 : ℤ) • (fun j ↦ (m j : ℚ) / 2) =
      fun i ↦ ((3 * d3RhoAct a b i - m i : ℤ) : ℚ) by ext i; simp; ring,
    affineThetaFunction_a3_twelve_zero]
  simp only [theta12_int_eq, theta12Sign_int_eq, omega0Code]
  split_ifs <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul] <;>
    ring

/-- Explicit level-12 theta-constant formula for `a3ThetaKernel c ![2, 1, 0] τ` (corresponding to
the level-2 dominant weight `a3Weight2000`). -/
theorem a3ThetaKernel_2000 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ![2, 1, 0] τ =
      c ![0, 0, 0] * theta12 1 τ * (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) +
      c ![2, 0, 0] * theta12 5 τ * (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) +
      c ![1, 1, 0] * (-(theta12 1 τ + theta12 5 τ) *
          (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ) -
        2 * theta12 3 τ * (theta12 2 τ ^ 2 - theta12 4 τ ^ 2)) := by
  let T : List MonomEntry :=
    [(0, 0, 1, 2, 2), (0, 1, 4, 6, -2), (1, 0, 2, 5, 2), (1, 4, 5, 6, -2),
     (2, 0, 1, 4, -2), (2, 0, 4, 5, -2), (2, 1, 2, 6, 2), (2, 2, 2, 3, -4),
     (2, 2, 5, 6, 2), (2, 3, 4, 4, 4)]
  rw [show (![2, 1, 0] : Fin 3 → ℚ) = fun j ↦ ((![2, 1, 0] : Fin 3 → ℤ) j : ℚ) by
      ext j; fin_cases j <;> simp,
    a3ThetaKernel_even_eq_monoms hc_per hc_weyl ![2, 1, 0] (by decide) τ T (by decide) (by decide)]
  simp only [T, evalMonoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

/-- Explicit level-12 theta-constant formula for `a3ThetaKernel c ![4, 1, 0] τ` (corresponding to
the level-2 dominant weight `a3Weight0020`). -/
theorem a3ThetaKernel_0020 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ![4, 1, 0] τ =
      c ![0, 0, 0] * theta12 5 τ * (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) +
      c ![2, 0, 0] * theta12 1 τ * (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) +
      c ![1, 1, 0] * (-(theta12 1 τ + theta12 5 τ) *
          (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ) -
        2 * theta12 3 τ * (theta12 2 τ ^ 2 - theta12 4 τ ^ 2)) := by
  let T : List MonomEntry :=
    [(0, 0, 2, 5, 2), (0, 4, 5, 6, -2), (1, 0, 1, 2, 2), (1, 1, 4, 6, -2),
     (2, 0, 1, 4, -2), (2, 0, 4, 5, -2), (2, 1, 2, 6, 2), (2, 2, 2, 3, -4),
     (2, 2, 5, 6, 2), (2, 3, 4, 4, 4)]
  rw [show (![4, 1, 0] : Fin 3 → ℚ) = fun j ↦ ((![4, 1, 0] : Fin 3 → ℤ) j : ℚ) by
      ext j; fin_cases j <;> simp,
    a3ThetaKernel_even_eq_monoms hc_per hc_weyl ![4, 1, 0] (by decide) τ T (by decide) (by decide)]
  simp only [T, evalMonoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

/-- Explicit level-12 theta-constant formula for `a3ThetaKernel c ![3, 2, 0] τ` (corresponding to
the level-2 dominant weight `a3Weight0101`). -/
theorem a3ThetaKernel_0101 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ![3, 2, 0] τ =
      -(c ![0, 0, 0] + c ![2, 0, 0]) * theta12 3 τ *
          (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) +
      c ![1, 1, 0] * ((theta12 1 τ + theta12 5 τ) * (theta12 0 τ ^ 2 - theta12 6 τ ^ 2) -
        2 * theta12 3 τ * (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ)) := by
  let T : List MonomEntry :=
    [(0, 0, 2, 3, -2), (0, 3, 4, 6, 2), (1, 0, 2, 3, -2), (1, 3, 4, 6, 2),
     (2, 0, 0, 1, 2), (2, 0, 0, 5, 2), (2, 0, 3, 4, -4), (2, 1, 6, 6, -2),
     (2, 2, 3, 6, 4), (2, 5, 6, 6, -2)]
  rw [show (![3, 2, 0] : Fin 3 → ℚ) = fun j ↦ ((![3, 2, 0] : Fin 3 → ℤ) j : ℚ) by
      ext j; fin_cases j <;> simp,
    a3ThetaKernel_even_eq_monoms hc_per hc_weyl ![3, 2, 0] (by decide) τ T (by decide) (by decide)]
  simp only [T, evalMonoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

/-- Explicit level-12 theta-constant formula for `a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ`
(corresponding to the level-2 dominant weight `a3Weight1100`). -/
theorem a3ThetaKernel_1100 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ =
      (theta12 1 τ - theta12 5 τ) *
        (c ![1 / 2, 1 / 2, -1 / 2] *
            (theta12 0 τ * (theta12 1 τ + theta12 5 τ) - 2 * theta12 3 τ * theta12 4 τ) +
         c ![3 / 2, 1 / 2, 1 / 2] *
            (theta12 6 τ * (theta12 1 τ + theta12 5 τ) - 2 * theta12 2 τ * theta12 3 τ)) := by
  let T : List MonomEntry :=
    [(0, 0, 1, 1, 2), (0, 0, 5, 5, -2), (0, 1, 3, 4, -4), (0, 3, 4, 5, 4),
     (1, 1, 1, 6, 2), (1, 1, 2, 3, -4), (1, 2, 3, 5, 4), (1, 5, 5, 6, -2)]
  rw [show (![5 / 2, 3 / 2, -1 / 2] : Fin 3 → ℚ) =
      fun j ↦ ((![5, 3, -1] : Fin 3 → ℤ) j : ℚ) / 2 by ext j; fin_cases j <;> norm_num,
    a3ThetaKernel_omega0_eq_monoms hc_per hc_weyl ![5, 3, -1]
      (fun j ↦ by fin_cases j <;> decide) (by decide) τ T (by decide) (by decide)]
  simp only [T, evalMonoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

/-- Explicit level-12 theta-constant formula for `a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ`
(corresponding to the level-2 dominant weight `a3Weight0011`). -/
theorem a3ThetaKernel_0011 {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ =
      (theta12 1 τ - theta12 5 τ) *
        (c ![1 / 2, 1 / 2, -1 / 2] *
            (theta12 6 τ * (theta12 1 τ + theta12 5 τ) - 2 * theta12 2 τ * theta12 3 τ) +
         c ![3 / 2, 1 / 2, 1 / 2] *
            (theta12 0 τ * (theta12 1 τ + theta12 5 τ) - 2 * theta12 3 τ * theta12 4 τ)) := by
  let T : List MonomEntry :=
    [(0, 1, 1, 6, 2), (0, 1, 2, 3, -4), (0, 2, 3, 5, 4), (0, 5, 5, 6, -2),
     (1, 0, 1, 1, 2), (1, 0, 5, 5, -2), (1, 1, 3, 4, -4), (1, 3, 4, 5, 4)]
  rw [show (![7 / 2, 3 / 2, 1 / 2] : Fin 3 → ℚ) =
      fun j ↦ ((![7, 3, 1] : Fin 3 → ℤ) j : ℚ) / 2 by ext j; fin_cases j <;> norm_num,
    a3ThetaKernel_omega0_eq_monoms hc_per hc_weyl ![7, 3, 1]
      (fun j ↦ by fin_cases j <;> decide) (by decide) τ T (by decide) (by decide)]
  simp only [T, evalMonoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

end Papers.arxiv_2403_03464
