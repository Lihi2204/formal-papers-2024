module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ada Šadl Praprotnik, Aleš Vavpetič, Emil
   Žagar, "Optimal one-sided approximants of circular arc", arXiv:2401.09129v1,
   https://arxiv.org/abs/2401.09129, DOI: https://doi.org/10.1016/j.cagd.2024.102401. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09129.QuarticG1Family

/-!
# Unique Equioscillating Outer Quartic $G^1$ Solution and Semicircle Boundary

This module formalizes Lemma 5, the semicircle boundary analysis at
$\varphi = \pi / 2$, and the explicit optimal outer quartic $G^1$ parameters (`quarticG1UHat`,
`quarticG1VHat`, `quarticG1OuterXi`, `quarticG1OuterEta`) for Section 7.2 of
Ada Šadl Praprotnik, Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular
arc* (`arXiv:2401.09129v1`). Global optimality (`\label{lem:quarticG1}` and Theorem 7) is proved
in `Papers.arxiv_2401_09129.QuarticG1Outer`.

## Main declarations

- `Papers.arxiv_2401_09129.quarticG1P1_neg_six_sqrt_two_sub_five_neg`,
  `Papers.arxiv_2401_09129.quarticG1P1_zero_pos`,
  `Papers.arxiv_2401_09129.quarticG1P1_three_mul_eq`,
  `Papers.arxiv_2401_09129.quarticG1P1_three_mul_pos`,
  `Papers.arxiv_2401_09129.quarticG1P1_utilde_neg`,
  `Papers.arxiv_2401_09129.quarticG1P1_zero_eval`,
  `Papers.arxiv_2401_09129.quarticG1P1_zero_utilde`,
  `Papers.arxiv_2401_09129.not_exists_root_quarticG1P1_Ioo_pi_div_two`,
  `Papers.arxiv_2401_09129.not_exists_sol_system_quartic1_uv_domainD_pi_div_two`,
  `Papers.arxiv_2401_09129.existsUnique_quarticG1P1_root_Ioo`,
  `Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_domainD`,
  `Papers.arxiv_2401_09129.existsUnique_quarticG1UHat_Ioc`,
  `Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_Ioc`,
  `Papers.arxiv_2401_09129.quarticG1UHat`, `Papers.arxiv_2401_09129.quarticG1VHat`,
  `Papers.arxiv_2401_09129.quarticG1OuterXi`, `Papers.arxiv_2401_09129.quarticG1OuterEta`,
  `Papers.arxiv_2401_09129.isOuterApprox_quarticG1Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Outer`,
  `Papers.arxiv_2401_09129.maxRadialError_quarticG1Outer`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quarticG1Outer`.

## Source correspondence

- Lemma `\label{lem:uhat}` (lines 756–777).

## Formalization Notes

- At $\varphi = \pi / 2$ ($c = \cos\varphi = 0$), $p_1$ reduces to
  $p_1(u) = -4(65 + 46\sqrt{2})(u^2 - k^2)$ and vanishes at the right endpoint $\tilde{u} = k$
  (`Papers.arxiv_2401_09129.quarticG1P1_zero_eval`,
  `Papers.arxiv_2401_09129.not_exists_root_quarticG1P1_Ioo_pi_div_two`,
  `Papers.arxiv_2401_09129.not_exists_sol_system_quartic1_uv_domainD_pi_div_two`). Replacing
  $(3c, \tilde{u})$ by $(3c, \tilde{u}]$ restores uniform existence and uniqueness across all
  $0 < \varphi \le \pi / 2$ (`Papers.arxiv_2401_09129.existsUnique_quarticG1UHat_Ioc`,
  `Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_Ioc`), while the open-interval
  statement holds verbatim for $0 < \varphi < \pi / 2$
  (`Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_domainD`).
-/

public section

open Polynomial Set

namespace Papers.arxiv_2401_09129

section QuarticG1Existence

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

private lemma bernstein_sum_pos {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {coeff : Fin (n + 1) → ℝ} (hpos : ∀ i, 0 < coeff i) :
    0 < ∑ i : Fin (n + 1), coeff i * c ^ (i : ℕ) * (1 - c) ^ (n - (i : ℕ)) :=
  Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (hpos i) (pow_pos hc0 _))
    (pow_pos (sub_pos.mpr hc1) _)) Finset.univ_nonempty

private lemma bernstein_sum_neg {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {coeff : Fin (n + 1) → ℝ} (hneg : ∀ i, coeff i < 0) :
    ∑ i : Fin (n + 1), coeff i * c ^ (i : ℕ) * (1 - c) ^ (n - (i : ℕ)) < 0 := by
  have hpos := bernstein_sum_pos hc0 hc1 (coeff := fun i ↦ -coeff i) (fun i ↦ neg_pos.mpr (hneg i))
  have heq : ∑ i : Fin (n + 1), (-coeff i) * c ^ (i : ℕ) * (1 - c) ^ (n - (i : ℕ)) =
      -∑ i : Fin (n + 1), coeff i * c ^ (i : ℕ) * (1 - c) ^ (n - (i : ℕ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- For $0 < c < 1$, $p_1(c, -6\sqrt{2} - 5) < 0$. -/
theorem quarticG1P1_neg_six_sqrt_two_sub_five_neg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    quarticG1P1 c (-6 * √2 - 5) < 0 := by
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let a : Fin 8 → ℝ := ![
    -47028 - 33256 * √2, -419400 - 296540 * √2, -1500875 - 1061280 * √2,
    -2868170 - 2028204 * √2, -3286070 - 2323840 * √2, -2411392 - 1705240 * √2,
    -1138032 - 804736 * √2, -275328 - 194688 * √2]
  have hneg : ∀ i : Fin 8, a i < 0 := by
    have h2 := seven_fifths_lt_sqrt_two; intro i; fin_cases i <;> dsimp [a] <;> linarith
  have hid : quarticG1P1Num c (-6 * √2 - 5) =
      (1 - c) * ∑ i : Fin 8, a i * c ^ (i : ℕ) * (1 - c) ^ (7 - (i : ℕ)) := by
    rw [Fin.sum_univ_eight, quarticG1P1Num_def, quarticG1Alpha4_def, quarticG1Alpha3_def,
      quarticG1Alpha2_def, quarticG1Alpha1_def, quarticG1Alpha0_def]
    dsimp [a]
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (-(20400) - 20088 * c + 51432 * c ^ 2 - 20736 * c ^ 3 - 30336 * c ^ 4 +
      13608 * c ^ 5 + 17160 * c ^ 6 + 4752 * c ^ 7 - 6624 * √2 - 9936 * √2 * c +
      18288 * √2 * c ^ 2 - 14256 * √2 * c ^ 3 - 8784 * √2 * c ^ 4 + 9504 * √2 * c ^ 5 +
      4896 * √2 * c ^ 6 - 2592 * √2 ^ 2 * c + 1296 * √2 ^ 2 * c ^ 2 - 4320 * √2 ^ 2 * c ^ 3 +
      1296 * √2 ^ 2 * c ^ 4 + 1728 * √2 ^ 2 * c ^ 5) * hsq
  have hnum_neg : quarticG1P1Num c (-6 * √2 - 5) < 0 := by
    rw [hid]; exact mul_neg_of_pos_of_neg h1c_pos (bernstein_sum_neg hc0 hc1 hneg)
  rw [quarticG1P1_eq_div]; exact div_neg_of_neg_of_pos hnum_neg hc2_pos

/-- For $0 \le c < 1$, $p_1(c, 0) > 0$. -/
theorem quarticG1P1_zero_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : 0 < quarticG1P1 c 0 := by
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  let b : Fin 5 → ℝ := ![272 + 192 * √2, 1740 + 1224 * √2, 3780 + 2628 * √2,
    1773 + 1116 * √2, 1746 + 1080 * √2]
  have hpos : ∀ i : Fin 5, 0 < b i := by
    have h2 := seven_fifths_lt_sqrt_two; intro i; fin_cases i <;> dsimp [b] <;> linarith
  have hid : quarticG1P1Num c 0 =
      ∑ i : Fin 5, b i * (c ^ 2) ^ (i : ℕ) * (1 - c ^ 2) ^ (4 - (i : ℕ)) := by
    rw [Fin.sum_univ_five, quarticG1P1Num_def, quarticG1Alpha4_def, quarticG1Alpha3_def,
      quarticG1Alpha2_def, quarticG1Alpha1_def, quarticG1Alpha0_def]
    dsimp [b]; ring
  have hnum_pos : 0 < quarticG1P1Num c 0 := by
    rw [hid]
    rcases eq_or_lt_of_le hc0 with rfl | hc0_pos
    · rw [Fin.sum_univ_five]; dsimp [b]; have h2 := seven_fifths_lt_sqrt_two; norm_num; linarith
    · exact bernstein_sum_pos (sq_pos_of_pos hc0_pos) (by nlinarith) hpos
  rw [quarticG1P1_eq_div]; exact div_pos hnum_pos hc2_pos

/-- Exact closed form $p_1(c, 3c) = 16(17 + 12\sqrt{2})(1 - c^2)^3$ for $c^2 \neq 1$. -/
theorem quarticG1P1_three_mul_eq {c : ℝ} (hc : c ^ 2 ≠ 1) :
    quarticG1P1 c (3 * c) = 16 * (17 + 12 * √2) * (1 - c ^ 2) ^ 3 := by
  have hc2 : 1 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hc.symm
  have hid : quarticG1P1Num c (3 * c) = 16 * (17 + 12 * √2) * (1 - c ^ 2) ^ 4 := by
    rw [quarticG1P1Num_def, quarticG1Alpha4_def, quarticG1Alpha3_def, quarticG1Alpha2_def,
      quarticG1Alpha1_def, quarticG1Alpha0_def]; ring
  rw [quarticG1P1_eq_div, hid]; field_simp [hc2]

/-- For $-1 < c < 1$, $p_1(c, 3c) > 0$. -/
theorem quarticG1P1_three_mul_pos {c : ℝ} (hc : |c| < 1) : 0 < quarticG1P1 c (3 * c) := by
  have hlt := abs_lt.mp hc; have hc2 : c ^ 2 < 1 := by nlinarith [hlt.1, hlt.2]
  rw [quarticG1P1_three_mul_eq hc2.ne]
  have h1 : 0 < 1 - c ^ 2 := sub_pos.mpr hc2; have h2 : (0 : ℝ) < 17 + 12 * √2 := by positivity
  positivity

/-- For $0 < c < 1$, $p_1(c, \tilde{u}(c)) < 0$. -/
theorem quarticG1P1_utilde_neg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    quarticG1P1 c (quarticG1UTilde c) < 0 := by
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let d : Fin 8 → ℝ := ![
    3332 - 4109 * quarticG1K + (2352 - 2905 * quarticG1K) * √2,
    30571 - 37205 * quarticG1K + (21584 - 26285 * quarticG1K) * √2,
    116750 - 141792 * quarticG1K + (82480 - 100135 * quarticG1K) * √2,
    241868 - 296548 * quarticG1K + (170932 - 209377 * quarticG1K) * √2,
    294700 - 369334 * quarticG1K + (208320 - 260736 * quarticG1K) * √2,
    212156 - 274778 * quarticG1K + (149968 - 193970 * quarticG1K) * √2,
    84000 - 113288 * quarticG1K + (59360 - 79968 * quarticG1K) * √2,
    14196 - 19992 * quarticG1K + (10024 - 14112 * quarticG1K) * √2]
  have hneg : ∀ i : Fin 8, d i < 0 := by
    have hk := one_lt_quarticG1K; have h2 := seven_fifths_lt_sqrt_two
    have h2k : 1 * (7 / 5 : ℝ) < quarticG1K * √2 := by nlinarith
    intro i; fin_cases i <;> dsimp [d] <;> nlinarith
  have hid : 49 * quarticG1P1Num c (quarticG1UTilde c) =
      16 * c * (1 - c) ^ 4 * ∑ i : Fin 8, d i * c ^ (i : ℕ) * (1 - c) ^ (7 - (i : ℕ)) := by
    rw [Fin.sum_univ_eight, quarticG1P1Num_def, quarticG1Alpha4_def, quarticG1Alpha3_def,
      quarticG1Alpha2_def, quarticG1Alpha1_def, quarticG1Alpha0_def, quarticG1UTilde_def]
    dsimp [d]
    have hk2 := quarticG1K_sq; have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (-(12740) + 50960 * c - 41972 * c ^ 2 - 86800 * c ^ 3 +
      180684 * c ^ 4 - 85232 * c ^ 5 - 40376 * c ^ 6 + 36848 * c ^ 7 + 10388 * c ^ 8 -
      15456 * c ^ 9 + 3500 * c ^ 10 + 224 * c ^ 11 - 28 * c ^ 12 + 784 * quarticG1K * c -
      4704 * quarticG1K * c ^ 2 + 13132 * quarticG1K * c ^ 3 - 23912 * quarticG1K * c ^ 4 +
      31752 * quarticG1K * c ^ 5 - 28616 * quarticG1K * c ^ 6 + 12544 * quarticG1K * c ^ 7 +
      3528 * quarticG1K * c ^ 8 - 7448 * quarticG1K * c ^ 9 + 3528 * quarticG1K * c ^ 10 -
      588 * quarticG1K * c ^ 11 + 49 * quarticG1K ^ 2 * c ^ 2 - 392 * quarticG1K ^ 2 * c ^ 3 +
      1421 * quarticG1K ^ 2 * c ^ 4 - 3136 * quarticG1K ^ 2 * c ^ 5 +
      4802 * quarticG1K ^ 2 * c ^ 6 - 5488 * quarticG1K ^ 2 * c ^ 7 +
      4802 * quarticG1K ^ 2 * c ^ 8 - 3136 * quarticG1K ^ 2 * c ^ 9 +
      1421 * quarticG1K ^ 2 * c ^ 10 - 392 * quarticG1K ^ 2 * c ^ 11 +
      49 * quarticG1K ^ 2 * c ^ 12 - 9016 * √2 + 36064 * √2 * c - 29736 * √2 * c ^ 2 -
      61600 * √2 * c ^ 3 + 129416 * √2 * c ^ 4 - 64736 * √2 * c ^ 5 -
      21168 * √2 * c ^ 6 + 17248 * √2 * c ^ 7 + 15288 * √2 * c ^ 8 -
      16128 * √2 * c ^ 9 + 4760 * √2 * c ^ 10 - 448 * √2 * c ^ 11 + 56 * √2 * c ^ 12 +
      588 * √2 * quarticG1K * c - 3528 * √2 * quarticG1K * c ^ 2 +
      9800 * √2 * quarticG1K * c ^ 3 - 17640 * √2 * quarticG1K * c ^ 4 +
      23128 * √2 * quarticG1K * c ^ 5 - 20776 * √2 * quarticG1K * c ^ 6 +
      9408 * √2 * quarticG1K * c ^ 7 + 1960 * √2 * quarticG1K * c ^ 8 -
      4900 * √2 * quarticG1K * c ^ 9 + 2352 * √2 * quarticG1K * c ^ 10 -
      392 * √2 * quarticG1K * c ^ 11) * hk2 +
      (-(10304) + 41216 * c - 33984 * c ^ 2 - 70400 * c ^ 3 + 147904 * c ^ 4 -
        73984 * c ^ 5 - 24192 * c ^ 6 + 19712 * c ^ 7 + 17472 * c ^ 8 - 18432 * c ^ 9 +
        5440 * c ^ 10 - 512 * c ^ 11 + 64 * c ^ 12 + 672 * quarticG1K * c -
        4032 * quarticG1K * c ^ 2 + 11200 * quarticG1K * c ^ 3 - 20160 * quarticG1K * c ^ 4 +
        26432 * quarticG1K * c ^ 5 - 23744 * quarticG1K * c ^ 6 + 10752 * quarticG1K * c ^ 7 +
        2240 * quarticG1K * c ^ 8 - 5600 * quarticG1K * c ^ 9 + 2688 * quarticG1K * c ^ 10 -
        448 * quarticG1K * c ^ 11) * hsq
  have hpref : 0 < 16 * c * (1 - c) ^ 4 := mul_pos (mul_pos (by norm_num) hc0) (pow_pos h1c_pos 4)
  have h49_neg : 49 * quarticG1P1Num c (quarticG1UTilde c) < 0 := by
    rw [hid]; exact mul_neg_of_pos_of_neg hpref (bernstein_sum_neg hc0 hc1 hneg)
  have hnum_neg : quarticG1P1Num c (quarticG1UTilde c) < 0 := by linarith
  rw [quarticG1P1_eq_div]; exact div_neg_of_neg_of_pos hnum_neg hc2_pos

/-- At the semicircle ($c = 0$), $p_1(0, u) = -4(65 + 46\sqrt{2})(u^2 - k^2)$. -/
theorem quarticG1P1_zero_eval (u : ℝ) :
    quarticG1P1 0 u = -4 * (65 + 46 * √2) * (u ^ 2 - quarticG1K ^ 2) := by
  rw [quarticG1P1_def, quarticG1Alpha4_def, quarticG1Alpha3_def, quarticG1Alpha2_def,
    quarticG1Alpha1_def, quarticG1Alpha0_def]
  have hk2 := quarticG1K_sq; have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_mul, sub_zero, div_one]
  linear_combination (-(260) - 184 * √2) * hk2 - (1472 / 7) * hsq

/-- At the semicircle ($c = 0$), $p_1(0, \tilde{u}(0)) = 0$ since $\tilde{u}(0) = k$. -/
theorem quarticG1P1_zero_utilde : quarticG1P1 0 (quarticG1UTilde 0) = 0 := by
  rw [quarticG1P1_zero_eval, quarticG1UTilde_def]; ring

/-- Semicircle counterexample: at $\varphi = \pi / 2$, $p_1(0, \cdot)$ has no zero in
$(3\cos(\pi / 2), \tilde{u}(\cos(\pi / 2)))$. -/
theorem not_exists_root_quarticG1P1_Ioo_pi_div_two :
    ¬ ∃ u ∈ Set.Ioo (3 * Real.cos (Real.pi / 2)) (quarticG1UTilde (Real.cos (Real.pi / 2))),
      quarticG1P1 (Real.cos (Real.pi / 2)) u = 0 := by
  rw [Real.cos_pi_div_two]; rintro ⟨u, ⟨hu0, hut⟩, hp1⟩
  rw [quarticG1P1_zero_eval] at hp1; rw [quarticG1UTilde_def] at hut
  have hut' : u < quarticG1K := by linarith
  have hu2 := (mul_eq_zero.mp hp1).resolve_left (by positivity : (-4 : ℝ) * (65 + 46 * √2) ≠ 0)
  nlinarith [quarticG1K_pos]

/-- Semicircle counterexample: at $\varphi = \pi / 2$, the equioscillation system has no solution
in $(3\cos(\pi / 2), \tilde{u}(\cos(\pi / 2))) \times [8 - 5\cos(\pi / 2), \infty)$. -/
theorem not_exists_sol_system_quartic1_uv_domainD_pi_div_two :
    ¬ ∃ q ∈ Set.Ioo (3 * Real.cos (Real.pi / 2)) (quarticG1UTilde (Real.cos (Real.pi / 2))) ×ˢ
        Set.Ici (8 - 5 * Real.cos (Real.pi / 2)),
      quarticG1PsiUV (Real.pi / 2) q.1 q.2 (√2 - 1) = 0 ∧
        deriv (quarticG1PsiUV (Real.pi / 2) q.1 q.2) (√2 - 1) = 0 := by
  rintro ⟨q, ⟨hq1, _⟩, hsys⟩
  rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 (by positivity) le_rfl] at hsys
  exact not_exists_root_quarticG1P1_Ioo_pi_div_two ⟨q.1, hq1, hsys.1⟩

private noncomputable def quarticG1P1Poly (c : ℝ) : ℝ[X] :=
  Polynomial.C (quarticG1Alpha4 c / (1 - c ^ 2)) * Polynomial.X ^ 4 +
    Polynomial.C (quarticG1Alpha3 c / (1 - c ^ 2)) * Polynomial.X ^ 3 +
    Polynomial.C (quarticG1Alpha2 c / (1 - c ^ 2)) * Polynomial.X ^ 2 +
    Polynomial.C (quarticG1Alpha1 c / (1 - c ^ 2)) * Polynomial.X +
    Polynomial.C (quarticG1Alpha0 c / (1 - c ^ 2))

private lemma eval_quarticG1P1Poly (c u : ℝ) :
    (quarticG1P1Poly c).eval u = quarticG1P1 c u := by
  dsimp [quarticG1P1Poly]; rw [quarticG1P1_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; ring

private lemma continuous_quarticG1P1 (c : ℝ) : Continuous (quarticG1P1 c) := by
  have heq : quarticG1P1 c = fun u ↦ (quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 +
      quarticG1Alpha2 c * u ^ 2 + quarticG1Alpha1 c * u + quarticG1Alpha0 c) / (1 - c ^ 2) :=
    funext (quarticG1P1_def c)
  rw [heq]; fun_prop

private lemma natDegree_quarticG1P1Poly_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (quarticG1P1Poly c).natDegree = 4 := by
  have hlc_pos : 0 < quarticG1Alpha4 c / (1 - c ^ 2) := by
    rw [quarticG1Alpha4_def]; exact div_pos (by positivity) (by nlinarith)
  have hlt3 : (Polynomial.C (quarticG1Alpha3 c / (1 - c ^ 2)) * Polynomial.X ^ 3).degree <
      ((4 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_pow_le 3 (quarticG1Alpha3 c / (1 - c ^ 2))).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 3 < 4))
  have hlt2 : (Polynomial.C (quarticG1Alpha2 c / (1 - c ^ 2)) * Polynomial.X ^ 2).degree <
      ((4 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_pow_le 2 (quarticG1Alpha2 c / (1 - c ^ 2))).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 2 < 4))
  have hlt1 : (Polynomial.C (quarticG1Alpha1 c / (1 - c ^ 2)) * Polynomial.X).degree <
      ((4 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_le (quarticG1Alpha1 c / (1 - c ^ 2))).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 1 < 4))
  have hlt0 : (Polynomial.C (quarticG1Alpha0 c / (1 - c ^ 2))).degree <
      ((4 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide : 0 < 4))
  let q := Polynomial.C (quarticG1Alpha3 c / (1 - c ^ 2)) * Polynomial.X ^ 3 +
      Polynomial.C (quarticG1Alpha2 c / (1 - c ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (quarticG1Alpha1 c / (1 - c ^ 2)) * Polynomial.X +
      Polynomial.C (quarticG1Alpha0 c / (1 - c ^ 2))
  have hq_deg : q.degree < ((4 : ℕ) : WithBot ℕ) := by
    dsimp [q]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt ((Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt hlt3 hlt2)) hlt1)) hlt0)
  have hp_eq : quarticG1P1Poly c =
      Polynomial.C (quarticG1Alpha4 c / (1 - c ^ 2)) * Polynomial.X ^ 4 + q := by
    dsimp [quarticG1P1Poly, q]; ring
  have hdeg_lead : (Polynomial.C (quarticG1Alpha4 c / (1 - c ^ 2)) * Polynomial.X ^ 4).degree =
      ((4 : ℕ) : WithBot ℕ) := Polynomial.degree_C_mul_X_pow 4 hlc_pos.ne'
  rw [hp_eq, Polynomial.natDegree_add_eq_left_of_degree_lt (hq_deg.trans_eq hdeg_lead.symm)]
  exact Polynomial.natDegree_C_mul_X_pow 4 _ hlc_pos.ne'

private lemma quarticG1P1_pos_at_large_neg_and_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∃ u₀ < -6 * √2 - 5, 0 < quarticG1P1 c u₀) ∧
      (∃ u₁ > quarticG1UTilde c, 0 < quarticG1P1 c u₁) := by
  have ha4_pos : 0 < quarticG1Alpha4 c := by rw [quarticG1Alpha4_def]; positivity
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  let M : ℝ := max (|quarticG1UTilde c| + 1) (max (|-6 * √2 - 5| + 1)
    ((|quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| + |quarticG1Alpha0 c| + 1) /
      quarticG1Alpha4 c + 1))
  have hM_ge1 : 1 ≤ M := le_trans (by linarith [abs_nonneg (quarticG1UTilde c)]) (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_gt_ut : quarticG1UTilde c < M := by
    have h1 : |quarticG1UTilde c| + 1 ≤ M := le_max_left _ _
    linarith [le_abs_self (quarticG1UTilde c)]
  have hM_gt_neg : -M < -6 * √2 - 5 := by
    have h1 : |-6 * √2 - 5| + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [neg_le_abs (-6 * √2 - 5)]
  have hdom : ∀ u : ℝ, M ≤ |u| →
      0 < quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 + quarticG1Alpha2 c * u ^ 2 +
        quarticG1Alpha1 c * u + quarticG1Alpha0 c := by
    intro u hu
    have hu_ge1 : 1 ≤ |u| := le_trans hM_ge1 hu
    have hpow2 : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
    have hpow1 : |u| ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
    have hpow0 : (1 : ℝ) ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
    have hbnd : (|quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| +
        |quarticG1Alpha0 c|) / quarticG1Alpha4 c < |u| := by
      have h1 : (|quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| +
          |quarticG1Alpha0 c| + 1) / quarticG1Alpha4 c + 1 ≤ M :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 := div_lt_div_of_pos_right (by linarith :
        |quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| + |quarticG1Alpha0 c| <
          |quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| +
            |quarticG1Alpha0 c| + 1) ha4_pos
      linarith
    have hmul := (div_lt_iff₀' ha4_pos).mp hbnd
    have t3 : -(quarticG1Alpha3 c * u ^ 3) ≤ |quarticG1Alpha3 c| * |u| ^ 3 := by
      have h := neg_le_abs (quarticG1Alpha3 c * u ^ 3); rwa [abs_mul, abs_pow] at h
    have t2 : -(quarticG1Alpha2 c * u ^ 2) ≤ |quarticG1Alpha2 c| * |u| ^ 3 := by
      have h := neg_le_abs (quarticG1Alpha2 c * u ^ 2); rw [abs_mul, abs_pow] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _))
    have t1 : -(quarticG1Alpha1 c * u) ≤ |quarticG1Alpha1 c| * |u| ^ 3 := by
      have h := neg_le_abs (quarticG1Alpha1 c * u); rw [abs_mul] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _))
    have t0 : -quarticG1Alpha0 c ≤ |quarticG1Alpha0 c| * |u| ^ 3 :=
      le_trans (neg_le_abs _) (le_mul_of_one_le_right (abs_nonneg _) hpow0)
    have hmain : (|quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| +
        |quarticG1Alpha0 c|) * |u| ^ 3 < quarticG1Alpha4 c * u ^ 4 := by
      have h4 : |u| ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      calc (|quarticG1Alpha3 c| + |quarticG1Alpha2 c| + |quarticG1Alpha1 c| +
            |quarticG1Alpha0 c|) * |u| ^ 3
          < (quarticG1Alpha4 c * |u|) * |u| ^ 3 :=
            mul_lt_mul_of_pos_right hmul (pow_pos (by linarith) 3)
        _ = quarticG1Alpha4 c * u ^ 4 := by rw [← h4]; ring
    linarith
  refine ⟨⟨-M, hM_gt_neg, ?_⟩, ⟨M, hM_gt_ut, ?_⟩⟩
  · rw [quarticG1P1_def]; exact div_pos (hdom (-M) (by rw [abs_neg, abs_of_pos hM_pos])) hc2_pos
  · rw [quarticG1P1_def]; exact div_pos (hdom M (by rw [abs_of_pos hM_pos])) hc2_pos

private lemma exists_root_Ioo_of_continuous_opposite_sign {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (hopp : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0)) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, hfx⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, hfx⟩

/-- For $0 < c < 1$, $p_1(c, \cdot)$ has a unique zero in the open interval
$(3c, \tilde{u}(c))$. -/
theorem existsUnique_quarticG1P1_root_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃! u, u ∈ Set.Ioo (3 * c) (quarticG1UTilde c) ∧ quarticG1P1 c u = 0 := by
  have hc_abs : |c| < 1 := abs_lt.mpr ⟨by linarith, hc1⟩
  have hcont := continuous_quarticG1P1 c
  have ⟨⟨u₀, hu₀_lt, hu₀_pos⟩, ⟨u₁, hu₁_gt, hu₁_pos⟩⟩ :=
    quarticG1P1_pos_at_large_neg_and_pos hc0 hc1
  have ha_neg := quarticG1P1_neg_six_sqrt_two_sub_five_neg hc0 hc1
  have h0_pos := quarticG1P1_zero_pos hc0.le hc1
  have h3c_pos := quarticG1P1_three_mul_pos hc_abs
  have hut_neg := quarticG1P1_utilde_neg hc0 hc1
  have h3c_lt_ut := three_mul_lt_quarticG1UTilde hc1.ne
  have hneg6_lt_0 : -6 * √2 - 5 < 0 := by have h2 := seven_fifths_lt_sqrt_two; linarith
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := exists_root_Ioo_of_continuous_opposite_sign hcont hu₀_lt
    (Or.inr ⟨hu₀_pos, ha_neg⟩)
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := exists_root_Ioo_of_continuous_opposite_sign hcont hneg6_lt_0
    (Or.inl ⟨ha_neg, h0_pos⟩)
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := exists_root_Ioo_of_continuous_opposite_sign hcont h3c_lt_ut
    (Or.inr ⟨h3c_pos, hut_neg⟩)
  obtain ⟨r₄, hr₄_mem, hr₄⟩ := exists_root_Ioo_of_continuous_opposite_sign hcont hu₁_gt
    (Or.inl ⟨hut_neg, hu₁_pos⟩)
  refine ⟨r₃, ⟨hr₃_mem, hr₃⟩, fun r' ⟨hr'_mem, hr'⟩ ↦ ?_⟩
  by_contra hne
  have hpoly_ne : quarticG1P1Poly c ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_quarticG1P1Poly_eq hc0 hc1
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let S : Finset ℝ := {r₁, r₂, r₃, r', r₄}
  have hdisj : r₁ < r₂ ∧ r₂ < r₃ ∧ r₂ < r' ∧ r₃ < r₄ ∧ r' < r₄ :=
    ⟨hr₁_mem.2.trans hr₂_mem.1, hr₂_mem.2.trans (lt_trans (by linarith) hr₃_mem.1),
      hr₂_mem.2.trans (lt_trans (by linarith) hr'_mem.1), hr₃_mem.2.trans hr₄_mem.1,
      hr'_mem.2.trans hr₄_mem.1⟩
  have hcard : S.card = 5 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hdisj.2.2.2.2.ne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne h.symm, hdisj.2.2.2.1.ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj.2.1.ne, hdisj.2.2.1.ne, (hdisj.2.1.trans hdisj.2.2.2.1).ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj.1.ne, (hdisj.1.trans hdisj.2.1).ne, (hdisj.1.trans hdisj.2.2.1).ne,
        (hdisj.1.trans (hdisj.2.1.trans hdisj.2.2.2.1)).ne⟩
  have hsub : ∀ x ∈ S, x ∈ (quarticG1P1Poly c).roots := fun x hx ↦ by
    rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def, eval_quarticG1P1Poly]
    dsimp [S] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hr₁
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hr₂
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hr₃
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hr'
    rw [Finset.mem_singleton.mp hx]; exact hr₄
  have hcard_le : S.card ≤ (quarticG1P1Poly c).roots.card := by
    change S.val.card ≤ (quarticG1P1Poly c).roots.card
    exact Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hdeg_le := Polynomial.card_roots' (quarticG1P1Poly c)
  have hdeg := natDegree_quarticG1P1Poly_eq hc0 hc1
  omega

private lemma v_num_add_five_c_v_den_pos {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu0 : 0 ≤ u) :
    0 < quarticG1VNum c u + 5 * c * quarticG1VDen c u := by
  have hid : quarticG1VNum c u + 5 * c * quarticG1VDen c u =
      16 + (24 * √2 - 12) * c * u + (78 - 36 * √2) * c ^ 2 + (12 - 8 * √2) * c ^ 2 * u ^ 2 +
        (48 * √2 - 80) * c ^ 3 * u + (148 - 72 * √2) * c ^ 4 + (6 - 4 * √2) * u ^ 2 := by
    rw [quarticG1VNum_def, quarticG1VDen_def]; ring
  rw [hid]
  have h2 := seven_fifths_lt_sqrt_two; have h3 := sqrt_two_lt_three_halves
  have hcu : 0 ≤ c * u := mul_nonneg hc0 hu0
  have hc2u2 : 0 ≤ c ^ 2 * u ^ 2 := by positivity
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hc3u_le : c ^ 3 * u ≤ c * u := by
    calc c ^ 3 * u = c ^ 2 * (c * u) := by ring
      _ ≤ 1 * (c * u) := mul_le_mul_of_nonneg_right (by nlinarith) hcu
      _ = c * u := one_mul _
  have hm : (80 - 48 * √2) * c ^ 3 * u ≤ 13 * (c * u) := by
    have hcoeff : 80 - 48 * √2 ≤ 13 := by linarith
    have h1 : (80 - 48 * √2) * (c ^ 3 * u) ≤ 13 * (c ^ 3 * u) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  nlinarith

private lemma v_eq_neg_five_cos_add_sqrt_of_system {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hu_nonneg : 0 ≤ u)
    (hsys : quarticG1PsiUV φ u v (√2 - 1) = 0 ∧ deriv (quarticG1PsiUV φ u v) (√2 - 1) = 0) :
    v = -5 * Real.cos φ + √(64 + chebQuarticNode ^ 2 * (u - 3 * Real.cos φ) ^ 2) := by
  let c : ℝ := Real.cos φ
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁).le
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hquad := (quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_quad hφ₀ hφ₁ u v).mp hsys
  rw [quarticG1CoeffA2_ofUV hφ₀ hφ₁, quarticG1CoeffA1_ofUV hφ₀ hφ₁,
    quarticG1CoeffA0_ofUV hφ₀ hφ₁] at hquad
  have hA : 2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
      ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
        (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) = 0 := by
    have hm := congrArg (· * (64 * (1 - c ^ 2))) hquad.1
    rw [zero_mul] at hm
    have heq : (2 * ((u - 3 * c) ^ 2 / 64) * chebQuarticNode +
        ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
          (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) /
          (64 * (1 - c ^ 2))) * (64 * (1 - c ^ 2)) =
        2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
          ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
            (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) := by
      have hc2_ne : 1 - c ^ 2 ≠ 0 := hc2_pos.ne'
      change (2 * ((u - 3 * c) ^ 2 / 64) * chebQuarticNode + _ / (64 * (1 - c ^ 2))) *
        (64 * (1 - c ^ 2)) = _
      rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hc2_ne)]; ring
    linarith [hm, heq]
  have hB : (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64) = 0 := by
    linarith [hquad.2]
  have hlin := groebner_lin_elim_id c u v
  have hv_eq : quarticG1VDen c u * v = quarticG1VNum c u := by
    have hid : 2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
        ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
          (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) +
        c ^ 2 * ((u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64)) = 0 := by
      rw [hA, hB]; ring
    rw [hlin] at hid; linarith
  have hden_pos : 0 < quarticG1VDen c u := by
    rw [quarticG1VDen_def]; by_contra hle
    have hu0 : u = 0 := le_antisymm (by nlinarith) hu_nonneg
    have hc0_eq : c = 0 := le_antisymm (by nlinarith) hc0
    rw [hu0, hc0_eq, quarticG1VDen_def, quarticG1VNum_def] at hv_eq; norm_num at hv_eq
  have hsum_pos : 0 < quarticG1VDen c u * (v + 5 * c) := by
    have heq : quarticG1VDen c u * (v + 5 * c) =
        quarticG1VNum c u + 5 * c * quarticG1VDen c u := by linear_combination hv_eq
    rw [heq]; exact v_num_add_five_c_v_den_pos hc0 hc1 hu_nonneg
  have hv5_pos : 0 < v + 5 * c := pos_of_mul_pos_right hsum_pos hden_pos.le
  have hsq : (v + 5 * c) ^ 2 = 64 + chebQuarticNode ^ 2 * (u - 3 * c) ^ 2 := by linarith
  have hsqrt : v + 5 * c = √(64 + chebQuarticNode ^ 2 * (u - 3 * c) ^ 2) := by
    rw [← Real.sqrt_sq hv5_pos.le, hsq]
  linarith

/-- On the open-first-factor domain
$\mathcal{D} = (3\cos\varphi, \tilde{u}(\cos\varphi)) \times [8 - 5\cos\varphi, \infty)$ for
$0 < \varphi < \pi / 2$, there is a unique solution of $\psi_{uv}(\sqrt{2} - 1, u, v) = 0$ and
$\psi_{uv}'(\sqrt{2} - 1, u, v) = 0$. -/
theorem existsUnique_sol_system_quartic1_uv_domainD {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃! q : ℝ × ℝ,
      q ∈ Set.Ioo (3 * Real.cos φ) (quarticG1UTilde (Real.cos φ)) ×ˢ
          Set.Ici (8 - 5 * Real.cos φ) ∧
        quarticG1PsiUV φ q.1 q.2 (√2 - 1) = 0 ∧
          deriv (quarticG1PsiUV φ q.1 q.2) (√2 - 1) = 0 := by
  let c : ℝ := Real.cos φ
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have hc1 : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁.le
  obtain ⟨u₀, ⟨hu₀_mem, hp1_u₀⟩, hu₀_uniq⟩ := existsUnique_quarticG1P1_root_Ioo hc0 hc1
  let v₀ : ℝ := -quarticG1Beta0 c u₀ / quarticG1Beta1 c
  have hsys₀ : quarticG1PsiUV φ u₀ v₀ (√2 - 1) = 0 ∧
      deriv (quarticG1PsiUV φ u₀ v₀) (√2 - 1) = 0 := by
    rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 hφ₀ hφ₁.le]
    exact ⟨hp1_u₀, (quarticG1P2_eq_zero_iff (by nlinarith)).mpr rfl⟩
  have hv₀_sqrt := v_eq_neg_five_cos_add_sqrt_of_system hφ₀ hφ₁.le (by linarith [hu₀_mem.1]) hsys₀
  have hv₀_ge : 8 - 5 * c ≤ v₀ := by
    rw [hv₀_sqrt]
    have h64 : (8 : ℝ) ^ 2 ≤ 64 + chebQuarticNode ^ 2 * (u₀ - 3 * c) ^ 2 := by
      nlinarith [sq_nonneg (chebQuarticNode * (u₀ - 3 * c))]
    linarith [Real.le_sqrt_of_sq_le h64]
  refine ⟨(u₀, v₀), ⟨⟨hu₀_mem, hv₀_ge⟩, hsys₀⟩, fun ⟨u, v⟩ ⟨⟨hu_mem, _⟩, hsys⟩ ↦ ?_⟩
  rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 hφ₀ hφ₁.le] at hsys
  have hu_eq : u = u₀ := hu₀_uniq u ⟨hu_mem, hsys.1⟩
  have hp2_v : v = -quarticG1Beta0 c u / quarticG1Beta1 c :=
    (quarticG1P2_eq_zero_iff (by nlinarith)).mp hsys.2
  have hv_eq : v = v₀ := by rw [hp2_v, hu_eq]
  exact Prod.ext hu_eq hv_eq

/-- For all $0 \le c < 1$, $p_1(c, \cdot)$ has a unique zero in $(3c, \tilde{u}(c)]$. -/
theorem existsUnique_quarticG1UHat_Ioc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃! u, u ∈ Set.Ioc (3 * c) (quarticG1UTilde c) ∧ quarticG1P1 c u = 0 := by
  rcases eq_or_lt_of_le hc0 with rfl | hc0_pos
  · refine ⟨quarticG1K, ⟨⟨by linarith [quarticG1K_pos], by rw [quarticG1UTilde_def]; linarith⟩,
      by rw [quarticG1P1_zero_eval]; ring⟩, fun u ⟨⟨hu0, hut⟩, hp1⟩ ↦ ?_⟩
    rw [quarticG1P1_zero_eval] at hp1; rw [quarticG1UTilde_def] at hut
    have hu2 := (mul_eq_zero.mp hp1).resolve_left (by positivity : (-4 : ℝ) * (65 + 46 * √2) ≠ 0)
    nlinarith [quarticG1K_pos]
  · obtain ⟨u₀, ⟨hu₀_mem, hp1_u₀⟩, hu₀_uniq⟩ := existsUnique_quarticG1P1_root_Ioo hc0_pos hc1
    refine ⟨u₀, ⟨⟨hu₀_mem.1, hu₀_mem.2.le⟩, hp1_u₀⟩, fun u ⟨⟨hu_gt, hu_le⟩, hp1_u⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hu_le with rfl | hu_lt
    · exact ((quarticG1P1_utilde_neg hc0_pos hc1).ne hp1_u).elim
    · exact hu₀_uniq u ⟨⟨hu_gt, hu_lt⟩, hp1_u⟩

/-- For all $0 < \varphi \le \pi / 2$, there is a unique solution of
$\psi_{uv}(\sqrt{2} - 1, u, v) = 0$ and $\psi_{uv}'(\sqrt{2} - 1, u, v) = 0$ on
$(3\cos\varphi, \tilde{u}(\cos\varphi)] \times [8 - 5\cos\varphi, \infty)$. -/
theorem existsUnique_sol_system_quartic1_uv_Ioc {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ∃! q : ℝ × ℝ,
      q ∈ Set.Ioc (3 * Real.cos φ) (quarticG1UTilde (Real.cos φ)) ×ˢ
          Set.Ici (8 - 5 * Real.cos φ) ∧
        quarticG1PsiUV φ q.1 q.2 (√2 - 1) = 0 ∧
          deriv (quarticG1PsiUV φ q.1 q.2) (√2 - 1) = 0 := by
  let c : ℝ := Real.cos φ
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨u₀, ⟨hu₀_mem, hp1_u₀⟩, hu₀_uniq⟩ := existsUnique_quarticG1UHat_Ioc hc0 hc1
  let v₀ : ℝ := -quarticG1Beta0 c u₀ / quarticG1Beta1 c
  have hsys₀ : quarticG1PsiUV φ u₀ v₀ (√2 - 1) = 0 ∧
      deriv (quarticG1PsiUV φ u₀ v₀) (√2 - 1) = 0 := by
    rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 hφ₀ hφ₁]
    exact ⟨hp1_u₀, (quarticG1P2_eq_zero_iff (by nlinarith)).mpr rfl⟩
  have hv₀_sqrt := v_eq_neg_five_cos_add_sqrt_of_system hφ₀ hφ₁ (by linarith [hu₀_mem.1]) hsys₀
  have hv₀_ge : 8 - 5 * c ≤ v₀ := by
    rw [hv₀_sqrt]
    have h64 : (8 : ℝ) ^ 2 ≤ 64 + chebQuarticNode ^ 2 * (u₀ - 3 * c) ^ 2 := by
      nlinarith [sq_nonneg (chebQuarticNode * (u₀ - 3 * c))]
    linarith [Real.le_sqrt_of_sq_le h64]
  refine ⟨(u₀, v₀), ⟨⟨hu₀_mem, hv₀_ge⟩, hsys₀⟩, fun ⟨u, v⟩ ⟨⟨hu_mem, _⟩, hsys⟩ ↦ ?_⟩
  rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 hφ₀ hφ₁] at hsys
  have hu_eq : u = u₀ := hu₀_uniq u ⟨hu_mem, hsys.1⟩
  have hp2_v : v = -quarticG1Beta0 c u / quarticG1Beta1 c :=
    (quarticG1P2_eq_zero_iff (by nlinarith)).mp hsys.2
  have hv_eq : v = v₀ := by rw [hp2_v, hu_eq]
  exact Prod.ext hu_eq hv_eq

/-- The unique equioscillating outer quartic $G^1$ parameter $u^\land(\varphi)$ in
$(3\cos\varphi, \tilde{u}(\cos\varphi)]$. -/
noncomputable def quarticG1UHat (φ : ℝ) : ℝ :=
  if h : 0 < φ ∧ φ ≤ Real.pi / 2 then
    (existsUnique_quarticG1UHat_Ioc (cos_nonneg_of_Ioc_pi_div_two h.1 h.2)
      (cos_lt_one_of_Ioc_pi_div_two h.1 h.2)).choose
  else 0

/-- Specification of `Papers.arxiv_2401_09129.quarticG1UHat` for $0 < \varphi \le \pi / 2$. -/
theorem quarticG1UHat_spec {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1UHat φ ∈ Set.Ioc (3 * Real.cos φ) (quarticG1UTilde (Real.cos φ)) ∧
      quarticG1P1 (Real.cos φ) (quarticG1UHat φ) = 0 := by
  have h : 0 < φ ∧ φ ≤ Real.pi / 2 := ⟨hφ₀, hφ₁⟩
  have hsub : quarticG1UHat φ =
      (existsUnique_quarticG1UHat_Ioc (cos_nonneg_of_Ioc_pi_div_two h.1 h.2)
        (cos_lt_one_of_Ioc_pi_div_two h.1 h.2)).choose := by
    unfold quarticG1UHat; exact dite_eq_iff.mpr (Or.inl ⟨h, rfl⟩)
  rw [hsub]
  exact (existsUnique_quarticG1UHat_Ioc (cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁)
    (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁)).choose_spec.1

/-- Uniqueness characterization of `Papers.arxiv_2401_09129.quarticG1UHat`. -/
theorem quarticG1UHat_eq {φ u : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hu : u ∈ Set.Ioc (3 * Real.cos φ) (quarticG1UTilde (Real.cos φ)))
    (hp1 : quarticG1P1 (Real.cos φ) u = 0) : u = quarticG1UHat φ :=
  ((existsUnique_quarticG1UHat_Ioc (cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁)
    (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁)).unique ⟨hu, hp1⟩ (quarticG1UHat_spec hφ₀ hφ₁))

/-- The unique equioscillating outer quartic $G^1$ parameter
$v^\land(\varphi) = -\frac{\beta_0(\cos\varphi, u^\land(\varphi))}{\beta_1(\cos\varphi)}$. -/
noncomputable def quarticG1VHat (φ : ℝ) : ℝ :=
  -quarticG1Beta0 (Real.cos φ) (quarticG1UHat φ) / quarticG1Beta1 (Real.cos φ)

lemma quarticG1VHat_def (φ : ℝ) :
    quarticG1VHat φ =
      -quarticG1Beta0 (Real.cos φ) (quarticG1UHat φ) / quarticG1Beta1 (Real.cos φ) := by rfl

/-- Complete specification of `(quarticG1UHat φ, quarticG1VHat φ)` for $0 < \varphi \le \pi / 2$. -/
theorem quarticG1VHat_spec {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    3 * Real.cos φ < quarticG1UHat φ ∧
      quarticG1UHat φ ≤ quarticG1UTilde (Real.cos φ) ∧
      8 - 5 * Real.cos φ < quarticG1VHat φ ∧
      (quarticG1VHat φ + 5 * Real.cos φ) ^ 2 =
        64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2 ∧
      quarticG1VHat φ = -5 * Real.cos φ +
        √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2) ∧
      quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) (√2 - 1) = 0 ∧
      deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ)) (√2 - 1) = 0 := by
  obtain ⟨⟨hu_gt, hu_le⟩, hp1⟩ := quarticG1UHat_spec hφ₀ hφ₁
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hsys : quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) (√2 - 1) = 0 ∧
      deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ)) (√2 - 1) = 0 := by
    rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 hφ₀ hφ₁]
    exact ⟨hp1, (quarticG1P2_eq_zero_iff (by nlinarith)).mpr (quarticG1VHat_def φ)⟩
  have hv_sqrt := v_eq_neg_five_cos_add_sqrt_of_system hφ₀ hφ₁ (by linarith) hsys
  have hpos_term : 0 < chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2 :=
    mul_pos (pow_pos chebQuarticNode_pos 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu_gt.ne'))
  have hlt_sqrt :
      8 < √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq : (quarticG1VHat φ + 5 * Real.cos φ) ^ 2 =
      64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2 := by
    have heq : quarticG1VHat φ + 5 * Real.cos φ =
        √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * Real.cos φ) ^ 2) := by linarith
    rw [heq, Real.sq_sqrt (by positivity)]
  exact ⟨hu_gt, hu_le, by linarith, hsq, hv_sqrt, hsys.1, hsys.2⟩

/-- The optimal outer quartic $G^1$ parameter $\xi^\land(\varphi)$. -/
noncomputable def quarticG1OuterXi (φ : ℝ) : ℝ :=
  quarticG1XiOfUV φ (quarticG1UHat φ) (quarticG1VHat φ)
lemma quarticG1OuterXi_def (φ : ℝ) :
    quarticG1OuterXi φ = quarticG1XiOfUV φ (quarticG1UHat φ) (quarticG1VHat φ) := by rfl

/-- The optimal outer quartic $G^1$ parameter $\eta^\land(\varphi)$. -/
noncomputable def quarticG1OuterEta (φ : ℝ) : ℝ :=
  quarticG1EtaOfUV (quarticG1UHat φ) (quarticG1VHat φ)
lemma quarticG1OuterEta_def (φ : ℝ) :
    quarticG1OuterEta φ = quarticG1EtaOfUV (quarticG1UHat φ) (quarticG1VHat φ) := by rfl

/-- For $0 < \varphi \le \pi / 2$, $\xi^\land(\varphi) > 0$. -/
theorem quarticG1OuterXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG1OuterXi φ := by
  have ⟨_, hu_le, hv_gt, _, _, _, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hut_lt : quarticG1UTilde (Real.cos φ) < 8 - 5 * Real.cos φ := by
    rw [quarticG1UTilde_eq]; have hk := quarticG1K_lt_eleven_tenths
    nlinarith [sq_nonneg (1 - Real.cos φ)]
  rw [quarticG1OuterXi_def, quarticG1XiOfUV_pos_iff hφ₀ hφ₁]; linarith

/-- Exact equioscillation factorization of the optimal outer quartic $G^1$ error. -/
theorem quarticG1PsiUV_hat_eq {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (t : ℝ) :
    quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) t =
      ((quarticG1UHat φ - 3 * Real.cos φ) ^ 2 / 64) * chebQuarticOuterProfile t := by
  have ⟨_, _, _, _, _, hval0, hder0⟩ := quarticG1VHat_spec hφ₀ hφ₁
  have hquad := (quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_quad hφ₀ hφ₁
    (quarticG1UHat φ) (quarticG1VHat φ)).mp ⟨hval0, hder0⟩
  rw [quarticG1CoeffA2_ofUV hφ₀ hφ₁] at hquad
  have hA1 : quarticG1CoeffA1 (Real.cos φ)
      (quarticG1XiOfUV φ (quarticG1UHat φ) (quarticG1VHat φ))
      (quarticG1EtaOfUV (quarticG1UHat φ) (quarticG1VHat φ)) =
      -2 * chebQuarticNode * ((quarticG1UHat φ - 3 * Real.cos φ) ^ 2 / 64) := by linarith [hquad.1]
  have hA0 : quarticG1CoeffA0 (Real.cos φ)
      (quarticG1XiOfUV φ (quarticG1UHat φ) (quarticG1VHat φ))
      (quarticG1EtaOfUV (quarticG1UHat φ) (quarticG1VHat φ)) =
      chebQuarticNode ^ 2 * ((quarticG1UHat φ - 3 * Real.cos φ) ^ 2 / 64) := by linarith [hquad.2]
  rw [quarticG1PsiUV_def, simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    quarticG1CoeffA2_ofUV hφ₀ hφ₁, hA1, hA0, evalQuadAt_def, chebQuarticOuterProfile_def]
  ring

/-- The optimal outer quartic $G^1$ curve is an outer approximant for $0 < \varphi \le \pi / 2$. -/
theorem isOuterApprox_quarticG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsOuterApprox (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) := by
  rw [isOuterApprox_def]; intro t _
  have heq : simplifiedRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) t =
      quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) t := by
    rw [quarticG1PsiUV_def, quarticG1OuterXi_def, quarticG1OuterEta_def]
  rw [heq, quarticG1PsiUV_hat_eq hφ₀ hφ₁]
  exact mul_nonneg (by positivity) (chebQuarticOuterProfile_nonneg t)

/-- Exact uniform simplified error of the optimal outer quartic $G^1$ approximant. -/
theorem maxSimplifiedError_quarticG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) =
      ((quarticG1UHat φ - 3 * Real.cos φ) ^ 2 / 64) * chebQuarticNode ^ 2 := by
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_quarticG1Curve _ _ _).continuousOn (fun t ht ↦ ?_)
    (t₀ := 0) ⟨by norm_num, by norm_num⟩ ?_
  · have heq : simplifiedRadialError
        (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) t =
        quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) t := by
      rw [quarticG1PsiUV_def, quarticG1OuterXi_def, quarticG1OuterEta_def]
    rw [heq, quarticG1PsiUV_hat_eq hφ₀ hφ₁, abs_of_nonneg
      (mul_nonneg (by positivity) (chebQuarticOuterProfile_nonneg t))]
    exact mul_le_mul_of_nonneg_left (chebQuarticOuterProfile_le ht) (by positivity)
  · have heq : simplifiedRadialError
        (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) 0 =
        quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) 0 := by
      rw [quarticG1PsiUV_def, quarticG1OuterXi_def, quarticG1OuterEta_def]
    rw [heq, quarticG1PsiUV_hat_eq hφ₀ hφ₁, chebQuarticOuterProfile_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]

/-- Exact uniform radial error of the optimal outer quartic $G^1$ approximant. -/
theorem maxRadialError_quarticG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) =
      √(1 + ((quarticG1UHat φ - 3 * Real.cos φ) ^ 2 / 64) * chebQuarticNode ^ 2) - 1 := by
  rw [maxRadialError_eq_of_isOuterApprox (continuous_quarticG1Curve _ _ _).continuousOn
    (isOuterApprox_quarticG1Outer hφ₀ hφ₁), maxSimplifiedError_quarticG1Outer hφ₀ hφ₁]

theorem vhat_sub_eight_sub_five_cos_lt {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1VHat φ - (8 - 5 * Real.cos φ) < (1 / 300) * (1 - Real.cos φ) ^ 4 := by
  let c : ℝ := Real.cos φ
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have ⟨hu_gt, hu_le, _, _, hv_sqrt, _, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  have hdelta_lt : quarticG1UHat φ - 3 * c < (11 / 10) * (1 - c) ^ 2 := by
    have hut := quarticG1UTilde_eq c
    nlinarith [quarticG1K_lt_eleven_tenths, sq_pos_of_ne_zero h1c.ne']
  have hw0_lt : chebQuarticNode < 9 / 50 := by
    rw [chebQuarticNode_def]; linarith [one_41_lt_sqrt_two]
  have hw0_pos := chebQuarticNode_pos
  have hden_pos :
      0 < √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) + 8 := by positivity
  have h1 : quarticG1VHat φ - (8 - 5 * c) =
      (chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) /
        (√(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) + 8) := by
    have hsq : √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) ^ 2 =
        64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2 := Real.sq_sqrt (by positivity)
    refine (eq_div_iff hden_pos.ne').mpr ?_
    calc (quarticG1VHat φ - (8 - 5 * c)) *
          (√(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) + 8)
        = (√(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) - 8) *
            (√(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) + 8) := by
          rw [hv_sqrt]; ring
      _ = √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) ^ 2 - 64 := by ring
      _ = chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2 := by linarith
  have hden_ge :
      (16 : ℝ) ≤ √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) + 8 := by
    have h8 : (8 : ℝ) ≤ √(64 + chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt
        (by linarith [sq_nonneg (chebQuarticNode * (quarticG1UHat φ - 3 * c))])
    linarith
  have hw2_lt : chebQuarticNode ^ 2 < 81 / 2500 := by nlinarith
  have hu2_lt : (quarticG1UHat φ - 3 * c) ^ 2 < (121 / 100) * (1 - c) ^ 4 := by
    have hpos1 : 0 < quarticG1UHat φ - 3 * c := sub_pos.mpr hu_gt; nlinarith
  have hnum_lt :
      chebQuarticNode ^ 2 * (quarticG1UHat φ - 3 * c) ^ 2 < (16 / 300) * (1 - c) ^ 4 := by
    have h1c4 : 0 < (1 - c) ^ 4 := pow_pos h1c 4; nlinarith
  rw [h1, div_lt_iff₀ hden_pos]
  have h16 :=
    mul_le_mul_of_nonneg_right hden_ge (show 0 ≤ (1 / 300 : ℝ) * (1 - c) ^ 4 by positivity)
  linarith

/-- Exact Hausdorff distance coincidence for the optimal outer quartic $G^1$ approximant. -/
theorem arcHausdorffDist_quarticG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) =
      maxRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) := by
  have ⟨hu_gt, _, hv_gt, _, _, _, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  let c : ℝ := Real.cos φ; have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : Real.sin φ ^ 2 = 1 - c ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have hdiff_lt : quarticG1VHat φ - (8 - 5 * c) < (1 - c) ^ 4 := by
    linarith [vhat_sub_eight_sub_five_cos_lt hφ₀ hφ₁, pow_pos (sub_pos.mpr hc1) 4]
  have hvu_pos : 0 < quarticG1VHat φ - quarticG1UHat φ := by
    have h1 : quarticG1UHat φ - 3 * c < (11 / 10) * (1 - c) ^ 2 := by
      have ⟨_, hu_le⟩ := quarticG1UHat_spec hφ₀ hφ₁
      have hut := quarticG1UTilde_eq c
      nlinarith [quarticG1K_lt_eleven_tenths, sq_pos_of_ne_zero (sub_ne_zero.mpr hc1.ne')]
    have h1c : 0 < 1 - c := sub_pos.mpr hc1; nlinarith [sq_nonneg (1 - c)]
  have hcone_b1 : (quarticG1VHat φ - quarticG1UHat φ) * c ≤ 8 * (1 - c ^ 2) := by
    have h1 : quarticG1VHat φ - quarticG1UHat φ < (8 - 5 * c + (1 - c) ^ 4) - 3 * c := by linarith
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have h1c4 : (1 - c) ^ 4 ≤ 1 - c := by
      have h12 : (1 - c) ^ 2 ≤ 1 := by nlinarith
      have h13 : (1 - c) ^ 3 ≤ 1 := by nlinarith
      nlinarith
    have hle : (quarticG1VHat φ - quarticG1UHat φ) * c ≤ ((8 - 8 * c) + (1 - c)) * c := by nlinarith
    nlinarith
  have hg0 : IsG0ArcApprox φ
      (bezierCurve (quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ))) := by
    rw [← quarticG1Curve_def]
    exact (isG1ArcApprox_quarticG1Curve (quarticG1OuterXi_pos hφ₀ hφ₁)
      (quarticG1OuterEta φ)).isG0ArcApprox
  rw [quarticG1Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁
    hg0 (fun i ↦ ?_) ⟨(2 : Fin 5), by decide, by decide, ?_⟩
  · fin_cases i
    · change |quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 0 1| * Real.cos φ ≤
          quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 0 0 * Real.sin φ
      rw [quarticG1Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs_pos]
      linarith
    · change |quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 1 1| * Real.cos φ ≤
          quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 1 0 * Real.sin φ
      rw [quarticG1Control_one, planarPoint_zero, planarPoint_one]
      have hxi : quarticG1OuterXi φ =
          (quarticG1VHat φ - quarticG1UHat φ) / (8 * Real.sin φ) := by
        rw [quarticG1OuterXi_def, quarticG1XiOfUV_def]
      have hb0_eq : c + quarticG1OuterXi φ * Real.sin φ =
          (8 * c + (quarticG1VHat φ - quarticG1UHat φ)) / 8 := by
        rw [hxi]; field_simp [hs_pos.ne']
      have hb1_eq : (-Real.sin φ + quarticG1OuterXi φ * c) * Real.sin φ =
          ((quarticG1VHat φ - quarticG1UHat φ) * c - 8 * (1 - c ^ 2)) / 8 := by
        rw [hxi]; field_simp [hs_pos.ne']; rw [hs2]; ring
      rw [hb0_eq, ← mul_le_mul_iff_left₀ hs_pos]
      have h1 : |-Real.sin φ + quarticG1OuterXi φ * c| * c * Real.sin φ =
          |(-Real.sin φ + quarticG1OuterXi φ * c) * Real.sin φ| * c := by
        rw [abs_mul, abs_of_pos hs_pos]; ring
      rw [h1, hb1_eq, abs_of_nonpos (by linarith)]; nlinarith
    · change |quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 2 1| * Real.cos φ ≤
          quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 2 0 * Real.sin φ
      rw [quarticG1Control_two, planarPoint_zero, planarPoint_one, abs_zero, zero_mul]
      have heta : quarticG1OuterEta φ = (quarticG1UHat φ + quarticG1VHat φ) / 6 := by
        rw [quarticG1OuterEta_def, quarticG1EtaOfUV_def]
      rw [heta]; exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) hs_pos.le
    · change |quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 3 1| * Real.cos φ ≤
          quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 3 0 * Real.sin φ
      rw [quarticG1Control_three, planarPoint_zero, planarPoint_one]
      have hxi : quarticG1OuterXi φ =
          (quarticG1VHat φ - quarticG1UHat φ) / (8 * Real.sin φ) := by
        rw [quarticG1OuterXi_def, quarticG1XiOfUV_def]
      have hb0_eq : c + quarticG1OuterXi φ * Real.sin φ =
          (8 * c + (quarticG1VHat φ - quarticG1UHat φ)) / 8 := by
        rw [hxi]; field_simp [hs_pos.ne']
      have hb1_eq : (Real.sin φ - quarticG1OuterXi φ * c) * Real.sin φ =
          (8 * (1 - c ^ 2) - (quarticG1VHat φ - quarticG1UHat φ) * c) / 8 := by
        rw [hxi]; field_simp [hs_pos.ne']; rw [hs2]; ring
      rw [hb0_eq, ← mul_le_mul_iff_left₀ hs_pos]
      have h1 : |Real.sin φ - quarticG1OuterXi φ * c| * c * Real.sin φ =
          |(Real.sin φ - quarticG1OuterXi φ * c) * Real.sin φ| * c := by
        rw [abs_mul, abs_of_pos hs_pos]; ring
      rw [h1, hb1_eq, abs_of_nonneg (by linarith)]; nlinarith
    · change |quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 4 1| * Real.cos φ ≤
          quarticG1Control φ (quarticG1OuterXi φ) (quarticG1OuterEta φ) 4 0 * Real.sin φ
      rw [quarticG1Control_four, planarPoint_zero, planarPoint_one, abs_of_pos hs_pos]; linarith
  · rw [quarticG1Control_two, planarPoint_zero]
    have heta : quarticG1OuterEta φ = (quarticG1UHat φ + quarticG1VHat φ) / 6 := by
      rw [quarticG1OuterEta_def, quarticG1EtaOfUV_def]
    rw [heta]; linarith

end QuarticG1Existence

end Papers.arxiv_2401_09129
