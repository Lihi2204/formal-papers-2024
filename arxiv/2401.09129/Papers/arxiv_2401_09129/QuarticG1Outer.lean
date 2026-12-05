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

public import Papers.arxiv_2401_09129.QuarticG1OuterExistence

/-!
# Optimal Outer Quartic $G^1$ Circular Arc Approximants

This module completes the formalization of Section 7.0 and Section 7.2 of
Ada Šadl Praprotnik, Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular
arc* (`arXiv:2401.09129v1`) on top of `Papers.arxiv_2401_09129.QuarticG1Family` and
`Papers.arxiv_2401_09129.QuarticG1OuterExistence`:

1. **Curvature-comparison negativity lemma**: negativity of
   $\psi_{uv}(\sqrt{2} - 1, u, v)$ whenever $8 - 5\cos\varphi \le v \le v^\land$, $u \le u^\land$,
   and $\psi_{uv}''(1, u, v) < \psi_{uv}''(1, u^\land, v^\land)$.
2. **Global unique optimality (Theorem 7)**: strict global optimality of
   `Papers.arxiv_2401_09129.quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)` across
   all $0 < \varphi \le \pi / 2$ with respect to `Papers.arxiv_2401_09129.maxSimplifiedError`,
   `Papers.arxiv_2401_09129.maxRadialError`, and `Papers.arxiv_2401_09129.arcHausdorffDist` —
   both in $(u, v) \in \mathcal{D}$ for $0 < \varphi < \pi / 2$, in $(\xi, \eta)$ with $\xi > 0$,
   and at the curve level over all abscissa-symmetric degree-at-most-$4$ $G^1$ outer approximants.

## Main declarations

- `Papers.arxiv_2401_09129.quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt`
- `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_simplified_uv_domainD`
- `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_simplified`
- `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_radial`
- `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_hausdorff`
- `Papers.arxiv_2401_09129.quarticG1Outer_unique_optimal_curve`

## Source correspondence

- Lemma `\label{lem:quarticG1}` (lines 819–859) and main optimality theorem (lines 865–869) of
  Section 7.2, re-exporting all Section 7.0 & Section 7.2 definitions and
  Lemma 5 from `Papers.arxiv_2401_09129.QuarticG1Family` and
  `Papers.arxiv_2401_09129.QuarticG1OuterExistence`.

## Formalization Notes

- At $\varphi = \pi / 2$, the open interval $(3\cos\varphi, \tilde{u})$ has no root of $p_1$
  (`Papers.arxiv_2401_09129.not_exists_sol_system_quartic1_uv_domainD_pi_div_two`); replacing it
  with $(3\cos\varphi, \tilde{u}]$ restores uniform existence, uniqueness, and global optimality
  across all $0 < \varphi \le \pi / 2$
  (`Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.quarticG1Outer_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.quarticG1Outer_unique_optimal_curve`).
- In `\label{lem:quarticG1}` (lines 819–823), the ambient domain lower bound
  $8 - 5\cos\varphi \le v$ from line 780 is made explicit in
  `Papers.arxiv_2401_09129.quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt`.
-/

public section

open Set

namespace Papers.arxiv_2401_09129

section QuarticG1Optimality

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

private noncomputable def quarticG1Q (c u v : ℝ) : ℝ :=
  (1 - c ^ 2) * (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 +
    ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
      (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) * chebQuarticNode +
    (1 - c ^ 2) * ((v + 5 * c) ^ 2 - 64)

private lemma quarticG1PsiUV_sqrt_two_sub_one_eq_Q {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    quarticG1PsiUV φ u v (√2 - 1) =
      ((1 - chebQuarticNode) ^ 2 / (64 * (1 - Real.cos φ ^ 2))) *
        quarticG1Q (Real.cos φ) u v := by
  have hc2 : 1 - Real.cos φ ^ 2 ≠ 0 := (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [quarticG1PsiUV_def, simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    quarticG1CoeffA2_ofUV hφ₀ hφ₁, quarticG1CoeffA1_ofUV hφ₀ hφ₁, quarticG1CoeffA0_ofUV hφ₀ hφ₁,
    chebQuarticNode_eq_sq.symm, evalQuadAt_def, quarticG1Q]
  field_simp [hc2]; ring

private lemma quarticG1Q_taylor (c uh vh du dv : ℝ) :
    quarticG1Q c (uh - du) (vh - dv) - quarticG1Q c uh vh =
      -(2 * (1 - c ^ 2) * (uh - 3 * c) * chebQuarticNode ^ 2 +
          chebQuarticNode * (2 * c ^ 2 * uh - 2 * vh + 14 * c * (1 - c ^ 2))) * du -
        (chebQuarticNode * (2 * c ^ 2 * vh - 2 * uh - 2 * c * (1 - c ^ 2)) +
          2 * (1 - c ^ 2) * (vh + 5 * c)) * dv +
        ((1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 +
          c ^ 2 * chebQuarticNode * (du - dv) ^ 2) := by dsimp [quarticG1Q]; ring

private lemma deriv_two_quarticG1PsiUV_taylor {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (uh vh du dv : ℝ) :
    8 * (1 - Real.cos φ ^ 2) *
        (deriv (deriv (quarticG1PsiUV φ (uh - du) (vh - dv))) 1 -
          deriv (deriv (quarticG1PsiUV φ uh vh)) 1) =
      (dv - du) ^ 2 +
        2 * ((vh - uh) - 4 * Real.cos φ * (1 - Real.cos φ ^ 2)) * du -
        2 * ((vh - uh) + 4 * Real.cos φ * (1 - Real.cos φ ^ 2)) * dv := by
  have hc2 : 1 - Real.cos φ ^ 2 ≠ 0 := (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [deriv_two_quarticG1PsiUV_one hφ₀ hφ₁, deriv_two_quarticG1PsiUV_one hφ₀ hφ₁]
  field_simp [hc2]; ring

private lemma chebQuarticNode_lt_nine_fiftieths : chebQuarticNode < 9 / 50 := by
  rw [chebQuarticNode_def]; linarith [one_41_lt_sqrt_two]

private lemma lemma6_hessian_bound {c du dv : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hdu_nn : 0 ≤ du) (hdv_pos : 0 < dv) (hdv_lt : dv < (1 / 300) * (1 - c) ^ 4)
    (hdu_bound : (1 - c) * du < (3 / 2) * (1 + c) * dv) :
    (1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 + c ^ 2 * chebQuarticNode * (du - dv) ^ 2 ≤
      (1 / 2) * (1 - c ^ 2) * dv := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hw0_pos := chebQuarticNode_pos
  have hw0_lt := chebQuarticNode_lt_nine_fiftieths
  have hdu_dv_sum : (1 - c) * (du + dv) < 4 * dv := by
    have h1 : (1 - c) * dv ≤ 1 * dv := mul_le_mul_of_nonneg_right (by linarith) hdv_pos.le
    nlinarith
  have hsq_du_dv : (1 - c) ^ 2 * (du + dv) ^ 2 ≤ 16 * dv ^ 2 := by
    have hnn : 0 ≤ (1 - c) * (du + dv) := mul_nonneg h1c.le (add_nonneg hdu_nn hdv_pos.le)
    linarith [pow_le_pow_left₀ hnn hdu_dv_sum.le 2]
  have htermA : (chebQuarticNode * du - dv) ^ 2 ≤ (du + dv) ^ 2 := by
    have hw1 : chebQuarticNode ≤ 1 := chebQuarticNode_lt_one.le
    have h_abs : |chebQuarticNode * du - dv| ≤ du + dv :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    rwa [sq_abs] at h2
  have htermB : (du - dv) ^ 2 ≤ (du + dv) ^ 2 := by nlinarith [mul_nonneg hdu_nn hdv_pos.le]
  have hdivA : (chebQuarticNode * du - dv) ^ 2 ≤ 16 * (dv / (1 - c)) ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos h1c 2)]
    calc (chebQuarticNode * du - dv) ^ 2 * (1 - c) ^ 2
        = (1 - c) ^ 2 * (chebQuarticNode * du - dv) ^ 2 := by ring
      _ ≤ (1 - c) ^ 2 * (du + dv) ^ 2 := mul_le_mul_of_nonneg_left htermA (pow_nonneg h1c.le 2)
      _ ≤ 16 * dv ^ 2 := hsq_du_dv
  have hdivB : (du - dv) ^ 2 ≤ 16 * (dv / (1 - c)) ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos h1c 2)]
    calc (du - dv) ^ 2 * (1 - c) ^ 2
        = (1 - c) ^ 2 * (du - dv) ^ 2 := by ring
      _ ≤ (1 - c) ^ 2 * (du + dv) ^ 2 := mul_le_mul_of_nonneg_left htermB (pow_nonneg h1c.le 2)
      _ ≤ 16 * dv ^ 2 := hsq_du_dv
  have hdv_div_bound : dv / (1 - c) < (1 / 300) * (1 - c) ^ 2 := by
    rw [div_lt_iff₀ h1c]
    have h14 : (1 - c) ^ 4 ≤ (1 - c) ^ 3 := by
      have h13 : 0 ≤ (1 - c) ^ 3 := pow_nonneg h1c.le 3; nlinarith
    nlinarith
  have hdv_sq_bound : (dv / (1 - c)) ^ 2 ≤ (1 / 300) * (1 - c) * dv := by
    have h1 : (dv / (1 - c)) ^ 2 ≤ (dv / (1 - c)) * ((1 / 300) * (1 - c) ^ 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hdv_div_bound.le (div_nonneg hdv_pos.le h1c.le)
    have h2 : (dv / (1 - c)) * ((1 / 300) * (1 - c) ^ 2) =
        (1 / 300) * (1 - c) * ((dv / (1 - c)) * (1 - c)) := by ring
    rw [h2, div_mul_cancel₀ dv h1c.ne'] at h1
    exact h1
  have hdv_sq_bound1 : (dv / (1 - c)) ^ 2 ≤ (1 / 300) * dv := by nlinarith
  have hterm1_le : (1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 ≤
      (16 / 300) * (1 - c ^ 2) * dv := by
    have h1 : (1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 ≤
        (1 - c ^ 2) * (16 * ((1 / 300) * dv)) :=
      mul_le_mul_of_nonneg_left
        (hdivA.trans (mul_le_mul_of_nonneg_left hdv_sq_bound1 (by norm_num)))
        hc2_pos.le
    linarith
  have hterm2_le : c ^ 2 * chebQuarticNode * (du - dv) ^ 2 ≤ (1 / 10) * (1 - c ^ 2) * dv := by
    have h1 : c ^ 2 * chebQuarticNode * (du - dv) ^ 2 ≤ chebQuarticNode * (du - dv) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw0_pos.le (by nlinarith)) (sq_nonneg _)
    have h2 : chebQuarticNode * (du - dv) ^ 2 ≤ (9 / 50) * (16 * ((1 / 300) * (1 - c) * dv)) :=
      (mul_le_mul_of_nonneg_left (hdivB.trans (mul_le_mul_of_nonneg_left hdv_sq_bound
        (by norm_num))) hw0_pos.le).trans (mul_le_mul_of_nonneg_right hw0_lt.le (by positivity))
    have h6 : 1 - c ≤ 1 - c ^ 2 := by nlinarith
    have h7 : (9 / 50 : ℝ) * (16 * ((1 / 300) * (1 - c) * dv)) ≤ (1 / 10) * (1 - c) * dv := by
      linarith [mul_nonneg h1c.le hdv_pos.le]
    have h8 : (1 / 10 : ℝ) * (1 - c) * dv ≤ (1 / 10) * (1 - c ^ 2) * dv := by nlinarith [hdv_pos]
    linarith
  have hsum : (16 / 300 : ℝ) * (1 - c ^ 2) * dv + (1 / 10) * (1 - c ^ 2) * dv ≤
      (1 / 2) * (1 - c ^ 2) * dv := by
    have hnn : 0 ≤ (1 - c ^ 2) * dv := mul_nonneg hc2_pos.le hdv_pos.le
    linarith
  linarith

private lemma lemma6_Qu_bound {c delta eps uh vh : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hdelta_pos : 0 < delta) (hdelta_eq : delta = uh - 3 * c)
    (heps_eq : eps = vh - (8 - 5 * c)) (heps_le : eps < (1 / 300) * (1 - c) ^ 4) :
    -(2 * (1 - c ^ 2) * delta * chebQuarticNode ^ 2 +
      chebQuarticNode * (2 * c ^ 2 * uh - 2 * vh + 14 * c * (1 - c ^ 2))) ≤
      (9 / 2) * (1 - c) ^ 2 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hw0_pos := chebQuarticNode_pos
  have hw0_lt := chebQuarticNode_lt_nine_fiftieths
  have hid : -(2 * (1 - c ^ 2) * delta * chebQuarticNode ^ 2 +
      chebQuarticNode * (2 * c ^ 2 * uh - 2 * vh + 14 * c * (1 - c ^ 2))) =
      chebQuarticNode * (2 * (vh - c ^ 2 * uh) - 14 * c * (1 - c ^ 2)) -
        2 * (1 - c ^ 2) * delta * chebQuarticNode ^ 2 := by ring
  have hv_uh_eq : 2 * (vh - c ^ 2 * uh) - 14 * c * (1 - c ^ 2) =
      8 * (1 - c) ^ 2 * (2 + c) + 2 * eps - 2 * c ^ 2 * delta := by
    rw [hdelta_eq, heps_eq]; ring
  have h1 : 2 * (vh - c ^ 2 * uh) - 14 * c * (1 - c ^ 2) ≤ 25 * (1 - c) ^ 2 := by
    rw [hv_uh_eq]
    have h14 : (1 - c) ^ 4 ≤ (1 - c) ^ 2 := by
      have h12 : (1 - c) ^ 2 ≤ 1 := pow_le_one₀ h1c.le (by linarith)
      calc (1 - c) ^ 4 = (1 - c) ^ 2 * (1 - c) ^ 2 := by ring
        _ ≤ 1 * (1 - c) ^ 2 := mul_le_mul_of_nonneg_right h12 (pow_nonneg h1c.le 2)
        _ = (1 - c) ^ 2 := one_mul _
    have h8 : 8 * (1 - c) ^ 2 * (2 + c) ≤ 24 * (1 - c) ^ 2 := by
      have h2c : 2 + c ≤ 3 := by linarith
      calc 8 * (1 - c) ^ 2 * (2 + c) ≤ 8 * (1 - c) ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left h2c (by positivity)
        _ = 24 * (1 - c) ^ 2 := by ring
    have h2eps : 2 * eps ≤ (1 - c) ^ 2 := by
      have h300 : 2 * ((1 / 300 : ℝ) * (1 - c) ^ 4) ≤ (1 - c) ^ 2 := by
        have hnn : 0 ≤ (1 - c) ^ 2 := pow_nonneg h1c.le 2
        linarith
      linarith
    have hc2d : 0 ≤ 2 * c ^ 2 * delta := by positivity
    linarith
  have hnn1 : 0 ≤ 2 * (1 - c ^ 2) * delta * chebQuarticNode ^ 2 := by
    have hc2_nn : 0 ≤ 1 - c ^ 2 := by nlinarith
    positivity
  have hle1 : chebQuarticNode * (2 * (vh - c ^ 2 * uh) - 14 * c * (1 - c ^ 2)) ≤
      (9 / 50) * (25 * (1 - c) ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left h1 hw0_pos.le)
      (mul_le_mul_of_nonneg_right hw0_lt.le (by positivity))
  rw [hid]; linarith

private lemma lemma6_Qv_bound {c delta eps uh vh : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hdelta_lt : delta < (11 / 10) * (1 - c) ^ 2) (hdelta_eq : delta = uh - 3 * c)
    (heps_pos : 0 < eps) (heps_eq : eps = vh - (8 - 5 * c)) :
    12 * (1 - c ^ 2) ≤
      chebQuarticNode * (2 * c ^ 2 * vh - 2 * uh - 2 * c * (1 - c ^ 2)) +
        2 * (1 - c ^ 2) * (vh + 5 * c) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc2_nn : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hw0_pos := chebQuarticNode_pos
  have hw0_lt := chebQuarticNode_lt_nine_fiftieths
  have hterm1 : 16 * (1 - c ^ 2) ≤ 2 * (1 - c ^ 2) * (vh + 5 * c) := by
    have h8 : 8 ≤ vh + 5 * c := by rw [heps_eq] at heps_pos; linarith
    calc 16 * (1 - c ^ 2) = 2 * (1 - c ^ 2) * 8 := by ring
      _ ≤ 2 * (1 - c ^ 2) * (vh + 5 * c) := mul_le_mul_of_nonneg_left h8 (by positivity)
  have hid2 : 2 * c ^ 2 * vh - 2 * uh - 2 * c * (1 - c ^ 2) =
      -8 * c * (1 - c) ^ 2 + 2 * c ^ 2 * eps - 2 * delta := by
    rw [hdelta_eq, heps_eq]; ring
  have hneg2 : -(16 / 5 : ℝ) * (1 - c ^ 2) ≤
      chebQuarticNode * (2 * c ^ 2 * vh - 2 * uh - 2 * c * (1 - c ^ 2)) := by
    rw [hid2]
    have h8c : -8 * (1 - c) ^ 2 ≤ -8 * c * (1 - c) ^ 2 := by
      have hc_le1 : 8 * c * (1 - c) ^ 2 ≤ 8 * 1 * (1 - c) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1c.le 2)
      linarith
    have h2d : -(11 / 5 : ℝ) * (1 - c) ^ 2 ≤ -2 * delta := by linarith
    have heps0 : 0 ≤ 2 * c ^ 2 * eps := by positivity
    have h1 : -(11 : ℝ) * (1 - c) ^ 2 ≤ -8 * c * (1 - c) ^ 2 + 2 * c ^ 2 * eps - 2 * delta := by
      have h102 : -(11 : ℝ) * (1 - c) ^ 2 ≤ -8 * (1 - c) ^ 2 + 0 + -(11 / 5 : ℝ) * (1 - c) ^ 2 := by
        have hp : 0 ≤ (1 - c) ^ 2 := pow_nonneg h1c.le 2
        calc -(11 : ℝ) * (1 - c) ^ 2 ≤ -(51 / 5 : ℝ) * (1 - c) ^ 2 := by linarith
          _ = -8 * (1 - c) ^ 2 + 0 + -(11 / 5 : ℝ) * (1 - c) ^ 2 := by ring
      exact h102.trans (add_le_add (add_le_add h8c heps0) h2d |>.trans_eq (by ring))
    have h2 : (1 - c) ^ 2 ≤ 1 - c ^ 2 := by
      have hid3 : (1 - c ^ 2) - (1 - c) ^ 2 = 2 * c * (1 - c) := by ring
      have hnn3 : 0 ≤ 2 * c * (1 - c) := mul_nonneg (by positivity) h1c.le
      linarith
    have h3 : -(11 : ℝ) * (1 - c ^ 2) ≤ -8 * c * (1 - c) ^ 2 + 2 * c ^ 2 * eps - 2 * delta := by
      have h3' : -(11 : ℝ) * (1 - c ^ 2) ≤ -(11 : ℝ) * (1 - c) ^ 2 := by linarith
      exact h3'.trans h1
    have h11_nn : 0 ≤ 11 * (1 - c ^ 2) := by positivity
    have h5 : -(9 / 50 : ℝ) * (11 * (1 - c ^ 2)) ≤ -(chebQuarticNode * (11 * (1 - c ^ 2))) := by
      have hmul := mul_le_mul_of_nonneg_right hw0_lt.le h11_nn
      linarith
    have h6 : -(chebQuarticNode * (11 * (1 - c ^ 2))) ≤
        chebQuarticNode * (-8 * c * (1 - c) ^ 2 + 2 * c ^ 2 * eps - 2 * delta) := by
      calc -(chebQuarticNode * (11 * (1 - c ^ 2)))
          = chebQuarticNode * (-(11 : ℝ) * (1 - c ^ 2)) := by ring
        _ ≤ chebQuarticNode * (-8 * c * (1 - c) ^ 2 + 2 * c ^ 2 * eps - 2 * delta) :=
            mul_le_mul_of_nonneg_left h3 hw0_pos.le
    linarith
  have h12 : 12 * (1 - c ^ 2) ≤ -(16 / 5 : ℝ) * (1 - c ^ 2) + 16 * (1 - c ^ 2) := by
    have h64 : -(16 / 5 : ℝ) * (1 - c ^ 2) + 16 * (1 - c ^ 2) = (64 / 5) * (1 - c ^ 2) := by ring
    rw [h64]; linarith
  exact h12.trans (add_le_add hneg2 hterm1)

/-- For $0 < \varphi \le \pi / 2$, if $8 - 5\cos\varphi \le v \le v^\land$, $u \le u^\land$, and
$\psi_{uv}''(1, u, v) < \psi_{uv}''(1, u^\land, v^\land)$, then
$\psi_{uv}(\sqrt{2} - 1, u, v) < 0$. -/
theorem quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hv_ge : 8 - 5 * Real.cos φ ≤ v) (hv_le : v ≤ quarticG1VHat φ)
    (hu_le : u ≤ quarticG1UHat φ)
    (hdd : deriv (deriv (quarticG1PsiUV φ u v)) 1 <
      deriv (deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ))) 1) :
    quarticG1PsiUV φ u v (√2 - 1) < 0 := by
  let c : ℝ := Real.cos φ; let uh : ℝ := quarticG1UHat φ; let vh : ℝ := quarticG1VHat φ
  let du : ℝ := uh - u; let dv : ℝ := vh - v
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have ⟨hu_gt, hu_le_ut, hv_gt, _, _, hpsi_hat, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  have hdu_nn : 0 ≤ du := sub_nonneg.mpr hu_le; have hdv_nn : 0 ≤ dv := sub_nonneg.mpr hv_le
  let delta : ℝ := uh - 3 * c; let eps : ℝ := vh - (8 - 5 * c)
  have hdelta_pos : 0 < delta := sub_pos.mpr hu_gt
  have hdelta_lt : delta < (11 / 10) * (1 - c) ^ 2 := by
    have hut := quarticG1UTilde_eq c
    dsimp [delta]; nlinarith [quarticG1K_lt_eleven_tenths, sq_pos_of_ne_zero h1c.ne']
  have heps_pos : 0 < eps := sub_pos.mpr hv_gt
  have heps_le : eps < (1 / 300) * (1 - c) ^ 4 := vhat_sub_eight_sub_five_cos_lt hφ₀ hφ₁
  have hdv_le_eps : dv ≤ eps := by dsimp [dv, eps]; linarith
  have hQ_hat : quarticG1Q c uh vh = 0 := by
    have hfac_ne : ((1 - chebQuarticNode) ^ 2 / (64 * (1 - c ^ 2))) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr chebQuarticNode_lt_one.ne')) (by positivity)
    have hpsi := hpsi_hat; rw [quarticG1PsiUV_sqrt_two_sub_one_eq_Q hφ₀ hφ₁] at hpsi
    exact (mul_eq_zero.mp hpsi).resolve_left hfac_ne
  let Fu : ℝ := (vh - uh) - 4 * c * (1 - c ^ 2); let Fv : ℝ := (vh - uh) + 4 * c * (1 - c ^ 2)
  have hFu_gt : 6 * (1 - c) ^ 2 < Fu := by
    have hFu_eq : Fu = 4 * (2 + c) * (1 - c) ^ 2 - delta + eps := by dsimp [Fu, delta, eps]; ring
    rw [hFu_eq]; have h1c2 : 0 < (1 - c) ^ 2 := pow_pos h1c 2; nlinarith
  have hFv_lt : Fv < 9 * (1 - c ^ 2) := by
    have hFv_eq : Fv = 8 * (1 - c ^ 2) - 4 * c * (1 - c) ^ 2 - delta + eps := by
      dsimp [Fv, delta, eps]; ring
    rw [hFv_eq]
    have h1c4 : (1 - c) ^ 4 ≤ 1 - c ^ 2 := by
      have h13 : (1 - c) ^ 3 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [pow_nonneg h1c.le 2]
  have hdd_neg : 2 * Fu * du < 2 * Fv * dv := by
    have h_eq : uh - du = u := by dsimp [du]; ring
    have h_eq' : vh - dv = v := by dsimp [dv]; ring
    have htay := deriv_two_quarticG1PsiUV_taylor hφ₀ hφ₁ uh vh du dv
    rw [h_eq, h_eq'] at htay
    have hlhs : 8 * (1 - c ^ 2) * (deriv (deriv (quarticG1PsiUV φ u v)) 1 -
        deriv (deriv (quarticG1PsiUV φ uh vh)) 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hdd)
    have hsq_nn : 0 ≤ (dv - du) ^ 2 := sq_nonneg _
    change 2 * ((vh - uh) - 4 * c * (1 - c ^ 2)) * du <
        2 * ((vh - uh) + 4 * c * (1 - c ^ 2)) * dv
    linarith
  have hdv_pos : 0 < dv := by
    rcases eq_or_lt_of_le hdv_nn with hdv0 | hdv_pos
    · rw [← hdv0, mul_zero] at hdd_neg
      have hFu_pos : 0 < Fu := lt_trans (by positivity) hFu_gt
      nlinarith [mul_nonneg hFu_pos.le hdu_nn]
    · exact hdv_pos
  have hdu_bound : (1 - c) * du < (3 / 2) * (1 + c) * dv := by
    have h1 : 6 * (1 - c) ^ 2 * du ≤ Fu * du := mul_le_mul_of_nonneg_right hFu_gt.le hdu_nn
    have h2 : Fv * dv < 9 * (1 - c ^ 2) * dv := mul_lt_mul_of_pos_right hFv_lt hdv_pos
    have h3 : 6 * (1 - c) * ((1 - c) * du) < 6 * (1 - c) * ((3 / 2) * (1 + c) * dv) := by
      have hL : 6 * (1 - c) * ((1 - c) * du) = 6 * (1 - c) ^ 2 * du := by ring
      have hR : 6 * (1 - c) * ((3 / 2) * (1 + c) * dv) = 9 * (1 - c ^ 2) * dv := by ring
      rw [hL, hR]; linarith
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hQu_bound := lemma6_Qu_bound hc0 hc1 hdelta_pos rfl rfl heps_le
  have hQv_bound := lemma6_Qv_bound hc0 hc1 hdelta_lt rfl heps_pos rfl
  have hH_bound := lemma6_hessian_bound hc0 hc1 hdu_nn hdv_pos
    (lt_of_le_of_lt hdv_le_eps heps_le) hdu_bound
  let Qu : ℝ := 2 * (1 - c ^ 2) * delta * chebQuarticNode ^ 2 +
    chebQuarticNode * (2 * c ^ 2 * uh - 2 * vh + 14 * c * (1 - c ^ 2))
  let Qv : ℝ := chebQuarticNode * (2 * c ^ 2 * vh - 2 * uh - 2 * c * (1 - c ^ 2)) +
    2 * (1 - c ^ 2) * (vh + 5 * c)
  have hlin_comb : -Qu * du - Qv * dv +
      ((1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 +
        c ^ 2 * chebQuarticNode * (du - dv) ^ 2) < 0 := by
    have hQu_prod := mul_le_mul_of_nonneg_right hQu_bound hdu_nn
    have hdu_1c : (9 / 2) * (1 - c) ^ 2 * du < (27 / 4) * (1 - c ^ 2) * dv := by
      have h1 := mul_lt_mul_of_pos_left hdu_bound (by positivity : 0 < (9 / 2 : ℝ) * (1 - c))
      have hL : (9 / 2) * (1 - c) * ((1 - c) * du) = (9 / 2) * (1 - c) ^ 2 * du := by ring
      have hR : (9 / 2) * (1 - c) * ((3 / 2) * (1 + c) * dv) =
          (27 / 4) * (1 - c ^ 2) * dv := by ring
      rwa [hL, hR] at h1
    have hQv_prod := mul_le_mul_of_nonneg_right hQv_bound hdv_pos.le
    have hpos : 0 < (1 - c ^ 2) * dv := mul_pos hc2_pos hdv_pos
    linarith
  have hQ_neg : quarticG1Q c u v < 0 := by
    have htay := quarticG1Q_taylor c uh vh du dv
    have h_eq : uh - du = u := by dsimp [du]; ring
    have h_eq' : vh - dv = v := by dsimp [dv]; ring
    rw [h_eq, h_eq', hQ_hat, sub_zero] at htay
    change quarticG1Q c u v = -Qu * du - Qv * dv +
      ((1 - c ^ 2) * (chebQuarticNode * du - dv) ^ 2 +
        c ^ 2 * chebQuarticNode * (du - dv) ^ 2) at htay
    linarith
  rw [quarticG1PsiUV_sqrt_two_sub_one_eq_Q hφ₀ hφ₁]
  exact mul_neg_of_pos_of_neg (div_pos (pow_pos (sub_pos.mpr chebQuarticNode_lt_one) 2)
    (by positivity)) hQ_neg

private lemma quarticG1PsiUV_diff_eq_evalQuadAt {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v t : ℝ) :
    quarticG1PsiUV φ u v t - quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) t =
      (1 - t ^ 2) ^ 2 *
        evalQuadAt
          (quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA2 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ))
          (quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA1 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ))
          (quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA0 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ))
          (t ^ 2) := by
  rw [quarticG1PsiUV_def, quarticG1PsiUV_def, quarticG1OuterXi_def, quarticG1OuterEta_def,
    simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]
  ring

private lemma quarticG1UV_eq_of_coeffs_eq {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hv_ge : 8 - 5 * Real.cos φ ≤ v)
    (hA2 : quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      quarticG1CoeffA2 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ))
    (hA1 : quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      quarticG1CoeffA1 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ))
    (hA0 : quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      quarticG1CoeffA0 (Real.cos φ) (quarticG1OuterXi φ) (quarticG1OuterEta φ)) :
    u = quarticG1UHat φ ∧ v = quarticG1VHat φ := by
  let c : ℝ := Real.cos φ
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have ⟨_, _, hv_gt, _, _, _, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  rw [quarticG1OuterXi_def, quarticG1OuterEta_def, quarticG1CoeffA2_ofUV hφ₀ hφ₁,
    quarticG1CoeffA2_ofUV hφ₀ hφ₁] at hA2
  rw [quarticG1OuterXi_def, quarticG1OuterEta_def, quarticG1CoeffA0_ofUV hφ₀ hφ₁,
    quarticG1CoeffA0_ofUV hφ₀ hφ₁] at hA0
  rw [quarticG1OuterXi_def, quarticG1OuterEta_def, quarticG1CoeffA1_ofUV hφ₀ hφ₁,
    quarticG1CoeffA1_ofUV hφ₀ hφ₁] at hA1
  have hv_sq : (v + 5 * c) ^ 2 = (quarticG1VHat φ + 5 * c) ^ 2 := by linarith
  have hv_eq : v = quarticG1VHat φ := by
    have h := (sq_eq_sq₀ (by linarith : 0 ≤ v + 5 * c)
      (by linarith : 0 ≤ quarticG1VHat φ + 5 * c)).mp hv_sq
    linarith
  have hu_sq : (u - 3 * c) ^ 2 = (quarticG1UHat φ - 3 * c) ^ 2 := by linarith
  have hu_eq : u = quarticG1UHat φ := by
    by_contra hne
    have hsum_6c : u + quarticG1UHat φ = 6 * c := by
      have hfac : (u - quarticG1UHat φ) * (u + quarticG1UHat φ - 6 * c) = 0 := by
        linear_combination hu_sq
      linarith [(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)]
    have hA1_num :
        ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
          (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) -
        ((c ^ 2 + 1) * (quarticG1VHat φ - quarticG1UHat φ) ^ 2 / 2 -
          8 * c * (1 - c ^ 2) * (quarticG1VHat φ - quarticG1UHat φ) +
          (1 - c ^ 2) * (-(quarticG1UHat φ + quarticG1VHat φ) ^ 2 / 2 +
            6 * c * (quarticG1UHat φ + quarticG1VHat φ) - 34 * c ^ 2 + 16)) = 0 := by
      have hm := congrArg (· * (64 * (1 - c ^ 2))) hA1
      have hmul_div : ∀ x : ℝ, x / (64 * (1 - c ^ 2)) * (64 * (1 - c ^ 2)) = x := fun x ↦
        div_mul_cancel₀ x (by positivity)
      rw [hmul_div, hmul_div] at hm; linarith
    rw [hv_eq] at hA1_num
    have hfac : (u - quarticG1UHat φ) *
        (c ^ 2 * (u + quarticG1UHat φ) - 2 * quarticG1VHat φ + 14 * c * (1 - c ^ 2)) = 0 := by
      linear_combination hA1_num
    have hbr_zero := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    rw [hsum_6c] at hbr_zero
    have h2 : c ^ 2 * (6 * c) - 2 * (8 - 5 * c) + 14 * c * (1 - c ^ 2) =
        -8 * (1 - c) ^ 2 * (c + 2) := by ring
    have hneg : -8 * (1 - c) ^ 2 * (c + 2) < 0 := by
      have h1c : 0 < 1 - c := sub_pos.mpr hc1
      nlinarith [sq_pos_of_ne_zero h1c.ne']
    linarith
  exact ⟨hu_eq, hv_eq⟩

private lemma maxSimplifiedError_le_hat_imp_uv_eq {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (huv : u < v)
    (hout : IsOuterApprox (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)))
    (hle : maxSimplifiedError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) ≤
      maxSimplifiedError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ))) :
    u = quarticG1UHat φ ∧ v = quarticG1VHat φ := by
  let c : ℝ := Real.cos φ; have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have ⟨hu_gt, _, _, _, _, _, _⟩ := quarticG1VHat_spec hφ₀ hφ₁
  let p := quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)
  have hp_cont : ContinuousOn p (Set.Icc (-1 : ℝ) 1) :=
    (continuous_quarticG1Curve _ _ _).continuousOn
  have hM : maxSimplifiedError p ≤
      ((quarticG1UHat φ - 3 * c) ^ 2 / 64) * chebQuarticNode ^ 2 := by
    rwa [← maxSimplifiedError_quarticG1Outer hφ₀ hφ₁]
  let c₂ := quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA2 c (quarticG1OuterXi φ) (quarticG1OuterEta φ)
  let c₁ := quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA1 c (quarticG1OuterXi φ) (quarticG1OuterEta φ)
  let c₀ := quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA0 c (quarticG1OuterXi φ) (quarticG1OuterEta φ)
  have hdiff := quarticG1PsiUV_diff_eq_evalQuadAt hφ₀ hφ₁ u v
  have hc₀_le : evalQuadAt c₂ c₁ c₀ 0 ≤ 0 := by
    have hle0 := ((maxSimplifiedError_le_iff hp_cont _).mp hM) 0 ⟨by norm_num, by norm_num⟩
    have hpsi0 : quarticG1PsiUV φ u v 0 ≤
        ((quarticG1UHat φ - 3 * c) ^ 2 / 64) * chebQuarticNode ^ 2 := by
      rw [quarticG1PsiUV_def]
      exact (le_abs_self _).trans hle0
    have hhat0 : quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) 0 =
        ((quarticG1UHat φ - 3 * c) ^ 2 / 64) * chebQuarticNode ^ 2 := by
      rw [quarticG1PsiUV_hat_eq hφ₀ hφ₁, chebQuarticOuterProfile_zero]
    have hd := hdiff 0; rw [evalQuadAt_def]; norm_num at hd
    change quarticG1PsiUV φ u v 0 -
      quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) 0 = c₀ at hd
    linarith
  have hc1_ge : 0 ≤ evalQuadAt c₂ c₁ c₀ chebQuarticNode := by
    have hout_t : 0 ≤ quarticG1PsiUV φ u v (√2 - 1) := by
      rw [quarticG1PsiUV_def]
      exact (isOuterApprox_def p).mp hout (√2 - 1) sqrt_two_sub_one_mem_Icc
    have hhat_t : quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) (√2 - 1) = 0 := by
      rw [quarticG1PsiUV_hat_eq hφ₀ hφ₁, chebQuarticOuterProfile_sqrt_two_sub_one, mul_zero]
    have hd := hdiff (√2 - 1); rw [chebQuarticNode_eq_sq.symm] at hd
    have hfac_pos : 0 < (1 - chebQuarticNode) ^ 2 :=
      pow_pos (sub_pos.mpr chebQuarticNode_lt_one) 2
    nlinarith
  have hc2_le : evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0 := by
    let tp : ℝ := √(2 - √2)
    have htp_sq : tp ^ 2 = 2 - √2 := Real.sq_sqrt (by linarith [sqrt_two_lt_three_halves])
    have hle_p := ((maxSimplifiedError_le_iff hp_cont _).mp hM) tp sqrt_two_sub_sqrt_two_mem_Icc
    have hpsi_p : quarticG1PsiUV φ u v tp ≤
        ((quarticG1UHat φ - 3 * c) ^ 2 / 64) * chebQuarticNode ^ 2 := by
      rw [quarticG1PsiUV_def]
      exact (le_abs_self _).trans hle_p
    have hhat_p : quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) tp =
        ((quarticG1UHat φ - 3 * c) ^ 2 / 64) * chebQuarticNode ^ 2 := by
      rw [quarticG1PsiUV_hat_eq hφ₀ hφ₁]; dsimp [tp]; rw [chebQuarticOuterProfile_peak]
    have hd := hdiff tp; rw [htp_sq] at hd
    have hfac_pos : 0 < (1 - (2 - √2)) ^ 2 := by apply pow_pos; linarith [seven_fifths_lt_sqrt_two]
    nlinarith
  have hc₂_le := evalQuadAt_lead_nonpos_of_quartic_nodes hc₀_le hc1_ge hc2_le
  have h_one_le := evalQuadAt_one_nonpos_of_quartic_nodes hc₀_le hc1_ge hc2_le
  have hu_sq_le : (u - 3 * c) ^ 2 ≤ (quarticG1UHat φ - 3 * c) ^ 2 := by
    have hc2' : quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) ≤
        quarticG1CoeffA2 c (quarticG1OuterXi φ) (quarticG1OuterEta φ) := sub_nonpos.mp hc₂_le
    rw [quarticG1OuterXi_def, quarticG1OuterEta_def, quarticG1CoeffA2_ofUV hφ₀ hφ₁,
      quarticG1CoeffA2_ofUV hφ₀ hφ₁] at hc2'
    linarith
  have hv_abs := eight_le_abs_v_add_five_cos_of_isOuterApprox hφ₀ hφ₁ hout
  have hv_ge : 8 - 5 * c ≤ v := by
    rcases le_abs.mp hv_abs with hv_pos | hv_neg
    · linarith
    · exfalso
      have hu_lt' : u < -8 - 5 * c := lt_of_lt_of_le huv (by linarith)
      have hsq_gt : 64 * (1 + c) ^ 2 < (u - 3 * c) ^ 2 := by
        have h1 : 8 * (1 + c) < -(u - 3 * c) := by linarith
        nlinarith [show 0 < 8 * (1 + c) by linarith]
      have h1c : 0 < 1 - c := sub_pos.mpr hc1
      have hut_sq_le : (quarticG1UHat φ - 3 * c) ^ 2 < 2 * (1 - c) ^ 4 := by
        have hut := quarticG1UTilde_eq c
        have hsub : quarticG1UHat φ - 3 * c < (11 / 10) * (1 - c) ^ 2 := by
          have ⟨_, hu_le_ut⟩ := quarticG1UHat_spec hφ₀ hφ₁
          nlinarith [quarticG1K_lt_eleven_tenths, sq_pos_of_ne_zero h1c.ne']
        have hpos : 0 < quarticG1UHat φ - 3 * c := sub_pos.mpr hu_gt
        have hlt_sq := pow_lt_pow_left₀ hsub hpos.le (by decide : 2 ≠ 0)
        have h121 : ((11 / 10 : ℝ) * (1 - c) ^ 2) ^ 2 = (121 / 100) * (1 - c) ^ 4 := by ring
        linarith [pow_pos h1c 4]
      have h1c_le : 2 * (1 - c) ^ 4 ≤ 64 * (1 + c) ^ 2 := by
        have h11 : (1 - c) ^ 4 ≤ 1 := pow_le_one₀ h1c.le (by linarith)
        have h21 : 1 ≤ (1 + c) ^ 2 := by nlinarith
        linarith
      linarith
  have hv_le : v ≤ quarticG1VHat φ := by
    have hc0' : quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) ≤
        quarticG1CoeffA0 c (quarticG1OuterXi φ) (quarticG1OuterEta φ) := by
      have h := hc₀_le; rw [evalQuadAt_def] at h; linarith
    rw [quarticG1OuterXi_def, quarticG1OuterEta_def, quarticG1CoeffA0_ofUV hφ₀ hφ₁,
      quarticG1CoeffA0_ofUV hφ₀ hφ₁] at hc0'
    have hle_sqrt := (sq_le_sq₀ (by linarith : 0 ≤ v + 5 * c)
      (by linarith : 0 ≤ quarticG1VHat φ + 5 * c)).mp (by linarith)
    linarith
  have hu_le : u ≤ quarticG1UHat φ := by
    by_contra hu_gt'
    have hpos1 : 0 < quarticG1UHat φ - 3 * c := sub_pos.mpr hu_gt
    have hpos2 : quarticG1UHat φ - 3 * c < u - 3 * c := by linarith [not_le.mp hu_gt']
    have hsq_gt : (quarticG1UHat φ - 3 * c) ^ 2 < (u - 3 * c) ^ 2 := by nlinarith
    linarith
  have hdd_eq_diff : deriv (deriv (quarticG1PsiUV φ u v)) 1 -
      deriv (deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ))) 1 =
      8 * evalQuadAt c₂ c₁ c₀ 1 := by
    have h1 : deriv (deriv (quarticG1PsiUV φ u v)) 1 =
        8 * evalQuadAt (quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
          (quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
          (quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) 1 := by
      have hfun : quarticG1PsiUV φ u v =
          simplifiedRadialError
            (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) :=
        funext (quarticG1PsiUV_def φ u v)
      rw [hfun]; exact deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt
        hφ₀.le (by linarith [Real.pi_pos]) _ _
    have h2 : deriv (deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ))) 1 =
        8 * evalQuadAt (quarticG1CoeffA2 c (quarticG1OuterXi φ) (quarticG1OuterEta φ))
          (quarticG1CoeffA1 c (quarticG1OuterXi φ) (quarticG1OuterEta φ))
          (quarticG1CoeffA0 c (quarticG1OuterXi φ) (quarticG1OuterEta φ)) 1 := by
      have hfun : quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ) =
          simplifiedRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) := by
        rw [quarticG1OuterXi_def, quarticG1OuterEta_def]
        exact funext (quarticG1PsiUV_def φ (quarticG1UHat φ) (quarticG1VHat φ))
      rw [hfun]; exact deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt
        hφ₀.le (by linarith [Real.pi_pos]) _ _
    rw [h1, h2, evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]; dsimp [c₂, c₁, c₀]; ring
  have hdd_le : deriv (deriv (quarticG1PsiUV φ u v)) 1 ≤
      deriv (deriv (quarticG1PsiUV φ (quarticG1UHat φ) (quarticG1VHat φ))) 1 := by linarith
  rcases eq_or_lt_of_le hdd_le with hdd_eq | hdd_lt
  · have h_one_ge : 0 ≤ evalQuadAt c₂ c₁ c₀ 1 := by linarith
    obtain ⟨hc2_z, hc1_z, hc0_z⟩ :=
      evalQuadAt_eq_zero_of_quartic_nodes_of_one_nonneg hc₀_le hc1_ge hc2_le h_one_ge
    exact quarticG1UV_eq_of_coeffs_eq hφ₀ hφ₁ hv_ge
      (sub_eq_zero.mp hc2_z) (sub_eq_zero.mp hc1_z) (sub_eq_zero.mp hc0_z)
  · exfalso
    have hneg := quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt
      hφ₀ hφ₁ hv_ge hv_le hu_le hdd_lt
    have hout_t : 0 ≤ quarticG1PsiUV φ u v (√2 - 1) := by
      rw [quarticG1PsiUV_def]
      exact (isOuterApprox_def p).mp hout (√2 - 1) sqrt_two_sub_one_mem_Icc
    linarith

/-- Strict optimality of `(quarticG1UHat φ, quarticG1VHat φ)` in `maxSimplifiedError` on the
open-first-factor domain $\mathcal{D}$ for $0 < \varphi < \pi / 2$. -/
theorem quarticG1Outer_strictly_optimal_simplified_uv_domainD {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hD : (u, v) ∈ Set.Ioo (3 * Real.cos φ) (quarticG1UTilde (Real.cos φ)) ×ˢ
      Set.Ici (8 - 5 * Real.cos φ))
    (hout : IsOuterApprox (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)))
    (hne : (u, v) ≠ (quarticG1UHat φ, quarticG1VHat φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
      maxSimplifiedError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) := by
  by_contra hle; have hle' := not_lt.mp hle
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁.le
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁.le
  have hut_lt : quarticG1UTilde (Real.cos φ) < 8 - 5 * Real.cos φ := by
    rw [quarticG1UTilde_eq]; have hk := quarticG1K_lt_eleven_tenths
    nlinarith [sq_nonneg (1 - Real.cos φ)]
  have huv : u < v := by
    have h1 : u < quarticG1UTilde (Real.cos φ) := hD.1.2
    have h2 : 8 - 5 * Real.cos φ ≤ v := hD.2; linarith
  have heq := maxSimplifiedError_le_hat_imp_uv_eq hφ₀ hφ₁.le huv hout hle'
  exact hne (Prod.ext heq.1 heq.2)

/-- Strict global optimality of `(quarticG1OuterXi φ, quarticG1OuterEta φ)` in
`maxSimplifiedError` across all outer quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Outer_strictly_optimal_simplified {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1OuterXi φ, quarticG1OuterEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
      maxSimplifiedError (quarticG1Curve φ ξ η) := by
  by_contra hle; have hle' := not_lt.mp hle
  have hs_ne : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  let u := (quarticG1ToUV φ ξ η).1; let v := (quarticG1ToUV φ ξ η).2
  have hxi_eq : quarticG1XiOfUV φ u v = ξ := quarticG1XiOfUV_quarticG1ToUV hs_ne ξ η
  have heta_eq : quarticG1EtaOfUV u v = η := quarticG1EtaOfUV_quarticG1ToUV φ ξ η
  rw [← hxi_eq, ← heta_eq] at hout hle'
  have huv : u < v := (quarticG1XiOfUV_pos_iff hφ₀ hφ₁ u v).mp (hxi_eq.symm ▸ hξ)
  have heq := maxSimplifiedError_le_hat_imp_uv_eq hφ₀ hφ₁ huv hout hle'
  exact hne (Prod.ext (by rw [← hxi_eq, heq.1, heq.2, quarticG1OuterXi_def])
    (by rw [← heta_eq, heq.1, heq.2, quarticG1OuterEta_def]))

/-- Strict global optimality of `(quarticG1OuterXi φ, quarticG1OuterEta φ)` in `maxRadialError`
across all outer quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Outer_strictly_optimal_radial {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1OuterXi φ, quarticG1OuterEta φ)) :
    maxRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
      maxRadialError (quarticG1Curve φ ξ η) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_quarticG1Curve _ _ _).continuousOn
    (continuous_quarticG1Curve _ _ _).continuousOn
    (isOuterApprox_quarticG1Outer hφ₀ hφ₁) hout]
  exact quarticG1Outer_strictly_optimal_simplified hφ₀ hφ₁ hξ hout hne

/-- Strict global optimality of `(quarticG1OuterXi φ, quarticG1OuterEta φ)` in `arcHausdorffDist`
across all outer quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Outer_strictly_optimal_hausdorff {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1OuterXi φ, quarticG1OuterEta φ)) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
      arcHausdorffDist φ (quarticG1Curve φ ξ η) := by
  rw [arcHausdorffDist_quarticG1Outer hφ₀ hφ₁]
  exact (quarticG1Outer_strictly_optimal_radial hφ₀ hφ₁ hξ hout hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quarticG1Curve _ _ _).continuousOn)

/-- Curve-level global unique optimality of the outer quartic $G^1$ approximant across all
abscissa-symmetric degree-at-most-$4$ $G^1$ outer circular arc approximants for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Outer_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 4 p) (hsym : IsAbscissaSymmetric p)
    (hg1 : IsG1ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (quarticG1Curve φ (quarticG1OuterXi φ) (quarticG1OuterEta φ)) <
        arcHausdorffDist φ p := by
  obtain ⟨q, ⟨hq1, rfl⟩, _⟩ :=
    (isPlanarPolyCurveDeg_four_symm_g1_iff_quarticG1Curve φ p).mp ⟨hdeg, hsym, hg1⟩
  have hq_ne : (q.1, q.2) ≠ (quarticG1OuterXi φ, quarticG1OuterEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  exact ⟨quarticG1Outer_strictly_optimal_simplified hφ₀ hφ₁ hq1 hout hq_ne,
    quarticG1Outer_strictly_optimal_radial hφ₀ hφ₁ hq1 hout hq_ne,
    quarticG1Outer_strictly_optimal_hausdorff hφ₀ hφ₁ hq1 hout hq_ne⟩

end QuarticG1Optimality

end Papers.arxiv_2401_09129
