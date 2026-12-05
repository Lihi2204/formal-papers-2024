module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Bozanis, Dimitrios Tyrovolas,
   Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos,
   Robert Schober, George K. Karagiannidis, "Location-Driven Programmable Wireless Environments
   through Light-emitting RIS (LeRIS)", arXiv:2412.04989 (v1), https://arxiv.org/abs/2412.04989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04989.OpticalChannel

/-!
# Three-Dimensional Optical RSS Localization and Solvability Constraints

This module formalizes under standard Lean axioms the three-dimensional optical received signal
strength (RSS) localization algebraic system, closed-form coordinate estimators, and solvability
constraints from Section IV-B (Lemma 1) and Appendix A (Eqs. `\label{eq2}`–`\label{dist3}`) of
*"Location-Driven Programmable Wireless Environments through Light-emitting RIS (LeRIS)"* by
D. Bozanis et al. (`arXiv:2412.04989v1`). The geometric concyclicity and collinearity analysis,
Proposition 1, and Remark 3 reside in `Papers.arxiv_2412_04989.PlanarLocalization`.

## Main declarations

* `Papers.arxiv_2412_04989.alphaRatio`: squared distance ratio parameter
  $\alpha_{i-1} = \left(\frac{P_{r,i}\cos(\psi_{a,1})}{P_{r,1}\cos(\psi_{a,i})}\right)^{2/(m_l+2)}$
  and the pairwise RSS ratio theorem `sq_dist_ratio_eq_alphaRatio`.
* `Papers.arxiv_2412_04989.estimatedYSq`, `Papers.arxiv_2412_04989.estimatedY`: closed-form
  estimator for the positive normal coordinate $\hat{y}_u$, together with `sq_y_eq_estimatedYSq`
  and `y_eq_estimatedY`.
* `Papers.arxiv_2412_04989.xi1`, `Papers.arxiv_2412_04989.xi2`,
  `Papers.arxiv_2412_04989.xi3`, `Papers.arxiv_2412_04989.estimatedX`: auxiliary linear-system
  coefficients $\xi_1, \xi_2, \xi_3$, the intermediate elimination equation `sub2_1_equation`,
  the exact linear relation `xi2_mul_x_eq_xi1_mul_z_add_xi3`, the closed-form estimator
  `x_eq_estimatedX`, and the non-collinearity consequence `not_all_x_eq_of_xi2_ne_zero`.
* `Papers.arxiv_2412_04989.estZNumerator`, `Papers.arxiv_2412_04989.estZDenominator`,
  `Papers.arxiv_2412_04989.estimatedZ`: closed-form numerator, denominator, and ratio estimator
  for $\hat{z}_u$, the substituted quadratic equation `init_equation`, the exact linear reduction
  `estZDenominator_mul_z_eq_estZNumerator`, and `z_eq_estimatedZ`.
* `Papers.arxiv_2412_04989.alpha1_ne_one_iff_con1`,
  `Papers.arxiv_2412_04989.alpha1_ne_alpha3_iff_con2`,
  `Papers.arxiv_2412_04989.alpha2_ne_one_iff_con3`,
  `Papers.arxiv_2412_04989.alpha3_ne_one_iff`,
  `Papers.arxiv_2412_04989.con1_iff_dist1`, `Papers.arxiv_2412_04989.con3_iff_dist2`,
  `Papers.arxiv_2412_04989.con2_iff_dist3`, `Papers.arxiv_2412_04989.con3_prose_iff_dist14`:
  equivalence between the algebraic non-degeneracy conditions on $(\alpha_1, \alpha_2, \alpha_3)$,
  the cosine-to-power ratio inequalities, and pairwise non-equidistance $d_{l,i} \ne d_{l,j}$ when
  the user equipment (UE) plane is parallel to the LED plane.
* `Papers.arxiv_2412_04989.lemma_1_rss_localization`,
  `Papers.arxiv_2412_04989.lemma_1_parallel_plane_localization`: complete closed-form recovery of
  $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ from four coplanar LEDs on $y = 0$.

## Source correspondence

* Section IV-B, Lemma 1 (`\label{l1}`, lines 356–370) and Appendix A (lines 1472–1578):
  `lemma_1_rss_localization`, `lemma_1_parallel_plane_localization`.
* Appendix A, Eqs. (23)–(26) and (33) (`\label{eq2}`, lines 1476–1496, 1531–1534): `alphaRatio`,
  `alphaRatio_pos`,
  `rssCartesianRHS_div_rssCartesianRHS_eq_alphaRatio`, `sq_dist_ratio_eq_alphaRatio`.
* Appendix A, Eq. (27) (`\label{l}`, lines 1490–1501): `estimatedYSq`, `estimatedY`,
  `sq_y_eq_estimatedYSq`, `y_eq_estimatedY`.
* Appendix A, Eqs. (28)–(32) (`\label{sub2.1}`, `\label{xi1}`–`\label{xi3}`,
  lines 1493–1529, 1554): `xi1`, `xi2`, `xi3`, `estimatedX`, `sub2_1_equation`,
  `xi2_mul_x_eq_xi1_mul_z_add_xi3`, `x_eq_estimatedX`, `xi2_eq_zero_of_all_x_eq`,
  `not_all_x_eq_of_xi2_ne_zero`.
* Appendix A, Eqs. (34)–(35) (`\label{init}`, lines 1531–1548): `estZNumerator`,
  `estZDenominator`, `estimatedZ`, `init_equation`, `estZDenominator_mul_z_eq_estZNumerator`,
  `z_eq_estimatedZ`.
* Appendix A, Eqs. (36)–(41) (`\label{con1}`–`\label{con3}`, `\label{dist1}`–`\label{dist3}`,
  lines 1550–1578): `alpha1_ne_one_iff_con1`, `alpha1_ne_alpha3_iff_con2`,
  `alpha2_ne_one_iff_con3`, `alpha3_ne_one_iff`, `con1_iff_dist1`, `con3_iff_dist2`,
  `con2_iff_dist3`, `con3_prose_iff_dist14`.

## Source notes

* In Appendix A (`draft1.tex` line 1556), the prose states the solvability constraint
  $\alpha_3 \ne 1$ (which corresponds to $\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne
  \frac{\cos(\psi_{a,4})}{P_{r,4}}$ and, in the parallel-plane setting, $d_{l,1} \ne d_{l,4}$,
  formalized in `alpha3_ne_one_iff` and `con3_prose_iff_dist14`), whereas the displayed Eq.
  `\label{con3}` (line 1562) writes $\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne
  \frac{\cos(\psi_{a,3})}{P_{r,3}}$ and Eq. `\label{dist2}` (line 1571) writes
  $d_{l,1} \ne d_{l,3}$, which instead correspond to $\alpha_2 \ne 1$ (`alpha2_ne_one_iff_con3`,
  `con3_iff_dist2`).
-/

public section

namespace Papers.arxiv_2412_04989

/-! ### Section 1: Squared Distance Ratio Parameters and Pairwise RSS Ratio Equation -/

/-- Squared distance ratio parameter
$$\alpha_{i-1} = \left(\frac{P_{r,i}\cos(\psi_{a,1})}{P_{r,1}\cos(\psi_{a,i})}\right)^{2/(m_l+2)}$$
associated with the pair of LEDs $(1, i)$ on the reference plane $y = 0$. -/
noncomputable def alphaRatio (P_r1 P_ri ψ_a1 ψ_ai m_l : ℝ) : ℝ :=
  (P_ri * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_ai)) ^ (2 / (m_l + 2))

/-- Definitional unfolding of `alphaRatio`. -/
theorem alphaRatio_def (P_r1 P_ri ψ_a1 ψ_ai m_l : ℝ) :
    alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l =
      (P_ri * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_ai)) ^ (2 / (m_l + 2)) := by
  rfl

/-- For identical received powers and incidence angles with nonzero denominator, `alphaRatio`
evaluates to $1$. -/
@[simp, grind =]
theorem alphaRatio_self {P_r1 ψ_a1 : ℝ} (hP : P_r1 ≠ 0) (hcos : Real.cos ψ_a1 ≠ 0) (m_l : ℝ) :
    alphaRatio P_r1 P_r1 ψ_a1 ψ_a1 m_l = 1 := by
  unfold alphaRatio
  rw [div_self (mul_ne_zero hP hcos), Real.one_rpow]

/-- The ratio parameter `alphaRatio` is non-negative whenever the inner power-cosine quotient is
non-negative. -/
theorem alphaRatio_nonneg {P_r1 P_ri ψ_a1 ψ_ai : ℝ}
    (h : 0 ≤ P_ri * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_ai)) (m_l : ℝ) :
    0 ≤ alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l :=
  Real.rpow_nonneg h (2 / (m_l + 2))

/-- The ratio parameter `alphaRatio` is strictly positive when both received powers and both
incidence-angle cosines are strictly positive. -/
theorem alphaRatio_pos {P_r1 P_ri ψ_a1 ψ_ai : ℝ}
    (hP1 : 0 < P_r1) (hPi : 0 < P_ri) (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai)
    (m_l : ℝ) :
    0 < alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l := by
  unfold alphaRatio
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Dividing `rssCartesianRHS` for LED $1$ by `rssCartesianRHS` for LED $i$ under common transmit
power $P_o > 0$ and common concentrator gain $g_c > 0$ cancels all common optical constants and
yields `alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l`. -/
theorem rssCartesianRHS_div_rssCartesianRHS_eq_alphaRatio
    {P_o P_r1 P_ri m_l A_PD T_f g_c_val ψ_a1 ψ_ai : ℝ}
    (hPo : 0 < P_o) (hP1 : 0 < P_r1) (hPi : 0 < P_ri)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai) :
    rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1 /
        rssCartesianRHS P_o P_ri m_l A_PD T_f g_c_val ψ_ai =
      alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l := by
  rw [rssCartesianRHS_def, rssCartesianRHS_def]
  unfold alphaRatio
  set C := P_o * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val
  have hC_ne : C ≠ 0 := ne_of_gt (by positivity)
  have hB1_pos : 0 < P_o / P_r1 * ((m_l + 1) * A_PD / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a1 := by positivity
  have hBi_pos : 0 < P_o / P_ri * ((m_l + 1) * A_PD / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_ai := by positivity
  rw [← Real.div_rpow (le_of_lt hB1_pos) (le_of_lt hBi_pos)]
  congr 1
  have h1 : P_o / P_r1 * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a1 =
      C * (Real.cos ψ_a1 / P_r1) := by dsimp [C]; ring
  have hi : P_o / P_ri * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_ai =
      C * (Real.cos ψ_ai / P_ri) := by dsimp [C]; ring
  rw [h1, hi]
  have hP1_ne : P_r1 ≠ 0 := ne_of_gt hP1
  have hPi_ne : P_ri ≠ 0 := ne_of_gt hPi
  have hcosi_ne : Real.cos ψ_ai ≠ 0 := ne_of_gt hcosi
  field_simp

/-- The ratio of squared RSS-estimated distances $(\hat{d}_{l,1} / \hat{d}_{l,i})^2$ for two LEDs
on the plane $y = 0$ with common transmit power $P_o > 0$ and common concentrator gain $g_c > 0$
equals `alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l`. -/
theorem estimatedDistance_sq_div_eq_alphaRatio
    {P_o P_r1 P_ri m_l A_PD y_u_hat T_f g_c_val ψ_a1 ψ_ai : ℝ}
    (hPo : 0 < P_o) (hP1 : 0 < P_r1) (hPi : 0 < P_ri)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hy : 0 < y_u_hat)
    (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai) :
    (estimatedDistance P_o P_r1 m_l A_PD y_u_hat 0 T_f g_c_val ψ_a1) ^ 2 /
        (estimatedDistance P_o P_ri m_l A_PD y_u_hat 0 T_f g_c_val ψ_ai) ^ 2 =
      alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l := by
  rw [estimatedDistance_def, estimatedDistance_def]
  unfold alphaRatio
  set C := P_o * ((m_l + 1) * A_PD * (y_u_hat - 0) ^ m_l / (2 * Real.pi)) * T_f * g_c_val
  have hy_rpow : 0 < (y_u_hat - 0) ^ m_l := Real.rpow_pos_of_pos (by linarith) m_l
  have hC_ne : C ≠ 0 := ne_of_gt (by positivity)
  have hB1_pos : 0 < P_o / P_r1 * ((m_l + 1) * A_PD * (y_u_hat - 0) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a1 := by positivity
  have hBi_pos : 0 < P_o / P_ri * ((m_l + 1) * A_PD * (y_u_hat - 0) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_ai := by positivity
  rw [← div_pow, ← Real.div_rpow (le_of_lt hB1_pos) (le_of_lt hBi_pos)]
  have hquot_nonneg := div_nonneg (le_of_lt hB1_pos) (le_of_lt hBi_pos)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hquot_nonneg]
  have hexp : 1 / (m_l + 2) * (2 : ℕ) = 2 / (m_l + 2) := by push_cast; ring
  rw [hexp]
  congr 1
  have h1 : P_o / P_r1 * ((m_l + 1) * A_PD * (y_u_hat - 0) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a1 = C * (Real.cos ψ_a1 / P_r1) := by dsimp [C]; ring
  have hi : P_o / P_ri * ((m_l + 1) * A_PD * (y_u_hat - 0) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_ai = C * (Real.cos ψ_ai / P_ri) := by dsimp [C]; ring
  rw [h1, hi]
  have hP1_ne : P_r1 ≠ 0 := ne_of_gt hP1
  have hPi_ne : P_ri ≠ 0 := ne_of_gt hPi
  have hcosi_ne : Real.cos ψ_ai ≠ 0 := ne_of_gt hcosi
  field_simp

/-- Pairwise squared Euclidean distance ratio equation: if LED $1$ at $(x_1, 0, z_1)$ and LED $i$
at $(x_i, 0, z_i)$ on the plane $y = 0$ satisfy the planar Cartesian RSS equation with common
transmit power $P_o > 0$ and common concentrator gain $g_c > 0$ for a user position
$(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ with $\hat{y}_u > 0$, then the ratio of squared distances equals
`alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l`. -/
theorem sq_dist_ratio_eq_alphaRatio
    {x_u_hat y_u_hat z_u_hat x_1 z_1 x_i z_i P_o P_r1 P_ri m_l A_PD T_f g_c_val ψ_a1 ψ_ai : ℝ}
    (hy : 0 < y_u_hat) (hPo : 0 < P_o) (hP1 : 0 < P_r1) (hPi : 0 < P_ri)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai)
    (hrss1 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_1 0 z_1 m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrssi : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i 0 z_i m_l =
      rssCartesianRHS P_o P_ri m_l A_PD T_f g_c_val ψ_ai) :
    ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
        ((x_u_hat - x_i) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_i) ^ 2) =
      alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l := by
  rw [← rssCartesianRHS_div_rssCartesianRHS_eq_alphaRatio
    hPo hP1 hPi hm1 hA hTf hgc hcos1 hcosi, ← hrss1, ← hrssi]
  rw [rssCartesianLHS_zero, rssCartesianLHS_zero]
  have hY_ne : y_u_hat ^ (2 * m_l / (m_l + 2)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hy (2 * m_l / (m_l + 2)))
  exact (div_div_div_cancel_right₀ hY_ne _ _).symm

/-! ### Section 2: Closed-Form Estimator for $\hat{y}_u$ -/

/-- Closed-form expression for the squared normal coordinate $\hat{y}_u^2$ in terms of $\alpha_1$
and the horizontal coordinates $(\hat{x}_u, \hat{z}_u)$:
$$\hat{y}_u^2 = \frac{1}{\alpha_1 - 1}\left((\hat{x}_u - x_1)^2 + (\hat{z}_u - z_1)^2 -
  \alpha_1\left((\hat{x}_u - x_2)^2 + (\hat{z}_u - z_2)^2\right)\right).$$ -/
noncomputable def estimatedYSq (α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ) : ℝ :=
  1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
    α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))

/-- Definitional unfolding of `estimatedYSq`. -/
theorem estimatedYSq_def (α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ) :
    estimatedYSq α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 =
      1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
        α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by
  rfl

/-- Closed-form estimator for the positive normal coordinate $\hat{y}_u$:
$$\hat{y}_u = \sqrt{\frac{1}{\alpha_1 - 1}\left((\hat{x}_u - x_1)^2 + (\hat{z}_u - z_1)^2 -
  \alpha_1\left((\hat{x}_u - x_2)^2 + (\hat{z}_u - z_2)^2\right)\right)}.$$ -/
noncomputable def estimatedY (α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ) : ℝ :=
  Real.sqrt (estimatedYSq α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2)

/-- Definitional unfolding of `estimatedY`. -/
theorem estimatedY_def (α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ) :
    estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 =
      Real.sqrt (estimatedYSq α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2) := by
  rfl

/-- The estimated normal coordinate `estimatedY` is always non-negative. -/
theorem estimatedY_nonneg (α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ) :
    0 ≤ estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 :=
  Real.sqrt_nonneg _

/-- Solving the pairwise squared distance ratio equation between LEDs $1$ and $2$ for $\hat{y}_u^2$
yields `estimatedYSq` whenever $\alpha_1 \ne 1$. -/
theorem sq_y_eq_estimatedYSq
    {α_1 x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ}
    (hratio : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2) = α_1)
    (hα1 : α_1 ≠ 1)
    (hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 ≠ 0) :
    y_u_hat ^ 2 = estimatedYSq α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 := by
  unfold estimatedYSq
  have hmul := (div_eq_iff hd2).mp hratio
  have hsub : α_1 - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hlin : (α_1 - 1) * y_u_hat ^ 2 =
      (x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
        α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2) := by linarith
  rw [← hlin]
  field_simp

/-- Taking the non-negative square root of `sq_y_eq_estimatedYSq` recovers
$\hat{y}_u = \mathrm{estimatedY}\;\alpha_1\;\hat{x}_u\;\hat{z}_u\;x_1\;z_1\;x_2\;z_2$ for any
$\hat{y}_u \ge 0$. -/
theorem y_eq_estimatedY
    {α_1 x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ}
    (hratio : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2) = α_1)
    (hα1 : α_1 ≠ 1)
    (hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 ≠ 0)
    (hy : 0 ≤ y_u_hat) :
    y_u_hat = estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 := by
  unfold estimatedY
  rw [← sq_y_eq_estimatedYSq hratio hα1 hd2, Real.sqrt_sq hy]

/-- When $\hat{y}_u > 0$, the denominator $(\hat{x}_u - x_2)^2 + \hat{y}_u^2 + (\hat{z}_u - z_2)^2$
is automatically strictly positive, so $\alpha_1 \ne 1$ and the pairwise distance ratio equation
uniquely determine
$\hat{y}_u = \mathrm{estimatedY}\;\alpha_1\;\hat{x}_u\;\hat{z}_u\;x_1\;z_1\;x_2\;z_2$. -/
theorem y_eq_estimatedY_of_pos
    {α_1 x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 : ℝ}
    (hratio : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2) = α_1)
    (hα1 : α_1 ≠ 1) (hy : 0 < y_u_hat) :
    y_u_hat = estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 := by
  have hd2_pos : 0 < (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 := by
    have hy2 : 0 < y_u_hat ^ 2 := sq_pos_of_pos hy
    linarith [sq_nonneg (x_u_hat - x_2), sq_nonneg (z_u_hat - z_2)]
  exact y_eq_estimatedY hratio hα1 (ne_of_gt hd2_pos) (le_of_lt hy)

/-! ### Section 3: Coefficients $\xi_1, \xi_2, \xi_3$ and Linear Relation for $\hat{x}_u$ -/

/-- Auxiliary coefficient $\xi_1$ weighting $\hat{z}_u$ in the linear relation for $\hat{x}_u$:
$$\xi_1 = 2\left[\alpha_1(z_1 - z_2) + \alpha_2(z_3 - z_1) +
  \alpha_1\alpha_2(z_2 - z_3)\right].$$ -/
def xi1 (α_1 α_2 z_1 z_2 z_3 : ℝ) : ℝ :=
  2 * (α_1 * (z_1 - z_2) + α_2 * (z_3 - z_1) + α_1 * α_2 * (z_2 - z_3))

/-- Definitional unfolding of `xi1`. -/
theorem xi1_def (α_1 α_2 z_1 z_2 z_3 : ℝ) :
    xi1 α_1 α_2 z_1 z_2 z_3 =
      2 * (α_1 * (z_1 - z_2) + α_2 * (z_3 - z_1) + α_1 * α_2 * (z_2 - z_3)) := by
  rfl

/-- Auxiliary coefficient $\xi_2$ weighting $\hat{x}_u$ in the linear relation between $\hat{x}_u$
and $\hat{z}_u$:
$$\xi_2 = 2\left[\alpha_1(x_2 - x_1) + \alpha_2(x_1 - x_3) +
  \alpha_1\alpha_2(x_3 - x_2)\right].$$ -/
def xi2 (α_1 α_2 x_1 x_2 x_3 : ℝ) : ℝ :=
  2 * (α_1 * (x_2 - x_1) + α_2 * (x_1 - x_3) + α_1 * α_2 * (x_3 - x_2))

/-- Definitional unfolding of `xi2`. -/
theorem xi2_def (α_1 α_2 x_1 x_2 x_3 : ℝ) :
    xi2 α_1 α_2 x_1 x_2 x_3 =
      2 * (α_1 * (x_2 - x_1) + α_2 * (x_1 - x_3) + α_1 * α_2 * (x_3 - x_2)) := by
  rfl

/-- Auxiliary constant term $\xi_3$ in the linear relation between $\hat{x}_u$ and $\hat{z}_u$:
$$\xi_3 = \alpha_1\left(x_2^2 - x_1^2 + z_2^2 - z_1^2\right) +
  \alpha_2\left(x_1^2 - x_3^2 + z_1^2 - z_3^2\right) +
  \alpha_1\alpha_2\left(x_3^2 - x_2^2 + z_3^2 - z_2^2\right).$$ -/
def xi3 (α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3 : ℝ) : ℝ :=
  α_1 * (x_2 ^ 2 - x_1 ^ 2 + z_2 ^ 2 - z_1 ^ 2) +
    α_2 * (x_1 ^ 2 - x_3 ^ 2 + z_1 ^ 2 - z_3 ^ 2) +
    α_1 * α_2 * (x_3 ^ 2 - x_2 ^ 2 + z_3 ^ 2 - z_2 ^ 2)

/-- Definitional unfolding of `xi3`. -/
theorem xi3_def (α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3 : ℝ) :
    xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3 =
      α_1 * (x_2 ^ 2 - x_1 ^ 2 + z_2 ^ 2 - z_1 ^ 2) +
        α_2 * (x_1 ^ 2 - x_3 ^ 2 + z_1 ^ 2 - z_3 ^ 2) +
        α_1 * α_2 * (x_3 ^ 2 - x_2 ^ 2 + z_3 ^ 2 - z_2 ^ 2) := by
  rfl

/-- Closed-form linear estimator for $\hat{x}_u$ as a function of $\hat{z}_u$:
$$\hat{x}_u = \frac{\xi_1 \hat{z}_u + \xi_3}{\xi_2}.$$ -/
noncomputable def estimatedX (ξ_1 ξ_2 ξ_3 z_u_hat : ℝ) : ℝ :=
  (ξ_1 * z_u_hat + ξ_3) / ξ_2

/-- Definitional unfolding of `estimatedX`. -/
theorem estimatedX_def (ξ_1 ξ_2 ξ_3 z_u_hat : ℝ) :
    estimatedX ξ_1 ξ_2 ξ_3 z_u_hat = (ξ_1 * z_u_hat + ξ_3) / ξ_2 := by
  rfl

/-- Substituting $\hat{y}_u^2 = \mathrm{estimatedYSq}$ into the pairwise squared distance ratio
equation between LEDs $1$ and $3$ yields the intermediate planar elimination equation in
$(\hat{x}_u, \hat{z}_u)$. -/
theorem sub2_1_equation
    {α_1 α_2 x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 x_3 z_3 : ℝ}
    (hratio12 : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2) = α_1)
    (hratio13 : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_3) ^ 2) = α_2)
    (hα1 : α_1 ≠ 1)
    (hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 ≠ 0)
    (hd3 : (x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_3) ^ 2 ≠ 0) :
    (x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by
  have hy2 := sq_y_eq_estimatedYSq hratio12 hα1 hd2
  unfold estimatedYSq at hy2
  have hmul13 := (div_eq_iff hd3).mp hratio13
  calc
    (x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))
      = (x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2 := by linarith
    _ = α_2 * ((x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_3) ^ 2) := hmul13
    _ = α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
          α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
            α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by
      rw [div_eq_mul_one_div, mul_assoc, ← hy2]; ring

/-- Exact linear reduction of the planar elimination equation: all quadratic terms
$\hat{x}_u^2 + \hat{z}_u^2$ cancel identically, yielding
$\xi_2 \hat{x}_u = \xi_1 \hat{z}_u + \xi_3$. -/
theorem xi2_mul_x_eq_xi1_mul_z_add_xi3
    {α_1 α_2 x_u_hat z_u_hat x_1 z_1 x_2 z_2 x_3 z_3 : ℝ}
    (hα1 : α_1 ≠ 1)
    (hsub : (x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) :
    xi2 α_1 α_2 x_1 x_2 x_3 * x_u_hat =
      xi1 α_1 α_2 z_1 z_2 z_3 * z_u_hat + xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3 := by
  unfold xi1 xi2 xi3
  have hα1_sub : α_1 - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hclear :
      (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) =
      (α_1 - 1) * (α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) :=
    congr_arg ((α_1 - 1) * ·) hsub
  have hsimp :
      (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) =
      (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2) +
        ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by field_simp
  have hsimp2 :
      (α_1 - 1) * (α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) =
      (α_1 - 1) * α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by field_simp
  rw [hsimp, hsimp2] at hclear
  linarith

/-- Whenever $\alpha_1 \ne 1$ and $\xi_2 \ne 0$, the planar elimination equation uniquely determines
$\hat{x}_u = \mathrm{estimatedX}\;\xi_1\;\xi_2\;\xi_3\;\hat{z}_u =
(\xi_1\hat{z}_u + \xi_3)/\xi_2$. -/
theorem x_eq_estimatedX
    {α_1 α_2 x_u_hat z_u_hat x_1 z_1 x_2 z_2 x_3 z_3 : ℝ}
    (hα1 : α_1 ≠ 1)
    (hξ2 : xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0)
    (hsub : (x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_2 * ((x_u_hat - x_3) ^ 2 + (z_u_hat - z_3) ^ 2) +
        α_2 / (α_1 - 1) * ((x_u_hat - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * ((x_u_hat - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) :
    x_u_hat =
      estimatedX (xi1 α_1 α_2 z_1 z_2 z_3) (xi2 α_1 α_2 x_1 x_2 x_3)
        (xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3) z_u_hat := by
  unfold estimatedX
  rw [eq_div_iff hξ2, mul_comm]
  exact xi2_mul_x_eq_xi1_mul_z_add_xi3 hα1 hsub

/-- If the first three LEDs share the same $x$-coordinate ($x_1 = x_2 = x_3$), then $\xi_2 = 0$. -/
theorem xi2_eq_zero_of_all_x_eq (α_1 α_2 x_1 x_2 x_3 : ℝ)
    (h12 : x_1 = x_2) (h23 : x_2 = x_3) :
    xi2 α_1 α_2 x_1 x_2 x_3 = 0 := by
  unfold xi2; rw [h12, h23]; ring

/-- Consequently, $\xi_2 \ne 0$ implies that the first three LEDs cannot all have the same
$x$-coordinate. -/
theorem not_all_x_eq_of_xi2_ne_zero {α_1 α_2 x_1 x_2 x_3 : ℝ}
    (hξ2 : xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0) :
    ¬ (x_1 = x_2 ∧ x_2 = x_3) := by
  rintro ⟨h12, h23⟩
  exact hξ2 (xi2_eq_zero_of_all_x_eq α_1 α_2 x_1 x_2 x_3 h12 h23)

/-! ### Section 4: Closed-Form Estimator for $\hat{z}_u$ -/

/-- Numerator of the closed-form estimator for $\hat{z}_u$:
$$\left(\alpha_1 - \alpha_3\right)\left[x_1(\xi_2 x_1 - 2\xi_3) + \xi_2 z_1^2\right] +
  \alpha_1(\alpha_3 - 1)\left[x_2(\xi_2 x_2 - 2\xi_3) + \xi_2 z_2^2\right] -
  \alpha_3(\alpha_1 - 1)\left[x_4(\xi_2 x_4 - 2\xi_3) + \xi_2 z_4^2\right].$$ -/
def estZNumerator (α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) : ℝ :=
  (α_1 - α_3) * (x_1 * (ξ_2 * x_1 - 2 * ξ_3) + ξ_2 * z_1 ^ 2) +
    α_1 * (α_3 - 1) * (x_2 * (ξ_2 * x_2 - 2 * ξ_3) + ξ_2 * z_2 ^ 2) -
    α_3 * (α_1 - 1) * (x_4 * (ξ_2 * x_4 - 2 * ξ_3) + ξ_2 * z_4 ^ 2)

/-- Definitional unfolding of `estZNumerator`. -/
theorem estZNumerator_def (α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) :
    estZNumerator α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 =
      (α_1 - α_3) * (x_1 * (ξ_2 * x_1 - 2 * ξ_3) + ξ_2 * z_1 ^ 2) +
        α_1 * (α_3 - 1) * (x_2 * (ξ_2 * x_2 - 2 * ξ_3) + ξ_2 * z_2 ^ 2) -
        α_3 * (α_1 - 1) * (x_4 * (ξ_2 * x_4 - 2 * ξ_3) + ξ_2 * z_4 ^ 2) := by
  rfl

/-- Denominator of the closed-form estimator for $\hat{z}_u$:
$$2\left[\left(\alpha_1 - \alpha_3\right)(\xi_1 x_1 + \xi_2 z_1) +
  \alpha_1(\alpha_3 - 1)(\xi_1 x_2 + \xi_2 z_2) -
  \alpha_3(\alpha_1 - 1)(\xi_1 x_4 + \xi_2 z_4)\right].$$ -/
def estZDenominator (α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) : ℝ :=
  2 * ((α_1 - α_3) * (ξ_1 * x_1 + ξ_2 * z_1) +
    α_1 * (α_3 - 1) * (ξ_1 * x_2 + ξ_2 * z_2) -
    α_3 * (α_1 - 1) * (ξ_1 * x_4 + ξ_2 * z_4))

/-- Definitional unfolding of `estZDenominator`. -/
theorem estZDenominator_def (α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) :
    estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 =
      2 * ((α_1 - α_3) * (ξ_1 * x_1 + ξ_2 * z_1) +
        α_1 * (α_3 - 1) * (ξ_1 * x_2 + ξ_2 * z_2) -
        α_3 * (α_1 - 1) * (ξ_1 * x_4 + ξ_2 * z_4)) := by
  rfl

/-- Closed-form estimator for $\hat{z}_u$ from the four coplanar LEDs $1, 2, 3, 4$:
$$\hat{z}_u = \frac{\mathrm{estZNumerator}}{\mathrm{estZDenominator}}.$$ -/
noncomputable def estimatedZ (α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) : ℝ :=
  estZNumerator α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 /
    estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4

/-- Definitional unfolding of `estimatedZ`. -/
theorem estimatedZ_def (α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ) :
    estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 =
      estZNumerator α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 /
        estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 := by
  rfl

/-- Substituting $\hat{y}_u^2 = \mathrm{estimatedYSq}$ and
$\hat{x}_u = (\xi_1 \hat{z}_u + \xi_3)/\xi_2$ into the pairwise squared distance ratio equation
between LEDs $1$ and $4$ yields the single-variable equation in $\hat{z}_u$. -/
theorem init_equation
    {α_1 α_3 ξ_1 ξ_2 ξ_3 x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 x_4 z_4 : ℝ}
    (hratio12 : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2) = α_1)
    (hratio14 : ((x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2) /
      ((x_u_hat - x_4) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_4) ^ 2) = α_3)
    (hx : x_u_hat = (ξ_1 * z_u_hat + ξ_3) / ξ_2)
    (hα1 : α_1 ≠ 1)
    (hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 ≠ 0)
    (hd4 : (x_u_hat - x_4) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_4) ^ 2 ≠ 0) :
    ((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_3 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_4) ^ 2 + (z_u_hat - z_4) ^ 2) +
        α_3 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) := by
  have hsub14 := sub2_1_equation hratio12 hratio14 hα1 hd2 hd4
  rw [← hx]; exact hsub14

/-- Exact linear reduction of `init_equation`: because the three weights $(\alpha_1 - \alpha_3)$,
$\alpha_1(\alpha_3 - 1)$, and $-\alpha_3(\alpha_1 - 1)$ sum to zero, all $\hat{z}_u^2$ terms cancel
identically and $\mathrm{estZDenominator} \cdot \hat{z}_u = \mathrm{estZNumerator}$. -/
theorem estZDenominator_mul_z_eq_estZNumerator
    {α_1 α_3 ξ_1 ξ_2 ξ_3 z_u_hat x_1 z_1 x_2 z_2 x_4 z_4 : ℝ}
    (hα1 : α_1 ≠ 1) (hξ2 : ξ_2 ≠ 0)
    (hinit : ((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_3 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_4) ^ 2 + (z_u_hat - z_4) ^ 2) +
        α_3 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) :
    estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 * z_u_hat =
      estZNumerator α_1 α_3 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 := by
  unfold estZDenominator estZNumerator
  have hrel := xi2_mul_x_eq_xi1_mul_z_add_xi3 hα1 hinit
  unfold xi1 xi2 xi3 at hrel
  have hclear :
      ξ_2 * (2 * (α_1 * (x_2 - x_1) + α_3 * (x_1 - x_4) + α_1 * α_3 * (x_4 - x_2)) *
        ((ξ_1 * z_u_hat + ξ_3) / ξ_2)) =
      ξ_2 * (2 * (α_1 * (z_1 - z_2) + α_3 * (z_4 - z_1) + α_1 * α_3 * (z_2 - z_4)) * z_u_hat +
        (α_1 * (x_2 ^ 2 - x_1 ^ 2 + z_2 ^ 2 - z_1 ^ 2) +
          α_3 * (x_1 ^ 2 - x_4 ^ 2 + z_1 ^ 2 - z_4 ^ 2) +
          α_1 * α_3 * (x_4 ^ 2 - x_2 ^ 2 + z_4 ^ 2 - z_2 ^ 2))) :=
    congr_arg (ξ_2 * ·) hrel
  have hmul : ξ_2 * (2 * (α_1 * (x_2 - x_1) + α_3 * (x_1 - x_4) + α_1 * α_3 * (x_4 - x_2)) *
      ((ξ_1 * z_u_hat + ξ_3) / ξ_2)) =
      2 * (α_1 * (x_2 - x_1) + α_3 * (x_1 - x_4) + α_1 * α_3 * (x_4 - x_2)) *
        (ξ_1 * z_u_hat + ξ_3) := by field_simp
  rw [hmul] at hclear
  linarith

/-- Whenever $\alpha_1 \ne 1$, $\xi_2 \ne 0$, and `estZDenominator ≠ 0`, `init_equation` uniquely
determines $\hat{z}_u = \mathrm{estimatedZ}\;\alpha_1\;\alpha_3\;\xi_1\;\xi_2\;\xi_3\;
x_1\;z_1\;x_2\;z_2\;x_4\;z_4$. -/
theorem z_eq_estimatedZ
    {α_1 α_3 ξ_1 ξ_2 ξ_3 z_u_hat x_1 z_1 x_2 z_2 x_4 z_4 : ℝ}
    (hα1 : α_1 ≠ 1) (hξ2 : ξ_2 ≠ 0)
    (hdenom : estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0)
    (hinit : ((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 +
        1 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2)) =
      α_3 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_4) ^ 2 + (z_u_hat - z_4) ^ 2) +
        α_3 / (α_1 - 1) * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_1) ^ 2 + (z_u_hat - z_1) ^ 2 -
          α_1 * (((ξ_1 * z_u_hat + ξ_3) / ξ_2 - x_2) ^ 2 + (z_u_hat - z_2) ^ 2))) :
    z_u_hat = estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 := by
  unfold estimatedZ
  rw [eq_div_iff hdenom, mul_comm]
  exact estZDenominator_mul_z_eq_estZNumerator hα1 hξ2 hinit

/-! ### Section 5: Solvability Constraints, Parallel-Plane Non-Equidistance, and 3D Recovery -/

/-- Helper lemma: for positive reals $u, v > 0$ and a nonzero exponent $p \ne 0$, $u^p = v^p$ if
and only if $u = v$. -/
private theorem rpow_eq_rpow_iff_of_pos {u v p : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hp : p ≠ 0) :
    u ^ p = v ^ p ↔ u = v := by
  constructor
  · intro h
    have h1 : (u ^ p) ^ (1 / p) = (v ^ p) ^ (1 / p) := congr_arg (fun t : ℝ => t ^ (1 / p)) h
    rw [← Real.rpow_mul (le_of_lt hu), ← Real.rpow_mul (le_of_lt hv),
      mul_one_div_cancel hp, Real.rpow_one, Real.rpow_one] at h1
    exact h1
  · rintro rfl; rfl

/-- Helper lemma: for a positive real $u > 0$ and a nonzero exponent $p \ne 0$, $u^p = 1$ if and
only if $u = 1$. -/
private theorem rpow_eq_one_iff_of_pos {u p : ℝ} (hu : 0 < u) (hp : p ≠ 0) :
    u ^ p = 1 ↔ u = 1 := by
  conv_lhs => rw [← Real.one_rpow p]
  exact rpow_eq_rpow_iff_of_pos hu zero_lt_one hp

/-- First solvability constraint equivalence: for positive powers and cosines with $m_l + 2 \ne 0$,
$\alpha_1 \ne 1$ if and only if
$\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,2})}{P_{r,2}}$. -/
theorem alpha1_ne_one_iff_con1
    {P_r1 P_r2 ψ_a1 ψ_a2 m_l : ℝ}
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2)
    (hm2 : m_l + 2 ≠ 0) :
    alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ 1 ↔
      Real.cos ψ_a1 / P_r1 ≠ Real.cos ψ_a2 / P_r2 := by
  unfold alphaRatio
  apply not_iff_not.mpr
  have hu : 0 < P_r2 * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_a2) := by positivity
  have hp : 2 / (m_l + 2) ≠ 0 := div_ne_zero two_ne_zero hm2
  rw [rpow_eq_one_iff_of_pos hu hp]
  have hP1_ne : P_r1 ≠ 0 := ne_of_gt hP1
  have hP2_ne : P_r2 ≠ 0 := ne_of_gt hP2
  have hcos2_ne : Real.cos ψ_a2 ≠ 0 := ne_of_gt hcos2
  rw [div_eq_iff (mul_ne_zero hP1_ne hcos2_ne), div_eq_div_iff hP1_ne hP2_ne]
  constructor <;> intro h <;> linarith

/-- Second solvability constraint equivalence: for positive powers and cosines with $m_l + 2 \ne 0$,
$\alpha_1 \ne \alpha_3$ if and only if
$\frac{\cos(\psi_{a,2})}{P_{r,2}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$. -/
theorem alpha1_ne_alpha3_iff_con2
    {P_r1 P_r2 P_r4 ψ_a1 ψ_a2 ψ_a4 m_l : ℝ}
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hP4 : 0 < P_r4)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2) (hcos4 : 0 < Real.cos ψ_a4)
    (hm2 : m_l + 2 ≠ 0) :
    alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l ↔
      Real.cos ψ_a2 / P_r2 ≠ Real.cos ψ_a4 / P_r4 := by
  unfold alphaRatio
  apply not_iff_not.mpr
  have hu : 0 < P_r2 * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_a2) := by positivity
  have hv : 0 < P_r4 * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_a4) := by positivity
  have hp : 2 / (m_l + 2) ≠ 0 := div_ne_zero two_ne_zero hm2
  rw [rpow_eq_rpow_iff_of_pos hu hv hp]
  have hP1_ne : P_r1 ≠ 0 := ne_of_gt hP1
  have hP2_ne : P_r2 ≠ 0 := ne_of_gt hP2
  have hP4_ne : P_r4 ≠ 0 := ne_of_gt hP4
  have hcos1_ne : Real.cos ψ_a1 ≠ 0 := ne_of_gt hcos1
  have hcos2_ne : Real.cos ψ_a2 ≠ 0 := ne_of_gt hcos2
  have hcos4_ne : Real.cos ψ_a4 ≠ 0 := ne_of_gt hcos4
  rw [div_eq_div_iff (mul_ne_zero hP1_ne hcos2_ne) (mul_ne_zero hP1_ne hcos4_ne),
    div_eq_div_iff hP2_ne hP4_ne]
  constructor
  · intro h
    have hcancel : (Real.cos ψ_a2 * P_r4 - Real.cos ψ_a4 * P_r2) * (P_r1 * Real.cos ψ_a1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hcancel with hsub | hprod
    · linarith
    · exact False.elim (mul_ne_zero hP1_ne hcos1_ne hprod)
  · intro h
    calc
      P_r2 * Real.cos ψ_a1 * (P_r1 * Real.cos ψ_a4) =
          (Real.cos ψ_a4 * P_r2) * (P_r1 * Real.cos ψ_a1) := by ring
      _ = (Real.cos ψ_a2 * P_r4) * (P_r1 * Real.cos ψ_a1) := by rw [h]
      _ = P_r4 * Real.cos ψ_a1 * (P_r1 * Real.cos ψ_a2) := by ring

/-- Third solvability constraint equivalence: for positive powers and cosines with $m_l + 2 \ne 0$,
$\alpha_2 \ne 1$ if and only if
$\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,3})}{P_{r,3}}$. -/
theorem alpha2_ne_one_iff_con3
    {P_r1 P_r3 ψ_a1 ψ_a3 m_l : ℝ}
    (hP1 : 0 < P_r1) (hP3 : 0 < P_r3)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos3 : 0 < Real.cos ψ_a3)
    (hm2 : m_l + 2 ≠ 0) :
    alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l ≠ 1 ↔
      Real.cos ψ_a1 / P_r1 ≠ Real.cos ψ_a3 / P_r3 :=
  alpha1_ne_one_iff_con1 hP1 hP3 hcos1 hcos3 hm2

/-- Solvability constraint equivalence for $\alpha_3 \ne 1$: for positive powers and cosines with
$m_l + 2 \ne 0$, $\alpha_3 \ne 1$ if and only if
$\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$. -/
theorem alpha3_ne_one_iff
    {P_r1 P_r4 ψ_a1 ψ_a4 m_l : ℝ}
    (hP1 : 0 < P_r1) (hP4 : 0 < P_r4)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos4 : 0 < Real.cos ψ_a4)
    (hm2 : m_l + 2 ≠ 0) :
    alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l ≠ 1 ↔
      Real.cos ψ_a1 / P_r1 ≠ Real.cos ψ_a4 / P_r4 :=
  alpha1_ne_one_iff_con1 hP1 hP4 hcos1 hcos4 hm2

/-- Under the LoS optical channel model on the plane $y = 0$, the cosine-to-received-power ratio
$\frac{\cos(\psi_{a,i})}{P_{r,i}}$ is directly proportional to $d_{l,i}^{m_l + 2}$:
$$\frac{\cos(\psi_{a,i})}{P_{r,i}} =
  \frac{2\pi}{(m_l + 1) A_{\mathrm{PD}} T_f g_c P_o \hat{y}_u^{m_l}}\, d_{l,i}^{m_l + 2}.$$ -/
theorem cos_div_losReceivedPower_eq
    {P_o m_l A_PD T_f y_u_hat d_li ψ_ai n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f)
    (hy : 0 < y_u_hat) (hd : 0 < d_li) (hyle : y_u_hat ≤ d_li)
    (hgc : 0 < concentratorGain n_c Ψ_max ψ_ai) (hcos : 0 < Real.cos ψ_ai) :
    let h_L := losChannelGain m_l A_PD T_f d_li (departureAngle y_u_hat 0 d_li) ψ_ai n_c Ψ_max
    let P_ri := losReceivedPower h_L P_o
    Real.cos ψ_ai / P_ri =
      2 * Real.pi /
        ((m_l + 1) * A_PD * T_f * concentratorGain n_c Ψ_max ψ_ai * P_o * y_u_hat ^ m_l) *
        d_li ^ (m_l + 2) := by
  intro h_L P_ri
  change Real.cos ψ_ai /
      losReceivedPower
        (losChannelGain m_l A_PD T_f d_li (departureAngle y_u_hat 0 d_li) ψ_ai n_c Ψ_max) P_o =
    2 * Real.pi /
      ((m_l + 1) * A_PD * T_f * concentratorGain n_c Ψ_max ψ_ai * P_o * y_u_hat ^ m_l) *
      d_li ^ (m_l + 2)
  rw [losReceivedPower_def,
    losChannelGain_with_departureAngle hd (by linarith) (by linarith), sub_zero]
  have hy_ne : y_u_hat ^ m_l ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy m_l)
  have hd_ne : d_li ^ (m_l + 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd (m_l + 2))
  have hPo_ne : P_o ≠ 0 := ne_of_gt hPo
  have hm1_ne : m_l + 1 ≠ 0 := ne_of_gt hm1
  have hA_ne : A_PD ≠ 0 := ne_of_gt hA
  have hTf_ne : T_f ≠ 0 := ne_of_gt hTf
  have hgc_ne : concentratorGain n_c Ψ_max ψ_ai ≠ 0 := ne_of_gt hgc
  have hcos_ne : Real.cos ψ_ai ≠ 0 := ne_of_gt hcos
  field_simp

/-- When two LEDs $i$ and $j$ on $y = 0$ have LoS links within the photodiode field of view (so
they share common concentrator gain $g_c > 0$) and $m_l + 2 \ne 0$, the cosine-to-received-power
inequality $\frac{\cos(\psi_{a,i})}{P_{r,i}} \ne \frac{\cos(\psi_{a,j})}{P_{r,j}}$ holds if and only
if the LED-to-UE distances are distinct ($d_{l,i} \ne d_{l,j}$). -/
theorem cos_div_losReceivedPower_ne_iff_dist_ne
    {P_o m_l A_PD T_f y_u_hat d_li d_lj ψ_ai ψ_aj n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hdi : 0 < d_li) (hdj : 0 < d_lj)
    (hylei : y_u_hat ≤ d_li) (hylej : y_u_hat ≤ d_lj)
    (hψi0 : 0 ≤ ψ_ai) (hψimax : ψ_ai ≤ Ψ_max)
    (hψj0 : 0 ≤ ψ_aj) (hψjmax : ψ_aj ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0)
    (hcosi : 0 < Real.cos ψ_ai) (hcosj : 0 < Real.cos ψ_aj) :
    let P_ri := losReceivedPower
      (losChannelGain m_l A_PD T_f d_li (departureAngle y_u_hat 0 d_li) ψ_ai n_c Ψ_max) P_o
    let P_rj := losReceivedPower
      (losChannelGain m_l A_PD T_f d_lj (departureAngle y_u_hat 0 d_lj) ψ_aj n_c Ψ_max) P_o
    Real.cos ψ_ai / P_ri ≠ Real.cos ψ_aj / P_rj ↔ d_li ≠ d_lj := by
  intro P_ri P_rj
  have hgci := concentratorGain_pos hψi0 hψimax hnc hsin
  have hgcj := concentratorGain_pos hψj0 hψjmax hnc hsin
  have hri := cos_div_losReceivedPower_eq hPo hm1 hA hTf hy hdi hylei hgci hcosi
  have hrj := cos_div_losReceivedPower_eq hPo hm1 hA hTf hy hdj hylej hgcj hcosj
  dsimp at hri hrj
  change Real.cos ψ_ai / P_ri ≠ Real.cos ψ_aj / P_rj ↔ d_li ≠ d_lj
  dsimp [P_ri, P_rj]
  rw [hri, hrj, concentratorGain_of_mem_fov n_c Ψ_max ψ_ai hψi0 hψimax,
    concentratorGain_of_mem_fov n_c Ψ_max ψ_aj hψj0 hψjmax]
  apply not_iff_not.mpr
  set K := 2 * Real.pi /
    ((m_l + 1) * A_PD * T_f * (n_c ^ 2 / Real.sin Ψ_max ^ 2) * P_o * y_u_hat ^ m_l)
  have hy_rpow : 0 < y_u_hat ^ m_l := Real.rpow_pos_of_pos hy m_l
  have hK_ne : K ≠ 0 := ne_of_gt (by positivity)
  rw [mul_right_inj' hK_ne]
  exact rpow_eq_rpow_iff_of_pos hdi hdj hm2

/-- First parallel-plane distance constraint equivalence: when the UE plane is parallel to the LED
plane ($\psi_{a,1} = \psi_{d,1}$ and $\psi_{a,2} = \psi_{d,2}$) inside the field of view,
$\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,2})}{P_{r,2}}$ holds if and only if
$d_{l,1} \ne d_{l,2}$. -/
theorem con1_iff_dist1
    {P_o m_l A_PD T_f y_u_hat d_l1 d_l2 n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hd1 : 0 < d_l1) (hd2 : 0 < d_l2)
    (hyle1 : y_u_hat ≤ d_l1) (hyle2 : y_u_hat ≤ d_l2)
    (hfov1 : departureAngle y_u_hat 0 d_l1 ≤ Ψ_max)
    (hfov2 : departureAngle y_u_hat 0 d_l2 ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    let ψ_1 := departureAngle y_u_hat 0 d_l1
    let ψ_2 := departureAngle y_u_hat 0 d_l2
    let P_r1 := losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o
    let P_r2 := losReceivedPower (losChannelGain m_l A_PD T_f d_l2 ψ_2 ψ_2 n_c Ψ_max) P_o
    Real.cos ψ_1 / P_r1 ≠ Real.cos ψ_2 / P_r2 ↔ d_l1 ≠ d_l2 := by
  intro ψ_1 ψ_2 P_r1 P_r2
  have habs1 : |y_u_hat - 0| ≤ d_l1 := by rw [sub_zero, abs_of_pos hy]; exact hyle1
  have habs2 : |y_u_hat - 0| ≤ d_l2 := by rw [sub_zero, abs_of_pos hy]; exact hyle2
  have hcos1 : 0 < Real.cos ψ_1 := by
    dsimp [ψ_1]; rw [cos_departureAngle hd1 habs1, sub_zero]; exact div_pos hy hd1
  have hcos2 : 0 < Real.cos ψ_2 := by
    dsimp [ψ_2]; rw [cos_departureAngle hd2 habs2, sub_zero]; exact div_pos hy hd2
  have hψ1_nonneg : 0 ≤ ψ_1 := by
    dsimp [ψ_1]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hψ2_nonneg : 0 ≤ ψ_2 := by
    dsimp [ψ_2]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  exact cos_div_losReceivedPower_ne_iff_dist_ne
    hPo hm1 hm2 hA hTf hy hd1 hd2 hyle1 hyle2
    hψ1_nonneg hfov1 hψ2_nonneg hfov2 hnc hsin hcos1 hcos2

/-- Second parallel-plane distance constraint equivalence: when the UE plane is parallel to the LED
plane ($\psi_{a,1} = \psi_{d,1}$ and $\psi_{a,3} = \psi_{d,3}$) inside the field of view,
$\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,3})}{P_{r,3}}$ holds if and only if
$d_{l,1} \ne d_{l,3}$. -/
theorem con3_iff_dist2
    {P_o m_l A_PD T_f y_u_hat d_l1 d_l3 n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hd1 : 0 < d_l1) (hd3 : 0 < d_l3)
    (hyle1 : y_u_hat ≤ d_l1) (hyle3 : y_u_hat ≤ d_l3)
    (hfov1 : departureAngle y_u_hat 0 d_l1 ≤ Ψ_max)
    (hfov3 : departureAngle y_u_hat 0 d_l3 ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    let ψ_1 := departureAngle y_u_hat 0 d_l1
    let ψ_3 := departureAngle y_u_hat 0 d_l3
    let P_r1 := losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o
    let P_r3 := losReceivedPower (losChannelGain m_l A_PD T_f d_l3 ψ_3 ψ_3 n_c Ψ_max) P_o
    Real.cos ψ_1 / P_r1 ≠ Real.cos ψ_3 / P_r3 ↔ d_l1 ≠ d_l3 :=
  con1_iff_dist1 hPo hm1 hm2 hA hTf hy hd1 hd3 hyle1 hyle3 hfov1 hfov3 hnc hsin

/-- Third parallel-plane distance constraint equivalence: when the UE plane is parallel to the LED
plane ($\psi_{a,2} = \psi_{d,2}$ and $\psi_{a,4} = \psi_{d,4}$) inside the field of view,
$\frac{\cos(\psi_{a,2})}{P_{r,2}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$ holds if and only if
$d_{l,2} \ne d_{l,4}$. -/
theorem con2_iff_dist3
    {P_o m_l A_PD T_f y_u_hat d_l2 d_l4 n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hd2 : 0 < d_l2) (hd4 : 0 < d_l4)
    (hyle2 : y_u_hat ≤ d_l2) (hyle4 : y_u_hat ≤ d_l4)
    (hfov2 : departureAngle y_u_hat 0 d_l2 ≤ Ψ_max)
    (hfov4 : departureAngle y_u_hat 0 d_l4 ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    let ψ_2 := departureAngle y_u_hat 0 d_l2
    let ψ_4 := departureAngle y_u_hat 0 d_l4
    let P_r2 := losReceivedPower (losChannelGain m_l A_PD T_f d_l2 ψ_2 ψ_2 n_c Ψ_max) P_o
    let P_r4 := losReceivedPower (losChannelGain m_l A_PD T_f d_l4 ψ_4 ψ_4 n_c Ψ_max) P_o
    Real.cos ψ_2 / P_r2 ≠ Real.cos ψ_4 / P_r4 ↔ d_l2 ≠ d_l4 :=
  con1_iff_dist1 hPo hm1 hm2 hA hTf hy hd2 hd4 hyle2 hyle4 hfov2 hfov4 hnc hsin

/-- Parallel-plane distance constraint equivalence matching `alpha3_ne_one_iff`: when the UE plane
is parallel to the LED plane ($\psi_{a,1} = \psi_{d,1}$ and $\psi_{a,4} = \psi_{d,4}$) inside the
field of view, $\frac{\cos(\psi_{a,1})}{P_{r,1}} \ne \frac{\cos(\psi_{a,4})}{P_{r,4}}$ holds if
and only if $d_{l,1} \ne d_{l,4}$. -/
theorem con3_prose_iff_dist14
    {P_o m_l A_PD T_f y_u_hat d_l1 d_l4 n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hd1 : 0 < d_l1) (hd4 : 0 < d_l4)
    (hyle1 : y_u_hat ≤ d_l1) (hyle4 : y_u_hat ≤ d_l4)
    (hfov1 : departureAngle y_u_hat 0 d_l1 ≤ Ψ_max)
    (hfov4 : departureAngle y_u_hat 0 d_l4 ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    let ψ_1 := departureAngle y_u_hat 0 d_l1
    let ψ_4 := departureAngle y_u_hat 0 d_l4
    let P_r1 := losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o
    let P_r4 := losReceivedPower (losChannelGain m_l A_PD T_f d_l4 ψ_4 ψ_4 n_c Ψ_max) P_o
    Real.cos ψ_1 / P_r1 ≠ Real.cos ψ_4 / P_r4 ↔ d_l1 ≠ d_l4 :=
  con1_iff_dist1 hPo hm1 hm2 hA hTf hy hd1 hd4 hyle1 hyle4 hfov1 hfov4 hnc hsin

/-- **Three-Dimensional Optical RSS Localization from Four Coplanar LEDs**: given four LEDs on the
plane $y = 0$ at $(x_i, 0, z_i)$ ($i = 1, 2, 3, 4$) with common transmit power $P_o > 0$ and common
concentrator gain $g_c > 0$, if $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ with $\hat{y}_u > 0$ satisfies
the four planar Cartesian RSS equations and the non-degeneracy conditions $\alpha_1 \ne 1$,
$\xi_2 \ne 0$, and `estZDenominator ≠ 0`, then $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ is uniquely
determined in closed form by `estimatedZ`, `estimatedX`, and `estimatedY`. -/
theorem lemma_1_rss_localization
    {x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {P_o P_r1 P_r2 P_r3 P_r4 m_l A_PD T_f g_c_val ψ_a1 ψ_a2 ψ_a3 ψ_a4 : ℝ}
    (hy : 0 < y_u_hat) (hPo : 0 < P_o)
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hP3 : 0 < P_r3) (hP4 : 0 < P_r4)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2)
    (hcos3 : 0 < Real.cos ψ_a3) (hcos4 : 0 < Real.cos ψ_a4)
    (hrss1 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_1 0 z_1 m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrss2 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_2 0 z_2 m_l =
      rssCartesianRHS P_o P_r2 m_l A_PD T_f g_c_val ψ_a2)
    (hrss3 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_3 0 z_3 m_l =
      rssCartesianRHS P_o P_r3 m_l A_PD T_f g_c_val ψ_a3)
    (hrss4 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_4 0 z_4 m_l =
      rssCartesianRHS P_o P_r4 m_l A_PD T_f g_c_val ψ_a4)
    (hα1 : alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ 1)
    (hξ2 : xi2 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) x_1 x_2 x_3 ≠ 0)
    (hdenom : estZDenominator
      (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l)
      (xi1 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
        (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) z_1 z_2 z_3)
      (xi2 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
        (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) x_1 x_2 x_3)
      x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0) :
    let α_1 := alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l
    let α_2 := alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l
    let α_3 := alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l
    let ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
    let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
    let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
    z_u_hat = estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4 ∧
      x_u_hat = estimatedX ξ_1 ξ_2 ξ_3 z_u_hat ∧
      y_u_hat = estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 := by
  intro α_1 α_2 α_3 ξ_1 ξ_2 ξ_3
  have hratio12 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP2 hm1 hA hTf hgc hcos1 hcos2 hrss1 hrss2
  have hratio13 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP3 hm1 hA hTf hgc hcos1 hcos3 hrss1 hrss3
  have hratio14 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP4 hm1 hA hTf hgc hcos1 hcos4 hrss1 hrss4
  have hy2 : 0 < y_u_hat ^ 2 := sq_pos_of_pos hy
  have hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg (x_u_hat - x_2), sq_nonneg (z_u_hat - z_2)])
  have hd3 : (x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_3) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg (x_u_hat - x_3), sq_nonneg (z_u_hat - z_3)])
  have hd4 : (x_u_hat - x_4) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_4) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg (x_u_hat - x_4), sq_nonneg (z_u_hat - z_4)])
  have hsub21 := sub2_1_equation hratio12 hratio13 hα1 hd2 hd3
  have hx := x_eq_estimatedX hα1 hξ2 hsub21
  have hinit := init_equation hratio12 hratio14 hx hα1 hd2 hd4
  exact ⟨z_eq_estimatedZ hα1 hξ2 hdenom hinit, hx, y_eq_estimatedY_of_pos hratio12 hα1 hy⟩

/-- **Parallel-Plane Three-Dimensional Optical RSS Localization**: when the UE plane is parallel to
the LED plane $y = 0$ ($\psi_{a,i} = \psi_{d,i}$) and LEDs $1$ and $2$ are not equidistant from the
UE ($d_{l,1} \ne d_{l,2}$), together with $\xi_2 \ne 0$ and `estZDenominator ≠ 0`, the closed-form
estimators `estimatedZ`, `estimatedX`, and `estimatedY` uniquely recover $(\hat{x}_u, \hat{y}_u,
\hat{z}_u)$. -/
theorem lemma_1_parallel_plane_localization
    {x_u_hat y_u_hat z_u_hat x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d_l1 d_l2 d_l3 d_l4 P_o P_r1 P_r2 P_r3 P_r4 m_l A_PD T_f n_c Ψ_max : ℝ}
    (hy : 0 < y_u_hat) (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0)
    (hd1 : 0 < d_l1) (hd2 : 0 < d_l2) (hd3 : 0 < d_l3) (hd4 : 0 < d_l4)
    (hyle1 : y_u_hat ≤ d_l1) (hyle2 : y_u_hat ≤ d_l2)
    (hyle3 : y_u_hat ≤ d_l3) (hyle4 : y_u_hat ≤ d_l4)
    (hfov1 : departureAngle y_u_hat 0 d_l1 ≤ Ψ_max)
    (hfov2 : departureAngle y_u_hat 0 d_l2 ≤ Ψ_max)
    (hfov3 : departureAngle y_u_hat 0 d_l3 ≤ Ψ_max)
    (hfov4 : departureAngle y_u_hat 0 d_l4 ≤ Ψ_max)
    (hPr1 : P_r1 = losReceivedPower
      (losChannelGain m_l A_PD T_f d_l1 (departureAngle y_u_hat 0 d_l1)
        (departureAngle y_u_hat 0 d_l1) n_c Ψ_max) P_o)
    (hPr2 : P_r2 = losReceivedPower
      (losChannelGain m_l A_PD T_f d_l2 (departureAngle y_u_hat 0 d_l2)
        (departureAngle y_u_hat 0 d_l2) n_c Ψ_max) P_o)
    (hPr3 : P_r3 = losReceivedPower
      (losChannelGain m_l A_PD T_f d_l3 (departureAngle y_u_hat 0 d_l3)
        (departureAngle y_u_hat 0 d_l3) n_c Ψ_max) P_o)
    (hPr4 : P_r4 = losReceivedPower
      (losChannelGain m_l A_PD T_f d_l4 (departureAngle y_u_hat 0 d_l4)
        (departureAngle y_u_hat 0 d_l4) n_c Ψ_max) P_o)
    (hrss1 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_1 0 z_1 m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2)
        (departureAngle y_u_hat 0 d_l1))
    (hrss2 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_2 0 z_2 m_l =
      rssCartesianRHS P_o P_r2 m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2)
        (departureAngle y_u_hat 0 d_l2))
    (hrss3 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_3 0 z_3 m_l =
      rssCartesianRHS P_o P_r3 m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2)
        (departureAngle y_u_hat 0 d_l3))
    (hrss4 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_4 0 z_4 m_l =
      rssCartesianRHS P_o P_r4 m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2)
        (departureAngle y_u_hat 0 d_l4))
    (hdist12 : d_l1 ≠ d_l2)
    (hξ2 : xi2 (alphaRatio P_r1 P_r2 (departureAngle y_u_hat 0 d_l1)
        (departureAngle y_u_hat 0 d_l2) m_l)
      (alphaRatio P_r1 P_r3 (departureAngle y_u_hat 0 d_l1)
        (departureAngle y_u_hat 0 d_l3) m_l) x_1 x_2 x_3 ≠ 0)
    (hdenom : estZDenominator
      (alphaRatio P_r1 P_r2 (departureAngle y_u_hat 0 d_l1)
        (departureAngle y_u_hat 0 d_l2) m_l)
      (alphaRatio P_r1 P_r4 (departureAngle y_u_hat 0 d_l1)
        (departureAngle y_u_hat 0 d_l4) m_l)
      (xi1 (alphaRatio P_r1 P_r2 (departureAngle y_u_hat 0 d_l1)
          (departureAngle y_u_hat 0 d_l2) m_l)
        (alphaRatio P_r1 P_r3 (departureAngle y_u_hat 0 d_l1)
          (departureAngle y_u_hat 0 d_l3) m_l) z_1 z_2 z_3)
      (xi2 (alphaRatio P_r1 P_r2 (departureAngle y_u_hat 0 d_l1)
          (departureAngle y_u_hat 0 d_l2) m_l)
        (alphaRatio P_r1 P_r3 (departureAngle y_u_hat 0 d_l1)
          (departureAngle y_u_hat 0 d_l3) m_l) x_1 x_2 x_3)
      x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0) :
    let ψ_1 := departureAngle y_u_hat 0 d_l1
    let ψ_2 := departureAngle y_u_hat 0 d_l2
    let ψ_3 := departureAngle y_u_hat 0 d_l3
    let ψ_4 := departureAngle y_u_hat 0 d_l4
    let α_1 := alphaRatio P_r1 P_r2 ψ_1 ψ_2 m_l
    let α_2 := alphaRatio P_r1 P_r3 ψ_1 ψ_3 m_l
    let α_3 := alphaRatio P_r1 P_r4 ψ_1 ψ_4 m_l
    z_u_hat =
        estimatedZ α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3) (xi2 α_1 α_2 x_1 x_2 x_3)
          (xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3) x_1 z_1 x_2 z_2 x_4 z_4 ∧
      x_u_hat =
        estimatedX (xi1 α_1 α_2 z_1 z_2 z_3) (xi2 α_1 α_2 x_1 x_2 x_3)
          (xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3) z_u_hat ∧
      y_u_hat = estimatedY α_1 x_u_hat z_u_hat x_1 z_1 x_2 z_2 := by
  intro ψ_1 ψ_2 ψ_3 ψ_4 α_1 α_2 α_3
  have habs : ∀ {d : ℝ}, 0 < d → y_u_hat ≤ d → |y_u_hat - 0| ≤ d := by
    intro d _ hle; rw [sub_zero, abs_of_pos hy]; exact hle
  have hcos1 : 0 < Real.cos ψ_1 := by
    dsimp [ψ_1]; rw [cos_departureAngle hd1 (habs hd1 hyle1), sub_zero]; exact div_pos hy hd1
  have hcos2 : 0 < Real.cos ψ_2 := by
    dsimp [ψ_2]; rw [cos_departureAngle hd2 (habs hd2 hyle2), sub_zero]; exact div_pos hy hd2
  have hcos3 : 0 < Real.cos ψ_3 := by
    dsimp [ψ_3]; rw [cos_departureAngle hd3 (habs hd3 hyle3), sub_zero]; exact div_pos hy hd3
  have hcos4 : 0 < Real.cos ψ_4 := by
    dsimp [ψ_4]; rw [cos_departureAngle hd4 (habs hd4 hyle4), sub_zero]; exact div_pos hy hd4
  have hgc_pos : 0 < n_c ^ 2 / Real.sin Ψ_max ^ 2 := by positivity
  have hPr_pos : ∀ {d : ℝ} (hd : 0 < d) (hfov : departureAngle y_u_hat 0 d ≤ Ψ_max)
      (hcos : 0 < Real.cos (departureAngle y_u_hat 0 d)),
      0 < losReceivedPower
        (losChannelGain m_l A_PD T_f d (departureAngle y_u_hat 0 d)
          (departureAngle y_u_hat 0 d) n_c Ψ_max) P_o := by
    intro d hd hfov hcos
    rw [losReceivedPower_def, losChannelGain_def]
    have hψ0 : 0 ≤ departureAngle y_u_hat 0 d := by
      rw [departureAngle_def]; exact Real.arccos_nonneg _
    rw [concentratorGain_of_mem_fov n_c Ψ_max (departureAngle y_u_hat 0 d) hψ0 hfov]
    have hrpow : 0 < Real.cos (departureAngle y_u_hat 0 d) ^ m_l := Real.rpow_pos_of_pos hcos m_l
    positivity
  have hP1 : 0 < P_r1 := hPr1 ▸ hPr_pos hd1 hfov1 hcos1
  have hP2 : 0 < P_r2 := hPr2 ▸ hPr_pos hd2 hfov2 hcos2
  have hP3 : 0 < P_r3 := hPr3 ▸ hPr_pos hd3 hfov3 hcos3
  have hP4 : 0 < P_r4 := hPr4 ▸ hPr_pos hd4 hfov4 hcos4
  have hcon1 : Real.cos ψ_1 / P_r1 ≠ Real.cos ψ_2 / P_r2 := by
    rw [hPr1, hPr2]
    exact (con1_iff_dist1 hPo hm1 hm2 hA hTf hy hd1 hd2 hyle1 hyle2 hfov1 hfov2 hnc hsin).mpr
      hdist12
  have hα1 : α_1 ≠ 1 := (alpha1_ne_one_iff_con1 hP1 hP2 hcos1 hcos2 hm2).mpr hcon1
  exact lemma_1_rss_localization hy hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc_pos
    hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1 hξ2 hdenom

/-- Under the parallel-plane LoS optical channel model on $y = 0$, if the squared Euclidean
distance $(x_u - x_i)^2 + y_u^2 + (z_u - z_i)^2$ equals $d_{l,i}^2 > 0$ with $y_u > 0$,
$y_u \le d_{l,i}$, $\psi_{d,i} \le \Psi_{\mathrm{max}}$, and $P_{r,i}$ equals the LoS received
power at distance $d_{l,i}$, then the planar Cartesian RSS equation
`rssCartesianLHS = rssCartesianRHS` holds automatically. -/
theorem rssCartesianLHS_zero_of_losReceivedPower
    {x_u y_u z_u x_i z_i d_li P_o P_ri m_l A_PD T_f n_c Ψ_max : ℝ}
    (hy : 0 < y_u) (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0)
    (hd : 0 < d_li) (hyle : y_u ≤ d_li)
    (hfov : departureAngle y_u 0 d_li ≤ Ψ_max)
    (hdist_sq : (x_u - x_i) ^ 2 + y_u ^ 2 + (z_u - z_i) ^ 2 = d_li ^ 2)
    (hPr : P_ri = losReceivedPower
      (losChannelGain m_l A_PD T_f d_li (departureAngle y_u 0 d_li)
        (departureAngle y_u 0 d_li) n_c Ψ_max) P_o) :
    rssCartesianLHS x_u y_u z_u x_i 0 z_i m_l =
      rssCartesianRHS P_o P_ri m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2)
        (departureAngle y_u 0 d_li) := by
  set ψ := departureAngle y_u 0 d_li
  have hψ0 : 0 ≤ ψ := by
    dsimp [ψ]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hgc_eq : concentratorGain n_c Ψ_max ψ = n_c ^ 2 / Real.sin Ψ_max ^ 2 :=
    concentratorGain_of_mem_fov n_c Ψ_max ψ hψ0 hfov
  have hgc_pos : 0 < concentratorGain n_c Ψ_max ψ :=
    concentratorGain_pos hψ0 hfov hnc hsin
  have habs : |y_u - 0| ≤ d_li := by
    rw [sub_zero, abs_of_pos hy]; exact hyle
  have hcos : 0 < Real.cos ψ := by
    dsimp [ψ]; rw [cos_departureAngle hd habs, sub_zero]; exact div_pos hy hd
  have hest_raw := @estimatedDistance_eq_actual_of_losPower
    P_o m_l A_PD d_li y_u 0 T_f ψ n_c Ψ_max
    hPo hm1 hm2 hA hTf hd (by linarith) (by linarith) hgc_pos hcos
  dsimp at hest_raw
  have hest : estimatedDistance P_o P_ri m_l A_PD y_u 0 T_f
      (n_c ^ 2 / Real.sin Ψ_max ^ 2) ψ = d_li := by
    rw [hPr, ← hgc_eq]; exact hest_raw
  have hPr_pos : 0 < P_ri := by
    rw [hPr, losReceivedPower_def, losChannelGain_def, hgc_eq]
    have hrpow : 0 < Real.cos ψ ^ m_l := Real.rpow_pos_of_pos hcos m_l
    positivity
  have hB : 0 ≤ P_o / P_ri * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f *
      (n_c ^ 2 / Real.sin Ψ_max ^ 2) * Real.cos ψ := by
    positivity
  have hdist : (x_u - x_i) ^ 2 + y_u ^ 2 + (z_u - z_i) ^ 2 =
      (estimatedDistance P_o P_ri m_l A_PD y_u 0 T_f
        (n_c ^ 2 / Real.sin Ψ_max ^ 2) ψ) ^ 2 := by
    rw [hdist_sq, hest]
  rw [rssCartesianLHS_zero]
  exact rssCartesianLHS_zero_eq_rssCartesianRHS hy hB hdist

end Papers.arxiv_2412_04989
