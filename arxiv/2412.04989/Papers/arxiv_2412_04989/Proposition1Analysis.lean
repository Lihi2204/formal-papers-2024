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

public import Papers.arxiv_2412_04989.PlanarLocalization
import Mathlib.Tactic.FinCases

/-!
# Proposition 1, Remark 3, and Repaired Planar 3D Localization

This module formalizes under standard Lean axioms the exact geometric and algebraic analysis
of Proposition 1 (`\label{geo1}`–`\label{geo3}`, `\label{geo01}`–`\label{geo03}`, lines 410–426)
and Remark 3 (lines 427–430) from *"Location-Driven Programmable Wireless Environments through
Light-emitting RIS (LeRIS)"* by D. Bozanis et al. (`arXiv:2412.04989v1`), building on the planar
concyclicity and coordinate-swap recovery framework in
`Papers.arxiv_2412_04989.PlanarLocalization`.

## Main declarations

* `incidenceCosine`, `incidenceCosine_def`, `incidenceCosine_eq_coords`,
  `cosine_ratio_eq_distance_ratio_of_parallel_x_axis`,
  `cosine_ratio_ne_distance_ratio_of_nx_ne_zero`:
  incidence-angle cosine $\cos(\psi_{a,i}) = \langle P_{\mathrm{LED}} - P_{\mathrm{UE}},
  \mathbf{n}\rangle / d_{l,i}$ and the exact cosine-ratio projection identity
  $\cos(\psi_{a,1}) / \cos(\psi_{a,i}) = d_{l,i} / d_{l,1}$ when the UE plane is parallel to the
  $x$-axis ($n_0 = 0$) and LEDs $L_1, L_i$ share $(y, z)$ coordinates.
* `alphaProp1Paper`, `alphaProp1Exact`, `alphaRatio_eq_alphaProp1Exact`,
  `proposition_1_alpha_repaired`, `remark_3_parallel_plane_alpha`,
  `lemma_1_parallel_plane_geometric_recovery`: comparison of the printed Proposition 1 power ratio
  $(P_{r,i} / P_{r,1})^{2 / (m_l + 1)}$ against the exact angle-free ratio
  $(P_{r,i} / P_{r,1})^{2 / (m_l + 3)}$, Remark 3 parallel-plane angle elimination
  ($\psi_{a,i} = \psi_{d,i}$), and full 3D coordinate recovery from LoS received optical powers.
* `proposition_1_exponent_counterexample`, `proposition_1_physical_exponent_counterexample`:
  explicit discrepancy and four-LED coordinate counterexamples showing that the printed exponent
  $2 / (m_l + 1)$ fails for $m_l = 2$, whereas the repaired exponent $2 / (m_l + 3)$ recovers $U$.
* `xi1_eq_zero_of_collinear_height`, `estZDenominator_zero_xi1_same_height`,
  `estZDenominator_eq_zero_of_collinear_height`, `collinear_height_rss_nonidentifiability`,
  `proposition_1_collinear_x_and_radial_recovery`, `proposition_1_planar_localization_repaired`:
  collinear same-height degeneracy (`estZDenominator = 0` when $z_1 = z_2 = z_3 = z_4$), physical
  non-identifiability across $z = z_{\mathrm{L}}$, partial $(x, \sqrt{y^2 + (z -
  z_{\mathrm{L}})^2})$
  recovery for three collinear LEDs, and the repaired full 3D recovery theorem for non-concyclic,
  non-collinear four-LED layouts.

## Source correspondence

* Section IV-B, Proposition 1 (`\label{geo1}`–`\label{geo3}`, `\label{geo01}`–`\label{geo03}`,
  lines 410–426): `incidenceCosine`, `cosine_ratio_eq_distance_ratio_of_parallel_x_axis`,
  `cosine_ratio_ne_distance_ratio_of_nx_ne_zero`, `alphaProp1Paper`, `alphaProp1Exact`,
  `alphaRatio_eq_alphaProp1Exact`, `proposition_1_alpha_repaired`,
  `proposition_1_exponent_counterexample`, `proposition_1_physical_exponent_counterexample`,
  `xi1_eq_zero_of_collinear_height`, `estZDenominator_zero_xi1_same_height`,
  `estZDenominator_eq_zero_of_collinear_height`, `collinear_height_rss_nonidentifiability`,
  `proposition_1_collinear_x_and_radial_recovery`, `proposition_1_planar_localization_repaired`.
* Section IV-B, Remark 3 (lines 427–430) and Lemma 1 (`\label{l1}`, lines 356–370) parallel-plane
  instantiation: `remark_3_parallel_plane_alpha`, `lemma_1_parallel_plane_geometric_recovery`.

## Source notes

* See `Papers/arxiv_2412_04989/README.md` (`## Formalization Notes`) for formal documentation
  of the Proposition 1 exponent $2/(m_l + 3)$ vs. $2/(m_l + 1)$
  (`proposition_1_exponent_counterexample`, `proposition_1_physical_exponent_counterexample`,
  `proposition_1_alpha_repaired`) and the collinear same-height degeneracy
  (`estZDenominator_eq_zero_of_collinear_height`, `collinear_height_rss_nonidentifiability`,
  `proposition_1_collinear_x_and_radial_recovery`, `proposition_1_planar_localization_repaired`).
-/

public section

namespace Papers.arxiv_2412_04989

/-! ### Section 3: Proposition 1, Remark 3, and Repaired Planar 3D Localization -/

/-- Cosine of the angle of incidence $\cos(\psi_{a,i}) = \langle P_{\mathrm{LED}} - P_{\mathrm{UE}},
\mathbf{n}\rangle / d_{l,i}$ at the photodiode with unit inward normal $\mathbf{n} \in
\mathbb{R}^3$. -/
noncomputable def incidenceCosine (P_LED P_UE n : Point3D) (d_l : ℝ) : ℝ :=
  inner ℝ (P_LED - P_UE) n / d_l

/-- Definitional unfolding of `incidenceCosine`. -/
theorem incidenceCosine_def (P_LED P_UE n : Point3D) (d_l : ℝ) :
    incidenceCosine P_LED P_UE n d_l = inner ℝ (P_LED - P_UE) n / d_l := by
  rfl

/-- Cartesian coordinate expansion of `incidenceCosine` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem incidenceCosine_eq_coords (P_LED P_UE n : Point3D) (d_l : ℝ) :
    incidenceCosine P_LED P_UE n d_l =
      ((P_LED 0 - P_UE 0) * n 0 + (P_LED 1 - P_UE 1) * n 1 +
        (P_LED 2 - P_UE 2) * n 2) / d_l := by
  rw [incidenceCosine_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, star_trivial]
  ring

/-- **Proposition 1 Cosine-Ratio Projection Identity (Equations `\label{geo01}`–`\label{geo03}`)**:
when the UE plane is parallel to the $x$-axis ($n_0 = 0$) and two LEDs $L_1$ and $L_i$ share the
same $y$ and $z$ coordinates, the ratio of incidence-angle cosines equals the inverse ratio of
Euclidean distances $d_{l,i} / d_{l,1}$. -/
theorem cosine_ratio_eq_distance_ratio_of_parallel_x_axis
    {L_1 L_i U n : Point3D} {d_l1 d_li : ℝ}
    (hnx : n 0 = 0) (hy : L_1 1 = L_i 1) (hz : L_1 2 = L_i 2)
    (hd1 : d_l1 ≠ 0) (hdi : d_li ≠ 0)
    (hinner : inner ℝ (L_1 - U) n ≠ 0) :
    incidenceCosine L_1 U n d_l1 / incidenceCosine L_i U n d_li = d_li / d_l1 := by
  rw [incidenceCosine_eq_coords, incidenceCosine_eq_coords]
  have h1 : (L_1 0 - U 0) * n 0 + (L_1 1 - U 1) * n 1 + (L_1 2 - U 2) * n 2 =
      (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2 := by rw [hnx, hy, hz]; ring
  have hi : (L_i 0 - U 0) * n 0 + (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2 =
      (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2 := by rw [hnx]; ring
  have hnum_ne : (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2 ≠ 0 := by
    intro h0; apply hinner
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, star_trivial]
    have hcomm : n 0 * (L_1 0 - U 0) + n 1 * (L_1 1 - U 1) + n 2 * (L_1 2 - U 2) =
        (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2 := by rw [hnx, hy, hz]; ring
    linarith only [hcomm, h0]
  rw [h1, hi]; field_simp

/-- Conversely, if two LEDs share $(y, z)$ coordinates with $x_1 \ne x_i$ and the UE normal has
$n_0 \ne 0$ (the UE plane is not parallel to the $x$-axis), then the incidence-angle cosine ratio
strictly differs from $d_{l,i} / d_{l,1}$. -/
theorem cosine_ratio_ne_distance_ratio_of_nx_ne_zero
    {L_1 L_i U n : Point3D} {d_l1 d_li : ℝ}
    (hx : L_1 0 ≠ L_i 0) (hy : L_1 1 = L_i 1) (hz : L_1 2 = L_i 2)
    (hnx : n 0 ≠ 0) (hd1 : d_l1 ≠ 0) (hdi : d_li ≠ 0)
    (hinner : inner ℝ (L_i - U) n ≠ 0) :
    incidenceCosine L_1 U n d_l1 / incidenceCosine L_i U n d_li ≠ d_li / d_l1 := by
  rw [incidenceCosine_eq_coords, incidenceCosine_eq_coords]
  set A := (L_1 0 - U 0) * n 0 + (L_1 1 - U 1) * n 1 + (L_1 2 - U 2) * n 2
  set B := (L_i 0 - U 0) * n 0 + (L_i 1 - U 1) * n 1 + (L_i 2 - U 2) * n 2
  have hB_ne : B ≠ 0 := by
    intro h0; apply hinner
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, star_trivial]
    have hcomm : n 0 * (L_i 0 - U 0) + n 1 * (L_i 1 - U 1) + n 2 * (L_i 2 - U 2) = B := by
      dsimp [B]; ring
    linarith only [hcomm, h0]
  have hAB : A ≠ B := by
    intro heq
    have hdiff : (L_1 0 - L_i 0) * n 0 = 0 := by
      dsimp [A, B] at heq; rw [hy, hz] at heq; linarith only [heq]
    exact mul_ne_zero (sub_ne_zero.mpr hx) hnx hdiff
  intro hdiv
  rw [div_div_div_eq] at hdiv
  have hcross := (div_eq_div_iff (mul_ne_zero hd1 hB_ne) hd1).mp hdiv
  have hcancel : (A - B) * (d_l1 * d_li) = 0 := by linarith only [hcross]
  exact mul_ne_zero (sub_ne_zero.mpr hAB) (mul_ne_zero hd1 hdi) hcancel

/-- The printed Proposition 1 power-ratio formula $(P_{r,i} / P_{r,1})^{2 / (m_l + 1)}$
(Equations `\label{geo1}`–`\label{geo3}`, `draft1.tex` lines 414–415). -/
noncomputable def alphaProp1Paper (P_r1 P_ri m_l : ℝ) : ℝ :=
  (P_ri / P_r1) ^ (2 / (m_l + 1))

/-- Definitional unfolding of `alphaProp1Paper`. -/
theorem alphaProp1Paper_def (P_r1 P_ri m_l : ℝ) :
    alphaProp1Paper P_r1 P_ri m_l = (P_ri / P_r1) ^ (2 / (m_l + 1)) := by
  rfl

/-- The exact angle-free power-ratio formula $(P_{r,i} / P_{r,1})^{2 / (m_l + 3)}$ obtained by
eliminating $\cos(\psi_{a,1}) / \cos(\psi_{a,i}) = d_{l,i} / d_{l,1} = \alpha_{i-1}^{-1/2}$. -/
noncomputable def alphaProp1Exact (P_r1 P_ri m_l : ℝ) : ℝ :=
  (P_ri / P_r1) ^ (2 / (m_l + 3))

/-- Definitional unfolding of `alphaProp1Exact`. -/
theorem alphaProp1Exact_def (P_r1 P_ri m_l : ℝ) :
    alphaProp1Exact P_r1 P_ri m_l = (P_ri / P_r1) ^ (2 / (m_l + 3)) := by
  rfl

/-- Algebraic elimination of the incidence-angle cosine ratio: whenever
$(d_{l,1} / d_{l,i})^2 = \alpha_{i-1}$ and $\cos(\psi_{a,1}) / \cos(\psi_{a,i}) = d_{l,i} /
d_{l,1}$,
the squared distance ratio equals `alphaProp1Exact P_r1 P_ri m_l` $= (P_{r,i} / P_{r,1})^{2 / (m_l +
  3)}$. -/
theorem alphaRatio_eq_alphaProp1Exact
    {P_r1 P_ri ψ_a1 ψ_ai m_l d_l1 d_li : ℝ}
    (hP1 : 0 < P_r1) (hPi : 0 < P_ri)
    (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai)
    (hm1 : 0 < m_l + 1) (hd1 : 0 < d_l1) (hdi : 0 < d_li)
    (hdist_sq : (d_l1 / d_li) ^ 2 = alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l)
    (hcos_rat : Real.cos ψ_a1 / Real.cos ψ_ai = d_li / d_l1) :
    alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l = alphaProp1Exact P_r1 P_ri m_l := by
  have hm2 : m_l + 2 ≠ 0 := by linarith only [hm1]
  have hm3 : m_l + 3 ≠ 0 := by linarith only [hm1]
  have hα_pos : 0 < alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l :=
    alphaRatio_pos hP1 hPi hcos1 hcosi m_l
  have hquot_pos : 0 < P_ri * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_ai) := by positivity
  have hpow1 : alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l ^ ((m_l + 2) / 2) =
      P_ri * Real.cos ψ_a1 / (P_r1 * Real.cos ψ_ai) := by
    rw [alphaRatio_def, ← Real.rpow_mul (le_of_lt hquot_pos)]
    have hexp : 2 / (m_l + 2) * ((m_l + 2) / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hdist_rpow : alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l ^ (-(1 / 2 : ℝ)) = d_li / d_l1 := by
    rw [← hdist_sq, ← Real.rpow_natCast (d_l1 / d_li) 2,
      ← Real.rpow_mul (le_of_lt (div_pos hd1 hdi))]
    have hexp : (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div]
  have hpow2 : alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l ^ ((m_l + 3) / 2) = P_ri / P_r1 := by
    have hsplit : (m_l + 3) / 2 = (m_l + 2) / 2 - -(1 / 2 : ℝ) := by ring
    rw [hsplit, Real.rpow_sub hα_pos, hpow1, hdist_rpow, ← hcos_rat]
    have hP1_ne := ne_of_gt hP1; have hcos1_ne := ne_of_gt hcos1; have hcosi_ne := ne_of_gt hcosi
    field_simp
  rw [alphaProp1Exact_def, ← hpow2, ← Real.rpow_mul (le_of_lt hα_pos)]
  have hexp : (m_l + 3) / 2 * (2 / (m_l + 3)) = 1 := by field_simp
  rw [hexp, Real.rpow_one]

/-- **Repaired Proposition 1 Power-Ratio Identity**: under the Cartesian RSS equations on $y = 0$
and the cosine-to-distance-ratio condition $\cos(\psi_{a,1}) / \cos(\psi_{a,i}) = d_{l,i} /
d_{l,1}$,
the squared distance ratio parameter $\alpha_{i-1}$ equals $(P_{r,i} / P_{r,1})^{2 / (m_l + 3)}$. -/
theorem proposition_1_alpha_repaired
    {x_u_hat y_u_hat z_u_hat x_1 z_1 x_i z_i d_l1 d_li : ℝ}
    {P_o P_r1 P_ri m_l A_PD T_f g_c_val ψ_a1 ψ_ai : ℝ}
    (hy : 0 < y_u_hat) (hPo : 0 < P_o) (hP1 : 0 < P_r1) (hPi : 0 < P_ri)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcosi : 0 < Real.cos ψ_ai)
    (hd1 : 0 < d_l1) (hdi : 0 < d_li)
    (hd1_sq : d_l1 ^ 2 = (x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2)
    (hdi_sq : d_li ^ 2 = (x_u_hat - x_i) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_i) ^ 2)
    (hrss1 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_1 0 z_1 m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrssi : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i 0 z_i m_l =
      rssCartesianRHS P_o P_ri m_l A_PD T_f g_c_val ψ_ai)
    (hcos_rat : Real.cos ψ_a1 / Real.cos ψ_ai = d_li / d_l1) :
    alphaRatio P_r1 P_ri ψ_a1 ψ_ai m_l = alphaProp1Exact P_r1 P_ri m_l := by
  have hsq := sq_dist_ratio_eq_alphaRatio hy hPo hP1 hPi hm1 hA hTf hgc hcos1 hcosi hrss1 hrssi
  rw [← hd1_sq, ← hdi_sq, ← div_pow] at hsq
  exact alphaRatio_eq_alphaProp1Exact hP1 hPi hcos1 hcosi hm1 hd1 hdi hsq hcos_rat

/-- **Remark 3 (Parallel-Plane Angle Elimination)**: when the UE plane is parallel to the LED
plane $y = 0$ ($\psi_{a,i} = \psi_{d,i}$ inside the photodiode field of view), $\alpha_{i-1}$
reduces directly to the angle-free power ratio `alphaProp1Exact P_r1 P_ri m_l` $= (P_{r,i} /
P_{r,1})^{2 / (m_l + 3)}$ and equals $(d_{l,1} / d_{l,i})^2$. -/
theorem remark_3_parallel_plane_alpha
    {P_o m_l A_PD T_f y_u_hat d_l1 d_li n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hy : 0 < y_u_hat)
    (hd1 : 0 < d_l1) (hdi : 0 < d_li)
    (hyle1 : y_u_hat ≤ d_l1) (hylei : y_u_hat ≤ d_li)
    (hfov1 : departureAngle y_u_hat 0 d_l1 ≤ Ψ_max)
    (hfovi : departureAngle y_u_hat 0 d_li ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    let ψ_1 := departureAngle y_u_hat 0 d_l1
    let ψ_i := departureAngle y_u_hat 0 d_li
    let P_r1 := losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o
    let P_ri := losReceivedPower (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o
    alphaRatio P_r1 P_ri ψ_1 ψ_i m_l = alphaProp1Exact P_r1 P_ri m_l ∧
      alphaProp1Exact P_r1 P_ri m_l = (d_l1 / d_li) ^ 2 := by
  intro ψ_1 ψ_i P_r1 P_ri
  have habs1 : |y_u_hat - 0| ≤ d_l1 := by rw [sub_zero, abs_of_pos hy]; exact hyle1
  have habsi : |y_u_hat - 0| ≤ d_li := by rw [sub_zero, abs_of_pos hy]; exact hylei
  have hcos1 : 0 < Real.cos ψ_1 := by
    dsimp [ψ_1]; rw [cos_departureAngle hd1 habs1, sub_zero]; exact div_pos hy hd1
  have hcosi : 0 < Real.cos ψ_i := by
    dsimp [ψ_i]; rw [cos_departureAngle hdi habsi, sub_zero]; exact div_pos hy hdi
  have hψ1_nonneg : 0 ≤ ψ_1 := by
    dsimp [ψ_1]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hψi_nonneg : 0 ≤ ψ_i := by
    dsimp [ψ_i]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hr1 := cos_div_losReceivedPower_eq hPo hm1 hA hTf hy hd1 hyle1
    (concentratorGain_pos hψ1_nonneg hfov1 hnc hsin) hcos1
  have hri := cos_div_losReceivedPower_eq hPo hm1 hA hTf hy hdi hylei
    (concentratorGain_pos hψi_nonneg hfovi hnc hsin) hcosi
  dsimp at hr1 hri
  change alphaRatio P_r1 P_ri ψ_1 ψ_i m_l = alphaProp1Exact P_r1 P_ri m_l ∧
    alphaProp1Exact P_r1 P_ri m_l = (d_l1 / d_li) ^ 2
  dsimp [P_r1, P_ri] at hr1 hri ⊢
  rw [concentratorGain_of_mem_fov n_c Ψ_max ψ_1 hψ1_nonneg hfov1] at hr1
  rw [concentratorGain_of_mem_fov n_c Ψ_max ψ_i hψi_nonneg hfovi] at hri
  have hPr1_pos : 0 < losReceivedPower
      (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o := by
    rw [losReceivedPower_def, losChannelGain_def,
      concentratorGain_of_mem_fov n_c Ψ_max ψ_1 hψ1_nonneg hfov1]
    have hrpow : 0 < Real.cos ψ_1 ^ m_l := Real.rpow_pos_of_pos hcos1 m_l; positivity
  have hPri_pos : 0 < losReceivedPower
      (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o := by
    rw [losReceivedPower_def, losChannelGain_def,
      concentratorGain_of_mem_fov n_c Ψ_max ψ_i hψi_nonneg hfovi]
    have hrpow : 0 < Real.cos ψ_i ^ m_l := Real.rpow_pos_of_pos hcosi m_l; positivity
  have hm2 : m_l + 2 ≠ 0 := by linarith only [hm1]
  have hdist_sq : (d_l1 / d_li) ^ 2 = alphaRatio
      (losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o)
      (losReceivedPower (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o)
      ψ_1 ψ_i m_l := by
    rw [alphaRatio_def]
    have hquot : losReceivedPower (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o *
        Real.cos ψ_1 /
        (losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o *
          Real.cos ψ_i) = (d_l1 / d_li) ^ (m_l + 2) := by
      have h1 : losReceivedPower (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o *
          Real.cos ψ_1 /
          (losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o *
            Real.cos ψ_i) =
          (Real.cos ψ_1 /
            losReceivedPower (losChannelGain m_l A_PD T_f d_l1 ψ_1 ψ_1 n_c Ψ_max) P_o) /
          (Real.cos ψ_i /
            losReceivedPower (losChannelGain m_l A_PD T_f d_li ψ_i ψ_i n_c Ψ_max) P_o) := by
        have hP1_ne := ne_of_gt hPr1_pos; have hPi_ne := ne_of_gt hPri_pos
        have hcosi_ne := ne_of_gt hcosi; field_simp
      rw [h1, hr1, hri]
      set K := 2 * Real.pi /
        ((m_l + 1) * A_PD * T_f * (n_c ^ 2 / Real.sin Ψ_max ^ 2) * P_o * y_u_hat ^ m_l)
      have hy_rpow : 0 < y_u_hat ^ m_l := Real.rpow_pos_of_pos hy m_l
      have hK_ne : K ≠ 0 := ne_of_gt (by positivity)
      rw [mul_div_mul_left _ _ hK_ne, ← Real.div_rpow (le_of_lt hd1) (le_of_lt hdi)]
    rw [hquot, ← Real.rpow_mul (le_of_lt (div_pos hd1 hdi)), mul_div_cancel₀ 2 hm2]
    norm_num
  have hcos_rat : Real.cos ψ_1 / Real.cos ψ_i = d_li / d_l1 := by
    dsimp [ψ_1, ψ_i]
    rw [cos_departureAngle hd1 habs1, cos_departureAngle hdi habsi]
    have hy_ne := ne_of_gt hy; have hd1_ne := ne_of_gt hd1; have hdi_ne := ne_of_gt hdi
    field_simp
  have hα := alphaRatio_eq_alphaProp1Exact hPr1_pos hPri_pos hcos1 hcosi hm1 hd1 hdi
    hdist_sq hcos_rat
  exact ⟨hα, hα.symm.trans hdist_sq.symm⟩

/-- **Full Parallel-Plane Geometric Lemma 1 Recovery**: when the UE plane is parallel to the LED
plane $y = 0$ ($\psi_{a,i} = \psi_{d,i}$ inside the photodiode field of view) and four LEDs
$L_1, L_2, L_3, L_4$ on $y = 0$ are neither concyclic nor collinear (`concyclicDet ≠ 0`) with
`euclideanDist U L_1 ≠ euclideanDist U L_2` and `U 1 > 0`, `rssRecoveredCoords` uniquely recovers
`U` from the measured LoS received optical powers $(P_{r,1}, P_{r,2}, P_{r,3}, P_{r,4})$ via the
angle-free power ratios `alphaProp1Exact`. -/
theorem lemma_1_parallel_plane_geometric_recovery
    {L_1 L_2 L_3 L_4 U : Point3D}
    {P_o m_l A_PD T_f n_c Ψ_max : ℝ}
    (hy1 : L_1 1 = 0) (hy2 : L_2 1 = 0) (hy3 : L_3 1 = 0) (hy4 : L_4 1 = 0)
    (hyU : 0 < U 1) (hPo : 0 < P_o) (hm1 : 0 < m_l + 1)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0)
    (hfov1 : departureAngle (U 1) 0 (euclideanDist U L_1) ≤ Ψ_max)
    (hfov2 : departureAngle (U 1) 0 (euclideanDist U L_2) ≤ Ψ_max)
    (hfov3 : departureAngle (U 1) 0 (euclideanDist U L_3) ≤ Ψ_max)
    (hfov4 : departureAngle (U 1) 0 (euclideanDist U L_4) ≤ Ψ_max)
    (hdet : concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2)
      (L_3 0) (L_3 2) (L_4 0) (L_4 2) ≠ 0)
    (hdist12 : euclideanDist U L_1 ≠ euclideanDist U L_2) :
    let d_1 := euclideanDist U L_1
    let d_2 := euclideanDist U L_2
    let d_3 := euclideanDist U L_3
    let d_4 := euclideanDist U L_4
    let P_r1 := losReceivedPower
      (losChannelGain m_l A_PD T_f d_1 (departureAngle (U 1) 0 d_1)
        (departureAngle (U 1) 0 d_1) n_c Ψ_max) P_o
    let P_r2 := losReceivedPower
      (losChannelGain m_l A_PD T_f d_2 (departureAngle (U 1) 0 d_2)
        (departureAngle (U 1) 0 d_2) n_c Ψ_max) P_o
    let P_r3 := losReceivedPower
      (losChannelGain m_l A_PD T_f d_3 (departureAngle (U 1) 0 d_3)
        (departureAngle (U 1) 0 d_3) n_c Ψ_max) P_o
    let P_r4 := losReceivedPower
      (losChannelGain m_l A_PD T_f d_4 (departureAngle (U 1) 0 d_4)
        (departureAngle (U 1) 0 d_4) n_c Ψ_max) P_o
    rssRecoveredCoords
      (alphaProp1Exact P_r1 P_r2 m_l)
      (alphaProp1Exact P_r1 P_r3 m_l)
      (alphaProp1Exact P_r1 P_r4 m_l)
      (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_3 0) (L_3 2) (L_4 0) (L_4 2) = U := by
  intro d_1 d_2 d_3 d_4 P_r1 P_r2 P_r3 P_r4
  have hgeom : ∀ (L : Point3D), L 1 = 0 →
      0 < euclideanDist U L ∧ U 1 ≤ euclideanDist U L ∧
      (U 0 - L 0) ^ 2 + U 1 ^ 2 + (U 2 - L 2) ^ 2 = euclideanDist U L ^ 2 := by
    intro L hLy
    have hsq : euclideanDist U L ^ 2 = (U 0 - L 0) ^ 2 + U 1 ^ 2 + (U 2 - L 2) ^ 2 := by
      rw [sq_euclideanDist, hLy, sub_zero]
    have hy2_pos : 0 < U 1 ^ 2 := sq_pos_of_pos hyU
    have h0 := sq_nonneg (U 0 - L 0); have h2 := sq_nonneg (U 2 - L 2)
    have hnn := euclideanDist_nonneg U L
    have hd_pos : 0 < euclideanDist U L := by nlinarith only [hnn, hsq, hy2_pos, h0, h2]
    have hdiff := sq_nonneg (euclideanDist U L - U 1)
    have hy_le : U 1 ≤ euclideanDist U L := by nlinarith only [hyU, hnn, hsq, h0, h2, hdiff]
    exact ⟨hd_pos, hy_le, hsq.symm⟩
  obtain ⟨hd1, hyle1, hsq1⟩ := hgeom L_1 hy1
  obtain ⟨hd2, hyle2, hsq2⟩ := hgeom L_2 hy2
  obtain ⟨hd3, hyle3, hsq3⟩ := hgeom L_3 hy3
  obtain ⟨hd4, hyle4, hsq4⟩ := hgeom L_4 hy4
  have hgc_pos : 0 < n_c ^ 2 / Real.sin Ψ_max ^ 2 := by positivity
  have hlink : ∀ {L : Point3D} {d : ℝ}, 0 < d → U 1 ≤ d →
      (U 0 - L 0) ^ 2 + U 1 ^ 2 + (U 2 - L 2) ^ 2 = d ^ 2 →
      departureAngle (U 1) 0 d ≤ Ψ_max →
      0 < Real.cos (departureAngle (U 1) 0 d) ∧
      0 < losReceivedPower
        (losChannelGain m_l A_PD T_f d (departureAngle (U 1) 0 d)
          (departureAngle (U 1) 0 d) n_c Ψ_max) P_o ∧
      rssCartesianLHS (U 0) (U 1) (U 2) (L 0) 0 (L 2) m_l =
        rssCartesianRHS P_o
          (losReceivedPower
            (losChannelGain m_l A_PD T_f d (departureAngle (U 1) 0 d)
              (departureAngle (U 1) 0 d) n_c Ψ_max) P_o)
          m_l A_PD T_f (n_c ^ 2 / Real.sin Ψ_max ^ 2) (departureAngle (U 1) 0 d) := by
    intro L d hd hyle hsq hfov
    have habs : |U 1 - 0| ≤ d := by rw [sub_zero, abs_of_pos hyU]; exact hyle
    have hcos : 0 < Real.cos (departureAngle (U 1) 0 d) := by
      rw [cos_departureAngle hd habs, sub_zero]; exact div_pos hyU hd
    have hψ0 : 0 ≤ departureAngle (U 1) 0 d := by
      rw [departureAngle_def]; exact Real.arccos_nonneg _
    have hPr_pos : 0 < losReceivedPower
        (losChannelGain m_l A_PD T_f d (departureAngle (U 1) 0 d)
          (departureAngle (U 1) 0 d) n_c Ψ_max) P_o := by
      rw [losReceivedPower_def, losChannelGain_def,
        concentratorGain_of_mem_fov n_c Ψ_max _ hψ0 hfov]
      have hrpow : 0 < Real.cos (departureAngle (U 1) 0 d) ^ m_l :=
        Real.rpow_pos_of_pos hcos m_l
      positivity
    refine ⟨hcos, hPr_pos, ?_⟩
    rw [rssCartesianLHS_zero]
    apply rssCartesianLHS_zero_eq_rssCartesianRHS hyU
    · have hP_ne := ne_of_gt hPr_pos; positivity
    · rw [hsq]; congr 1
      have hgc_eq := concentratorGain_of_mem_fov n_c Ψ_max (departureAngle (U 1) 0 d) hψ0 hfov
      have hest := estimatedDistance_eq_actual_of_losPower
        (P_o := P_o) (m_l := m_l) (A_PD := A_PD) (d_l := d) (y_u := U 1) (y_i := 0)
        (T_f := T_f) (ψ_a := departureAngle (U 1) 0 d) (n_c := n_c) (Ψ_max := Ψ_max)
        hPo hm1 (by linarith only [hm1]) hA hTf hd (by linarith only [hyU])
        (by linarith only [hyle]) (by rw [hgc_eq]; exact hgc_pos) hcos
      dsimp only at hest; rw [← hgc_eq]; exact hest.symm
  obtain ⟨hcos1, hP1, hrss1⟩ := hlink hd1 hyle1 hsq1 hfov1
  obtain ⟨hcos2, hP2, hrss2⟩ := hlink hd2 hyle2 hsq2 hfov2
  obtain ⟨hcos3, hP3, hrss3⟩ := hlink hd3 hyle3 hsq3 hfov3
  obtain ⟨hcos4, hP4, hrss4⟩ := hlink hd4 hyle4 hsq4 hfov4
  have hrem12 := remark_3_parallel_plane_alpha hPo hm1 hA hTf hyU hd1 hd2
    hyle1 hyle2 hfov1 hfov2 hnc hsin
  have hrem13 := remark_3_parallel_plane_alpha hPo hm1 hA hTf hyU hd1 hd3
    hyle1 hyle3 hfov1 hfov3 hnc hsin
  have hrem14 := remark_3_parallel_plane_alpha hPo hm1 hA hTf hyU hd1 hd4
    hyle1 hyle4 hfov1 hfov4 hnc hsin
  have hα1_ne : alphaRatio P_r1 P_r2 (departureAngle (U 1) 0 d_1)
      (departureAngle (U 1) 0 d_2) m_l ≠ 1 := by
    rw [hrem12.1, hrem12.2]; intro heq
    have hq_pos : 0 < d_1 / d_2 := div_pos hd1 hd2
    have h1 : d_1 / d_2 = 1 := by nlinarith only [hq_pos, heq]
    exact hdist12 ((div_eq_one_iff_eq (ne_of_gt hd2)).mp h1)
  have hrec := lemma_1_geometric_unique_recovery hyU hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc_pos
    hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1_ne hdet
  dsimp only at hrec
  rw [← hrem12.1, ← hrem13.1, ← hrem14.1, hrec, point3D_ext_iff]
  simp

/-- **Proposition 1 Exponent Discrepancy Counterexample (`draft1.tex` Equations `\label{geo1}`–
`\label{geo3}`)**: for the default Lambertian order $m_l = 2$ and any distinct positive received
powers $P_{r,1} \ne P_{r,2}$, the printed exponent $2 / (m_l + 1)$ disagrees with the exact
exponent $2 / (m_l + 3)$. -/
theorem proposition_1_exponent_counterexample
    {P_r1 P_r2 : ℝ} (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hne : P_r1 ≠ P_r2) :
    alphaProp1Paper P_r1 P_r2 2 ≠ alphaProp1Exact P_r1 P_r2 2 := by
  rw [alphaProp1Paper_def, alphaProp1Exact_def]
  have hq_pos : 0 < P_r2 / P_r1 := div_pos hP2 hP1
  have hq_ne : P_r2 / P_r1 ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq (ne_of_gt hP1)).mp h).symm
  intro heq
  have hexp := (Real.rpow_right_inj hq_pos hq_ne).mp heq
  norm_num at hexp

/-- **Proposition 1 Physical 4-LED Coordinate Counterexample**: on a concrete four-LED
configuration at $(0, 0, 0)$, $(5, 0, 0)$, $(0, 0, 9)$, and $(16, 0, 0)$ with $m_l = 2$ and UE
position $U = (0, 12, 0)$, evaluating the localization equations with the printed Proposition 1
exponent $2 / (m_l + 1)$ produces strictly wrong coordinates
$(\hat{x}_{\mathrm{paper}}, \hat{y}_{\mathrm{paper}}, \hat{z}_{\mathrm{paper}}) \ne (0, 12, 0)$
(and `rssRecoveredCoords ≠ U`), whereas the repaired exponent $2 / (m_l + 3)$ recovers $U$
exactly. -/
theorem proposition_1_physical_exponent_counterexample
    {P_o A_PD T_f n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hA : 0 < A_PD) (hTf : 0 < T_f)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) (hfov_max : Real.pi / 3 ≤ Ψ_max) :
    let L_1 : Point3D := point3D 0 0 0
    let L_2 : Point3D := point3D 5 0 0
    let L_3 : Point3D := point3D 0 0 9
    let L_4 : Point3D := point3D 16 0 0
    let U : Point3D := point3D 0 12 0
    let d_1 := euclideanDist U L_1
    let d_2 := euclideanDist U L_2
    let d_3 := euclideanDist U L_3
    let d_4 := euclideanDist U L_4
    let P_r1 := losReceivedPower
      (losChannelGain 2 A_PD T_f d_1 (departureAngle 12 0 d_1)
        (departureAngle 12 0 d_1) n_c Ψ_max) P_o
    let P_r2 := losReceivedPower
      (losChannelGain 2 A_PD T_f d_2 (departureAngle 12 0 d_2)
        (departureAngle 12 0 d_2) n_c Ψ_max) P_o
    let P_r3 := losReceivedPower
      (losChannelGain 2 A_PD T_f d_3 (departureAngle 12 0 d_3)
        (departureAngle 12 0 d_3) n_c Ψ_max) P_o
    let P_r4 := losReceivedPower
      (losChannelGain 2 A_PD T_f d_4 (departureAngle 12 0 d_4)
        (departureAngle 12 0 d_4) n_c Ψ_max) P_o
    let α_1p := alphaProp1Paper P_r1 P_r2 2
    let α_2p := alphaProp1Paper P_r1 P_r3 2
    let α_3p := alphaProp1Paper P_r1 P_r4 2
    let ξ_1p := xi1 α_1p α_2p 0 0 9
    let ξ_2p := xi2 α_1p α_2p 0 5 0
    let ξ_3p := xi3 α_1p α_2p 0 5 0 0 0 9
    let z_hat_paper := estimatedZ α_1p α_3p ξ_1p ξ_2p ξ_3p 0 0 5 0 16 0
    let x_hat_paper := estimatedX ξ_1p ξ_2p ξ_3p z_hat_paper
    let y_hat_paper := estimatedY α_1p x_hat_paper z_hat_paper 0 0 5 0
    point3D x_hat_paper y_hat_paper z_hat_paper ≠ U ∧
      rssRecoveredCoords α_1p α_2p α_3p 0 0 5 0 0 9 16 0 ≠ U ∧
      rssRecoveredCoords
        (alphaProp1Exact P_r1 P_r2 2)
        (alphaProp1Exact P_r1 P_r3 2)
        (alphaProp1Exact P_r1 P_r4 2)
        0 0 5 0 0 9 16 0 = U := by
  intro L_1 L_2 L_3 L_4 U d_1 d_2 d_3 d_4 P_r1 P_r2 P_r3 P_r4
    α_1p α_2p α_3p ξ_1p ξ_2p ξ_3p z_hat_paper x_hat_paper y_hat_paper
  have hd_calc : ∀ (x z r : ℝ), 0 ≤ r →
      (0 - x) ^ 2 + (12 - 0 : ℝ) ^ 2 + (0 - z) ^ 2 = r ^ 2 →
      euclideanDist U (point3D x 0 z) = r := by
    intro x z r hr hsq
    rw [euclideanDist_eq_sqrt]
    dsimp [U]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    rw [hsq, Real.sqrt_sq hr]
  have hd1 : d_1 = 12 := hd_calc 0 0 12 (by norm_num) (by norm_num)
  have hd2 : d_2 = 13 := hd_calc 5 0 13 (by norm_num) (by norm_num)
  have hd3 : d_3 = 15 := hd_calc 0 9 15 (by norm_num) (by norm_num)
  have hd4 : d_4 = 20 := hd_calc 16 0 20 (by norm_num) (by norm_num)
  have hang_le : ∀ {d : ℝ}, 12 ≤ d → d ≤ 24 → departureAngle 12 0 d ≤ Ψ_max := by
    intro d hd_ge hd_le; rw [departureAngle_def, sub_zero]
    have hcos_le : Real.cos (Real.pi / 3) ≤ 12 / d := by
      rw [Real.cos_pi_div_three, div_le_div_iff₀ two_pos (by linarith only [hd_ge])]
      linarith only [hd_le]
    calc
      Real.arccos (12 / d) ≤ Real.arccos (Real.cos (Real.pi / 3)) :=
        Real.arccos_le_arccos hcos_le
      _ = Real.pi / 3 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      _ ≤ Ψ_max := hfov_max
  have hyU : U 1 = 12 := by dsimp [U]; simp
  have hfov1 : departureAngle (U 1) 0 (euclideanDist U L_1) ≤ Ψ_max := by
    rw [hyU]; change departureAngle 12 0 d_1 ≤ Ψ_max; rw [hd1]; exact hang_le le_rfl (by norm_num)
  have hfov2 : departureAngle (U 1) 0 (euclideanDist U L_2) ≤ Ψ_max := by
    rw [hyU]; change departureAngle 12 0 d_2 ≤ Ψ_max
    rw [hd2]; exact hang_le (by norm_num) (by norm_num)
  have hfov3 : departureAngle (U 1) 0 (euclideanDist U L_3) ≤ Ψ_max := by
    rw [hyU]; change departureAngle 12 0 d_3 ≤ Ψ_max
    rw [hd3]; exact hang_le (by norm_num) (by norm_num)
  have hfov4 : departureAngle (U 1) 0 (euclideanDist U L_4) ≤ Ψ_max := by
    rw [hyU]; change departureAngle 12 0 d_4 ≤ Ψ_max
    rw [hd4]; exact hang_le (by norm_num) (by norm_num)
  have hdet : concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2)
      (L_3 0) (L_3 2) (L_4 0) (L_4 2) ≠ 0 := by
    rw [concyclicDet_eq]; dsimp [L_1, L_2, L_3, L_4]; simp; norm_num
  have hrec_exact : rssRecoveredCoords
      (alphaProp1Exact P_r1 P_r2 2) (alphaProp1Exact P_r1 P_r3 2)
      (alphaProp1Exact P_r1 P_r4 2) 0 0 5 0 0 9 16 0 = U := by
    have h := lemma_1_parallel_plane_geometric_recovery
      (L_1 := L_1) (L_2 := L_2) (L_3 := L_3) (L_4 := L_4) (U := U)
      (P_o := P_o) (m_l := 2) (A_PD := A_PD) (T_f := T_f) (n_c := n_c) (Ψ_max := Ψ_max)
      (by dsimp [L_1]; simp) (by dsimp [L_2]; simp)
      (by dsimp [L_3]; simp) (by dsimp [L_4]; simp)
      (by rw [hyU]; norm_num) hPo (by norm_num) hA hTf hnc hsin
      hfov1 hfov2 hfov3 hfov4 hdet (by change d_1 ≠ d_2; rw [hd1, hd2]; norm_num)
    dsimp only at h
    have hL : L_1 0 = 0 ∧ L_1 2 = 0 ∧ L_2 0 = 5 ∧ L_2 2 = 0 ∧
        L_3 0 = 0 ∧ L_3 2 = 9 ∧ L_4 0 = 16 ∧ L_4 2 = 0 := by
      dsimp [L_1, L_2, L_3, L_4]; simp
    rcases hL with ⟨h10, h12, h20, h22, h30, h32, h40, h42⟩
    rw [h10, h12, h20, h22, h30, h32, h40, h42, hyU] at h
    exact h
  have hrem12 := remark_3_parallel_plane_alpha (P_o := P_o) (m_l := 2) (A_PD := A_PD)
    (T_f := T_f) (y_u_hat := 12) (d_l1 := d_1) (d_li := d_2) (n_c := n_c) (Ψ_max := Ψ_max)
    hPo (by norm_num) hA hTf (by norm_num) (by rw [hd1]; norm_num) (by rw [hd2]; norm_num)
    (by rw [hd1]) (by rw [hd2]; norm_num)
    (by rw [hd1]; exact hang_le le_rfl (by norm_num))
    (by rw [hd2]; exact hang_le (by norm_num) (by norm_num)) hnc hsin
  have hPr_pos_of : ∀ {d : ℝ}, d = 12 ∨ d = 13 →
      0 < losReceivedPower
        (losChannelGain 2 A_PD T_f d (departureAngle 12 0 d)
          (departureAngle 12 0 d) n_c Ψ_max) P_o := by
    intro d hd_eq
    have hd_ge : 12 ≤ d := by rcases hd_eq with rfl | rfl <;> norm_num
    have hd_le : d ≤ 24 := by rcases hd_eq with rfl | rfl <;> norm_num
    rw [losReceivedPower_def, losChannelGain_def,
      concentratorGain_of_mem_fov n_c Ψ_max _
        (by rw [departureAngle_def]; exact Real.arccos_nonneg _) (hang_le hd_ge hd_le)]
    have hcos : 0 < Real.cos (departureAngle 12 0 d) := by
      rw [cos_departureAngle (by linarith only [hd_ge])
        (by rw [sub_zero, abs_of_pos (by norm_num)]; exact hd_ge)]
      positivity
    have hrpow : 0 < Real.cos (departureAngle 12 0 d) ^ (2 : ℝ) := Real.rpow_pos_of_pos hcos 2
    positivity
  have hP1_pos : 0 < P_r1 := hPr_pos_of (Or.inl hd1)
  have hP2_pos : 0 < P_r2 := hPr_pos_of (Or.inr hd2)
  have hP1_ne_P2 : P_r1 ≠ P_r2 := by
    intro heq
    have h2 : alphaProp1Exact P_r1 P_r2 2 = (d_1 / d_2) ^ 2 := hrem12.2
    rw [alphaProp1Exact_def, heq, div_self (ne_of_gt hP2_pos), Real.one_rpow, hd1, hd2] at h2
    norm_num at h2
  have hα_neq : α_1p ≠ alphaProp1Exact P_r1 P_r2 2 :=
    proposition_1_exponent_counterexample hP1_pos hP2_pos hP1_ne_P2
  have hα_exact_val : alphaProp1Exact P_r1 P_r2 2 = 144 / 169 := by
    have h2 : alphaProp1Exact P_r1 P_r2 2 = (d_1 / d_2) ^ 2 := hrem12.2
    rw [h2, hd1, hd2]; norm_num
  have h_no_y12 : ∀ (x_c z_c : ℝ),
      point3D x_c (estimatedY α_1p x_c z_c 0 0 5 0) z_c ≠ U := by
    intro x_c z_c heq
    have hx0 : x_c = 0 := by
      have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0; dsimp [U] at h0
      simp only [point3D_apply_zero] at h0; exact h0
    have hz0 : z_c = 0 := by
      have h2 := congr_fun (congr_arg WithLp.ofLp heq) 2; dsimp [U] at h2
      simp only [point3D_apply_two] at h2; exact h2
    have hy12 : estimatedY α_1p 0 0 0 0 5 0 = 12 := by
      have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
      dsimp [U] at h1; simp only [hx0, hz0, point3D_apply_one] at h1; exact h1
    rw [estimatedY_def, estimatedYSq_def] at hy12
    by_cases hα1 : α_1p = 1
    · rw [hα1] at hy12
      have h0 : (1 / (1 - 1) * ((0 - 0) ^ 2 + (0 - 0) ^ 2 -
          1 * ((0 - 5) ^ 2 + (0 - 0) ^ 2)) : ℝ) = 0 := by norm_num
      rw [h0, Real.sqrt_zero] at hy12; norm_num at hy12
    · have hnonneg : 0 ≤ 1 / (α_1p - 1) * ((0 - 0) ^ 2 + (0 - 0) ^ 2 -
          α_1p * ((0 - 5) ^ 2 + (0 - 0) ^ 2)) := by
        by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg)] at hy12; norm_num at hy12
      have hsq : 1 / (α_1p - 1) * ((0 - 0) ^ 2 + (0 - 0) ^ 2 -
          α_1p * ((0 - 5) ^ 2 + (0 - 0) ^ 2)) = 12 ^ 2 := by
        rw [← hy12, Real.sq_sqrt hnonneg]
      have hsub : α_1p - 1 ≠ 0 := sub_ne_zero.mpr hα1
      field_simp at hsq
      exact hα_neq ((by linarith only [hsq] : α_1p = 144 / 169).trans hα_exact_val.symm)
  refine ⟨h_no_y12 x_hat_paper z_hat_paper, ?_, hrec_exact⟩
  by_cases hξ2 : xi2 α_1p α_2p 0 5 0 ≠ 0
  · rw [rssRecoveredCoords_of_xi2_ne_zero hξ2]; exact h_no_y12 _ _
  · rw [rssRecoveredCoords_of_xi2_eq_zero (not_not.mp hξ2)]
    have h_swap_y : ∀ (x_c z_c : ℝ),
        estimatedY α_1p z_c x_c 0 0 0 5 = estimatedY α_1p x_c z_c 0 0 5 0 := by
      intro x_c z_c; rw [estimatedY_def, estimatedY_def, estimatedYSq_def, estimatedYSq_def]
      congr 1; ring
    dsimp only; rw [h_swap_y]; exact h_no_y12 _ _

/-- **Collinear Same-Height $\xi_1$ Degeneracy**: when the first three LEDs share the same height
$z_1 = z_2 = z_3 = z_{\mathrm{L}}$, the auxiliary coefficient $\xi_1$ vanishes identically. -/
theorem xi1_eq_zero_of_collinear_height (α_1 α_2 z_L : ℝ) :
    xi1 α_1 α_2 z_L z_L z_L = 0 := by
  rw [xi1_def]; ring

/-- When $\xi_1 = 0$ and LEDs $1, 2, 4$ share the same height $z_1 = z_2 = z_4 = z_{\mathrm{L}}$,
the denominator `estZDenominator` of Equation `\label{z}` vanishes identically. -/
theorem estZDenominator_zero_xi1_same_height (α_1 α_3 ξ_2 x_1 x_2 x_4 z_L : ℝ) :
    estZDenominator α_1 α_3 0 ξ_2 x_1 z_L x_2 z_L x_4 z_L = 0 := by
  rw [estZDenominator_def]; ring

/-- **Collinear Same-Height `estZDenominator` Degeneracy (Proposition 1)**: when all four LEDs on
$y = 0$ are placed at the same height $z_1 = z_2 = z_3 = z_4 = z_{\mathrm{L}}$, the denominator
`estZDenominator` of Equation `\label{z}` vanishes identically for all parameters. -/
theorem estZDenominator_eq_zero_of_collinear_height
    (α_1 α_2 α_3 x_1 x_2 x_3 x_4 z_L : ℝ) :
    estZDenominator α_1 α_3 (xi1 α_1 α_2 z_L z_L z_L)
      (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_L x_2 z_L x_4 z_L = 0 := by
  rw [xi1_eq_zero_of_collinear_height, estZDenominator_zero_xi1_same_height]

/-- **Collinear Same-Height Physical Non-Identifiability Counterexample**: four collinear LEDs
placed at $(x_i, 0, z_{\mathrm{L}})$ with $z_{\mathrm{L}} = 3/2$ cannot distinguish the two
distinct user positions $U = (6, 2, 2)$ and $U' = (6, 2, 1)$ reflected across $z = 3/2$:
$U \ne U'$, `estZDenominator = 0`, and all four LoS received powers $(P_{r,1}, P_{r,2}, P_{r,3},
P_{r,4})$ are identical for $U$ and $U'$ even when the UE plane is parallel to $y = 0$. -/
theorem collinear_height_rss_nonidentifiability
    (x_1 x_2 x_3 x_4 P_o m_l A_PD T_f n_c Ψ_max : ℝ) :
    let z_L : ℝ := 3 / 2
    let L_1 : Point3D := point3D x_1 0 z_L
    let L_2 : Point3D := point3D x_2 0 z_L
    let L_3 : Point3D := point3D x_3 0 z_L
    let L_4 : Point3D := point3D x_4 0 z_L
    let U : Point3D := point3D 6 2 2
    let U' : Point3D := point3D 6 2 1
    let P_r := fun (P L : Point3D) ↦
      let d := euclideanDist P L
      losReceivedPower
        (losChannelGain m_l A_PD T_f d (departureAngle (P 1) 0 d)
          (departureAngle (P 1) 0 d) n_c Ψ_max) P_o
    U ≠ U' ∧ 0 < U 1 ∧ 0 < U' 1 ∧
      Collinear ℝ
        ({WithLp.toLp 2 ![L_1 0, L_1 2], WithLp.toLp 2 ![L_2 0, L_2 2],
          WithLp.toLp 2 ![L_3 0, L_3 2], WithLp.toLp 2 ![L_4 0, L_4 2]} :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
      concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_3 0) (L_3 2) (L_4 0) (L_4 2) = 0 ∧
      (∀ α_1 α_2 α_3 : ℝ,
        estZDenominator α_1 α_3 (xi1 α_1 α_2 (L_1 2) (L_2 2) (L_3 2))
          (xi2 α_1 α_2 (L_1 0) (L_2 0) (L_3 0))
          (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2) = 0) ∧
      (P_r U L_1 = P_r U' L_1 ∧
       P_r U L_2 = P_r U' L_2 ∧
       P_r U L_3 = P_r U' L_3 ∧
       P_r U L_4 = P_r U' L_4) := by
  intro z_L L_1 L_2 L_3 L_4 U U' P_r
  have hU_ne : U ≠ U' := by
    intro h; have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    dsimp [U, U'] at h2; simp at h2
  have hcol : Collinear ℝ
      ({WithLp.toLp 2 ![L_1 0, L_1 2], WithLp.toLp 2 ![L_2 0, L_2 2],
        WithLp.toLp 2 ![L_3 0, L_3 2], WithLp.toLp 2 ![L_4 0, L_4 2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨WithLp.toLp 2 ![0, z_L], WithLp.toLp 2 ![1, 0], fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨x_1, ?_⟩; ext i; fin_cases i <;> dsimp [L_1] <;> simp
    · refine ⟨x_2, ?_⟩; ext i; fin_cases i <;> dsimp [L_2] <;> simp
    · refine ⟨x_3, ?_⟩; ext i; fin_cases i <;> dsimp [L_3] <;> simp
    · refine ⟨x_4, ?_⟩; ext i; fin_cases i <;> dsimp [L_4] <;> simp
  have hdet0 := concyclicDet_eq_zero_of_collinear hcol
  have hPr_eq : ∀ (x : ℝ), P_r U (point3D x 0 z_L) = P_r U' (point3D x 0 z_L) := by
    intro x
    have hdist : euclideanDist U (point3D x 0 z_L) = euclideanDist U' (point3D x 0 z_L) := by
      rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt]; congr 1
      dsimp [U, U', z_L]; simp; norm_num
    have hy : U 1 = U' 1 := by dsimp [U, U']; simp
    dsimp [P_r]; rw [hdist, hy]
  refine ⟨hU_ne, by dsimp [U]; simp, by dsimp [U']; simp, hcol, hdet0,
    fun α_1 α_2 α_3 ↦ by
      have hL : L_1 2 = z_L ∧ L_2 2 = z_L ∧ L_3 2 = z_L ∧ L_4 2 = z_L := by
        dsimp [L_1, L_2, L_3, L_4]; simp
      rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
      exact estZDenominator_eq_zero_of_collinear_height α_1 α_2 α_3
        (L_1 0) (L_2 0) (L_3 0) (L_4 0) z_L,
    ⟨hPr_eq x_1, hPr_eq x_2, hPr_eq x_3, hPr_eq x_4⟩⟩

/-- **Collinear Same-Height Axial and Radial Recovery**: when LEDs $1, 2, 3$ on $y = 0$ share the
same height $z_1 = z_2 = z_3 = z_{\mathrm{L}}$ with $\alpha_1 \ne 1$ and $\xi_2 \ne 0$, Equation
`\label{x}` directly recovers $\hat{x}_u = \xi_3 / \xi_2$ and Equation `\label{l}` evaluated at
$z = z_{\mathrm{L}}$ recovers the radial distance $\sqrt{\hat{y}_u^2 + (\hat{z}_u -
z_{\mathrm{L}})^2}$ (and recovers $\hat{y}_u$ when $\hat{z}_u = z_{\mathrm{L}}$). -/
theorem proposition_1_collinear_x_and_radial_recovery
    {x_u_hat y_u_hat z_u_hat x_1 x_2 x_3 z_L : ℝ}
    {P_o P_r1 P_r2 P_r3 m_l A_PD T_f g_c_val ψ_a1 ψ_a2 ψ_a3 : ℝ}
    (hy : 0 < y_u_hat) (hPo : 0 < P_o)
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hP3 : 0 < P_r3)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2) (hcos3 : 0 < Real.cos ψ_a3)
    (hrss1 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_1 0 z_L m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrss2 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_2 0 z_L m_l =
      rssCartesianRHS P_o P_r2 m_l A_PD T_f g_c_val ψ_a2)
    (hrss3 : rssCartesianLHS x_u_hat y_u_hat z_u_hat x_3 0 z_L m_l =
      rssCartesianRHS P_o P_r3 m_l A_PD T_f g_c_val ψ_a3)
    (hα1 : alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ 1)
    (hξ2 : xi2 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) x_1 x_2 x_3 ≠ 0) :
    let α_1 := alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l
    let α_2 := alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l
    let ξ_1 := xi1 α_1 α_2 z_L z_L z_L
    let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
    let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_L z_L z_L
    x_u_hat = estimatedX ξ_1 ξ_2 ξ_3 z_L ∧
      estimatedX ξ_1 ξ_2 ξ_3 z_L = ξ_3 / ξ_2 ∧
      Real.sqrt (y_u_hat ^ 2 + (z_u_hat - z_L) ^ 2) =
        estimatedY α_1 x_u_hat z_L x_1 z_L x_2 z_L := by
  intro α_1 α_2 ξ_1 ξ_2 ξ_3
  have hratio12 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP2 hm1 hA hTf hgc hcos1 hcos2 hrss1 hrss2
  have hratio13 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP3 hm1 hA hTf hgc hcos1 hcos3 hrss1 hrss3
  have hy2 : 0 < y_u_hat ^ 2 := sq_pos_of_pos hy
  have hd2 : (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_L) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg (x_u_hat - x_2), sq_nonneg (z_u_hat - z_L)])
  have hd3 : (x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_L) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg (x_u_hat - x_3), sq_nonneg (z_u_hat - z_L)])
  have hsub21 := sub2_1_equation hratio12 hratio13 hα1 hd2 hd3
  have hx := x_eq_estimatedX hα1 hξ2 hsub21
  have hξ1_0 : ξ_1 = 0 := xi1_eq_zero_of_collinear_height α_1 α_2 z_L
  have hx_simp : estimatedX ξ_1 ξ_2 ξ_3 z_L = ξ_3 / ξ_2 := by
    rw [estimatedX_def, hξ1_0]; ring
  have hx_eq : x_u_hat = estimatedX ξ_1 ξ_2 ξ_3 z_L := by
    dsimp only [ξ_1, ξ_2, ξ_3] at hξ1_0 ⊢
    rw [hx, estimatedX_def, estimatedX_def, hξ1_0]; ring
  have hy_sq := sq_y_eq_estimatedYSq hratio12 hα1 hd2
  have hrad_sq : y_u_hat ^ 2 + (z_u_hat - z_L) ^ 2 =
      estimatedYSq α_1 x_u_hat z_L x_1 z_L x_2 z_L := by
    rw [hy_sq, estimatedYSq_def, estimatedYSq_def]
    have hα1_sub : α_1 - 1 ≠ 0 := sub_ne_zero.mpr hα1
    field_simp; ring
  refine ⟨hx_eq, hx_simp, ?_⟩
  rw [estimatedY_def, ← hrad_sq]

/-- **Repaired Proposition 1 (Full Planar 3D Localization via Angle-Free Power Ratios)**: for four
non-concyclic, non-collinear LEDs $L_1, L_2, L_3, L_4$ on $y = 0$ (`concyclicDet ≠ 0`) and a UE at
$U$ with $U_1 > 0$ and `euclideanDist U L_1 ≠ euclideanDist U L_2` whose orientation satisfies the
incidence-angle cosine ratio condition $\cos(\psi_{a,1}) / \cos(\psi_{a,i}) =
\mathrm{euclideanDist}\; U\; L_i / \mathrm{euclideanDist}\; U\; L_1$ ($i = 2, 3, 4$, as when the
UE plane is parallel to the $x$-axis on equal-height pairs or parallel to $y = 0$), the squared
distance ratios equal `alphaProp1Exact P_r1 P_ri m_l` $= (P_{r,i} / P_{r,1})^{2 / (m_l + 3)}$ and
`rssRecoveredCoords` uniquely recovers $U$. -/
theorem proposition_1_planar_localization_repaired
    {L_1 L_2 L_3 L_4 U : Point3D}
    {P_o P_r1 P_r2 P_r3 P_r4 m_l A_PD T_f g_c_val ψ_a1 ψ_a2 ψ_a3 ψ_a4 : ℝ}
    (hy1 : L_1 1 = 0) (hy2 : L_2 1 = 0) (hy3 : L_3 1 = 0) (hy4 : L_4 1 = 0)
    (hyU : 0 < U 1) (hPo : 0 < P_o)
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hP3 : 0 < P_r3) (hP4 : 0 < P_r4)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2)
    (hcos3 : 0 < Real.cos ψ_a3) (hcos4 : 0 < Real.cos ψ_a4)
    (hrss1 : rssCartesianLHS (U 0) (U 1) (U 2) (L_1 0) 0 (L_1 2) m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrss2 : rssCartesianLHS (U 0) (U 1) (U 2) (L_2 0) 0 (L_2 2) m_l =
      rssCartesianRHS P_o P_r2 m_l A_PD T_f g_c_val ψ_a2)
    (hrss3 : rssCartesianLHS (U 0) (U 1) (U 2) (L_3 0) 0 (L_3 2) m_l =
      rssCartesianRHS P_o P_r3 m_l A_PD T_f g_c_val ψ_a3)
    (hrss4 : rssCartesianLHS (U 0) (U 1) (U 2) (L_4 0) 0 (L_4 2) m_l =
      rssCartesianRHS P_o P_r4 m_l A_PD T_f g_c_val ψ_a4)
    (hcos_rat12 : Real.cos ψ_a1 / Real.cos ψ_a2 =
      euclideanDist U L_2 / euclideanDist U L_1)
    (hcos_rat13 : Real.cos ψ_a1 / Real.cos ψ_a3 =
      euclideanDist U L_3 / euclideanDist U L_1)
    (hcos_rat14 : Real.cos ψ_a1 / Real.cos ψ_a4 =
      euclideanDist U L_4 / euclideanDist U L_1)
    (hdet : concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2)
      (L_3 0) (L_3 2) (L_4 0) (L_4 2) ≠ 0)
    (hdist12 : euclideanDist U L_1 ≠ euclideanDist U L_2) :
    alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l = alphaProp1Exact P_r1 P_r2 m_l ∧
      alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l = alphaProp1Exact P_r1 P_r3 m_l ∧
      alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l = alphaProp1Exact P_r1 P_r4 m_l ∧
      rssRecoveredCoords
        (alphaProp1Exact P_r1 P_r2 m_l)
        (alphaProp1Exact P_r1 P_r3 m_l)
        (alphaProp1Exact P_r1 P_r4 m_l)
        (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_3 0) (L_3 2) (L_4 0) (L_4 2) = U := by
  have hgeom : ∀ (L : Point3D), L 1 = 0 →
      0 < euclideanDist U L ∧
      euclideanDist U L ^ 2 = (U 0 - L 0) ^ 2 + U 1 ^ 2 + (U 2 - L 2) ^ 2 := by
    intro L hLy
    have hsq : euclideanDist U L ^ 2 = (U 0 - L 0) ^ 2 + U 1 ^ 2 + (U 2 - L 2) ^ 2 := by
      rw [sq_euclideanDist, hLy, sub_zero]
    have hy2_pos : 0 < U 1 ^ 2 := sq_pos_of_pos hyU
    have h0 := sq_nonneg (U 0 - L 0); have h2 := sq_nonneg (U 2 - L 2)
    have hnn := euclideanDist_nonneg U L
    have hd_pos : 0 < euclideanDist U L := by nlinarith only [hnn, hsq, hy2_pos, h0, h2]
    exact ⟨hd_pos, hsq⟩
  obtain ⟨hd1, hsq1⟩ := hgeom L_1 hy1
  obtain ⟨hd2, hsq2⟩ := hgeom L_2 hy2
  obtain ⟨hd3, hsq3⟩ := hgeom L_3 hy3
  obtain ⟨hd4, hsq4⟩ := hgeom L_4 hy4
  have hα1_eq := proposition_1_alpha_repaired hyU hPo hP1 hP2 hm1 hA hTf hgc
    hcos1 hcos2 hd1 hd2 hsq1 hsq2 hrss1 hrss2 hcos_rat12
  have hα2_eq := proposition_1_alpha_repaired hyU hPo hP1 hP3 hm1 hA hTf hgc
    hcos1 hcos3 hd1 hd3 hsq1 hsq3 hrss1 hrss3 hcos_rat13
  have hα3_eq := proposition_1_alpha_repaired hyU hPo hP1 hP4 hm1 hA hTf hgc
    hcos1 hcos4 hd1 hd4 hsq1 hsq4 hrss1 hrss4 hcos_rat14
  have hα1_ne : alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ 1 := by
    have hratio := sq_dist_ratio_eq_alphaRatio hyU hPo hP1 hP2 hm1 hA hTf hgc
      hcos1 hcos2 hrss1 hrss2
    rw [← hsq1, ← hsq2] at hratio
    intro heq
    rw [heq, div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt hd2))] at hratio
    have h1 : euclideanDist U L_1 = euclideanDist U L_2 := by
      nlinarith only [hd1, hd2, hratio]
    exact hdist12 h1
  have hrec := lemma_1_geometric_unique_recovery hyU hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
    hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1_ne hdet
  dsimp only at hrec
  refine ⟨hα1_eq, hα2_eq, hα3_eq, ?_⟩
  rw [← hα1_eq, ← hα2_eq, ← hα3_eq, hrec, point3D_ext_iff]
  simp

end Papers.arxiv_2412_04989

end
