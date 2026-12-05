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

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2412_04989.BeamSteering
public import Papers.arxiv_2412_04989.Localization
import Mathlib.Tactic.FinCases

/-!
# Concyclicity Geometry, Coordinate-Swap Recovery, and Lemma 1 Non-Identifiability

This module formalizes under standard Lean axioms the planar concyclicity and collinearity
determinant criterion for four coplanar LEDs, the Appendix A (`x ↔ z`) coordinate-swap estimator,
and complete geometric uniqueness and non-identifiability results for Lemma 1 from
*"Location-Driven Programmable Wireless Environments through Light-emitting RIS (LeRIS)"* by
D. Bozanis et al. (`arXiv:2412.04989v1`). The geometric and algebraic analysis of Proposition 1
and Remark 3 resides in `Papers.arxiv_2412_04989.Proposition1Analysis`.

## Main declarations

* `concyclicMatrix`, `concyclicDet`, `concyclicDet_eq`: $4 \times 4$ concyclicity and
  collinearity determinant for four LEDs $(x_i, 0, z_i)$ ($i = 1, 2, 3, 4$) on the plane $y = 0$,
  together with `estZDenominator_mul_dist_eq_concyclicDet`, `estZDenominator_eq_concyclicDet`,
  `concyclicDet_eq_zero_of_circle`, `concyclicDet_eq_zero_of_concyclic`,
  `concyclicDet_eq_zero_of_line`, `concyclicDet_eq_zero_of_collinear`,
  `estZDenominator_eq_zero_of_concyclic`, `estZDenominator_eq_zero_of_collinear`,
  `estZDenominator_ne_zero_of_dist_ne_and_concyclicDet_ne_zero`, and
  `xi2_ne_zero_or_xi1_ne_zero_of_estZDenominator_ne_zero`.
* `rssRecoveredCoords`, `lemma_1_rss_localization_swap`, `lemma_1_geometric_unique_recovery`,
  `lemma_1_concyclic_rss_nonidentifiability`: coordinate-swap recovery (`x ↔ z`, Appendix A
  line 1554), full geometric recovery whenever the four LEDs are neither concyclic nor collinear
  and $\alpha_1 \ne 1$, and an explicit four-LED unit-circle non-identifiability counterexample.
* `appendix_a_line1556_alpha3_eq_one_counterexample`,
  `appendix_a_line1556_alpha1_eq_alpha3_counterexample`,
  `appendix_a_con3_alpha2_eq_one_counterexample`: concrete configurations showing that none of
  $\alpha_3 \ne 1$, $\alpha_1 \ne \alpha_3$, or $\alpha_2 \ne 1$ is individually necessary for
  `estZDenominator ≠ 0` and unique coordinate recovery.

## Source correspondence

* Section IV-B, Lemma 1 (`\label{l1}`, lines 356–370) and Appendix A (lines 1472–1578):
  `concyclicMatrix`, `concyclicDet`, `estZDenominator_eq_concyclicDet`, `rssRecoveredCoords`,
  `lemma_1_rss_localization_swap`, `lemma_1_geometric_unique_recovery`,
  `lemma_1_concyclic_rss_nonidentifiability`, `appendix_a_line1556_alpha3_eq_one_counterexample`,
  `appendix_a_line1556_alpha1_eq_alpha3_counterexample`,
  `appendix_a_con3_alpha2_eq_one_counterexample`.
-/

public section

namespace Papers.arxiv_2412_04989

/-! ### Section 1: Concyclicity and Collinearity Determinant and Factorization -/

/-- The $4 \times 4$ concyclicity and collinearity matrix with rows
$[1, x_i, z_i, x_i^2 + z_i^2]$ for four LEDs $(x_i, 0, z_i)$ ($i = 1, 2, 3, 4$) on $y = 0$. -/
noncomputable def concyclicMatrix (x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, x_1, z_1, x_1 ^ 2 + z_1 ^ 2],
    ![1, x_2, z_2, x_2 ^ 2 + z_2 ^ 2],
    ![1, x_3, z_3, x_3 ^ 2 + z_3 ^ 2],
    ![1, x_4, z_4, x_4 ^ 2 + z_4 ^ 2]]

/-- Definitional unfolding of `concyclicMatrix`. -/
theorem concyclicMatrix_def (x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) :
    concyclicMatrix x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      ![![1, x_1, z_1, x_1 ^ 2 + z_1 ^ 2],
        ![1, x_2, z_2, x_2 ^ 2 + z_2 ^ 2],
        ![1, x_3, z_3, x_3 ^ 2 + z_3 ^ 2],
        ![1, x_4, z_4, x_4 ^ 2 + z_4 ^ 2]] := by
  rfl

/-- Determinant of `concyclicMatrix`: vanishes if and only if the four planar points
$(x_1, z_1), (x_2, z_2), (x_3, z_3), (x_4, z_4)$ lie on a common circle or a common line. -/
noncomputable def concyclicDet (x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) : ℝ :=
  (concyclicMatrix x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4).det

/-- Definitional unfolding of `concyclicDet`. -/
theorem concyclicDet_def (x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      (concyclicMatrix x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4).det := by
  rfl

/-- Explicit Laplace expansion of `concyclicDet` in terms of $2 \times 2$ area minors and squared
radial differences relative to $(x_1, z_1)$. -/
theorem concyclicDet_eq (x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      ((x_2 - x_1) * (z_3 - z_1) - (z_2 - z_1) * (x_3 - x_1)) *
        ((x_4 ^ 2 + z_4 ^ 2) - (x_1 ^ 2 + z_1 ^ 2)) -
      ((x_2 - x_1) * (z_4 - z_1) - (z_2 - z_1) * (x_4 - x_1)) *
        ((x_3 ^ 2 + z_3 ^ 2) - (x_1 ^ 2 + z_1 ^ 2)) +
      ((x_3 - x_1) * (z_4 - z_1) - (z_3 - z_1) * (x_4 - x_1)) *
        ((x_2 ^ 2 + z_2 ^ 2) - (x_1 ^ 2 + z_1 ^ 2)) := by
  rw [concyclicDet_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  have hM : ∀ i j : Fin 4, concyclicMatrix x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 i j =
      ![![1, x_1, z_1, x_1 ^ 2 + z_1 ^ 2], ![1, x_2, z_2, x_2 ^ 2 + z_2 ^ 2],
        ![1, x_3, z_3, x_3 ^ 2 + z_3 ^ 2], ![1, x_4, z_4, x_4 ^ 2 + z_4 ^ 2]] i j :=
    fun _ _ ↦ rfl
  simp only [Matrix.submatrix_apply, hM]
  norm_num [Fin.succAbove]
  ring

/-- Helper lemma clearing denominators in `xi1`. -/
private theorem d2_d3_mul_xi1 {d1_sq d2_sq d3_sq z_1 z_2 z_3 : ℝ}
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) :
    d2_sq * d3_sq * xi1 (d1_sq / d2_sq) (d1_sq / d3_sq) z_1 z_2 z_3 =
      2 * d1_sq * ((d3_sq - d1_sq) * (z_1 - z_2) + (d2_sq - d1_sq) * (z_3 - z_1)) := by
  rw [xi1_def]; field_simp; ring

/-- Helper lemma clearing denominators in `xi2`. -/
private theorem d2_d3_mul_xi2 {d1_sq d2_sq d3_sq x_1 x_2 x_3 : ℝ}
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) :
    d2_sq * d3_sq * xi2 (d1_sq / d2_sq) (d1_sq / d3_sq) x_1 x_2 x_3 =
      2 * d1_sq * ((d3_sq - d1_sq) * (x_2 - x_1) + (d2_sq - d1_sq) * (x_1 - x_3)) := by
  rw [xi2_def]; field_simp; ring

/-- Helper lemma clearing denominators in `estZDenominator` given scaled `A1`, `A2`. -/
private theorem clear_estZDenominator {d1_sq d2_sq d3_sq d4_sq ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ}
    (hd2_ne : d2_sq ≠ 0) (hd4_ne : d4_sq ≠ 0) :
    d2_sq ^ 2 * d3_sq * d4_sq *
        estZDenominator (d1_sq / d2_sq) (d1_sq / d4_sq) ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 =
      2 * d1_sq * (((d4_sq - d1_sq) - (d2_sq - d1_sq)) *
          ((d2_sq * d3_sq * ξ_1) * x_1 + (d2_sq * d3_sq * ξ_2) * z_1) -
        (d4_sq - d1_sq) *
          ((d2_sq * d3_sq * ξ_1) * x_2 + (d2_sq * d3_sq * ξ_2) * z_2) +
        (d2_sq - d1_sq) *
          ((d2_sq * d3_sq * ξ_1) * x_4 + (d2_sq * d3_sq * ξ_2) * z_4)) := by
  rw [estZDenominator_def]; field_simp; ring

/-- Cleared-denominator factorization of `estZDenominator` in terms of the squared distances
$d_k^2 = (x_u - x_k)^2 + y_u^2 + (z_u - z_k)^2$ ($k = 1, 2, 3, 4$) and `concyclicDet`: all
user-coordinate terms cancel identically, leaving
$4 d_1^4 (d_1^2 - d_2^2) \cdot \mathrm{concyclicDet}$. -/
theorem estZDenominator_mul_dist_eq_concyclicDet
    {x_u y_u z_u x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3 : ℝ}
    (hd1 : d1_sq = (x_u - x_1) ^ 2 + y_u ^ 2 + (z_u - z_1) ^ 2)
    (hd2 : d2_sq = (x_u - x_2) ^ 2 + y_u ^ 2 + (z_u - z_2) ^ 2)
    (hd3 : d3_sq = (x_u - x_3) ^ 2 + y_u ^ 2 + (z_u - z_3) ^ 2)
    (hd4 : d4_sq = (x_u - x_4) ^ 2 + y_u ^ 2 + (z_u - z_4) ^ 2)
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) (hd4_ne : d4_sq ≠ 0)
    (hα1 : α_1 = d1_sq / d2_sq)
    (hα2 : α_2 = d1_sq / d3_sq)
    (hα3 : α_3 = d1_sq / d4_sq) :
    d2_sq ^ 2 * d3_sq * d4_sq *
        estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
          (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 =
      4 * d1_sq ^ 2 * (d1_sq - d2_sq) *
        concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 := by
  have hδ2 : d2_sq - d1_sq =
      (x_2 ^ 2 + z_2 ^ 2 - (x_1 ^ 2 + z_1 ^ 2)) -
        2 * x_u * (x_2 - x_1) - 2 * z_u * (z_2 - z_1) := by rw [hd1, hd2]; ring
  have hδ3 : d3_sq - d1_sq =
      (x_3 ^ 2 + z_3 ^ 2 - (x_1 ^ 2 + z_1 ^ 2)) -
        2 * x_u * (x_3 - x_1) - 2 * z_u * (z_3 - z_1) := by rw [hd1, hd3]; ring
  have hδ4 : d4_sq - d1_sq =
      (x_4 ^ 2 + z_4 ^ 2 - (x_1 ^ 2 + z_1 ^ 2)) -
        2 * x_u * (x_4 - x_1) - 2 * z_u * (z_4 - z_1) := by rw [hd1, hd4]; ring
  have h12 : d1_sq - d2_sq = -(d2_sq - d1_sq) := by ring
  rw [hα1, hα2, hα3, clear_estZDenominator hd2_ne hd4_ne,
    d2_d3_mul_xi1 hd2_ne hd3_ne, d2_d3_mul_xi2 hd2_ne hd3_ne, concyclicDet_eq,
    h12, hδ2, hδ3, hδ4]
  ring

/-- Rational factorization of `estZDenominator` in terms of `concyclicDet`. -/
theorem estZDenominator_eq_concyclicDet
    {x_u y_u z_u x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3 : ℝ}
    (hd1 : d1_sq = (x_u - x_1) ^ 2 + y_u ^ 2 + (z_u - z_1) ^ 2)
    (hd2 : d2_sq = (x_u - x_2) ^ 2 + y_u ^ 2 + (z_u - z_2) ^ 2)
    (hd3 : d3_sq = (x_u - x_3) ^ 2 + y_u ^ 2 + (z_u - z_3) ^ 2)
    (hd4 : d4_sq = (x_u - x_4) ^ 2 + y_u ^ 2 + (z_u - z_4) ^ 2)
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) (hd4_ne : d4_sq ≠ 0)
    (hα1 : α_1 = d1_sq / d2_sq)
    (hα2 : α_2 = d1_sq / d3_sq)
    (hα3 : α_3 = d1_sq / d4_sq) :
    estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
        (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 =
      4 * d1_sq ^ 2 * (d1_sq - d2_sq) *
        concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 /
        (d2_sq ^ 2 * d3_sq * d4_sq) := by
  have hprod_ne : d2_sq ^ 2 * d3_sq * d4_sq ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd2_ne) hd3_ne) hd4_ne
  rw [eq_div_iff hprod_ne, mul_comm]
  exact estZDenominator_mul_dist_eq_concyclicDet
    hd1 hd2 hd3 hd4 hd2_ne hd3_ne hd4_ne hα1 hα2 hα3

/-- If four planar points $(x_i, z_i)$ ($i = 1, 2, 3, 4$) lie on a circle centered at $(c_x, c_z)$
with squared radius $r^2$, then `concyclicDet` vanishes. -/
theorem concyclicDet_eq_zero_of_circle
    {x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 c_x c_z r_sq : ℝ}
    (h1 : (x_1 - c_x) ^ 2 + (z_1 - c_z) ^ 2 = r_sq)
    (h2 : (x_2 - c_x) ^ 2 + (z_2 - c_z) ^ 2 = r_sq)
    (h3 : (x_3 - c_x) ^ 2 + (z_3 - c_z) ^ 2 = r_sq)
    (h4 : (x_4 - c_x) ^ 2 + (z_4 - c_z) ^ 2 = r_sq) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 = 0 := by
  have hs1 : x_1 ^ 2 + z_1 ^ 2 = r_sq - c_x ^ 2 - c_z ^ 2 + 2 * c_x * x_1 + 2 * c_z * z_1 := by
    linarith
  have hs2 : x_2 ^ 2 + z_2 ^ 2 = r_sq - c_x ^ 2 - c_z ^ 2 + 2 * c_x * x_2 + 2 * c_z * z_2 := by
    linarith
  have hs3 : x_3 ^ 2 + z_3 ^ 2 = r_sq - c_x ^ 2 - c_z ^ 2 + 2 * c_x * x_3 + 2 * c_z * z_3 := by
    linarith
  have hs4 : x_4 ^ 2 + z_4 ^ 2 = r_sq - c_x ^ 2 - c_z ^ 2 + 2 * c_x * x_4 + 2 * c_z * z_4 := by
    linarith
  rw [concyclicDet_eq, hs1, hs2, hs3, hs4]
  ring

/-- Helper lemma: squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)` from `![x, z]` to `c`. -/
private theorem sq_dist_fin2_eq {x z : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : dist (WithLp.toLp 2 ![x, z]) c = r) :
    (x - c 0) ^ 2 + (z - c 1) ^ 2 = r ^ 2 := by
  have hsq : dist (WithLp.toLp 2 ![x, z]) c ^ 2 = r ^ 2 := by rw [h]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
  simpa [Real.dist_eq, sq_abs] using hsq

/-- If four points `WithLp.toLp 2 ![x_i, z_i] : EuclideanSpace ℝ (Fin 2)` ($i = 1, 2, 3, 4$) are
concyclic in the sense of `EuclideanGeometry.Concyclic`, then `concyclicDet` vanishes. -/
theorem concyclicDet_eq_zero_of_concyclic
    {x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    (hconc : EuclideanGeometry.Concyclic
      ({WithLp.toLp 2 ![x_1, z_1], WithLp.toLp 2 ![x_2, z_2],
        WithLp.toLp 2 ![x_3, z_3], WithLp.toLp 2 ![x_4, z_4]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 = 0 := by
  rcases (EuclideanGeometry.cospherical_def _).mp hconc.Cospherical with ⟨c, r, hc⟩
  exact concyclicDet_eq_zero_of_circle
    (sq_dist_fin2_eq (hc _ (by simp))) (sq_dist_fin2_eq (hc _ (by simp)))
    (sq_dist_fin2_eq (hc _ (by simp))) (sq_dist_fin2_eq (hc _ (by simp)))

/-- If four planar points $(x_i, z_i)$ ($i = 1, 2, 3, 4$) lie on an affine line $a x + b z + c = 0$
with $(a, b) \ne (0, 0)$, then `concyclicDet` vanishes. -/
theorem concyclicDet_eq_zero_of_line
    {x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 a b c : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : a * x_1 + b * z_1 + c = 0)
    (h2 : a * x_2 + b * z_2 + c = 0)
    (h3 : a * x_3 + b * z_3 + c = 0)
    (h4 : a * x_4 + b * z_4 + c = 0) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 = 0 := by
  rw [concyclicDet_eq]
  rcases hab with ha | hb
  · have hx1 : x_1 = -(b * z_1 + c) / a := by rw [eq_div_iff ha]; linarith
    have hx2 : x_2 = -(b * z_2 + c) / a := by rw [eq_div_iff ha]; linarith
    have hx3 : x_3 = -(b * z_3 + c) / a := by rw [eq_div_iff ha]; linarith
    have hx4 : x_4 = -(b * z_4 + c) / a := by rw [eq_div_iff ha]; linarith
    rw [hx1, hx2, hx3, hx4]; field_simp; ring
  · have hz1 : z_1 = -(a * x_1 + c) / b := by rw [eq_div_iff hb]; linarith
    have hz2 : z_2 = -(a * x_2 + c) / b := by rw [eq_div_iff hb]; linarith
    have hz3 : z_3 = -(a * x_3 + c) / b := by rw [eq_div_iff hb]; linarith
    have hz4 : z_4 = -(a * x_4 + c) / b := by rw [eq_div_iff hb]; linarith
    rw [hz1, hz2, hz3, hz4]; field_simp; ring

/-- If four points `WithLp.toLp 2 ![x_i, z_i] : EuclideanSpace ℝ (Fin 2)` ($i = 1, 2, 3, 4$) are
collinear in the sense of `Collinear ℝ`, then `concyclicDet` vanishes. -/
theorem concyclicDet_eq_zero_of_collinear
    {x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    (hcol : Collinear ℝ
      ({WithLp.toLp 2 ![x_1, z_1], WithLp.toLp 2 ![x_2, z_2],
        WithLp.toLp 2 ![x_3, z_3], WithLp.toLp 2 ![x_4, z_4]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 = 0 := by
  rcases (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol with ⟨p_0, v, hp⟩
  rcases hp (WithLp.toLp 2 ![x_1, z_1]) (by simp) with ⟨r_1, hr1⟩
  rcases hp (WithLp.toLp 2 ![x_2, z_2]) (by simp) with ⟨r_2, hr2⟩
  rcases hp (WithLp.toLp 2 ![x_3, z_3]) (by simp) with ⟨r_3, hr3⟩
  rcases hp (WithLp.toLp 2 ![x_4, z_4]) (by simp) with ⟨r_4, hr4⟩
  have hx1 : x_1 = r_1 * v 0 + p_0 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hr1) 0
  have hz1 : z_1 = r_1 * v 1 + p_0 1 := by simpa using congr_fun (congr_arg WithLp.ofLp hr1) 1
  have hx2 : x_2 = r_2 * v 0 + p_0 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hr2) 0
  have hz2 : z_2 = r_2 * v 1 + p_0 1 := by simpa using congr_fun (congr_arg WithLp.ofLp hr2) 1
  have hx3 : x_3 = r_3 * v 0 + p_0 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hr3) 0
  have hz3 : z_3 = r_3 * v 1 + p_0 1 := by simpa using congr_fun (congr_arg WithLp.ofLp hr3) 1
  have hx4 : x_4 = r_4 * v 0 + p_0 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hr4) 0
  have hz4 : z_4 = r_4 * v 1 + p_0 1 := by simpa using congr_fun (congr_arg WithLp.ofLp hr4) 1
  rw [concyclicDet_eq, hx1, hz1, hx2, hz2, hx3, hz3, hx4, hz4]
  ring

/-- Whenever the four LED projections on $y = 0$ are concyclic, the denominator `estZDenominator`
of Equation `\label{z}` vanishes identically. -/
theorem estZDenominator_eq_zero_of_concyclic
    {x_u y_u z_u x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3 : ℝ}
    (hd1 : d1_sq = (x_u - x_1) ^ 2 + y_u ^ 2 + (z_u - z_1) ^ 2)
    (hd2 : d2_sq = (x_u - x_2) ^ 2 + y_u ^ 2 + (z_u - z_2) ^ 2)
    (hd3 : d3_sq = (x_u - x_3) ^ 2 + y_u ^ 2 + (z_u - z_3) ^ 2)
    (hd4 : d4_sq = (x_u - x_4) ^ 2 + y_u ^ 2 + (z_u - z_4) ^ 2)
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) (hd4_ne : d4_sq ≠ 0)
    (hα1 : α_1 = d1_sq / d2_sq)
    (hα2 : α_2 = d1_sq / d3_sq)
    (hα3 : α_3 = d1_sq / d4_sq)
    (hconc : EuclideanGeometry.Concyclic
      ({WithLp.toLp 2 ![x_1, z_1], WithLp.toLp 2 ![x_2, z_2],
        WithLp.toLp 2 ![x_3, z_3], WithLp.toLp 2 ![x_4, z_4]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
      (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 = 0 := by
  rw [estZDenominator_eq_concyclicDet hd1 hd2 hd3 hd4 hd2_ne hd3_ne hd4_ne hα1 hα2 hα3,
    concyclicDet_eq_zero_of_concyclic hconc]
  ring

/-- Whenever the four LED projections on $y = 0$ are collinear, the denominator `estZDenominator`
of Equation `\label{z}` vanishes identically. -/
theorem estZDenominator_eq_zero_of_collinear
    {x_u y_u z_u x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3 : ℝ}
    (hd1 : d1_sq = (x_u - x_1) ^ 2 + y_u ^ 2 + (z_u - z_1) ^ 2)
    (hd2 : d2_sq = (x_u - x_2) ^ 2 + y_u ^ 2 + (z_u - z_2) ^ 2)
    (hd3 : d3_sq = (x_u - x_3) ^ 2 + y_u ^ 2 + (z_u - z_3) ^ 2)
    (hd4 : d4_sq = (x_u - x_4) ^ 2 + y_u ^ 2 + (z_u - z_4) ^ 2)
    (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) (hd4_ne : d4_sq ≠ 0)
    (hα1 : α_1 = d1_sq / d2_sq)
    (hα2 : α_2 = d1_sq / d3_sq)
    (hα3 : α_3 = d1_sq / d4_sq)
    (hcol : Collinear ℝ
      ({WithLp.toLp 2 ![x_1, z_1], WithLp.toLp 2 ![x_2, z_2],
        WithLp.toLp 2 ![x_3, z_3], WithLp.toLp 2 ![x_4, z_4]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
      (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 = 0 := by
  rw [estZDenominator_eq_concyclicDet hd1 hd2 hd3 hd4 hd2_ne hd3_ne hd4_ne hα1 hα2 hα3,
    concyclicDet_eq_zero_of_collinear hcol]
  ring

/-- Conversely, whenever $d_1^2 \ne 0$, $d_1^2 \ne d_2^2$ ($\alpha_1 \ne 1$), and
`concyclicDet ≠ 0` (the four LEDs on $y = 0$ are neither concyclic nor collinear), the denominator
`estZDenominator` of Equation `\label{z}` is strictly non-zero. -/
theorem estZDenominator_ne_zero_of_dist_ne_and_concyclicDet_ne_zero
    {x_u y_u z_u x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3 : ℝ}
    (hd1 : d1_sq = (x_u - x_1) ^ 2 + y_u ^ 2 + (z_u - z_1) ^ 2)
    (hd2 : d2_sq = (x_u - x_2) ^ 2 + y_u ^ 2 + (z_u - z_2) ^ 2)
    (hd3 : d3_sq = (x_u - x_3) ^ 2 + y_u ^ 2 + (z_u - z_3) ^ 2)
    (hd4 : d4_sq = (x_u - x_4) ^ 2 + y_u ^ 2 + (z_u - z_4) ^ 2)
    (hd1_ne : d1_sq ≠ 0) (hd2_ne : d2_sq ≠ 0) (hd3_ne : d3_sq ≠ 0) (hd4_ne : d4_sq ≠ 0)
    (hα1 : α_1 = d1_sq / d2_sq)
    (hα2 : α_2 = d1_sq / d3_sq)
    (hα3 : α_3 = d1_sq / d4_sq)
    (hdist12 : d1_sq ≠ d2_sq)
    (hdet : concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 ≠ 0) :
    estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
      (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0 := by
  intro hzero
  have hfac := estZDenominator_mul_dist_eq_concyclicDet
    hd1 hd2 hd3 hd4 hd2_ne hd3_ne hd4_ne hα1 hα2 hα3
  rw [hzero, mul_zero] at hfac
  have hrhs_ne : 4 * d1_sq ^ 2 * (d1_sq - d2_sq) *
      concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd1_ne))
      (sub_ne_zero.mpr hdist12)) hdet
  exact hrhs_ne hfac.symm

/-- Because `estZDenominator` is homogeneous linear in $(\xi_1, \xi_2)$, a non-zero
`estZDenominator` guarantees that at least one of $\xi_2$ or $\xi_1$ is non-zero. -/
theorem xi2_ne_zero_or_xi1_ne_zero_of_estZDenominator_ne_zero
    {α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 : ℝ}
    (hdenom : estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0) :
    ξ_2 ≠ 0 ∨ ξ_1 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h2, h1⟩
  apply hdenom
  rw [estZDenominator_def, h1, h2]
  ring

/-! ### Section 2: Appendix A Line 1554 `x ↔ z` Coordinate Swap and Geometric Lemma 1 -/

/-- Full planar RSS 3D position recovery operator incorporating the Appendix A (`draft1.tex` line
1554) coordinate swap $(x \leftrightarrow z)$: when $\xi_2 \ne 0$, it evaluates
$(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ via `estimatedZ`, `estimatedX`, and `estimatedY`; when
$\xi_2 = 0$, it solves Equation `\label{sub2.1}` for $\hat{z}_u$ in terms of $\hat{x}_u$ by
exchanging $x_i \leftrightarrow z_i$. -/
noncomputable def rssRecoveredCoords (α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) : Point3D :=
  if xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0 then
    let ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
    let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
    let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
    let z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4
    let x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
    let y_hat := estimatedY α_1 x_hat z_hat x_1 z_1 x_2 z_2
    point3D x_hat y_hat z_hat
  else
    let ξ_1' := xi1 α_1 α_2 x_1 x_2 x_3
    let ξ_2' := xi2 α_1 α_2 z_1 z_2 z_3
    let ξ_3' := xi3 α_1 α_2 z_1 z_2 z_3 x_1 x_2 x_3
    let x_hat := estimatedZ α_1 α_3 ξ_1' ξ_2' ξ_3' z_1 x_1 z_2 x_2 z_4 x_4
    let z_hat := estimatedX ξ_1' ξ_2' ξ_3' x_hat
    let y_hat := estimatedY α_1 z_hat x_hat z_1 x_1 z_2 x_2
    point3D x_hat y_hat z_hat

/-- Definitional unfolding of `rssRecoveredCoords`. -/
theorem rssRecoveredCoords_def (α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ) :
    rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      if xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0 then
        let ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
        let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
        let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
        let z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4
        let x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
        let y_hat := estimatedY α_1 x_hat z_hat x_1 z_1 x_2 z_2
        point3D x_hat y_hat z_hat
      else
        let ξ_1' := xi1 α_1 α_2 x_1 x_2 x_3
        let ξ_2' := xi2 α_1 α_2 z_1 z_2 z_3
        let ξ_3' := xi3 α_1 α_2 z_1 z_2 z_3 x_1 x_2 x_3
        let x_hat := estimatedZ α_1 α_3 ξ_1' ξ_2' ξ_3' z_1 x_1 z_2 x_2 z_4 x_4
        let z_hat := estimatedX ξ_1' ξ_2' ξ_3' x_hat
        let y_hat := estimatedY α_1 z_hat x_hat z_1 x_1 z_2 x_2
        point3D x_hat y_hat z_hat := by
  rfl

/-- Evaluation of `rssRecoveredCoords` in the primary branch $\xi_2 \ne 0$. -/
theorem rssRecoveredCoords_of_xi2_ne_zero
    {α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    (hξ2 : xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0) :
    rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      let ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
      let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
      let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
      let z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4
      let x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
      let y_hat := estimatedY α_1 x_hat z_hat x_1 z_1 x_2 z_2
      point3D x_hat y_hat z_hat := by
  rw [rssRecoveredCoords_def]; split_ifs; rfl

/-- Evaluation of `rssRecoveredCoords` in the coordinate-swapped branch $\xi_2 = 0$. -/
theorem rssRecoveredCoords_of_xi2_eq_zero
    {α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    (hξ2 : xi2 α_1 α_2 x_1 x_2 x_3 = 0) :
    rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      let ξ_1' := xi1 α_1 α_2 x_1 x_2 x_3
      let ξ_2' := xi2 α_1 α_2 z_1 z_2 z_3
      let ξ_3' := xi3 α_1 α_2 z_1 z_2 z_3 x_1 x_2 x_3
      let x_hat := estimatedZ α_1 α_3 ξ_1' ξ_2' ξ_3' z_1 x_1 z_2 x_2 z_4 x_4
      let z_hat := estimatedX ξ_1' ξ_2' ξ_3' x_hat
      let y_hat := estimatedY α_1 z_hat x_hat z_1 x_1 z_2 x_2
      point3D x_hat y_hat z_hat := by
  rw [rssRecoveredCoords_def]; split_ifs <;> first | rfl | exact absurd hξ2 ‹_›

/-- **Appendix A Line 1554 (`x ↔ z`) Coordinate-Swap Localization Theorem**: when $\alpha_1 \ne 1$,
$\xi_1 \ne 0$, and `estZDenominator ≠ 0`, exchanging $x \leftrightarrow z$ solves Equation
`\label{sub2.1}` for $\hat{z}_u$ in terms of $\hat{x}_u$ and uniquely recovers
$(\hat{x}_u, \hat{y}_u, \hat{z}_u)$. -/
theorem lemma_1_rss_localization_swap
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
    (hξ1 : xi1 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) z_1 z_2 z_3 ≠ 0)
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
    let ξ_1' := xi1 α_1 α_2 x_1 x_2 x_3
    let ξ_2' := xi2 α_1 α_2 z_1 z_2 z_3
    let ξ_3' := xi3 α_1 α_2 z_1 z_2 z_3 x_1 x_2 x_3
    x_u_hat = estimatedZ α_1 α_3 ξ_1' ξ_2' ξ_3' z_1 x_1 z_2 x_2 z_4 x_4 ∧
      z_u_hat = estimatedX ξ_1' ξ_2' ξ_3' x_u_hat ∧
      y_u_hat = estimatedY α_1 z_u_hat x_u_hat z_1 x_1 z_2 x_2 := by
  intro α_1 α_2 α_3 ξ_1' ξ_2' ξ_3'
  have hswap_lhs : ∀ (x_i z_i : ℝ),
      rssCartesianLHS z_u_hat y_u_hat x_u_hat z_i 0 x_i m_l =
        rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i 0 z_i m_l := by
    intro x_i z_i; rw [rssCartesianLHS_zero, rssCartesianLHS_zero]; ring
  have hξ2' : ξ_2' ≠ 0 := by
    have hrel : ξ_2' = -xi1 α_1 α_2 z_1 z_2 z_3 := by
      dsimp [ξ_2']; rw [xi2_def, xi1_def]; ring
    rw [hrel]; exact neg_ne_zero.mpr hξ1
  have hdenom' : estZDenominator α_1 α_3 ξ_1' ξ_2' z_1 x_1 z_2 x_2 z_4 x_4 ≠ 0 := by
    have hrel : estZDenominator α_1 α_3 ξ_1' ξ_2' z_1 x_1 z_2 x_2 z_4 x_4 =
        -estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
          (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 := by
      dsimp [ξ_1', ξ_2']
      rw [estZDenominator_def, estZDenominator_def, xi1_def, xi1_def, xi2_def, xi2_def]; ring
    rw [hrel]; exact neg_ne_zero.mpr hdenom
  exact lemma_1_rss_localization hy hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
    hcos1 hcos2 hcos3 hcos4 ((hswap_lhs x_1 z_1).trans hrss1) ((hswap_lhs x_2 z_2).trans hrss2)
    ((hswap_lhs x_3 z_3).trans hrss3) ((hswap_lhs x_4 z_4).trans hrss4) hα1 hξ2' hdenom'

/-- **Geometric Lemma 1 (Unique 3D RSS Recovery for Non-Concyclic, Non-Collinear Coplanar LEDs)**:
given any four LEDs $(x_i, 0, z_i)$ ($i = 1, 2, 3, 4$) on $y = 0$ that are neither concyclic nor
collinear (`concyclicDet ≠ 0`) with $\alpha_1 \ne 1$ and $\hat{y}_u > 0$, `rssRecoveredCoords`
uniquely recovers `point3D x_u_hat y_u_hat z_u_hat` without requiring any auxiliary assumption on
$\xi_2$ or `estZDenominator`. -/
theorem lemma_1_geometric_unique_recovery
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
    (hdet : concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 ≠ 0) :
    let α_1 := alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l
    let α_2 := alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l
    let α_3 := alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l
    rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      point3D x_u_hat y_u_hat z_u_hat := by
  intro α_1 α_2 α_3
  set d1_sq := (x_u_hat - x_1) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_1) ^ 2
  set d2_sq := (x_u_hat - x_2) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_2) ^ 2
  set d3_sq := (x_u_hat - x_3) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_3) ^ 2
  set d4_sq := (x_u_hat - x_4) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_4) ^ 2
  have hy2 : 0 < y_u_hat ^ 2 := sq_pos_of_pos hy
  have hd1_pos : 0 < d1_sq := by
    dsimp [d1_sq]; linarith [sq_nonneg (x_u_hat - x_1), sq_nonneg (z_u_hat - z_1)]
  have hd2_pos : 0 < d2_sq := by
    dsimp [d2_sq]; linarith [sq_nonneg (x_u_hat - x_2), sq_nonneg (z_u_hat - z_2)]
  have hd3_pos : 0 < d3_sq := by
    dsimp [d3_sq]; linarith [sq_nonneg (x_u_hat - x_3), sq_nonneg (z_u_hat - z_3)]
  have hd4_pos : 0 < d4_sq := by
    dsimp [d4_sq]; linarith [sq_nonneg (x_u_hat - x_4), sq_nonneg (z_u_hat - z_4)]
  have hratio12 : d1_sq / d2_sq = α_1 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP2 hm1 hA hTf hgc hcos1 hcos2 hrss1 hrss2
  have hratio13 : d1_sq / d3_sq = α_2 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP3 hm1 hA hTf hgc hcos1 hcos3 hrss1 hrss3
  have hratio14 : d1_sq / d4_sq = α_3 :=
    sq_dist_ratio_eq_alphaRatio hy hPo hP1 hP4 hm1 hA hTf hgc hcos1 hcos4 hrss1 hrss4
  have hdist12 : d1_sq ≠ d2_sq := by
    intro heq; apply hα1; change α_1 = 1
    rw [← hratio12, heq, div_self (ne_of_gt hd2_pos)]
  have hdenom : estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3)
      (xi2 α_1 α_2 x_1 x_2 x_3) x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0 :=
    estZDenominator_ne_zero_of_dist_ne_and_concyclicDet_ne_zero
      rfl rfl rfl rfl (ne_of_gt hd1_pos) (ne_of_gt hd2_pos) (ne_of_gt hd3_pos)
      (ne_of_gt hd4_pos) hratio12.symm hratio13.symm hratio14.symm hdist12 hdet
  by_cases hξ2 : xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0
  · rw [rssRecoveredCoords_of_xi2_ne_zero hξ2]
    have hloc := lemma_1_rss_localization hy hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
      hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1 hξ2 hdenom
    dsimp only
    rw [← hloc.1, ← hloc.2.1, ← hloc.2.2]
  · have hξ2_eq : xi2 α_1 α_2 x_1 x_2 x_3 = 0 := not_not.mp hξ2
    have hξ1 : xi1 α_1 α_2 z_1 z_2 z_3 ≠ 0 :=
      (xi2_ne_zero_or_xi1_ne_zero_of_estZDenominator_ne_zero hdenom).resolve_left hξ2
    rw [rssRecoveredCoords_of_xi2_eq_zero hξ2_eq]
    have hloc := lemma_1_rss_localization_swap hy hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
      hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1 hξ1 hdenom
    dsimp only
    rw [← hloc.1, ← hloc.2.1, ← hloc.2.2]

/-- **Concyclic Unit-Circle RSS Non-Identifiability Counterexample**: four LEDs placed on the
unit circle in $y = 0$ at $(1, 0, 0)$, $(0, 0, 1)$, $(-1, 0, 0)$, and $(0, 0, -1)$ with Lambertian
order $m_l = 1$ cannot distinguish the two distinct user positions
$U = (1/5, 4/3, 1/6)$ and $U' = \frac{900}{1661} U$: both have strictly positive normal coordinate
$y > 0$, all four distances from $U$ are strictly positive and pairwise distinct, all arrival and
departure angles lie inside $[0, 75^\circ]$, `estZDenominator = 0`, and both $U$ and $U'$ produce
the exact same LoS received optical powers $(P_{r,1}, P_{r,2}, P_{r,3}, P_{r,4})$ even when the UE
plane is parallel to $y = 0$. -/
theorem lemma_1_concyclic_rss_nonidentifiability
    {P_o A_PD T_f n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hA : 0 < A_PD) (hTf : 0 < T_f)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) (hfov_max : 5 * Real.pi / 12 ≤ Ψ_max) :
    let L_1 : Point3D := point3D 1 0 0
    let L_2 : Point3D := point3D 0 0 1
    let L_3 : Point3D := point3D (-1) 0 0
    let L_4 : Point3D := point3D 0 0 (-1)
    let U : Point3D := point3D (1 / 5) (4 / 3) (1 / 6)
    let U' : Point3D := point3D (900 / 1661 * (1 / 5))
      (900 / 1661 * (4 / 3)) (900 / 1661 * (1 / 6))
    let d_1 := euclideanDist U L_1
    let d_2 := euclideanDist U L_2
    let d_3 := euclideanDist U L_3
    let d_4 := euclideanDist U L_4
    let d'_1 := euclideanDist U' L_1
    let d'_2 := euclideanDist U' L_2
    let d'_3 := euclideanDist U' L_3
    let d'_4 := euclideanDist U' L_4
    let P_r := fun (y d : ℝ) ↦ losReceivedPower
      (losChannelGain 1 A_PD T_f d (departureAngle y 0 d) (departureAngle y 0 d) n_c Ψ_max) P_o
    U ≠ U' ∧ 0 < U 1 ∧ 0 < U' 1 ∧
      EuclideanGeometry.Concyclic
        ({WithLp.toLp 2 ![L_1 0, L_1 2], WithLp.toLp 2 ![L_2 0, L_2 2],
          WithLp.toLp 2 ![L_3 0, L_3 2], WithLp.toLp 2 ![L_4 0, L_4 2]} :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
      concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_3 0) (L_3 2) (L_4 0) (L_4 2) = 0 ∧
      (0 < d_1 ∧ 0 < d_2 ∧ 0 < d_3 ∧ 0 < d_4 ∧
        d_1 ≠ d_2 ∧ d_1 ≠ d_3 ∧ d_1 ≠ d_4 ∧ d_2 ≠ d_3 ∧ d_2 ≠ d_4 ∧ d_3 ≠ d_4) ∧
      (departureAngle (U 1) 0 d_1 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U 1) 0 d_2 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U 1) 0 d_3 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U 1) 0 d_4 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U' 1) 0 d'_1 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U' 1) 0 d'_2 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U' 1) 0 d'_3 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
       departureAngle (U' 1) 0 d'_4 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12)) ∧
      estZDenominator (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_4 ^ 2)
        (xi1 (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_3 ^ 2) (L_1 2) (L_2 2) (L_3 2))
        (xi2 (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_3 ^ 2) (L_1 0) (L_2 0) (L_3 0))
        (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2) = 0 ∧
      (P_r (U 1) d_1 = P_r (U' 1) d'_1 ∧
       P_r (U 1) d_2 = P_r (U' 1) d'_2 ∧
       P_r (U 1) d_3 = P_r (U' 1) d'_3 ∧
       P_r (U 1) d_4 = P_r (U' 1) d'_4) := by
  intro L_1 L_2 L_3 L_4 U U' d_1 d_2 d_3 d_4 d'_1 d'_2 d'_3 d'_4 P_r
  have hd1_sq : d_1 ^ 2 = 2201 / 900 := by
    dsimp [d_1, U, L_1]; rw [sq_euclideanDist]; simp; norm_num
  have hd2_sq : d_2 ^ 2 = 2261 / 900 := by
    dsimp [d_2, U, L_2]; rw [sq_euclideanDist]; simp; norm_num
  have hd3_sq : d_3 ^ 2 = 2921 / 900 := by
    dsimp [d_3, U, L_3]; rw [sq_euclideanDist]; simp; norm_num
  have hd4_sq : d_4 ^ 2 = 2861 / 900 := by
    dsimp [d_4, U, L_4]; rw [sq_euclideanDist]; simp; norm_num
  have hd'1_sq : d'_1 ^ 2 = 900 / 1661 * d_1 ^ 2 := by
    rw [hd1_sq]; dsimp [d'_1, U', L_1]; rw [sq_euclideanDist]; simp; norm_num
  have hd'2_sq : d'_2 ^ 2 = 900 / 1661 * d_2 ^ 2 := by
    rw [hd2_sq]; dsimp [d'_2, U', L_2]; rw [sq_euclideanDist]; simp; norm_num
  have hd'3_sq : d'_3 ^ 2 = 900 / 1661 * d_3 ^ 2 := by
    rw [hd3_sq]; dsimp [d'_3, U', L_3]; rw [sq_euclideanDist]; simp; norm_num
  have hd'4_sq : d'_4 ^ 2 = 900 / 1661 * d_4 ^ 2 := by
    rw [hd4_sq]; dsimp [d'_4, U', L_4]; rw [sq_euclideanDist]; simp; norm_num
  have hU_ne : U ≠ U' := by
    intro h; have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    dsimp [U, U'] at h1; simp at h1; norm_num at h1
  have hyU : 0 < U 1 := by dsimp [U]; simp
  have hyU' : 0 < U' 1 := by dsimp [U']; simp
  have hd_pos : ∀ {P L : Point3D} {s : ℝ},
      euclideanDist P L ^ 2 = s → 0 < s → 0 < euclideanDist P L := by
    intro P L s hsq hs
    have hnn := euclideanDist_nonneg P L
    nlinarith only [hnn, hsq, hs]
  have hd1_pos := hd_pos hd1_sq (by norm_num)
  have hd2_pos := hd_pos hd2_sq (by norm_num)
  have hd3_pos := hd_pos hd3_sq (by norm_num)
  have hd4_pos := hd_pos hd4_sq (by norm_num)
  have hd'1_pos := hd_pos (hd'1_sq.trans (by rw [hd1_sq])) (by norm_num)
  have hd'2_pos := hd_pos (hd'2_sq.trans (by rw [hd2_sq])) (by norm_num)
  have hd'3_pos := hd_pos (hd'3_sq.trans (by rw [hd3_sq])) (by norm_num)
  have hd'4_pos := hd_pos (hd'4_sq.trans (by rw [hd4_sq])) (by norm_num)
  have hconc : EuclideanGeometry.Concyclic
      ({WithLp.toLp 2 ![L_1 0, L_1 2], WithLp.toLp 2 ![L_2 0, L_2 2],
        WithLp.toLp 2 ![L_3 0, L_3 2], WithLp.toLp 2 ![L_4 0, L_4 2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨?_, coplanar_of_finrank_eq_two _ finrank_euclideanSpace_fin⟩
    rw [EuclideanGeometry.cospherical_def]
    refine ⟨0, 1, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      · rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [L_1, L_2, L_3, L_4]; simp
  have hdet0 := concyclicDet_eq_zero_of_concyclic hconc
  have hdist_ne : 0 < d_1 ∧ 0 < d_2 ∧ 0 < d_3 ∧ 0 < d_4 ∧
      d_1 ≠ d_2 ∧ d_1 ≠ d_3 ∧ d_1 ≠ d_4 ∧ d_2 ≠ d_3 ∧ d_2 ≠ d_4 ∧ d_3 ≠ d_4 := by
    refine ⟨hd1_pos, hd2_pos, hd3_pos, hd4_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · intro heq; have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) heq
        try rw [hd1_sq] at hsq
        try rw [hd2_sq] at hsq
        try rw [hd3_sq] at hsq
        try rw [hd4_sq] at hsq
        norm_num at hsq
  have hang_bound : ∀ {y d : ℝ}, 0 < y → 0 < d → d ^ 2 ≤ (2 * y) ^ 2 →
      departureAngle y 0 d ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) := by
    intro y d hy hd hle
    rw [departureAngle_def, sub_zero]
    refine ⟨Real.arccos_nonneg _, ?_⟩
    have hcos_le : Real.cos (5 * Real.pi / 12) ≤ y / d := by
      have h1 : Real.cos (5 * Real.pi / 12) ≤ Real.cos (Real.pi / 3) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at h1
      have hd_le : d ≤ 2 * y := by nlinarith only [hy, hd, hle, sq_nonneg (2 * y - d)]
      have hhalf : 1 / 2 ≤ y / d := by rw [div_le_div_iff₀ two_pos hd]; linarith only [hd_le]
      linarith only [h1, hhalf]
    calc
      Real.arccos (y / d) ≤ Real.arccos (Real.cos (5 * Real.pi / 12)) :=
        Real.arccos_le_arccos hcos_le
      _ = 5 * Real.pi / 12 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hyU_eq : U 1 = 4 / 3 := by dsimp [U]; simp
  have hyU'_eq : U' 1 = 900 / 1661 * (4 / 3) := by dsimp [U']; simp
  have hangles :
      departureAngle (U 1) 0 d_1 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U 1) 0 d_2 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U 1) 0 d_3 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U 1) 0 d_4 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U' 1) 0 d'_1 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U' 1) 0 d'_2 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U' 1) 0 d'_3 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) ∧
      departureAngle (U' 1) 0 d'_4 ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 12) :=
    ⟨hang_bound hyU hd1_pos (by rw [hd1_sq, hyU_eq]; norm_num),
     hang_bound hyU hd2_pos (by rw [hd2_sq, hyU_eq]; norm_num),
     hang_bound hyU hd3_pos (by rw [hd3_sq, hyU_eq]; norm_num),
     hang_bound hyU hd4_pos (by rw [hd4_sq, hyU_eq]; norm_num),
     hang_bound hyU' hd'1_pos (by rw [hd'1_sq, hd1_sq, hyU'_eq]; norm_num),
     hang_bound hyU' hd'2_pos (by rw [hd'2_sq, hd2_sq, hyU'_eq]; norm_num),
     hang_bound hyU' hd'3_pos (by rw [hd'3_sq, hd3_sq, hyU'_eq]; norm_num),
     hang_bound hyU' hd'4_pos (by rw [hd'4_sq, hd4_sq, hyU'_eq]; norm_num)⟩
  have hdenom0 :
      estZDenominator (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_4 ^ 2)
        (xi1 (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_3 ^ 2) (L_1 2) (L_2 2) (L_3 2))
        (xi2 (d_1 ^ 2 / d_2 ^ 2) (d_1 ^ 2 / d_3 ^ 2) (L_1 0) (L_2 0) (L_3 0))
        (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2) = 0 := by
    rw [estZDenominator_eq_concyclicDet
      (x_u := U 0) (y_u := U 1) (z_u := U 2)
      (by dsimp [d_1]; rw [sq_euclideanDist]; simp [L_1])
      (by dsimp [d_2]; rw [sq_euclideanDist]; simp [L_2])
      (by dsimp [d_3]; rw [sq_euclideanDist]; simp [L_3])
      (by dsimp [d_4]; rw [sq_euclideanDist]; simp [L_4])
      (pow_ne_zero 2 (ne_of_gt hd2_pos)) (pow_ne_zero 2 (ne_of_gt hd3_pos))
      (pow_ne_zero 2 (ne_of_gt hd4_pos)) rfl rfl rfl, hdet0]
    ring
  have hPr_eq : ∀ {y y' d d' : ℝ}, 0 < y → 0 < y' → 0 < d → 0 < d' →
      y ≤ d → y' ≤ d' →
      departureAngle y 0 d ≤ Ψ_max → departureAngle y' 0 d' ≤ Ψ_max →
      y ^ 2 / (d ^ 2) ^ 2 = y' ^ 2 / (d' ^ 2) ^ 2 →
      P_r y d = P_r y' d' := by
    intro y y' d d' hy_p hy'_p hd_p hd'_p hle hle' hfov hfov' hrat
    dsimp [P_r]
    rw [losReceivedPower_def, losReceivedPower_def,
      losChannelGain_with_departureAngle hd_p (by linarith only [hy_p]) (by linarith only [hle]),
      losChannelGain_with_departureAngle hd'_p (by linarith only [hy'_p])
        (by linarith only [hle']),
      sub_zero, sub_zero]
    rw [concentratorGain_of_mem_fov n_c Ψ_max _
        (by rw [departureAngle_def]; exact Real.arccos_nonneg _) hfov,
      concentratorGain_of_mem_fov n_c Ψ_max _
        (by rw [departureAngle_def]; exact Real.arccos_nonneg _) hfov',
      cos_departureAngle hd_p (by rw [sub_zero, abs_of_pos hy_p]; exact hle),
      cos_departureAngle hd'_p (by rw [sub_zero, abs_of_pos hy'_p]; exact hle'),
      sub_zero, sub_zero, Real.rpow_one, Real.rpow_one]
    have h3 : d ^ ((1 : ℝ) + 2) = d ^ 3 := by norm_num
    have h'3 : d' ^ ((1 : ℝ) + 2) = d' ^ 3 := by norm_num
    rw [h3, h'3]
    have hd_ne := ne_of_gt hd_p
    have hd'_ne := ne_of_gt hd'_p
    have hrew : ((1 + 1) * A_PD * y / (2 * Real.pi) * T_f *
        (n_c ^ 2 / Real.sin Ψ_max ^ 2) * (y / d)) / d ^ 3 * P_o =
        (2 * A_PD * T_f * (n_c ^ 2 / Real.sin Ψ_max ^ 2) * P_o / (2 * Real.pi)) *
          (y ^ 2 / (d ^ 2) ^ 2) := by field_simp; ring
    have hrew' : ((1 + 1) * A_PD * y' / (2 * Real.pi) * T_f *
        (n_c ^ 2 / Real.sin Ψ_max ^ 2) * (y' / d')) / d' ^ 3 * P_o =
        (2 * A_PD * T_f * (n_c ^ 2 / Real.sin Ψ_max ^ 2) * P_o / (2 * Real.pi)) *
          (y' ^ 2 / (d' ^ 2) ^ 2) := by field_simp; ring
    rw [hrew, hrew', hrat]
  have hy_le_d : ∀ {y d s : ℝ}, 0 < y → 0 < d → y ^ 2 ≤ s → d ^ 2 = s → y ≤ d := by
    intro y d s hy_p hd_p hy2 hd2; nlinarith only [hy_p, hd_p, hy2, hd2, sq_nonneg (d - y)]
  refine ⟨hU_ne, hyU, hyU', hconc, hdet0, hdist_ne, hangles, hdenom0, ?_, ?_, ?_, ?_⟩
  · exact hPr_eq hyU hyU' hd1_pos hd'1_pos
      (hy_le_d hyU hd1_pos (by rw [hyU_eq]; norm_num) hd1_sq)
      (hy_le_d hyU' hd'1_pos (by rw [hyU'_eq, hd'1_sq, hd1_sq]; norm_num) rfl)
      (le_trans hangles.1.2 hfov_max) (le_trans hangles.2.2.2.2.1.2 hfov_max)
      (by rw [hd1_sq, hd'1_sq, hd1_sq, hyU_eq, hyU'_eq]; norm_num)
  · exact hPr_eq hyU hyU' hd2_pos hd'2_pos
      (hy_le_d hyU hd2_pos (by rw [hyU_eq]; norm_num) hd2_sq)
      (hy_le_d hyU' hd'2_pos (by rw [hyU'_eq, hd'2_sq, hd2_sq]; norm_num) rfl)
      (le_trans hangles.2.1.2 hfov_max) (le_trans hangles.2.2.2.2.2.1.2 hfov_max)
      (by rw [hd2_sq, hd'2_sq, hd2_sq, hyU_eq, hyU'_eq]; norm_num)
  · exact hPr_eq hyU hyU' hd3_pos hd'3_pos
      (hy_le_d hyU hd3_pos (by rw [hyU_eq]; norm_num) hd3_sq)
      (hy_le_d hyU' hd'3_pos (by rw [hyU'_eq, hd'3_sq, hd3_sq]; norm_num) rfl)
      (le_trans hangles.2.2.1.2 hfov_max) (le_trans hangles.2.2.2.2.2.2.1.2 hfov_max)
      (by rw [hd3_sq, hd'3_sq, hd3_sq, hyU_eq, hyU'_eq]; norm_num)
  · exact hPr_eq hyU hyU' hd4_pos hd'4_pos
      (hy_le_d hyU hd4_pos (by rw [hyU_eq]; norm_num) hd4_sq)
      (hy_le_d hyU' hd'4_pos (by rw [hyU'_eq, hd'4_sq, hd4_sq]; norm_num) rfl)
      (le_trans hangles.2.2.2.1.2 hfov_max) (le_trans hangles.2.2.2.2.2.2.2.2 hfov_max)
      (by rw [hd4_sq, hd'4_sq, hd4_sq, hyU_eq, hyU'_eq]; norm_num)

/-- Helper lemma proving unique recovery of `(0, 2, 0)` from four LEDs on `y = 0` whenever
`d1_sq ≠ d2_sq`, `concyclicDet ≠ 0`, and `xi2 ≠ 0`. -/
private theorem origin_height2_recovery {x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    (hd12 : (0 - x_1) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_1) ^ 2 ≠
      (0 - x_2) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_2) ^ 2)
    (hdet : concyclicDet x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 ≠ 0)
    (hξ2 : xi2
      (((0 - x_1) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_1) ^ 2) /
        ((0 - x_2) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_2) ^ 2))
      (((0 - x_1) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_1) ^ 2) /
        ((0 - x_3) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_3) ^ 2)) x_1 x_2 x_3 ≠ 0) :
    let d1_sq := (0 - x_1) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_1) ^ 2
    let d2_sq := (0 - x_2) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_2) ^ 2
    let d3_sq := (0 - x_3) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_3) ^ 2
    let d4_sq := (0 - x_4) ^ 2 + (2 : ℝ) ^ 2 + (0 - z_4) ^ 2
    let α_1 := d1_sq / d2_sq
    let α_2 := d1_sq / d3_sq
    let α_3 := d1_sq / d4_sq
    α_1 ≠ 1 ∧ xi2 α_1 α_2 x_1 x_2 x_3 ≠ 0 ∧
      estZDenominator α_1 α_3 (xi1 α_1 α_2 z_1 z_2 z_3) (xi2 α_1 α_2 x_1 x_2 x_3)
        x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0 ∧
      rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 = point3D 0 2 0 := by
  intro d1_sq d2_sq d3_sq d4_sq α_1 α_2 α_3
  set ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
  set ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
  set ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
  set z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4
  set x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
  set y_hat := estimatedY α_1 x_hat z_hat x_1 z_1 x_2 z_2
  have hd1_pos : 0 < d1_sq := by dsimp [d1_sq]; positivity
  have hd2_pos : 0 < d2_sq := by dsimp [d2_sq]; positivity
  have hd3_pos : 0 < d3_sq := by dsimp [d3_sq]; positivity
  have hd4_pos : 0 < d4_sq := by dsimp [d4_sq]; positivity
  have hα1 : α_1 ≠ 1 := by
    intro h; apply hd12; exact (div_eq_one_iff_eq (ne_of_gt hd2_pos)).mp h
  have hdenom : estZDenominator α_1 α_3 ξ_1 ξ_2 x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0 :=
    estZDenominator_ne_zero_of_dist_ne_and_concyclicDet_ne_zero
      rfl rfl rfl rfl (ne_of_gt hd1_pos) (ne_of_gt hd2_pos) (ne_of_gt hd3_pos)
      (ne_of_gt hd4_pos) rfl rfl rfl hd12 hdet
  have hsub21 := sub2_1_equation (x_u_hat := 0) (y_u_hat := 2) (z_u_hat := 0)
    rfl rfl hα1 (ne_of_gt hd2_pos) (ne_of_gt hd3_pos)
  have hx0 : (0 : ℝ) = estimatedX ξ_1 ξ_2 ξ_3 0 := x_eq_estimatedX hα1 hξ2 hsub21
  have hx0' : (0 : ℝ) = (ξ_1 * 0 + ξ_3) / ξ_2 := by rwa [estimatedX_def] at hx0
  have hinit := init_equation (x_u_hat := 0) (y_u_hat := 2) (z_u_hat := 0)
    rfl rfl hx0' hα1 (ne_of_gt hd2_pos) (ne_of_gt hd4_pos)
  have hz : z_hat = 0 := (z_eq_estimatedZ hα1 hξ2 hdenom hinit).symm
  have hx : x_hat = 0 := by dsimp [x_hat]; rw [hz]; exact hx0.symm
  have hy : y_hat = 2 := by
    dsimp [y_hat]; rw [hx, hz]
    exact (y_eq_estimatedY_of_pos (x_u_hat := 0) (y_u_hat := 2) (z_u_hat := 0)
      rfl hα1 (by norm_num)).symm
  have hrec : rssRecoveredCoords α_1 α_2 α_3 x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 =
      point3D 0 2 0 := by
    rw [rssRecoveredCoords_of_xi2_ne_zero hξ2]
    change point3D x_hat y_hat z_hat = point3D 0 2 0
    rw [hx, hy, hz]
  exact ⟨hα1, hξ2, hdenom, hrec⟩

/-- **Appendix A Line 1556 Necessity Counterexample ($\alpha_3 = 1$)**: for UE position
$(0, 2, 0)$ and LEDs at $(1, 0, 0)$, $(2, 0, 0)$, $(0, 0, 3)$, and $(0, 0, 1)$, LEDs $1$ and $4$
are equidistant ($d_{l,1}^2 = d_{l,4}^2 = 5$, so $\alpha_3 = 1$), yet $\alpha_1 = 5/8 \ne 1$,
$\xi_2 \ne 0$, `estZDenominator ≠ 0`, and `rssRecoveredCoords` uniquely recovers `(0, 2, 0)`. -/
theorem appendix_a_line1556_alpha3_eq_one_counterexample :
    let d1_sq := (0 - (1 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d2_sq := (0 - (2 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d3_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (3 : ℝ)) ^ 2
    let d4_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (1 : ℝ)) ^ 2
    let α_1 := d1_sq / d2_sq
    let α_2 := d1_sq / d3_sq
    let α_3 := d1_sq / d4_sq
    d1_sq = d4_sq ∧ α_3 = 1 ∧ α_1 ≠ 1 ∧ xi2 α_1 α_2 1 2 0 ≠ 0 ∧
      estZDenominator α_1 α_3 (xi1 α_1 α_2 0 0 3) (xi2 α_1 α_2 1 2 0) 1 0 2 0 0 1 ≠ 0 ∧
      rssRecoveredCoords α_1 α_2 α_3 1 0 2 0 0 3 0 1 = point3D 0 2 0 := by
  have h := origin_height2_recovery (x_1 := 1) (z_1 := 0) (x_2 := 2) (z_2 := 0)
    (x_3 := 0) (z_3 := 3) (x_4 := 0) (z_4 := 1) (by norm_num)
    (by rw [concyclicDet_eq]; norm_num) (by rw [xi2_def]; norm_num)
  exact ⟨by norm_num, by norm_num, h⟩

/-- **Appendix A Line 1556 Necessity Counterexample ($\alpha_1 = \alpha_3$)**: for UE position
$(0, 2, 0)$ and LEDs at $(1, 0, 0)$, $(2, 0, 0)$, $(0, 0, 3)$, and $(0, 0, 2)$, LEDs $2$ and $4$
are equidistant ($d_{l,2}^2 = d_{l,4}^2 = 8$, so $\alpha_1 = \alpha_3 = 5/8$), yet
$\alpha_1 \ne 1$, $\xi_2 \ne 0$, `estZDenominator ≠ 0`, and `rssRecoveredCoords` uniquely
recovers `(0, 2, 0)`. -/
theorem appendix_a_line1556_alpha1_eq_alpha3_counterexample :
    let d1_sq := (0 - (1 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d2_sq := (0 - (2 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d3_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (3 : ℝ)) ^ 2
    let d4_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (2 : ℝ)) ^ 2
    let α_1 := d1_sq / d2_sq
    let α_2 := d1_sq / d3_sq
    let α_3 := d1_sq / d4_sq
    d2_sq = d4_sq ∧ α_1 = α_3 ∧ α_1 ≠ 1 ∧ xi2 α_1 α_2 1 2 0 ≠ 0 ∧
      estZDenominator α_1 α_3 (xi1 α_1 α_2 0 0 3) (xi2 α_1 α_2 1 2 0) 1 0 2 0 0 2 ≠ 0 ∧
      rssRecoveredCoords α_1 α_2 α_3 1 0 2 0 0 3 0 2 = point3D 0 2 0 := by
  have h := origin_height2_recovery (x_1 := 1) (z_1 := 0) (x_2 := 2) (z_2 := 0)
    (x_3 := 0) (z_3 := 3) (x_4 := 0) (z_4 := 2) (by norm_num)
    (by rw [concyclicDet_eq]; norm_num) (by rw [xi2_def]; norm_num)
  exact ⟨by norm_num, by norm_num, h⟩

/-- **Appendix A Equation `\label{con3}` Necessity Counterexample ($\alpha_2 = 1$)**: for UE
position $(0, 2, 0)$ and LEDs at $(1, 0, 0)$, $(2, 0, 0)$, $(0, 0, 1)$, and $(0, 0, 3)$, LEDs $1$
and $3$ are equidistant ($d_{l,1}^2 = d_{l,3}^2 = 5$, so $\alpha_2 = 1$), yet $\alpha_1 = 5/8 \ne
1$, $\xi_2 \ne 0$, `estZDenominator ≠ 0`, and `rssRecoveredCoords` uniquely recovers `(0, 2, 0)`. -/
theorem appendix_a_con3_alpha2_eq_one_counterexample :
    let d1_sq := (0 - (1 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d2_sq := (0 - (2 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (0 : ℝ)) ^ 2
    let d3_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (1 : ℝ)) ^ 2
    let d4_sq := (0 - (0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 + (0 - (3 : ℝ)) ^ 2
    let α_1 := d1_sq / d2_sq
    let α_2 := d1_sq / d3_sq
    let α_3 := d1_sq / d4_sq
    d1_sq = d3_sq ∧ α_2 = 1 ∧ α_1 ≠ 1 ∧ xi2 α_1 α_2 1 2 0 ≠ 0 ∧
      estZDenominator α_1 α_3 (xi1 α_1 α_2 0 0 1) (xi2 α_1 α_2 1 2 0) 1 0 2 0 0 3 ≠ 0 ∧
      rssRecoveredCoords α_1 α_2 α_3 1 0 2 0 0 1 0 3 = point3D 0 2 0 := by
  have h := origin_height2_recovery (x_1 := 1) (z_1 := 0) (x_2 := 2) (z_2 := 0)
    (x_3 := 0) (z_3 := 1) (x_4 := 0) (z_4 := 3) (by norm_num)
    (by rw [concyclicDet_eq]; norm_num) (by rw [xi2_def]; norm_num)
  exact ⟨by norm_num, by norm_num, h⟩

end Papers.arxiv_2412_04989

end
