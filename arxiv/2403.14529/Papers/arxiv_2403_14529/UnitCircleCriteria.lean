module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import Papers.arxiv_2403_14529.UnitCircleAngles

import PaperLib.Geometry.Polygon.Convex.Basic
import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.InteriorSector
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 4 (Part 1B): Unit-Circle Hull Circles and Convexity Criteria `(i)–(iii)`

Formalization of the Thales hull-circle equations and Proposition `(i)–(iii)` in Section 4 of
Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 520–580):
* **Thales hull-circle identities (`main.tex:520–523`)**:
  `norm_circlePts_sub_hullCircleCenter`, `gap_div_two_lt_angle_of_mem_interior_hull`,
  and `norm_sub_hullCircleCenter_eq_of_mem_polyHullDeg₁` ($\|w - c_j\| = r_j$).
* **Proposition `(i)` (`main.tex:529`)**:
  `isPolynomiallyConvexDeg₁_of_exists_two_pi_div_le_gap` ($\Delta_j \ge 2\pi / n$ implies
  $n$-polynomial convexity).
* **Proposition `(ii)` (repaired) and Erratum 4 (`main.tex:530`)**:
  `isPolynomiallyConvexDeg₁_of_exists_add_gap_le` (requiring $i \neq j$),
  `erratum4_circle_counterexample`, and `refute_circleProp_ii_literal` showing the unguarded
  $i = j$ case fails on $\{1, i, e^{5\pi i / 4}\}$ ($n = 2$).
* **Proposition `(iii)` (`main.tex:531–580`)**:
  `mem_triangle_of_mem_polyHullDeg₁_of_min_gap`, proving unconditionally for $n > 1$ that $w$
  lies in $\mathrm{conv}\{z_j, 0, z_{j+1}\}$ for every minimum-gap index $j$ via strict
  monotonicity of `hullCircleRatio`.

## Source correspondence

In `main.tex` (Section 4, `arXiv:2403.14529v1`):
* Hull-circle radii and angles (`main.tex:520–523`):
  `Papers.arxiv_2403_14529.norm_circlePts_sub_hullCircleCenter`,
  `Papers.arxiv_2403_14529.gap_div_two_lt_angle_of_mem_interior_hull`,
  `Papers.arxiv_2403_14529.norm_sub_hullCircleCenter_eq_of_mem_polyHullDeg₁`.
* Proposition `(i)–(iii)` (`main.tex:527–580`):
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_exists_two_pi_div_le_gap`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_exists_add_gap_le`,
  `Papers.arxiv_2403_14529.erratum4_circle_counterexample`,
  `Papers.arxiv_2403_14529.refute_circleProp_ii_literal`,
  `Papers.arxiv_2403_14529.mem_triangle_of_mem_polyHullDeg₁_of_min_gap`.

## Formalization Notes

In `arXiv:2403.14529v1`, part `(ii)` of the unit-circle proposition (`main.tex:530`) states
"$(\phi_{j+1} - \phi_j) + (\phi_{i+1} - \phi_i) \le 2\pi / n$" without requiring $i \neq j$.
For $i = j$, this reduces to $\phi_{j+1} - \phi_j \le \pi / n$, which fails on
$\{1, i, e^{5\pi i / 4}\}$ ($n = 2$, $\Delta_0 = \pi / 2 \le \pi$). See
`erratum4_circle_counterexample`, `refute_circleProp_ii_literal`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polygon Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 4.1B: Thales Hull Circles $\|w - c_j\| = r_j$ and Chord-Angle Lower Bounds -/

private lemma exp_add_mul_I (x y : ℝ) :
    Complex.exp (((x + y : ℝ) : ℂ) * I) =
      Complex.exp ((x : ℂ) * I) * Complex.exp ((y : ℂ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma star_exp_ofReal_mul_I (x : ℝ) :
    star (Complex.exp ((x : ℂ) * I)) = Complex.exp (((-x : ℝ) : ℂ) * I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma exp_sub_center_aux (m α δ : ℝ) (hsin : Real.sin α ≠ 0) :
    Complex.exp ((m : ℂ) * I) * Complex.exp (((-δ : ℝ) : ℂ) * I) -
      ((Real.sin (α + δ) / Real.sin α : ℝ) : ℂ) * Complex.exp ((m : ℂ) * I) =
    -((Real.sin δ / Real.sin α : ℝ) : ℂ) *
      (Complex.exp ((m : ℂ) * I) * Complex.exp ((α : ℂ) * I)) := by
  have hsinC : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hfac : (Real.sin α : ℂ) * Complex.exp (((-δ : ℝ) : ℂ) * I) - (Real.sin (α + δ) : ℂ) =
      -((Real.sin δ : ℂ) * Complex.exp ((α : ℂ) * I)) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        Real.sin_add]; ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]; ring
  apply mul_left_cancel₀ hsinC
  simp only [Complex.ofReal_div]
  calc (Real.sin α : ℂ) * (Complex.exp ((m : ℂ) * I) * Complex.exp (((-δ : ℝ) : ℂ) * I) -
          (Real.sin (α + δ) : ℂ) / (Real.sin α : ℂ) * Complex.exp ((m : ℂ) * I))
      = Complex.exp ((m : ℂ) * I) *
          ((Real.sin α : ℂ) * Complex.exp (((-δ : ℝ) : ℂ) * I) - (Real.sin (α + δ) : ℂ)) := by
          field_simp [hsinC]
    _ = Complex.exp ((m : ℂ) * I) * (-((Real.sin δ : ℂ) * Complex.exp ((α : ℂ) * I))) := by
          rw [hfac]
    _ = (Real.sin α : ℂ) * (-((Real.sin δ : ℂ) / (Real.sin α : ℂ)) *
          (Complex.exp ((m : ℂ) * I) * Complex.exp ((α : ℂ) * I))) := by
          field_simp [hsinC]

private lemma circlePts_sub_hullCircleCenter {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hsin : Real.sin (((n : ℝ) - 1) * gap φ j / 2) ≠ 0) :
    circlePts φ j - hullCircleCenter n φ j =
      -((hullCircleRadius n φ j : ℂ)) *
        Complex.exp ((((φ j + nextAngle φ j) / 2 +
          ((n : ℝ) - 1) * gap φ j / 2 : ℝ) : ℂ) * I) ∧
    circlePts φ (finRotate (n + 1) j) - hullCircleCenter n φ j =
      -((hullCircleRadius n φ j : ℂ)) *
        Complex.exp ((((φ j + nextAngle φ j) / 2 -
          ((n : ℝ) - 1) * gap φ j / 2 : ℝ) : ℂ) * I) := by
  set δ := gap φ j / 2
  set m := (φ j + nextAngle φ j) / 2
  set α := ((n : ℝ) - 1) * δ
  have hm_sub : φ j = m + (-δ) := by dsimp only [m, δ]; rw [gap_apply]; ring
  have hm_add : nextAngle φ j = m + δ := by dsimp only [m, δ]; rw [gap_apply]; ring
  have hα_n : (n : ℝ) * gap φ j / 2 = α + δ := by dsimp only [α, δ]; ring
  have hα_eq : ((n : ℝ) - 1) * gap φ j / 2 = α := by dsimp only [α, δ]; ring
  have hsin' : Real.sin α ≠ 0 := by rwa [← hα_eq]
  have hrad_eq : hullCircleRadius n φ j = Real.sin δ / Real.sin α := by
    rw [hullCircleRadius_apply, hα_eq]
  have hcen_eq : hullCircleCenter n φ j =
      ((Real.sin (α + δ) / Real.sin α : ℝ) : ℂ) * Complex.exp ((m : ℂ) * I) := by
    rw [hullCircleCenter_apply, hα_n, hα_eq, ← Complex.ofReal_div]
  constructor
  · rw [circlePts_apply, hcen_eq, hrad_eq, hm_sub, hα_eq, exp_add_mul_I, exp_add_mul_I]
    exact exp_sub_center_aux m α δ hsin'
  · rw [circlePts_finRotate, hcen_eq, hrad_eq, hm_add, hα_eq, exp_add_mul_I,
      show m - α = m + (-α) by ring, exp_add_mul_I]
    have h := exp_sub_center_aux m (-α) (-δ) (by simp [hsin'])
    rw [show -α + -δ = -(α + δ) by ring, Real.sin_neg, Real.sin_neg, Real.sin_neg,
      neg_div_neg_eq, neg_div_neg_eq, neg_neg] at h
    exact h

theorem norm_circlePts_sub_hullCircleCenter {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hsin : Real.sin (((n : ℝ) - 1) * gap φ j / 2) ≠ 0)
    (hr : 0 ≤ hullCircleRadius n φ j) :
    ‖circlePts φ j - hullCircleCenter n φ j‖ = hullCircleRadius n φ j ∧
    ‖circlePts φ (finRotate (n + 1) j) - hullCircleCenter n φ j‖ = hullCircleRadius n φ j := by
  obtain ⟨h1, h2⟩ := circlePts_sub_hullCircleCenter φ j hsin
  constructor <;>
    simp only [h1, h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]


private lemma im_div_mul_eq_div_normSq {A B e : ℂ} (hB : B ≠ 0) :
    ((A / B) * e).im = (A * star B * e).im / ‖B‖ ^ 2 := by
  have hrel : (A / B) * e * ((‖B‖ ^ 2 : ℝ) : ℂ) = A * star B * e := by
    rw [← mul_star_eq_norm_sq B]
    calc (A / B) * e * (B * star B) = (A / B * B) * star B * e := by ring
      _ = A * star B * e := by rw [div_mul_cancel₀ _ hB]
  rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)))
    hrel, Complex.div_ofReal_im]

private lemma mem_convexHull_of_mem_polyHullDeg₁ {n : ℕ} (hn : 1 ≤ n) {K : Set ℂ}
    (hK : IsCompact K) {w : ℂ} (hw : w ∈ polyHullDeg₁ (n : ℕ∞) K) :
    w ∈ convexHull ℝ K := by
  rw [← polyHullDeg₁_one_eq_convexHull hK]
  exact polyHullDeg₁_anti (Nat.cast_le.mpr hn) _ hw

private lemma im_div_sub_pos_of_mem_interior {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw_int : w ∈ interior ((⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ)) (j : Fin (n + 1)) :
    0 < ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)).im := by
  let P : Polygon ℂ (n + 1) := ⟨circlePts φ⟩
  have hP := circlePts_isStrictlyPosConvex hn hmono hspan
  have hnd : P.edgeVec j ≠ 0 :=
    vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  have hm := mem_iInter.mp (hP.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hw_int) j
  rw [Polygon.mem_openEdgeHalfPlane_iff, areaForm_complex_pos_iff_im_div_pos hnd] at hm
  exact (im_div_sub_pos_iff (hP.isWeaklyPosConvex.hasNondegenerateEdges j)).mpr hm

private lemma norm_lt_one_of_mem_interior_hull {n : ℕ} {φ : Fin (n + 1) → ℝ} {w : ℂ}
    (hw_int : w ∈ interior ((⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ)) : ‖w‖ < 1 := by
  have hsub : (⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ ⊆ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; simp [Metric.mem_closedBall])
      (convex_closedBall (0 : ℂ) 1)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]; exact interior_mono hsub hw_int
  simpa [Metric.mem_ball] using hw_ball

/-- For any interior point $w$ of the inscribed polygon, the central angle $\Delta_j / 2$
is strictly smaller than the chord angle $\angle z_j w z_{j+1}$. -/
theorem gap_div_two_lt_angle_of_mem_interior_hull {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw_int : w ∈ interior ((⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ)) (j : Fin (n + 1)) :
    gap φ j / 2 < ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) := by
  have hw_norm : ‖w‖ < 1 := norm_lt_one_of_mem_interior_hull hw_int
  have him_pos := im_div_sub_pos_of_mem_interior hn hmono hspan hw_int j
  have hB_ne : circlePts φ j - w ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, Complex.zero_im] at him_pos; linarith
  set θ := ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)).arg
  have hθ_ang : ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) = θ :=
    angle_eq_arg_of_im_pos him_pos
  have hθ_ioo : 0 < θ ∧ θ < π := arg_mem_Ioo_of_im_pos him_pos
  set δ := gap φ j / 2
  set m := (φ j + nextAngle φ j) / 2
  have hδ_pos : 0 < δ := half_pos (gap_pos_and_lt_two_pi (by omega) hmono hspan j).1
  have hδ_lt : δ < π := by
    have := (gap_pos_and_lt_two_pi (by omega) hmono hspan j).2; dsimp only [δ]; linarith
  set u := w * Complex.exp (((-m : ℝ) : ℂ) * I)
  have hu_norm : ‖u‖ = ‖w‖ := by
    dsimp only [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmw : Complex.exp ((m : ℂ) * I) * u = w := by
    dsimp only [u]; rw [← mul_assoc, mul_comm (Complex.exp ((m : ℂ) * I)) w, mul_assoc,
      ← Complex.exp_add]; simp
  have hA_eq : circlePts φ (finRotate (n + 1) j) - w =
      Complex.exp ((m : ℂ) * I) * (Complex.exp ((δ : ℂ) * I) - u) := by
    rw [circlePts_finRotate, show nextAngle φ j = m + δ by dsimp only [m, δ]; rw [gap_apply]; ring,
      exp_add_mul_I, ← hmw, mul_sub]
  have hB_eq : circlePts φ j - w =
      Complex.exp ((m : ℂ) * I) * (Complex.exp (((-δ : ℝ) : ℂ) * I) - u) := by
    rw [circlePts_apply, show φ j = m + (-δ) by dsimp only [m, δ]; rw [gap_apply]; ring,
      exp_add_mul_I, ← hmw, mul_sub]
  have hZ_eq : (circlePts φ (finRotate (n + 1) j) - w) * star (circlePts φ j - w) *
      Complex.exp (((-δ : ℝ) : ℂ) * I) =
      Complex.exp ((δ : ℂ) * I) - (u + star u) +
        ((‖w‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((-δ : ℝ) : ℂ) * I) := by
    rw [hA_eq, hB_eq, star_mul, star_sub, star_exp_ofReal_mul_I, star_exp_ofReal_mul_I, neg_neg]
    have hmm : Complex.exp ((m : ℂ) * I) * Complex.exp (((-m : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2δ : Complex.exp ((δ : ℂ) * I) * Complex.exp ((δ : ℂ) * I) *
        Complex.exp (((-δ : ℝ) : ℂ) * I) = Complex.exp ((δ : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hδ0 : Complex.exp ((δ : ℂ) * I) * Complex.exp (((-δ : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have huu : u * star u = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_star_eq_norm_sq, hu_norm]
    linear_combination
      (Complex.exp ((δ : ℂ) * I) - u) * (Complex.exp ((δ : ℂ) * I) - star u) *
          Complex.exp (((-δ : ℝ) : ℂ) * I) * hmm +
        h2δ - (u + star u) * hδ0 + Complex.exp (((-δ : ℝ) : ℂ) * I) * huu
  have hZ_im : 0 < ((circlePts φ (finRotate (n + 1) j) - w) * star (circlePts φ j - w) *
      Complex.exp (((-δ : ℝ) : ℂ) * I)).im := by
    rw [hZ_eq]
    have hus : (u + star u).im = 0 := by simp
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, hus,
      sub_zero]
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [hw_norm, norm_nonneg w]
    have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt
    nlinarith
  have hquot_im : 0 < (((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)) *
      Complex.exp (((-δ : ℝ) : ℂ) * I)).im := by
    rw [im_div_mul_eq_div_normSq hB_ne]
    exact div_pos hZ_im (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hB_ne))
  have hprod_sin : ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)) *
      Complex.exp (((-δ : ℝ) : ℂ) * I) =
      ((‖(circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)‖ : ℝ) : ℂ) *
        Complex.exp (((θ - δ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I
      ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w))]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod_sin, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im] at hquot_im
  have hsin_sub : 0 < Real.sin (θ - δ) := pos_of_mul_pos_right hquot_im (norm_nonneg _)
  rw [hθ_ang]
  by_contra hle
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ - δ))
    (by linarith [hθ_ioo.1, hδ_lt] : -(θ - δ) ≤ π)
  rw [Real.sin_neg] at hsin_nn
  linarith

theorem gap_lt_two_pi_div_of_mem_polyHullDeg₁ {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ))
    (j : Fin (n + 1)) :
    gap φ j < 2 * π / (n : ℝ) := by
  have hw_conv := mem_convexHull_of_mem_polyHullDeg₁ (by omega)
    (Set.finite_range (circlePts φ)).isCompact hw.1
  have hw_int := interior_hull_of_mem_polyHullDeg₁_circle hn hmono hspan hw
  have hlt := gap_div_two_lt_angle_of_mem_interior_hull hn hmono hspan hw_int j
  have heq := (mem_polyHullDeg₁_circle_iff_angles hn hmono hspan hw_conv hw.2).mp hw.1 j
  rw [heq] at hlt
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [lt_div_iff₀ hn_pos]; linarith

/-- If $w \in \mathcal{P}_n(\{z_0,\dots,z_n\}) \setminus \{z_0,\dots,z_n\}$ for points on $S^1$,
then $w$ lies on every Thales hull circle $\|w - c_j\| = r_j$ (`main.tex:520–523`). -/
theorem norm_sub_hullCircleCenter_eq_of_mem_polyHullDeg₁ {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ))
    (j : Fin (n + 1)) :
    ‖w - hullCircleCenter n φ j‖ = hullCircleRadius n φ j := by
  have hw_conv := mem_convexHull_of_mem_polyHullDeg₁ (by omega)
    (Set.finite_range (circlePts φ)).isCompact hw.1
  have hw_int := interior_hull_of_mem_polyHullDeg₁_circle hn hmono hspan hw
  set δ := gap φ j / 2
  set α := ((n : ℝ) - 1) * δ
  set m := (φ j + nextAngle φ j) / 2
  have hδ_pos : 0 < δ := half_pos (gap_pos_and_lt_two_pi (by omega) hmono hspan j).1
  have hgap_lt := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw j
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hδ_lt_n : δ < π / (n : ℝ) := by
    dsimp only [δ]; linarith [show 2 * π / (n : ℝ) = 2 * (π / (n : ℝ)) by ring, hgap_lt]
  have hα_eq : ((n : ℝ) - 1) * gap φ j / 2 = α := by dsimp only [α, δ]; ring
  have hα_pos : 0 < α := mul_pos (by linarith) hδ_pos
  have hnδ : (n : ℝ) * δ < π := by linarith [(lt_div_iff₀ hn_pos).mp hδ_lt_n]
  have hα_lt : α < π := by dsimp only [α]; linarith
  have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hr_pos : 0 < hullCircleRadius n φ j := by
    rw [hullCircleRadius_apply, hα_eq]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by nlinarith)) hsin_α_pos
  have him_pos := im_div_sub_pos_of_mem_interior hn hmono hspan hw_int j
  have hB_ne : circlePts φ j - w ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, Complex.zero_im] at him_pos; linarith
  have hang : ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)).arg = π - α := by
    rw [← angle_eq_arg_of_im_pos him_pos, ← hα_eq]
    exact (mem_polyHullDeg₁_circle_iff_angles hn hmono hspan hw_conv hw.2).mp hw.1 j
  have hZ_im0 : ((circlePts φ (finRotate (n + 1) j) - w) * star (circlePts φ j - w) *
      Complex.exp ((α : ℂ) * I)).im = 0 := by
    have hquot_im0 : (((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)) *
        Complex.exp ((α : ℂ) * I)).im = 0 := by
      have hmul : ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)) *
            Complex.exp ((α : ℂ) * I) =
          -((‖(circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)‖ : ℝ) : ℂ) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I
          ((circlePts φ (finRotate (n + 1) j) - w) / (circlePts φ j - w)),
          hang, mul_assoc, ← Complex.exp_add]
        rw [show (((π - α : ℝ) : ℂ) * I) + ((α : ℂ) * I) = (π : ℂ) * I by push_cast; ring,
          Complex.exp_pi_mul_I]; ring
      rw [hmul]; simp
    rw [im_div_mul_eq_div_normSq hB_ne] at hquot_im0
    exact (div_eq_zero_iff.mp hquot_im0).resolve_right
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hB_ne)).ne'
  obtain ⟨hsub1, hsub2⟩ := circlePts_sub_hullCircleCenter φ j (by rw [hα_eq]; exact hsin_α_pos.ne')
  set r := hullCircleRadius n φ j
  set c := hullCircleCenter n φ j
  set v := (w - c) * Complex.exp (((-m : ℝ) : ℂ) * I)
  have hmw : Complex.exp ((m : ℂ) * I) * v = w - c := by
    dsimp only [v]; rw [← mul_assoc, mul_comm (Complex.exp ((m : ℂ) * I)) (w - c), mul_assoc,
      ← Complex.exp_add]; simp
  have hA_eq : circlePts φ (finRotate (n + 1) j) - w =
      Complex.exp ((m : ℂ) * I) * (-(r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * I) - v) := by
    rw [show circlePts φ (finRotate (n + 1) j) - w =
        (circlePts φ (finRotate (n + 1) j) - c) - (w - c) by ring,
      hsub2, show (φ j + nextAngle φ j) / 2 - ((n : ℝ) - 1) * gap φ j / 2 = m + (-α) by
        dsimp only [m]; rw [hα_eq]; ring, exp_add_mul_I, ← hmw]; ring
  have hB_eq : circlePts φ j - w =
      Complex.exp ((m : ℂ) * I) * (-(r : ℂ) * Complex.exp ((α : ℂ) * I) - v) := by
    rw [show circlePts φ j - w = (circlePts φ j - c) - (w - c) by ring,
      hsub1, show (φ j + nextAngle φ j) / 2 + ((n : ℝ) - 1) * gap φ j / 2 = m + α by
        dsimp only [m]; rw [hα_eq], exp_add_mul_I, ← hmw]; ring
  have hZ_alg : (circlePts φ (finRotate (n + 1) j) - w) * star (circlePts φ j - w) *
      Complex.exp ((α : ℂ) * I) =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * I) + (r : ℂ) * (v + star v) +
        ((‖w - c‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((α : ℂ) * I) := by
    have hexp_m : Complex.exp ((m : ℂ) * I) * star (Complex.exp ((m : ℂ) * I)) = 1 := by
      rw [star_exp_ofReal_mul_I, ← Complex.exp_add]; simp
    have h2α : Complex.exp (((-α : ℝ) : ℂ) * I) * Complex.exp (((-α : ℝ) : ℂ) * I) *
        Complex.exp ((α : ℂ) * I) = Complex.exp (((-α : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hα0 : Complex.exp (((-α : ℝ) : ℂ) * I) * Complex.exp ((α : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hvv : v * star v = ((‖w - c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_star_eq_norm_sq]; dsimp only [v]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hst : star (-(r : ℂ) * Complex.exp ((α : ℂ) * I) - v) =
        -(r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * I) - star v := by
      rw [star_sub, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, star_exp_ofReal_mul_I]; ring
    rw [hA_eq, hB_eq, star_mul, hst, Complex.ofReal_pow]
    linear_combination (r : ℂ) ^ 2 * h2α + (r : ℂ) * (v + star v) * hα0 +
      Complex.exp ((α : ℂ) * I) * hvv +
      (-(r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * I) - v) *
        (-(r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * I) - star v) *
        Complex.exp ((α : ℂ) * I) * hexp_m
  rw [hZ_alg] at hZ_im0
  have hvs : (v + star v).im = 0 := by simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, hvs, mul_zero] at hZ_im0
  have hsq : (‖w - c‖ ^ 2 - r ^ 2) * Real.sin α = 0 := by linarith
  have hsq_eq : ‖w - c‖ ^ 2 = r ^ 2 := by
    linarith [(mul_eq_zero.mp hsq).resolve_right hsin_α_pos.ne']
  have habs := congrArg Real.sqrt hsq_eq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_pos.le] at habs

/-! ### Section 4.2: Unit-Circle Convexity Criteria (Proposition `(i)–(iii)`) and Erratum 4 -/

/-- **Proposition `(i)`** (`main.tex:529`, including equality): if $n > 1$ and some cyclic
angular gap satisfies $2\pi / n \le \Delta_j$, then $\{z_0, \dots, z_n\}$ is $n$-polynomially
convex. -/
theorem isPolynomiallyConvexDeg₁_of_exists_two_pi_div_le_gap {n : ℕ} (hn : 1 < n)
    {φ : Fin (n + 1) → ℝ} (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    (hgap : ∃ j : Fin (n + 1), 2 * π / (n : ℝ) ≤ gap φ j) :
    IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) := by
  intro w hw_hull
  by_contra hw_not
  obtain ⟨j, hj⟩ := hgap
  have hlt := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan ⟨hw_hull, hw_not⟩ j
  linarith

/-- **Proposition `(ii)` (repaired)** (`main.tex:530`): if $n > 1$ and two *distinct* cyclic
angular gaps ($i \neq j$) satisfy $\Delta_i + \Delta_j \le 2\pi / n$, then $\{z_0, \dots, z_n\}$
is $n$-polynomially convex. -/
theorem isPolynomiallyConvexDeg₁_of_exists_add_gap_le {n : ℕ} (hn : 1 < n)
    {φ : Fin (n + 1) → ℝ} (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    (hsum : ∃ i j : Fin (n + 1), i ≠ j ∧ gap φ i + gap φ j ≤ 2 * π / (n : ℝ)) :
    IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) := by
  refine isPolynomiallyConvexDeg₁_of_exists_two_pi_div_le_gap hn hmono hspan ?_
  obtain ⟨i, j, hij, hle⟩ := hsum
  let s : Finset (Fin (n + 1)) := (Finset.univ.erase i).erase j
  have hcard : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have htot := sum_gap_eq_two_pi φ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)] at htot
  have hsum_s : ((n : ℝ) - 1) * (2 * π / (n : ℝ)) ≤ ∑ k ∈ s, gap φ k := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hcalc : ((n : ℝ) - 1) * (2 * π / (n : ℝ)) = 2 * π - 2 * π / (n : ℝ) := by
      field_simp [hn0]
    linarith [htot, hle, hcalc]
  by_contra! hlt
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hsum_lt : ∑ k ∈ s, gap φ k < ∑ _ ∈ s, (2 * π / (n : ℝ)) :=
    Finset.sum_lt_sum (fun k _ ↦ (hlt k).le) ⟨k₀, hk₀, hlt k₀⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    at hsum_lt
  linarith

/-- Explicit angles $\{0, \pi/2, 5\pi/4\}$ showing Proposition `(ii)` fails for $n = 2$ without
$i \neq j$ (`main.tex:530`, Erratum 4). -/
@[expose] noncomputable def erratum4Angles : Fin 3 → ℝ := ![0, π / 2, 5 * π / 4]

theorem erratum4Angles_def : erratum4Angles = ![0, π / 2, 5 * π / 4] := rfl

@[simp, grind =]
theorem erratum4Angles_apply (i : Fin 3) : erratum4Angles i = ![0, π / 2, 5 * π / 4] i := rfl

/-- **Erratum 4 counterexample** (`main.tex:530`): on $\{1, i, e^{5\pi i/4}\}$ ($n = 2$), the
diagonal sum $\Delta_0 + \Delta_0 \le 2\pi / 2$ holds, yet
$(1 - \sqrt{2}/2)(1 + i) \in \mathcal{P}_2(\{z_0, z_1, z_2\}) \setminus \{z_0, z_1, z_2\}$. -/
theorem erratum4_circle_counterexample :
    StrictMono erratum4Angles ∧ 0 ≤ erratum4Angles 0 ∧
    erratum4Angles (Fin.last 2) < 2 * π ∧
    erratum4Angles (Fin.last 2) - erratum4Angles 0 < 2 * π ∧
    gap erratum4Angles 0 + gap erratum4Angles 0 ≤ 2 * π / (2 : ℕ) ∧
    ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range (circlePts erratum4Angles)) := by
  have hmono : StrictMono erratum4Angles := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [erratum4Angles] <;> linarith [Real.pi_pos]
  have h0 : 0 ≤ erratum4Angles 0 := by simp [erratum4Angles]
  have hn_lt : erratum4Angles (Fin.last 2) < 2 * π := by
    simp [erratum4Angles]; linarith [Real.pi_pos]
  have hspan : erratum4Angles (Fin.last 2) - erratum4Angles 0 < 2 * π := by
    simp [erratum4Angles]; linarith [Real.pi_pos]
  have hgap0 : gap erratum4Angles 0 = π / 2 := by
    rw [gap_apply, nextAngle_apply]; simp [erratum4Angles, show finRotate 3 0 = 1 by decide]
  refine ⟨hmono, h0, hn_lt, hspan, by rw [hgap0]; linarith, fun hconv ↦ ?_⟩
  let s : ℝ := Real.sqrt 2 / 2
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := by nlinarith [Real.sqrt_nonneg 2]
  let z := circlePts erratum4Angles
  have hz0 : z 0 = 1 := by simp [z, erratum4Angles]
  have hz1 : z 1 = I := by apply Complex.ext <;> simp [z, erratum4Angles]
  have hφ2 : erratum4Angles 2 = 5 * π / 4 := rfl
  have hz2 : z 2 = -(s : ℂ) - (s : ℂ) * I := by
    apply Complex.ext
    · rw [show z 2 = Complex.exp ((erratum4Angles 2 : ℂ) * I) from rfl, hφ2,
        Complex.exp_ofReal_mul_I_re, show (5 * π / 4 : ℝ) = π / 4 + π by ring,
        Real.cos_add_pi, Real.cos_pi_div_four]
      simp [s]
    · rw [show z 2 = Complex.exp ((erratum4Angles 2 : ℂ) * I) from rfl, hφ2,
        Complex.exp_ofReal_mul_I_im, show (5 * π / 4 : ℝ) = π / 4 + π by ring,
        Real.sin_add_pi, Real.sin_pi_div_four]
      simp [s]
  let w : ℂ := ((1 - s : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * I
  have hz_inj : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only at hab
    · rfl
    · exfalso; change z 0 = z 1 at hab; rw [hz0, hz1, Complex.ext_iff] at hab; simp at hab
    · exfalso; change z 0 = z 2 at hab; rw [hz0, hz2, Complex.ext_iff] at hab
      simp at hab; linarith
    · exfalso; change z 1 = z 0 at hab; rw [hz1, hz0, Complex.ext_iff] at hab; simp at hab
    · rfl
    · exfalso; change z 1 = z 2 at hab; rw [hz1, hz2, Complex.ext_iff] at hab
      simp at hab; linarith
    · exfalso; change z 2 = z 0 at hab; rw [hz2, hz0, Complex.ext_iff] at hab
      simp at hab; linarith
    · exfalso; change z 2 = z 1 at hab; rw [hz2, hz1, Complex.ext_iff] at hab
      simp at hab; linarith
    · rfl
  have hw_not : w ∉ Set.range z := by
    rintro ⟨i, hi⟩
    fin_cases i
    · change z 0 = w at hi; rw [hz0, Complex.ext_iff] at hi; simp [w] at hi; linarith
    · change z 1 = w at hi; rw [hz1, Complex.ext_iff] at hi; simp [w] at hi; linarith
    · change z 2 = w at hi; rw [hz2, Complex.ext_iff] at hi; simp [w] at hi; linarith
  have hn0 : nodalProd z w 0 = (2 * s : ℝ) • (1 - I) := by
    have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [nodalProd_apply, he, Finset.prod_pair (by decide), hz0, hz1, hz2]
    apply Complex.ext <;> simp [w, Complex.real_smul] <;> nlinarith [hs_sq]
  have hn1 : nodalProd z w 1 = (2 * s : ℝ) • (1 - I) := by
    have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [nodalProd_apply, he, Finset.prod_pair (by decide), hz0, hz1, hz2]
    apply Complex.ext <;> simp [w, Complex.real_smul] <;> nlinarith [hs_sq]
  have hn2 : nodalProd z w 2 = (2 * (1 + s) : ℝ) • (1 - I) := by
    have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [nodalProd_apply, he, Finset.prod_pair (by decide), hz0, hz1, hz2]
    apply Complex.ext <;> simp [w, Complex.real_smul] <;> nlinarith [hs_sq]
  have hsame : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ →
      SameRay ℝ (r₁ • (1 - I)) (r₂ • (1 - I)) := fun {r₁ r₂} hr₁ hr₂ ↦
    Or.inr (Or.inr ⟨r₂, r₁, hr₂, hr₁, by rw [smul_smul, smul_smul, mul_comm]⟩)
  have hnp : ∀ k : Fin 3, ∃ r : ℝ, 0 < r ∧ nodalProd z w k = r • (1 - I) := fun k ↦ by
    fin_cases k
    · exact ⟨2 * s, by positivity, hn0⟩
    · exact ⟨2 * s, by positivity, hn1⟩
    · exact ⟨2 * (1 + s), by positivity, hn2⟩
  have hw_mem : w ∈ polyHullDeg₁ (2 : ℕ∞) (Set.range z) :=
    (mem_polyHullDeg₁_range_iff_sameRay hz_inj hw_not).mpr fun i j ↦ by
      obtain ⟨r₁, hr₁, h₁⟩ := hnp i
      obtain ⟨r₂, hr₂, h₂⟩ := hnp j
      rw [h₁, h₂]
      exact hsame hr₁ hr₂
  exact hw_not (hconv hw_mem)

/-- **Universal refutation of literal Proposition `(ii)` (`main.tex:530`)**: dropping $i \neq j$
makes the stated criterion false already for $n = 2$. -/
theorem refute_circleProp_ii_literal :
    ¬ ∀ (n : ℕ) (_hn : 1 < n) (φ : Fin (n + 1) → ℝ)
        (_hmono : StrictMono φ) (_hφ0 : 0 ≤ φ 0) (_hφn : φ (Fin.last n) < 2 * π)
        (_hspan : φ (Fin.last n) - φ 0 < 2 * π)
        (_hsum : ∃ i j : Fin (n + 1), gap φ i + gap φ j ≤ 2 * π / (n : ℝ)),
      IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) := by
  intro h
  obtain ⟨hmono, h0, hn_lt, hspan, hgap, hnot⟩ := erratum4_circle_counterexample
  exact hnot (h 2 (by decide) erratum4Angles hmono h0 hn_lt hspan ⟨0, 0, hgap⟩)

/-- Auxiliary ratio $g_n(\delta) = \frac{\sin \delta \cos(n\delta)}{\sin((n - 1)\delta)}$
governing the signed projection of the reflection of $z_k$ across $c_{k-1} c_k$. -/
@[expose] noncomputable def hullCircleRatio (n : ℕ) (δ : ℝ) : ℝ :=
  Real.sin δ * Real.cos ((n : ℝ) * δ) / Real.sin (((n : ℝ) - 1) * δ)

theorem hullCircleRatio_def (n : ℕ) (δ : ℝ) :
    hullCircleRatio n δ = Real.sin δ * Real.cos ((n : ℝ) * δ) / Real.sin (((n : ℝ) - 1) * δ) :=
  rfl

@[simp, grind =]
theorem hullCircleRatio_apply (n : ℕ) (δ : ℝ) :
    hullCircleRatio n δ = Real.sin δ * Real.cos ((n : ℝ) * δ) / Real.sin (((n : ℝ) - 1) * δ) :=
  rfl

private lemma abs_sin_nat_mul_lt :
    ∀ {m : ℕ}, 2 ≤ m → ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 π →
      |Real.sin ((m : ℝ) * θ)| < (m : ℝ) * Real.sin θ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos_lt : |Real.cos θ| < 1 :=
      abs_lt.mpr ⟨by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin],
        by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]⟩
    rw [Nat.cast_ofNat, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hsin]
    nlinarith
  | succ m hm ih =>
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((m : ℝ) * θ) * Real.cos θ| + |Real.cos ((m : ℝ) * θ) * Real.sin θ| :=
          abs_add_le (Real.sin ((m : ℝ) * θ) * Real.cos θ) (Real.cos ((m : ℝ) * θ) * Real.sin θ)
      _ = |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((m : ℝ) * θ)| * 1 + 1 * Real.sin θ := by
          rw [abs_of_pos hsin]
          exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin.le)
      _ < (m : ℝ) * Real.sin θ + Real.sin θ := by linarith [ih hθ]
      _ = ((m : ℝ) + 1) * Real.sin θ := by ring

private lemma strictAntiOn_hullCircleRatio {n : ℕ} (hn : 1 < n) :
    StrictAntiOn (hullCircleRatio n) (Set.Ioo 0 (π / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hderiv : ∀ δ ∈ Set.Ioo 0 (π / (n : ℝ)), HasDerivAt (hullCircleRatio n)
      (((Real.sin (2 * (n : ℝ) * δ) - (n : ℝ) * Real.sin (2 * δ)) / 2) /
        Real.sin (((n : ℝ) - 1) * δ) ^ 2) δ := fun δ hδ ↦ by
    have hnδ_lt : (n : ℝ) * δ < π := by
      have := (lt_div_iff₀ hn_pos).mp hδ.2; linarith
    have hsin_den : 0 < Real.sin (((n : ℝ) - 1) * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hδ.1) (by nlinarith [hδ.1])
    have hnum : HasDerivAt (fun x ↦ Real.sin x * Real.cos ((n : ℝ) * x))
        (Real.cos δ * Real.cos ((n : ℝ) * δ) +
          Real.sin δ * (-Real.sin ((n : ℝ) * δ) * (n : ℝ))) δ :=
      (Real.hasDerivAt_sin δ).mul (by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cos ((n : ℝ) * δ)).comp δ ((hasDerivAt_id δ).const_mul (n : ℝ)))
    have hden : HasDerivAt (fun x ↦ Real.sin (((n : ℝ) - 1) * x))
        (Real.cos (((n : ℝ) - 1) * δ) * ((n : ℝ) - 1)) δ := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (((n : ℝ) - 1) * δ)).comp δ
          ((hasDerivAt_id δ).const_mul ((n : ℝ) - 1))
    have hs_add : Real.sin ((n : ℝ) * δ) = Real.sin (((n : ℝ) - 1) * δ) * Real.cos δ +
        Real.cos (((n : ℝ) - 1) * δ) * Real.sin δ := by rw [← Real.sin_add]; congr 1; ring
    have hc_sub : Real.cos δ = Real.cos ((n : ℝ) * δ) * Real.cos (((n : ℝ) - 1) * δ) +
        Real.sin ((n : ℝ) * δ) * Real.sin (((n : ℝ) - 1) * δ) := by
      rw [← Real.cos_sub]; congr 1; ring
    have hs2n : Real.sin (2 * (n : ℝ) * δ) =
        2 * Real.sin ((n : ℝ) * δ) * Real.cos ((n : ℝ) * δ) := by
      rw [show 2 * (n : ℝ) * δ = 2 * ((n : ℝ) * δ) by ring, Real.sin_two_mul]
    have hs2d : Real.sin (2 * δ) = 2 * Real.sin δ * Real.cos δ := Real.sin_two_mul δ
    have hnum_eq : (Real.cos δ * Real.cos ((n : ℝ) * δ) +
          Real.sin δ * (-Real.sin ((n : ℝ) * δ) * (n : ℝ))) * Real.sin (((n : ℝ) - 1) * δ) -
        Real.sin δ * Real.cos ((n : ℝ) * δ) * (Real.cos (((n : ℝ) - 1) * δ) * ((n : ℝ) - 1)) =
        (Real.sin (2 * (n : ℝ) * δ) - (n : ℝ) * Real.sin (2 * δ)) / 2 := by
      linear_combination -(1 / 2 : ℝ) * hs2n + ((n : ℝ) / 2) * hs2d -
        Real.cos ((n : ℝ) * δ) * hs_add + (n : ℝ) * Real.sin δ * hc_sub
    have hdiv := (hnum.div hden hsin_den.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (hullCircleRatio_apply n _).symm)
    rwa [hnum_eq] at hdiv
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun δ hδ ↦ (hderiv δ hδ).continuousAt.continuousWithinAt) fun δ hδ ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hδ; rw [(hderiv δ hδ).deriv]
  have hnδ_lt : (n : ℝ) * δ < π := by
    have := (lt_div_iff₀ hn_pos).mp hδ.2; linarith
  have h2δ_lt : 2 * δ < π := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hδ.1]
  have hsin_lt : Real.sin (2 * (n : ℝ) * δ) < (n : ℝ) * Real.sin (2 * δ) := by
    rw [show 2 * (n : ℝ) * δ = (n : ℝ) * (2 * δ) by ring]
    exact (le_abs_self _).trans_lt (abs_sin_nat_mul_lt hn ⟨by linarith [hδ.1], h2δ_lt⟩)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by linarith) hδ.1) (by nlinarith [hδ.1])))

private lemma complex_eq_areaForm_div_norm_sq_mul_I {d v : ℂ} (hv : v ≠ 0)
    (hinner : ⟪d, v⟫ = 0) :
    d = ((Complex.orientation.areaForm v d / ‖v‖ ^ 2 : ℝ) : ℂ) * (I * v) := by
  have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hden : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    rw [← hsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hin : d.re * v.re + d.im * v.im = 0 := by
    rw [Complex.inner] at hinner
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hinner
    linarith
  have harea : Complex.orientation.areaForm v d = v.re * d.im - v.im * d.re := by
    simp only [Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, Complex.I_re, Complex.I_im, one_mul, harea, hsq]
  · field_simp [hden]; linear_combination v.re * hin
  · field_simp [hden]; linear_combination v.im * hin

private lemma im_div_finRotate_eq_mul_sub {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ))
    (j : Fin (n + 1)) :
    let k := finRotate (n + 1) j
    ∃ t > (0 : ℝ), (w / circlePts φ k).im =
      t * (hullCircleRatio n (gap φ k / 2) - hullCircleRatio n (gap φ j / 2)) := by
  intro k
  have hk_ne : k ≠ j := fun h ↦ by
    by_cases hj : j.val + 1 < n + 1
    · have h1 := congrArg Fin.val h
      dsimp only [k] at h1
      rw [Fin.coe_finRotate_of_add_one_lt hj] at h1
      omega
    · have hjv : j.val = n := by have := j.isLt; omega
      have hj_last : j = Fin.last n := Fin.ext hjv
      have h1 := congrArg Fin.val h
      dsimp only [k] at h1
      rw [hj_last, finRotate_last, Fin.val_zero, Fin.val_last] at h1
      omega
  have hsum_gt : 2 * π / (n : ℝ) < gap φ j + gap φ k := by
    by_contra! hle
    exact hw.2 (isPolynomiallyConvexDeg₁_of_exists_add_gap_le hn hmono hspan ⟨j, k, hk_ne.symm, hle⟩
      hw.1)
  set δj := gap φ j / 2; set δk := gap φ k / 2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hδj_pos : 0 < δj := half_pos (gap_pos_and_lt_two_pi (by omega) hmono hspan j).1
  have hδk_pos : 0 < δk := half_pos (gap_pos_and_lt_two_pi (by omega) hmono hspan k).1
  have hnδj_lt : (n : ℝ) * δj < π := by
    have := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw j
    dsimp only [δj]; rw [lt_div_iff₀ hn_pos] at this; linarith
  have hnδk_lt : (n : ℝ) * δk < π := by
    have := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw k
    dsimp only [δk]; rw [lt_div_iff₀ hn_pos] at this; linarith
  have hδj_lt_pi : δj < π := by nlinarith
  have hδk_lt_pi : δk < π := by nlinarith
  have hsin_j : 0 < Real.sin (((n : ℝ) - 1) * δj) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hδj_pos) (by nlinarith [hδj_pos])
  have hsin_k : 0 < Real.sin (((n : ℝ) - 1) * δk) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hδk_pos) (by nlinarith [hδk_pos])
  set zk := circlePts φ k
  have hzk_norm : ‖zk‖ = 1 := norm_circlePts φ k
  have hzk_ne : zk ≠ 0 := norm_ne_zero_iff.mp (by rw [hzk_norm]; exact one_ne_zero)
  set rj := hullCircleRadius n φ j; set rk := hullCircleRadius n φ k
  have hrj_pos : 0 < rj := by
    dsimp only [rj]; rw [hullCircleRadius_apply]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hδj_pos hδj_lt_pi)
      (by convert hsin_j using 2; dsimp only [δj]; ring)
  have hrk_pos : 0 < rk := by
    dsimp only [rk]; rw [hullCircleRadius_apply]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hδk_pos hδk_lt_pi)
      (by convert hsin_k using 2; dsimp only [δk]; ring)
  set a := (hullCircleCenter n φ j - zk) / zk
  set b := (hullCircleCenter n φ k - zk) / zk
  set d := (w - zk) / zk
  have hsin_j' : Real.sin (((n : ℝ) - 1) * gap φ j / 2) ≠ 0 := by
    rw [show ((n : ℝ) - 1) * gap φ j / 2 = ((n : ℝ) - 1) * δj by dsimp only [δj]; ring]
    exact hsin_j.ne'
  have hsin_k' : Real.sin (((n : ℝ) - 1) * gap φ k / 2) ≠ 0 := by
    rw [show ((n : ℝ) - 1) * gap φ k / 2 = ((n : ℝ) - 1) * δk by dsimp only [δk]; ring]
    exact hsin_k.ne'
  obtain ⟨_, hj_sub⟩ := circlePts_sub_hullCircleCenter φ j hsin_j'
  obtain ⟨hk_sub, _⟩ := circlePts_sub_hullCircleCenter φ k hsin_k'
  have ha_eq : a = (rj : ℂ) * Complex.exp (((-(n : ℝ) * δj : ℝ) : ℂ) * I) := by
    have hzk_eq : zk = Complex.exp ((nextAngle φ j : ℂ) * I) := circlePts_finRotate φ j
    rw [show a = -(circlePts φ (finRotate (n + 1) j) - hullCircleCenter n φ j) / zk from by
        dsimp only [a, zk]; rw [neg_sub],
      hj_sub, hzk_eq, neg_mul, neg_neg, mul_div_assoc, ← Complex.exp_sub]
    congr 2; dsimp only [δj]; rw [gap_apply]; push_cast; ring
  have hb_eq : b = (rk : ℂ) * Complex.exp ((((n : ℝ) * δk : ℝ) : ℂ) * I) := by
    have hzk_eq : zk = Complex.exp ((φ k : ℂ) * I) := circlePts_apply φ k
    rw [show b = -(circlePts φ k - hullCircleCenter n φ k) / zk from by
        dsimp only [b, zk]; rw [neg_sub],
      hk_sub, hzk_eq, neg_mul, neg_neg, mul_div_assoc, ← Complex.exp_sub]
    congr 2; dsimp only [δk]; rw [gap_apply]; push_cast; ring
  have ha_re : a.re = hullCircleRatio n δj := by
    rw [ha_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, show -(n : ℝ) * δj = -((n : ℝ) * δj) by ring, Real.cos_neg,
      hullCircleRatio_apply]
    dsimp only [rj]; rw [hullCircleRadius_apply]; dsimp only [δj]
    rw [show ((n : ℝ) - 1) * gap φ j / 2 = ((n : ℝ) - 1) * (gap φ j / 2) by ring,
      div_mul_eq_mul_div]
  have hb_re : b.re = hullCircleRatio n δk := by
    rw [hb_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, hullCircleRatio_apply]
    dsimp only [rk]; rw [hullCircleRadius_apply]; dsimp only [δk]
    rw [show ((n : ℝ) - 1) * gap φ k / 2 = ((n : ℝ) - 1) * (gap φ k / 2) by ring,
      div_mul_eq_mul_div]
  have harea_neg : Complex.orientation.areaForm a b < 0 := by
    have hstar_a : star a = (rj : ℂ) * Complex.exp ((((n : ℝ) * δj : ℝ) : ℂ) * I) := by
      rw [ha_eq, star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        star_exp_ofReal_mul_I]
      congr 3; push_cast; ring
    have hprod : star a * b =
        ((rj * rk : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * (δj + δk) : ℝ) : ℂ) * I) := by
      rw [hstar_a, hb_eq, mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf
    rw [Complex.areaForm, ← Complex.star_def, hprod, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hsum_pi : π < (n : ℝ) * (δj + δk) := by
      have h1 := mul_lt_mul_of_pos_right hsum_gt hn_pos
      field_simp [hn_pos.ne'] at h1
      dsimp only [δj, δk]; linarith
    have hsin_neg : Real.sin ((n : ℝ) * (δj + δk)) < 0 := by
      rw [show (n : ℝ) * (δj + δk) = -((2 * π - (n : ℝ) * (δj + δk)) - 2 * π) by ring,
        Real.sin_neg, Real.sin_sub_two_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg (mul_pos hrj_pos hrk_pos) hsin_neg
  have hba_ne : b - a ≠ 0 := fun h0 ↦ by
    have : a = b := (sub_eq_zero.mp h0).symm
    rw [this, Complex.orientation.areaForm_apply_self] at harea_neg; linarith
  have hd_ne : d ≠ 0 := fun h0 ↦
    hw.2 ⟨k, (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hzk_ne)).symm⟩
  have ha_norm : ‖a‖ = rj := by
    rw [ha_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrj_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hb_norm : ‖b‖ = rk := by
    rw [hb_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hda : ‖d - a‖ = ‖a‖ := by
    rw [show d - a = (w - hullCircleCenter n φ j) / zk by dsimp only [d, a]; ring,
      norm_div, hzk_norm, div_one, ha_norm]
    exact norm_sub_hullCircleCenter_eq_of_mem_polyHullDeg₁ hn hmono hspan hw j
  have hdb : ‖d - b‖ = ‖b‖ := by
    rw [show d - b = (w - hullCircleCenter n φ k) / zk by dsimp only [d, b]; ring,
      norm_div, hzk_norm, div_one, hb_norm]
    exact norm_sub_hullCircleCenter_eq_of_mem_polyHullDeg₁ hn hmono hspan hw k
  have hda_sq : 2 * ⟪d, a⟫ = ‖d‖ ^ 2 := by
    have h := congrArg (· ^ 2) hda; rw [norm_sub_sq_real] at h; linarith
  have hdb_sq : 2 * ⟪d, b⟫ = ‖d‖ ^ 2 := by
    have h := congrArg (· ^ 2) hdb; rw [norm_sub_sq_real] at h; linarith
  set t := Complex.orientation.areaForm (b - a) d / ‖b - a‖ ^ 2
  have hd_repr : d = (t : ℂ) * (I * (b - a)) :=
    complex_eq_areaForm_div_norm_sq_mul_I hba_ne (by rw [inner_sub_right]; linarith)
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    rw [ht0, Complex.ofReal_zero, zero_mul] at hd_repr; exact hd_ne hd_repr
  have hinner_Ia : ⟪I * (b - a), a⟫ = -Complex.orientation.areaForm a b := by
    simp only [Complex.inner, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.areaForm, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have ht_pos : 0 < t := by
    have hd_sq : ‖d‖ ^ 2 = t ^ 2 * ‖b - a‖ ^ 2 := by
      rw [hd_repr, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        one_mul, mul_pow, sq_abs]
    have h2da : 2 * ⟪d, a⟫ = 2 * t * (-Complex.orientation.areaForm a b) := by
      rw [hd_repr, ← Complex.real_smul, real_inner_smul_left, hinner_Ia]; ring
    have ht_eq : t = 2 * (-Complex.orientation.areaForm a b) / ‖b - a‖ ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hba_ne))
        (mul_left_cancel₀ ht_ne (by linarith))
    rw [ht_eq]
    exact div_pos (mul_pos (by norm_num) (neg_pos.mpr harea_neg))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hba_ne))
  refine ⟨t, ht_pos, ?_⟩
  rw [show w / zk = 1 + d by dsimp only [d]; field_simp [hzk_ne]; ring, Complex.add_im,
    Complex.one_im, zero_add, hd_repr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.sub_re, ha_re, hb_re]

/-- **Proposition `(iii)`** (`main.tex:531`): for $n > 1$, every extra hull point
$w \in \mathcal{P}_n(\{z_0, \dots, z_n\}) \setminus \{z_0, \dots, z_n\}$ lies in the triangle
$\mathrm{conv}\{z_j, 0, z_{j+1}\}$ for every $j$ minimizing the angular gap $\Delta_j$. -/
theorem mem_triangle_of_mem_polyHullDeg₁_of_min_gap {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ))
    (j : Fin (n + 1)) (hmin : ∀ k : Fin (n + 1), gap φ j ≤ gap φ k) :
    w ∈ convexHull ℝ ({circlePts φ j, 0, circlePts φ (finRotate (n + 1) j)} : Set ℂ) := by
  let g := hullCircleRatio n
  have hg_anti := strictAntiOn_hullCircleRatio hn
  have hmem_ioo : ∀ i : Fin (n + 1), gap φ i / 2 ∈ Set.Ioo 0 (π / (n : ℝ)) := fun i ↦
    ⟨half_pos (gap_pos_and_lt_two_pi (by omega) hmono hspan i).1,
      by have := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw i
         linarith [show 2 * π / (n : ℝ) = 2 * (π / (n : ℝ)) by ring]⟩
  obtain ⟨t₁, ht₁_pos, him₁⟩ := im_div_finRotate_eq_mul_sub hn hmono hspan hw j
  have him_next_le : (w / circlePts φ (finRotate (n + 1) j)).im ≤ 0 := by
    rw [him₁]
    exact mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le (sub_nonpos.mpr
      (hg_anti.antitoneOn (hmem_ioo j) (hmem_ioo _) (div_le_div_of_nonneg_right (hmin _)
        (by norm_num))))
  let jp := (finRotate (n + 1)).symm j
  obtain ⟨t₂, ht₂_pos, him₂⟩ := im_div_finRotate_eq_mul_sub hn hmono hspan hw jp
  rw [Equiv.apply_symm_apply _ j] at him₂
  have him_j_ge : 0 ≤ (w / circlePts φ j).im := by
    rw [him₂]
    exact mul_nonneg ht₂_pos.le (sub_nonneg.mpr
      (hg_anti.antitoneOn (hmem_ioo j) (hmem_ioo jp) (div_le_div_of_nonneg_right (hmin jp)
        (by norm_num))))
  set z₀ := circlePts φ j; set z₁ := circlePts φ (finRotate (n + 1) j)
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by simp [z₀])
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by simp [z₁])
  have hD_pos : 0 < Complex.orientation.areaForm z₀ z₁ := by
    rw [areaForm_complex_pos_iff_im_div_pos hz₀_ne,
      show z₁ / z₀ = Complex.exp ((gap φ j : ℂ) * I) by
        dsimp only [z₀, z₁]; rw [circlePts_finRotate, circlePts_apply, ← Complex.exp_sub,
          gap_apply]
        congr 1; push_cast; ring, Complex.exp_ofReal_mul_I_im]
    have hgap_lt_pi : gap φ j < π := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlt := gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw j
      have hle : 2 * π / (n : ℝ) ≤ π :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by nlinarith [Real.pi_pos])
      linarith
    exact Real.sin_pos_of_pos_of_lt_pi (gap_pos_and_lt_two_pi (by omega) hmono hspan j).1
      hgap_lt_pi
  have hw_int := interior_hull_of_mem_polyHullDeg₁_circle hn hmono hspan hw
  have hedge_pos : 0 < Complex.orientation.areaForm (z₁ - z₀) (w - z₀) := by
    have hP := circlePts_isStrictlyPosConvex hn hmono hspan
    have hm := mem_iInter.mp (hP.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hw_int) j
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hm
    exact hm
  set D := Complex.orientation.areaForm z₀ z₁
  set a := Complex.orientation.areaForm w z₁ / D
  set b := Complex.orientation.areaForm z₀ w / D
  set c := 1 - a - b
  have ha_num : 0 ≤ Complex.orientation.areaForm w z₁ := by
    rw [Complex.orientation.areaForm_swap w z₁, neg_nonneg]
    exact not_lt.mp fun h ↦ him_next_le.not_gt ((areaForm_complex_pos_iff_im_div_pos hz₁_ne).mp h)
  have hb_num : 0 ≤ Complex.orientation.areaForm z₀ w :=
    (areaForm_complex_nonneg_iff_im_div_nonneg hz₀_ne).mpr him_j_ge
  have hc_pos : 0 < c := by
    have hid : Complex.orientation.areaForm (z₁ - z₀) (w - z₀) =
        D - Complex.orientation.areaForm w z₁ - Complex.orientation.areaForm z₀ w := by
      simp only [Complex.areaForm, D, Complex.sub_re, Complex.sub_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hc_eq : c = Complex.orientation.areaForm (z₁ - z₀) (w - z₀) / D := by
      dsimp only [c, a, b]; rw [hid]; field_simp [hD_pos.ne']
    exact hc_eq ▸ div_pos hedge_pos hD_pos
  have hw_comb : c • (0 : ℂ) + a • z₀ + b • z₁ = w := by
    have hcr : Complex.orientation.areaForm w z₁ • z₀ + Complex.orientation.areaForm z₀ w • z₁ =
        D • w := by
      apply Complex.ext <;> simp only [Complex.areaForm, D, Complex.add_re,
        Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul,
        sub_zero, add_zero] <;> ring
    dsimp only [a, b]
    rw [smul_zero, zero_add, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add,
      hcr, smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
  let v : Fin 3 → ℂ := ![z₀, 0, z₁]
  let wt : Fin 3 → ℝ := ![a, c, b]
  have hmem : ∑ i : Fin 3, wt i • v i ∈ convexHull ℝ ({z₀, 0, z₁} : Set ℂ) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_)
      (by simp [Fin.sum_univ_three, wt, c]; ring)
      (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp [v]))
    fin_cases i
    · exact div_nonneg ha_num hD_pos.le
    · exact hc_pos.le
    · exact div_nonneg hb_num hD_pos.le
  have hw_sum : ∑ i : Fin 3, wt i • v i = w := by
    rw [Fin.sum_univ_three]
    change a • z₀ + c • (0 : ℂ) + b • z₁ = w
    rw [← hw_comb]; abel
  exact hw_sum ▸ hmem

end Papers.arxiv_2403_14529
