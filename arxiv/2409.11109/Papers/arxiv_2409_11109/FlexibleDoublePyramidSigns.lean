module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11109.FlexibleDoublePyramid

/-!
# Dihedral-Sign Sensitivity on Concave Flexible Double Pyramids

Formalizes Section III.C (*About non-convexity: testing the sign of the dihedral angles*,
`IsingCheck-arxiv-vf.tex` lines 2036–2084) on the 3D flexible double
pyramid across both concave regimes (`2 < z` and `z < 0`, Section II line 1439), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_11109.loopPolynomial_signedGeometricCoupling_not_eq_zero_iff`: global
  dihedral sign-flip invariance of the zero locus of `loopPolynomial` on any finite multigraph.
- `Papers.arxiv_2409_11109.flexSignedEdgeWeight`: Boolean dihedral-sign-configured 3D edge-weight
  assignment on `cubeGraph`.
- `Papers.arxiv_2409_11109.flexSignedEdgeWeight_concave_sensitivity`,
  `Papers.arxiv_2409_11109.flexSignedEdgeWeight_benchmark_one_three`: for all `0 < h` and `2 < z`
  (where upper base edge `BC` is concave), the convex-positive sign configuration
  `fun e ↦ decide (e ≠ 0)` and its global negation give `loopPolynomial cubeGraph = 0`, whereas
  forcing all `+1` dihedral signs gives `loopPolynomial cubeGraph ≠ 0`.
- `Papers.arxiv_2409_11109.flexSignedEdgeWeight_concave_neg_sensitivity`: symmetric result across
  all `0 < h` and `z < 0` (where lower base edge `AD` is concave) for `fun e ↦ decide (e ≠ 1)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open Finset Function Set Graph
open scoped EuclideanGeometry InnerProductSpace

/-- Global dihedral sign-flip zero-locus invariance for `signedGeometricCoupling` on any finite
multigraph `G` (Section III.C, lines 2041–2043). -/
theorem loopPolynomial_signedGeometricCoupling_not_eq_zero_iff {V E : Type*} (G : Graph V E)
    [Fintype E(G)] (ε : E(G) → Bool) (θ φs φt : E(G) → ℝ) :
    loopPolynomial G (fun e ↦ signedGeometricCoupling (!ε e) (θ e) (φs e) (φt e)) = 0 ↔
      loopPolynomial G (fun e ↦ signedGeometricCoupling (ε e) (θ e) (φs e) (φt e)) = 0 := by
  simp_rw [signedGeometricCoupling_not]
  exact loopPolynomial_star_eq_zero_iff G _

/-- Boolean dihedral-sign-configured 3D edge-weight assignment on `cubeGraph` for the flexible
double pyramid (Section III.C, Figure 18). -/
noncomputable def flexSignedEdgeWeight (h z : ℝ) (ε : Fin 12 → Bool) (e : E(cubeGraph)) : ℂ :=
  signedGeometricCoupling (ε e.1)
    (unsignedDihedralAngle (flexEdgeP h z e.1) (flexEdgeQ h z e.1)
      (flexEdgeR h z e.1) (flexEdgeS h z e.1))
    (∠ (flexEdgeP h z e.1) (flexEdgeR h z e.1) (flexEdgeQ h z e.1))
    (∠ (flexEdgeQ h z e.1) (flexEdgeS h z e.1) (flexEdgeP h z e.1))

/-- Definitional unfolding of `flexSignedEdgeWeight`. -/
theorem flexSignedEdgeWeight_def (h z : ℝ) (ε : Fin 12 → Bool) (e : E(cubeGraph)) :
    flexSignedEdgeWeight h z ε e =
      signedGeometricCoupling (ε e.1)
        (unsignedDihedralAngle (flexEdgeP h z e.1) (flexEdgeQ h z e.1)
          (flexEdgeR h z e.1) (flexEdgeS h z e.1))
        (∠ (flexEdgeP h z e.1) (flexEdgeR h z e.1) (flexEdgeQ h z e.1))
        (∠ (flexEdgeQ h z e.1) (flexEdgeS h z e.1) (flexEdgeP h z e.1)) := by rfl

/-- Pointwise evaluation of `flexSignedEdgeWeight`. -/
@[simp, grind =] theorem flexSignedEdgeWeight_apply (h z : ℝ) (ε : Fin 12 → Bool) (e : Fin 12)
    (he : e ∈ E(cubeGraph)) :
    flexSignedEdgeWeight h z ε ⟨e, he⟩ =
      signedGeometricCoupling (ε e)
        (unsignedDihedralAngle (flexEdgeP h z e) (flexEdgeQ h z e)
          (flexEdgeR h z e) (flexEdgeS h z e))
        (∠ (flexEdgeP h z e) (flexEdgeR h z e) (flexEdgeQ h z e))
        (∠ (flexEdgeQ h z e) (flexEdgeS h z e) (flexEdgeP h z e)) := by rfl

private lemma flex_triple_nonneg_iff_of_gt_two {h z : ℝ} (hh : 0 < h) (hz : 2 < z) (e : Fin 12) :
    decide (e ≠ 0) = true ↔
      0 ≤ dihedralTripleProduct (flexEdgeP h z e) (flexEdgeQ h z e)
        (flexEdgeR h z e) (flexEdgeS h z e) := by
  by_cases he0 : e = 0
  · subst he0
    simp [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
      (dihedralTripleProduct_flexBC_signs hh z).2.2.mpr hz]
  · by_cases he1 : e = 1
    · subst he1
      simp [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
        ((dihedralTripleProduct_flexAD_signs hh z).1.mpr (by linarith)).le]
    · simp [he0, (dihedralTripleProduct_flexOtherEdges_pos hh z e he0 he1).le]

/-- When `0 < h` and `2 < z`, the convex-positive sign configuration `fun e ↦ decide (e ≠ 0)`
reproduces `flexDoublePyramidEdgeWeight h z`. -/
theorem flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_gt_two {h z : ℝ} (hh : 0 < h)
    (hz : 2 < z) (e : E(cubeGraph)) :
    flexSignedEdgeWeight h z (fun i ↦ decide (i ≠ 0)) e = flexDoublePyramidEdgeWeight h z e := by
  rw [flexSignedEdgeWeight_def, flexDoublePyramidEdgeWeight_def,
    edgeGeometricCoupling_eq_signedGeometricCoupling (flex_triple_nonneg_iff_of_gt_two hh hz e.1)]

/-- When `0 < h` and `2 < z`, setting all 12 signs to `+1` (`true`) conjugates `flexYu h z` while
preserving the other 11 edges. -/
theorem flexSignedEdgeWeight_all_true_eq_cubeEdgeWeight {h z : ℝ} (hh : 0 < h) (hz : 2 < z)
    (e : E(cubeGraph)) :
    flexSignedEdgeWeight h z (fun _ ↦ true) e =
      cubeEdgeWeight (star (flexYu h z)) (flexYd h z) (flexYs h z)
        (flexYsu h z) (flexYsd h z) e.1 := by
  rcases e with ⟨e, he⟩
  by_cases he0 : e = 0
  · subst he0
    have hf := edgeGeometricCoupling_eq_signedGeometricCoupling (ε := false)
      (by simpa using flex_triple_nonneg_iff_of_gt_two hh hz 0)
    rw [← flexDoublePyramidEdgeWeight_apply (he := he),
      flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z ⟨0, he⟩, cubeEdgeWeight_zero] at hf
    rw [flexSignedEdgeWeight_apply, cubeEdgeWeight_zero, hf, ← signedGeometricCoupling_not]
    rfl
  · rw [show flexSignedEdgeWeight h z (fun _ ↦ true) ⟨e, he⟩ =
        flexSignedEdgeWeight h z (fun i ↦ decide (i ≠ 0)) ⟨e, he⟩ by
        simp [flexSignedEdgeWeight_def, he0],
      flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_gt_two hh hz ⟨e, he⟩,
      flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z ⟨e, he⟩]
    fin_cases e
    · exact absurd rfl he0
    all_goals simp only [cubeEdgeWeight_def]

private lemma flex_concave_factor_ne_zero (h : ℝ) (hh : 0 < h) (z : ℝ) :
    flexYs h z * (1 + flexYsd h z ^ 2) ^ 2 +
      2 * flexYd h z * flexYsd h z ^ 2 * (1 + flexYs h z ^ 2) ≠ 0 := by
  obtain ⟨hur, hvr, hw2, _, hYd, _, hYs2, _, hYsd⟩ := flex_uv_params_aux hh z
  set ur := (flexLowerLen h z + flexUpperLen h z) / 2
  set vr := (flexLowerLen h z - flexUpperLen h z) / 2
  set u : ℂ := (ur : ℂ)
  set v : ℂ := (vr : ℂ)
  set w : ℂ := Complex.I * (h : ℂ)
  set Dd := 1 + u * v + w
  set Ds := u ^ 2 - 1
  set Dsd := (u + 1) * (1 - v) * (u + v + 1)
  set Nsd := 1 + u * v + w * (u + v)
  have hvr_b := abs_lt.mp hvr
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hDs : Ds ≠ 0 := by
    push_cast [Ds, u]
    exact_mod_cast (by nlinarith : ur ^ 2 - 1 ≠ 0)
  have hDd : Dd ≠ 0 := by
    simpa [Dd, u, v, w, add_comm] using flex_c_add_Iw_ne (r := 1 + ur * vr) hh
  have hDsd : Dsd ≠ 0 := by
    push_cast [Dsd, u, v]
    exact_mod_cast mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hYs1sq : 1 + flexYs h z ^ 2 = (Ds ^ 2 - (1 - w) ^ 2) / Ds ^ 2 := by
    rw [hYs2]
    field_simp [hDs]
    linear_combination (1 - w) ^ 2 * hI2
  have hF_prod : (-Complex.I) * Dd * Ds ^ 2 * Dsd ^ 2 * (flexYs h z * (1 + flexYsd h z ^ 2) ^ 2 +
        2 * flexYd h z * flexYsd h z ^ 2 * (1 + flexYs h z ^ 2)) =
      (1 - w) * Ds * Dd * (Dsd + Nsd) ^ 2 + 2 * Nsd * Dsd * (Ds ^ 2 - (1 - w) ^ 2) := by
    rw [hYs1sq, hYs2, hYd, hYsd, one_add_div hDsd]
    field_simp [hDs, hDd, hDsd]
    linear_combination (-(1 - w) * Ds * Dd * (Dsd + Nsd) ^ 2 -
      2 * Nsd * Dsd * (Ds ^ 2 - (1 - w) ^ 2)) * hI2
  let Wr := 1 - (ur ^ 2 - 1) * (1 - vr ^ 2)
  let W : ℂ := (Wr : ℂ)
  have hw2' : w ^ 2 = W := by simpa [W, Wr, u, v] using hw2
  let r0 := 4 * (ur + 1) ^ 2 * (ur - 1) ^ 2 * (1 - vr) * (ur + vr + 1) *
    (2 * vr - vr ^ 3 + 2 * ur + 2 * ur * vr - ur * vr ^ 2 - ur * vr ^ 3 +
      ur ^ 2 + ur ^ 2 * vr - ur ^ 2 * vr ^ 2)
  let imR := 4 * (ur + 1) ^ 2 * (ur - 1) ^ 2 * (1 - vr) *
    (ur ^ 3 + 2 * ur ^ 2 * (1 + vr) + ur * (1 + (1 + vr) ^ 2) + (1 + vr))
  let q0 := (2 + 4 * vr - vr ^ 2 - 4 * vr ^ 3 + 8 * ur + 10 * ur * vr - 10 * ur * vr ^ 2 -
      5 * ur * vr ^ 3 + 11 * ur ^ 2 - 2 * ur ^ 2 * vr - 9 * ur ^ 2 * vr ^ 2 +
      2 * ur ^ 2 * vr ^ 3 - 11 * ur ^ 3 * vr + 6 * ur ^ 3 * vr ^ 2 + 3 * ur ^ 3 * vr ^ 3 -
      9 * ur ^ 4 + 6 * ur ^ 4 * vr ^ 2 - 4 * ur ^ 5 + 3 * ur ^ 5 * vr : ℝ)
  let q1 := (2 * vr + 2 * ur + 2 * ur * vr ^ 2 + ur * vr ^ 3 - 2 * ur ^ 2 * vr +
      2 * ur ^ 2 * vr ^ 2 + 2 * ur ^ 2 * vr ^ 3 - 4 * ur ^ 3 - 3 * ur ^ 3 * vr +
      2 * ur ^ 3 * vr ^ 2 + ur ^ 3 * vr ^ 3 - 4 * ur ^ 4 - 2 * ur ^ 4 * vr +
      2 * ur ^ 4 * vr ^ 2 - 2 * ur ^ 5 + ur ^ 5 * vr : ℝ)
  let q2 := (vr ^ 2 + 2 * ur * vr + ur ^ 2 - ur ^ 2 * vr ^ 2 - 2 * ur ^ 3 * vr - ur ^ 4 : ℝ)
  have hsplit : (1 - w) * Ds * Dd * (Dsd + Nsd) ^ 2 + 2 * Nsd * Dsd * (Ds ^ 2 - (1 - w) ^ 2) =
      (r0 : ℂ) + ((h * imR : ℝ) : ℂ) * Complex.I := by
    have hpoly : (1 - w) * Ds * Dd * (Dsd + Nsd) ^ 2 + 2 * Nsd * Dsd * (Ds ^ 2 - (1 - w) ^ 2) =
        (r0 : ℂ) + (imR : ℂ) * w + ((q0 : ℂ) + (q1 : ℂ) * w + (q2 : ℂ) * w ^ 2) * (w ^ 2 - W) := by
      push_cast [r0, imR, q0, q1, q2, W, Wr, Ds, Dd, Dsd, Nsd, u, v]
      ring
    rw [hpoly, hw2', sub_self, mul_zero, add_zero]
    dsimp only [w]
    push_cast
    ring
  intro hF0
  have hzero : (((1 - w) * Ds * Dd * (Dsd + Nsd) ^ 2 +
      2 * Nsd * Dsd * (Ds ^ 2 - (1 - w) ^ 2))).im = 0 := by
    rw [← hF_prod, hF0, mul_zero, Complex.zero_im]
  rw [hsplit, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hzero
  have him_pos : 0 < h * imR := mul_pos hh (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (by linarith))) (sq_pos_of_pos (by linarith))) (by linarith))
    (by nlinarith [pow_pos (by linarith : 0 < ur) 3, sq_pos_of_pos (by linarith : 0 < ur),
      sq_nonneg (1 + vr)]))
  linarith

private lemma cubeLoopPoly5_star_Yu_ne_zero {h z : ℝ} (hh : 0 < h) (hz : 2 < z) :
    cubeLoopPoly5 (star (flexYu h z)) (flexYd h z) (flexYs h z)
      (flexYsu h z) (flexYsd h z) ≠ 0 := by
  have hdiff : cubeLoopPoly5 (star (flexYu h z)) (flexYd h z) (flexYs h z) (flexYsu h z)
        (flexYsd h z) = 2 * (star (flexYu h z) - flexYu h z) * flexYsu h z ^ 2 *
      (flexYs h z * (1 + flexYsd h z ^ 2) ^ 2 +
        2 * flexYd h z * flexYsd h z ^ 2 * (1 + flexYs h z ^ 2)) := by
    have hs := cubeLoopPoly5_flex_eq_zero hh z
    have hid : cubeLoopPoly5 (star (flexYu h z)) (flexYd h z) (flexYs h z) (flexYsu h z)
          (flexYsd h z) -
        cubeLoopPoly5 (flexYu h z) (flexYd h z) (flexYs h z) (flexYsu h z) (flexYsd h z) =
        2 * (star (flexYu h z) - flexYu h z) * flexYsu h z ^ 2 *
          (flexYs h z * (1 + flexYsd h z ^ 2) ^ 2 +
            2 * flexYd h z * flexYsd h z ^ 2 * (1 + flexYs h z ^ 2)) := by
      simp only [cubeLoopPoly5_def]
      ring
    linear_combination hs + hid
  rw [hdiff]
  have hstar_ne : star (flexYu h z) - flexYu h z ≠ 0 := fun h0 ↦ by
    have hL1 : flexUpperLen h z ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_flexUpperLen hh z]
    have him := congrArg Complex.im h0
    have hyu : (flexYu h z).im = (2 - z) / (flexUpperLen h z ^ 2 - 1) := by
      rw [flexYu_eq hh z, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, hyu, Complex.zero_im] at him
    exact div_ne_zero (by linarith : 2 - z ≠ 0) hL1 (by linarith)
  have hYsu_ne : flexYsu h z ^ 2 ≠ 0 := fun h0 ↦ by
    have habs := abs_lt.mp (abs_flexLowerLen_sub_flexUpperLen_lt_two hh z)
    have hden : ((flexUpperLen h z + 1) * (flexLowerLen h z + flexUpperLen h z + 2) *
        (flexLowerLen h z - flexUpperLen h z + 2) : ℝ) ≠ 0 := mul_ne_zero
      (mul_ne_zero (by linarith [flexUpperLen_pos h z])
        (by linarith [flexLowerLen_pos h z, flexUpperLen_pos h z])) (by linarith)
    have him : (flexYsu h z ^ 2 * (((flexUpperLen h z + 1) * (flexLowerLen h z +
        flexUpperLen h z + 2) * (flexLowerLen h z - flexUpperLen h z + 2) : ℝ) : ℂ)).im = 0 := by
      rw [h0, zero_mul, Complex.zero_im]
    rw [flexYsu_sq_eq hh z, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hden)] at him
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re] at him
    linarith [mul_pos hh (flexUpperLen_pos h z)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hstar_ne) hYsu_ne)
    (flex_concave_factor_ne_zero h hh z)

/-- Concave single-edge dihedral-sign sensitivity across all `0 < h` and `2 < z` (Section III.C,
Fig. 18): `fun e ↦ decide (e ≠ 0)` and its global negation give `loopPolynomial cubeGraph = 0`,
whereas forcing all `+1` dihedral signs gives `loopPolynomial cubeGraph ≠ 0`. -/
theorem flexSignedEdgeWeight_concave_sensitivity {h z : ℝ} (hh : 0 < h) (hz : 2 < z) :
    loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 0))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 0))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun _ ↦ true)) ≠ 0 := by
  have hz1 :
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 0))) = 0 := by
    rw [show flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 0)) = flexDoublePyramidEdgeWeight h z
      from funext (flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_gt_two hh hz)]
    exact loopPolynomial_cubeGraph_flexDoublePyramid hh z
  have hz2 :
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 0))) = 0 := by
    rwa [show flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 0)) = fun e ↦
        signedGeometricCoupling (!(decide (e.1 ≠ 0))) _ _ _ from rfl,
      loopPolynomial_signedGeometricCoupling_not_eq_zero_iff]
  refine ⟨hz1, hz2, ?_⟩
  rw [loopPolynomial_cubeGraph_of_weights _ (star (flexYu h z)) (flexYd h z) (flexYs h z)
    (flexYsu h z) (flexYsd h z) (flexSignedEdgeWeight_all_true_eq_cubeEdgeWeight hh hz)]
  exact cubeLoopPoly5_star_Yu_ne_zero hh hz

/-- Concrete concave benchmark at `h = 1, z = 3` (`z > 2`, Section III.C, Figure 18). -/
theorem flexSignedEdgeWeight_benchmark_one_three :
    loopPolynomial cubeGraph (flexSignedEdgeWeight 1 3 (fun e ↦ decide (e ≠ 0))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight 1 3 (fun e ↦ !decide (e ≠ 0))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight 1 3 (fun _ ↦ true)) ≠ 0 :=
  flexSignedEdgeWeight_concave_sensitivity zero_lt_one (by norm_num)

private lemma flex_triple_nonneg_iff_of_lt_zero {h z : ℝ} (hh : 0 < h) (hz : z < 0)
    (e : Fin 12) :
    decide (e ≠ 1) = true ↔
      0 ≤ dihedralTripleProduct (flexEdgeP h z e) (flexEdgeQ h z e)
        (flexEdgeR h z e) (flexEdgeS h z e) := by
  by_cases he0 : e = 0
  · subst he0
    simp [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
      ((dihedralTripleProduct_flexBC_signs hh z).1.mpr (by linarith)).le]
  · by_cases he1 : e = 1
    · subst he1
      simp [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
        (dihedralTripleProduct_flexAD_signs hh z).2.2.mpr hz]
    · simp [he1, (dihedralTripleProduct_flexOtherEdges_pos hh z e he0 he1).le]

/-- When `0 < h` and `z < 0`, the convex-positive sign configuration `fun e ↦ decide (e ≠ 1)`
reproduces `flexDoublePyramidEdgeWeight h z`. -/
theorem flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_lt_zero {h z : ℝ} (hh : 0 < h)
    (hz : z < 0) (e : E(cubeGraph)) :
    flexSignedEdgeWeight h z (fun i ↦ decide (i ≠ 1)) e = flexDoublePyramidEdgeWeight h z e := by
  rw [flexSignedEdgeWeight_def, flexDoublePyramidEdgeWeight_def,
    edgeGeometricCoupling_eq_signedGeometricCoupling (flex_triple_nonneg_iff_of_lt_zero hh hz e.1)]

/-- When `0 < h` and `z < 0`, setting all 12 signs to `+1` (`true`) conjugates `flexYd h z` while
preserving the other 11 edges. -/
theorem flexSignedEdgeWeight_all_true_eq_cubeEdgeWeight_of_lt_zero {h z : ℝ} (hh : 0 < h)
    (hz : z < 0) (e : E(cubeGraph)) :
    flexSignedEdgeWeight h z (fun _ ↦ true) e =
      cubeEdgeWeight (flexYu h z) (star (flexYd h z)) (flexYs h z)
        (flexYsu h z) (flexYsd h z) e.1 := by
  rcases e with ⟨e, he⟩
  by_cases he1 : e = 1
  · subst he1
    have hf := edgeGeometricCoupling_eq_signedGeometricCoupling (ε := false)
      (by simpa using flex_triple_nonneg_iff_of_lt_zero hh hz 1)
    rw [← flexDoublePyramidEdgeWeight_apply (he := he),
      flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z ⟨1, he⟩, cubeEdgeWeight_one] at hf
    rw [flexSignedEdgeWeight_apply, cubeEdgeWeight_one, hf, ← signedGeometricCoupling_not]
    rfl
  · rw [show flexSignedEdgeWeight h z (fun _ ↦ true) ⟨e, he⟩ =
        flexSignedEdgeWeight h z (fun i ↦ decide (i ≠ 1)) ⟨e, he⟩ by
        simp [flexSignedEdgeWeight_def, he1],
      flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_lt_zero hh hz ⟨e, he⟩,
      flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z ⟨e, he⟩]
    fin_cases e
    · simp only [cubeEdgeWeight_def]
    · exact absurd rfl he1
    all_goals simp only [cubeEdgeWeight_def]

private def cubeLoopPoly5Sq (Yu Yd Ys Uu Ud : ℂ) : ℂ :=
  Ys ^ 2 * (Ud + Uu) ^ 2 + (1 + Ud * Uu) ^ 2 +
    2 * Ys * Yu * Uu * (1 + Ud) ^ 2 + 2 * Ys * Yd * Ud * (1 + Uu) ^ 2 +
    4 * Yu * Yd * Uu * Ud + 4 * Yu * Yd * Ys ^ 2 * Uu * Ud

private lemma cubeLoopPoly5_eq_sq (Yu Yd Ys Ysu Ysd : ℂ) :
    cubeLoopPoly5 Yu Yd Ys Ysu Ysd = cubeLoopPoly5Sq Yu Yd Ys (Ysu ^ 2) (Ysd ^ 2) := by
  rw [cubeLoopPoly5_def, cubeLoopPoly5Sq]

private lemma cubeLoopPoly5Sq_swap (Yu Yd Ys Uu Ud : ℂ) :
    cubeLoopPoly5Sq Yu Yd Ys Uu Ud = cubeLoopPoly5Sq Yd Yu Ys Ud Uu := by
  dsimp only [cubeLoopPoly5Sq]
  ring

/-- Concave single-edge dihedral-sign sensitivity across all `0 < h` and `z < 0` (where lower base
edge `AD` is concave, Section II line 1439 & Section III.C): `fun e ↦ decide (e ≠ 1)` and its
global negation give `loopPolynomial cubeGraph = 0`, whereas forcing all `+1` dihedral signs gives
`loopPolynomial cubeGraph ≠ 0`. -/
theorem flexSignedEdgeWeight_concave_neg_sensitivity {h z : ℝ} (hh : 0 < h) (hz : z < 0) :
    loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 1))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 1))) = 0 ∧
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun _ ↦ true)) ≠ 0 := by
  have hz1 :
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 1))) = 0 := by
    rw [show flexSignedEdgeWeight h z (fun e ↦ decide (e ≠ 1)) = flexDoublePyramidEdgeWeight h z
      from funext (flexSignedEdgeWeight_eq_flexDoublePyramidEdgeWeight_of_lt_zero hh hz)]
    exact loopPolynomial_cubeGraph_flexDoublePyramid hh z
  have hz2 :
      loopPolynomial cubeGraph (flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 1))) = 0 := by
    rwa [show flexSignedEdgeWeight h z (fun e ↦ !decide (e ≠ 1)) = fun e ↦
        signedGeometricCoupling (!(decide (e.1 ≠ 1))) _ _ _ from rfl,
      loopPolynomial_signedGeometricCoupling_not_eq_zero_iff]
  refine ⟨hz1, hz2, ?_⟩
  rw [loopPolynomial_cubeGraph_of_weights _ (flexYu h z) (star (flexYd h z)) (flexYs h z)
    (flexYsu h z) (flexYsd h z) (flexSignedEdgeWeight_all_true_eq_cubeEdgeWeight_of_lt_zero hh hz)]
  have hmir_l : flexLowerLen h (2 - z) = flexUpperLen h z := by
    rw [flexLowerLen_def, flexUpperLen_def]
  have hmir_L : flexUpperLen h (2 - z) = flexLowerLen h z := by
    rw [flexUpperLen_def, flexLowerLen_def]
    congr 1
    ring
  have hYu : flexYu h z = flexYd h (2 - z) := by
    rw [flexYu_eq hh z, flexYd_eq hh (2 - z), hmir_l]
  have hYd : flexYd h z = flexYu h (2 - z) := by
    rw [flexYd_eq hh z, flexYu_eq hh (2 - z), hmir_L]
    congr 1
    push_cast
    ring
  have hYs : flexYs h z = flexYs h (2 - z) := by
    rw [flexYs_eq hh z, flexYs_eq hh (2 - z), hmir_l, hmir_L]
    congr 1
    push_cast
    ring
  have hYsu2 : flexYsu h z ^ 2 = flexYsd h (2 - z) ^ 2 := by
    rw [flexYsu_sq_eq hh z, flexYsd_sq_eq hh (2 - z), hmir_l, hmir_L]
  have hYsd2 : flexYsd h z ^ 2 = flexYsu h (2 - z) ^ 2 := by
    rw [flexYsd_sq_eq hh z, flexYsu_sq_eq hh (2 - z), hmir_l, hmir_L]
    congr 1
    push_cast
    ring
  rw [cubeLoopPoly5_eq_sq, cubeLoopPoly5Sq_swap, hYu, hYd, hYs, hYsu2, hYsd2,
    ← cubeLoopPoly5_eq_sq]
  exact cubeLoopPoly5_star_Yu_ne_zero hh (by linarith)

end Papers.arxiv_2409_11109
