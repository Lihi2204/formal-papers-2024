module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeCoeffs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Ellipsoid Operator `E(\tilde b)` and Frame-Dependence Comparison

Formalization (in Lean under standard Lean axioms) of the operator `E(\tilde b)` for the second
adapted frame (`laplace.tex`, lines 997–1004) and the proof of frame dependence
`E(b) ≠ E(\tilde b)` along `Ellipsoid` despite `\tilde b^j|_M = b^j|_M`, together with explicit
witnesses at the equator `z = (0, π / 2)` and at `a = 2, z = (0, π / 4)` from Section 5 of
Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.ellipsoidTilde_E_op_entries`,
  `Papers.arxiv_2405_11562.ellipsoidTilde_E_op_eq`: matrix entries and full expansion of
  `E(\tilde b)` (`laplace.tex`, lines 1000–1003).
- `Papers.arxiv_2405_11562.ellipsoid_E_op_frame_dependent`,
  `Papers.arxiv_2405_11562.ellipsoid_E_op_frame_dependent_equator`,
  `Papers.arxiv_2405_11562.ellipsoid_E_op_frame_dependent_a2_pi_div_four`: proof that
  `E(b) ≠ E(\tilde b)` and explicit numerical witnesses (`laplace.tex`, lines 971–1004).

## Source correspondence

- `laplace.tex`, Section 5 (lines 971–1004).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Ellipsoid `E(\tilde b)` Formula and Frame-Dependence Comparison -/

section SecondFrameEComparison

private abbrev pProj (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private def tildeOm01 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (y 2 - 1) * (-Real.cos (y 1) /
    (y 2 * ellipsoidLambda a (y 1) * Real.sin (y 1) * Real.sqrt (ellipsoidMu1 a y)))

private def tildeOm02 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (y 2 - 1) * (-1 / (a * y 2 * ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu1 a y)))

private def tildeOm12 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - a ^ 2) * Real.sin (2 * y 1) * Real.sin (y 1) /
    (2 * ellipsoidLambda a (y 1) ^ 2 * Real.sqrt (ellipsoidMu1 a y))

private def tildeDet01 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ellipsoidTildeRotSph a y 0 0 * ellipsoidTildeRotSph a y 1 1 -
    ellipsoidTildeRotSph a y 0 1 * ellipsoidTildeRotSph a y 1 0

private def tildeDet02 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ellipsoidTildeRotSph a y 0 0 * ellipsoidTildeRotSph a y 1 2 -
    ellipsoidTildeRotSph a y 0 2 * ellipsoidTildeRotSph a y 1 0

private def tildeDet12 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ellipsoidTildeRotSph a y 0 1 * ellipsoidTildeRotSph a y 1 2 -
    ellipsoidTildeRotSph a y 0 2 * ellipsoidTildeRotSph a y 1 1

private lemma ellipsoidTilde_gamma2_spherical_eq {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) :
    let F := ellipsoidTildeAdaptedFrame ha; let w := ellipsoidTildeCoordFrame a y 2
    F.gamma 2 (ellipsoidSphericalMap a y) =
      (ellipsoidTildeRotSph a y 0 0 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) y w +
        ellipsoidTildeRotSph a y 0 1 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 1) y w +
        ellipsoidTildeRotSph a y 0 2 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 2) y w) +
      (tildeDet01 a y * tildeOm01 a y + tildeDet02 a y * tildeOm02 a y +
        tildeDet12 a y * tildeOm12 a y) := by
  intro F w; have hyW := mem_ellipsoidSphericalOpenW_iff.mp hy
  have hx := ellipsoidSphericalMap_mem_openU₀ ha hyW.1 hyW.2
  have hvb : (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidSphericalMap a y)).symm
      (fderiv ℝ (ellipsoidSphericalMap a) y w) = F.b 2 (ellipsoidSphericalMap a y) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidSphericalMap a y)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ellipsoidTildeAdaptedFrame_b_apply]
    exact ellipsoidTildeFrameB_sphericalMap ha hyW.1 hyW.2 2
  have hω := ellipsoidTilde_omega_sphericalMap ha hy 0 1 w; dsimp only [F] at hω ⊢
  rw [hvb, ← AdaptedOrthonormalFrameOn.gamma_def] at hω; set v := F.b 2 (ellipsoidSphericalMap a y)
  have hth (k : Fin 3) : (ellipsoidAdaptedFrame ha).theta k (ellipsoidSphericalMap a y) ![v] =
      ellipsoidTildeRotSph a y 2 k := by
    rw [AdaptedOrthonormalFrameOn.theta_apply, Matrix.cons_val_zero,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace]
    have hB := orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB a hx)
    have hv2 : NormedSpace.fromTangentSpace (ellipsoidSphericalMap a y) v =
        ellipsoidTildeFrameB a (ellipsoidSphericalMap a y) 2 := by
      dsimp only [v]; rw [ellipsoidTildeAdaptedFrame_b_fromTangentSpace]
    rw [hv2, ellipsoidTildeFrameB_def, inner_sum]
    simp only [real_inner_smul_right, hB, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ellipsoidTildeRotCart_sphericalMap ha hyW.1 hyW.2]
  obtain ⟨hω01, hω02, hω12⟩ := ellipsoid_connectionForms_spherical ha hyW.1 hyW.2
  have h01 : (ellipsoidAdaptedFrame ha).omega 0 1 (ellipsoidSphericalMap a y) ![v] =
      tildeOm01 a y := by
    rw [hω01, ContinuousAlternatingMap.smul_apply, hth 0]
    simp only [ellipsoidTildeRotSph_def, smul_eq_mul, tildeOm01]; ring
  have h02 : (ellipsoidAdaptedFrame ha).omega 0 2 (ellipsoidSphericalMap a y) ![v] =
      tildeOm02 a y := by
    rw [hω02, ContinuousAlternatingMap.smul_apply, hth 0]
    simp only [ellipsoidTildeRotSph_def, smul_eq_mul, tildeOm02]; ring
  have h12 : (ellipsoidAdaptedFrame ha).omega 1 2 (ellipsoidSphericalMap a y) ![v] =
      tildeOm12 a y := by
    rw [hω12, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, hth 1, hth 2]
    rw [show ellipsoidTildeRotSph a y 2 1 = 0 by simp [ellipsoidTildeRotSph_def],
      show ellipsoidTildeRotSph a y 2 2 = y 2 * ellipsoidLambda a (y 1) * Real.sin (y 1) /
        Real.sqrt (ellipsoidMu1 a y) by simp [ellipsoidTildeRotSph_def],
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; dsimp only [tildeOm12]
    field_simp [hyW.1.ne', (ellipsoidLambda_pos ha (y 1)).ne',
      (Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hyW.1 hyW.2)).ne']
  have hskew (m k : Fin 3) : (ellipsoidAdaptedFrame ha).omega m k (ellipsoidSphericalMap a y)
      ![v] = -(ellipsoidAdaptedFrame ha).omega k m (ellipsoidSphericalMap a y) ![v] := by
    rw [(ellipsoidAdaptedFrame ha).omega_skew hx m k]; rfl
  have hdiag (m : Fin 3) : (ellipsoidAdaptedFrame ha).omega m m (ellipsoidSphericalMap a y)
      ![v] = 0 := by rw [(ellipsoidAdaptedFrame ha).omega_diag hx m]; rfl
  rw [hω, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [hdiag, mul_zero, add_zero, zero_add, hskew 1 0, hskew 2 0, hskew 2 1, h01, h02, h12]
  dsimp only [tildeDet01, tildeDet02, tildeDet12]; ring

private lemma ellipsoidTilde_K_coeff_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidTildeAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    let lam := ellipsoidLambda a (z 1)
    mvfderiv 𝓘(ℝ, EllipsoidAmbient) (F.gamma 2) (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) -
        2 * F.meanCurvature p * F.gamma 2 (ellipsoidCoe p) - inner ℝ (F.X₃_tan p) (F.w_vec p) =
      (a ^ 2 - 1) * Real.cos (z 1) * (3 * lam ^ 4 - a ^ 2 * lam ^ 2 - a ^ 2) /
        (a ^ 3 * lam ^ 3) := by
  intro F p lam; have ha_ne := ha.ne'; have hs_ne := hz.ne'
  have hlam_pos := ellipsoidLambda_pos ha (z 1); have hlam_ne := hlam_pos.ne'
  obtain ⟨_, _, hH, _, _, hγ₂, _, _⟩ := ellipsoidTilde_coeffs_eq ha hz
  have hXw := (ellipsoidTilde_inner_X₃_w_eq ha hz).2
  set y₀ : Fin 3 → ℝ := ![z 0, z 1, 1]; have hy₀1 : y₀ 2 = 1 := rfl
  set x₀ := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
  have hx₀_eq : x₀ = ellipsoidSphericalMap a y₀ := ellipsoidCoe_sphericalChart ha z
  have hx₀U : x₀ ∈ ellipsoidOpenU₀ := hx₀_eq ▸ ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
  let w : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ellipsoidTildeCoordFrame a y 2
  obtain ⟨hy₀, hs0_z, hs1_z, _, hw1, hw2, _⟩ := ellipsoidTilde_w₀_eval ha hz
  have hy₀W := mem_ellipsoidSphericalOpenW_iff.mp hy₀
  have hmvf : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (F.gamma 2) x₀ (F.b 2 x₀) =
      fderiv ℝ (fun y ↦ F.gamma 2 (ellipsoidSphericalMap a y)) y₀ (w y₀) := by
    have hdiff_g : DifferentiableAt ℝ (F.gamma 2) (ellipsoidSphericalMap a y₀) :=
      hx₀_eq ▸ mdifferentiableAt_iff_differentiableAt.mp (((F.contMDiffOn_gamma 2).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hx₀U)).mdifferentiableAt (by simp))
    have hdiff_p := ((contDiff_ellipsoidSphericalMap a).differentiable (by simp)) y₀
    have hpush : fderiv ℝ (ellipsoidSphericalMap a) y₀ (w y₀) =
        NormedSpace.fromTangentSpace x₀ (F.b 2 x₀) := by
      rw [ellipsoidTildeAdaptedFrame_b_fromTangentSpace, hx₀_eq]
      exact ellipsoidTildeFrameB_sphericalMap ha hy₀W.1 hy₀W.2 2
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← hpush, hx₀_eq, ← ContinuousLinearMap.comp_apply,
      ← (hdiff_g.hasFDerivAt.comp y₀ hdiff_p.hasFDerivAt).fderiv]; rfl
  have hy20_pos := hy₀W.1; have hs0_y0_pos := hy₀W.2; have hlam_p := ellipsoidLambda_pos ha (y₀ 1)
  have hs0_p := Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy₀W.1 hy₀W.2)
  have hs1_p := Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy₀W.1 hy₀W.2)
  have hs_c := (contDiffAt_sin1 y₀).continuousAt; have hc_c := (contDiffAt_cos1 y₀).continuousAt
  have hy2_c : ContinuousAt (fun z : Fin 3 → ℝ ↦ z 2) y₀ := (continuous_apply 2).continuousAt
  have hlam_c := (contDiffAt_ellipsoidLambda ha y₀).continuousAt
  have hhat_c := (contDiffAt_ellipsoidHatLambda ha y₀).continuousAt
  have hs0_c := (contDiffAt_sqrt_ellipsoidMu0 ha hy₀).continuousAt
  have hs1_c := (contDiffAt_sqrt_ellipsoidMu1 ha hy₀).continuousAt
  have hcont_w : ContinuousAt w y₀ := by
    refine continuousAt_pi.mpr fun k ↦ ?_
    fin_cases k <;> simp only [w, ellipsoidTildeCoordFrame_def, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add]
    · exact ((hy2_c.sub continuousAt_const).neg).div
        (((continuousAt_const.mul hy2_c).mul hs_c).mul hs1_c) (by positivity)
    · exact ((continuousAt_const.mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_apply 1))).continuousAt).mul hs_c).div (continuousAt_const.mul hs1_c)
        (by positivity)
    · exact ((hy2_c.mul (hlam_c.pow 2)).mul hs_c).div (continuousAt_const.mul hs1_c)
        (by positivity)
  obtain ⟨hcd11, hcdg10, hcdPsi10, hcdG0, hcdPsiG0, hcdG10L⟩ := ellipsoidAux_reg ha hy₀
  let phi00 : (Fin 3 → ℝ) → ℝ := fun y ↦ -ellipsoidHatLambda a (y 1) ^ 2 /
    (Real.sqrt (ellipsoidMu0 a y) * (Real.sqrt (ellipsoidMu0 a y) + a * y 2 * Real.sin (y 1)))
  let phi02 : (Fin 3 → ℝ) → ℝ := fun y ↦
    a / (ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu0 a y))
  let phi12 : (Fin 3 → ℝ) → ℝ := fun y ↦ (1 - a ^ 2) * Real.sin (y 1) * Real.cos (y 1) /
    (ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu0 a y) * Real.sqrt (ellipsoidMu1 a y))
  have hcont_p00 : ContinuousAt phi00 y₀ := (hhat_c.pow 2).neg.div
    (hs0_c.mul (hs0_c.add ((continuousAt_const.mul hy2_c).mul hs_c))) (by positivity)
  have hcont_p02 : ContinuousAt phi02 y₀ :=
    continuousAt_const.div (hlam_c.mul hs0_c) (by positivity)
  have hcont_p12 : ContinuousAt phi12 y₀ :=
    ((continuousAt_const.mul hs_c).mul hc_c).div ((hlam_c.mul hs0_c).mul hs1_c) (by positivity)
  have hR00_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 0 0)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ := by
    refine ((hasFDerivAt_sub_one_sq_mul hy₀1 hcont_p00).const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y hy
    have hyW := mem_ellipsoidSphericalOpenW_iff.mp hy
    have hs0p := Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hyW.1 hyW.2)
    have hsum := (add_pos hs0p (mul_pos (mul_pos ha hyW.1) hyW.2)).ne'
    dsimp only [phi00]; rw [ellipsoidTildeRotSph_def]; field_simp [hs0p.ne', hsum]; ring_nf
    rw [Real.sq_sqrt (ellipsoidMu0_pos ha hyW.1 hyW.2).le, ellipsoidMu0_def]; ring
  have hR02_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 0 2) (phi02 y₀ • pProj 2) y₀ :=
    (hasFDerivAt_sub_one_mul hy₀1 hcont_p02).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [ellipsoidTildeRotSph_def, phi02]; ring)
  have hR11_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 1 1)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ := by
    refine ((hasFDerivAt_sub_one_sq_mul hy₀1 hcd11).const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y hy
    exact (ellipsoidTildeRotSph_eq_factors ha hy).2.1
  have hR12_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 1 2)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ :=
    (hasFDerivAt_sub_one_sq_mul hy₀1 hcont_p12).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [ellipsoidTildeRotSph_def, phi12]; ring)
  have hR_val (i k : Fin 3) := ellipsoidTildeRotSph_eq_ite_of_y2_eq_one ha hy₀1 hy₀W.2 i k
  have hfd_dR10 : HasFDerivAt (fun y ↦ fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) y (w y))
      (fderiv ℝ (ellipsoidG0Lead a) y₀ + fderiv ℝ (ellipsoidG10 a) y₀ (w y₀) • pProj 2) y₀ := by
    have hev : (fun y ↦ fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) y (w y)) =ᶠ[𝓝 y₀]
        fun y ↦ (ellipsoidG0Lead a y + (y 2 - 1) ^ 2 * ellipsoidPsiG0 a y) +
          (y 2 - 1) * fderiv ℝ (ellipsoidG10 a) y (w y) := by
      filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y hy
      have hev10 : (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) =ᶠ[𝓝 y]
          fun y' ↦ (y' 2 - 1) * ellipsoidG10 a y' := by
        filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy] with y' hy'
        exact (ellipsoidTildeRotSph_eq_factors ha hy').1
      rw [hev10.fderiv_eq, fderiv_sub_one_mul
        ((ellipsoidAux_reg ha hy).2.1.differentiableAt (by simp)) (w y)]
      have hlead := (ellipsoidTildeRotSph_eq_factors ha hy).2.2.2
      dsimp only [w]; rw [ellipsoidTildeCoordFrame_def]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply,
        Pi.smul_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
        mul_one]; rw [hlead]
    have hfd_c := (hcdg10.continuousAt_fderiv (by simp)).clm_apply hcont_w
    exact ((((hcdG0.differentiableAt (by simp)).hasFDerivAt.fun_add
      (hasFDerivAt_sub_one_sq_mul hy₀1 hcdPsiG0)).fun_add
      (hasFDerivAt_sub_one_mul hy₀1 hfd_c)).congr_fderiv
        (by dsimp only [y₀]; simp)).congr_of_eventuallyEq hev
  have hT10_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 0 0 *
        fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) y (w y))
      (fderiv ℝ (ellipsoidG0Lead a) y₀ + fderiv ℝ (ellipsoidG10 a) y₀ (w y₀) • pProj 2) y₀ := by
    simpa [hR_val 0 0] using hR00_d.fun_mul hfd_dR10
  have hT11_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 0 1 *
        fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 1) y (w y))
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ :=
    hasFDerivAt_mul_of_eq_zero_both
      ((contDiffAt_ellipsoidTildeRotSph ha hy₀ 0 1).differentiableAt (by simp)).hasFDerivAt
      (by rw [hR_val 0 1]; simp) (((contDiffAt_ellipsoidTildeRotSph ha hy₀ 1 1).continuousAt_fderiv
        (by simp)).clm_apply hcont_w) (by rw [hR11_d.fderiv, zero_apply])
  have hT12_d : HasFDerivAt (fun y ↦ ellipsoidTildeRotSph a y 0 2 *
        fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 2) y (w y))
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ :=
    hasFDerivAt_mul_of_eq_zero_both hR02_d (by rw [hR_val 0 2]; simp)
      (((contDiffAt_ellipsoidTildeRotSph ha hy₀ 1 2).continuousAt_fderiv (by simp)).clm_apply
        hcont_w) (by rw [hR12_d.fderiv, zero_apply])
  have hom01_d : HasFDerivAt (tildeOm01 a) ((-Real.cos (y₀ 1) / (y₀ 2 * ellipsoidLambda a (y₀ 1) *
      Real.sin (y₀ 1) * Real.sqrt (ellipsoidMu1 a y₀))) • pProj 2) y₀ :=
    hasFDerivAt_sub_one_mul hy₀1
      (hc_c.neg.div (((hy2_c.mul hlam_c).mul hs_c).mul hs1_c) (by positivity))
  have hom02_d : HasFDerivAt (tildeOm02 a) ((-1 / (a * y₀ 2 * ellipsoidLambda a (y₀ 1) *
      Real.sqrt (ellipsoidMu1 a y₀))) • pProj 2) y₀ :=
    hasFDerivAt_sub_one_mul hy₀1
      (continuousAt_const.div (((continuousAt_const.mul hy2_c).mul hlam_c).mul hs1_c)
        (by positivity))
  have hcont_om12 : ContinuousAt (tildeOm12 a) y₀ := (((continuousAt_const.mul
    (Real.continuous_sin.comp (continuous_const.mul (continuous_apply 1))).continuousAt).mul
      hs_c).div ((continuousAt_const.mul (hlam_c.pow 2)).mul hs1_c) (by positivity))
  have hRc (i k : Fin 3) := (contDiffAt_ellipsoidTildeRotSph ha hy₀ i k).continuousAt
  have hM01_d : HasFDerivAt (fun y ↦ tildeDet01 a y * tildeOm01 a y)
      ((-Real.cos (y₀ 1) / (y₀ 2 * ellipsoidLambda a (y₀ 1) * Real.sin (y₀ 1) *
        Real.sqrt (ellipsoidMu1 a y₀))) • pProj 2) y₀ :=
    ((hasFDerivAt_mul_of_eq_zero hom01_d (by simp [tildeOm01, hy₀1])
      (((hRc 0 0).mul (hRc 1 1)).sub ((hRc 0 1).mul (hRc 1 0)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).congr_fderiv (by ext v; simp [hR_val])
  have hM02_d : HasFDerivAt (fun y ↦ tildeDet02 a y * tildeOm02 a y)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ :=
    (hasFDerivAt_mul_of_eq_zero_both hom02_d (by simp [tildeOm02, hy₀1])
      (((hRc 0 0).mul (hRc 1 2)).sub ((hRc 0 2).mul (hRc 1 0)))
      (by simp only [Pi.sub_apply, Pi.mul_apply, hR_val]; norm_num)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hdet12_d : HasFDerivAt (tildeDet12 a) (-(phi02 y₀ • pProj 2)) y₀ := by
    have h012 := hasFDerivAt_mul_of_eq_zero_both
      ((contDiffAt_ellipsoidTildeRotSph ha hy₀ 0 1).differentiableAt (by simp)).hasFDerivAt
      (by rw [hR_val 0 1]; simp) (hRc 1 2) (by rw [hR_val 1 2]; simp)
    exact (h012.sub (hR02_d.fun_mul hR11_d)).congr_fderiv (by ext v; simp [hR_val 1 1])
  have hM12_d : HasFDerivAt (fun y ↦ tildeDet12 a y * tildeOm12 a y)
      (-(tildeOm12 a y₀ * phi02 y₀) • pProj 2) y₀ :=
    (hasFDerivAt_mul_of_eq_zero hdet12_d
      (by dsimp [tildeDet12]; rw [hR_val 0 1, hR_val 1 2, hR_val 0 2, hR_val 1 1]; simp)
      hcont_om12).congr_fderiv (by ext v; simp; ring)
  have hev_gamma : (fun y ↦ F.gamma 2 (ellipsoidSphericalMap a y)) =ᶠ[𝓝 y₀] fun y ↦
      (ellipsoidTildeRotSph a y 0 0 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) y (w y) +
        ellipsoidTildeRotSph a y 0 1 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 1) y (w y) +
        ellipsoidTildeRotSph a y 0 2 * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' 1 2) y (w y)) +
      (tildeDet01 a y * tildeOm01 a y + tildeDet02 a y * tildeOm02 a y +
        tildeDet12 a y * tildeOm12 a y) := by
    filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y hy
    exact ellipsoidTilde_gamma2_spherical_eq ha hy
  have hGamma_d := (((hT10_d.fun_add hT11_d).fun_add hT12_d).fun_add
    ((hM01_d.fun_add hM02_d).fun_add hM12_d)).congr_of_eventuallyEq hev_gamma
  have hg10_fderiv : fderiv ℝ (ellipsoidG10 a) y₀ = fderiv ℝ (ellipsoidG10Lead a) y₀ := by
    have hev10 : ellipsoidG10 a =ᶠ[𝓝 y₀]
        fun y ↦ ellipsoidG10Lead a y + (y 2 - 1) ^ 2 * ellipsoidPsi10 a y := by
      filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y' hy'
      exact (ellipsoidTildeRotSph_eq_factors ha hy').2.2.1
    rw [hev10.fderiv_eq, ((hcdG10L.differentiableAt (by simp)).hasFDerivAt.fun_add
      (hasFDerivAt_sub_one_sq_mul hy₀1 hcdPsi10)).fderiv, add_zero]
  rw [hmvf, hGamma_d.fderiv]
  simp only [add_apply, smul_apply, add_zero, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hg10_fderiv, fderiv_ellipsoidG10Lead ha hy₀ hy₀1 (w y₀),
    fderiv_ellipsoidG0Lead ha hy₀1 (w y₀)]
  dsimp only [w, tildeOm12, phi02]
  rw [hw1, hw2, hH, hγ₂, hXw, show y₀ 1 = z 1 from rfl, show y₀ 2 = 1 from rfl, hs0_z, hs1_z,
    show (![z 0, z 1, 1] : Fin 3 → ℝ) 1 = z 1 from rfl, one_mul, Real.sin_two_mul]
  have hc2 : Real.cos (z 1) ^ 2 = 1 - Real.sin (z 1) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (z 1)]
  have hlam2 : ellipsoidLambda a (z 1) ^ 2 = a ^ 2 - (a ^ 2 - 1) * Real.sin (z 1) ^ 2 := by
    rw [ellipsoidLambda_sq, hc2]; ring
  have hlam4 : ellipsoidLambda a (z 1) ^ 4 = (ellipsoidLambda a (z 1) ^ 2) ^ 2 := by ring
  dsimp only [lam]; field_simp [ha_ne, hs_ne, hlam_ne]; rw [hlam4, hlam2]; ring

/-- Matrix entries of `E(\tilde b)` in `{b_z^1, b_z^2}` (`laplace.tex`, lines 1000–1003). -/
theorem ellipsoidTilde_E_op_entries {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidTildeAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    let lam := ellipsoidLambda a (z 1)
    inner ℝ (F.bz 0 p) (F.E_op p (F.bz 0 p)) =
        (lam ^ 4 - (1 + a ^ 2) * lam ^ 2 + 2 * a ^ 2) / (a ^ 4 * Real.sin (z 1) ^ 2) ∧
      inner ℝ (F.bz 0 p) (F.E_op p (F.bz 1 p)) =
        (a ^ 2 - 1) * Real.cos (z 1) * (3 * lam ^ 2 - a ^ 2) / (a ^ 3 * lam) ∧
      inner ℝ (F.bz 1 p) (F.E_op p (F.bz 0 p)) =
        (a ^ 2 - 1) * Real.cos (z 1) * (2 * a ^ 2 + lam ^ 2 * a ^ 2 - 3 * lam ^ 4) /
          (a ^ 3 * lam ^ 3) ∧
      inner ℝ (F.bz 1 p) (F.E_op p (F.bz 1 p)) =
        (lam ^ 2 - 1) * ((1 - a ^ 2) * lam ^ 6 - a ^ 4 * lam ^ 2 + a ^ 6) /
          (a ^ 4 * lam ^ 6) := by
  intro F p lam; have hp := ellipsoidSphericalChart_mem_openU ha hz
  have ha_ne := ha.ne'; have hs_ne := hz.ne'; have hlam_ne := (ellipsoidLambda_pos ha (z 1)).ne'
  obtain ⟨_, _, _, _, _, hγ₂, hα₀, hα₁⟩ := ellipsoidTilde_coeffs_eq ha hz
  have hK := ellipsoidTilde_K_coeff_eq ha hz
  have hb (i j : Fin 2) : inner ℝ (F.bz i p) (F.bz j p) = if i = j then 1 else 0 := by
    simpa using F.bz_inner hp i j
  have hK0 := F.K_rot_bz0 hp; have hK1 := F.K_rot_bz1 hp
  have hX (i : Fin 2) : inner ℝ (F.bz i p) (F.X₃_tan p) = F.alpha i (ellipsoidCoe p) := by
    rw [real_inner_comm, F.inner_X₃_tan_left, hb 0 i, hb 1 i]; fin_cases i <;> simp
  have hX' (i : Fin 2) : inner ℝ (F.X₃_tan p) (F.bz i p) = F.alpha i (ellipsoidCoe p) := by
    rw [real_inner_comm, hX]
  have hc2 : Real.cos (z 1) ^ 2 = 1 - Real.sin (z 1) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (z 1)]
  have hlam2 : ellipsoidLambda a (z 1) ^ 2 = a ^ 2 - (a ^ 2 - 1) * Real.sin (z 1) ^ 2 := by
    rw [ellipsoidLambda_sq, hc2]; ring
  have hlam4 : ellipsoidLambda a (z 1) ^ 4 = (ellipsoidLambda a (z 1) ^ 2) ^ 2 := by ring
  have hlam6 : ellipsoidLambda a (z 1) ^ 6 = (ellipsoidLambda a (z 1) ^ 2) ^ 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [F.E_op_explicit_eq p (F.bz 0 p), hX' 0, hK0, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hX 0, hb 0 0,
      inner_neg_right, hb 0 1, hα₀, hγ₂]
    simp only [↓reduceIte, Fin.reduceEq]; dsimp only [lam]; field_simp [ha_ne, hs_ne]
    rw [hlam2, hc2]; ring
  · rw [F.E_op_explicit_eq p (F.bz 1 p), hX' 1, hK1, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hX 0, hb 0 1, hb 0 0,
      hK, hα₀, hα₁, hγ₂, Real.sin_two_mul]
    simp only [↓reduceIte, Fin.reduceEq]; dsimp only [lam]; field_simp [ha_ne, hlam_ne]
    rw [hlam2]; ring
  · rw [F.E_op_explicit_eq p (F.bz 0 p), hX' 0, hK0, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hX 1, hb 1 0,
      inner_neg_right, hb 1 1, hK, hα₀, hα₁, hγ₂, Real.sin_two_mul]
    simp only [↓reduceIte, Fin.reduceEq]; dsimp only [lam]; field_simp [ha_ne, hlam_ne]
    rw [hlam4, hlam2]; ring
  · rw [F.E_op_explicit_eq p (F.bz 1 p), hX' 1, hK1, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hX 1, hb 1 1, hb 1 0,
      hα₁, hγ₂, Real.sin_two_mul]
    simp only [↓reduceIte, Fin.reduceEq]; dsimp only [lam]; field_simp [ha_ne, hlam_ne]
    rw [hlam6, hlam4, hlam2, hc2]; ring

/-- Explicit expansion of `E(\tilde b)` (`laplace.tex`, lines 1000–1003). -/
theorem ellipsoidTilde_E_op_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) (v : TangentSpace (𝓡 2) (ellipsoidSphericalChart ha z)) :
    let F := ellipsoidTildeAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    let lam := ellipsoidLambda a (z 1)
    F.E_op p v =
      ((lam ^ 4 - (1 + a ^ 2) * lam ^ 2 + 2 * a ^ 2) / (a ^ 4 * Real.sin (z 1) ^ 2) *
          F.thetaz 0 p ![v] +
        (a ^ 2 - 1) * Real.cos (z 1) * (3 * lam ^ 2 - a ^ 2) / (a ^ 3 * lam) *
          F.thetaz 1 p ![v]) • F.bz 0 p +
      ((a ^ 2 - 1) * Real.cos (z 1) * (2 * a ^ 2 + lam ^ 2 * a ^ 2 - 3 * lam ^ 4) /
          (a ^ 3 * lam ^ 3) * F.thetaz 0 p ![v] +
        (lam ^ 2 - 1) * ((1 - a ^ 2) * lam ^ 6 - a ^ 4 * lam ^ 2 + a ^ 6) /
          (a ^ 4 * lam ^ 6) * F.thetaz 1 p ![v]) • F.bz 1 p := by
  intro F p lam; have hp := ellipsoidSphericalChart_mem_openU ha hz
  obtain ⟨h00, h01, h10, h11⟩ := ellipsoidTilde_E_op_entries ha hz
  have hE_add (u w : TangentSpace (𝓡 2) p) : F.E_op p (u + w) = F.E_op p u + F.E_op p w := by
    simp only [F.E_op_explicit_eq, inner_add_right, F.K_rot_add, add_smul, smul_add]; module
  have hE_smul (c : ℝ) (u : TangentSpace (𝓡 2) p) : F.E_op p (c • u) = c • F.E_op p u := by
    simp only [F.E_op_explicit_eq, real_inner_smul_right, F.K_rot_smul, smul_smul]; module
  have hv := F.bz_repr hp v; rw [Fin.sum_univ_two] at hv
  have hE_lin : F.E_op p v =
      F.thetaz 0 p ![v] • F.E_op p (F.bz 0 p) + F.thetaz 1 p ![v] • F.E_op p (F.bz 1 p) := by
    conv_lhs => rw [hv]
    rw [hE_add, hE_smul, hE_smul, F.thetaz_apply, F.thetaz_apply, Matrix.cons_val_zero]
  have hE0 := F.bz_repr hp (F.E_op p (F.bz 0 p)); have hE1 := F.bz_repr hp (F.E_op p (F.bz 1 p))
  rw [Fin.sum_univ_two, h00, h10] at hE0; rw [Fin.sum_univ_two, h01, h11] at hE1
  rw [hE_lin, hE0, hE1]; module

/-- **Frame dependence of `E`**: for every `a > 0` and `z` with `0 < sin(z₂)`, the two adapted
orthonormal frames agreeing on `M` yield distinct operators `E(b) ≠ E(\tilde b)`
(`laplace.tex`, lines 971–1004). -/
theorem ellipsoid_E_op_frame_dependent {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let p := ellipsoidSphericalChart ha z
    (ellipsoidAdaptedFrame ha).E_op p ≠ (ellipsoidTildeAdaptedFrame ha).E_op p := by
  intro p hEq; have ha_ne := ha.ne'; have hs_ne := hz.ne'
  have hlam_ne := (ellipsoidLambda_pos ha (z 1)).ne'
  obtain ⟨hF00, hF01, hF10, _⟩ := ellipsoidAdaptedFrame_E_op_entries ha hz
  obtain ⟨hT00, hT01, hT10, _⟩ := ellipsoidTilde_E_op_entries ha hz
  have h00 : (ellipsoidLambda a (z 1) ^ 4 - (1 + a ^ 2) * ellipsoidLambda a (z 1) ^ 2 +
      2 * a ^ 2) / (a ^ 4 * Real.sin (z 1) ^ 2) = 0 := by
    rw [← hT00, ellipsoidTildeAdaptedFrame_bz, ← hEq, hF00]
  have h01 : (a ^ 2 - 1) * Real.cos (z 1) * (3 * ellipsoidLambda a (z 1) ^ 2 - a ^ 2) /
      (a ^ 3 * ellipsoidLambda a (z 1)) = 0 := by
    rw [← hT01, ellipsoidTildeAdaptedFrame_bz, ← hEq, hF01]
  have h10 : (a ^ 2 - 1) * Real.cos (z 1) * (2 * a ^ 2 + ellipsoidLambda a (z 1) ^ 2 * a ^ 2 -
      3 * ellipsoidLambda a (z 1) ^ 4) / (a ^ 3 * ellipsoidLambda a (z 1) ^ 3) = 0 := by
    rw [← hT10, ellipsoidTildeAdaptedFrame_bz, ← hEq, hF10]
  have hnum00 := (div_eq_zero_iff.mp h00).resolve_right
    (mul_ne_zero (pow_ne_zero 4 ha_ne) (pow_ne_zero 2 hs_ne))
  have hnum01 := (div_eq_zero_iff.mp h01).resolve_right (mul_ne_zero (pow_ne_zero 3 ha_ne) hlam_ne)
  have hnum10 := (div_eq_zero_iff.mp h10).resolve_right
    (mul_ne_zero (pow_ne_zero 3 ha_ne) (pow_ne_zero 3 hlam_ne))
  have hac : (a ^ 2 - 1) * Real.cos (z 1) * (2 * a ^ 2) = 0 := by
    linear_combination ellipsoidLambda a (z 1) ^ 2 * hnum01 + hnum10
  rcases mul_eq_zero.mp hac with hac0 | _
  · have hlam_sq : ellipsoidLambda a (z 1) ^ 2 = 1 := by
      rw [ellipsoidLambda_sq]
      rcases mul_eq_zero.mp hac0 with ha1 | hc0
      · linear_combination Real.cos (z 1) ^ 2 * ha1 + Real.cos_sq_add_sin_sq (z 1)
      · have hs := Real.cos_sq_add_sin_sq (z 1); rw [hc0] at hs ⊢; linarith
    rw [hlam_sq] at hnum00; nlinarith [sq_pos_of_pos ha]
  · nlinarith [sq_pos_of_pos ha]

/-- Explicit witness at `z = (0, π / 2)`: `E(b) = 0`, whereas
`⟪b_z^1, E(\tilde b)(b_z^1)⟫ = 1 / a² > 0` for every `a > 0`. -/
theorem ellipsoid_E_op_frame_dependent_equator {a : ℝ} (ha : 0 < a) :
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 2]
    let p := ellipsoidSphericalChart ha z
    let F := ellipsoidAdaptedFrame ha; let Ftilde := ellipsoidTildeAdaptedFrame ha
    (∀ v : TangentSpace (𝓡 2) p, F.E_op p v = 0) ∧
      inner ℝ (F.bz 0 p) (Ftilde.E_op p (F.bz 0 p)) = 1 / a ^ 2 ∧ F.E_op p ≠ Ftilde.E_op p := by
  intro z p F Ftilde
  have hz : 0 < Real.sin (z 1) := by simp [z]
  have hcos : Real.cos (z 1) = 0 := by simp [z]
  have hsin : Real.sin (z 1) = 1 := by simp [z]
  have hlam : ellipsoidLambda a (z 1) = 1 := by
    rw [← Real.sqrt_sq (ellipsoidLambda_pos ha (z 1)).le, ellipsoidLambda_sq, hcos, hsin]; norm_num
  refine ⟨fun v ↦ ?_, ?_, ellipsoid_E_op_frame_dependent ha hz⟩
  · rw [ellipsoidAdaptedFrame_E_op_eq ha hz v]
    have hsin2 : Real.sin (2 * z 1) = 0 := by simp [z, show 2 * (Real.pi / 2) = Real.pi by ring]
    simp [hsin2]
  · obtain ⟨h00, _, _, _⟩ := ellipsoidTilde_E_op_entries ha hz
    rw [ellipsoidTildeAdaptedFrame_bz, hlam, hsin] at h00; rw [h00]; field_simp [ha.ne']; ring

private lemma ellipsoidLambda_pi_div_four :
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 4]
    0 < Real.sin (z 1) ∧ Real.sin (z 1) ^ 2 = 1 / 2 ∧ Real.cos (z 1) ^ 2 = 1 / 2 ∧
      ellipsoidLambda 2 (z 1) ^ 2 = 5 / 2 ∧ ellipsoidLambda 2 (z 1) ^ 4 = 25 / 4 := by
  intro z
  have hz : 0 < Real.sin (z 1) := by
    change 0 < Real.sin (Real.pi / 4); rw [Real.sin_pi_div_four]; positivity
  have hs2 : Real.sin (z 1) ^ 2 = 1 / 2 := by
    change Real.sin (Real.pi / 4) ^ 2 = 1 / 2
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc2 : Real.cos (z 1) ^ 2 = 1 / 2 := by
    change Real.cos (Real.pi / 4) ^ 2 = 1 / 2
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hl2 : ellipsoidLambda 2 (z 1) ^ 2 = 5 / 2 := by rw [ellipsoidLambda_sq, hc2, hs2]; norm_num
  have hl4 : ellipsoidLambda 2 (z 1) ^ 4 = 25 / 4 := by
    rw [show ellipsoidLambda 2 (z 1) ^ 4 = (ellipsoidLambda 2 (z 1) ^ 2) ^ 2 by ring, hl2]; norm_num
  exact ⟨hz, hs2, hc2, hl2, hl4⟩

/-- Explicit numerical witness at `a = 2, z = (0, π / 4)` where `E(b)(b_z^1)` vanishes against
`b_z^1` while `⟪b_z^1, E(\tilde b)(b_z^1)⟫ = 7 / 32` and `E(b) ≠ E(\tilde b)`. -/
theorem ellipsoid_E_op_frame_dependent_a2_pi_div_four :
    let ha2 : (0 : ℝ) < 2 := by norm_num
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 4]
    let p := ellipsoidSphericalChart ha2 z
    let F := ellipsoidAdaptedFrame ha2; let Ftilde := ellipsoidTildeAdaptedFrame ha2
    inner ℝ (F.bz 0 p) (F.E_op p (F.bz 0 p)) = 0 ∧
      inner ℝ (F.bz 0 p) (Ftilde.E_op p (F.bz 0 p)) = 7 / 32 ∧ F.E_op p ≠ Ftilde.E_op p := by
  intro ha2 z p F Ftilde
  obtain ⟨hz, hsin2, _, hlam2, hlam4⟩ := ellipsoidLambda_pi_div_four
  obtain ⟨hF00, _, _, _⟩ := ellipsoidAdaptedFrame_E_op_entries ha2 hz
  obtain ⟨hT00, _, _, _⟩ := ellipsoidTilde_E_op_entries ha2 hz
  refine ⟨hF00, ?_, ellipsoid_E_op_frame_dependent ha2 hz⟩
  rw [ellipsoidTildeAdaptedFrame_bz] at hT00; rw [hT00, hlam4, hlam2, hsin2]; norm_num

end SecondFrameEComparison

end Papers.arxiv_2405_11562
