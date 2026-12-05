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

public import Papers.arxiv_2405_11562.EllipsoidFrameDependence.Comparison
public import Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeCoeffs
public import Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeFrame

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ellipsoid Frame Dependence of `E` and Joint Non-Vacuity Witnesses

Formalization (in Lean under standard Lean axioms) of the frame-dependence example for `E` and
joint non-vacuity witnesses for Theorems 5.5 and 5.6 on biaxial ellipsoids from Section 5
(`laplace.tex`, lines 970–1014) of Jukka Tuomela, *"On the restriction of various Laplace operators
on submanifolds"* (`arXiv:2405.11562v1`), re-exporting:

1. `Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeFrame`: `E` in the first frame
   `ellipsoidAdaptedFrame` (`ellipsoidAdaptedFrame_E_op_eq`, `ellipsoidAdaptedFrame_E_op_entries`)
   and construction/smoothness of `ellipsoidTildeAdaptedFrame` (`\tilde b^j|_M = b^j|_M`).
2. `Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeCoeffs`: spherical gauge law,
   coefficients `t_{ij}, H, γ_j, α_j` (`ellipsoidTilde_coeffs_eq`, `ellipsoidTilde_gamma2_eq`),
   and `⟪X₃_tan, w⟫ = -cos(z₂) / (a λ sin²(z₂))` (`ellipsoidTilde_inner_X₃_w_eq`).
3. `Papers.arxiv_2405_11562.EllipsoidFrameDependence.Comparison`: operator `E(\tilde b)`
   (`ellipsoidTilde_E_op_entries`, `ellipsoidTilde_E_op_eq`) and proof of frame dependence
   `E(b) ≠ E(\tilde b)` (`ellipsoid_E_op_frame_dependent`,
   `ellipsoid_E_op_frame_dependent_equator`, `ellipsoid_E_op_frame_dependent_a2_pi_div_four`).
4. **This module**: rotational Killing fields `ellipsoidRotField` and `ellipsoidIntrinsicRotField`
   and the joint non-vacuity witness `ellipsoid_a2_bochnerDecomposition_witness` on `Ellipsoid`
   (`a = 2`) for Theorems 5.5 and 5.6.

## Source correspondence

- `laplace.tex`, Section 5 (lines 970–1014).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Joint Non-Vacuity Witnesses for Theorems 5.5 and 5.6 on `Ellipsoid` (`a = 2`) -/

section JointNonVacuityWitness

private def J₃ : EllipsoidAmbient →L[ℝ] EllipsoidAmbient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap, 0])

@[simp] private lemma J₃_apply_zero (x : EllipsoidAmbient) : J₃ x 0 = -x 1 := rfl
@[simp] private lemma J₃_apply_one (x : EllipsoidAmbient) : J₃ x 1 = x 0 := rfl
@[simp] private lemma J₃_apply_two (x : EllipsoidAmbient) : J₃ x 2 = 0 := rfl

private lemma inner_J₃_self (x : EllipsoidAmbient) : inner ℝ x (J₃ x) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    J₃_apply_zero, J₃_apply_one, J₃_apply_two]; ring

private lemma inner_J₃_skew (x y : EllipsoidAmbient) : inner ℝ (J₃ x) y + inner ℝ x (J₃ y) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    J₃_apply_zero, J₃_apply_one, J₃_apply_two]; ring

/-- Ambient rotational Killing vector field `u(x) = (-x₁, x₀, 0)` on `ℝ³`. -/
def ellipsoidRotField (x : EllipsoidAmbient) : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (J₃ x)

theorem contMDiff_ellipsoidRotField :
    ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% ellipsoidRotField) := by
  have hpair : ContMDiff 𝓘(ℝ, EllipsoidAmbient)
      (𝓘(ℝ, EllipsoidAmbient).prod 𝓘(ℝ, EllipsoidAmbient)) ∞
      (fun x : EllipsoidAmbient ↦ (x, J₃ x)) := contMDiff_id.prodMk J₃.contDiff.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair).congr fun _ ↦ rfl

theorem divergence_ellipsoidRotField_eq_zero (x : EllipsoidAmbient) :
    divergence 𝓘(ℝ, EllipsoidAmbient) ellipsoidRotField x = 0 := by
  have heq : (ellipsoidRotField : EllipsoidAmbient → EllipsoidAmbient) = ⇑J₃ := rfl
  rw [TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
      (by rw [heq]; exact J₃.differentiableAt),
    show fderiv ℝ ellipsoidRotField x = J₃ by rw [heq, J₃.fderiv],
    LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.trace, Fin.sum_univ_three]
  simp [LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr]

private def ellipsoidSphereRotField (q : UnitSphereTwo) : TangentSpace (𝓡 2) q :=
  (TauCeti.sphereTangentEquiv q).symm ⟨J₃ (q : EllipsoidAmbient),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_J₃_self q)⟩

private lemma contMDiff_ellipsoidSphereRotField :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% ellipsoidSphereRotField) := by
  let S2 := sphere (0 : EllipsoidAmbient) 1
  let e0 : EllipsoidAmbient := !₂[1, 0, 0]; let e1 : EllipsoidAmbient := !₂[0, 1, 0]
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ ((↑) : S2 → EllipsoidAmbient) :=
    (contMDiff_coe_sphere (E := EllipsoidAmbient) (n := 2) (m := ω)).of_le le_top
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contMDiff.comp hcoe).neg
    |>.smul_section (TauCeti.Manifold.contMDiff_mgradient
      ((innerSL ℝ e0).contDiff.contMDiff.comp hcoe))
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.comp hcoe).smul_section
    (TauCeti.Manifold.contMDiff_mgradient ((innerSL ℝ e1).contDiff.contMDiff.comp hcoe))
  have heq : ellipsoidSphereRotField = fun q : S2 ↦ (-(q : EllipsoidAmbient) 1) •
      TauCeti.Manifold.mgradient (𝓡 2) (fun q' : S2 ↦ inner ℝ e0 (q' : EllipsoidAmbient)) q +
      ((q : EllipsoidAmbient) 0) •
      TauCeti.Manifold.mgradient (𝓡 2) (fun q' : S2 ↦ inner ℝ e1 (q' : EllipsoidAmbient)) q := by
    funext q; apply injective_mvfderiv_subtypeVal_sphere q
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      ellipsoidSphereRotField, LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
      show inner ℝ e0 (q : EllipsoidAmbient) = (q : EllipsoidAmbient) 0 by
        simp [e0, PiLp.inner_apply, Fin.sum_univ_three],
      show inner ℝ e1 (q : EllipsoidAmbient) = (q : EllipsoidAmbient) 1 by
        simp [e1, PiLp.inner_apply, Fin.sum_univ_three]]
    ext k; fin_cases k <;> simp [e0, e1] <;> ring
  rw [heq]; exact h0.add_section h1

/-- Intrinsic rotational Killing vector field `v` on `Ellipsoid ha ha one_pos`, restricting `u`. -/
def ellipsoidIntrinsicRotField {a : ℝ} (ha : 0 < a) (p : Ellipsoid ha ha one_pos) :
    TangentSpace (𝓡 2) p :=
  mfderiv (𝓡 2) (𝓡 2) (WithMetric.toWithMetric (ellipsoidMetric ha ha one_pos)) p.ofWithMetric
    (ellipsoidSphereRotField p.ofWithMetric)

theorem contMDiff_ellipsoidIntrinsicRotField {a : ℝ} (ha : 0 < a) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% (ellipsoidIntrinsicRotField ha)) := by
  let d := WithMetric.diffeomorph (ellipsoidMetric ha ha one_pos) ∞
  refine ((d.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_ellipsoidSphereRotField.comp d.contMDiff)).congr fun p ↦ ?_
  simp only [Function.comp_apply, tangentMap, d, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm]
  ext1; · exact WithMetric.toWithMetric_ofWithMetric (ellipsoidMetric ha ha one_pos) p
  · rfl

theorem mvfderiv_ellipsoidCoe_intrinsicRotField {a : ℝ} (ha : 0 < a)
    (p : Ellipsoid ha ha one_pos) :
    mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
        (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
        (ellipsoidIntrinsicRotField ha p) = ellipsoidRotField (ellipsoidCoe p) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).injective
  rw [ellipsoidRotField, ContinuousLinearEquiv.apply_symm_apply]
  change mvfderiv (𝓡 2) (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
    (ellipsoidIntrinsicRotField ha p) = _
  rw [ellipsoidCoe_def, WithMetric.mvfderiv_comp_ofWithMetric_apply, ellipsoidIntrinsicRotField,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply,
    mvfderiv_ellipsoidImmersion, ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← TauCeti.coe_sphereTangentEquiv_apply, ellipsoidSphereRotField,
    LinearIsometryEquiv.apply_symm_apply]
  ext k; fin_cases k <;> simp [ellipsoidImmersion_apply]

theorem deformationTensor_ellipsoidIntrinsicRotField_eq_zero {a : ℝ} (ha : 0 < a)
    (p : Ellipsoid ha ha one_pos) (v w : TangentSpace (𝓡 2) p) :
    deformationTensor (𝓡 2) (ellipsoidIntrinsicRotField ha) p v w = 0 := by
  let f : Ellipsoid ha ha one_pos → EllipsoidAmbient := ellipsoidCoe
  have hf_iso := isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hf_cd : ContMDiffAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) 2 f p :=
    (hf_iso.contMDiff.of_le (by simp)) p
  have hg : ∀ (y : Ellipsoid ha ha one_pos) (u₁ u₂ : TangentSpace (𝓡 2) y),
      inner ℝ u₁ u₂ = inner ℝ (mvfderiv (𝓡 2) f y u₁) (mvfderiv (𝓡 2) f y u₂) := fun y u₁ u₂ ↦ by
    rw [← inner_mfderiv_eq_inner_mvfderiv]; exact (hf_iso.inner_mfderiv y u₁ u₂).symm
  obtain ⟨X, hX, hXp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 2)
    (EuclideanSpace ℝ (Fin 2)) ∞ v
  obtain ⟨Z, hZ, hZp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 2)
    (EuclideanSpace ℝ (Fin 2)) ∞ w
  have hY := ((contMDiff_ellipsoidIntrinsicRotField ha) p).mdifferentiableAt (by simp)
  have hhl1 := (isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).inner_apply_eq_inner_mvfderiv
    hf_cd hg ((hX p).mdifferentiableAt (by simp)) hY w
  have hhl2 := (isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).inner_apply_eq_inner_mvfderiv
    hf_cd hg ((hZ p).mdifferentiableAt (by simp)) hY v
  rw [hXp] at hhl1; rw [hZp] at hhl2; rw [real_inner_comm] at hhl2
  have hfn : (fun y : Ellipsoid ha ha one_pos ↦
      mvfderiv (𝓡 2) f y (ellipsoidIntrinsicRotField ha y)) = fun y ↦ J₃ (f y) :=
    funext fun y ↦ mvfderiv_ellipsoidCoe_intrinsicRotField ha y
  have hmv_eq (u : TangentSpace (𝓡 2) p) :
      mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) f y (ellipsoidIntrinsicRotField ha y)) p u =
        J₃ (mvfderiv (𝓡 2) f p u) := by
    rw [hfn]; change mvfderiv (𝓡 2) (⇑J₃ ∘ f) p u = _
    rw [mvfderiv_comp_apply p J₃.differentiableAt.mdifferentiableAt
      ((hf_iso.contMDiff.mdifferentiable (by simp)) p), mvfderiv_eq_fderiv, J₃.fderiv]; rfl
  rw [deformationTensor_apply, hhl1, hhl2, hmv_eq v, hmv_eq w,
    real_inner_comm (mvfderiv (𝓡 2) f p w), add_comm]
  exact inner_J₃_skew (mvfderiv (𝓡 2) f p w) (mvfderiv (𝓡 2) f p v)

theorem divergence_ellipsoidIntrinsicRotField_eq_zero {a : ℝ} (ha : 0 < a)
    (p : Ellipsoid ha ha one_pos) : divergence (𝓡 2) (ellipsoidIntrinsicRotField ha) p = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))
  have hsum := sum_deformationTensor_self (ellipsoidIntrinsicRotField ha) p b
  simp only [deformationTensor_ellipsoidIntrinsicRotField_eq_zero, Finset.sum_const_zero] at hsum
  linarith

private lemma ellipsoidLambda_pi_div_four_val :
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 4]
    0 < Real.sin (z 1) ∧ ellipsoidLambda 2 (z 1) ^ 4 = 25 / 4 := by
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
    rw [show ellipsoidLambda 2 (z 1) ^ 4 = (ellipsoidLambda 2 (z 1) ^ 2) ^ 2 by ring, hl2]
    norm_num
  exact ⟨hz, hl4⟩

/-- **Joint non-vacuity witness on `Ellipsoid` (`a = 2`)**: at `p = ψ(0, π / 4, 1)` with
`F = ellipsoidAdaptedFrame`, `u = ellipsoidRotField`, and `v = ellipsoidIntrinsicRotField`,
all hypotheses of Theorems 5.5 and 5.6 hold simultaneously with `v p ≠ 0`, `κ(p) ≠ 0`, and
`H(p) ≠ 0`. -/
theorem ellipsoid_a2_bochnerDecomposition_witness :
    let ha2 : (0 : ℝ) < 2 := by norm_num
    let F := ellipsoidAdaptedFrame ha2; let p := ellipsoidSphericalChart ha2 !₂[0, Real.pi / 4]
    let u := ellipsoidRotField; let v := ellipsoidIntrinsicRotField ha2
    let hf := isIsometricImmersion_ellipsoidCoe ha2 ha2 one_pos
    v p ≠ 0 ∧ gaussianCurvature (𝓡 2) (Ellipsoid ha2 ha2 one_pos) p = 4 / 25 ∧
      gaussianCurvature (𝓡 2) (Ellipsoid ha2 ha2 one_pos) p ≠ 0 ∧ F.meanCurvature p ≠ 0 ∧
      (p ∈ ellipsoidOpenU ha2 ∧
        F.curvatureForm 0 1 (ellipsoidCoe p) ![F.b 0 (ellipsoidCoe p), F.b 1 (ellipsoidCoe p)] =
          0 ∧ ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) ∧
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v) ∧
        (∀ᶠ z in 𝓝 p, u (ellipsoidCoe z) =
          mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe z (v z)) ∧
        (∀ᶠ y in 𝓝 (ellipsoidCoe p), divergence 𝓘(ℝ, EllipsoidAmbient) u y = 0) ∧
        divergence (𝓡 2) v p = 0) ∧
      (F.bochnerTanComp u p =
        bochnerLaplacian (𝓡 2) v p + gaussianCurvature (𝓡 2) (Ellipsoid ha2 ha2 one_pos) p • v p -
          (2 * F.meanCurvature p) • F.shapeOp ((hf.contMDiff.of_le (by simp)) p) (v p) +
          F.E_op p (v p) + (2 * F.rho u (ellipsoidCoe p)) • F.X₃_tan p +
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 0 z) (u z))
              (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) • F.bz 0 p +
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 1 z) (u z))
              (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) • F.bz 1 p +
          F.N_op p (F.q_tan u p)) ∧
      (F.bochnerTanComp u p =
        bochnerLaplacian (𝓡 2) v p + gaussianCurvature (𝓡 2) (Ellipsoid ha2 ha2 one_pos) p • v p -
          (2 * F.meanCurvature p) • F.shapeOp ((hf.contMDiff.of_le (by simp)) p) (v p) +
          F.E_op p (v p) +
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 0 z) (u z))
              (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) • F.bz 0 p +
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 1 z) (u z))
              (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) • F.bz 1 p +
          F.N_op p (F.q_tan u p) ∧
        F.bochnerNormComp u p = 2 * F.sigma_hat_coeff v p + F.gamma 2 (ellipsoidCoe p) *
            (mvfderiv (𝓡 2) (fun z ↦ inner ℝ (F.bz 0 z) (v z)) p (F.bz 1 p) -
              mvfderiv (𝓡 2) (fun z ↦ inner ℝ (F.bz 1 z) (v z)) p (F.bz 0 p)) +
          2 * F.secondFundForm p (F.w_vec p) (F.K_rot p (v p)) +
          F.secondFundFormAdj p (F.X₃_tan p) (v p) + F.T_div_c_form p (v p) -
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 0 z) (u z))
            (ellipsoidCoe p) (F.b 0 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) -
          hessian 𝓘(ℝ, EllipsoidAmbient) (fun z ↦ inner ℝ (F.b 1 z) (u z))
            (ellipsoidCoe p) (F.b 1 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) +
          inner ℝ (F.K_rot p (F.w_vec p)) (F.q_tan u p)) := by
  intro ha2 F p u v hf
  obtain ⟨hz, hlam4⟩ := ellipsoidLambda_pi_div_four_val
  have hp := ellipsoidSphericalChart_mem_openU ha2 hz
  have hcurv : F.curvatureForm 0 1 (ellipsoidCoe p)
      ![F.b 0 (ellipsoidCoe p), F.b 1 (ellipsoidCoe p)] = 0 := by
    rw [F.curvatureForm_eq_zero_of_flat
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space
        (ellipsoidCoe p)) 0 1]; simp
  have hu := contMDiff_ellipsoidRotField; have hv := contMDiff_ellipsoidIntrinsicRotField ha2
  have huv : ∀ᶠ z in 𝓝 p, u (ellipsoidCoe z) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe z (v z) :=
    Filter.Eventually.of_forall fun z ↦ (mvfderiv_ellipsoidCoe_intrinsicRotField ha2 z).symm
  have hdiv : ∀ᶠ y in 𝓝 (ellipsoidCoe p), divergence 𝓘(ℝ, EllipsoidAmbient) u y = 0 :=
    Filter.Eventually.of_forall divergence_ellipsoidRotField_eq_zero
  have hdiv_v := divergence_ellipsoidIntrinsicRotField_eq_zero ha2 p
  have hv_ne : v p ≠ 0 := by
    intro h0; have hpush := mvfderiv_ellipsoidCoe_intrinsicRotField ha2 p
    dsimp only [v] at h0; rw [h0, map_zero] at hpush
    have h1 := congrArg (fun q : TangentSpace 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p) q) 1) hpush
    dsimp only [p] at h1; rw [ellipsoidCoe_sphericalChart, map_zero, PiLp.zero_apply,
      ellipsoidRotField, ContinuousLinearEquiv.apply_symm_apply, J₃_apply_one,
      ellipsoidSphericalMap_apply_zero] at h1
    change (0 : ℝ) = 2 * 1 * Real.cos 0 * Real.sin (Real.pi / 4) at h1
    rw [Real.cos_zero, Real.sin_pi_div_four] at h1
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    linarith
  have hK : gaussianCurvature (𝓡 2) (Ellipsoid ha2 ha2 one_pos) p = 4 / 25 := by
    rw [gaussianCurvature_ellipsoidSphericalChart ha2, hlam4]; norm_num
  have hH_ne : F.meanCurvature p ≠ 0 := by
    obtain ⟨_, _, _, _, h2H, _, _, _, _, _, _⟩ := ellipsoid_frameCoeffs_sphericalChart ha2 hz
    have hlam_pos := ellipsoidLambda_pos ha2 ((!₂[0, Real.pi / 4] : EuclideanSpace ℝ (Fin 2)) 1)
    have hneg : 2 * F.meanCurvature p < 0 := by
      rw [h2H, neg_div]; linarith [div_pos one_pos (mul_pos two_pos hlam_pos),
        div_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hlam_pos 3)]
    linarith
  have h55 := F.bochnerLaplacian_tangential_and_normal_eq_of_curvatureForm_zero
    hp hf hcurv hu hv huv
  have h56 := F.bochnerLaplacian_of_divergence_eq_zero_compatible_of_curvatureForm_zero
    hp hf hcurv hu hv huv hdiv hdiv_v
  exact ⟨hv_ne, hK, by rw [hK]; norm_num, hH_ne,
    ⟨hp, hcurv, hu, hv, huv, hdiv, hdiv_v⟩, h55.1, h56⟩

end JointNonVacuityWitness

end Papers.arxiv_2405_11562
