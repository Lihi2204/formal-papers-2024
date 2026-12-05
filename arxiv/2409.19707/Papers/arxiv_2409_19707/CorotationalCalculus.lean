module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2409_19707.Defs

import PaperLib.Analysis.Matrix.DissipativeExponential
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Objective Stress Rates and Corotational Tensor Calculus

Rate-form hypo-elastic constitutive inversion, Euclidean frame-transformation laws, objectivity and
scalar Leibniz rules for classical non-corotational and corotational stress rates, the spin
transformation characterization of objective corotational rates, commutator equivariance of
isotropic tensor functions, the product and universal chain rules for corotational derivatives,
conservation of isotropic invariants and eigenvalues, Frobenius norm rate identities, and the
perfect elastic fluid stress rate formulas for `arXiv:2409.19707v1`, formalized under standard Lean
axioms.

## Source correspondence

- Section 1.1 (`pos_cor_1_2509.tex`): `rate_form_stiffness_compliance_iff`,
  `rate_form_posDef_stiffness_compliance_iff`, `inducedStiffness_stress_rep_eq`,
  `leftCauchyGreen_mul`, `velocityGradient_frame_transform`, `eulerianStretching_frame_transform`,
  `vorticity_frame_transform`, `cotterRivlinRate_frame_transform`, `oldroydRate_frame_transform`,
  `biezenoHenckyRate_frame_transform`, `truesdellRate_frame_transform`,
  `classicalObjectiveRates_conj_transpose_frame`, `exists_materialDeriv_not_frameIndifferent`,
  `cotterRivlinRate_smul`, `oldroydRate_smul`, `biezenoHenckyRate_smul`, `truesdellRate_smul`,
  `corotationalRate_smul`, `zarembaJaumannRate_smul`.
- Section 1.2 (`pos_cor_1_2509.tex`): `corotationalRate_frame_transform`,
  `frameSpin_mul_orthogonal`, `corotationalRate_objective_iff_spin_transform`,
  `vorticity_polar_factorization`, `isotropicOnPosDef_commutator_eq_fderiv`,
  `isotropicOnPosDef_adCommutator_eq_fderiv`, `isotropicSymFun_commutator_eq_fderiv`,
  `isotropicSymFun_adCommutator_eq_fderiv`, `corotationalRate_mul`,
  `corotationalRate_comp_sym3_mul`, `corotationalRate_isotropic_mul_eq_fderiv`,
  `exists_truesdellRate_mul_ne`, `exists_truesdellRate_chain_ne`, `corotationalRateSym3`,
  `expSym3`, `logSym3`, `logStressRep`, `corotationalRate_isotropicOnPosDef_comp`,
  `corotationalRate_logStressRep_chain_rule`, `corotationalRate_const_smul_one`,
  `truesdellRate_const_smul_one`, `exists_truesdellRate_const_smul_one_ne_zero`,
  `corotationalRate_const`, `isotropicScalar_const_of_corotationalRate_frame_eq_zero`,
  `deriv_isotropicScalar_eq_zero_of_corotationalRate_frame_eq_zero`,
  `eigenvalues₀_const_of_corotationalRate_frame_eq_zero`,
  `deriv_isotropicScalar_eq_zero_of_corotationalRate_eq_zero`,
  `two_mul_inner_corotationalStep_eq_deriv_norm_sq`,
  `two_mul_inner_corotationalRate_eq_deriv_norm_sq`, `perfectElasticFluidStress`,
  `hasDerivAt_perfectElasticFluid_pressure`, `corotationalRate_perfectElasticFluidStress`,
  `truesdellRate_perfectElasticFluidStress`, `errata_eqperfcomp01_exponent_disproof`.

## Formalization Notes

In `pos_cor_1_2509.tex:742-743` (`\eqref{eqperfcomp01}`), the three intermediate expressions on
lines 742–743 print `(\sqrt{\det B})^{-1/2}` instead of `(\sqrt{\det B})^{-1}` before line 744
cancels with `det B` to `√(det B)` (`errata_eqperfcomp01_exponent_disproof`);
`hasDerivAt_perfectElasticFluid_pressure` proves the corrected identity.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Subtype and Matrix Calculus Helpers -/

private noncomputable def sym3SubtypeCLM : Sym3 →L[ℝ] Mat3 :=
  (selfAdjoint.submodule ℝ Mat3).subtypeL

private lemma hasDerivAt_sym3_iff {γ : ℝ → Sym3} {v : Sym3} {t : ℝ} :
    HasDerivAt γ v t ↔ HasDerivAt (fun s ↦ (γ s : Mat3)) (v : Mat3) t := by
  refine ⟨fun h ↦ (sym3SubtypeCLM.hasFDerivAt.comp_hasDerivAt t h :
      HasDerivAt (fun s ↦ (γ s : Mat3)) (v : Mat3) t), fun h ↦ ?_⟩
  have hcomp : HasDerivAt (fun s ↦ symPartCLM (γ s : Mat3)) (symPartCLM (v : Mat3)) t :=
    symPartCLM.hasFDerivAt.comp_hasDerivAt t h
  have hv : symPartCLM (v : Mat3) = v := by rw [symPartCLM_apply, symPartSym3_coe]
  have hfn : (fun s ↦ symPartCLM (γ s : Mat3)) = γ :=
    funext fun s ↦ by rw [symPartCLM_apply, symPartSym3_coe]
  rwa [hv, hfn] at hcomp

private lemma differentiableAt_sym3_iff {γ : ℝ → Sym3} {t : ℝ} :
    DifferentiableAt ℝ γ t ↔ DifferentiableAt ℝ (fun s ↦ (γ s : Mat3)) t := by
  refine ⟨fun h ↦ (hasDerivAt_sym3_iff.mp h.hasDerivAt).differentiableAt, fun h ↦ ?_⟩
  have hcomp : DifferentiableAt ℝ (fun s ↦ symPartCLM (γ s : Mat3)) t :=
    symPartCLM.differentiableAt.comp t h
  have hfn : (fun s ↦ symPartCLM (γ s : Mat3)) = γ :=
    funext fun s ↦ by rw [symPartCLM_apply, symPartSym3_coe]
  rwa [hfn] at hcomp

private lemma coe_deriv_sym3 (γ : ℝ → Sym3) (t : ℝ) :
    ((deriv γ t : Sym3) : Mat3) = deriv (fun s ↦ (γ s : Mat3)) t := by
  by_cases h : DifferentiableAt ℝ γ t
  · have hd : deriv (fun s ↦ (γ s : Mat3)) t = ((deriv γ t : Sym3) : Mat3) :=
      (hasDerivAt_sym3_iff.mp h.hasDerivAt).deriv
    exact hd.symm
  · have hmat : ¬ DifferentiableAt ℝ (fun s ↦ (γ s : Mat3)) t :=
      fun hm ↦ h (differentiableAt_sym3_iff.mpr hm)
    have h1 : (deriv γ t : Sym3) = 0 := deriv_zero_of_not_differentiableAt h
    have h2 : deriv (fun s ↦ (γ s : Mat3)) t = 0 := deriv_zero_of_not_differentiableAt hmat
    rw [h1, h2, AddSubgroup.coe_zero]

private lemma exp_mul_exp_neg_mat3 (A : Mat3) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma hasDerivAt_exp_smul_mat3 (M : Mat3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (NormedSpace.exp (t • M) * M) t := by
  let toMat : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have htoMat_inv : ∀ A : Mat3, toMat (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) = A :=
    fun A ↦ LinearEquiv.symm_apply_apply Matrix.toEuclideanLin A
  have hclm := hasDerivAt_exp_smul_const (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) t
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M)))
      (toMat (NormedSpace.exp (t • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) *
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M)) t :=
    toMat.hasFDerivAt.comp_hasDerivAt t hclm
  have hfn : (fun s : ℝ ↦
      toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M))) =
      fun s : ℝ ↦ NormedSpace.exp (s • M) := funext fun s ↦ by
    rw [← Matrix.toEuclideanCLM_exp_smul, htoMat_inv]
  have hval : toMat (NormedSpace.exp (t • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) *
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) = NormedSpace.exp (t • M) * M := by
    rw [← Matrix.toEuclideanCLM_exp_smul, ← map_mul, htoMat_inv]
  rwa [hfn, hval] at hcomp

private lemma conj_mul_conj {Q A B : Mat3} (hQTQ : Qᵀ * Q = 1) :
    (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := by
  calc (Q * A * Qᵀ) * (Q * B * Qᵀ)
      = Q * (A * ((Qᵀ * Q) * (B * Qᵀ))) := by simp only [Matrix.mul_assoc]
    _ = Q * (A * B) * Qᵀ := by rw [hQTQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-! ### Rate-Form Compliance Inversion and Frame-Transformation Kinematics -/

/-- Equivalence of rate-form tangent stiffness and compliance laws for an invertible fourth-order
stiffness operator `ℍ : Sym3 ≃ₗ[ℝ] Sym3` with compliance `𝕊 = ℍ.symm`. -/
theorem rate_form_stiffness_compliance_iff (ℍ : Sym3 ≃ₗ[ℝ] Sym3) (σSharp D : Sym3) :
    σSharp = ℍ D ↔ D = ℍ.symm σSharp :=
  ⟨fun h ↦ by rw [h, LinearEquiv.symm_apply_apply],
   fun h ↦ by rw [h, LinearEquiv.apply_symm_apply]⟩

/-- Rate-form stiffness-compliance inversion specialized to a positive-definite fourth-order
operator `ℍ : Sym3 →ₗ[ℝ] Sym3`. -/
theorem rate_form_posDef_stiffness_compliance_iff {ℍ : Sym3 →ₗ[ℝ] Sym3}
    (hℍ : IsPosDefSym4 ℍ) (σSharp D : Sym3) :
    σSharp = ℍ D ↔ D = (LinearEquiv.ofBijective ℍ hℍ.bijective).symm σSharp :=
  rate_form_stiffness_compliance_iff (LinearEquiv.ofBijective ℍ hℍ.bijective) σSharp D

/-- Consistency of expressing an induced Finger-parametrized tangent stiffness `ℍSharp B` as a
function of the Cauchy stress `σ B` whenever `σ` admits a left inverse `σInv` on `SymPosDef3`. -/
theorem inducedStiffness_stress_rep_eq (ℍSharp : Sym3 → Sym3 →ₗ[ℝ] Sym3)
    {σ σInv : Sym3 → Sym3} (hinv : ∀ B ∈ SymPosDef3, σInv (σ B) = B)
    {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    ℍSharp (σInv (σ B)) D = ℍSharp B D := by
  rw [hinv B hB]

/-- Congruence transformation of the left Cauchy–Green tensor under left multiplication `Q * F`. -/
theorem leftCauchyGreen_mul (Q F : Mat3) :
    leftCauchyGreen (Q * F) = Q * leftCauchyGreen F * Qᵀ := by
  simp only [leftCauchyGreen_apply, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Congruence transformation of `leftCauchyGreenSym3` under left multiplication `Q * F`. -/
theorem leftCauchyGreenSym3_mul (Q F : Mat3) :
    leftCauchyGreenSym3 (Q * F) = conjSym3 Q (leftCauchyGreenSym3 F) :=
  Subtype.ext <| by
    rw [coe_leftCauchyGreenSym3, coe_conjSym3, coe_leftCauchyGreenSym3, leftCauchyGreen_mul]

/-- Skew-symmetry of the spin tensor `Q' * (Q t)ᵀ` of an orthogonal frame curve `Q`. -/
theorem frameSpin_transpose_eq_neg {Q : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Q' * (Q t)ᵀ)ᵀ = -(Q' * (Q t)ᵀ) :=
  (backRotated_corotationalStep hQ (hasDerivAt_const t (0 : Mat3)) hQ_orth).2

private lemma infinitesimalStrain_conj_orthogonal {Q : Mat3}
    (_hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    Matrix.infinitesimalStrain (Q * X * Qᵀ) = Q * Matrix.infinitesimalStrain X * Qᵀ := by
  rw [Matrix.infinitesimalStrain_def, Matrix.infinitesimalStrain_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Euclidean frame-transformation law for the spatial velocity gradient `L = Ḟ * F⁻¹` under a
time-dependent orthogonal change of observer `F*(s) = Q s * F s`. -/
theorem velocityGradient_frame_transform {Q F : ℝ → Mat3} {Q' F' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hF : HasDerivAt F F' t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : (F t).det ≠ 0) :
    velocityGradient (fun s ↦ Q s * F s) t =
      Q' * (Q t)ᵀ + Q t * velocityGradient F t * (Q t)ᵀ := by
  have hQQT : Q t * (Q t)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp (hQ_orth t)
  have hFinv : F t * (F t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hQFinv : (Q t * F t)⁻¹ = (F t)⁻¹ * (Q t)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Q t * F t) * ((F t)⁻¹ * (Q t)ᵀ)
        = Q t * ((F t * (F t)⁻¹) * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFinv, Matrix.one_mul, hQQT]
  have hdQF : deriv (fun s ↦ Q s * F s) t = Q' * F t + Q t * F' :=
    (hQ.mul hF : HasDerivAt (fun s ↦ Q s * F s) _ t).deriv
  have hdF : deriv F t = F' := hF.deriv
  rw [velocityGradient_apply, velocityGradient_apply, hdQF, hdF, hQFinv, Matrix.add_mul]
  calc Q' * F t * ((F t)⁻¹ * (Q t)ᵀ) + Q t * F' * ((F t)⁻¹ * (Q t)ᵀ)
      = Q' * ((F t * (F t)⁻¹) * (Q t)ᵀ) + Q t * (F' * (F t)⁻¹) * (Q t)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q' * (Q t)ᵀ + Q t * (F' * (F t)⁻¹) * (Q t)ᵀ := by rw [hFinv, Matrix.one_mul]

/-- Euclidean frame-transformation law for the Eulerian stretching tensor `D = sym L`: `D` is an
objective tensor transforming by congruence `D* = Q * D * Qᵀ`. -/
theorem eulerianStretching_frame_transform {Q F : ℝ → Mat3} {Q' F' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hF : HasDerivAt F F' t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : (F t).det ≠ 0) :
    eulerianStretching (fun s ↦ Q s * F s) t = conjSym3 (Q t) (eulerianStretching F t) := by
  apply Subtype.ext
  rw [eulerianStretching_apply, eulerianStretching_apply, coe_conjSym3, coe_symPartSym3,
    coe_symPartSym3, velocityGradient_frame_transform hQ hF hQ_orth hdet,
    Matrix.infinitesimalStrain_add,
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg (frameSpin_transpose_eq_neg hQ hQ_orth),
    zero_add, infinitesimalStrain_conj_orthogonal (hQ_orth t)]

/-- Euclidean frame-transformation law for the vorticity tensor `W = skew L`: `W` transforms by
the spin law `W* = Q' * Qᵀ + Q * W * Qᵀ`. -/
theorem vorticity_frame_transform {Q F : ℝ → Mat3} {Q' F' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hF : HasDerivAt F F' t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : (F t).det ≠ 0) :
    (vorticity (fun s ↦ Q s * F s) t : Mat3) =
      Q' * (Q t)ᵀ + Q t * (vorticity F t : Mat3) * (Q t)ᵀ := by
  have hL := velocityGradient_frame_transform hQ hF hQ_orth hdet
  have hD := congrArg (fun S : Sym3 ↦ (S : Mat3))
    (eulerianStretching_frame_transform hQ hF hQ_orth hdet)
  simp only [eulerianStretching_apply, coe_symPartSym3, coe_conjSym3] at hD
  have hsplit1 := (Matrix.infinitesimalStrain_add_infinitesimalRotation
    (velocityGradient (fun s ↦ Q s * F s) t)).symm
  rw [vorticity_apply, vorticity_apply, coe_skewPartSkew3, coe_skewPartSkew3]
  rw [hD] at hsplit1
  conv_lhs at hsplit1 => rw [hL]
  have hsplit2 : Q' * (Q t)ᵀ + Q t * velocityGradient F t * (Q t)ᵀ =
      Q t * Matrix.infinitesimalStrain (velocityGradient F t) * (Q t)ᵀ +
        (Q' * (Q t)ᵀ + Q t * Matrix.infinitesimalRotation (velocityGradient F t) * (Q t)ᵀ) := by
    conv_lhs => rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation (velocityGradient F t)]
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  exact add_left_cancel (hsplit1.symm.trans hsplit2)

/-- Polar spin decomposition of vorticity `W = R' * Rᵀ + R * skew(U' * U⁻¹) * Rᵀ` along a right
polar factorization `F s = R s * U s` with orthogonal `R s` and invertible `U t`. -/
theorem vorticity_polar_factorization {R U : ℝ → Mat3} {R' U' : Mat3} {t : ℝ}
    (hR : HasDerivAt R R' t) (hU : HasDerivAt U U' t)
    (hR_orth : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hUdet : (U t).det ≠ 0) :
    (vorticity (fun s ↦ R s * U s) t : Mat3) =
      R' * (R t)ᵀ + R t * Matrix.infinitesimalRotation (U' * (U t)⁻¹) * (R t)ᵀ := by
  have hdU : deriv U t = U' := hU.deriv
  rw [vorticity_frame_transform hR hU hR_orth hUdet, vorticity_apply, coe_skewPartSkew3,
    velocityGradient_apply, hdU]

/-! ### Objectivity, Non-Objectivity of Material Derivative, and Scalar Leibniz Rules -/

private lemma deriv_conj_orthogonal {Q σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t) :
    deriv (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q' * σ t * (Q t)ᵀ + Q t * deriv σ t * (Q t)ᵀ + Q t * σ t * Q'ᵀ := by
  have hd : deriv (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      (Q' * σ t + Q t * deriv σ t) * (Q t)ᵀ + (Q t * σ t) * Q'ᵀ :=
    (((hQ.mul hσ.hasDerivAt : HasDerivAt (fun s ↦ Q s * σ s) _ t).mul
      (hasDerivAt_mat3_transpose hQ)) : HasDerivAt (fun s ↦ Q s * σ s * (Q s)ᵀ) _ t).deriv
  rw [hd, Matrix.add_mul]

private lemma orthogonal_deriv_cancel_left {Q : Mat3} {Q' : Mat3}
    (hQTQ : Qᵀ * Q = 1) (hskew : (Q' * Qᵀ)ᵀ = -(Q' * Qᵀ)) :
    Q * Q'ᵀ * Q = -Q' ∧ Qᵀ * Q' * Qᵀ = -Q'ᵀ := by
  have h1 : Q * Q'ᵀ = -(Q' * Qᵀ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hskew
  have h2 : Q' * Qᵀ = -(Q * Q'ᵀ) := by rw [h1, neg_neg]
  refine ⟨?_, ?_⟩
  · calc Q * Q'ᵀ * Q = -(Q' * Qᵀ) * Q := by rw [h1]
      _ = -(Q' * (Qᵀ * Q)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -Q' := by rw [hQTQ, Matrix.mul_one]
  · calc Qᵀ * Q' * Qᵀ = Qᵀ * (Q' * Qᵀ) := by rw [Matrix.mul_assoc]
      _ = -((Qᵀ * Q) * Q'ᵀ) := by rw [h2, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -Q'ᵀ := by rw [hQTQ, Matrix.one_mul]

private lemma trace_infinitesimalStrain_frame_transform {Q L Q' : Mat3}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hskew : (Q' * Qᵀ)ᵀ = -(Q' * Qᵀ)) :
    (Matrix.infinitesimalStrain (Q' * Qᵀ + Q * L * Qᵀ)).trace =
      (Matrix.infinitesimalStrain L).trace := by
  have hQTQ : Qᵀ * Q = 1 := mem_orthogonalGroup_fin3_iff'.mp hQ
  rw [Matrix.infinitesimalStrain_add,
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hskew, zero_add,
    infinitesimalStrain_conj_orthogonal hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ,
    Matrix.one_mul]

/-- Euclidean frame-indifference (objectivity) of the Cotter–Rivlin stress rate under a
time-dependent orthogonal change of observer `σ* = Q * σ * Qᵀ` and `L* = Q' * Qᵀ + Q * L * Qᵀ`. -/
theorem cotterRivlinRate_frame_transform {Q L σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {LStar : ℝ → Mat3} (hLStar : LStar t = Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) :
    cotterRivlinRate LStar (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q t * cotterRivlinRate L σ t * (Q t)ᵀ := by
  have hQTQ : (Q t)ᵀ * Q t = 1 := mem_orthogonalGroup_fin3_iff'.mp (hQ_orth t)
  obtain ⟨hL1, hL2⟩ :=
    orthogonal_deriv_cancel_left hQTQ (frameSpin_transpose_eq_neg hQ hQ_orth)
  rw [cotterRivlinRate_apply, cotterRivlinRate_apply, deriv_conj_orthogonal hQ hσ, hLStar]
  have ht1 : (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ)ᵀ * (Q t * σ t * (Q t)ᵀ) =
      -(Q' * σ t * (Q t)ᵀ) + Q t * ((L t)ᵀ * σ t) * (Q t)ᵀ := by
    have htr : (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ)ᵀ = Q t * Q'ᵀ + Q t * (L t)ᵀ * (Q t)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [htr, Matrix.add_mul, conj_mul_conj hQTQ]
    congr 1
    calc Q t * Q'ᵀ * (Q t * σ t * (Q t)ᵀ)
        = (Q t * Q'ᵀ * Q t) * σ t * (Q t)ᵀ := by simp only [Matrix.mul_assoc]
      _ = -(Q' * σ t * (Q t)ᵀ) := by rw [hL1, Matrix.neg_mul, Matrix.neg_mul]
  have ht2 : (Q t * σ t * (Q t)ᵀ) * (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) =
      -(Q t * σ t * Q'ᵀ) + Q t * (σ t * L t) * (Q t)ᵀ := by
    rw [Matrix.mul_add, conj_mul_conj hQTQ]
    congr 1
    calc (Q t * σ t * (Q t)ᵀ) * (Q' * (Q t)ᵀ)
        = Q t * σ t * ((Q t)ᵀ * Q' * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = -(Q t * σ t * Q'ᵀ) := by rw [hL2, Matrix.mul_neg]
  rw [ht1, ht2, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel

/-- Euclidean frame-indifference (objectivity) of the contravariant Oldroyd stress rate under
`σ* = Q * σ * Qᵀ` and `L* = Q' * Qᵀ + Q * L * Qᵀ`. -/
theorem oldroydRate_frame_transform {Q L σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {LStar : ℝ → Mat3} (hLStar : LStar t = Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) :
    oldroydRate LStar (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q t * oldroydRate L σ t * (Q t)ᵀ := by
  have hQTQ : (Q t)ᵀ * Q t = 1 := mem_orthogonalGroup_fin3_iff'.mp (hQ_orth t)
  rw [oldroydRate_apply, oldroydRate_apply, deriv_conj_orthogonal hQ hσ, hLStar]
  have ht1 : (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) * (Q t * σ t * (Q t)ᵀ) =
      Q' * σ t * (Q t)ᵀ + Q t * (L t * σ t) * (Q t)ᵀ := by
    rw [Matrix.add_mul, conj_mul_conj hQTQ]
    congr 1
    calc Q' * (Q t)ᵀ * (Q t * σ t * (Q t)ᵀ)
        = Q' * (((Q t)ᵀ * Q t) * (σ t * (Q t)ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Q' * σ t * (Q t)ᵀ := by rw [hQTQ, Matrix.one_mul, Matrix.mul_assoc]
  have ht2 : (Q t * σ t * (Q t)ᵀ) * (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ)ᵀ =
      Q t * σ t * Q'ᵀ + Q t * (σ t * (L t)ᵀ) * (Q t)ᵀ := by
    have htr : (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ)ᵀ = Q t * Q'ᵀ + Q t * (L t)ᵀ * (Q t)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [htr, Matrix.mul_add, conj_mul_conj hQTQ]
    congr 1
    calc (Q t * σ t * (Q t)ᵀ) * (Q t * Q'ᵀ)
        = Q t * (σ t * (((Q t)ᵀ * Q t) * Q'ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Q t * σ t * Q'ᵀ := by rw [hQTQ, Matrix.one_mul, Matrix.mul_assoc]
  rw [ht1, ht2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; abel

/-- Euclidean frame-indifference (objectivity) of the Truesdell stress rate under
`σ* = Q * σ * Qᵀ` and `L* = Q' * Qᵀ + Q * L * Qᵀ`. -/
theorem truesdellRate_frame_transform {Q L σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {LStar : ℝ → Mat3} (hLStar : LStar t = Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) :
    truesdellRate LStar (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q t * truesdellRate L σ t * (Q t)ᵀ := by
  have hold := oldroydRate_frame_transform hQ hσ hQ_orth hLStar
  have htr : (Matrix.infinitesimalStrain (LStar t)).trace =
      (Matrix.infinitesimalStrain (L t)).trace := by
    rw [hLStar]
    exact trace_infinitesimalStrain_frame_transform (hQ_orth t)
      (frameSpin_transpose_eq_neg hQ hQ_orth)
  rw [truesdellRate_apply, ← oldroydRate_apply, hold, htr, truesdellRate_apply, ← oldroydRate_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Euclidean frame-indifference (objectivity) of a general corotational rate under the spin
transformation law `Ω* = Q' * Qᵀ + Q * Ω * Qᵀ`. -/
theorem corotationalRate_frame_transform {Q Ω σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {ΩStar : ℝ → Mat3} (hΩStar : ΩStar t = Q' * (Q t)ᵀ + Q t * Ω t * (Q t)ᵀ) :
    corotationalRate ΩStar (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q t * corotationalRate Ω σ t * (Q t)ᵀ := by
  have hQTQ : (Q t)ᵀ * Q t = 1 := mem_orthogonalGroup_fin3_iff'.mp (hQ_orth t)
  obtain ⟨_, hL2⟩ :=
    orthogonal_deriv_cancel_left hQTQ (frameSpin_transpose_eq_neg hQ hQ_orth)
  rw [corotationalRate_apply, corotationalRate_apply, deriv_conj_orthogonal hQ hσ, hΩStar]
  have ht1 : (Q t * σ t * (Q t)ᵀ) * (Q' * (Q t)ᵀ + Q t * Ω t * (Q t)ᵀ) =
      -(Q t * σ t * Q'ᵀ) + Q t * (σ t * Ω t) * (Q t)ᵀ := by
    rw [Matrix.mul_add, conj_mul_conj hQTQ]
    congr 1
    calc (Q t * σ t * (Q t)ᵀ) * (Q' * (Q t)ᵀ)
        = Q t * σ t * ((Q t)ᵀ * Q' * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = -(Q t * σ t * Q'ᵀ) := by rw [hL2, Matrix.mul_neg]
  have ht2 : (Q' * (Q t)ᵀ + Q t * Ω t * (Q t)ᵀ) * (Q t * σ t * (Q t)ᵀ) =
      Q' * σ t * (Q t)ᵀ + Q t * (Ω t * σ t) * (Q t)ᵀ := by
    rw [Matrix.add_mul, conj_mul_conj hQTQ]
    congr 1
    calc Q' * (Q t)ᵀ * (Q t * σ t * (Q t)ᵀ)
        = Q' * (((Q t)ᵀ * Q t) * (σ t * (Q t)ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Q' * σ t * (Q t)ᵀ := by rw [hQTQ, Matrix.one_mul, Matrix.mul_assoc]
  rw [ht1, ht2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; abel

/-- Euclidean frame-indifference (objectivity) of the Biezeno–Hencky (Hill) stress rate under
`σ* = Q * σ * Qᵀ` and `L* = Q' * Qᵀ + Q * L * Qᵀ`. -/
theorem biezenoHenckyRate_frame_transform {Q L σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {LStar : ℝ → Mat3} (hLStar : LStar t = Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ) :
    biezenoHenckyRate LStar (fun s ↦ Q s * σ s * (Q s)ᵀ) t =
      Q t * biezenoHenckyRate L σ t * (Q t)ᵀ := by
  have hskew := frameSpin_transpose_eq_neg hQ hQ_orth
  have hW : Matrix.infinitesimalRotation (LStar t) =
      Q' * (Q t)ᵀ + Q t * Matrix.infinitesimalRotation (L t) * (Q t)ᵀ := by
    rw [hLStar]
    have h1 := (Matrix.infinitesimalStrain_add_infinitesimalRotation
      (Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ)).symm
    rw [Matrix.infinitesimalStrain_add,
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hskew, zero_add,
      infinitesimalStrain_conj_orthogonal (hQ_orth t)] at h1
    have h2 : Q' * (Q t)ᵀ + Q t * L t * (Q t)ᵀ =
        Q t * Matrix.infinitesimalStrain (L t) * (Q t)ᵀ +
          (Q' * (Q t)ᵀ + Q t * Matrix.infinitesimalRotation (L t) * (Q t)ᵀ) := by
      conv_lhs => rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation (L t)]
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    exact add_left_cancel (h1.symm.trans h2)
  have hzj := corotationalRate_frame_transform hQ hσ hQ_orth
    (Ω := fun s ↦ Matrix.infinitesimalRotation (L s))
    (ΩStar := fun s ↦ Matrix.infinitesimalRotation (LStar s)) hW
  have htr : (Matrix.infinitesimalStrain (LStar t)).trace =
      (Matrix.infinitesimalStrain (L t)).trace := by
    rw [hLStar]; exact trace_infinitesimalStrain_frame_transform (hQ_orth t) hskew
  rw [biezenoHenckyRate_apply, ← corotationalRate_apply (fun s ↦ Matrix.infinitesimalRotation _),
    hzj, htr, biezenoHenckyRate_apply, ← corotationalRate_apply
      (fun s ↦ Matrix.infinitesimalRotation _), Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Back-rotated frame-indifference `rate (Qᵀ * σ * Q) = Qᵀ * rate σ * Q` under a time-dependent
orthogonal observer `Q : ℝ → O(3)` for all four classical non-corotational rates. -/
theorem classicalObjectiveRates_conj_transpose_frame {Q L σ : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hσ : DifferentiableAt ℝ σ t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {LRot : ℝ → Mat3} (hLRot : LRot t = Q'ᵀ * Q t + (Q t)ᵀ * L t * Q t) :
    cotterRivlinRate LRot (fun s ↦ (Q s)ᵀ * σ s * Q s) t =
        (Q t)ᵀ * cotterRivlinRate L σ t * Q t ∧
      oldroydRate LRot (fun s ↦ (Q s)ᵀ * σ s * Q s) t =
        (Q t)ᵀ * oldroydRate L σ t * Q t ∧
      biezenoHenckyRate LRot (fun s ↦ (Q s)ᵀ * σ s * Q s) t =
        (Q t)ᵀ * biezenoHenckyRate L σ t * Q t ∧
      truesdellRate LRot (fun s ↦ (Q s)ᵀ * σ s * Q s) t =
        (Q t)ᵀ * truesdellRate L σ t * Q t := by
  have hQT_orth : ∀ s, (Q s)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun s ↦ by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_transpose]
    exact mem_orthogonalGroup_fin3_iff'.mp (hQ_orth s)
  have hQT_deriv : HasDerivAt (fun s ↦ (Q s)ᵀ) Q'ᵀ t := hasDerivAt_mat3_transpose hQ
  have hLRot' : LRot t = Q'ᵀ * ((Q t)ᵀ)ᵀ + (Q t)ᵀ * L t * ((Q t)ᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using hLRot
  exact ⟨by simpa only [Matrix.transpose_transpose] using
      cotterRivlinRate_frame_transform hQT_deriv hσ hQT_orth hLRot',
    by simpa only [Matrix.transpose_transpose] using
      oldroydRate_frame_transform hQT_deriv hσ hQT_orth hLRot',
    by simpa only [Matrix.transpose_transpose] using
      biezenoHenckyRate_frame_transform hQT_deriv hσ hQT_orth hLRot',
    by simpa only [Matrix.transpose_transpose] using
      truesdellRate_frame_transform hQT_deriv hσ hQT_orth hLRot'⟩

/-- The plain material time derivative `deriv σ` fails Euclidean frame-indifference under a
smooth time-dependent orthogonal rotation `Q : ℝ → O(3)`. -/
theorem exists_materialDeriv_not_frameIndifferent :
    ∃ (Q σ : ℝ → Mat3) (t : ℝ), Differentiable ℝ Q ∧ Differentiable ℝ σ ∧
      (∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) ∧ (∀ s, (σ s).IsSymm) ∧
      deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t ≠ (Q t)ᵀ * deriv σ t * Q t ∧
      deriv (fun s ↦ Q s * σ s * (Q s)ᵀ) t ≠ Q t * deriv σ t * (Q t)ᵀ := by
  let Ω₀ : Mat3 := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  have hΩ₀_skew : Ω₀ᵀ = -Ω₀ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ω₀]
  let Q : ℝ → Mat3 := fun s ↦ NormedSpace.exp (s • Ω₀)
  let σ₀ : Mat3 := Matrix.diagonal ![1, 0, 0]
  let σ : ℝ → Mat3 := fun _ ↦ σ₀
  have hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun s ↦ by
    rw [mem_orthogonalGroup_fin3_iff]
    dsimp only [Q]
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hΩ₀_skew, smul_neg]
    exact exp_mul_exp_neg_mat3 (s • Ω₀)
  have hQ_diff : Differentiable ℝ Q := fun s ↦ (hasDerivAt_exp_smul_mat3 Ω₀ s).differentiableAt
  have hσ_diff : Differentiable ℝ σ := differentiable_const σ₀
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hdQ0 : HasDerivAt Q Ω₀ 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_exp_smul_mat3 Ω₀ 0
  have hdσ0 : deriv σ 0 = 0 := (hasDerivAt_const (0 : ℝ) σ₀).deriv
  refine ⟨Q, σ, 0, hQ_diff, hσ_diff, hQ_orth, fun _ ↦ Matrix.isSymm_diagonal _, ?_, ?_⟩
  · have hd1 : deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) 0 = Ω₀ᵀ * σ₀ + σ₀ * Ω₀ := by
      have h : HasDerivAt (fun s ↦ (Q s)ᵀ * σ s * Q s) (Ω₀ᵀ * σ₀ + σ₀ * Ω₀) 0 :=
        (((hasDerivAt_mat3_transpose hdQ0).mul (hasDerivAt_const (0 : ℝ) σ₀) :
          HasDerivAt (fun s ↦ (Q s)ᵀ * σ s) _ 0).mul hdQ0).congr_deriv (by simp [hQ0, σ])
      exact h.deriv
    intro heq
    rw [hd1, hdσ0, Matrix.mul_zero, Matrix.zero_mul, hΩ₀_skew] at heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [σ₀, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.zero_apply] at h01
    norm_num [Ω₀] at h01
  · have hd2 : deriv (fun s ↦ Q s * σ s * (Q s)ᵀ) 0 = Ω₀ * σ₀ + σ₀ * Ω₀ᵀ := by
      rw [deriv_conj_orthogonal hdQ0 (hσ_diff 0), hQ0, hdσ0]
      simp [σ]
    intro heq
    rw [hd2, hdσ0, Matrix.mul_zero, Matrix.zero_mul, hΩ₀_skew] at heq
    have h10 := congrFun (congrFun heq 1) 0
    simp only [σ₀, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.zero_apply] at h10
    norm_num [Ω₀] at h10

private lemma deriv_smul_mat3 {f : ℝ → ℝ} {σ : ℝ → Mat3} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    deriv (fun s ↦ f s • σ s) t = f t • deriv σ t + deriv f t • σ t := by
  have hd : HasDerivAt (fun s ↦ f s • σ s) (f t • deriv σ t + deriv f t • σ t) t :=
    hf.hasDerivAt.smul hσ.hasDerivAt
  exact hd.deriv

/-- Scalar Leibniz rule for the Cotter–Rivlin stress rate. -/
theorem cotterRivlinRate_smul {L σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    cotterRivlinRate L (fun s ↦ f s • σ s) t =
      f t • cotterRivlinRate L σ t + deriv f t • σ t := by
  rw [cotterRivlinRate_apply, cotterRivlinRate_apply, deriv_smul_mat3 hf hσ,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_add]; abel

/-- Scalar Leibniz rule for the contravariant Oldroyd stress rate. -/
theorem oldroydRate_smul {L σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    oldroydRate L (fun s ↦ f s • σ s) t = f t • oldroydRate L σ t + deriv f t • σ t := by
  rw [oldroydRate_apply, oldroydRate_apply, deriv_smul_mat3 hf hσ, Matrix.mul_smul,
    Matrix.smul_mul, ← smul_add, smul_sub]; abel

/-- Scalar Leibniz rule for the Biezeno–Hencky (Hill) stress rate. -/
theorem biezenoHenckyRate_smul {L σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    biezenoHenckyRate L (fun s ↦ f s • σ s) t =
      f t • biezenoHenckyRate L σ t + deriv f t • σ t := by
  rw [biezenoHenckyRate_apply, biezenoHenckyRate_apply, deriv_smul_mat3 hf hσ,
    Matrix.smul_mul, Matrix.mul_smul, smul_comm _ (f t), smul_add, smul_sub, smul_add]; abel

/-- Scalar Leibniz rule for the Truesdell stress rate. -/
theorem truesdellRate_smul {L σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    truesdellRate L (fun s ↦ f s • σ s) t = f t • truesdellRate L σ t + deriv f t • σ t := by
  rw [truesdellRate_apply, truesdellRate_apply, deriv_smul_mat3 hf hσ, Matrix.mul_smul,
    Matrix.smul_mul, smul_comm _ (f t), smul_add, smul_sub, smul_add]; abel

/-- Scalar Leibniz rule for a general corotational rate with arbitrary spin `Ω`. -/
theorem corotationalRate_smul {Ω σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    corotationalRate Ω (fun s ↦ f s • σ s) t = f t • corotationalRate Ω σ t + deriv f t • σ t := by
  rw [corotationalRate_apply, corotationalRate_apply, deriv_smul_mat3 hf hσ,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]; abel

/-- Scalar Leibniz rule for the Zaremba–Jaumann stress rate. -/
theorem zarembaJaumannRate_smul {L σ : ℝ → Mat3} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hσ : DifferentiableAt ℝ σ t) :
    zarembaJaumannRate L (fun s ↦ f s • σ s) t =
      f t • zarembaJaumannRate L σ t + deriv f t • σ t := by
  rw [zarembaJaumannRate_def, zarembaJaumannRate_def]
  exact corotationalRate_smul hf hσ

/-! ### Spin Transformation Characterization of Objective Corotational Rates -/

/-- Under transformation `Qcirc*(s) = Q s * Qcirc s` of a corotated orthogonal frame, the defining
spin `Ω° = Qcirc' * Qcircᵀ` transforms by `Q' * Qᵀ + Q * Ω° * Qᵀ`. -/
theorem frameSpin_mul_orthogonal {Q Qcirc : ℝ → Mat3} {Q' Qcirc' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hQcirc : HasDerivAt Qcirc Qcirc' t)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hQcirc_orth : ∀ s, Qcirc s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (∀ s, Q s * Qcirc s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) ∧
      deriv (fun s ↦ Q s * Qcirc s) t * (Q t * Qcirc t)ᵀ =
        Q' * (Q t)ᵀ + Q t * (Qcirc' * (Qcirc t)ᵀ) * (Q t)ᵀ := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_mul]
    calc (Q s * Qcirc s) * ((Qcirc s)ᵀ * (Q s)ᵀ)
        = Q s * ((Qcirc s * (Qcirc s)ᵀ) * (Q s)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mem_orthogonalGroup_fin3_iff.mp (hQcirc_orth s), Matrix.one_mul,
            mem_orthogonalGroup_fin3_iff.mp (hQ_orth s)]
  · have hd : deriv (fun s ↦ Q s * Qcirc s) t = Q' * Qcirc t + Q t * Qcirc' :=
      (hQ.mul hQcirc : HasDerivAt (fun s ↦ Q s * Qcirc s) _ t).deriv
    rw [hd, Matrix.transpose_mul, Matrix.add_mul]
    congr 1
    · calc Q' * Qcirc t * ((Qcirc t)ᵀ * (Q t)ᵀ)
          = Q' * ((Qcirc t * (Qcirc t)ᵀ) * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Q' * (Q t)ᵀ := by
            rw [mem_orthogonalGroup_fin3_iff.mp (hQcirc_orth t), Matrix.one_mul]
    · simp only [Matrix.mul_assoc]

private lemma skew_eq_zero_of_commute_all_sym3 {Δ : Mat3} (hskew : Δᵀ = -Δ)
    (hcomm : ∀ S : Sym3, (S : Mat3) * Δ - Δ * (S : Mat3) = 0) : Δ = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag := congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
    linarith
  · let Ei : Sym3 := ⟨Matrix.diagonal (Pi.single i (1 : ℝ)),
      mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal _)⟩
    have h := congrFun (congrFun (hcomm Ei) i) j
    simp only [Ei, Matrix.sub_apply, Matrix.zero_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), one_mul, mul_zero, sub_zero] at h
    exact h

/-- Necessary and sufficient spin transformation condition for objectivity of a corotational rate:
given skew-symmetric spins `Ω, ΩStar : Skew3` at instant `t`, the corotational rate transforms
objectively across all differentiable symmetric tensor curves `σ : ℝ → Sym3` if and only if
`(ΩStar : Mat3) = Q' * (Q t)ᵀ + Q t * (Ω : Mat3) * (Q t)ᵀ`. -/
theorem corotationalRate_objective_iff_spin_transform {Q : ℝ → Mat3} {Q' : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (Ω ΩStar : Skew3) :
    (∀ σ : ℝ → Sym3, DifferentiableAt ℝ σ t →
      corotationalRate (fun _ ↦ (ΩStar : Mat3)) (fun s ↦ Q s * (σ s : Mat3) * (Q s)ᵀ) t =
        Q t * corotationalRate (fun _ ↦ (Ω : Mat3)) (fun s ↦ (σ s : Mat3)) t * (Q t)ᵀ) ↔
      (ΩStar : Mat3) = Q' * (Q t)ᵀ + Q t * (Ω : Mat3) * (Q t)ᵀ := by
  refine ⟨fun hobj ↦ ?_, fun hspin σ hσ ↦
    corotationalRate_frame_transform hQ (differentiableAt_sym3_iff.mp hσ) hQ_orth hspin⟩
  set Ωhat : Mat3 := Q' * (Q t)ᵀ + Q t * (Ω : Mat3) * (Q t)ᵀ
  set Δ : Mat3 := (ΩStar : Mat3) - Ωhat
  have hΔ_skew : Δᵀ = -Δ := by
    dsimp only [Δ, Ωhat]
    rw [Matrix.transpose_sub, Matrix.transpose_add, skew3_coe_transpose,
      frameSpin_transpose_eq_neg hQ hQ_orth, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, skew3_coe_transpose, ← Matrix.mul_assoc, Matrix.mul_neg,
      Matrix.neg_mul]
    abel
  have hQQT : Q t * (Q t)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp (hQ_orth t)
  have hΔ_zero : Δ = 0 := skew_eq_zero_of_commute_all_sym3 hΔ_skew fun S ↦ by
    let σ₀ : Sym3 := conjSym3 (Q t)ᵀ S
    have hconj : Q t * (σ₀ : Mat3) * (Q t)ᵀ = (S : Mat3) := by
      dsimp only [σ₀]; rw [coe_conjSym3, Matrix.transpose_transpose]
      calc Q t * ((Q t)ᵀ * (S : Mat3) * Q t) * (Q t)ᵀ
          = (Q t * (Q t)ᵀ) * ((S : Mat3) * (Q t * (Q t)ᵀ)) := by simp only [Matrix.mul_assoc]
        _ = (S : Mat3) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
    have h1 := hobj (fun _ ↦ σ₀) (differentiableAt_const σ₀)
    have h2 := corotationalRate_frame_transform hQ (differentiableAt_const (σ₀ : Mat3)) hQ_orth
      (Ω := fun _ ↦ (Ω : Mat3)) (ΩStar := fun _ ↦ Ωhat) rfl
    have hdiff := h1.trans h2.symm
    rw [corotationalRate_apply, corotationalRate_apply, hconj] at hdiff
    have hsub := sub_eq_zero.mpr hdiff
    calc (S : Mat3) * Δ - Δ * (S : Mat3)
        = (deriv (fun s ↦ Q s * (σ₀ : Mat3) * (Q s)ᵀ) t + (S : Mat3) * (ΩStar : Mat3) -
            (ΩStar : Mat3) * (S : Mat3)) -
          (deriv (fun s ↦ Q s * (σ₀ : Mat3) * (Q s)ᵀ) t + (S : Mat3) * Ωhat -
            Ωhat * (S : Mat3)) := by
            dsimp only [Δ]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = 0 := hsub
  exact sub_eq_zero.mp hΔ_zero

/-! ### Commutator Equivariance, Product Rule, and Universal Chain Rule -/

/-- The matrix exponential `exp (s • Ω)` of a scaled skew-symmetric `3 × 3` real matrix lies in
`O(3)`. -/
theorem exp_smul_skew3_mem_orthogonalGroup (Ω : Skew3) (s : ℝ) :
    NormedSpace.exp (s • (Ω : Mat3)) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_fin3_iff, ← Matrix.exp_transpose, Matrix.transpose_smul,
    skew3_coe_transpose, smul_neg]
  exact exp_mul_exp_neg_mat3 (s • (Ω : Mat3))

private lemma hasDerivAt_conjSym3_exp_skew_zero (Ω : Skew3) (B : Sym3) :
    HasDerivAt (fun s : ℝ ↦ conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) B)
      (symPartSym3 (Matrix.adCommutator (Ω : Mat3) (B : Mat3))) 0 := by
  rw [hasDerivAt_sym3_iff]
  have hsymm : (Matrix.adCommutator (Ω : Mat3) (B : Mat3)).IsSymm := by
    rw [Matrix.adCommutator_apply]
    have h := isSymm_mul_skew_sub_skew_mul B (-Ω)
    simpa only [AddSubgroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub] using h
  rw [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3))) (Ω : Mat3) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_exp_smul_mat3 (Ω : Mat3) 0
  have hexpT : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • (Ω : Mat3)))ᵀ) (-(Ω : Mat3)) 0 := by
    simpa only [skew3_coe_transpose] using hasDerivAt_mat3_transpose hexp
  have hprod : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3)) * (B : Mat3) *
        (NormedSpace.exp (s • (Ω : Mat3)))ᵀ)
      (((Ω : Mat3) * (B : Mat3)) * (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)))ᵀ +
        (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)) * (B : Mat3)) * (-(Ω : Mat3))) 0 :=
    ((hexp.mul_const (B : Mat3) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3)) * (B : Mat3)) _ 0).mul hexpT)
  simpa only [coe_conjSym3, zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.adCommutator_apply] using hprod

/-- Commutator equivariance identity for a tensor function `σ : Sym3 → Sym3` that is isotropic on
`SymPosDef3` and Fréchet differentiable at `B ∈ SymPosDef3`:
`Ω * σ(B) - σ(B) * Ω = D_B σ(B)[Ω * B - B * Ω]`. -/
theorem isotropicOnPosDef_commutator_eq_fderiv {σ : Sym3 → Sym3}
    (hiso : IsIsotropicOnPosDef σ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (hdiff : DifferentiableAt ℝ σ B) (Ω : Skew3) :
    (Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3) =
      (fderiv ℝ σ B (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) : Mat3) := by
  let γ : ℝ → Sym3 := fun s ↦ conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) B
  have hγ0 : γ 0 = B := Subtype.ext <| by simp [γ]
  have hγ_deriv : HasDerivAt γ
      (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) (0 : ℝ) := by
    simpa only [Matrix.adCommutator_apply] using hasDerivAt_conjSym3_exp_skew_zero Ω B
  have hlhs_curve : ∀ s, (σ (γ s) : Mat3) =
      (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3) := fun s ↦ by
    rw [coe_conjSym3]
    exact (isIsotropicOnPosDef_iff σ).mp hiso
      ⟨NormedSpace.exp (s • (Ω : Mat3)), exp_smul_skew3_mem_orthogonalGroup Ω s⟩ B hB
  have hdiff' : HasFDerivAt σ (fderiv ℝ σ B) (γ 0) := hγ0.symm ▸ hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ (σ (γ s) : Mat3))
      (fderiv ℝ σ B (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) : Mat3)
      (0 : ℝ) :=
    hasDerivAt_sym3_iff.mp (hdiff'.comp_hasDerivAt (0 : ℝ) hγ_deriv)
  have hsymm_σ : (Matrix.adCommutator (Ω : Mat3) (σ B : Mat3)).IsSymm := by
    rw [Matrix.adCommutator_apply]
    simpa only [AddSubgroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub] using isSymm_mul_skew_sub_skew_mul (σ B) (-Ω)
  have h2 : HasDerivAt (fun s : ℝ ↦ (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3))
      ((Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3)) (0 : ℝ) := by
    have h := hasDerivAt_sym3_iff.mp (hasDerivAt_conjSym3_exp_skew_zero Ω (σ B))
    rwa [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm_σ,
      Matrix.adCommutator_apply] at h
  have h2' : HasDerivAt (fun s ↦ (σ (γ s) : Mat3))
      ((Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3)) (0 : ℝ) := by
    rwa [show (fun s ↦ (σ (γ s) : Mat3)) =
      fun s : ℝ ↦ (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3) from
      funext hlhs_curve]
  exact h2'.unique h1

/-- Lie-bracket formulation `[Ω, σ(B)] = D_B σ(B)[Ω, B]` for isotropic `σ` on `SymPosDef3`. -/
theorem isotropicOnPosDef_adCommutator_eq_fderiv {σ : Sym3 → Sym3}
    (hiso : IsIsotropicOnPosDef σ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (hdiff : DifferentiableAt ℝ σ B) (Ω : Skew3) :
    Matrix.adCommutator (Ω : Mat3) (σ B : Mat3) =
      (fderiv ℝ σ B (symPartSym3 (Matrix.adCommutator (Ω : Mat3) (B : Mat3))) : Mat3) := by
  simpa only [Matrix.adCommutator_apply] using
    isotropicOnPosDef_commutator_eq_fderiv hiso hB hdiff Ω

/-- Global `Sym3` commutator equivariance `Ω * σ(B) - σ(B) * Ω = D_B σ(B)[Ω * B - B * Ω]` for
globally isotropic `σ : Sym3 → Sym3`. -/
theorem isotropicSymFun_commutator_eq_fderiv {σ : Sym3 → Sym3}
    (hiso : IsIsotropicSymFun σ) {B : Sym3} (hdiff : DifferentiableAt ℝ σ B) (Ω : Skew3) :
    (Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3) =
      (fderiv ℝ σ B (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) : Mat3) := by
  let γ : ℝ → Sym3 := fun s ↦ conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) B
  have hγ0 : γ 0 = B := Subtype.ext <| by simp [γ]
  have hγ_deriv : HasDerivAt γ
      (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) (0 : ℝ) := by
    simpa only [Matrix.adCommutator_apply] using hasDerivAt_conjSym3_exp_skew_zero Ω B
  have hlhs_curve : ∀ s, (σ (γ s) : Mat3) =
      (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3) := fun s ↦ by
    rw [coe_conjSym3]
    exact (isIsotropicSymFun_iff σ).mp hiso
      ⟨NormedSpace.exp (s • (Ω : Mat3)), exp_smul_skew3_mem_orthogonalGroup Ω s⟩ B
  have hdiff' : HasFDerivAt σ (fderiv ℝ σ B) (γ 0) := hγ0.symm ▸ hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ (σ (γ s) : Mat3))
      (fderiv ℝ σ B (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) : Mat3)
      (0 : ℝ) :=
    hasDerivAt_sym3_iff.mp (hdiff'.comp_hasDerivAt (0 : ℝ) hγ_deriv)
  have hsymm_σ : (Matrix.adCommutator (Ω : Mat3) (σ B : Mat3)).IsSymm := by
    rw [Matrix.adCommutator_apply]
    simpa only [AddSubgroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub] using isSymm_mul_skew_sub_skew_mul (σ B) (-Ω)
  have h2 : HasDerivAt (fun s : ℝ ↦ (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3))
      ((Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3)) (0 : ℝ) := by
    have h := hasDerivAt_sym3_iff.mp (hasDerivAt_conjSym3_exp_skew_zero Ω (σ B))
    rwa [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm_σ,
      Matrix.adCommutator_apply] at h
  have h2' : HasDerivAt (fun s ↦ (σ (γ s) : Mat3))
      ((Ω : Mat3) * (σ B : Mat3) - (σ B : Mat3) * (Ω : Mat3)) (0 : ℝ) := by
    rwa [show (fun s ↦ (σ (γ s) : Mat3)) =
      fun s : ℝ ↦ (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) (σ B) : Mat3) from
      funext hlhs_curve]
  exact h2'.unique h1

/-- Global `Sym3` Lie-bracket formulation `[Ω, σ(B)] = D_B σ(B)[Ω, B]` for `IsIsotropicSymFun σ`. -/
theorem isotropicSymFun_adCommutator_eq_fderiv {σ : Sym3 → Sym3}
    (hiso : IsIsotropicSymFun σ) {B : Sym3} (hdiff : DifferentiableAt ℝ σ B) (Ω : Skew3) :
    Matrix.adCommutator (Ω : Mat3) (σ B : Mat3) =
      (fderiv ℝ σ B (symPartSym3 (Matrix.adCommutator (Ω : Mat3) (B : Mat3))) : Mat3) := by
  simpa only [Matrix.adCommutator_apply] using isotropicSymFun_commutator_eq_fderiv hiso hdiff Ω

/-- Product rule for an arbitrary corotational rate along differentiable matrix curves `M₁, M₂`. -/
theorem corotationalRate_mul (Ω : ℝ → Mat3) {M₁ M₂ : ℝ → Mat3} {t : ℝ}
    (hM₁ : DifferentiableAt ℝ M₁ t) (hM₂ : DifferentiableAt ℝ M₂ t) :
    corotationalRate Ω (fun s ↦ M₁ s * M₂ s) t =
      corotationalRate Ω M₁ t * M₂ t + M₁ t * corotationalRate Ω M₂ t := by
  have hd : deriv (fun s ↦ M₁ s * M₂ s) t = deriv M₁ t * M₂ t + M₁ t * deriv M₂ t :=
    (hM₁.hasDerivAt.mul hM₂.hasDerivAt : HasDerivAt (fun s ↦ M₁ s * M₂ s) _ t).deriv
  rw [corotationalRate_apply, corotationalRate_apply, corotationalRate_apply, hd,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add]
  simp only [Matrix.mul_assoc]; abel

/-- Product rule for corotational rates of differentiable symmetric tensor functions `σ₁, σ₂`
evaluated along a differentiable deformation curve `B : ℝ → Sym3`. -/
theorem corotationalRate_comp_sym3_mul (Ω : ℝ → Mat3) {σ₁ σ₂ : Sym3 → Sym3} {B : ℝ → Sym3} {t : ℝ}
    (hσ₁ : DifferentiableAt ℝ σ₁ (B t)) (hσ₂ : DifferentiableAt ℝ σ₂ (B t))
    (hB : DifferentiableAt ℝ B t) :
    corotationalRate Ω (fun s ↦ (σ₁ (B s) : Mat3) * (σ₂ (B s) : Mat3)) t =
      corotationalRate Ω (fun s ↦ (σ₁ (B s) : Mat3)) t * (σ₂ (B t) : Mat3) +
        (σ₁ (B t) : Mat3) * corotationalRate Ω (fun s ↦ (σ₂ (B s) : Mat3)) t :=
  corotationalRate_mul Ω (differentiableAt_sym3_iff.mp (hσ₁.comp t hB))
    (differentiableAt_sym3_iff.mp (hσ₂.comp t hB))

/-- Symmetry of the corotational rate of a `Sym3`-valued curve under a `Skew3`-valued spin. -/
theorem isSymm_corotationalRate_sym3 (Ω : ℝ → Skew3) (B : ℝ → Sym3) (t : ℝ) :
    (corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (B s : Mat3)) t).IsSymm := by
  rw [corotationalRate_apply, ← coe_deriv_sym3 B t, add_sub_assoc]
  exact (sym3_coe_isSymm (deriv B t)).add (isSymm_mul_skew_sub_skew_mul (B t) (Ω t))

/-- Corotational rate of a `Sym3` curve under a `Skew3` spin packaged in `Sym3`. -/
noncomputable def corotationalRateSym3 (Ω : ℝ → Skew3) (B : ℝ → Sym3) (t : ℝ) : Sym3 :=
  symPartSym3 (corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (B s : Mat3)) t)
theorem corotationalRateSym3_def (Ω : ℝ → Skew3) (B : ℝ → Sym3) : corotationalRateSym3 Ω B =
    fun t ↦ symPartSym3 (corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (B s : Mat3)) t) := by
  rfl
@[simp, grind =] theorem coe_corotationalRateSym3 (Ω : ℝ → Skew3) (B : ℝ → Sym3) (t : ℝ) :
    (corotationalRateSym3 Ω B t : Mat3) =
      corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (B s : Mat3)) t := by
  rw [corotationalRateSym3_def, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_corotationalRate_sym3 Ω B t)

/-- Matrix exponential on `Sym3`, landing in `Sym3`. -/
noncomputable def expSym3 (X : Sym3) : Sym3 :=
  ⟨NormedSpace.exp (X : Mat3), mem_selfAdjoint_mat3_iff.mpr (sym3_coe_isSymm X).exp⟩
theorem expSym3_def : expSym3 = fun X ↦
    ⟨NormedSpace.exp (X : Mat3), mem_selfAdjoint_mat3_iff.mpr (sym3_coe_isSymm X).exp⟩ := by rfl
@[simp, grind =] theorem coe_expSym3 (X : Sym3) :
    (expSym3 X : Mat3) = NormedSpace.exp (X : Mat3) := by rfl

/-- The matrix exponential on `Sym3` agrees with `primarySymFun Real.exp`. -/
theorem expSym3_eq_primarySymFun_exp : expSym3 = primarySymFun Real.exp := by
  funext X; apply Subtype.ext
  set hH := sym3_coe_isHermitian X
  let Q : Matrix.orthogonalGroup (Fin 3) ℝ := hH.eigenvectorUnitary
  let d : Fin 3 → ℝ := hH.eigenvalues
  have hXdiag : (X : Mat3) = (Q : Mat3) * Matrix.diagonal d * (Q : Mat3)ᵀ := by
    have hspec := hH.spectral_theorem
    simpa only [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hspec
  have hQ_unit : IsUnit (Q : Mat3) :=
    ⟨⟨(Q : Mat3), (Q : Mat3)ᵀ, mem_orthogonalGroup_fin3_iff.mp Q.2,
      mem_orthogonalGroup_fin3_iff'.mp Q.2⟩, rfl⟩
  have hQ_inv : (Q : Mat3)⁻¹ = (Q : Mat3)ᵀ :=
    Matrix.inv_eq_right_inv (mem_orthogonalGroup_fin3_iff.mp Q.2)
  have hXeq : X = conjSym3 (Q : Mat3)
      ⟨Matrix.diagonal d, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal d)⟩ :=
    Subtype.ext (by rw [coe_conjSym3]; exact hXdiag)
  rw [coe_expSym3, hXdiag, ← hQ_inv, Matrix.exp_conj (Q : Mat3) (Matrix.diagonal d) hQ_unit,
    Matrix.exp_diagonal, hQ_inv, hXeq, coe_primarySymFun_conj_diagonal Real.exp Q d]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  · simp [Matrix.diagonal, hij]

theorem expSym3_mem_symPosDef3 (X : Sym3) : expSym3 X ∈ SymPosDef3 :=
  (mem_symPosDef3_iff (expSym3 X)).mpr (sym3_coe_isHermitian X).posDef_exp

theorem differentiable_expSym3 : Differentiable ℝ expSym3 := by
  rw [expSym3_eq_primarySymFun_exp]
  intro X
  exact (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_univ convex_univ
    (Real.contDiff_exp.contDiffOn) (Set.subset_univ _)).differentiableAt

/-- Matrix logarithm on `Sym3` via the continuous functional calculus `primarySymFun Real.log`. -/
noncomputable def logSym3 (B : Sym3) : Sym3 := primarySymFun Real.log B
theorem logSym3_def : logSym3 = primarySymFun Real.log := by rfl
theorem logSym3_apply (B : Sym3) : logSym3 B = primarySymFun Real.log B := by rfl
@[simp, grind =] theorem coe_logSym3 (B : Sym3) : (logSym3 B : Mat3) = cfc Real.log (B : Mat3) :=
  coe_primarySymFun Real.log B

@[simp, grind =] theorem expSym3_logSym3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    expSym3 (logSym3 B) = B :=
  Subtype.ext <| by rw [coe_expSym3, coe_logSym3, ((mem_symPosDef3_iff B).mp hB).exp_cfc_log]

@[simp, grind =] theorem logSym3_expSym3 (X : Sym3) : logSym3 (expSym3 X) = X :=
  Subtype.ext <| by rw [coe_logSym3, coe_expSym3, (sym3_coe_isHermitian X).cfc_log_exp]

theorem differentiableAt_logSym3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    DifferentiableAt ℝ logSym3 B :=
  (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    ((Real.contDiffOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').of_le le_top)
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).differentiableAt

/-- Logarithmic stress representation `σ̂(X) = σ(exp X)` associated with `σ : Sym3 → Sym3`. -/
noncomputable def logStressRep (σ : Sym3 → Sym3) (X : Sym3) : Sym3 := σ (expSym3 X)
theorem logStressRep_def (σ : Sym3 → Sym3) : logStressRep σ = fun X ↦ σ (expSym3 X) := by rfl
@[simp, grind =] theorem logStressRep_apply (σ : Sym3 → Sym3) (X : Sym3) :
    logStressRep σ X = σ (expSym3 X) := by rfl

@[grind =] theorem logStressRep_logSym3 (σ : Sym3 → Sym3) {B : Sym3} (hB : B ∈ SymPosDef3) :
    logStressRep σ (logSym3 B) = σ B := by
  rw [logStressRep_apply, expSym3_logSym3 hB]

/-- Whenever `σ : Sym3 → Sym3` is isotropic on `SymPosDef3`, its logarithmic representation
`logStressRep σ` is globally isotropic on `Sym3`. -/
theorem isIsotropicSymFun_logStressRep {σ : Sym3 → Sym3} (hiso : IsIsotropicOnPosDef σ) :
    IsIsotropicSymFun (logStressRep σ) := by
  rw [isIsotropicSymFun_iff]
  intro Q X
  have hexp_conj : expSym3 (conjSym3 (Q : Mat3) X) = conjSym3 (Q : Mat3) (expSym3 X) :=
    Subtype.ext <| by
      rw [coe_conjSym3, expSym3_eq_primarySymFun_exp]
      exact (isIsotropicSymFun_iff (primarySymFun Real.exp)).mp
        (isIsotropicSymFun_primarySymFun Real.exp) Q X
  rw [logStressRep_apply, logStressRep_apply, hexp_conj]
  exact (isIsotropicOnPosDef_iff σ).mp hiso Q (expSym3 X) (expSym3_mem_symPosDef3 X)

/-- Universal chain rule for an arbitrary corotational rate of a globally isotropic differentiable
tensor function `τ : Sym3 → Sym3`. -/
theorem corotationalRate_isotropicSymFun_comp (Ω : ℝ → Skew3) {τ : Sym3 → Sym3} {X : ℝ → Sym3}
    {t : ℝ} (hiso : IsIsotropicSymFun τ) (hτ : DifferentiableAt ℝ τ (X t))
    (hX : DifferentiableAt ℝ X t) :
    corotationalRateSym3 Ω (fun s ↦ τ (X s)) t =
      fderiv ℝ τ (X t) (corotationalRateSym3 Ω X t) := by
  apply Subtype.ext
  have hdecomp : corotationalRateSym3 Ω X t = deriv X t + mkSym3_commutator_skew (X t) (Ω t) :=
    Subtype.ext <| by
      rw [coe_corotationalRateSym3, corotationalRate_apply, AddSubgroup.coe_add,
        coe_deriv_sym3 X t, coe_mkSym3_commutator_skew, add_sub_assoc]
  have hcomm : (fderiv ℝ τ (X t) (mkSym3_commutator_skew (X t) (Ω t)) : Mat3) =
      (τ (X t) : Mat3) * (Ω t : Mat3) - (Ω t : Mat3) * (τ (X t) : Mat3) := by
    have h := (isotropicSymFun_commutator_eq_fderiv hiso hτ (-Ω t)).symm
    have harg : symPartSym3 ((-Ω t : Skew3) * (X t : Mat3) - (X t : Mat3) * (-Ω t : Skew3)) =
        mkSym3_commutator_skew (X t) (Ω t) := Subtype.ext <| by
      rw [coe_symPartSym3, coe_mkSym3_commutator_skew, AddSubgroup.coe_neg, Matrix.neg_mul,
        Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
      exact Matrix.infinitesimalStrain_eq_self_of_isSymm
        (isSymm_mul_skew_sub_skew_mul (X t) (Ω t))
    rw [harg] at h
    simpa only [AddSubgroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add,
      neg_add_eq_sub] using h
  have hd : deriv (fun s ↦ τ (X s)) t = fderiv ℝ τ (X t) (deriv X t) :=
    (hτ.hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt : HasDerivAt (fun s ↦ τ (X s)) _ t).deriv
  rw [coe_corotationalRateSym3, corotationalRate_apply, ← coe_deriv_sym3 (fun s ↦ τ (X s)) t, hd,
    hdecomp, map_add, AddSubgroup.coe_add, hcomm, add_sub_assoc]

/-- Universal chain rule for an arbitrary corotational rate of a tensor function `σ : Sym3 → Sym3`
isotropic on `SymPosDef3` along `B : ℝ → Sym3` with `B t ∈ SymPosDef3`. -/
theorem corotationalRate_isotropicOnPosDef_comp (Ω : ℝ → Skew3) {σ : Sym3 → Sym3} {B : ℝ → Sym3}
    {t : ℝ} (hiso : IsIsotropicOnPosDef σ) (hB_pos : B t ∈ SymPosDef3)
    (hσ : DifferentiableAt ℝ σ (B t)) (hB : DifferentiableAt ℝ B t) :
    corotationalRateSym3 Ω (fun s ↦ σ (B s)) t =
      fderiv ℝ σ (B t) (corotationalRateSym3 Ω B t) := by
  apply Subtype.ext
  have hdecomp : corotationalRateSym3 Ω B t = deriv B t + mkSym3_commutator_skew (B t) (Ω t) :=
    Subtype.ext <| by
      rw [coe_corotationalRateSym3, corotationalRate_apply, AddSubgroup.coe_add,
        coe_deriv_sym3 B t, coe_mkSym3_commutator_skew, add_sub_assoc]
  have hcomm : (fderiv ℝ σ (B t) (mkSym3_commutator_skew (B t) (Ω t)) : Mat3) =
      (σ (B t) : Mat3) * (Ω t : Mat3) - (Ω t : Mat3) * (σ (B t) : Mat3) := by
    have h := (isotropicOnPosDef_commutator_eq_fderiv hiso hB_pos hσ (-Ω t)).symm
    have harg : symPartSym3 ((-Ω t : Skew3) * (B t : Mat3) - (B t : Mat3) * (-Ω t : Skew3)) =
        mkSym3_commutator_skew (B t) (Ω t) := Subtype.ext <| by
      rw [coe_symPartSym3, coe_mkSym3_commutator_skew, AddSubgroup.coe_neg, Matrix.neg_mul,
        Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
      exact Matrix.infinitesimalStrain_eq_self_of_isSymm
        (isSymm_mul_skew_sub_skew_mul (B t) (Ω t))
    rw [harg] at h
    simpa only [AddSubgroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add,
      neg_add_eq_sub] using h
  have hd : deriv (fun s ↦ σ (B s)) t = fderiv ℝ σ (B t) (deriv B t) :=
    (hσ.hasFDerivAt.comp_hasDerivAt t hB.hasDerivAt : HasDerivAt (fun s ↦ σ (B s)) _ t).deriv
  rw [coe_corotationalRateSym3, corotationalRate_apply, ← coe_deriv_sym3 (fun s ↦ σ (B s)) t, hd,
    hdecomp, map_add, AddSubgroup.coe_add, hcomm, add_sub_assoc]

/-- Combined logarithmic and Finger universal chain rule for corotational rates:
`D°/Dt [σ̂(log B)] = D_{log B} σ̂(log B)[D°/Dt [log B]] = D_B σ(B)[D°/Dt [B]]`. -/
theorem corotationalRate_logStressRep_chain_rule (Ω : ℝ → Skew3) {σ : Sym3 → Sym3} {B : ℝ → Sym3}
    {t : ℝ} (hiso : IsIsotropicOnPosDef σ) (hB_pos : B t ∈ SymPosDef3)
    (hσ : DifferentiableAt ℝ σ (B t)) (hB : DifferentiableAt ℝ B t) :
    corotationalRateSym3 Ω (fun s ↦ logStressRep σ (logSym3 (B s))) t =
        fderiv ℝ (logStressRep σ) (logSym3 (B t))
          (corotationalRateSym3 Ω (fun s ↦ logSym3 (B s)) t) ∧
      fderiv ℝ (logStressRep σ) (logSym3 (B t))
          (corotationalRateSym3 Ω (fun s ↦ logSym3 (B s)) t) =
        fderiv ℝ σ (B t) (corotationalRateSym3 Ω B t) := by
  have hσhat_diff : DifferentiableAt ℝ (logStressRep σ) (logSym3 (B t)) := by
    rw [logStressRep_def]
    exact DifferentiableAt.comp (logSym3 (B t)) (by rwa [expSym3_logSym3 hB_pos])
      (differentiable_expSym3 (logSym3 (B t)))
  have hlogB_diff : DifferentiableAt ℝ (fun s ↦ logSym3 (B s)) t :=
    (differentiableAt_logSym3 hB_pos).comp t hB
  have heq1 := corotationalRate_isotropicSymFun_comp Ω (isIsotropicSymFun_logStressRep hiso)
    hσhat_diff hlogB_diff
  have heq2 := corotationalRate_isotropicOnPosDef_comp Ω hiso hB_pos hσ hB
  have hev : (fun s ↦ (logStressRep σ (logSym3 (B s)) : Mat3)) =ᶠ[nhds t]
      fun s ↦ (σ (B s) : Mat3) :=
    (hB.continuousAt.eventually (isOpen_symPosDef3.mem_nhds hB_pos)).mono fun s hs ↦
      congrArg Subtype.val (logStressRep_logSym3 σ hs)
  have hderiv_eq : deriv (fun s ↦ (logStressRep σ (logSym3 (B s)) : Mat3)) t =
      deriv (fun s ↦ (σ (B s) : Mat3)) t := hev.deriv_eq
  have hrate_eq : corotationalRateSym3 Ω (fun s ↦ logStressRep σ (logSym3 (B s))) t =
      corotationalRateSym3 Ω (fun s ↦ σ (B s)) t := Subtype.ext <| by
    rw [coe_corotationalRateSym3, coe_corotationalRateSym3, corotationalRate_apply,
      corotationalRate_apply, hderiv_eq, logStressRep_logSym3 σ hB_pos]
  exact ⟨heq1, heq1.symm.trans (hrate_eq.trans heq2)⟩

/-- Product-and-chain expansion for two isotropic differentiable tensor functions `σ₁, σ₂` on
`SymPosDef3` under an arbitrary corotational rate. -/
theorem corotationalRate_isotropic_mul_eq_fderiv (Ω : ℝ → Skew3) {σ₁ σ₂ : Sym3 → Sym3}
    {B : ℝ → Sym3} {t : ℝ} (hiso₁ : IsIsotropicOnPosDef σ₁) (hiso₂ : IsIsotropicOnPosDef σ₂)
    (hB_pos : B t ∈ SymPosDef3) (hσ₁ : DifferentiableAt ℝ σ₁ (B t))
    (hσ₂ : DifferentiableAt ℝ σ₂ (B t)) (hB : DifferentiableAt ℝ B t) :
    corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (σ₁ (B s) : Mat3) * (σ₂ (B s) : Mat3)) t =
      (fderiv ℝ σ₁ (B t) (corotationalRateSym3 Ω B t) : Mat3) * (σ₂ (B t) : Mat3) +
        (σ₁ (B t) : Mat3) * (fderiv ℝ σ₂ (B t) (corotationalRateSym3 Ω B t) : Mat3) := by
  rw [corotationalRate_comp_sym3_mul (fun s ↦ (Ω s : Mat3)) hσ₁ hσ₂ hB,
    ← coe_corotationalRateSym3 Ω (fun s ↦ σ₁ (B s)) t,
    ← coe_corotationalRateSym3 Ω (fun s ↦ σ₂ (B s)) t,
    corotationalRate_isotropicOnPosDef_comp Ω hiso₁ hB_pos hσ₁ hB,
    corotationalRate_isotropicOnPosDef_comp Ω hiso₂ hB_pos hσ₂ hB]

/-- The non-corotational Truesdell rate does not satisfy the tensor product rule in general. -/
theorem exists_truesdellRate_mul_ne :
    ∃ (L σ₁ σ₂ : ℝ → Mat3) (t : ℝ), Differentiable ℝ L ∧ Differentiable ℝ σ₁ ∧
      Differentiable ℝ σ₂ ∧ (∀ s, (σ₁ s).IsSymm) ∧ (∀ s, (σ₂ s).IsSymm) ∧
      truesdellRate L (fun s ↦ σ₁ s * σ₂ s) t ≠
        truesdellRate L σ₁ t * σ₂ t + σ₁ t * truesdellRate L σ₂ t := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 0, differentiable_const _, differentiable_const _,
    differentiable_const _, fun _ ↦ Matrix.isSymm_one, fun _ ↦ Matrix.isSymm_one, ?_⟩
  have hd0 : deriv (fun _ : ℝ ↦ (1 : Mat3)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (1 : Mat3)).deriv
  have htr1 : (Matrix.infinitesimalStrain (1 : Mat3)).trace = 3 := by
    rw [Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one]
    norm_num [Matrix.trace, Fin.sum_univ_three]
  have hval : truesdellRate (fun _ ↦ 1) (fun _ ↦ (1 : Mat3)) 0 = 1 := by
    rw [truesdellRate_apply, hd0, Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one, htr1]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  intro h
  simp only [Matrix.mul_one, hval] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- The non-corotational Truesdell rate does not satisfy the isotropic tensor chain rule in
general. -/
theorem exists_truesdellRate_chain_ne :
    ∃ (L : ℝ → Mat3) (B : ℝ → Sym3) (σ : Sym3 → Sym3) (t : ℝ),
      IsIsotropicSymFun σ ∧ Differentiable ℝ σ ∧ Differentiable ℝ B ∧ B t ∈ SymPosDef3 ∧
      ∀ H : Sym3, truesdellRate L (fun s ↦ (σ (B s) : Mat3)) t ≠
        (fderiv ℝ σ (B t) H : Mat3) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ sym3One, fun _ ↦ sym3One, 0, ?_, differentiable_const _,
    differentiable_const _, sym3One_mem_symPosDef3, fun H h ↦ ?_⟩
  · rw [isIsotropicSymFun_iff]
    intro Q _
    rw [coe_sym3One, Matrix.mul_one, mem_orthogonalGroup_fin3_iff.mp Q.2]
  · rw [fderiv_const_apply, zero_apply, AddSubgroup.coe_zero] at h
    have hd0 : deriv (fun _ : ℝ ↦ (1 : Mat3)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (1 : Mat3)).deriv
    have htr1 : (Matrix.infinitesimalStrain (1 : Mat3)).trace = 3 := by
      rw [Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one]
      norm_num [Matrix.trace, Fin.sum_univ_three]
    have hval : truesdellRate (fun _ ↦ 1) (fun _ ↦ (1 : Mat3)) 0 = 1 := by
      rw [truesdellRate_apply, hd0, Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one, htr1]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    simp only [coe_sym3One, hval] at h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00

/-! ### Constant Tensors, Invariant Conservation, Norm Identity, and Perfect Elastic Fluid -/

/-- Every corotational rate annihilates constant spherical tensors `c • 1`. -/
theorem corotationalRate_const_smul_one (Ω : ℝ → Mat3) (c : ℝ) (t : ℝ) :
    corotationalRate Ω (fun _ ↦ c • (1 : Mat3)) t = 0 := by
  have hd0 : deriv (fun _ : ℝ ↦ c • (1 : Mat3)) t = 0 :=
    (hasDerivAt_const t (c • (1 : Mat3))).deriv
  rw [corotationalRate_apply, hd0, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, zero_add, sub_self]

/-- Evaluation of the non-corotational Truesdell rate on a constant spherical tensor `c • 1`:
`truesdellRate L (fun _ ↦ c • 1) t = c • (tr(D) • 1 - 2 • D)`. -/
theorem truesdellRate_const_smul_one (L : ℝ → Mat3) (c : ℝ) (t : ℝ) :
    truesdellRate L (fun _ ↦ c • (1 : Mat3)) t =
      c • ((Matrix.infinitesimalStrain (L t)).trace • (1 : Mat3) -
        (2 : ℝ) • Matrix.infinitesimalStrain (L t)) := by
  have hd0 : deriv (fun _ : ℝ ↦ c • (1 : Mat3)) t = 0 :=
    (hasDerivAt_const t (c • (1 : Mat3))).deriv
  have h2D : L t + (L t)ᵀ = (2 : ℝ) • Matrix.infinitesimalStrain (L t) := by
    rw [Matrix.infinitesimalStrain_def, smul_smul]; norm_num
  rw [truesdellRate_apply, hd0, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul, ← smul_add, h2D, smul_comm _ c, smul_sub, zero_sub, neg_add_eq_sub]

/-- Explicit witness that the Truesdell rate of `c • 1` is non-zero in general for `c ≠ 0`. -/
theorem exists_truesdellRate_const_smul_one_ne_zero :
    ∃ (L : ℝ → Mat3) (c : ℝ) (t : ℝ),
      c ≠ 0 ∧ truesdellRate L (fun _ ↦ c • (1 : Mat3)) t ≠ 0 := by
  refine ⟨fun _ ↦ 1, 1, 0, one_ne_zero, fun h ↦ ?_⟩
  rw [truesdellRate_const_smul_one, Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one]
    at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [Matrix.trace, Fin.sum_univ_three] at h00

/-- For any constant matrix `S : Mat3`, `corotationalRate Ω (fun _ ↦ S) t = [S, Ω t]`. -/
theorem corotationalRate_const (Ω : ℝ → Mat3) (S : Mat3) (t : ℝ) :
    corotationalRate Ω (fun _ ↦ S) t = Matrix.adCommutator S (Ω t) := by
  have hd0 : deriv (fun _ : ℝ ↦ S) t = 0 := (hasDerivAt_const t S).deriv
  rw [corotationalRate_apply, hd0, zero_add, Matrix.adCommutator_apply]

/-- When a differentiable symmetric stress curve `σ : ℝ → Sym3` has vanishing corotational rate
with respect to an orthogonal frame spin `Ω s = deriv Q s * (Q s)ᵀ`, `σ s` is orthogonally
conjugate to `σ 0` at all times `s`. -/
theorem eq_conjSym3_of_corotationalRate_frame_eq_zero {Q : ℝ → Mat3} {σ : ℝ → Sym3}
    (hQ : Differentiable ℝ Q) (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hσ : Differentiable ℝ σ)
    (hzero : ∀ s, corotationalRate (fun r ↦ deriv Q r * (Q r)ᵀ) (fun r ↦ (σ r : Mat3)) s = 0)
    (s : ℝ) :
    Q s * (Q 0)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ σ s = conjSym3 (Q s * (Q 0)ᵀ) (σ 0) := by
  have hrel_orth : Q s * (Q 0)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (Q s * (Q 0)ᵀ) * (Q 0 * (Q s)ᵀ)
        = Q s * (((Q 0)ᵀ * Q 0) * (Q s)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mem_orthogonalGroup_fin3_iff'.mp (hQ_orth 0), Matrix.one_mul,
            mem_orthogonalGroup_fin3_iff.mp (hQ_orth s)]
  refine ⟨hrel_orth, Subtype.ext ?_⟩
  let g : ℝ → Mat3 := fun r ↦ (Q r)ᵀ * (σ r : Mat3) * Q r
  have hg_diff : Differentiable ℝ g := fun r ↦
    ((((hasDerivAt_mat3_transpose (hQ r).hasDerivAt).mul
      (differentiableAt_sym3_iff.mp (hσ r)).hasDerivAt :
      HasDerivAt (fun u ↦ (Q u)ᵀ * (σ u : Mat3)) _ r).mul (hQ r).hasDerivAt) :
      HasDerivAt g _ r).differentiableAt
  have hg_deriv : ∀ r, deriv g r = 0 := fun r ↦ by
    have hbr := (backRotated_corotationalStep (hQ r).hasDerivAt
      (differentiableAt_sym3_iff.mp (hσ r)).hasDerivAt hQ_orth).1
    have hz := hzero r
    rw [corotationalRate_eq_corotationalStep] at hz
    have hbr0 : Q r * deriv g r * (Q r)ᵀ = 0 := hbr.trans hz
    have hQTQ : (Q r)ᵀ * Q r = 1 := mem_orthogonalGroup_fin3_iff'.mp (hQ_orth r)
    calc deriv g r
        = ((Q r)ᵀ * Q r) * deriv g r * ((Q r)ᵀ * Q r) := by
            rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
      _ = (Q r)ᵀ * ((Q r * deriv g r * (Q r)ᵀ) * Q r) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hbr0, Matrix.zero_mul, Matrix.mul_zero]
  have hconst : g s = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv s 0
  have hQQT : Q s * (Q s)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp (hQ_orth s)
  calc (σ s : Mat3)
      = (Q s * (Q s)ᵀ) * (σ s : Mat3) * (Q s * (Q s)ᵀ) := by
          rw [hQQT, Matrix.one_mul, Matrix.mul_one]
    _ = Q s * (g s * (Q s)ᵀ) := by dsimp only [g]; simp only [Matrix.mul_assoc]
    _ = (conjSym3 (Q s * (Q 0)ᵀ) (σ 0) : Mat3) := by
          rw [hconst, coe_conjSym3, Matrix.transpose_mul, Matrix.transpose_transpose]
          dsimp only [g]; simp only [Matrix.mul_assoc]

/-- Conservation of every isotropic scalar invariant `I : Sym3 → ℝ` along a stress curve `σ`
with vanishing frame corotational rate. -/
theorem isotropicScalar_const_of_corotationalRate_frame_eq_zero {Q : ℝ → Mat3} {σ : ℝ → Sym3}
    (hQ : Differentiable ℝ Q) (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hσ : Differentiable ℝ σ)
    (hzero : ∀ s, corotationalRate (fun r ↦ deriv Q r * (Q r)ᵀ) (fun r ↦ (σ r : Mat3)) s = 0)
    {I : Sym3 → ℝ} (hI : IsIsotropicScalar I) (s : ℝ) :
    I (σ s) = I (σ 0) := by
  obtain ⟨horth, hconj⟩ := eq_conjSym3_of_corotationalRate_frame_eq_zero hQ hQ_orth hσ hzero s
  rw [hconj]; exact (isIsotropicScalar_iff I).mp hI ⟨Q s * (Q 0)ᵀ, horth⟩ (σ 0)

/-- Vanishing time derivative `deriv (I ∘ σ) t = 0` of every isotropic scalar invariant along a
stress curve `σ` with vanishing frame corotational rate. -/
theorem deriv_isotropicScalar_eq_zero_of_corotationalRate_frame_eq_zero {Q : ℝ → Mat3}
    {σ : ℝ → Sym3} (hQ : Differentiable ℝ Q)
    (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hσ : Differentiable ℝ σ)
    (hzero : ∀ s, corotationalRate (fun r ↦ deriv Q r * (Q r)ᵀ) (fun r ↦ (σ r : Mat3)) s = 0)
    {I : Sym3 → ℝ} (hI : IsIsotropicScalar I) (t : ℝ) :
    deriv (fun s ↦ I (σ s)) t = 0 := by
  have hconst : (fun s ↦ I (σ s)) = fun _ ↦ I (σ 0) :=
    funext (isotropicScalar_const_of_corotationalRate_frame_eq_zero hQ hQ_orth hσ hzero hI)
  rw [hconst, deriv_const]

/-- Conservation of all sorted eigenvalues of `σ s` when its frame corotational rate vanishes. -/
theorem eigenvalues₀_const_of_corotationalRate_frame_eq_zero {Q : ℝ → Mat3} {σ : ℝ → Sym3}
    (hQ : Differentiable ℝ Q) (hQ_orth : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hσ : Differentiable ℝ σ)
    (hzero : ∀ s, corotationalRate (fun r ↦ deriv Q r * (Q r)ᵀ) (fun r ↦ (σ r : Mat3)) s = 0)
    (s : ℝ) :
    (sym3_coe_isHermitian (σ s)).eigenvalues₀ = (sym3_coe_isHermitian (σ 0)).eigenvalues₀ := by
  obtain ⟨horth, hconj⟩ := eq_conjSym3_of_corotationalRate_frame_eq_zero hQ hQ_orth hσ hzero s
  exact Matrix.eigenvalues₀_eq_of_unitary_conj (sym3_coe_isHermitian (σ s))
    (sym3_coe_isHermitian (σ 0)) horth (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, coe_conjSym3] using
        congrArg Subtype.val hconj)

/-- Infinitesimal rotational invariance of a differentiable isotropic scalar function
`I : Sym3 → ℝ`: `fderiv ℝ I B [B, Ω] = 0` for every `Ω : Skew3`. -/
theorem isotropicScalar_fderiv_commutator_eq_zero {I : Sym3 → ℝ} (hI : IsIsotropicScalar I)
    {B : Sym3} (hdiff : DifferentiableAt ℝ I B) (Ω : Skew3) :
    fderiv ℝ I B (mkSym3_commutator_skew B Ω) = 0 := by
  let γ : ℝ → Sym3 := fun s ↦ conjSym3 (NormedSpace.exp (s • ((-Ω : Skew3) : Mat3))) B
  have hγ0 : γ 0 = B := Subtype.ext <| by simp [γ]
  have harg : symPartSym3 (Matrix.adCommutator ((-Ω : Skew3) : Mat3) (B : Mat3)) =
      mkSym3_commutator_skew B Ω := Subtype.ext <| by
    rw [coe_symPartSym3, coe_mkSym3_commutator_skew, Matrix.adCommutator_apply, AddSubgroup.coe_neg,
      Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_mul_skew_sub_skew_mul B Ω)
  have hγ_deriv : HasDerivAt γ (mkSym3_commutator_skew B Ω) (0 : ℝ) :=
    harg ▸ hasDerivAt_conjSym3_exp_skew_zero (-Ω) B
  have hdiff' : HasFDerivAt I (fderiv ℝ I B) (γ 0) := hγ0.symm ▸ hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ I (γ s)) (fderiv ℝ I B (mkSym3_commutator_skew B Ω)) (0 : ℝ) :=
    hdiff'.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hconst : (fun s ↦ I (γ s)) = fun _ : ℝ ↦ I B := funext fun s ↦
    (isIsotropicScalar_iff I).mp hI ⟨NormedSpace.exp (s • ((-Ω : Skew3) : Mat3)),
      exp_smul_skew3_mem_orthogonalGroup (-Ω) s⟩ B
  have h2 : HasDerivAt (fun s ↦ I (γ s)) 0 (0 : ℝ) := by
    rw [hconst]; exact hasDerivAt_const (0 : ℝ) (I B)
  exact h1.unique h2

/-- Pointwise conservation at instant `t`: for any differentiable isotropic scalar `I : Sym3 → ℝ`
and any skew-symmetric spin curve `Ω : ℝ → Skew3`, `corotationalRate Ω σ t = 0` implies
`deriv (I ∘ σ) t = 0`. -/
theorem deriv_isotropicScalar_eq_zero_of_corotationalRate_eq_zero {Ω : ℝ → Skew3} {σ : ℝ → Sym3}
    {I : Sym3 → ℝ} {t : ℝ} (hI : IsIsotropicScalar I) (hI_diff : DifferentiableAt ℝ I (σ t))
    (hσ : DifferentiableAt ℝ σ t)
    (hzero : corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (σ s : Mat3)) t = 0) :
    deriv (fun s ↦ I (σ s)) t = 0 := by
  have hdσ : deriv σ t = -mkSym3_commutator_skew (σ t) (Ω t) := Subtype.ext <| by
    rw [coe_deriv_sym3 σ t, AddSubgroup.coe_neg, coe_mkSym3_commutator_skew]
    rw [corotationalRate_apply] at hzero
    exact eq_neg_of_add_eq_zero_left (by rw [← add_sub_assoc]; exact hzero)
  have hdcomp : deriv (fun s ↦ I (σ s)) t = fderiv ℝ I (σ t) (deriv σ t) :=
    (hI_diff.hasFDerivAt.comp_hasDerivAt t hσ.hasDerivAt : HasDerivAt (fun s ↦ I (σ s)) _ t).deriv
  rw [hdcomp, hdσ, map_neg, isotropicScalar_fderiv_commutator_eq_zero hI hI_diff (Ω t), neg_zero]

private lemma deriv_frobenius_norm_sq_mat3 {σ : ℝ → Mat3} {σ' : Mat3} {t : ℝ}
    (hσ : HasDerivAt σ σ' t) :
    deriv (fun s ↦ ‖σ s‖ ^ 2) t = 2 * ⟪σ', σ t⟫_ℝ := by
  have hfn : (fun s ↦ ‖σ s‖ ^ 2) = fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, σ s i j * σ s i j :=
    funext fun s ↦ by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hd_entry : ∀ i j : Fin 3, HasDerivAt (fun s ↦ σ s i j) (σ' i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hσ i) j
  have hd_prod : ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ σ s i j * σ s i j) (σ' i j * σ t i j + σ t i j * σ' i j) t :=
    fun i j ↦ (hd_entry i j).mul (hd_entry i j)
  have hd_sum : HasDerivAt (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, σ s i j * σ s i j)
      (∑ i : Fin 3, ∑ j : Fin 3, (σ' i j * σ t i j + σ t i j * σ' i j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hd_prod i j
  rw [hfn, hd_sum.deriv, Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared Frobenius norm derivative identity for `corotationalStep` with skew-symmetric spin `Ω`:
`2 * ⟪corotationalStep Ω (σ t) σ', σ t⟫_ℝ = deriv (fun s ↦ ‖σ s‖ ^ 2) t`. -/
theorem two_mul_inner_corotationalStep_eq_deriv_norm_sq {σ : ℝ → Mat3} {σ' : Mat3} {t : ℝ}
    (hσ : HasDerivAt σ σ' t) (Ω : Skew3) :
    2 * ⟪corotationalStep (Ω : Mat3) (σ t) σ', σ t⟫_ℝ = deriv (fun s ↦ ‖σ s‖ ^ 2) t := by
  have hstep : corotationalStep (Ω : Mat3) (σ t) σ' =
      σ' - Matrix.adCommutator (Ω : Mat3) (σ t) := by
    rw [corotationalStep_apply, Matrix.adCommutator_apply]; abel
  rw [hstep, inner_sub_left,
    Matrix.frobenius_inner_adCommutator_self_eq_zero_of_skew (skew3_coe_transpose Ω) (σ t),
    sub_zero, deriv_frobenius_norm_sq_mat3 hσ]

/-- Squared Frobenius norm derivative identity for an arbitrary corotational rate:
`2 * ⟪corotationalRate Ω σ t, σ t⟫_ℝ = deriv (fun s ↦ ‖σ s‖ ^ 2) t`. -/
theorem two_mul_inner_corotationalRate_eq_deriv_norm_sq {σ : ℝ → Mat3} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ t) (Ω : ℝ → Skew3) :
    2 * ⟪corotationalRate (fun s ↦ (Ω s : Mat3)) σ t, σ t⟫_ℝ = deriv (fun s ↦ ‖σ s‖ ^ 2) t := by
  rw [corotationalRate_eq_corotationalStep]
  exact two_mul_inner_corotationalStep_eq_deriv_norm_sq hσ.hasDerivAt (Ω t)

/-- Cauchy stress `σ(B) = h'(√(det B)) • 1` of a perfect elastic fluid. -/
noncomputable def perfectElasticFluidStress (h' : ℝ → ℝ) (B : Mat3) : Mat3 :=
  h' (Real.sqrt B.det) • (1 : Mat3)
theorem perfectElasticFluidStress_def (h' : ℝ → ℝ) :
    perfectElasticFluidStress h' = fun B ↦ h' (Real.sqrt B.det) • (1 : Mat3) := by rfl
@[simp, grind =] theorem perfectElasticFluidStress_apply (h' : ℝ → ℝ) (B : Mat3) :
    perfectElasticFluidStress h' B = h' (Real.sqrt B.det) • (1 : Mat3) := by rfl

/-- For any spherical stress curve `s ↦ α s • 1`, every corotational rate reduces to the plain
material derivative `deriv (fun s ↦ α s • 1) t`, independent of the spin `Ω`. -/
theorem corotationalRate_smul_one (Ω : ℝ → Mat3) (α : ℝ → ℝ) (t : ℝ) :
    corotationalRate Ω (fun s ↦ α s • (1 : Mat3)) t = deriv (fun s ↦ α s • (1 : Mat3)) t := by
  rw [corotationalRate_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    add_sub_cancel_right]

/-- Time derivative of `h'(√(det B))` along a differentiable invertible deformation `F`:
`d/dt [h'(√(det B))] = h'' * √(det B) * tr(D)`. -/
theorem hasDerivAt_perfectElasticFluid_pressure {F : ℝ → Mat3} {F' : Mat3} {h' : ℝ → ℝ}
    {h'' t : ℝ} (hF : HasDerivAt F F' t) (hdet : (F t).det ≠ 0)
    (hh' : HasDerivAt h' h'' (Real.sqrt (leftCauchyGreen (F t)).det)) :
    let B := leftCauchyGreen (F t)
    let D := Matrix.infinitesimalStrain (F' * (F t)⁻¹)
    HasDerivAt (fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det))
      (h'' * Real.sqrt B.det * D.trace) t := by
  intro B D
  have hBpos : B.PosDef := (posDef_leftCauchyGreen_iff (F t)).mpr hdet
  have hdet_pos : 0 < B.det := hBpos.det_pos
  have hB_deriv := (hasDerivAt_leftCauchyGreen hF hdet).1
  set L : Mat3 := F' * (F t)⁻¹
  have hlog_fderiv :=
    (Matrix.hasFDerivAt_log_det_of_posDef hBpos).differentiableAt.hasFDerivAt
  have hlog_deriv : HasDerivAt (fun s ↦ Real.log (leftCauchyGreen (F s)).det) (2 * D.trace) t := by
    have hd0 := hlog_fderiv.comp_hasDerivAt t hB_deriv
    have hd : HasDerivAt (fun s ↦ Real.log (leftCauchyGreen (F s)).det)
        (fderiv ℝ (fun M : Mat3 ↦ Real.log M.det) B (L * B + B * Lᵀ)) t := hd0
    have hval : fderiv ℝ (fun M : Mat3 ↦ Real.log M.det) B (L * B + B * Lᵀ) = 2 * D.trace := by
      rw [Matrix.fderiv_log_det_apply_of_posDef hBpos]
      have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      have hBinv' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      have ht1 : (B⁻¹ * (L * B)).trace = L.trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hBinv, Matrix.mul_one]
      have ht2 : (B⁻¹ * (B * Lᵀ)).trace = L.trace := by
        rw [← Matrix.mul_assoc, hBinv', Matrix.one_mul, Matrix.trace_transpose]
      have h2D : 2 * D.trace = L.trace + L.trace := by
        dsimp only [D]
        rw [Matrix.infinitesimalStrain_def, Matrix.trace_smul, Matrix.trace_add,
          Matrix.trace_transpose, smul_eq_mul]; ring
      rw [Matrix.mul_add, Matrix.trace_add, ht1, ht2, h2D]
    rwa [hval] at hd
  have hexp_sqrt : ∀ {x : ℝ}, 0 < x → Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x :=
    fun {x} hx ↦ by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]
  have hev_pos : ∀ᶠ s in nhds t, 0 < (leftCauchyGreen (F s)).det := by
    have hcont : ContinuousAt (fun s ↦ (leftCauchyGreen (F s)).det) t :=
      (Matrix.differentiable_det (n := Fin 3) (𝕜 := ℝ)).continuous.continuousAt.comp
        hB_deriv.continuousAt
    exact hcont.eventually (isOpen_Ioi.mem_nhds hdet_pos)
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (leftCauchyGreen (F s)).det)
      (Real.sqrt B.det * D.trace) t := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) (Real.log B.det) :=
      ((hasDerivAt_id (Real.log B.det)).const_mul (1 / 2 : ℝ)).congr_deriv (mul_one (1 / 2 : ℝ))
    have hexp_d0 := (Real.hasDerivAt_exp ((1 / 2 : ℝ) * Real.log B.det)).comp (Real.log B.det) hlin
    have hcomp0 := hexp_d0.comp t hlog_deriv
    have hcomp : HasDerivAt (fun s ↦ Real.exp ((1 / 2 : ℝ) * Real.log (leftCauchyGreen (F s)).det))
        ((Real.exp ((1 / 2 : ℝ) * Real.log B.det) * (1 / 2 : ℝ)) * (2 * D.trace)) t := hcomp0
    have hval : (Real.exp ((1 / 2 : ℝ) * Real.log B.det) * (1 / 2 : ℝ)) * (2 * D.trace) =
        Real.sqrt B.det * D.trace := by
      rw [hexp_sqrt hdet_pos]; ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq (hev_pos.mono fun s hs ↦ (hexp_sqrt hs).symm)
  have hfinal0 := hh'.comp t hsqrt_deriv
  have hfinal : HasDerivAt (fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det))
      (h'' * (Real.sqrt B.det * D.trace)) t := hfinal0
  rwa [← mul_assoc] at hfinal

/-- Every corotational rate of a perfect elastic fluid stress `h'(√(det B)) • 1` equals
`(h''(√(det B)) * √(det B) * tr(D)) • 1`, independent of the spin `Ω`. -/
theorem corotationalRate_perfectElasticFluidStress (Ω : ℝ → Mat3) {F : ℝ → Mat3} {h' : ℝ → ℝ}
    {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hh' : DifferentiableAt ℝ h' (Real.sqrt (leftCauchyGreen (F t)).det)) :
    corotationalRate Ω (fun s ↦ perfectElasticFluidStress h' (leftCauchyGreen (F s))) t =
      (deriv h' (Real.sqrt (leftCauchyGreen (F t)).det) * Real.sqrt (leftCauchyGreen (F t)).det *
        (eulerianStretching F t : Mat3).trace) • (1 : Mat3) := by
  have hp := hasDerivAt_perfectElasticFluid_pressure hF.hasDerivAt hdet hh'.hasDerivAt
  have hp1 : deriv (fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det) • (1 : Mat3)) t =
      (deriv h' (Real.sqrt (leftCauchyGreen (F t)).det) * Real.sqrt (leftCauchyGreen (F t)).det *
        (Matrix.infinitesimalStrain (deriv F t * (F t)⁻¹)).trace) • (1 : Mat3) :=
    (hp.smul_const (1 : Mat3) :
      HasDerivAt (fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det) • (1 : Mat3)) _ t).deriv
  rw [show (fun s ↦ perfectElasticFluidStress h' (leftCauchyGreen (F s))) =
      fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det) • (1 : Mat3) from rfl,
    corotationalRate_smul_one, hp1, eulerianStretching_apply, coe_symPartSym3,
    velocityGradient_apply]

/-- Evaluation of the non-corotational Truesdell rate on a perfect elastic fluid stress
`h'(√(det B)) • 1`. -/
theorem truesdellRate_perfectElasticFluidStress {F : ℝ → Mat3} {h' : ℝ → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hh' : DifferentiableAt ℝ h' (Real.sqrt (leftCauchyGreen (F t)).det)) :
    let B := leftCauchyGreen (F t)
    let D := (eulerianStretching F t : Mat3)
    truesdellRate (velocityGradient F)
        (fun s ↦ perfectElasticFluidStress h' (leftCauchyGreen (F s))) t =
      (deriv h' (Real.sqrt B.det) * Real.sqrt B.det * D.trace) • (1 : Mat3) +
        h' (Real.sqrt B.det) • (D.trace • (1 : Mat3) - (2 : ℝ) • D) := by
  intro B D
  have hp := hasDerivAt_perfectElasticFluid_pressure hF.hasDerivAt hdet hh'.hasDerivAt
  have hpd : deriv (fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det)) t =
      deriv h' (Real.sqrt B.det) * Real.sqrt B.det *
        (Matrix.infinitesimalStrain (deriv F t * (F t)⁻¹)).trace := hp.deriv
  have hfun : (fun s ↦ perfectElasticFluidStress h' (leftCauchyGreen (F s))) =
      fun s ↦ h' (Real.sqrt (leftCauchyGreen (F s)).det) • ((1 : ℝ) • (1 : Mat3)) := by
    funext s; simp [perfectElasticFluidStress_apply]
  have hD1 : Matrix.infinitesimalStrain (deriv F t * (F t)⁻¹) = D := by
    dsimp only [D]; rw [eulerianStretching_apply, coe_symPartSym3, velocityGradient_apply]
  have hD2 : Matrix.infinitesimalStrain (velocityGradient F t) = D := by
    dsimp only [D]; rw [eulerianStretching_apply, coe_symPartSym3]
  rw [hfun, truesdellRate_smul hp.differentiableAt (differentiableAt_const _),
    truesdellRate_const_smul_one, one_smul, one_smul, hpd, hD1, hD2, add_comm]

/-- Counterexample to the literal `(\sqrt{\det B})^{-1/2}` exponent printed on lines 742–743
of `pos_cor_1_2509.tex` (`\eqref{eqperfcomp01}`), evaluated at `F(s) = diag(4 + s, 1, 1)` (`t = 0`)
and `h'(x) = x` (`h'' = 1`), where `√(det B) = 4`, the true derivative equals `1`, and the
printed `-1/2` formulas equal `2`. -/
theorem errata_eqperfcomp01_exponent_disproof :
    let F : ℝ → Mat3 := fun s ↦ Matrix.diagonal ![4 + s, 1, 1]
    let F' : Mat3 := Matrix.diagonal ![1, 0, 0]
    let B : Mat3 := leftCauchyGreen (F 0)
    let L : Mat3 := F' * (F 0)⁻¹
    let rhs1 : ℝ := (1 : ℝ) * (1 / 2 : ℝ) * (Real.sqrt B.det) ^ (-(1 / 2 : ℝ)) *
      ⟪B.adjugateᵀ, L * B + B * Lᵀ⟫_ℝ
    let rhs2 : ℝ := (1 : ℝ) * (1 / 2 : ℝ) * (Real.sqrt B.det) ^ (-(1 / 2 : ℝ)) *
      B.det * ⟪B⁻¹, L * B + B * Lᵀ⟫_ℝ
    HasDerivAt F F' 0 ∧ (F 0).det ≠ 0 ∧ HasDerivAt id 1 (Real.sqrt B.det) ∧
      deriv (fun s ↦ id (Real.sqrt (leftCauchyGreen (F s)).det)) 0 = 1 ∧
      rhs1 = 2 ∧ rhs2 = 2 ∧
      deriv (fun s ↦ id (Real.sqrt (leftCauchyGreen (F s)).det)) 0 ≠ rhs1 ∧
      deriv (fun s ↦ id (Real.sqrt (leftCauchyGreen (F s)).det)) 0 ≠ rhs2 := by
  intro F F' B L rhs1 rhs2
  have hF0 : F 0 = Matrix.diagonal ![4, 1, 1] := by dsimp [F]; simp
  have hF' : HasDerivAt F F' 0 := by
    refine show HasDerivAt (fun s i j ↦ F s i j) (fun i j ↦ F' i j) 0 from
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [F, F'] <;>
      first
      | (rw [Matrix.diagonal_apply_eq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add 4)
      | (rw [Matrix.diagonal_apply_eq]; exact hasDerivAt_const 0 _)
      | (rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hasDerivAt_const 0 _)
  have hF0_det : (F 0).det = 4 := by
    rw [hF0, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hdet_ne : (F 0).det ≠ 0 := by rw [hF0_det]; norm_num
  have hB : B = Matrix.diagonal ![16, 1, 1] := by
    dsimp [B]
    rw [leftCauchyGreen_apply, hF0, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hB_det : B.det = 16 := by rw [hB, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hsqrtB : Real.sqrt B.det = 4 := by
    rw [hB_det, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow : (Real.sqrt B.det) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [hsqrtB, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hF0_inv : (F 0)⁻¹ = Matrix.diagonal ![1 / 4, 1, 1] := Matrix.inv_eq_right_inv <| by
    rw [hF0, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hL : L = Matrix.diagonal ![1 / 4, 0, 0] := by
    dsimp [L, F']; rw [hF0_inv, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hp := hasDerivAt_perfectElasticFluid_pressure hF' hdet_ne
    (hasDerivAt_id (Real.sqrt B.det))
  have hlhs : deriv (fun s ↦ id (Real.sqrt (leftCauchyGreen (F s)).det)) 0 = 1 := by
    rw [hp.deriv, one_mul, hsqrtB]
    have hD : Matrix.infinitesimalStrain L = Matrix.diagonal ![1 / 4, 0, 0] := by
      rw [hL, Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_diagonal _)]
    change (4 : ℝ) * (Matrix.infinitesimalStrain L).trace = 1
    rw [hD, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hBinv : B⁻¹ = Matrix.diagonal ![1 / 16, 1, 1] := Matrix.inv_eq_right_inv <| by
    rw [hB, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hBadj : B.adjugateᵀ = B.det • B⁻¹ := by
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hB_det]; norm_num)
    have hBadj' : B.adjugate = B.det • B⁻¹ := calc
      B.adjugate = (B⁻¹ * B) * B.adjugate := by rw [Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
      _ = B⁻¹ * (B * B.adjugate) := Matrix.mul_assoc _ _ _
      _ = B⁻¹ * (B.det • (1 : Mat3)) := by rw [Matrix.mul_adjugate]
      _ = B.det • B⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hBadj', Matrix.transpose_smul, hBinv, Matrix.diagonal_transpose]
  have hLB : L * B + B * Lᵀ = Matrix.diagonal ![8, 0, 0] := by
    rw [hL, hB, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hinner : ⟪B⁻¹, L * B + B * Lᵀ⟫_ℝ = 1 / 2 := by
    rw [frobenius_inner_mat3_eq_trace_mul_transpose, hBinv, hLB, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  have hrhs2 : rhs2 = 2 := by dsimp [rhs2]; rw [hrpow, hB_det, hinner]; norm_num
  have hrhs1 : rhs1 = 2 := by
    dsimp [rhs1]; rw [hBadj, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
    simpa [rhs2, mul_assoc] using hrhs2
  exact ⟨hF', hdet_ne, hasDerivAt_id _, hlhs, hrhs1, hrhs2, by linarith, by linarith⟩

end Papers.arxiv_2409_19707
