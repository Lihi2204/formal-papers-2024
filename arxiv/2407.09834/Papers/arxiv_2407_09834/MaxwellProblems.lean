module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding
public import Papers.arxiv_2407_09834.MaxwellSpaces

import PaperLib.Analysis.LipschitzMaxwellRegularity.MaxwellGraph
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Variational Formulations, Well-Posedness, and Coercivity for Time-Harmonic Maxwell Problems

Formalizes the Dirichlet, Neumann, and Robin sesquilinear forms and right-hand functionals,
Hadamard and Fredholm well-posedness, complex Lax--Milgram stability, coercivity under
simultaneous ellipticity with sharp constants, non-vacuity on the Euclidean unit ball with
active non-Hermitian/non-normal parameters, and the lossless sharpness counterexample. All results
are proved in Lean with standard axioms.

## Source correspondence

Corresponds to Sections 4.2--4.4 of `4_problems.tex`:
* Section 4.2: `tensorMulL2CLM`, `tensorL2Form`, `neumannForm`, `dirichletForm`, `robinForm`,
  `dirichletRHS`, `neumannRHS`, `robinRHS`, `dirichletProblem_iff_lifted`,
  `neumannTracePairing_contDiff`.
* Section 4.3: `IsHadamardWellPosed`, `IsFredholmWellPosed`, `isFredholmWellPosed_properties`,
  `hadamardWellPosed_of_isFredholmWellPosed_of_injective`, `isFredholmWellPosed_of_garding`,
  `isFredholmWellPosed_of_rotated_garding`, `IsSesqCoerciveDir`, `IsFormCoercive`,
  `hadamardWellPosed_of_isSesqCoerciveDir`.
* Section 4.4: `isSesqCoerciveDir_neumannForm`, `isSesqCoerciveDir_dirichletForm`,
  `isSesqCoerciveDir_robinForm`, `isHadamardWellPosed_dirichletForm`,
  `isHadamardWellPosed_neumannForm`, `isHadamardWellPosed_robinForm`.
* Active witnesses & sharpness: `nontrivial_h0CurlSpace_unitBall`,
  `nontrivial_hplusCurlSpace_unitBall`, `unitBall_lossy_nonNormal_wellPosed`,
  `exists_nonzero_dirichlet_solution_unitBall`,
  `not_isFormCoercive_dirichletForm_lossless_unitBall`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section VariationalFormsAndRHS

/-- Pointwise multiplication by an $L^\infty$ tensor field as a bounded linear operator on $L^2$. -/
def tensorMulL2CLM {μ : Measure Euclid3} {d : ℕ} {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (hΞ : MemTensorLInfOn μ Ξ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.toLp _
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_toVecC_mulVec_of_memTensorLInfOn hΞ (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.toLp _)
            ((memLp_toVecC_mulVec_of_memTensorLInfOn hΞ v).1.toLp _),
          (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.coeFn_toLp,
          (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ v).1.coeFn_toLp, Lp.coeFn_add u v]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        change toVecC (Ξ x *ᵥ ((u + v) x).ofLp) = _
        rw [h5, Pi.add_apply]; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext1
        filter_upwards [(memLp_toVecC_mulVec_of_memTensorLInfOn hΞ (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.toLp _),
          (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.coeFn_toLp, Lp.coeFn_smul c u]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        change toVecC (Ξ x *ᵥ ((c • u) x).ofLp) = _
        rw [h4, Pi.smul_apply]; simp [Matrix.mulVec_smul] }
    (tensorLInfNormOn μ Ξ) fun u ↦ by
      change ‖(memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.toLp _‖ ≤ tensorLInfNormOn μ Ξ * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def,
        ← ENNReal.toReal_ofReal (tensorLInfNormOn_nonneg μ Ξ), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
        (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).2

/-- Definitional unfolding of `tensorMulL2CLM hΞ u` as an $L^2$ representative. -/
lemma tensorMulL2CLM_apply {μ : Measure Euclid3} {d : ℕ} {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (hΞ : MemTensorLInfOn μ Ξ) (u : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    tensorMulL2CLM hΞ u = (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.toLp _ := rfl

/-- Almost-everywhere pointwise action of `tensorMulL2CLM hΞ`. -/
lemma tensorMulL2CLM_ae_apply {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ)
    (u : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ∀ᵐ x ∂μ, (tensorMulL2CLM hΞ u) x = toVecC (Ξ x *ᵥ (u x).ofLp) :=
  (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1.coeFn_toLp

/-- Continuous sesquilinear form $(u, v) \mapsto \int \langle v, \Xi u \rangle\,d\mu$. -/
def tensorL2Form {μ : Measure Euclid3} {d : ℕ} {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (hΞ : MemTensorLInfOn μ Ξ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 μ →L⋆[ℂ] ℂ :=
  ((_root_.innerSL ℂ).flip).comp (tensorMulL2CLM hΞ)

@[simp, grind =] lemma tensorL2Form_apply {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ)
    (u v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    tensorL2Form hΞ u v = ∫ x, ⟪v x, toVecC (Ξ x *ᵥ (u x).ofLp)⟫_ℂ ∂μ := by
  change ⟪v, tensorMulL2CLM hΞ u⟫_ℂ = _
  exact L2.inner_toLp v (memLp_toVecC_mulVec_of_memTensorLInfOn hΞ u).1

/-- Sesquilinear form $a_{\mathrm{N}}$ of the Neumann Maxwell problem. -/
def neumannForm (Ω : Set Euclid3) (ω : ℝ) (ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹)) :
    HCurlSpace Ω →L[ℂ] HCurlSpace Ω →L⋆[ℂ] ℂ :=
  (tensorL2Form hμinv).bilinearComp (hcurlCurlCLM Ω) (hcurlCurlCLM Ω) -
    ((ω ^ 2 : ℝ) : ℂ) • (tensorL2Form hε).bilinearComp (hcurlValCLM Ω) (hcurlValCLM Ω)

/-- Sesquilinear form $a_{\mathrm{D}}$ of the Dirichlet Maxwell problem. -/
def dirichletForm {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) (ω : ℝ)
    (ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹)) :
    H0CurlSpace hbdd →L[ℂ] H0CurlSpace hbdd →L⋆[ℂ] ℂ :=
  (neumannForm Ω ω ε μ hε hμinv).bilinearComp (h0CurlToHCurl hbdd) (h0CurlToHCurl hbdd)

/-- Sesquilinear form $a_{\mathrm{R}}$ of the Robin Maxwell problem. -/
def robinForm {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) (ω : ℝ)
    (ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ) (α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (hα : MemTensorLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α) :
    HPlusCurlSpace hbdd hGG →L[ℂ] HPlusCurlSpace hbdd hGG →L⋆[ℂ] ℂ :=
  (neumannForm Ω ω ε μ hε hμinv).bilinearComp (hplusCurlToHCurl hbdd hGG)
      (hplusCurlToHCurl hbdd hGG) -
    (tensorL2Form hα).bilinearComp (boundaryTangentCoordsCLM hbdd hGG)
      (boundaryTangentCoordsCLM hbdd hGG)

@[simp, grind =] lemma neumannForm_apply {Ω : Set Euclid3} {ω : ℝ}
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (u v : HCurlSpace Ω) :
    neumannForm Ω ω ε μ hε hμinv u v =
      (∫ x in Ω, ⟪hcurlCurl v x, toVecC ((μ x)⁻¹ *ᵥ (hcurlCurl u x).ofLp)⟫_ℂ) -
        ((ω ^ 2 : ℝ) : ℂ) *
          (∫ x in Ω, ⟪hcurlVal v x, toVecC (ε x *ᵥ (hcurlVal u x).ofLp)⟫_ℂ) := by
  simp [neumannForm]

@[simp, grind =] lemma dirichletForm_apply {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ω : ℝ} {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (u v : H0CurlSpace hbdd) :
    dirichletForm hbdd ω ε μ hε hμinv u v =
      neumannForm Ω ω ε μ hε hμinv (h0CurlToHCurl hbdd u) (h0CurlToHCurl hbdd v) := rfl

@[simp, grind =] lemma robinForm_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) {ω : ℝ}
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ} {α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (hα : MemTensorLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α)
    (u v : HPlusCurlSpace hbdd hGG) :
    robinForm hbdd hGG ω ε μ α hε hμinv hα u v =
      neumannForm Ω ω ε μ hε hμinv (hplusCurlToHCurl hbdd hGG u) (hplusCurlToHCurl hbdd hGG v) -
        ∫ x in frontier Ω,
          ⟪boundaryTangentCoordsCLM hbdd hGG v x,
            toVecC (α x *ᵥ (boundaryTangentCoordsCLM hbdd hGG u x).ofLp)⟫_ℂ
          ∂G.boundaryMeasure := by simp [robinForm]

/-- Conjugate-linear Dirichlet right-hand functional. -/
def dirichletRHS {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) (ω : ℝ)
    (ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (f : Lp Vec3C 2 (volume.restrict Ω)) (e_lift : HCurlSpace Ω) :
    H0CurlSpace hbdd →L⋆[ℂ] ℂ :=
  ((_root_.innerSL ℂ).flip f).comp ((hcurlValCLM Ω).comp (h0CurlToHCurl hbdd)) -
    (neumannForm Ω ω ε μ hε hμinv e_lift).comp (h0CurlToHCurl hbdd)

@[simp, grind =] lemma dirichletRHS_apply {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) (ω : ℝ)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (f : Lp Vec3C 2 (volume.restrict Ω)) (e_lift : HCurlSpace Ω) (v : H0CurlSpace hbdd) :
    dirichletRHS hbdd ω ε μ hε hμinv f e_lift v =
      ⟪h0Val v, f⟫_ℂ +
        ((ω ^ 2 : ℝ) : ℂ) *
          (∫ x in Ω, ⟪h0Val v x, toVecC (ε x *ᵥ (hcurlVal e_lift x).ofLp)⟫_ℂ) -
        ∫ x in Ω, ⟪h0Curl v x, toVecC ((μ x)⁻¹ *ᵥ (hcurlCurl e_lift x).ofLp)⟫_ℂ := by
  change ⟪h0Val v, f⟫_ℂ - neumannForm Ω ω ε μ hε hμinv e_lift (h0CurlToHCurl hbdd v) = _
  rw [neumannForm_apply]
  change ⟪h0Val v, f⟫_ℂ -
      ((∫ x in Ω, ⟪h0Curl v x, toVecC ((μ x)⁻¹ *ᵥ (hcurlCurl e_lift x).ofLp)⟫_ℂ) -
        ((ω ^ 2 : ℝ) : ℂ) *
          (∫ x in Ω, ⟪h0Val v x, toVecC (ε x *ᵥ (hcurlVal e_lift x).ofLp)⟫_ℂ)) = _
  ring

/-- Equivalence between the lifted homogeneous Dirichlet variational problem for `e₀` and the
variational equation for the full field `e₀ + e_lift`. -/
theorem dirichletProblem_iff_lifted {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) (ω : ℝ)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (f : Lp Vec3C 2 (volume.restrict Ω)) (e_lift : HCurlSpace Ω) (e₀ v : H0CurlSpace hbdd) :
    dirichletForm hbdd ω ε μ hε hμinv e₀ v = dirichletRHS hbdd ω ε μ hε hμinv f e_lift v ↔
      neumannForm Ω ω ε μ hε hμinv (h0CurlToHCurl hbdd e₀ + e_lift) (h0CurlToHCurl hbdd v) =
        ⟪h0Val v, f⟫_ℂ := by
  change neumannForm Ω ω ε μ hε hμinv (h0CurlToHCurl hbdd e₀) (h0CurlToHCurl hbdd v) =
      ⟪h0Val v, f⟫_ℂ - neumannForm Ω ω ε μ hε hμinv e_lift (h0CurlToHCurl hbdd v) ↔
    neumannForm Ω ω ε μ hε hμinv (h0CurlToHCurl hbdd e₀ + e_lift) (h0CurlToHCurl hbdd v) =
      ⟪h0Val v, f⟫_ℂ
  rw [map_add, add_apply]; exact eq_sub_iff_add_eq

/-- Boundary duality pairing $(u_N, \nabla \times v)_\Omega - (\nabla \times u_N, v)_\Omega$. -/
def neumannTracePairing (Ω : Set Euclid3) (u_N : HCurlSpace Ω) : HCurlSpace Ω →L⋆[ℂ] ℂ :=
  ((_root_.innerSL ℂ).flip (hcurlVal u_N)).comp (hcurlCurlCLM Ω) -
    ((_root_.innerSL ℂ).flip (hcurlCurl u_N)).comp (hcurlValCLM Ω)
@[simp, grind =] lemma neumannTracePairing_apply (Ω : Set Euclid3) (u_N v : HCurlSpace Ω) :
    neumannTracePairing Ω u_N v =
      ⟪hcurlCurl v, hcurlVal u_N⟫_ℂ - ⟪hcurlVal v, hcurlCurl u_N⟫_ℂ := by
  simp [neumannTracePairing]

/-- Conjugate-linear Neumann right-hand functional. -/
def neumannRHS (Ω : Set Euclid3) (f : Lp Vec3C 2 (volume.restrict Ω))
    (u_N : HCurlSpace Ω) : HCurlSpace Ω →L⋆[ℂ] ℂ :=
  ((_root_.innerSL ℂ).flip f).comp (hcurlValCLM Ω) + neumannTracePairing Ω u_N
@[simp, grind =] lemma neumannRHS_apply (Ω : Set Euclid3) (f : Lp Vec3C 2 (volume.restrict Ω))
    (u_N v : HCurlSpace Ω) :
    neumannRHS Ω f u_N v =
      ⟪hcurlVal v, f⟫_ℂ + (⟪hcurlCurl v, hcurlVal u_N⟫_ℂ - ⟪hcurlVal v, hcurlCurl u_N⟫_ℂ) := by
  simp [neumannRHS]

/-- Classical boundary trace consistency of `neumannTracePairing` on smooth fields. -/
theorem neumannTracePairing_contDiff {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    {u_fn v_fn : Euclid3 → Vec3C}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u_fn)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v_fn) (u_N v : HCurlSpace Ω)
    (hu0 : (hcurlVal u_N : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] u_fn)
    (hu1 : (hcurlCurl u_N : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] classicalCurlVec3C u_fn)
    (hv0 : (hcurlVal v : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] v_fn)
    (hv1 : (hcurlCurl v : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] classicalCurlVec3C v_fn) :
    neumannTracePairing Ω u_N v =
      ∫ x in frontier Ω,
        ⟪crossVec3C (realToVec3C (G.outwardNormal x))
            (crossVec3C (v_fn x) (realToVec3C (G.outwardNormal x))),
          crossVec3C (u_fn x) (realToVec3C (G.outwardNormal x))⟫_ℂ ∂G.boundaryMeasure := by
  have htr := hasTangentialTraceOn_of_contDiff hΩ hbdd hGG hu
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hi1 : ∫ x in Ω, ⟪u_fn x, classicalCurlVec3C v_fn x⟫_ℂ = ⟪hcurlVal u_N, hcurlCurl v⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hu0.symm.and hv1.symm).mono fun _ ⟨hux, hvx⟩ ↦ by
      dsimp only; rw [hux, hvx])
  have hi2 : ∫ x in Ω, ⟪classicalCurlVec3C u_fn x, v_fn x⟫_ℂ = ⟪hcurlCurl u_N, hcurlVal v⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hu1.symm.and hv0.symm).mono fun _ ⟨hux, hvx⟩ ↦ by
      dsimp only; rw [hux, hvx])
  have hid := congrArg (starRingEnd ℂ) (htr.2.2.2.2 v_fn hv)
  rw [hi1, hi2, map_sub, inner_conj_symm, inner_conj_symm, ← neumannTracePairing_apply] at hid
  rw [hid]
  have hstar_int :
      starRingEnd ℂ (∫ x in frontier Ω,
          ⟪crossVec3C (u_fn x) (realToVec3C (G.outwardNormal x)), v_fn x⟫_ℂ ∂G.boundaryMeasure) =
        ∫ x in frontier Ω,
          ⟪v_fn x, crossVec3C (u_fn x) (realToVec3C (G.outwardNormal x))⟫_ℂ ∂G.boundaryMeasure := by
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ inner_conj_symm _ _)
  rw [hstar_int]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
  have horth : ⟪realToVec3C (G.outwardNormal x),
      crossVec3C (u_fn x) (realToVec3C (G.outwardNormal x))⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, realToVec3C_apply, crossVec3C_apply_zero,
      crossVec3C_apply_one, crossVec3C_apply_two, RCLike.inner_apply, Complex.conj_ofReal]; ring
  rw [cross_cross_eq_sub_inner_smul (hgg.2.2.2.2.2.2.1 x hx) (v_fn x), inner_sub_left,
    inner_smul_left, horth, mul_zero, sub_zero]

/-- Conjugate-linear Robin right-hand functional. -/
def robinRHS {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (f : Lp Vec3C 2 (volume.restrict Ω))
    (g_R : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    HPlusCurlSpace hbdd hGG →L⋆[ℂ] ℂ :=
  ((_root_.innerSL ℂ).flip f).comp ((hcurlValCLM Ω).comp (hplusCurlToHCurl hbdd hGG)) -
    ((_root_.innerSL ℂ).flip g_R).comp (hplusTraceCLM hbdd hGG)
@[simp, grind =] lemma robinRHS_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (f : Lp Vec3C 2 (volume.restrict Ω))
    (g_R : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)))
    (v : HPlusCurlSpace hbdd hGG) :
    robinRHS hbdd hGG f g_R v = ⟪hplusVal v, f⟫_ℂ - ⟪hplusTrace v, g_R⟫_ℂ := rfl

end VariationalFormsAndRHS

section WellPosednessAndCoercivity

/-- Well-posedness in the Hadamard sense. -/
def IsHadamardWellPosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∀ ℓ : V →L⋆[ℂ] ℂ, ∃! u : V, ∀ v : V, a u v = ℓ v) ∧
    (∀ (ℓ : V →L⋆[ℂ] ℂ) (u : V), (∀ v : V, a u v = ℓ v) → ‖u‖ ≤ C * ‖ℓ‖)
@[simp, grind =] lemma isHadamardWellPosed_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ} :
    IsHadamardWellPosed a ↔
      ∃ C : ℝ, 0 < C ∧ (∀ ℓ : V →L⋆[ℂ] ℂ, ∃! u : V, ∀ v : V, a u v = ℓ v) ∧
        (∀ (ℓ : V →L⋆[ℂ] ℂ) (u : V), (∀ v : V, a u v = ℓ v) → ‖u‖ ≤ C * ‖ℓ‖) := Iff.rfl

/-- Well-posedness in the Fredholm sense: `rieszOpOfSesq a` is Fredholm of index zero. -/
def IsFredholmWellPosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (a : V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  (ContinuousLinearMap.rieszOpOfSesq a).IsFredholm ∧
    (ContinuousLinearMap.rieszOpOfSesq a).index = 0
@[simp, grind =] lemma isFredholmWellPosed_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ} :
    IsFredholmWellPosed a ↔
      (ContinuousLinearMap.rieszOpOfSesq a).IsFredholm ∧
        (ContinuousLinearMap.rieszOpOfSesq a).index = 0 := Iff.rfl

/-- Concrete Fredholm-alternative consequences of `IsFredholmWellPosed`. -/
theorem isFredholmWellPosed_properties {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsFredholmWellPosed a) :
    FiniteDimensional ℂ a.ker ∧
      (∀ ℓ : V →L⋆[ℂ] ℂ, (∃ u : V, ∀ v : V, a u v = ℓ v) ↔
        ∀ w : V, (∀ v : V, a v w = 0) → ℓ w = 0) ∧
      (∃ (m : ℕ) (w : Fin m → V), ∀ ℓ : V →L⋆[ℂ] ℂ,
        (∃ u : V, ∀ v : V, a u v = ℓ v) ↔ ∀ i : Fin m, ℓ (w i) = 0) ∧
      (∀ (ℓ : V →L⋆[ℂ] ℂ) (u₀ u : V), (∀ v : V, a u₀ v = ℓ v) →
        ((∀ v : V, a u v = ℓ v) ↔ u - u₀ ∈ a.ker)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (ℓ : V →L⋆[ℂ] ℂ) (u : V),
        (∀ v : V, a u v = ℓ v) → ‖a.kerᗮ.starProjection u‖ ≤ C * ‖ℓ‖) := by
  let T := ContinuousLinearMap.rieszOpOfSesq a
  have hT : T.IsFredholm := ha.1
  have hfin_ker : FiniteDimensional ℂ a.ker := by
    have := hT.finite_ker; rwa [← ContinuousLinearMap.ker_rieszOpOfSesq a]
  have hcompat : ∀ ℓ : V →L⋆[ℂ] ℂ, (∃ u : V, ∀ v : V, a u v = ℓ v) ↔
      ∀ w : V, (∀ v : V, a v w = 0) → ℓ w = 0 := fun ℓ ↦ by
    refine ⟨fun ⟨u, hu⟩ w hw ↦ (hu w).symm.trans (hw u), fun hℓ ↦ ?_⟩
    set R := LinearMap.range (T : V →ₗ[ℂ] V)
    have : CompleteSpace R := hT.isClosed_range.completeSpace_coe
    have hmem : ContinuousLinearMap.conjDualRep ℓ ∈ R := by
      rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro w hw; rw [ContinuousLinearMap.inner_conjDualRep]
      exact hℓ w fun v ↦ by
        rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]
        exact (Submodule.mem_orthogonal' R w).mp hw _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hmem; rw [ContinuousLinearMap.coe_coe] at hu
    exact ⟨u, fun v ↦ by
      rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply, hu,
        ContinuousLinearMap.inner_conjDualRep]⟩
  have hfin_coker : ∃ (m : ℕ) (w : Fin m → V), ∀ ℓ : V →L⋆[ℂ] ℂ,
      (∃ u : V, ∀ v : V, a u v = ℓ v) ↔ ∀ i : Fin m, ℓ (w i) = 0 := by
    have : FiniteDimensional ℂ (LinearMap.ker (ContinuousLinearMap.adjoint T : V →ₗ[ℂ] V)) :=
      hT.adjoint.finite_ker
    let b := Module.finBasis ℂ (LinearMap.ker (ContinuousLinearMap.adjoint T : V →ₗ[ℂ] V))
    let w : Fin _ → V := fun i ↦ (b i : V)
    have hw_ker : ∀ i, ∀ v : V, a v (w i) = 0 := fun i v ↦ by
      rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]
      have hbi : (ContinuousLinearMap.adjoint T : V →ₗ[ℂ] V) (b i : V) = 0 := (b i).2
      rw [ContinuousLinearMap.coe_coe] at hbi
      rw [← ContinuousLinearMap.adjoint_inner_left, hbi, inner_zero_left]
    refine ⟨_, w, fun ℓ ↦ ?_⟩; rw [hcompat ℓ]
    refine ⟨fun h i ↦ h (w i) (hw_ker i), fun hi u hu ↦ ?_⟩
    have hu_ker : u ∈ LinearMap.ker (ContinuousLinearMap.adjoint T : V →ₗ[ℂ] V) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact ext_inner_right ℂ fun v ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.inner_rieszOpOfSesq_apply,
          hu v, inner_zero_left]
    have hsum := congrArg Subtype.val (b.sum_repr ⟨u, hu_ker⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    change ∑ i, b.repr ⟨u, hu_ker⟩ i • w i = u at hsum
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smulₛₗ, hi i, smul_zero]
  have haffine : ∀ (ℓ : V →L⋆[ℂ] ℂ) (u₀ u : V), (∀ v : V, a u₀ v = ℓ v) →
      ((∀ v : V, a u v = ℓ v) ↔ u - u₀ ∈ a.ker) := fun ℓ u₀ u hu₀ ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff]
    refine ⟨fun hu v ↦ by rw [map_sub, sub_apply, hu v, hu₀ v, sub_self, zero_apply],
      fun hsub v ↦ by
        have hv := hsub v; rw [map_sub, sub_apply, zero_apply, sub_eq_zero] at hv
        exact hv.trans (hu₀ v)⟩
  have hstab : ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : V →L⋆[ℂ] ℂ) (u : V),
      (∀ v : V, a u v = ℓ v) → ‖a.kerᗮ.starProjection u‖ ≤ C * ‖ℓ‖ := by
    let e := T.orthogonalKerEquivRange hT.isClosed_range
    let C₀ : ℝ := ‖(e.symm : LinearMap.range (T : V →ₗ[ℂ] V) →L[ℂ]
      (LinearMap.ker (T : V →ₗ[ℂ] V))ᗮ)‖ + 1
    refine ⟨C₀, by positivity, fun ℓ u hu ↦ ?_⟩
    have hTu : T u = ContinuousLinearMap.conjDualRep ℓ := ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.inner_rieszOpOfSesq_apply,
        ContinuousLinearMap.inner_conjDualRep, hu v]
    let K := LinearMap.ker (T : V →ₗ[ℂ] V)
    have hker_eq : K = a.ker := ContinuousLinearMap.ker_rieszOpOfSesq a
    have hsub_K : u - Kᗮ.starProjection u ∈ K := by
      have := Kᗮ.sub_starProjection_mem_orthogonal u; rwa [K.orthogonal_orthogonal] at this
    have hTproj : T (Kᗮ.starProjection u) = T u := by
      have h0 : T (u - Kᗮ.starProjection u) = 0 := LinearMap.mem_ker.mp hsub_K
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    let p : Kᗮ := Kᗮ.orthogonalProjectionOnto u
    have hep : (e p : V) = T u := by
      change (T.orthogonalKerEquivRange hT.isClosed_range p : V) = T u
      rw [ContinuousLinearMap.orthogonalKerEquivRange_apply]; exact hTproj
    have hp_eq : p = e.symm ⟨T u, LinearMap.mem_range.mpr ⟨u, rfl⟩⟩ := by
      apply e.injective; ext1; rw [hep, e.apply_symm_apply]
    have hp_norm : ‖(p : V)‖ ≤ C₀ * ‖ℓ‖ := by
      calc ‖(p : V)‖ = ‖e.symm ⟨T u, LinearMap.mem_range.mpr ⟨u, rfl⟩⟩‖ := by rw [← hp_eq]; rfl
        _ ≤ ‖(e.symm : LinearMap.range (T : V →ₗ[ℂ] V) →L[ℂ] Kᗮ)‖ * ‖T u‖ :=
            (e.symm : LinearMap.range (T : V →ₗ[ℂ] V) →L[ℂ] Kᗮ).le_opNorm _
        _ = ‖(e.symm : LinearMap.range (T : V →ₗ[ℂ] V) →L[ℂ] Kᗮ)‖ * ‖ℓ‖ := by
            rw [hTu, ContinuousLinearMap.norm_conjDualRep]
        _ ≤ C₀ * ‖ℓ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ℓ)
    have hp_mem_a : (p : V) ∈ a.kerᗮ := fun x hx ↦ p.2 x (hker_eq.symm ▸ hx)
    have hsub_a : u - (p : V) ∈ a.ker := hker_eq ▸ hsub_K
    have hproj_eq : a.kerᗮ.starProjection u = (p : V) := by
      have hdiff_ker : a.kerᗮ.starProjection u - (p : V) ∈ a.kerᗮ :=
        Submodule.sub_mem _ (a.kerᗮ.orthogonalProjectionOnto u).2 hp_mem_a
      have hdiff_sub : a.kerᗮ.starProjection u - (p : V) ∈ a.ker := by
        have h1 : u - a.kerᗮ.starProjection u ∈ a.ker := by
          have := a.kerᗮ.sub_starProjection_mem_orthogonal u
          rwa [a.ker.orthogonal_orthogonal] at this
        have h2 : a.kerᗮ.starProjection u - (p : V) =
            (u - (p : V)) - (u - a.kerᗮ.starProjection u) := by abel
        rw [h2]; exact Submodule.sub_mem _ hsub_a h1
      have h0 := (Submodule.mem_orthogonal a.ker (a.kerᗮ.starProjection u - (p : V))).mp
        hdiff_ker _ hdiff_sub
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    rwa [hproj_eq]
  exact ⟨hfin_ker, hcompat, hfin_coker, haffine, hstab⟩

/-- **Fredholm-to-Hadamard well-posedness**. -/
theorem hadamardWellPosed_of_isFredholmWellPosed_of_injective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsFredholmWellPosed a) (hker : ∀ u : V, (∀ v : V, a u v = 0) → u = 0) :
    IsHadamardWellPosed a := by
  let T := ContinuousLinearMap.rieszOpOfSesq a
  have hker_bot : LinearMap.ker (T : V →ₗ[ℂ] V) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; refine hker u fun v ↦ ?_
    rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]
    have hu0 : T u = 0 := LinearMap.mem_ker.mp hu
    rw [hu0, inner_zero_right]
  have hbij := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
    (ha.1.isInvertible_of_index_eq_zero ha.2 (.inl hker_bot))
  let e : V ≃L[ℂ] V := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij.2.1) (LinearMap.range_eq_top.mpr hbij.2.2)
  let C : ℝ := ‖(e.symm : V →L[ℂ] V)‖ + 1
  refine ⟨C, by positivity, fun ℓ ↦ ?_, fun ℓ u hu ↦ ?_⟩
  · let u₀ := e.symm (ContinuousLinearMap.conjDualRep ℓ)
    have hu₀ : ∀ v : V, a u₀ v = ℓ v := fun v ↦ by
      rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]
      change ⟪v, e u₀⟫_ℂ = ℓ v
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.inner_conjDualRep]
    exact ⟨u₀, hu₀, fun y hy ↦ sub_eq_zero.mp <| hker _ fun v ↦ by
      rw [map_sub, sub_apply, hy v, hu₀ v, sub_self]⟩
  · have hu_eq : u = e.symm (ContinuousLinearMap.conjDualRep ℓ) := by
      apply e.injective; rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ext_inner_left ℂ fun v ↦ by
        change ⟪v, T u⟫_ℂ = _
        rw [ContinuousLinearMap.inner_rieszOpOfSesq_apply, ContinuousLinearMap.inner_conjDualRep,
          hu v]
    rw [hu_eq]
    calc ‖e.symm (ContinuousLinearMap.conjDualRep ℓ)‖
      _ ≤ ‖(e.symm : V →L[ℂ] V)‖ * ‖ContinuousLinearMap.conjDualRep ℓ‖ :=
          (e.symm : V →L[ℂ] V).le_opNorm _
      _ = ‖(e.symm : V →L[ℂ] V)‖ * ‖ℓ‖ := by rw [ContinuousLinearMap.norm_conjDualRep]
      _ ≤ C * ‖ℓ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ℓ)

/-- A bounded sesquilinear form satisfying a Gårding inequality with respect to a compact
operator `J` is well-posed in the Fredholm sense. -/
theorem isFredholmWellPosed_of_garding {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : V →L[ℂ] V →L⋆[ℂ] ℂ} {J : V →L[ℂ] H} {C₀ β : ℝ}
    (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ Complex.re (a w w) + β * ‖J w‖ ^ 2) :
    IsFredholmWellPosed a :=
  ⟨InnerProductSpace.isFredholm_rieszOpOfSesq_of_garding hJ hC₀ hA,
   InnerProductSpace.index_rieszOpOfSesq_eq_zero_of_garding hJ hC₀ hA⟩

/-- A bounded sesquilinear form satisfying a rotated Gårding inequality along angle `θ` with
respect to a compact operator `J` is well-posed in the Fredholm sense. -/
theorem isFredholmWellPosed_of_rotated_garding {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : V →L[ℂ] V →L⋆[ℂ] ℂ} {J : V →L[ℂ] H} {θ C₀ β : ℝ}
    (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤
      Complex.re (-Complex.exp (Complex.I * θ) * a w w) + β * ‖J w‖ ^ 2) :
    IsFredholmWellPosed a := by
  let z : ℂ := -Complex.exp (Complex.I * θ)
  have hz : z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have ha' : IsFredholmWellPosed (z • a) := isFredholmWellPosed_of_garding hJ hC₀ hA
  have hriesz : ContinuousLinearMap.rieszOpOfSesq (z • a) =
      z • ContinuousLinearMap.rieszOpOfSesq a := by
    ext u; refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.inner_rieszOpOfSesq_apply]
    change z * a u v = ⟪v, z • ContinuousLinearMap.rieszOpOfSesq a u⟫_ℂ
    rw [inner_smul_right, ContinuousLinearMap.inner_rieszOpOfSesq_apply]
  have hT_eq : ContinuousLinearMap.rieszOpOfSesq a =
      z⁻¹ • ContinuousLinearMap.rieszOpOfSesq (z • a) := by
    rw [hriesz, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [isFredholmWellPosed_iff, hT_eq]
  exact ⟨ha'.1.smul (inv_ne_zero hz),
    (ContinuousLinearMap.index_smul _ (inv_ne_zero hz)).trans ha'.2⟩

/-- Directional sesquilinear coercivity at angle `θ_coe` with constant `C_coe > 0`. -/
def IsSesqCoerciveDir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (θ_coe C_coe : ℝ) (a : V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  0 < C_coe ∧ ∀ u : V, C_coe * ‖u‖ ^ 2 ≤ Complex.re (-Complex.exp (Complex.I * θ_coe) * a u u)
@[simp, grind =] lemma isSesqCoerciveDir_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {θ_coe C_coe : ℝ} {a : V →L[ℂ] V →L⋆[ℂ] ℂ} :
    IsSesqCoerciveDir θ_coe C_coe a ↔
      0 < C_coe ∧
        ∀ u : V, C_coe * ‖u‖ ^ 2 ≤ Complex.re (-Complex.exp (Complex.I * θ_coe) * a u u) :=
  Iff.rfl
/-- Coercivity of a bounded sesquilinear form along some direction $\theta_{\mathrm{coe}}$. -/
def IsFormCoercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop := ∃ θ_coe C_coe : ℝ, IsSesqCoerciveDir θ_coe C_coe a
@[simp, grind =] lemma isFormCoercive_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ} :
    IsFormCoercive a ↔ ∃ θ_coe C_coe : ℝ, IsSesqCoerciveDir θ_coe C_coe a := Iff.rfl

/-- Every directionally coercive bounded sesquilinear form on a complex Hilbert space is
well-posed in the Fredholm sense. -/
theorem isFredholmWellPosed_of_isSesqCoerciveDir {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {θ_coe C_coe : ℝ} {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsSesqCoerciveDir θ_coe C_coe a) : IsFredholmWellPosed a :=
  isFredholmWellPosed_of_rotated_garding (J := (0 : V →L[ℂ] V)) (β := 0)
    isCompactOperator_zero ha.1 fun w ↦ by simpa using ha.2 w

/-- **Complex Lax--Milgram theorem** with explicit stability constant `C_coe⁻¹`. -/
theorem hadamardWellPosed_of_isSesqCoerciveDir {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {θ_coe C_coe : ℝ} {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsSesqCoerciveDir θ_coe C_coe a) : IsHadamardWellPosed a := by
  let z : ℂ := -Complex.exp (Complex.I * θ_coe)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_neg, mul_comm Complex.I (θ_coe : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hz : z ≠ 0 := by intro h; simp [h] at hz_norm
  have ha'_ker : ∀ u : V, (∀ v : V, (z • a) u v = 0) → u = 0 := fun u hu ↦ by
    have h0 := ha.2 u
    have hre0 : Complex.re (-Complex.exp (Complex.I * θ_coe) * a u u) = 0 := by
      simpa [z] using congrArg Complex.re (hu u)
    rw [hre0] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 ha.1)
      (sq_nonneg _)))
  refine ⟨C_coe⁻¹, inv_pos.mpr ha.1, fun ℓ ↦ ?_, fun ℓ u hu ↦ ?_⟩
  · obtain ⟨u, hu, huniq⟩ := InnerProductSpace.existsUnique_forall_apply_eq_of_garding_conjLinear
      (J := (0 : V →L[ℂ] V)) (β := 0) isCompactOperator_zero ha.1
      (fun w ↦ by simpa [z] using ha.2 w) ha'_ker (z • ℓ)
    exact ⟨u, fun v ↦ mul_left_cancel₀ hz (by simpa [z] using hu v),
      fun y hy ↦ huniq y fun v ↦ by change z * a y v = z * ℓ v; rw [hy v]⟩
  · by_cases hu0 : u = 0
    · rw [hu0, norm_zero]; exact mul_nonneg (inv_nonneg.mpr ha.1.le) (norm_nonneg ℓ)
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h1 : C_coe * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := calc
        C_coe * ‖u‖ ^ 2 ≤ Complex.re (z * a u u) := ha.2 u
        _ = Complex.re (z * ℓ u) := by rw [hu u]
        _ ≤ ‖z * ℓ u‖ := Complex.re_le_norm _
        _ = ‖ℓ u‖ := by rw [norm_mul, hz_norm, one_mul]
        _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
      have h2 : C_coe * ‖u‖ ≤ ‖ℓ‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ ha.1]; linarith

/-- Every coercive bounded sesquilinear form on a complex Hilbert space is well-posed in the
Hadamard sense. -/
theorem isHadamardWellPosed_of_isFormCoercive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsFormCoercive a) : IsHadamardWellPosed a :=
  let ⟨_, _, h⟩ := ha; hadamardWellPosed_of_isSesqCoerciveDir h

/-- Every bounded sesquilinear form that is well-posed in the Hadamard sense is also well-posed
in the Fredholm sense. -/
theorem isFredholmWellPosed_of_isHadamardWellPosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : V →L[ℂ] V →L⋆[ℂ] ℂ}
    (ha : IsHadamardWellPosed a) : IsFredholmWellPosed a := by
  let T := ContinuousLinearMap.rieszOpOfSesq a
  obtain ⟨_, _, hex, _⟩ := ha
  have hbij : Function.Bijective T := by
    refine ⟨fun u₁ u₂ heq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨u, _, huniq⟩ := hex ((_root_.innerSL ℂ).flip (T u₂))
      exact (huniq u₁ fun v ↦ by
          rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply, heq]; rfl).trans
        (huniq u₂ fun v ↦ by rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]; rfl).symm
    · obtain ⟨u, hu, _⟩ := hex ((_root_.innerSL ℂ).flip y)
      exact ⟨u, ext_inner_left ℂ fun v ↦ by
        rw [ContinuousLinearMap.inner_rieszOpOfSesq_apply, hu v]; rfl⟩
  have hker : FiniteDimensional ℂ (LinearMap.ker (T : V →ₗ[ℂ] V)) := by
    rw [LinearMap.ker_eq_bot.mpr hbij.1]; infer_instance
  have hcoker : FiniteDimensional ℂ (V ⧸ LinearMap.range (T : V →ₗ[ℂ] V)) := by
    rw [LinearMap.range_eq_top.mpr hbij.2]; infer_instance
  exact ⟨ContinuousLinearMap.IsFredholm.of_finite_ker_coker T hker hcoker,
    T.index_eq_zero_of_bijective hbij⟩

/-- Explicit directional coercivity of `neumannForm` along `θ` with sharp constant
$\min(\mu_- \|\mu\|_{L^\infty}^{-2}, \omega^2 \varepsilon_-)$ under explicit ellipticity
directions for $\varepsilon$ and $\mu$. -/
theorem isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith
    {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty) (ω : ℝ) (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμ : MemTensorLInf Ω μ)
    (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    {θ ε_minus μ_minus : ℝ}
    (hε_dir : IsEllipticityDirectionWith Ω ε θ ε_minus)
    (hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus) :
    IsSesqCoerciveDir θ (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus))
      (neumannForm Ω ω ε μ hε hμinv) := by
  have hvol : volume.restrict Ω ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]; exact (hopen.measure_pos volume hne).ne'
  have hμ_neg_inv : IsEllipticityDirectionWith Ω (fun x ↦ -(μ x)⁻¹) θ
      (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) := by
    simpa [sub_sub_cancel] using isEllipticityDirectionWithOn_neg_inv hvol (by norm_num) hμ hμ_dir
  refine ⟨lt_min hμ_neg_inv.1 (mul_pos (sq_pos_of_ne_zero hω) hε_dir.1), fun u ↦ ?_⟩
  let u₀ := hcurlVal u; let w₀ := hcurlCurl u
  have hint_neg : (∫ x in Ω, ⟪w₀ x, toVecC (-(μ x)⁻¹ *ᵥ (w₀ x).ofLp)⟫_ℂ) =
      -∫ x in Ω, ⟪w₀ x, toVecC ((μ x)⁻¹ *ᵥ (w₀ x).ofLp)⟫_ℂ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Matrix.neg_mulVec, toVecC_neg, inner_neg_right])
  have h1 := re_exp_mul_integral_inner_mulVec_ge (memTensorLInfOn_neg.mpr hμinv) hμ_neg_inv w₀
  simp only [Pi.neg_apply] at h1
  have h2 := re_exp_mul_integral_inner_mulVec_ge hε hε_dir u₀
  have h2_scaled : (ω ^ 2 * ε_minus) * ‖u₀‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) *
        (((ω ^ 2 : ℝ) : ℂ) * ∫ x in Ω, ⟪u₀ x, toVecC (ε x *ᵥ (u₀ x).ofLp)⟫_ℂ)) := by
    rw [show Complex.exp (Complex.I * θ) *
        (((ω ^ 2 : ℝ) : ℂ) * ∫ x in Ω, ⟪u₀ x, toVecC (ε x *ᵥ (u₀ x).ofLp)⟫_ℂ) =
        ((ω ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) *
          ∫ x in Ω, ⟪u₀ x, toVecC (ε x *ᵥ (u₀ x).ofLp)⟫_ℂ) by ring,
      Complex.re_ofReal_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg ω)
  have hform :
      Complex.re (-Complex.exp (Complex.I * θ) * neumannForm Ω ω ε μ hε hμinv u u) =
        Complex.re (Complex.exp (Complex.I * θ) *
          ∫ x in Ω, ⟪w₀ x, toVecC (-(μ x)⁻¹ *ᵥ (w₀ x).ofLp)⟫_ℂ) +
        Complex.re (Complex.exp (Complex.I * θ) *
          (((ω ^ 2 : ℝ) : ℂ) * ∫ x in Ω, ⟪u₀ x, toVecC (ε x *ᵥ (u₀ x).ofLp)⟫_ℂ)) := by
    rw [neumannForm_apply, mul_sub, hint_neg, ← Complex.add_re]; congr 1; ring
  rw [hform, hcurlSpace_norm_sq_eq u]
  have hmin1 := mul_le_mul_of_nonneg_right
    (min_le_right (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus)) (sq_nonneg ‖u₀‖)
  have hmin2 := mul_le_mul_of_nonneg_right
    (min_le_left (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus)) (sq_nonneg ‖w₀‖)
  linarith

/-- Directional coercivity of `neumannForm` at any shared ellipticity direction `θ` of
$\varepsilon$ and $-\mu^{-1}$, with explicit coercivity constant
`min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus)`. -/
theorem isSesqCoerciveDir_neumannForm {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    {ω : ℝ} (hω : ω ≠ 0) {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    {θ : ℝ} (hθ : θ ∈ thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹)) :
    ∃ ε_minus μ_minus : ℝ,
      IsEllipticityDirectionWith Ω ε θ ε_minus ∧
      IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus ∧
      IsSesqCoerciveDir θ (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus))
        (neumannForm Ω ω ε μ hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ)) := by
  have hvol : volume.restrict Ω ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]; exact (hopen.measure_pos volume hne).ne'
  obtain ⟨ε_minus, hε_dir⟩ := hθ.1.2
  obtain ⟨μ_minus, hμ_dir⟩ := (isEllipticityDirectionOn_neg_inv_iff hvol (by norm_num) hμ θ).mp
    hθ.2.2
  exact ⟨ε_minus, μ_minus, hε_dir, hμ_dir,
    isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith hopen hne ω hω hε.1 hμ.1
      (memTensorLInfOn_inv_of_isEllipticTensorOn hμ) hε_dir hμ_dir⟩

/-- Explicit directional coercivity of `dirichletForm` along `θ` with sharp constant
`min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus)` under explicit ellipticity
directions for $\varepsilon$ and $\mu$. -/
theorem isSesqCoerciveDir_dirichletForm_of_ellipticityDirectionWith
    {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (ω : ℝ) (hω : ω ≠ 0) {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμ : MemTensorLInf Ω μ)
    (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    {θ ε_minus μ_minus : ℝ}
    (hε_dir : IsEllipticityDirectionWith Ω ε θ ε_minus)
    (hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus) :
    IsSesqCoerciveDir θ (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus))
      (dirichletForm hbdd ω ε μ hε hμinv) :=
  let hn := isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith hopen hne ω hω hε hμ hμinv
    hε_dir hμ_dir
  ⟨hn.1, fun u ↦ by
    have h := hn.2 (h0CurlToHCurl hbdd u); rwa [norm_h0CurlToHCurl] at h⟩

/-- Directional coercivity of `dirichletForm` at any shared ellipticity direction `θ` of
$\varepsilon$ and $-\mu^{-1}$, with explicit coercivity constant
`min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus)`. -/
theorem isSesqCoerciveDir_dirichletForm {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    {θ : ℝ} (hθ : θ ∈ thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹)) :
    ∃ ε_minus μ_minus : ℝ,
      IsEllipticityDirectionWith Ω ε θ ε_minus ∧
      IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus ∧
      IsSesqCoerciveDir θ (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (ω ^ 2 * ε_minus))
        (dirichletForm hbdd ω ε μ hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ)) := by
  obtain ⟨ε_minus, μ_minus, hε_dir, hμ_dir, hn⟩ :=
    isSesqCoerciveDir_neumannForm hopen hne hω hε hμ hθ
  exact ⟨ε_minus, μ_minus, hε_dir, hμ_dir, ⟨hn.1, fun u ↦ by
    have h := hn.2 (h0CurlToHCurl hbdd u); rwa [norm_h0CurlToHCurl] at h⟩⟩

/-- Explicit directional coercivity of `robinForm` along `θ` with sharp constant
`min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (min (ω ^ 2 * ε_minus) α_minus)` under
explicit ellipticity directions for $\varepsilon$, $\mu$, and $\alpha$. -/
theorem isSesqCoerciveDir_robinForm_of_ellipticityDirectionWith
    {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω G) (ω : ℝ) (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ} {α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hε : MemTensorLInf Ω ε) (hμ : MemTensorLInf Ω μ)
    (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (hα : MemTensorLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α)
    {θ ε_minus μ_minus α_minus : ℝ}
    (hε_dir : IsEllipticityDirectionWith Ω ε θ ε_minus)
    (hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus)
    (hα_dir : IsEllipticityDirectionWithOn (G.boundaryMeasure.restrict (frontier Ω)) α θ α_minus) :
    IsSesqCoerciveDir θ
      (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (min (ω ^ 2 * ε_minus) α_minus))
      (robinForm hbdd hGG ω ε μ α hε hμinv hα) := by
  have hn := isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith hopen hne ω hω hε hμ hμinv
    hε_dir hμ_dir
  let c_μ : ℝ := μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)
  have hc_μ : 0 < c_μ := lt_of_lt_of_le hn.1 (min_le_left _ _)
  let m : ℝ := min c_μ (min (ω ^ 2 * ε_minus) α_minus)
  refine ⟨lt_min hc_μ (lt_min (mul_pos (sq_pos_of_ne_zero hω) hε_dir.1) hα_dir.1), fun u ↦ ?_⟩
  let u_H := hplusCurlToHCurl hbdd hGG u
  have hvol_bd := hn.2 u_H
  have hbd_coer : α_minus * ‖hplusTrace u‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) *
        ∫ x in frontier Ω,
          ⟪boundaryTangentCoordsCLM hbdd hGG u x,
            toVecC (α x *ᵥ (boundaryTangentCoordsCLM hbdd hGG u x).ofLp)⟫_ℂ
          ∂G.boundaryMeasure) := by
    rw [← norm_boundaryTangentCoordsCLM_apply hbdd hGG u]
    exact re_exp_mul_integral_inner_mulVec_ge hα hα_dir (boundaryTangentCoordsCLM hbdd hGG u)
  have hform :
      Complex.re (-Complex.exp (Complex.I * θ) * robinForm hbdd hGG ω ε μ α hε hμinv hα u u) =
        Complex.re (-Complex.exp (Complex.I * θ) * neumannForm Ω ω ε μ hε hμinv u_H u_H) +
        Complex.re (Complex.exp (Complex.I * θ) *
          ∫ x in frontier Ω,
            ⟪boundaryTangentCoordsCLM hbdd hGG u x,
              toVecC (α x *ᵥ (boundaryTangentCoordsCLM hbdd hGG u x).ofLp)⟫_ℂ
            ∂G.boundaryMeasure) := by
    rw [robinForm_apply, ← Complex.add_re]; congr 1; ring
  have hnorm_uH : ‖u_H‖ ^ 2 = ‖hplusVal u‖ ^ 2 + ‖hplusCurl u‖ ^ 2 := by
    rw [hcurlSpace_norm_sq_eq]; rfl
  rw [hnorm_uH] at hvol_bd
  have h1 := mul_le_mul_of_nonneg_right
    (le_min (min_le_left c_μ (min (ω ^ 2 * ε_minus) α_minus))
      ((min_le_right c_μ (min (ω ^ 2 * ε_minus) α_minus)).trans
        (min_le_left (ω ^ 2 * ε_minus) α_minus)))
    (add_nonneg (sq_nonneg ‖hplusVal u‖) (sq_nonneg ‖hplusCurl u‖))
  have h2 := mul_le_mul_of_nonneg_right
    ((min_le_right c_μ (min (ω ^ 2 * ε_minus) α_minus)).trans
      (min_le_right (ω ^ 2 * ε_minus) α_minus))
    (sq_nonneg ‖hplusTrace u‖)
  calc m * ‖u‖ ^ 2
    _ = m * (‖hplusVal u‖ ^ 2 + ‖hplusCurl u‖ ^ 2) + m * ‖hplusTrace u‖ ^ 2 := by
        rw [hplusCurlSpace_norm_sq_eq u]; ring
    _ ≤ min c_μ (ω ^ 2 * ε_minus) * (‖hplusVal u‖ ^ 2 + ‖hplusCurl u‖ ^ 2) +
          α_minus * ‖hplusTrace u‖ ^ 2 := add_le_add h1 h2
    _ ≤ Complex.re (-Complex.exp (Complex.I * θ) * neumannForm Ω ω ε μ hε hμinv u_H u_H) +
          Complex.re (Complex.exp (Complex.I * θ) *
            ∫ x in frontier Ω,
              ⟪boundaryTangentCoordsCLM hbdd hGG u x,
                toVecC (α x *ᵥ (boundaryTangentCoordsCLM hbdd hGG u x).ofLp)⟫_ℂ
              ∂G.boundaryMeasure) := add_le_add hvol_bd hbd_coer
    _ = Complex.re (-Complex.exp (Complex.I * θ) * robinForm hbdd hGG ω ε μ α hε hμinv hα u u) :=
        hform.symm

/-- Directional coercivity of `robinForm` at any common ellipticity direction `θ` of
$\varepsilon$, $-\mu^{-1}$, and $\alpha$, with explicit coercivity constant
`min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (min (ω ^ 2 * ε_minus) α_minus)`. -/
theorem isSesqCoerciveDir_robinForm {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω G) {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ} {α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    (hα : IsEllipticTensorOn (G.boundaryMeasure.restrict (frontier Ω)) α)
    {θ : ℝ}
    (hθ : θ ∈ thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∩
      thetaSetOn (G.boundaryMeasure.restrict (frontier Ω)) α) :
    ∃ ε_minus μ_minus α_minus : ℝ,
      IsEllipticityDirectionWith Ω ε θ ε_minus ∧
      IsEllipticityDirectionWith Ω μ (Real.pi - θ) μ_minus ∧
      IsEllipticityDirectionWithOn (G.boundaryMeasure.restrict (frontier Ω)) α θ α_minus ∧
      IsSesqCoerciveDir θ
        (min (μ_minus * (tensorLInfNorm Ω μ) ^ (-2 : ℤ)) (min (ω ^ 2 * ε_minus) α_minus))
        (robinForm hbdd hGG ω ε μ α hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ) hα.1) := by
  have hvol : volume.restrict Ω ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]; exact (hopen.measure_pos volume hne).ne'
  obtain ⟨ε_minus, hε_dir⟩ := hθ.1.1.2
  obtain ⟨μ_minus, hμ_dir⟩ := (isEllipticityDirectionOn_neg_inv_iff hvol (by norm_num) hμ θ).mp
    hθ.1.2.2
  obtain ⟨α_minus, hα_dir⟩ := hθ.2.2
  exact ⟨ε_minus, μ_minus, α_minus, hε_dir, hμ_dir, hα_dir,
    isSesqCoerciveDir_robinForm_of_ellipticityDirectionWith hopen hne hbdd hGG ω hω hε.1 hμ.1
      (memTensorLInfOn_inv_of_isEllipticTensorOn hμ) hα.1 hε_dir hμ_dir hα_dir⟩

/-- Hadamard well-posedness of `dirichletForm` on a bounded nonempty open domain when
$\varepsilon$ and $-\mu^{-1}$ are simultaneously elliptic and $\omega \neq 0$. -/
theorem isHadamardWellPosed_dirichletForm {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    (hsim : IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹)) :
    IsHadamardWellPosed
      (dirichletForm hbdd ω ε μ hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ)) :=
  let ⟨_, hθ⟩ := hsim.2.2
  let ⟨_, _, _, _, hcoer⟩ := isSesqCoerciveDir_dirichletForm hopen hne hbdd hω hε hμ hθ
  hadamardWellPosed_of_isSesqCoerciveDir hcoer

/-- Hadamard well-posedness of `neumannForm` on a nonempty open domain when $\varepsilon$ and
$-\mu^{-1}$ are simultaneously elliptic and $\omega \neq 0$. -/
theorem isHadamardWellPosed_neumannForm {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    {ω : ℝ} (hω : ω ≠ 0) {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    (hsim : IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹)) :
    IsHadamardWellPosed
      (neumannForm Ω ω ε μ hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ)) :=
  let ⟨_, hθ⟩ := hsim.2.2
  let ⟨_, _, _, _, hcoer⟩ := isSesqCoerciveDir_neumannForm hopen hne hω hε hμ hθ
  hadamardWellPosed_of_isSesqCoerciveDir hcoer

/-- Hadamard well-posedness of `robinForm` on a bounded nonempty open Gauss--Green domain when
$\varepsilon$, $-\mu^{-1}$, and the boundary impedance $\alpha$ share an ellipticity
direction and $\omega \neq 0$. -/
theorem isHadamardWellPosed_robinForm {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω G) {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ} {α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hε : IsEllipticTensor Ω ε) (hμ : IsEllipticTensor Ω μ)
    (hα : IsEllipticTensorOn (G.boundaryMeasure.restrict (frontier Ω)) α)
    (hθ : (thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∩
      thetaSetOn (G.boundaryMeasure.restrict (frontier Ω)) α).Nonempty) :
    IsHadamardWellPosed
      (robinForm hbdd hGG ω ε μ α hε.1 (memTensorLInfOn_inv_of_isEllipticTensorOn hμ) hα.1) :=
  let ⟨_, hθmem⟩ := hθ
  let ⟨_, _, _, _, _, _, hcoer⟩ :=
    isSesqCoerciveDir_robinForm hopen hne hbdd hGG hω hε hμ hα hθmem
  hadamardWellPosed_of_isSesqCoerciveDir hcoer

end WellPosednessAndCoercivity

section WitnessesAndSharpness

private lemma isDomainGeomI_unitBall : IsDomainGeomI (ball (0 : Euclid3) 1) :=
  isDomainGeomI_ball3 0 zero_lt_one

private lemma isDomainGeomC2_unitBall : IsDomainGeomC2 (ball (0 : Euclid3) 1) :=
  isDomainGeomC2_ball3 0 zero_lt_one

/-- Nontriviality of `H0CurlSpace` on the unit Euclidean ball $B(0, 1)$. -/
theorem nontrivial_h0CurlSpace_unitBall :
    Nontrivial (H0CurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1))) := by
  obtain ⟨u, w, hu_ne, _, hu_mem⟩ :=
    exists_not_ae_zero_memH0CurlOn isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨hu_lp, hw_lp, hu_eq⟩ := memH0CurlOn_iff.mp hu_mem
  let P : HCurlGraphAmbient (ball (0 : Euclid3) 1) := WithLp.toLp 2 ![hu_lp.toLp u, hw_lp.toLp w]
  have hP : P ∈ h0CurlSubmodule isBounded_ball := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    have hl : (∫ x in ball (0 : Euclid3) 1, ⟪(P 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in ball (0 : Euclid3) 1, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
      integral_congr_ae (hu_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hu_lp.toLp u) _, _⟫_ℂ = _; rw [hx])
    have hr : (∫ x in ball (0 : Euclid3) 1, ⟪(P 1) x, Φ x⟫_ℂ) =
        ∫ x in ball (0 : Euclid3) 1, ⟪w x, Φ x⟫_ℂ :=
      integral_congr_ae (hw_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hw_lp.toLp w) _, _⟫_ℂ = _; rw [hx])
    rw [hl, hr, hu_eq Φ hΦ]⟩
  refine ⟨0, ⟨P, hP⟩, fun h0 ↦ hu_ne ?_⟩
  have heq : hu_lp.toLp u = 0 := by
    simpa [P] using (congrArg (fun z : H0CurlSpace isBounded_ball ↦ h0Val z) h0).symm
  exact hu_lp.coeFn_toLp.symm.trans (heq ▸ Lp.coeFn_zero Vec3C 2 _)

/-- Nontriviality of `HCurlSpace` on the unit Euclidean ball $B(0, 1)$. -/
theorem nontrivial_hcurlSpace_unitBall : Nontrivial (HCurlSpace (ball (0 : Euclid3) 1)) :=
  nontrivial_hcurlGraphSubmodule isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩

/-- Nontriviality of `HPlusCurlSpace` on $B(0, 1)$, with simultaneously nonzero interior field
and nonzero tangential boundary trace. -/
theorem nontrivial_hplusCurlSpace_unitBall :
    ∃ u : HPlusCurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1))
      (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one),
      hplusVal u ≠ 0 ∧ hplusTrace u ≠ 0 := by
  let Ω := ball (0 : Euclid3) 1
  let D := ballGaussGreenBundle3 (0 : Euclid3) 1
  let σ := D.boundaryMeasure.restrict (frontier Ω)
  have hGG := isGaussGreenBoundaryDomain_ball3 (0 : Euclid3) zero_lt_one
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have : IsFiniteMeasure D.boundaryMeasure := hgg.2.2.2.1
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euclid3) zero_lt_one).ne' (measure_ball_lt_top.ne)
  let u0 : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
  let lam0 : Euclid3 → Vec3C := fun x ↦ crossVec3C (u0 x) (realToVec3C (D.outwardNormal x))
  have htr := hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball hGG
    (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u0)
  obtain ⟨hu0_lp, _, hwc0, _, htr_eq⟩ := hasTangentialTraceOn_iff.mp htr
  have hw0_eq : classicalCurlVec3C u0 = 0 := by
    ext x j; fin_cases j <;> simp [u0, partialDerivComplex_apply]
  have hlam0_aes : AEStronglyMeasurable lam0 σ := by
    have hnu := measurable_realToVec3C'.comp hgg.2.2.2.2.2.1
    let F : Vec3C → Vec3C := fun v ↦ WithLp.toLp 2 ![0, -v 2, v 1]
    have hFc : Continuous F := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
      (continuous_pi fun j ↦ by
        fin_cases j
        · exact continuous_const
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 2).neg
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 1)
    have hFeq : (fun x ↦ F (realToVec3C (D.outwardNormal x))) = lam0 := by
      ext x j; fin_cases j <;> simp [F, lam0, u0]
    exact hFeq ▸ (hFc.measurable.comp hnu).aestronglyMeasurable
  have hlam0_lp : MemLp lam0 2 σ := by
    refine MemLp.of_bound hlam0_aes 1 ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hν2 : (D.outwardNormal x 0) ^ 2 + (D.outwardNormal x 1) ^ 2 +
        (D.outwardNormal x 2) ^ 2 = 1 := by
      have hsq : ‖D.outwardNormal x‖ ^ 2 = 1 := by rw [hgg.2.2.2.2.2.2.1 x hx, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [lam0, u0, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
      realToVec3C_apply, PiLp.single_apply, Fin.isValue]
    norm_num [Complex.norm_real]; nlinarith [sq_nonneg (D.outwardNormal x 0)]
  let P_h : HCurlGraphAmbient Ω := WithLp.toLp 2 ![hu0_lp.toLp u0, 0]
  let P : HPlusCurlAmbient Ω D := WithLp.toLp 2 (P_h, hlam0_lp.toLp lam0)
  have hP_h : P_h ∈ hcurlGraphSubmodule Ω :=
    ⟨locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp _).locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp _).locallyIntegrable one_le_two),
      fun Φ hΦ ↦ by
        have h0 := hwc0.2.2 Φ hΦ; rw [hw0_eq] at h0
        have hl : (∫ x in Ω, ⟪(P_h 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
            ∫ x in Ω, ⟪u0 x, classicalCurlVec3C Φ x⟫_ℂ :=
          integral_congr_ae (hu0_lp.coeFn_toLp.mono fun _ hx ↦ by
            change ⟪(hu0_lp.toLp u0) _, _⟫_ℂ = _; rw [hx])
        have hr : (∫ x in Ω, ⟪(P_h 1) x, Φ x⟫_ℂ) = 0 :=
          integral_eq_zero_of_ae ((Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)).mono fun _ hx ↦ by
            change ⟪(0 : Lp Vec3C 2 (volume.restrict Ω)) _, _⟫_ℂ = 0
            rw [hx]; change ⟪(0 : Vec3C), _⟫_ℂ = 0; simp)
        rw [hl, hr, h0]; simp⟩
  have hP_mem : P ∈ hPlusCurlSubmodule (isBounded_ball : Bornology.IsBounded Ω) hGG := by
    refine ⟨hP_h, ⟨Lp.memLp _, Lp.memLp _, hP_h, (Lp.memLp _).integrable one_le_two,
      fun Φ hΦ ↦ ?_⟩, ?_⟩
    · have h0 : (∫ x in Ω, ⟪(P.fst 1) x, Φ x⟫_ℂ) = 0 :=
        integral_eq_zero_of_ae ((Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)).mono fun _ hx ↦ by
          change ⟪(0 : Lp Vec3C 2 (volume.restrict Ω)) _, _⟫_ℂ = 0
          rw [hx]; change ⟪(0 : Vec3C), _⟫_ℂ = 0; simp)
      have hl : (∫ x in Ω, ⟪(P.fst 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
          ∫ x in Ω, ⟪u0 x, classicalCurlVec3C Φ x⟫_ℂ :=
        integral_congr_ae (hu0_lp.coeFn_toLp.mono fun _ hx ↦ by
          change ⟪(hu0_lp.toLp u0) _, _⟫_ℂ = _; rw [hx])
      have hr : (∫ x in frontier Ω, ⟪P.snd x, Φ x⟫_ℂ ∂D.boundaryMeasure) =
          ∫ x in frontier Ω, ⟪lam0 x, Φ x⟫_ℂ ∂D.boundaryMeasure :=
        integral_congr_ae (hlam0_lp.coeFn_toLp.mono fun _ hx ↦ by
          change ⟪(hlam0_lp.toLp lam0) _, _⟫_ℂ = _; rw [hx])
      have hid := htr_eq Φ hΦ; rw [hw0_eq] at hid
      simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] at hid
      rw [hl, h0, hr, sub_zero]; exact hid
    · filter_upwards [hlam0_lp.coeFn_toLp] with x hx
      change ⟪realToVec3C (D.outwardNormal x), (hlam0_lp.toLp lam0) x⟫_ℂ = 0
      rw [hx]; simp only [lam0, PiLp.inner_apply, Fin.sum_univ_three, realToVec3C_apply,
        crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two, RCLike.inner_apply,
        Complex.conj_ofReal]; ring
  refine ⟨⟨P, hP_mem⟩, fun hu0 ↦ ?_, fun htr0 ↦ ?_⟩
  · have hu_ae : u0 =ᵐ[volume.restrict Ω] 0 := hu0_lp.coeFn_toLp.symm.trans
      ((by simpa [P, P_h] using hu0 : hu0_lp.toLp u0 = 0) ▸ Lp.coeFn_zero Vec3C 2 _)
    have hzero : ∫ x in Ω, (1 : ℂ) = 0 := by
      have := integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (fun v : Vec3C ↦ v 0) hx)
      simpa [u0] using this
    rw [setIntegral_const, Measure.real, Complex.real_smul, mul_one] at hzero
    exact (Complex.ofReal_eq_zero.mp hzero).not_gt hvol_pos
  · have hlam_ae : lam0 =ᵐ[σ] 0 := hlam0_lp.coeFn_toLp.symm.trans
      ((by simpa [P] using htr0 : hlam0_lp.toLp lam0 = 0) ▸ Lp.coeFn_zero Vec3C 2 σ)
    let Φ₀ : Euclid3 → Vec3C := fun x ↦ (x 2 : ℂ) • EuclideanSpace.single 1 1
    have hΦ₀_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ₀ :=
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).contDiff).smul
        contDiff_const
    have hcΦ₀ (x : Euclid3) : classicalCurlVec3C Φ₀ x = -EuclideanSpace.single 0 1 := by
      have hd2 : HasFDerivAt (⇑Complex.ofRealCLM ∘ (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
      have hfn : (fun y : Euclid3 ↦ (y 2 : ℂ)) = ⇑Complex.ofRealCLM ∘ EuclideanSpace.proj 2 := rfl
      have hp2 : (fderiv ℝ (fun y : Euclid3 ↦ (y 2 : ℂ)) x) (EuclideanSpace.single 2 1) = 1 := by
        rw [hfn, hd2.fderiv]; simp
      have hp0 : (fderiv ℝ (fun y : Euclid3 ↦ (y 2 : ℂ)) x) (EuclideanSpace.single 0 1) = 0 := by
        rw [hfn, hd2.fderiv]; simp
      have h0' : (fun y ↦ Φ₀ y 0) = 0 := by ext y; simp [Φ₀]
      have h1' : (fun y ↦ Φ₀ y 1) = fun y ↦ (y 2 : ℂ) := by ext y; simp [Φ₀]
      have h2' : (fun y ↦ Φ₀ y 2) = 0 := by ext y; simp [Φ₀]
      ext j; fin_cases j <;> dsimp <;> simp [h0', h1', h2', hp2, hp0]
    have hid := htr_eq Φ₀ hΦ₀_cd
    have hbd0 : ∫ x in frontier Ω, ⟪lam0 x, Φ₀ x⟫_ℂ ∂D.boundaryMeasure = 0 :=
      integral_eq_zero_of_ae (hlam_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; simp)
    have hlhs : (∫ x in Ω, ⟪u0 x, classicalCurlVec3C Φ₀ x⟫_ℂ) = -((volume Ω).toReal : ℂ) := by
      have h1 : (fun x : Euclid3 ↦ ⟪u0 x, classicalCurlVec3C Φ₀ x⟫_ℂ) = fun _ ↦ (-1 : ℂ) := by
        ext x; rw [hcΦ₀ x, inner_neg_right, inner_self_eq_norm_sq_to_K]; simp [u0, PiLp.norm_single]
      rw [h1, setIntegral_const, Measure.real, Complex.real_smul, mul_neg, mul_one]
    rw [hw0_eq, hlhs, hbd0] at hid
    simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero, neg_eq_zero] at hid
    exact (Complex.ofReal_eq_zero.mp hid).not_gt hvol_pos

/-- Constant lossy non-Hermitian isotropic tensor `(1 + I) • 1`. -/
def lossyIsoTensor : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun _ ↦ (1 + Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- `lossyIsoTensor 0` is not Hermitian. -/
lemma lossyIsoTensor_not_isHermitian : ¬ (lossyIsoTensor 0).IsHermitian := by
  intro h
  have h00 : (lossyIsoTensor 0)ᴴ 0 0 = lossyIsoTensor 0 0 0 := congrFun (congrFun h 0) 0
  simp only [lossyIsoTensor, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, star_add, star_one, Complex.star_def, Complex.conj_I] at h00
  exact absurd (congrArg Complex.im h00) (by norm_num)

/-- Constant non-Hermitian, non-normal $2 \times 2$ impedance tensor. -/
def nonNormalImpedance : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ Complex.I • upperTriangular2x2

/-- Definitional unfolding of `nonNormalImpedance`. -/
lemma nonNormalImpedance_def :
    nonNormalImpedance = fun _ ↦ Complex.I • upperTriangular2x2 := rfl

/-- Pointwise evaluation of `nonNormalImpedance`. -/
@[simp, grind =] lemma nonNormalImpedance_apply (x : Euclid3) :
    nonNormalImpedance x = Complex.I • upperTriangular2x2 := rfl

/-- `nonNormalImpedance 0` is not Hermitian. -/
lemma nonNormalImpedance_not_isHermitian : ¬ (nonNormalImpedance 0).IsHermitian := by
  intro h; have h10 := congrFun (congrFun h 1) 0
  simp at h10

/-- `nonNormalImpedance 0` is not normal. -/
lemma nonNormalImpedance_not_normal :
    nonNormalImpedance 0 * (nonNormalImpedance 0)ᴴ ≠
      (nonNormalImpedance 0)ᴴ * nonNormalImpedance 0 := by
  intro h; apply upperTriangular2x2_not_normal
  simpa [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul] using h

private lemma exp_I_neg_pi_div_two :
    Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma isEllipticityDirectionWith_lossyIsoTensor_of_exp {μ : Measure Euclid3} {θ : ℝ}
    (hexp : Complex.exp (Complex.I * (θ : ℂ)) = -Complex.I) :
    IsEllipticityDirectionWithOn μ lossyIsoTensor θ 1 := by
  refine ⟨zero_lt_one, ae_of_all _ fun _ z ↦ ?_⟩
  have hact : toVecC (lossyIsoTensor 0 *ᵥ z.ofLp) = (1 + Complex.I) • z := by
    apply WithLp.ofLp_injective
    simp only [lossyIsoTensor, ofLp_toVecC, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hmul : Complex.exp (Complex.I * (θ : ℂ)) *
      ⟪z, toVecC (lossyIsoTensor 0 *ᵥ z.ofLp)⟫_ℂ =
      ((‖z‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [hact, inner_smul_right, inner_self_eq_norm_sq_to_K, hexp]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
    calc (-Complex.I) * ((1 + Complex.I) * (‖z‖ : ℂ) ^ 2)
      _ = (-(Complex.I + Complex.I ^ 2)) * (‖z‖ : ℂ) ^ 2 := by ring
      _ = (1 - Complex.I) * (‖z‖ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = (‖z‖ : ℂ) ^ 2 * (1 - Complex.I) := by ring
  change 1 * ‖z‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * (θ : ℂ)) *
    ⟪z, toVecC (lossyIsoTensor 0 *ᵥ z.ofLp)⟫_ℂ)
  rw [hmul, Complex.re_ofReal_mul]; simp

/-- `lossyIsoTensor` satisfies the ellipticity condition at `-π / 2` with constant `1` for every
measure `μ`. -/
lemma isEllipticityDirectionWith_lossyIsoTensor (μ : Measure Euclid3) :
    IsEllipticityDirectionWithOn μ lossyIsoTensor (-Real.pi / 2) 1 :=
  isEllipticityDirectionWith_lossyIsoTensor_of_exp exp_I_neg_pi_div_two

/-- `lossyIsoTensor` satisfies the ellipticity condition at `π - (-π / 2)` with constant `1` for
every measure `μ`. -/
lemma isEllipticityDirectionWith_lossyIsoTensor_three_pi_div_two (μ : Measure Euclid3) :
    IsEllipticityDirectionWithOn μ lossyIsoTensor (Real.pi - -Real.pi / 2) 1 :=
  isEllipticityDirectionWith_lossyIsoTensor_of_exp <| by
    rw [show (Real.pi - -Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi by ring,
      Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
    exact exp_I_neg_pi_div_two

/-- `nonNormalImpedance` satisfies the ellipticity condition at `-π / 2` with constant `3 / 2`
for every measure `μ`. -/
lemma isEllipticityDirectionWith_nonNormalImpedance (μ : Measure Euclid3) :
    IsEllipticityDirectionWithOn μ nonNormalImpedance (-Real.pi / 2) (3 / 2) := by
  have hbase : IsEllipticityDirectionWithOn μ (fun _ ↦ upperTriangular2x2) 0 (3 / 2) := by
    refine ⟨by norm_num, ae_of_all _ fun _ z ↦ ?_⟩
    have hz_sq (a : ℂ) : (2 * a * star a).re = 2 * ‖a‖ ^ 2 := by
      have h : 2 * a * star a = ((2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, mul_comm a, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    have hre : Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
        ⟪z, toVecC (upperTriangular2x2 *ᵥ z.ofLp)⟫_ℂ) =
        2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) + (z 1 * star (z 0)).re := by
      rw [inner_toVecC, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, dotProduct,
        Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperTriangular2x2_apply,
        Pi.star_apply, Complex.add_re, add_mul, zero_mul, one_mul, zero_add]
      linarith [hz_sq (z.ofLp 0), hz_sq (z.ofLp 1)]
    have hcross : -(z 1 * star (z 0)).re ≤ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) / 2 := by
      have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm (z 1 * star (z 0)))
      have h2 : ‖z 1 * star (z 0)‖ = ‖z 0‖ * ‖z 1‖ := by rw [norm_mul, norm_star, mul_comm]
      exact h1.trans (h2.le.trans (by nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]))
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hre]; linarith
  have hsm := isEllipticityDirectionWithOn_smul (α := Complex.I) Complex.I_ne_zero hbase
  have hang : (0 : ℝ) - Complex.arg Complex.I = -Real.pi / 2 := by rw [Complex.arg_I]; ring
  have hnorm : ‖Complex.I‖ * (3 / 2 : ℝ) = 3 / 2 := by simp
  rwa [hang, hnorm] at hsm

/-- Active non-Hermitian & non-normal well-posedness witness on $B(0, 1)$. -/
theorem unitBall_lossy_nonNormal_wellPosed :
    let Ω := ball (0 : Euclid3) 1
    let G := ballGaussGreenBundle3 (0 : Euclid3) 1
    let hbdd : Bornology.IsBounded Ω := isBounded_ball
    let hGG := isGaussGreenBoundaryDomain_ball3 (0 : Euclid3) zero_lt_one
    let hε : MemTensorLInf Ω lossyIsoTensor := memTensorLInfOn_const _ _
    let hμinv : MemTensorLInf Ω (fun x ↦ (lossyIsoTensor x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((lossyIsoTensor 0)⁻¹)
    let hα : MemTensorLInfOn (G.boundaryMeasure.restrict (frontier Ω)) nonNormalImpedance :=
      memTensorLInfOn_const _ _
    ¬ (lossyIsoTensor 0).IsHermitian ∧ ¬ (nonNormalImpedance 0).IsHermitian ∧
      IsHadamardWellPosed (dirichletForm hbdd 1 lossyIsoTensor lossyIsoTensor hε hμinv) ∧
      IsHadamardWellPosed (neumannForm Ω 1 lossyIsoTensor lossyIsoTensor hε hμinv) ∧
      IsHadamardWellPosed (robinForm hbdd hGG 1 lossyIsoTensor lossyIsoTensor nonNormalImpedance
        hε hμinv hα) := by
  intro Ω G hbdd hGG hε hμinv hα
  have hμ : MemTensorLInf Ω lossyIsoTensor := hε
  have hε_dir := isEllipticityDirectionWith_lossyIsoTensor (volume.restrict Ω)
  have hμ_dir := isEllipticityDirectionWith_lossyIsoTensor_three_pi_div_two (volume.restrict Ω)
  have hα_dir := isEllipticityDirectionWith_nonNormalImpedance
    (G.boundaryMeasure.restrict (frontier Ω))
  have hne : Ω.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  exact ⟨lossyIsoTensor_not_isHermitian, nonNormalImpedance_not_isHermitian,
    hadamardWellPosed_of_isSesqCoerciveDir
      (isSesqCoerciveDir_dirichletForm_of_ellipticityDirectionWith isOpen_ball hne hbdd 1
        one_ne_zero hε hμ hμinv hε_dir hμ_dir),
    hadamardWellPosed_of_isSesqCoerciveDir
      (isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith isOpen_ball hne 1 one_ne_zero
        hε hμ hμinv hε_dir hμ_dir),
    hadamardWellPosed_of_isSesqCoerciveDir
      (isSesqCoerciveDir_robinForm_of_ellipticityDirectionWith isOpen_ball hne hbdd hGG 1
        one_ne_zero hε hμ hμinv hα hε_dir hμ_dir hα_dir)⟩

/-- Active nonzero Dirichlet solution witness on $B(0, 1)$ with `lossyIsoTensor`. -/
theorem exists_nonzero_dirichlet_solution_unitBall :
    let Ω := ball (0 : Euclid3) 1
    let hbdd : Bornology.IsBounded Ω := isBounded_ball
    let hε : MemTensorLInf Ω lossyIsoTensor := memTensorLInfOn_const _ _
    let hμinv : MemTensorLInf Ω (fun x ↦ (lossyIsoTensor x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((lossyIsoTensor 0)⁻¹)
    ∃ (f : Lp Vec3C 2 (volume.restrict Ω)) (e : H0CurlSpace hbdd),
      f ≠ 0 ∧ e ≠ 0 ∧ ∀ v : H0CurlSpace hbdd,
        dirichletForm hbdd 1 lossyIsoTensor lossyIsoTensor hε hμinv e v =
          dirichletRHS hbdd 1 lossyIsoTensor lossyIsoTensor hε hμinv f 0 v := by
  intro Ω hbdd hε hμinv
  obtain ⟨u, w, hu_ne, _, hu_mem⟩ :=
    exists_not_ae_zero_memH0CurlOn isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨hu_lp, hw_lp, hu_eq⟩ := memH0CurlOn_iff.mp hu_mem
  let P : HCurlGraphAmbient Ω := WithLp.toLp 2 ![hu_lp.toLp u, hw_lp.toLp w]
  have hP : P ∈ h0CurlSubmodule hbdd := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    have hl : (∫ x in Ω, ⟪(P 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
      integral_congr_ae (hu_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hu_lp.toLp u) _, _⟫_ℂ = _; rw [hx])
    have hr : (∫ x in Ω, ⟪(P 1) x, Φ x⟫_ℂ) = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ :=
      integral_congr_ae (hw_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hw_lp.toLp w) _, _⟫_ℂ = _; rw [hx])
    rw [hl, hr, hu_eq Φ hΦ]⟩
  let v₀ : H0CurlSpace hbdd := ⟨P, hP⟩
  have hv₀ : h0Val v₀ ≠ 0 := fun h0 ↦ hu_ne <|
    hu_lp.coeFn_toLp.symm.trans ((by simpa [v₀, P] using h0 : hu_lp.toLp u = 0) ▸
      Lp.coeFn_zero Vec3C 2 _)
  let f : Lp Vec3C 2 (volume.restrict Ω) := h0Val v₀
  let ℓ := dirichletRHS hbdd 1 lossyIsoTensor lossyIsoTensor hε hμinv f 0
  obtain ⟨_, _, hsol, _⟩ := (unitBall_lossy_nonNormal_wellPosed).2.2.1
  obtain ⟨e, he_sol, _⟩ := hsol ℓ
  refine ⟨f, e, hv₀, fun he0 ↦ hv₀ ?_, he_sol⟩
  have htest := he_sol v₀
  rw [he0, map_zero, zero_apply] at htest
  have hzero_rhs : ℓ v₀ = ((‖h0Val v₀‖ ^ 2 : ℝ) : ℂ) := by
    have hval0 : (hcurlVal (0 : HCurlSpace Ω) : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero Vec3C 2 _
    have hcurl0 : (hcurlCurl (0 : HCurlSpace Ω) : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero Vec3C 2 _
    have hi1 : (∫ x in Ω, ⟪h0Val v₀ x,
        toVecC (lossyIsoTensor x *ᵥ (hcurlVal (0 : HCurlSpace Ω) x).ofLp)⟫_ℂ) = 0 :=
      integral_eq_zero_of_ae (hval0.mono fun _ hx ↦ by
        dsimp only; rw [hx]; change ⟪_, toVecC (_ *ᵥ (0 : Vec3C).ofLp)⟫_ℂ = 0; simp)
    have hi2 : (∫ x in Ω, ⟪h0Curl v₀ x,
        toVecC ((lossyIsoTensor x)⁻¹ *ᵥ (hcurlCurl (0 : HCurlSpace Ω) x).ofLp)⟫_ℂ) = 0 :=
      integral_eq_zero_of_ae (hcurl0.mono fun _ hx ↦ by
        dsimp only; rw [hx]; change ⟪_, toVecC (_ *ᵥ (0 : Vec3C).ofLp)⟫_ℂ = 0; simp)
    rw [dirichletRHS_apply, hi1, hi2, mul_zero, add_zero, sub_zero, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hzero_rhs] at htest
  have hre := congrArg Complex.re htest
  rw [Complex.zero_re, Complex.ofReal_re] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre.symm)

/-- Counterexample showing that the zero sesquilinear form on any nontrivial complex inner
product space is neither coercive nor well-posed in the Hadamard sense. -/
theorem not_isFormCoercive_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Nontrivial V] :
    ¬ IsFormCoercive (0 : V →L[ℂ] V →L⋆[ℂ] ℂ) ∧
      ¬ IsHadamardWellPosed (0 : V →L[ℂ] V →L⋆[ℂ] ℂ) := by
  constructor
  · rintro ⟨θ, C, hC, hle⟩; obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have h1 := hle u; simp only [zero_apply, mul_zero, Complex.zero_re] at h1
    linarith [mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  · rintro ⟨C, hC, hsol, _⟩; obtain ⟨u, hu⟩ := exists_ne (0 : V)
    obtain ⟨z, _, hz⟩ := hsol 0; exact hu ((hz u fun _ ↦ rfl).trans (hz 0 fun _ ↦ rfl).symm)

private def h0CurlOfCompactSmooth {g : Euclid3 → Vec3C}
    (hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hg_supp : tsupport g ⊆ ball (0 : Euclid3) 1) :
    H0CurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1)) :=
  let Ω := ball (0 : Euclid3) 1
  let D := ballGaussGreenBundle3 (0 : Euclid3) 1
  let hGG := isGaussGreenBoundaryDomain_ball3 (0 : Euclid3) zero_lt_one
  let htr := hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball hGG hg_cd
  let hg_lp := (hasTangentialTraceOn_iff.mp htr).1
  let hw_lp := (hasTangentialTraceOn_iff.mp htr).2.1
  let P : HCurlGraphAmbient Ω := WithLp.toLp 2 ![hg_lp.toLp g, hw_lp.toLp (classicalCurlVec3C g)]
  ⟨P, ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    have hbd0 : ∫ x in frontier Ω,
        ⟪crossVec3C (g x) (realToVec3C (D.outwardNormal x)), Φ x⟫_ℂ ∂D.boundaryMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hfr : frontier Ω = closure Ω \ Ω := isOpen_ball.frontier_eq
        have hnot : x ∉ Ω := by rw [hfr] at hx; exact hx.2
        have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (hg_supp hm))
        simp [hgx]
    have hid := (hasTangentialTraceOn_iff.mp htr).2.2.2.2 Φ hΦ
    rw [hbd0, sub_eq_zero] at hid
    have hl : (∫ x in Ω, ⟪(P 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in Ω, ⟪g x, classicalCurlVec3C Φ x⟫_ℂ :=
      integral_congr_ae (hg_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hg_lp.toLp g) _, _⟫_ℂ = _; rw [hx])
    have hr : (∫ x in Ω, ⟪(P 1) x, Φ x⟫_ℂ) = ∫ x in Ω, ⟪classicalCurlVec3C g x, Φ x⟫_ℂ :=
      integral_congr_ae (hw_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hw_lp.toLp (classicalCurlVec3C g)) _, _⟫_ℂ = _; rw [hx])
    rw [hl, hr, hid]⟩⟩

private lemma exists_grad_h0Curl_unitBall :
    ∃ u : H0CurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1)),
      h0Val u ≠ 0 ∧ h0Curl u = 0 := by
  let Ω := ball (0 : Euclid3) 1
  let hbdd : Bornology.IsBounded Ω := isBounded_ball
  obtain ⟨χ, hχ, _, hd_ne⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  have hχ_c : IsSmoothCompactComplexTestOn Ω (fun x ↦ (χ x : ℂ)) :=
    ⟨by simpa using hχ, ⟨HasCompactSupport.zero, contDiff_const, by simp⟩⟩
  obtain ⟨hg1_lp, _, hg1_eq⟩ := memH0CurlOn_iff.mp
    (PaperLib.Analysis.LipschitzMaxwellRegularity.memH0CurlOn_classicalGradScalar3C hχ_c)
  let g1 : Euclid3 → Vec3C := classicalGradScalar3C (fun x ↦ (χ x : ℂ))
  let P1 : HCurlGraphAmbient Ω := WithLp.toLp 2 ![hg1_lp.toLp g1, 0]
  have hP1 : P1 ∈ h0CurlSubmodule hbdd := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    have hl : (∫ x in Ω, ⟪(P1 0) x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in Ω, ⟪g1 x, classicalCurlVec3C Φ x⟫_ℂ :=
      integral_congr_ae (hg1_lp.coeFn_toLp.mono fun _ hx ↦ by
        change ⟪(hg1_lp.toLp g1) _, _⟫_ℂ = _; rw [hx])
    have hr : (∫ x in Ω, ⟪(P1 1) x, Φ x⟫_ℂ) = 0 :=
      integral_eq_zero_of_ae ((Lp.coeFn_zero Vec3C 2 _).mono fun _ hx ↦ by
        change ⟪(0 : Lp Vec3C 2 _) _, _⟫_ℂ = 0
        rw [hx]; change ⟪(0 : Vec3C), _⟫_ℂ = 0; simp)
    rw [hl, hr]; simpa [g1] using hg1_eq Φ hΦ⟩
  refine ⟨⟨P1, hP1⟩, fun h0 ↦ hd_ne 0 ?_, rfl⟩
  have hae : g1 =ᵐ[volume.restrict Ω] 0 := hg1_lp.coeFn_toLp.symm.trans
    ((by simpa [P1] using h0 : hg1_lp.toLp g1 = 0) ▸ Lp.coeFn_zero Vec3C 2 _)
  refine hae.mono fun x hx ↦ ?_
  have hd : HasFDerivAt (fun y : Euclid3 ↦ (χ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hχ.2.1.differentiable (by simp) x).hasFDerivAt
  have h0x : partialDerivComplex 0 (fun y ↦ (χ y : ℂ)) x = (partialDerivReal 0 χ x : ℂ) := by
    rw [partialDerivComplex_apply, hd.fderiv]; rfl
  exact Complex.ofReal_eq_zero.mp (h0x.symm.trans (congrArg (fun v : Vec3C ↦ v 0) hx))

private lemma exists_osc_h0Curl_unitBall :
    ∃ u : H0CurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1)),
      ‖h0Val u‖ ^ 2 < ‖h0Curl u‖ ^ 2 := by
  let Ω := ball (0 : Euclid3) 1
  let hbdd : Bornology.IsBounded Ω := isBounded_ball
  obtain ⟨χ, hχ, hχ_ne, _⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  let e_osc : Euclid3 → ℂ := fun x ↦ Complex.exp (2 * Complex.I * (x 1 : ℂ))
  let f2 : Euclid3 → ℂ := fun x ↦ (χ x : ℂ) * e_osc x
  let g2 : Euclid3 → Vec3C := fun x ↦ f2 x • EuclideanSpace.single 0 1
  have he_osc_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e_osc :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff)).cexp
  have hg2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g2 :=
    ((Complex.ofRealCLM.contDiff.comp hχ.2.1).mul he_osc_cd).smul contDiff_const
  have hg2_tsupp : tsupport g2 ⊆ Ω := (closure_minimal (fun y hy ↦ by
    rw [Function.mem_support] at hy; by_contra h0
    exact hy (by simp [g2, f2, image_eq_zero_of_notMem_tsupport h0])) isClosed_closure).trans hχ.2.2
  let u2 := h0CurlOfCompactSmooth hg2_cd hg2_tsupp
  have htr2 := hasTangentialTraceOn_of_contDiff isOpen_ball hbdd
    (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one) hg2_cd
  have he_norm (x : Euclid3) : ‖e_osc x‖ = 1 := by
    change ‖Complex.exp (2 * Complex.I * (x 1 : ℂ))‖ = 1
    rw [show 2 * Complex.I * (x 1 : ℂ) = ((2 * x 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hpt_bd (x : Euclid3) : 2 * ‖g2 x‖ ≤ ‖classicalCurlVec3C g2 x‖ := by
    have hg2_norm : ‖g2 x‖ = |χ x| := by
      simp only [g2, f2, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, he_norm]
    have hd_χ : HasFDerivAt (fun y : Euclid3 ↦ (χ y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ.2.1.differentiable (by simp) x).hasFDerivAt
    have hd_e : HasFDerivAt e_osc (e_osc x • ((2 * Complex.I : ℂ) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ)))) x :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ)).hasFDerivAt.const_mul
        (2 * Complex.I)).cexp
    have hp1 : partialDerivComplex 1 f2 x =
        ((partialDerivReal 1 χ x : ℂ) + Complex.I * (2 * χ x : ℂ)) * e_osc x := by
      have hf2_eq : f2 = (fun y : Euclid3 ↦ (χ y : ℂ)) * e_osc := rfl
      rw [partialDerivComplex_apply, hf2_eq, (hd_χ.mul hd_e).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul]
      have hpr1 : (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 1 := by
        simp [EuclideanSpace.proj]
      have hdx1 : (fderiv ℝ χ x) (EuclideanSpace.single 1 1) = partialDerivReal 1 χ x := rfl
      rw [hpr1, hdx1]; push_cast; ring
    have hp0 : partialDerivComplex 0 (fun y ↦ g2 y 1) x = 0 := by
      have : (fun y ↦ g2 y 1) = 0 := by ext y; simp [g2]
      simp [this, partialDerivComplex_apply]
    have hw2_2 : classicalCurlVec3C g2 x 2 =
        -((partialDerivReal 1 χ x : ℂ) + Complex.I * (2 * χ x : ℂ)) * e_osc x := by
      have : (fun y ↦ g2 y 0) = f2 := by ext y; simp [g2]
      rw [classicalCurlVec3C_apply_two, hp0, this, hp1, zero_sub]; ring
    have hw2_2_norm : 2 * |χ x| ≤ ‖classicalCurlVec3C g2 x 2‖ := by
      rw [hw2_2, norm_mul, norm_neg, he_norm, mul_one]
      have him : |(Complex.I * (2 * χ x : ℂ) + (partialDerivReal 1 χ x : ℂ)).im| = 2 * |χ x| := by
        simp [abs_mul]
      rw [add_comm] at him; exact him.symm.trans_le (Complex.abs_im_le_norm _)
    rw [hg2_norm]; exact hw2_2_norm.trans (PiLp.norm_apply_le (classicalCurlVec3C g2 x) 2)
  have h4 : 4 * ‖h0Val u2‖ ^ 2 ≤ ‖h0Curl u2‖ ^ 2 := by
    have hl2 (v : Lp Vec3C 2 (volume.restrict Ω)) : ‖v‖ ^ 2 = ∫ x in Ω, ‖v x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])
    rw [hl2 (h0Val u2), hl2 (h0Curl u2), ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq.const_mul 4)
      ((Lp.memLp _).norm.integrable_sq) ?_
    filter_upwards [htr2.1.coeFn_toLp, htr2.2.1.coeFn_toLp] with x hx1 hx2
    have hsq : 4 * ‖g2 x‖ ^ 2 ≤ ‖classicalCurlVec3C g2 x‖ ^ 2 := by
      have := sq_le_sq₀ (by positivity) (norm_nonneg (classicalCurlVec3C g2 x)) |>.mpr (hpt_bd x)
      nlinarith
    simpa [u2, h0CurlOfCompactSmooth, hx1, hx2] using hsq
  have hu2_pos : 0 < ‖h0Val u2‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hχ_ne ?_)
    have hae : g2 =ᵐ[volume.restrict Ω] 0 := htr2.1.coeFn_toLp.symm.trans
      ((by simpa [u2, h0CurlOfCompactSmooth] using h0 : htr2.1.toLp g2 = 0) ▸
        Lp.coeFn_zero Vec3C 2 _)
    refine hae.mono fun x hx ↦ ?_
    have hgx : ‖g2 x‖ = 0 := by rw [hx, Pi.zero_apply, norm_zero]
    exact abs_eq_zero.mp (by simpa [g2, f2, norm_smul, PiLp.norm_single, he_norm] using hgx)
  exact ⟨u2, by linarith⟩

private lemma lossless_dirichletForm_self
    (hε : MemTensorLInf (ball (0 : Euclid3) 1) (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)))
    (hμinv : MemTensorLInf (ball (0 : Euclid3) 1)
      (fun _ ↦ ((1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹))
    (u : H0CurlSpace (isBounded_ball : Bornology.IsBounded (ball (0 : Euclid3) 1))) :
    dirichletForm isBounded_ball 1 (fun _ ↦ 1) (fun _ ↦ 1) hε hμinv u u =
      ((‖h0Curl u‖ ^ 2 - ‖h0Val u‖ ^ 2 : ℝ) : ℂ) := by
  have h1_pt (w : Vec3C) : toVecC ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w.ofLp) = w := by
    apply WithLp.ofLp_injective; simp
  rw [dirichletForm_apply, neumannForm_apply]
  change (∫ x in ball (0 : Euclid3) 1, ⟪h0Curl u x, toVecC (1⁻¹ *ᵥ (h0Curl u x).ofLp)⟫_ℂ) -
    ((1 ^ 2 : ℝ) : ℂ) *
      (∫ x in ball (0 : Euclid3) 1, ⟪h0Val u x, toVecC (1 *ᵥ (h0Val u x).ofLp)⟫_ℂ) = _
  simp only [inv_one, h1_pt, one_pow, Complex.ofReal_one, one_mul]
  rw [← L2.inner_def, ← L2.inner_def, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private lemma re_neg_exp_mul_ofReal (θ d : ℝ) :
    Complex.re (-Complex.exp (Complex.I * θ) * (d : ℂ)) = -Real.cos θ * d := by
  rw [show -Complex.exp (Complex.I * θ) * (d : ℂ) = (-d : ℂ) * Complex.exp (Complex.I * θ)
      by ring,
    show (-d : ℂ) = ((-d : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring

/-- Sharpness witness: simultaneous ellipticity of $\varepsilon$ and $-\mu^{-1}$ is sharp. -/
theorem not_isFormCoercive_dirichletForm_lossless_unitBall :
    let Ω := ball (0 : Euclid3) 1
    let hbdd : Bornology.IsBounded Ω := isBounded_ball
    let hε : MemTensorLInf Ω (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
      memTensorLInfOn_const _ 1
    let hμinv : MemTensorLInf Ω (fun _ ↦ ((1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹) :=
      memTensorLInfOn_const _ _
    ¬ IsFormCoercive (dirichletForm hbdd 1 (fun _ ↦ 1) (fun _ ↦ 1) hε hμinv) := by
  intro Ω hbdd hε hμinv ⟨θ, C_coe, hC, hcoer⟩
  obtain ⟨u1, hu1_ne, hcurl1⟩ := exists_grad_h0Curl_unitBall
  have hu1_pos : 0 < ‖h0Val u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1_ne)
  have hc1 := hcoer u1
  rw [lossless_dirichletForm_self hε hμinv u1, hcurl1, norm_zero, zero_pow two_ne_zero, zero_sub,
    re_neg_exp_mul_ofReal] at hc1
  have hcos_pos : 0 < Real.cos θ := by
    have hpos_lhs : 0 < C_coe * ‖u1‖ ^ 2 := by
      rw [h0CurlSpace_norm_sq_eq]
      exact mul_pos hC (lt_of_lt_of_le hu1_pos (by linarith [sq_nonneg ‖h0Curl u1‖]))
    nlinarith
  obtain ⟨u2, hnorm_lt⟩ := exists_osc_h0Curl_unitBall
  have hc2 := hcoer u2
  rw [lossless_dirichletForm_self hε hμinv u2, re_neg_exp_mul_ofReal] at hc2
  have hcos_neg : Real.cos θ < 0 := by
    have hpos_lhs : 0 < C_coe * ‖u2‖ ^ 2 := by
      rw [h0CurlSpace_norm_sq_eq]
      exact mul_pos hC (lt_of_lt_of_le (by linarith [sq_nonneg ‖h0Val u2‖] : 0 < ‖h0Curl u2‖ ^ 2)
        (by linarith [sq_nonneg ‖h0Val u2‖]))
    have hdiff : 0 < ‖h0Curl u2‖ ^ 2 - ‖h0Val u2‖ ^ 2 := sub_pos.mpr hnorm_lt
    by_contra hle; push Not at hle
    have hprod : -Real.cos θ * (‖h0Curl u2‖ ^ 2 - ‖h0Val u2‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hle) hdiff.le
    linarith
  linarith

end WitnessesAndSharpness

end Papers.arxiv_2407_09834

end
