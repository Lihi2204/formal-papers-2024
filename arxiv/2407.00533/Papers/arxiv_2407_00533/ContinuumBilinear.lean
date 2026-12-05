module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S.
   Wan, "Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods
   for a Class of Continuity Equations", arXiv:2407.00533, https://arxiv.org/abs/2407.00533,
   DOI: https://doi.org/10.1137/24m1674054. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuum Bilinear-Form Framework for Nonlinear Continuity Equations

This module formalizes the continuum bilinear-form framework for nonlinear continuity equations on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. Spatial divergence `spatialDiv`, multivariable integration by parts
   `integral_mul_spatialDiv_eq_neg_integral_inner_gradient`, and `IsContinuityPDE` with its weak
   identity against smooth compactly supported test functions.
2. Symmetric negative semi-definite bilinear forms (`IsSymmetricBilinearFormOn`,
   `IsSymmetricBilinearForm`, `IsNegSemiDefBilinearForm`) and continuum energy dissipation and
   invariant conservation (`continuum_energy_dissipation_of_bilinear`,
   `continuum_energy_antitoneOn_of_bilinear`, `continuum_invariant_conservation_of_bilinear`,
   `continuum_invariant_eq_of_bilinear`).
3. Aggregation-diffusion free energy `aggDiffEnergy`, variational derivative `aggDiffVarDeriv`
   (proved via `aggDiffEnergy_gateaux_deriv`), bilinear form `aggDiffBilinear`, and simultaneous
   energy dissipation and mass conservation (`aggDiff_dissipation_and_mass_conservation`).
4. Landau collision kernel `landauKernelMatrix` (evenness, symmetry, radial annihilation, positive
   semidefiniteness), Boltzmann entropy `landauEnergy`, bilinear form `landauBilinear`, invariant
   kernel membership `landauBilinear_invariants_zero`, dissipation/conservation
   (`landau_dissipation_and_invariants_conservation`), and `Fin 2` witness
   `landauKernelMatrix_fin_two_witness`.

## Main declarations

* `spatialDiv`, `integral_mul_spatialDiv_eq_neg_integral_inner_gradient`, `IsContinuityPDE`,
  `IsContinuityPDE.weak_identity`
* `IsSymmetricBilinearFormOn`, `IsSymmetricBilinearForm`, `IsNegSemiDefBilinearForm`,
  `continuum_energy_dissipation_of_bilinear`, `continuum_energy_antitoneOn_of_bilinear`,
  `continuum_invariant_conservation_of_bilinear`, `continuum_invariant_eq_of_bilinear`
* `aggDiffEnergy`, `aggDiffVarDeriv`, `aggDiffVelocity`, `aggDiffMass`, `aggDiffBilinear`,
  `aggDiffEnergy_gateaux_deriv`, `aggDiff_dissipation_and_mass_conservation`
* `landauKernelMatrix`, `landauKernelMatrix_posSemidef`, `landauEnergy`, `landauVarDeriv`,
  `landauVelocity`, `landauMomentum`, `landauKineticEnergy`, `landauBilinear`,
  `landauBilinear_invariants_zero`, `landau_dissipation_and_invariants_conservation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.00533`), Section 1
(`\label{sec:Intro}`, lines 176–256): `\eqref{eq: NLContEqn}`, `\eqref{eq:energy functional}`,
`\eqref{eq:GFP}`, `\eqref{eq:LandauVelocity}`, `\eqref{eq:energy functional1}`,
`\eqref{eq:Landau1}`,
and `\label{lem: bilinearForm}` (lines 209–230), along with its aggregation-diffusion and Landau
bilinear-form applications (lines 233–255).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00533

open MeasureTheory Filter Topology Set Matrix
open scoped Convolution InnerProductSpace

local notation "ℝ^(" d ")" => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### 1. Spatial Divergence, Continuity PDE, and Integration by Parts -/

/-- Spatial divergence of a vector field on `ℝ^d` (trace of its Fréchet derivative). -/
noncomputable def spatialDiv (F : ℝ^(d) → ℝ^(d)) (x : ℝ^(d)) : ℝ :=
  LinearMap.trace ℝ ℝ^(d) (fderiv ℝ F x : ℝ^(d) →ₗ[ℝ] ℝ^(d))

/-- Definitional expansion of `spatialDiv`. -/
theorem spatialDiv_def (F : ℝ^(d) → ℝ^(d)) (x : ℝ^(d)) :
    spatialDiv F x = LinearMap.trace ℝ ℝ^(d) (fderiv ℝ F x : ℝ^(d) →ₗ[ℝ] ℝ^(d)) := rfl

/-- Coordinate expansion of `spatialDiv` as the sum of partial derivatives of coordinates. -/
theorem spatialDiv_eq_sum_fderiv {F : ℝ^(d) → ℝ^(d)} {x : ℝ^(d)} (hF : DifferentiableAt ℝ F x) :
    spatialDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  rw [spatialDiv_def, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let p : ℝ^(d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : HasFDerivAt (fun y ↦ F y i) (p.comp (fderiv ℝ F x)) x :=
    p.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hd.fderiv]; simp [p, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma fderiv_single_eq_gradient_apply (φ : ℝ^(d) → ℝ) (x : ℝ^(d)) (i : Fin d) :
    fderiv ℝ φ x (EuclideanSpace.single i 1) = gradient φ x i := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- Multivariable integration by parts on `ℝ^d`: `∫ φ * div F = -∫ ⟪∇φ, F⟫`. -/
theorem integral_mul_spatialDiv_eq_neg_integral_inner_gradient {φ : ℝ^(d) → ℝ} {F : ℝ^(d) → ℝ^(d)}
    (hφ : Differentiable ℝ φ) (hF : Differentiable ℝ F) (hφF : Integrable (fun x ↦ φ x • F x))
    (hφDF : Integrable (fun x ↦ φ x • fderiv ℝ F x))
    (hgradφF : Integrable (fun x ↦ ‖gradient φ x‖ * ‖F x‖)) :
    ∫ x, φ x * spatialDiv F x = -∫ x, ⟪gradient φ x, F x⟫_ℝ := by
  let p : Fin d → (ℝ^(d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hcomp_fg (i : Fin d) : Integrable (fun x ↦ φ x * F x i) := by
    simpa [p, PiLp.proj_apply, smul_eq_mul] using (p i).integrable_comp hφF
  have hcomp_fg' (i : Fin d) :
      Integrable (fun x ↦ φ x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) := by
    let L : (ℝ^(d) →L[ℝ] ℝ^(d)) →L[ℝ] ℝ :=
      (p i).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
    refine (L.integrable_comp hφDF).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd : HasFDerivAt (fun y ↦ F y i) ((p i).comp (fderiv ℝ F x)) x :=
      (p i).hasFDerivAt.comp x (hF x).hasFDerivAt
    simp [L, p, hd.fderiv]
  have hcomp_f'g (i : Fin d) :
      Integrable (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i) volume := by
      simp_rw [fderiv_single_eq_gradient_apply]
      exact (((p i).continuous.measurable.comp (TauCeti.measurable_gradient φ)).mul
        ((p i).continuous.measurable.comp hF.continuous.measurable)).aestronglyMeasurable
    refine hgradφF.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [fderiv_single_eq_gradient_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le (gradient φ x) i) (PiLp.norm_apply_le (F x) i)
      (abs_nonneg _) (norm_nonneg _)
  have h_ibp (i : Fin d) :
      ∫ x, φ x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) =
        -∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hcomp_f'g i) (hcomp_fg' i) (hcomp_fg i)
      (fun x _ ↦ hφ x) (fun x _ ↦ ((p i).hasFDerivAt.comp x (hF x).hasFDerivAt).differentiableAt)
  calc
    ∫ x, φ x * spatialDiv F x
        = ∫ x, ∑ i : Fin d, φ x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [spatialDiv_eq_sum_fderiv (hF x), Finset.mul_sum])
    _ = ∑ i : Fin d, -∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hcomp_fg' i]
          exact Finset.sum_congr rfl fun i _ ↦ h_ibp i
    _ = -∫ x, ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i := by
          rw [Finset.sum_neg_distrib, integral_finsetSum Finset.univ fun i _ ↦ hcomp_f'g i]
    _ = -∫ x, ⟪gradient φ x, F x⟫_ℝ := by
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fderiv_single_eq_gradient_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Sign-flipped multivariable integration by parts: `∫ φ * (-div F) = ∫ ⟪∇φ, F⟫`. -/
theorem integral_mul_neg_spatialDiv_eq_integral_inner_gradient {φ : ℝ^(d) → ℝ} {F : ℝ^(d) → ℝ^(d)}
    (hφ : Differentiable ℝ φ) (hF : Differentiable ℝ F) (hφF : Integrable (fun x ↦ φ x • F x))
    (hφDF : Integrable (fun x ↦ φ x • fderiv ℝ F x))
    (hgradφF : Integrable (fun x ↦ ‖gradient φ x‖ * ‖F x‖)) :
    ∫ x, φ x * (-spatialDiv F x) = ∫ x, ⟪gradient φ x, F x⟫_ℝ := by
  simp_rw [mul_neg, integral_neg]
  rw [integral_mul_spatialDiv_eq_neg_integral_inner_gradient hφ hF hφF hφDF hgradφF, neg_neg]

/-- Integration by parts against a compactly supported `C¹` test function `φ` and `C¹` field `F`. -/
theorem integral_mul_spatialDiv_eq_neg_integral_inner_gradient_of_hasCompactSupport
    {φ : ℝ^(d) → ℝ} {F : ℝ^(d) → ℝ^(d)} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hF : ContDiff ℝ 1 F) : ∫ x, φ x * spatialDiv F x = -∫ x, ⟪gradient φ x, F x⟫_ℝ :=
  integral_mul_spatialDiv_eq_neg_integral_inner_gradient
    (hφ.differentiable one_ne_zero) (hF.differentiable one_ne_zero)
    ((hφ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hφc.smul_right)
    ((hφ.continuous.smul (hF.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      hφc.smul_right)
    ((((hφ.continuous_gradient one_ne_zero).norm).mul
      hF.continuous.norm).integrable_of_hasCompactSupport hφc.gradient.norm.mul_right)

/-- Classical solution predicate for `∂_t f + ∇ · (f U[f]) = 0` on `(0, ∞) × ℝ^d`. -/
def IsContinuityPDE (f : ℝ → ℝ^(d) → ℝ) (U : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ^(d) → ℝ^(d)) : Prop :=
  ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ f s x) (-spatialDiv (fun y ↦ f t y • U f t y) x) t

/-- Pointwise time derivative formula for a solution of `IsContinuityPDE`. -/
theorem IsContinuityPDE.deriv_eq {f : ℝ → ℝ^(d) → ℝ} {U : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ^(d) → ℝ^(d)}
    (hf : IsContinuityPDE f U) {t : ℝ} (ht : 0 < t) (x : ℝ^(d)) :
    deriv (fun s ↦ f s x) t = -spatialDiv (fun y ↦ f t y • U f t y) x := (hf t ht x).deriv

/-- Weak identity for a continuity PDE solution against `φ ∈ C_c^∞(ℝ^d)`. -/
theorem IsContinuityPDE.weak_identity {f : ℝ → ℝ^(d) → ℝ}
    {U : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ^(d) → ℝ^(d)} (hf : IsContinuityPDE f U) {t : ℝ} (ht : 0 < t)
    (hF : ContDiff ℝ 1 (fun y ↦ f t y • U f t y)) {φ : ℝ^(d) → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ x * deriv (fun s ↦ f s x) t = ∫ x, ⟪gradient φ x, f t x • U f t x⟫_ℝ := calc
  ∫ x, φ x * deriv (fun s ↦ f s x) t
      = ∫ x, φ x * (-spatialDiv (fun y ↦ f t y • U f t y) x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hf.deriv_eq ht x])
  _ = -∫ x, φ x * spatialDiv (fun y ↦ f t y • U f t y) x := by simp_rw [mul_neg, integral_neg]
  _ = ∫ x, ⟪gradient φ x, f t x • U f t x⟫_ℝ := by
        rw [integral_mul_spatialDiv_eq_neg_integral_inner_gradient_of_hasCompactSupport
          (hφ.of_le le_top) hφc hF, neg_neg]

/-! ### 2. Symmetric Negative Semi-Definite Bilinear Forms -/

section BilinearFormLemma

/-- Symmetry and left-linearity of `B` on an admissible subset `S` of scalar fields `E → ℝ`. -/
def IsSymmetricBilinearFormOn {E : Type*} (S : Set (E → ℝ)) (B : (E → ℝ) → (E → ℝ) → ℝ) : Prop :=
  (∀ φ ∈ S, ∀ ψ ∈ S, B φ ψ = B ψ φ) ∧
  (∀ a : ℝ, ∀ φ₁ ∈ S, ∀ φ₂ ∈ S, ∀ ψ ∈ S,
    B (fun x ↦ a * φ₁ x + φ₂ x) ψ = a * B φ₁ ψ + B φ₂ ψ)

/-- Global symmetry and bilinearity of `B` on `E → ℝ`. -/
def IsSymmetricBilinearForm {E : Type*} (B : (E → ℝ) → (E → ℝ) → ℝ) : Prop :=
  IsSymmetricBilinearFormOn Set.univ B

/-- Negative semidefiniteness of `B` on `E → ℝ`: `B φ φ ≤ 0` for all `φ`. -/
def IsNegSemiDefBilinearForm {E : Type*} (B : (E → ℝ) → (E → ℝ) → ℝ) : Prop :=
  ∀ φ, B φ φ ≤ 0

variable {f : ℝ → ℝ^(d) → ℝ} {U : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ^(d) → ℝ^(d)}

/-- Core bilinear-form time-derivative identity along a continuity PDE solution via IBP. -/
theorem continuum_hasDerivAt_of_bilinear {Φ : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ} {varΦ : ℝ → ℝ^(d) → ℝ}
    {B : (ℝ^(d) → ℝ) → (ℝ^(d) → ℝ) → ℝ} {ψ : ℝ^(d) → ℝ} {t : ℝ}
    (hf : IsContinuityPDE f U) (ht : 0 < t)
    (hΦ : HasDerivAt (Φ f) (∫ x, varΦ t x * deriv (fun s ↦ f s x) t) t)
    (hvar : Differentiable ℝ (varΦ t)) (hF : Differentiable ℝ (fun y ↦ f t y • U f t y))
    (hvarF : Integrable (fun x ↦ varΦ t x • (f t x • U f t x)))
    (hvarDF : Integrable (fun x ↦ varΦ t x • fderiv ℝ (fun y ↦ f t y • U f t y) x))
    (hgradVarF : Integrable (fun x ↦ ‖gradient (varΦ t) x‖ * ‖f t x • U f t x‖))
    (hB_eq : B (varΦ t) ψ = ∫ x, ⟪gradient (varΦ t) x, f t x • U f t x⟫_ℝ) :
    HasDerivAt (Φ f) (B (varΦ t) ψ) t := by
  have h_eq : ∫ x, varΦ t x * deriv (fun s ↦ f s x) t = B (varΦ t) ψ := calc
    ∫ x, varΦ t x * deriv (fun s ↦ f s x) t
        = ∫ x, varΦ t x * (-spatialDiv (fun y ↦ f t y • U f t y) x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [hf.deriv_eq ht x])
    _ = ∫ x, ⟪gradient (varΦ t) x, f t x • U f t x⟫_ℝ :=
          integral_mul_neg_spatialDiv_eq_integral_inner_gradient hvar hF hvarF hvarDF hgradVarF
    _ = B (varΦ t) ψ := hB_eq.symm
  rwa [h_eq] at hΦ

/-- Continuum energy dissipation from a negative semi-definite bilinear form: `d/dt E[f](t) ≤ 0`. -/
theorem continuum_energy_dissipation_of_bilinear {E : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ}
    {varE : ℝ → ℝ^(d) → ℝ} {B : (ℝ^(d) → ℝ) → (ℝ^(d) → ℝ) → ℝ} {t : ℝ}
    (hf : IsContinuityPDE f U) (ht : 0 < t)
    (hE : HasDerivAt (E f) (∫ x, varE t x * deriv (fun s ↦ f s x) t) t)
    (hvarE : Differentiable ℝ (varE t)) (hF : Differentiable ℝ (fun y ↦ f t y • U f t y))
    (hvarEF : Integrable (fun x ↦ varE t x • (f t x • U f t x)))
    (hvarEDF : Integrable (fun x ↦ varE t x • fderiv ℝ (fun y ↦ f t y • U f t y) x))
    (hgradVarEF : Integrable (fun x ↦ ‖gradient (varE t) x‖ * ‖f t x • U f t x‖))
    (hB_eq : B (varE t) (varE t) = ∫ x, ⟪gradient (varE t) x, f t x • U f t x⟫_ℝ)
    (hB_neg : IsNegSemiDefBilinearForm B) : deriv (E f) t ≤ 0 := by
  rw [(continuum_hasDerivAt_of_bilinear hf ht hE hvarE hF hvarEF hvarEDF hgradVarEF hB_eq).deriv]
  exact hB_neg (varE t)

/-- Monotone energy decay `AntitoneOn (E f) (Icc a b)` on `[a, b] ⊆ [0, ∞)`. -/
theorem continuum_energy_antitoneOn_of_bilinear {E : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ}
    {varE : ℝ → ℝ^(d) → ℝ} {B : ℝ → (ℝ^(d) → ℝ) → (ℝ^(d) → ℝ) → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : IsContinuityPDE f U) (hcont : ContinuousOn (E f) (Icc a b))
    (hE : ∀ t ∈ Ioo a b, HasDerivAt (E f) (∫ x, varE t x * deriv (fun s ↦ f s x) t) t)
    (hvarE : ∀ t ∈ Ioo a b, Differentiable ℝ (varE t))
    (hF : ∀ t ∈ Ioo a b, Differentiable ℝ (fun y ↦ f t y • U f t y))
    (hvarEF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ varE t x • (f t x • U f t x)))
    (hvarEDF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ varE t x • fderiv ℝ (fun y ↦ f t y • U f t y) x))
    (hgradVarEF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ ‖gradient (varE t) x‖ * ‖f t x • U f t x‖))
    (hB_eq : ∀ t ∈ Ioo a b, B t (varE t) (varE t) = ∫ x, ⟪gradient (varE t) x, f t x • U f t x⟫_ℝ)
    (hB_neg : ∀ t ∈ Ioo a b, IsNegSemiDefBilinearForm (B t)) : AntitoneOn (E f) (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    (f' := fun t ↦ B t (varE t) (varE t))
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (continuum_hasDerivAt_of_bilinear hf (lt_of_le_of_lt ha ht.1) (hE t ht) (hvarE t ht)
        (hF t ht) (hvarEF t ht) (hvarEDF t ht) (hgradVarEF t ht) (hB_eq t ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hB_neg t ht (varE t))

/-- Continuum invariant conservation from `B (varI t) (varE t) = 0`: `d/dt I[f](t) = 0`. -/
theorem continuum_invariant_conservation_of_bilinear {I : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ}
    {varE varI : ℝ → ℝ^(d) → ℝ} {B : (ℝ^(d) → ℝ) → (ℝ^(d) → ℝ) → ℝ} {t : ℝ}
    (hf : IsContinuityPDE f U) (ht : 0 < t)
    (hI : HasDerivAt (I f) (∫ x, varI t x * deriv (fun s ↦ f s x) t) t)
    (hvarI : Differentiable ℝ (varI t)) (hF : Differentiable ℝ (fun y ↦ f t y • U f t y))
    (hvarIF : Integrable (fun x ↦ varI t x • (f t x • U f t x)))
    (hvarIDF : Integrable (fun x ↦ varI t x • fderiv ℝ (fun y ↦ f t y • U f t y) x))
    (hgradVarIF : Integrable (fun x ↦ ‖gradient (varI t) x‖ * ‖f t x • U f t x‖))
    (hB_eq : B (varI t) (varE t) = ∫ x, ⟪gradient (varI t) x, f t x • U f t x⟫_ℝ)
    (hB_zero : B (varI t) (varE t) = 0) : deriv (I f) t = 0 := by
  rw [(continuum_hasDerivAt_of_bilinear hf ht hI hvarI hF hvarIF hvarIDF hgradVarIF hB_eq).deriv,
    hB_zero]

/-- Exact time invariance `I f t = I f a` on `[a, b] ⊆ [0, ∞)` from vanishing bilinear pairing. -/
theorem continuum_invariant_eq_of_bilinear {I : (ℝ → ℝ^(d) → ℝ) → ℝ → ℝ}
    {varE varI : ℝ → ℝ^(d) → ℝ} {B : ℝ → (ℝ^(d) → ℝ) → (ℝ^(d) → ℝ) → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : IsContinuityPDE f U) (hcont : ContinuousOn (I f) (Icc a b))
    (hI : ∀ t ∈ Ioo a b, HasDerivAt (I f) (∫ x, varI t x * deriv (fun s ↦ f s x) t) t)
    (hvarI : ∀ t ∈ Ioo a b, Differentiable ℝ (varI t))
    (hF : ∀ t ∈ Ioo a b, Differentiable ℝ (fun y ↦ f t y • U f t y))
    (hvarIF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ varI t x • (f t x • U f t x)))
    (hvarIDF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ varI t x • fderiv ℝ (fun y ↦ f t y • U f t y) x))
    (hgradVarIF : ∀ t ∈ Ioo a b, Integrable (fun x ↦ ‖gradient (varI t) x‖ * ‖f t x • U f t x‖))
    (hB_eq : ∀ t ∈ Ioo a b, B t (varI t) (varE t) = ∫ x, ⟪gradient (varI t) x, f t x • U f t x⟫_ℝ)
    (hB_zero : ∀ t ∈ Ioo a b, B t (varI t) (varE t) = 0) : ∀ t ∈ Icc a b, I f t = I f a := by
  have hd : ∀ t ∈ interior (Icc a b), HasDerivWithinAt (I f) 0 (interior (Icc a b)) t := by
    intro t ht; rw [interior_Icc] at ht
    have hdt := continuum_hasDerivAt_of_bilinear hf (lt_of_le_of_lt ha ht.1) (hI t ht) (hvarI t ht)
      (hF t ht) (hvarIF t ht) (hvarIDF t ht) (hgradVarIF t ht) (hB_eq t ht)
    rw [hB_zero t ht] at hdt; exact hdt.hasDerivWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hd (fun _ _ ↦ le_rfl)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hd (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

end BilinearFormLemma

/-! ### 3. Aggregation-Diffusion Equation -/

section AggregationDiffusion

local notation:70 W:70 " ⋆ₘ " f:71 => W ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

/-- Free energy functional `E_A[f] = ∫ (H(f) + V f + (1/2) (W * f) f) dx`. -/
noncomputable def aggDiffEnergy (H : ℝ → ℝ) (V W f : ℝ^(d) → ℝ) : ℝ :=
  ∫ x, (H (f x) + V x * f x + (1 / 2 : ℝ) * (W ⋆ₘ f) x * f x)

/-- Variational derivative `δE_A / δf = H'(f) + V + W * f` of the aggregation-diffusion energy. -/
noncomputable def aggDiffVarDeriv (H' : ℝ → ℝ) (V W f : ℝ^(d) → ℝ) (x : ℝ^(d)) : ℝ :=
  H' (f x) + V x + (W ⋆ₘ f) x

/-- Velocity field `U_A[f] = -∇(δE_A / δf)` for the aggregation-diffusion equation. -/
noncomputable def aggDiffVelocity (H' : ℝ → ℝ) (V W : ℝ^(d) → ℝ)
    (f : ℝ → ℝ^(d) → ℝ) (t : ℝ) (x : ℝ^(d)) : ℝ^(d) :=
  -gradient (aggDiffVarDeriv H' V W (f t)) x

/-- Total mass functional `I_A[f] = ∫ f dx`. -/
noncomputable def aggDiffMass (f : ℝ^(d) → ℝ) : ℝ := ∫ x, f x

/-- Continuum bilinear form `B_A[f](φ, ψ) = -∫ ⟪∇φ, ∇ψ⟫ f dx` for aggregation-diffusion. -/
noncomputable def aggDiffBilinear (f φ ψ : ℝ^(d) → ℝ) : ℝ :=
  -∫ x, ⟪gradient φ x, gradient ψ x⟫_ℝ * f x

private lemma convolution_mul_eq_integral_sub (W f : ℝ^(d) → ℝ) (x : ℝ^(d)) :
    (W ⋆ₘ f) x = ∫ y, W (x - y) * f y := by
  rw [convolution_def]
  simpa [ContinuousLinearMap.mul_apply', sub_sub_cancel] using
    integral_sub_left_eq_self (fun y ↦ W (x - y) * f y) volume x

/-- Symmetry of the convolution pairing `∫ (W ⋆ η) f = ∫ (W ⋆ f) η` for an even kernel `W`. -/
theorem integral_convolution_mul_symm {W f η : ℝ^(d) → ℝ} (hW : ∀ z, W (-z) = W z)
    (hint : Integrable (fun p : ℝ^(d) × ℝ^(d) ↦ W (p.1 - p.2) * f p.2 * η p.1)) :
    ∫ x, (W ⋆ₘ η) x * f x = ∫ x, (W ⋆ₘ f) x * η x := by
  have hint' : Integrable (fun p : ℝ^(d) × ℝ^(d) ↦ W (p.1 - p.2) * f p.2 * η p.1)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hswap : Integrable (fun p : ℝ^(d) × ℝ^(d) ↦ W (p.1 - p.2) * η p.2 * f p.1)
      (volume.prod volume) :=
    hint'.swap.congr (Filter.Eventually.of_forall fun p ↦ by
      have hW' : W (p.2 - p.1) = W (p.1 - p.2) := by simpa [neg_sub] using hW (p.1 - p.2)
      simp only [Function.comp_apply, Prod.swap, hW']; ring)
  have hpair : ∀ g₁ g₂ : ℝ^(d) → ℝ,
      Integrable (fun p : ℝ^(d) × ℝ^(d) ↦ W (p.1 - p.2) * g₁ p.2 * g₂ p.1) (volume.prod volume) →
      ∫ x, (W ⋆ₘ g₁) x * g₂ x =
        ∫ p : ℝ^(d) × ℝ^(d), W (p.1 - p.2) * g₁ p.2 * g₂ p.1 ∂(volume.prod volume) :=
    fun g₁ g₂ hg ↦ by
      rw [integral_prod _ hg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [convolution_mul_eq_integral_sub, ← integral_mul_const])
  rw [hpair η f hswap, hpair f η hint', integral_prod_symm _ hswap, integral_prod _ hint']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  dsimp only; have hW' : W (y - x) = W (x - y) := by simpa [neg_sub] using hW (x - y)
  rw [hW']; ring

/-- Gateaux first variation of `aggDiffEnergy` for a symmetric interaction potential `W`:
`d/dα|_{α=0} E_A[f + α η] = ∫ η (H'(f) + V + W ⋆ f)`. -/
theorem aggDiffEnergy_gateaux_deriv
    {H H' : ℝ → ℝ} {V W f η : ℝ^(d) → ℝ} {s : Set ℝ} {b : ℝ^(d) → ℝ}
    (hW_symm : ∀ z, W (-z) = W z) (hs : s ∈ 𝓝 (0 : ℝ))
    (hH_meas : ∀ᶠ α in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ H (f x + α * η x)) volume)
    (hH_int : Integrable (fun x ↦ H (f x)))
    (hH'_meas : AEStronglyMeasurable (fun x ↦ H' (f x) * η x) volume)
    (hH_diff : ∀ᵐ x, ∀ α ∈ s, HasDerivAt H (H' (f x + α * η x)) (f x + α * η x))
    (hH_bound : ∀ᵐ x, ∀ α ∈ s, ‖H' (f x + α * η x) * η x‖ ≤ b x) (hb_int : Integrable b)
    (hVf : Integrable (fun x ↦ V x * f x)) (hVη : Integrable (fun x ↦ V x * η x))
    (hWf_conv : ∀ x, ConvolutionExistsAt W f x (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hWη_conv : ∀ x, ConvolutionExistsAt W η x (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hWff : Integrable (fun x ↦ (W ⋆ₘ f) x * f x)) (hWfη : Integrable (fun x ↦ (W ⋆ₘ f) x * η x))
    (hWηf : Integrable (fun x ↦ (W ⋆ₘ η) x * f x)) (hWηη : Integrable (fun x ↦ (W ⋆ₘ η) x * η x))
    (hW_prod : Integrable (fun p : ℝ^(d) × ℝ^(d) ↦ W (p.1 - p.2) * f p.2 * η p.1)) :
    HasDerivAt (fun α ↦ aggDiffEnergy H V W (fun x ↦ f x + α * η x))
      (∫ x, η x * aggDiffVarDeriv H' V W f x) 0 := by
  have h_chain : ∀ᵐ x, ∀ α ∈ s,
      HasDerivAt (fun r ↦ H (f x + r * η x)) (H' (f x + α * η x) * η x) α :=
    hH_diff.mono fun x hx α hα ↦
      (hx α hα).comp α (by simpa using ((hasDerivAt_id α).mul_const (η x)).const_add (f x))
  obtain ⟨hH'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun α x ↦ H (f x + α * η x)) (F' := fun α x ↦ H' (f x + α * η x) * η x)
    hs hH_meas (by simpa using hH_int) (by simpa using hH'_meas) hH_bound hb_int h_chain
  simp only [zero_mul, add_zero] at hH'_int hH_deriv
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hH_meas)
  have hH_int_near : ∀ α ∈ Metric.ball (0 : ℝ) ε, Integrable (fun x ↦ H (f x + α * η x)) :=
    fun α hα ↦ integrable_of_norm_sub_le (hε_sub hα).2 hH_int (hb_int.const_mul |α|)
      ((h_chain.and hH_bound).mono fun x ⟨hd, hb⟩ ↦ by
        rw [norm_sub_rev]
        simpa [mul_comm] using (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ (hd r (hε_sub hr).1).hasDerivWithinAt)
          (fun r hr ↦ hb r (hε_sub hr).1) (Metric.mem_ball_self hε_pos) hα)
  have hconv_lin (α : ℝ) (x : ℝ^(d)) :
      (W ⋆ₘ (fun y ↦ f y + α * η y)) x = (W ⋆ₘ f) x + α * (W ⋆ₘ η) x := by
    have hf_i : Integrable (fun y ↦ W y * f (x - y)) := hWf_conv x
    have hη_i : Integrable (fun y ↦ W y * η (x - y)) := hWη_conv x
    simp_rw [convolution_def, ContinuousLinearMap.mul_apply', mul_add, ← mul_assoc,
      mul_comm (W _) α, mul_assoc]
    rw [integral_add hf_i (hη_i.const_mul α), integral_const_mul]
  have hV_int (α : ℝ) : Integrable (fun x ↦ V x * (f x + α * η x)) := by
    have h1 : Integrable (fun x ↦ V x * f x + α * (V x * η x)) := hVf.add (hVη.const_mul α)
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hV_deriv : HasDerivAt (fun α ↦ ∫ x, V x * (f x + α * η x)) (∫ x, V x * η x) 0 := by
    have hfun : (fun α ↦ ∫ x, V x * (f x + α * η x)) =
        fun α ↦ (∫ x, V x * f x) + α * (∫ x, V x * η x) := funext fun α ↦ by
      simp_rw [mul_add, ← mul_assoc, mul_comm (V _) α, mul_assoc]
      rw [integral_add hVf (hVη.const_mul α), integral_const_mul]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, V x * η x)).const_add (∫ x, V x * f x)
  let c0 := (1 / 2 : ℝ) * ∫ x, (W ⋆ₘ f) x * f x
  let c1 := (1 / 2 : ℝ) * ((∫ x, (W ⋆ₘ f) x * η x) + (∫ x, (W ⋆ₘ η) x * f x))
  let c2 := (1 / 2 : ℝ) * ∫ x, (W ⋆ₘ η) x * η x
  have hW_step (α : ℝ) : Integrable (fun x ↦ (1 / 2 : ℝ) * (W ⋆ₘ (fun y ↦ f y + α * η y)) x *
        (f x + α * η x)) ∧
      ∫ x, (1 / 2 : ℝ) * (W ⋆ₘ (fun y ↦ f y + α * η y)) x * (f x + α * η x) =
        c0 + α * c1 + α ^ 2 * c2 := by
    have hpt (x : ℝ^(d)) : (1 / 2 : ℝ) * (W ⋆ₘ (fun y ↦ f y + α * η y)) x * (f x + α * η x) =
        ((1 / 2 : ℝ) * ((W ⋆ₘ f) x * f x) +
          (α * (1 / 2 : ℝ)) * ((W ⋆ₘ f) x * η x + (W ⋆ₘ η) x * f x)) +
          (α ^ 2 * (1 / 2 : ℝ)) * ((W ⋆ₘ η) x * η x) := by rw [hconv_lin α x]; ring
    have h1 := hWff.const_mul (1 / 2 : ℝ)
    have h2 : Integrable (fun x ↦ (α * (1 / 2 : ℝ)) * ((W ⋆ₘ f) x * η x + (W ⋆ₘ η) x * f x)) :=
      (hWfη.add hWηf).const_mul (α * (1 / 2 : ℝ))
    have h12 : Integrable (fun x ↦ (1 / 2 : ℝ) * ((W ⋆ₘ f) x * f x) +
        (α * (1 / 2 : ℝ)) * ((W ⋆ₘ f) x * η x + (W ⋆ₘ η) x * f x)) := h1.add h2
    simp_rw [hpt]; refine ⟨h12.add (hWηη.const_mul _), ?_⟩
    rw [integral_add h12 (hWηη.const_mul _), integral_add h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add hWfη hWηf]
    simp only [c0, c1, c2]; ring
  have hW_deriv : HasDerivAt
      (fun α ↦ ∫ x, (1 / 2 : ℝ) * (W ⋆ₘ (fun y ↦ f y + α * η y)) x * (f x + α * η x))
      (∫ x, (W ⋆ₘ f) x * η x) 0 := by
    have hpoly : HasDerivAt (fun α ↦ c0 + α * c1 + α ^ 2 * c2) c1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
    have hc1 : c1 = ∫ x, (W ⋆ₘ f) x * η x := by
      simp only [c1, integral_convolution_mul_symm hW_symm hW_prod]; ring
    simpa only [funext fun α ↦ (hW_step α).2, hc1] using hpoly
  have hsum_eq : (fun α ↦ aggDiffEnergy H V W (fun x ↦ f x + α * η x)) =ᶠ[𝓝 (0 : ℝ)]
      fun α ↦ (∫ x, H (f x + α * η x)) + (∫ x, V x * (f x + α * η x)) +
        ∫ x, (1 / 2 : ℝ) * (W ⋆ₘ (fun y ↦ f y + α * η y)) x * (f x + α * η x) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hε_pos) fun α hα ↦ by
      have hHVα : Integrable (fun x ↦ H (f x + α * η x) + V x * (f x + α * η x)) :=
        (hH_int_near α hα).add (hV_int α)
      change ∫ x, ((H (f x + α * η x) + V x * (f x + α * η x)) + _) = _
      rw [integral_add hHVα (hW_step α).1, integral_add (hH_int_near α hα) (hV_int α)]
  have hHV' : Integrable (fun x ↦ H' (f x) * η x + V x * η x) := hH'_int.add hVη
  have hval : (∫ x, H' (f x) * η x) + (∫ x, V x * η x) + (∫ x, (W ⋆ₘ f) x * η x) =
      ∫ x, η x * aggDiffVarDeriv H' V W f x := by
    rw [← integral_add hH'_int hVη, ← integral_add hHV' hWfη]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [aggDiffVarDeriv]; ring)
  rw [← hval]; exact ((hH_deriv.add hV_deriv).add hW_deriv).congr_of_eventuallyEq hsum_eq

/-- Symmetry of the aggregation-diffusion bilinear form. -/
theorem aggDiffBilinear_symm (f φ ψ : ℝ^(d) → ℝ) :
    aggDiffBilinear f φ ψ = aggDiffBilinear f ψ φ := by simp only [aggDiffBilinear, real_inner_comm]

/-- Negative semidefiniteness of `aggDiffBilinear` for nonnegative densities `f`. -/
theorem aggDiffBilinear_nonpos {f : ℝ^(d) → ℝ} (hf : ∀ x, 0 ≤ f x) (φ : ℝ^(d) → ℝ) :
    aggDiffBilinear f φ φ ≤ 0 := by
  rw [aggDiffBilinear, neg_nonpos]
  exact integral_nonneg fun x ↦ mul_nonneg real_inner_self_nonneg (hf x)

/-- `aggDiffBilinear f` satisfies `IsNegSemiDefBilinearForm` whenever `0 ≤ f`. -/
theorem aggDiffBilinear_isNegSemiDef {f : ℝ^(d) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    IsNegSemiDefBilinearForm (aggDiffBilinear f) := aggDiffBilinear_nonpos hf

/-- On compactly supported `C¹` functions, `aggDiffBilinear f` is symmetric bilinear. -/
theorem aggDiffBilinear_isSymmetricBilinearFormOn {f : ℝ^(d) → ℝ} (hf : Continuous f) :
    IsSymmetricBilinearFormOn {φ : ℝ^(d) → ℝ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ}
      (aggDiffBilinear f) := by
  refine ⟨fun φ _ ψ _ ↦ aggDiffBilinear_symm f φ ψ, fun a φ₁ hφ₁ φ₂ hφ₂ ψ hψ ↦ ?_⟩
  have h_int : ∀ φ : ℝ^(d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x ↦ ⟪gradient φ x, gradient ψ x⟫_ℝ * f x) := fun φ hφ hφc ↦
    (((hφ.continuous_gradient one_ne_zero).inner
      (hψ.1.continuous_gradient one_ne_zero)).mul hf).integrable_of_hasCompactSupport
        (hφc.gradient.mono' fun x hx ↦ by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hgrad : ∀ x, gradient (fun y ↦ a * φ₁ y + φ₂ y) x =
      a • gradient φ₁ x + gradient φ₂ x := fun x ↦ by
    change gradient (a • φ₁ + φ₂) x = _
    rw [TauCeti.gradient_add ((hφ₁.1.differentiable one_ne_zero x).const_smul a)
      (hφ₂.1.differentiable one_ne_zero x), TauCeti.gradient_const_smul, conj_trivial]
  simp only [aggDiffBilinear, hgrad, inner_add_left, real_inner_smul_left, add_mul, mul_assoc]
  rw [integral_add ((h_int φ₁ hφ₁.1 hφ₁.2).const_mul a) (h_int φ₂ hφ₂.1 hφ₂.2),
    integral_const_mul]; ring

/-- Bilinear-form identification `B_A[f](φ, δE_A / δf) = ∫ ⟪∇φ, f U_A[f]⟫`. -/
theorem aggDiffBilinear_eq_inner_grad_velocity (H' : ℝ → ℝ) (V W : ℝ^(d) → ℝ)
    (f : ℝ → ℝ^(d) → ℝ) (t : ℝ) (φ : ℝ^(d) → ℝ) :
    aggDiffBilinear (f t) φ (aggDiffVarDeriv H' V W (f t)) =
      ∫ x, ⟪gradient φ x, f t x • aggDiffVelocity H' V W f t x⟫_ℝ := by
  rw [aggDiffBilinear, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; simp only [aggDiffVelocity, smul_neg, inner_neg_right, real_inner_smul_right]; ring

/-- The aggregation-diffusion bilinear form annihilates constants (`δI_A / δf = 1`). -/
theorem aggDiffBilinear_const_left (f ψ : ℝ^(d) → ℝ) (c : ℝ) :
    aggDiffBilinear f (fun _ ↦ c) ψ = 0 := by simp [aggDiffBilinear]

/-- Simultaneous energy dissipation and mass conservation for aggregation-diffusion. -/
theorem aggDiff_dissipation_and_mass_conservation
    {H H' : ℝ → ℝ} {V W : ℝ^(d) → ℝ} {f : ℝ → ℝ^(d) → ℝ} {t : ℝ}
    (hf : IsContinuityPDE f (aggDiffVelocity H' V W)) (ht : 0 < t) (hf_nonneg : ∀ x, 0 ≤ f t x)
    (hE : HasDerivAt (fun s ↦ aggDiffEnergy H V W (f s))
      (∫ x, aggDiffVarDeriv H' V W (f t) x * deriv (fun s ↦ f s x) t) t)
    (hM : HasDerivAt (fun s ↦ aggDiffMass (f s)) (∫ x, (1 : ℝ) * deriv (fun s ↦ f s x) t) t)
    (hvarE : Differentiable ℝ (aggDiffVarDeriv H' V W (f t)))
    (hF : Differentiable ℝ (fun y ↦ f t y • aggDiffVelocity H' V W f t y))
    (hF_int : Integrable (fun x ↦ f t x • aggDiffVelocity H' V W f t x))
    (hDF_int : Integrable (fun x ↦ fderiv ℝ (fun y ↦ f t y • aggDiffVelocity H' V W f t y) x))
    (hvarEF : Integrable
      (fun x ↦ aggDiffVarDeriv H' V W (f t) x • (f t x • aggDiffVelocity H' V W f t x)))
    (hvarEDF : Integrable (fun x ↦ aggDiffVarDeriv H' V W (f t) x •
      fderiv ℝ (fun y ↦ f t y • aggDiffVelocity H' V W f t y) x))
    (hgradVarEF : Integrable (fun x ↦
      ‖gradient (aggDiffVarDeriv H' V W (f t)) x‖ * ‖f t x • aggDiffVelocity H' V W f t x‖)) :
    deriv (fun s ↦ aggDiffEnergy H V W (f s)) t ≤ 0 ∧ deriv (fun s ↦ aggDiffMass (f s)) t = 0 :=
  ⟨continuum_energy_dissipation_of_bilinear
      (E := fun g s ↦ aggDiffEnergy H V W (g s)) (varE := fun s ↦ aggDiffVarDeriv H' V W (f s))
      (B := aggDiffBilinear (f t)) hf ht hE hvarE hF hvarEF hvarEDF hgradVarEF
      (aggDiffBilinear_eq_inner_grad_velocity H' V W f t _)
      (aggDiffBilinear_isNegSemiDef hf_nonneg),
   continuum_invariant_conservation_of_bilinear
      (I := fun g s ↦ aggDiffMass (g s)) (varE := fun s ↦ aggDiffVarDeriv H' V W (f s))
      (varI := fun _ _ ↦ (1 : ℝ)) (B := aggDiffBilinear (f t)) hf ht hM (differentiable_const 1)
      hF (by simpa using hF_int) (by simpa using hDF_int) (by simp)
      (aggDiffBilinear_eq_inner_grad_velocity H' V W f t (fun _ ↦ 1))
      (aggDiffBilinear_const_left (f t) _ 1)⟩

end AggregationDiffusion

/-! ### 4. Landau Collision Kernel and Landau Equation -/

/-- The `d × d` Landau collision kernel `A_{ij}(x) = C ‖x‖^γ (‖x‖² δ_{ij} - x_i x_j)`. -/
noncomputable def landauKernelMatrix (C γ : ℝ) (x : ℝ^(d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ C * ‖x‖ ^ γ * (‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j)

/-- Entrywise expansion of `landauKernelMatrix`. -/
@[simp, grind =]
theorem landauKernelMatrix_apply (C γ : ℝ) (x : ℝ^(d)) (i j : Fin d) :
    landauKernelMatrix C γ x i j =
      C * ‖x‖ ^ γ * (‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j) := rfl

/-- The Landau collision kernel vanishes at the origin. -/
@[simp]
theorem landauKernelMatrix_zero (C γ : ℝ) : landauKernelMatrix C γ (0 : ℝ^(d)) = 0 := by
  ext i j; simp [landauKernelMatrix]

/-- Evenness of the Landau collision kernel: `A(-x) = A(x)`. -/
@[simp]
theorem landauKernelMatrix_neg (C γ : ℝ) (x : ℝ^(d)) :
    landauKernelMatrix C γ (-x) = landauKernelMatrix C γ x := by
  ext i j; simp [landauKernelMatrix]

/-- Symmetry of the Landau collision kernel matrix: `A(x)ᵀ = A(x)`. -/
theorem landauKernelMatrix_isSymm (C γ : ℝ) (x : ℝ^(d)) : (landauKernelMatrix C γ x).IsSymm := by
  ext i j; simp only [transpose_apply, landauKernelMatrix_apply, eq_comm, mul_comm (x j) (x i)]

/-- Hermitian property of the real symmetric Landau collision kernel matrix. -/
theorem landauKernelMatrix_isHermitian (C γ : ℝ) (x : ℝ^(d)) :
    (landauKernelMatrix C γ x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (landauKernelMatrix_isSymm C γ x)

/-- Bilinear inner-product identity `⟪u, A(x) v⟫ = C ‖x‖^γ (‖x‖² ⟪u, v⟫ - ⟪u, x⟫ ⟪v, x⟫)`. -/
theorem inner_toEuclideanLin_landauKernelMatrix (C γ : ℝ) (x u v : ℝ^(d)) :
    ⟪u, (landauKernelMatrix C γ x).toEuclideanLin v⟫_ℝ =
      C * ‖x‖ ^ γ * (‖x‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ) := by
  have hinner (a b : ℝ^(d)) : ∑ i : Fin d, b i * a i = ⟪a, b⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  have hcoord (i : Fin d) : (landauKernelMatrix C γ x).toEuclideanLin v i =
      C * ‖x‖ ^ γ * (‖x‖ ^ 2 * v i - x i * ⟪v, x⟫_ℝ) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    have hsum :
        ∑ j : Fin d, C * ‖x‖ ^ γ * (‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j) * v j =
          C * ‖x‖ ^ γ * (‖x‖ ^ 2 * (∑ j : Fin d, (if i = j then 1 else 0) * v j) -
            x i * ∑ j : Fin d, x j * v j) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
    simpa [landauKernelMatrix_apply, hinner v x] using hsum
  rw [PiLp.inner_apply]
  have hpt (i : Fin d) : ⟪u i, (landauKernelMatrix C γ x).toEuclideanLin v i⟫_ℝ =
      C * ‖x‖ ^ γ * (‖x‖ ^ 2 * (v i * u i) - (x i * u i) * ⟪v, x⟫_ℝ) := by
    rw [hcoord i, RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hinner u v, hinner u x]

/-- Nonnegativity of `⟪v, A(x) v⟫` for `C ≥ 0` via Cauchy-Schwarz `⟪v, x⟫² ≤ ‖v‖² ‖x‖²`. -/
theorem inner_toEuclideanLin_landauKernelMatrix_self_nonneg {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    (x v : ℝ^(d)) : 0 ≤ ⟪v, (landauKernelMatrix C γ x).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_landauKernelMatrix, real_inner_self_eq_norm_sq]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs] at h2
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg x) γ))
    (sub_nonneg.mpr (by nlinarith))

/-- Radial kernel annihilation on `ℝ^d`: `A(x) x = 0`. -/
@[simp]
theorem landauKernelMatrix_toEuclideanLin_self (C γ : ℝ) (x : ℝ^(d)) :
    (landauKernelMatrix C γ x).toEuclideanLin x = 0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_toEuclideanLin_landauKernelMatrix, real_inner_self_eq_norm_sq, inner_zero_right]; ring

/-- Right annihilation `A(x) *ᵥ x = 0`. -/
@[simp]
theorem landauKernelMatrix_mulVec_self (C γ : ℝ) (x : ℝ^(d)) :
    landauKernelMatrix C γ x *ᵥ WithLp.ofLp x = 0 := by
  simpa [Matrix.toLpLin_apply] using
    congrArg WithLp.ofLp (landauKernelMatrix_toEuclideanLin_self C γ x)

/-- Left annihilation `x ᵥ* A(x) = 0`. -/
@[simp]
theorem vecMul_landauKernelMatrix_self (C γ : ℝ) (x : ℝ^(d)) :
    WithLp.ofLp x ᵥ* landauKernelMatrix C γ x = 0 := by
  rw [← mulVec_transpose, (landauKernelMatrix_isSymm C γ x).eq, landauKernelMatrix_mulVec_self]

/-- Positive semidefiniteness of the Landau collision kernel matrix for `C ≥ 0`. -/
theorem landauKernelMatrix_posSemidef {C : ℝ} (hC : 0 ≤ C) (γ : ℝ) (x : ℝ^(d)) :
    (landauKernelMatrix C γ x).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  exact ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (landauKernelMatrix_isHermitian C γ x),
    fun v ↦ by simpa [real_inner_comm] using
      inner_toEuclideanLin_landauKernelMatrix_self_nonneg hC γ x v⟩

/-- Boltzmann entropy functional `E_L[f] = ∫ f log f dx`. -/
noncomputable def landauEnergy (f : ℝ^(d) → ℝ) : ℝ := ∫ x, f x * Real.log (f x)

/-- Variational derivative `δE_L / δf = log f + 1` of the Boltzmann entropy. -/
noncomputable def landauVarDeriv (f : ℝ^(d) → ℝ) (x : ℝ^(d)) : ℝ := Real.log (f x) + 1

/-- Adding the constant `1` leaves `gradient (landauVarDeriv f) = gradient (log ∘ f)`. -/
theorem gradient_landauVarDeriv (f : ℝ^(d) → ℝ) (x : ℝ^(d)) :
    gradient (landauVarDeriv f) x = gradient (fun y ↦ Real.log (f y)) x := by
  change gradient (fun y ↦ Real.log (f y) + 1) x = _; rw [gradient, gradient, fderiv_add_const]

/-- Velocity field `U_L[f]` for the Landau equation. -/
noncomputable def landauVelocity (C γ : ℝ) (f : ℝ → ℝ^(d) → ℝ) (t : ℝ) (x : ℝ^(d)) : ℝ^(d) :=
  -∫ y, f t y • (landauKernelMatrix C γ (x - y)).toEuclideanLin
    (gradient (landauVarDeriv (f t)) x - gradient (landauVarDeriv (f t)) y)

/-- Momentum vector functional `P[f] = ∫ f(x) x dx`. -/
noncomputable def landauMomentum (f : ℝ^(d) → ℝ) : ℝ^(d) := ∫ x, f x • x

/-- `k`-th coordinate of momentum `P_k[f] = ∫ f(x) x_k dx`. -/
noncomputable def landauMomentumComp (k : Fin d) (f : ℝ^(d) → ℝ) : ℝ := ∫ x, f x * x k

/-- Coordinate evaluation of `landauMomentum` coincides with `landauMomentumComp`. -/
theorem landauMomentum_apply {f : ℝ^(d) → ℝ} (hf : Integrable (fun x ↦ f x • x)) (k : Fin d) :
    landauMomentum f k = landauMomentumComp k f := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj k : ℝ^(d) →L[ℝ] ℝ) hf
  simpa [landauMomentum, landauMomentumComp, PiLp.proj_apply, smul_eq_mul] using h.symm

/-- Kinetic energy functional `K[f] = (1 / 2) ∫ f(x) ‖x‖² dx`. -/
noncomputable def landauKineticEnergy (f : ℝ^(d) → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ x, f x * ‖x‖ ^ 2

/-- Pairwise collision integrand appearing in the Landau bilinear form. -/
noncomputable def landauBilinearIntegrand (C γ : ℝ) (f φ ψ : ℝ^(d) → ℝ) (p : ℝ^(d) × ℝ^(d)) : ℝ :=
  ⟪gradient φ p.1, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
    (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ * (f p.1 * f p.2)

/-- Entrywise expansion of `landauBilinearIntegrand`. -/
@[simp, grind =]
theorem landauBilinearIntegrand_apply (C γ : ℝ) (f φ ψ : ℝ^(d) → ℝ) (p : ℝ^(d) × ℝ^(d)) :
    landauBilinearIntegrand C γ f φ ψ p =
      ⟪gradient φ p.1, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
        (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ * (f p.1 * f p.2) := rfl

/-- Continuum Landau bilinear form
`B_L[f](φ, ψ) = -∬ ⟪∇φ(x), A(x - y) (∇ψ(x) - ∇ψ(y))⟫ f(x) f(y) dx dy`. -/
noncomputable def landauBilinear (C γ : ℝ) (f φ ψ : ℝ^(d) → ℝ) : ℝ :=
  -∫ p, landauBilinearIntegrand C γ f φ ψ p

/-- Symmetrized negative-half representation of `landauBilinear` via `A(-z) = A(z)` and Fubini. -/
theorem landauBilinear_eq_neg_half_symm (C γ : ℝ) {f φ ψ : ℝ^(d) → ℝ}
    (hint : Integrable (landauBilinearIntegrand C γ f φ ψ)) :
    landauBilinear C γ f φ ψ =
      -(1 / 2 : ℝ) * ∫ p : ℝ^(d) × ℝ^(d),
        ⟪gradient φ p.1 - gradient φ p.2, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
          (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ * (f p.1 * f p.2) := by
  let g₁ := landauBilinearIntegrand C γ f φ ψ
  let g₂ : ℝ^(d) × ℝ^(d) → ℝ := fun p ↦
    ⟪gradient φ p.2, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
      (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ * (f p.1 * f p.2)
  have hg₂_eq : g₂ = fun p ↦ -g₁ p.swap := funext fun p ↦ by
    have hA : landauKernelMatrix C γ (p.2 - p.1) = landauKernelMatrix C γ (p.1 - p.2) := by
      simpa [neg_sub] using landauKernelMatrix_neg C γ (p.1 - p.2)
    have hsub : gradient ψ p.2 - gradient ψ p.1 = -(gradient ψ p.1 - gradient ψ p.2) := by abel
    simp only [g₁, g₂, landauBilinearIntegrand_apply, Prod.swap, hA, hsub, map_neg,
      inner_neg_right, neg_mul, neg_neg, mul_comm (f p.2) (f p.1)]
  have hint_prod : Integrable g₁ (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hg₂_int : Integrable g₂ := by rw [hg₂_eq, Measure.volume_eq_prod]; exact hint_prod.swap.neg
  have hg₂_val : ∫ p, g₂ p = -∫ p, g₁ p := by
    rw [hg₂_eq, integral_neg, Measure.volume_eq_prod]
    change -∫ p, (g₁ ∘ Prod.swap) p ∂(volume.prod volume) = -∫ p, g₁ p ∂(volume.prod volume)
    rw [integral_prod _ hint_prod.swap]; simp only [Function.comp_apply, Prod.swap]
    rw [← integral_prod_symm _ hint_prod]
  have hdiff (p : ℝ^(d) × ℝ^(d)) :
      ⟪gradient φ p.1 - gradient φ p.2, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
        (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ * (f p.1 * f p.2) = g₁ p - g₂ p := by
    simp only [g₁, g₂, landauBilinearIntegrand_apply, inner_sub_left, sub_mul]
  simp_rw [hdiff]; rw [integral_sub hint hg₂_int, hg₂_val]
  change -∫ p, g₁ p = -(1 / 2 : ℝ) * ((∫ p, g₁ p) - -(∫ p, g₁ p)); ring

/-- Symmetry of the Landau bilinear form under product integrability of both pairings. -/
theorem landauBilinear_symm (C γ : ℝ) {f φ ψ : ℝ^(d) → ℝ}
    (hint₁ : Integrable (landauBilinearIntegrand C γ f φ ψ))
    (hint₂ : Integrable (landauBilinearIntegrand C γ f ψ φ)) :
    landauBilinear C γ f φ ψ = landauBilinear C γ f ψ φ := by
  rw [landauBilinear_eq_neg_half_symm C γ hint₁, landauBilinear_eq_neg_half_symm C γ hint₂]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr (landauKernelMatrix_isHermitian C γ (p.1 - p.2)),
    real_inner_comm]

/-- Negative semidefiniteness of `landauBilinear` for `C ≥ 0` and nonnegative densities `f`. -/
theorem landauBilinear_nonpos {C : ℝ} (hC : 0 ≤ C) (γ : ℝ) {f : ℝ^(d) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (φ : ℝ^(d) → ℝ) : landauBilinear C γ f φ φ ≤ 0 := by
  by_cases hint : Integrable (landauBilinearIntegrand C γ f φ φ)
  · rw [landauBilinear_eq_neg_half_symm C γ hint]
    have hnn := integral_nonneg (μ := volume) fun p : ℝ^(d) × ℝ^(d) ↦ mul_nonneg
      (inner_toEuclideanLin_landauKernelMatrix_self_nonneg hC γ (p.1 - p.2)
        (gradient φ p.1 - gradient φ p.2)) (mul_nonneg (hf p.1) (hf p.2))
    linarith
  · rw [landauBilinear, integral_undef hint, neg_zero]

/-- `landauBilinear C γ f` satisfies `IsNegSemiDefBilinearForm` whenever `0 ≤ C` and `0 ≤ f`. -/
theorem landauBilinear_isNegSemiDef {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    {f : ℝ^(d) → ℝ} (hf : ∀ x, 0 ≤ f x) : IsNegSemiDefBilinearForm (landauBilinear C γ f) :=
  landauBilinear_nonpos hC γ hf

/-- Bilinear-form identification `B_L[f](φ, δE_L / δf) = ∫ ⟪∇φ, f U_L[f]⟫`. -/
theorem landauBilinear_eq_inner_grad_velocity (C γ : ℝ) {f : ℝ → ℝ^(d) → ℝ} {t : ℝ} {φ : ℝ^(d) → ℝ}
    (h_inner : ∀ x, Integrable (fun y ↦ f t y • (landauKernelMatrix C γ (x - y)).toEuclideanLin
      (gradient (landauVarDeriv (f t)) x - gradient (landauVarDeriv (f t)) y)))
    (h_prod : Integrable (landauBilinearIntegrand C γ (f t) φ (landauVarDeriv (f t)))) :
    landauBilinear C γ (f t) φ (landauVarDeriv (f t)) =
      ∫ x, ⟪gradient φ x, f t x • landauVelocity C γ f t x⟫_ℝ := by
  have h_prod' : Integrable (landauBilinearIntegrand C γ (f t) φ (landauVarDeriv (f t)))
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [landauBilinear, Measure.volume_eq_prod, integral_prod _ h_prod', ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (gradient φ x)) (h_inner x)
  simp only [landauVelocity, smul_neg, inner_neg_right, real_inner_smul_right]; rw [neg_inj]
  have hstep : ⟪gradient φ x, ∫ y, f t y • (landauKernelMatrix C γ (x - y)).toEuclideanLin
      (gradient (landauVarDeriv (f t)) x - gradient (landauVarDeriv (f t)) y)⟫_ℝ =
      ∫ y, ⟪gradient φ x, (landauKernelMatrix C γ (x - y)).toEuclideanLin
        (gradient (landauVarDeriv (f t)) x - gradient (landauVarDeriv (f t)) y)⟫_ℝ * f t y := by
    simpa [innerSL_apply_apply, real_inner_smul_right, mul_comm] using hcomm.symm
  rw [hstep, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only [landauBilinearIntegrand_apply]; ring)

private lemma gradient_coord (k : Fin d) (x : ℝ^(d)) :
    gradient (fun y : ℝ^(d) ↦ y k) x = EuclideanSpace.single k 1 := by
  let p : ℝ^(d) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hL : InnerProductSpace.toDual ℝ ℝ^(d) (EuclideanSpace.single k 1) = p := by
    ext v; simp [p, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      PiLp.proj_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hL.symm ▸ p.hasFDerivAt)).gradient

private lemma gradient_half_norm_sq (x : ℝ^(d)) :
    gradient (fun y : ℝ^(d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  simpa using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x

/-- The Landau bilinear form annihilates constants (`δI / δf = 1`). -/
theorem landauBilinear_const_left (C γ : ℝ) (f ψ : ℝ^(d) → ℝ) (c : ℝ) :
    landauBilinear C γ f (fun _ ↦ c) ψ = 0 := by simp [landauBilinear]

/-- The Landau bilinear form annihilates coordinate functions (`δP_k / δf = x_k`). -/
theorem landauBilinear_coord_left (C γ : ℝ) (f ψ : ℝ^(d) → ℝ) (k : Fin d) :
    landauBilinear C γ f (fun x ↦ x k) ψ = 0 := by
  by_cases hint : Integrable (landauBilinearIntegrand C γ f (fun x ↦ x k) ψ)
  · rw [landauBilinear_eq_neg_half_symm C γ hint]; simp [gradient_coord]
  · rw [landauBilinear, integral_undef hint, neg_zero]

/-- The Landau bilinear form annihilates `x ↦ (1 / 2) * ‖x‖²` via `A(x - y) (x - y) = 0`. -/
theorem landauBilinear_half_norm_sq_left (C γ : ℝ) (f ψ : ℝ^(d) → ℝ) :
    landauBilinear C γ f (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ψ = 0 := by
  by_cases hint : Integrable (landauBilinearIntegrand C γ f (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ψ)
  · rw [landauBilinear_eq_neg_half_symm C γ hint]
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_))
    dsimp only; rw [Pi.zero_apply, gradient_half_norm_sq, gradient_half_norm_sq,
      ← Matrix.isSymmetric_toEuclideanLin_iff.mpr (landauKernelMatrix_isHermitian C γ _),
      landauKernelMatrix_toEuclideanLin_self, inner_zero_left, zero_mul]
  · rw [landauBilinear, integral_undef hint, neg_zero]

/-- Mass (`1`), momentum (`x k`), and kinetic energy (`‖x‖² / 2`) lie in the left kernel of
`landauBilinear`. -/
theorem landauBilinear_invariants_zero (C γ : ℝ) (f ψ : ℝ^(d) → ℝ) :
    landauBilinear C γ f (fun _ ↦ 1) ψ = 0 ∧
      (∀ k : Fin d, landauBilinear C γ f (fun x ↦ x k) ψ = 0) ∧
      landauBilinear C γ f (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ψ = 0 :=
  ⟨landauBilinear_const_left C γ f ψ 1, landauBilinear_coord_left C γ f ψ,
    landauBilinear_half_norm_sq_left C γ f ψ⟩

/-- Simultaneous Boltzmann entropy dissipation and conservation of mass, momentum, and kinetic
energy for the Landau equation via the bilinear-form lemma. -/
theorem landau_dissipation_and_invariants_conservation {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    {f : ℝ → ℝ^(d) → ℝ} {t : ℝ} (hf : IsContinuityPDE f (landauVelocity C γ)) (ht : 0 < t)
    (hf_nonneg : ∀ x, 0 ≤ f t x)
    (hE : HasDerivAt (fun s ↦ landauEnergy (f s))
      (∫ x, landauVarDeriv (f t) x * deriv (fun s ↦ f s x) t) t)
    (hM : HasDerivAt (fun s ↦ aggDiffMass (f s)) (∫ x, (1 : ℝ) * deriv (fun s ↦ f s x) t) t)
    (hP : ∀ k : Fin d, HasDerivAt (fun s ↦ landauMomentumComp k (f s))
      (∫ x, x k * deriv (fun s ↦ f s x) t) t)
    (hK : HasDerivAt (fun s ↦ landauKineticEnergy (f s))
      (∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2) * deriv (fun s ↦ f s x) t) t)
    (hvarE : Differentiable ℝ (landauVarDeriv (f t)))
    (hF : Differentiable ℝ (fun y ↦ f t y • landauVelocity C γ f t y))
    (hF_int : Integrable (fun x ↦ f t x • landauVelocity C γ f t x))
    (hDF_int : Integrable (fun x ↦ fderiv ℝ (fun y ↦ f t y • landauVelocity C γ f t y) x))
    (hvarEF : Integrable (fun x ↦ landauVarDeriv (f t) x • (f t x • landauVelocity C γ f t x)))
    (hvarEDF : Integrable (fun x ↦ landauVarDeriv (f t) x •
      fderiv ℝ (fun y ↦ f t y • landauVelocity C γ f t y) x))
    (hgradVarEF : Integrable (fun x ↦
      ‖gradient (landauVarDeriv (f t)) x‖ * ‖f t x • landauVelocity C γ f t x‖))
    (hPF : ∀ k : Fin d, Integrable (fun x ↦ x k • (f t x • landauVelocity C γ f t x)))
    (hPDF : ∀ k : Fin d, Integrable (fun x ↦
      x k • fderiv ℝ (fun y ↦ f t y • landauVelocity C γ f t y) x))
    (hKF : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2) • (f t x • landauVelocity C γ f t x)))
    (hKDF : Integrable (fun x ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2) •
      fderiv ℝ (fun y ↦ f t y • landauVelocity C γ f t y) x))
    (hgradKF : Integrable (fun x ↦ ‖x‖ * ‖f t x • landauVelocity C γ f t x‖))
    (h_inner : ∀ x, Integrable (fun y ↦ f t y • (landauKernelMatrix C γ (x - y)).toEuclideanLin
      (gradient (landauVarDeriv (f t)) x - gradient (landauVarDeriv (f t)) y)))
    (h_prod_E : Integrable
      (landauBilinearIntegrand C γ (f t) (landauVarDeriv (f t)) (landauVarDeriv (f t))))
    (h_prod_P : ∀ k : Fin d, Integrable
      (landauBilinearIntegrand C γ (f t) (fun x ↦ x k) (landauVarDeriv (f t))))
    (h_prod_K : Integrable (landauBilinearIntegrand C γ (f t)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (landauVarDeriv (f t)))) :
    deriv (fun s ↦ landauEnergy (f s)) t ≤ 0 ∧ deriv (fun s ↦ aggDiffMass (f s)) t = 0 ∧
      (∀ k : Fin d, deriv (fun s ↦ landauMomentumComp k (f s)) t = 0) ∧
      deriv (fun s ↦ landauKineticEnergy (f s)) t = 0 := by
  obtain ⟨hinvM, hinvP, hinvK⟩ := landauBilinear_invariants_zero C γ (f t) (landauVarDeriv (f t))
  refine ⟨continuum_energy_dissipation_of_bilinear
      (E := fun g s ↦ landauEnergy (g s)) (varE := fun s ↦ landauVarDeriv (f s))
      (B := landauBilinear C γ (f t)) hf ht hE hvarE hF hvarEF hvarEDF hgradVarEF
      (landauBilinear_eq_inner_grad_velocity C γ h_inner h_prod_E)
      (landauBilinear_isNegSemiDef hC γ hf_nonneg), ?_, fun k ↦ ?_, ?_⟩
  · have h_prod_M : Integrable
        (landauBilinearIntegrand C γ (f t) (fun _ ↦ (1 : ℝ)) (landauVarDeriv (f t))) := by
      have h0 : landauBilinearIntegrand C γ (f t) (fun _ ↦ (1 : ℝ)) (landauVarDeriv (f t)) = 0 :=
        funext fun p ↦ by simp
      rw [h0]; exact integrable_zero _ _ _
    exact continuum_invariant_conservation_of_bilinear
      (I := fun g s ↦ aggDiffMass (g s)) (varE := fun s ↦ landauVarDeriv (f s))
      (varI := fun _ _ ↦ (1 : ℝ)) (B := landauBilinear C γ (f t)) hf ht hM (differentiable_const 1)
      hF (by simpa using hF_int) (by simpa using hDF_int) (by simp)
      (landauBilinear_eq_inner_grad_velocity C γ h_inner h_prod_M) hinvM
  · exact continuum_invariant_conservation_of_bilinear
      (I := fun g s ↦ landauMomentumComp k (g s)) (varE := fun s ↦ landauVarDeriv (f s))
      (varI := fun _ x ↦ x k) (B := landauBilinear C γ (f t)) hf ht (hP k)
      (EuclideanSpace.proj k : ℝ^(d) →L[ℝ] ℝ).differentiable hF (hPF k) (hPDF k)
      (by simpa [gradient_coord, EuclideanSpace.single, PiLp.norm_single] using hF_int.norm)
      (landauBilinear_eq_inner_grad_velocity C γ h_inner (h_prod_P k)) (hinvP k)
  · have hdiffK : Differentiable ℝ (fun x : ℝ^(d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := fun x ↦ by
      simpa using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x).differentiableAt
    exact continuum_invariant_conservation_of_bilinear
      (I := fun g s ↦ landauKineticEnergy (g s)) (varE := fun s ↦ landauVarDeriv (f s))
      (varI := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (B := landauBilinear C γ (f t)) hf ht hK
      hdiffK hF hKF hKDF (by simpa only [gradient_half_norm_sq] using hgradKF)
      (landauBilinear_eq_inner_grad_velocity C γ h_inner h_prod_K) hinvK

/-! ### 5. Non-Vacuity Sanity Witness -/

/-- Concrete `Fin 2` witness: the Landau kernel with `C = 1, γ = 0` at `(1, 0)` is nonzero,
symmetric, positive semidefinite, annihilates `(1, 0)`, and evaluates to `1` on `(0, 1)`. -/
theorem landauKernelMatrix_fin_two_witness :
    let x : ℝ^(2) := !₂[1, 0]
    let y : ℝ^(2) := !₂[0, 1]
    let A := landauKernelMatrix (d := 2) 1 0 x
    A ≠ 0 ∧ A.IsSymm ∧ A.PosSemidef ∧ A *ᵥ WithLp.ofLp x = 0 ∧ ⟪y, A.toEuclideanLin y⟫_ℝ = 1 := by
  intro x y A
  have hnorm (v : ℝ^(2)) (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hx : ‖x‖ = 1 :=
    hnorm x (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x])
  have hy : ‖y‖ = 1 :=
    hnorm y (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [y])
  have hxy : ⟪y, x⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x, y]
  have hAne : A ≠ 0 := fun h ↦ by
    have h11 : A 1 1 = 0 := by simpa using congrFun (congrFun h 1) 1
    simp [A, landauKernelMatrix_apply, hx, x] at h11
  refine ⟨hAne, landauKernelMatrix_isSymm 1 0 x, landauKernelMatrix_posSemidef zero_le_one 0 x,
    landauKernelMatrix_mulVec_self 1 0 x, ?_⟩
  rw [inner_toEuclideanLin_landauKernelMatrix, real_inner_self_eq_norm_sq, hx, hy, hxy]; norm_num

end Papers.arxiv_2407_00533
