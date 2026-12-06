module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Lou, Shigeng Sun, Jorge Nocedal,
   "Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design",
   arXiv:2401.15007v2, https://arxiv.org/abs/2401.15007v2, DOI: https://doi.org/10.1137/24m1632279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2401_15007.NoiseEstimation
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Acoustic Horn Robust Design and Analytical Sample-Approximation Gradients

Formalization under standard Lean axioms of the two-dimensional complex Helmholtz operator (built on
`Laplacian.laplacian`), plane-wave dispersion solutions, inlet acoustic efficiency functionals,
robust and finite-batch sample-approximation objectives (over bound-constrained boxes
`Convex.euclideanBox` and canonical sample estimators `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.unbiasedSampleVariance`, and `ProbabilityTheory.unbiasedSampleStdDev`), and
analytical gradient formulas from Yuchen Lou, Shigeng Sun, and Jorge Nocedal, *Design Guidelines for
Noise-Tolerant Optimization with Applications in Robust Design* (`arXiv:2401.15007v2`).

## Main declarations

- **2D Helmholtz operator and robust design objectives**: `helmholtz2DOp`,
  `helmholtz2DOp_eq_coord_second_deriv`, `IsHelmholtz2DSol`, `isHelmholtz2DSol_planeWave`,
  `hornEfficiency`, `hornEfficiencyComplex`, `hornEfficiencyComplex_ofReal`, `robustDesignObj`,
  `batchSampleMean`, `batchSampleVar`, `noisyDesignObj`.
- **Analytical sample-approximation gradients and inlet chain rule**:
  `hasGradientAt_batchSampleMean`, `gradient_batchSampleMean`,
  `hasGradientAt_unbiasedSampleStdDev_batch`, `hasGradientAt_noisyDesignObj`, `paperInletSign`,
  `repairedInletSign`, `hornEfficiency_gradient_ne_paperInletSign_counterexample`,
  `hasGradientAt_integral_of_dominated_loc_of_lip`, `hasGradientAt_hornEfficiency`,
  `hasGradientAt_hornEfficiency_of_dominated_loc_of_lip`, `hasFDerivAt_hornEfficiencyComplex`.

## Source correspondence

Anchored to `siam_arxiv.tex` (`arXiv:2401.15007v2`):
- Section 3, Equations `(3.1)`–`(3.6)`: 2D complex Helmholtz operator and plane-wave solutions,
  bound-constrained feasible box (`Convex.euclideanBox`), inlet efficiency functional, robust
  design objective, and finite-batch sample approximations.
- Appendix A, Equations `(A.1)`–`(A.4)`: analytical gradients of the batch sample mean, sample
  standard deviation, noisy design objective, and inlet efficiency (see `README.md` for
  formalization notes on the sign-indicator threshold in `(A.4)`).
-/

public section

open MeasureTheory Filter Set
open scoped Topology BigOperators Gradient RealInnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2401_15007

/-! ### 1. 2D Complex Helmholtz Operator and Robust Design Objective -/

section HelmholtzAndDesignProblem

/-- Two-dimensional complex Helmholtz differential operator $(\nabla^2 u + \hat k^2 u)(x)$ on
`EuclideanSpace ℝ (Fin 2) → ℂ`, defined via the coordinate-invariant `Laplacian.laplacian`. -/
noncomputable def helmholtz2DOp (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Laplacian.laplacian u x + kHat ^ 2 * u x

theorem helmholtz2DOp_def (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    helmholtz2DOp kHat u = fun x ↦ Laplacian.laplacian u x + kHat ^ 2 * u x := by rfl

@[simp, grind =]
theorem helmholtz2DOp_apply (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtz2DOp kHat u x = Laplacian.laplacian u x + kHat ^ 2 * u x := by rfl

private lemma iteratedFDeriv_two_eq_second_dir_deriv {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 2 u) (x e : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 u x ![e, e] =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • e)) t) 0 := by
  have hu12 : ContDiff ℝ (1 + 1) u := hu
  obtain ⟨hu1, _, hu_fderiv⟩ := contDiff_succ_iff_fderiv.mp hu12
  have hu2 : Differentiable ℝ (fderiv ℝ u) := hu_fderiv.differentiable one_ne_zero
  have hderiv1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • e)) t) =
      fun t : ℝ ↦ fderiv ℝ u (x + t • e) e := funext fun t ↦ by
    have hline := ((hasDerivAt_id t).smul_const e).const_add x
    have hcomp := (hu1 (x + t • e)).hasFDerivAt.comp_hasDerivAt t hline
    rw [one_smul] at hcomp
    exact hcomp.deriv
  have hf : HasFDerivAt (fun y ↦ fderiv ℝ u y e)
      ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp x (hu2 x).hasFDerivAt
  have hcomp0 := hf.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, one_smul] at hcomp0
  have hcomp0' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • e) e)
      (fderiv ℝ (fderiv ℝ u) x e e) 0 := hcomp0
  rw [hderiv1, hcomp0'.deriv, iteratedFDeriv_two_apply]
  simp

/-- Coordinate-derivative representation of `helmholtz2DOp`: for any $C^2$ field `u`,
`helmholtz2DOp kHat u x` equals the sum of the second directional derivatives along the standard
orthonormal basis vectors `EuclideanSpace.single 0 1` and `EuclideanSpace.single 1 1` plus
`kHat ^ 2 * u x`. -/
theorem helmholtz2DOp_eq_coord_second_deriv (kHat : ℂ) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtz2DOp kHat u x =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single 0 1)) t) 0 +
        deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single 1 1)) t) 0 +
        kHat ^ 2 * u x := by
  have hlap := congr_fun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [helmholtz2DOp_apply, hlap, Fin.sum_univ_two]
  have hb0 : (EuclideanSpace.basisFun (Fin 2) ℝ) 0 = EuclideanSpace.single 0 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have hb1 : (EuclideanSpace.basisFun (Fin 2) ℝ) 1 = EuclideanSpace.single 1 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb0, hb1, iteratedFDeriv_two_eq_second_dir_deriv hu,
    iteratedFDeriv_two_eq_second_dir_deriv hu]

/-- Classical $C^2$ solution predicate for the 2D complex Helmholtz equation
$\nabla^2 u + \hat k^2 u = 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
def IsHelmholtz2DSol (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin 2), helmholtz2DOp kHat u x = 0

theorem isHelmholtz2DSol_def (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsHelmholtz2DSol kHat u =
      (ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin 2), helmholtz2DOp kHat u x = 0) := by rfl

@[simp, grind =]
theorem isHelmholtz2DSol_iff (kHat : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsHelmholtz2DSol kHat u ↔
      ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin 2), helmholtz2DOp kHat u x = 0 := Iff.rfl

private lemma second_dir_deriv_planeWave (c₀ α : ℂ) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Complex.exp (c₀ + α * (s : ℂ))) t) 0 =
      α ^ 2 * Complex.exp c₀ := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (c₀ + α * (s : ℂ)))
      (Complex.exp (c₀ + α * (t : ℂ)) * α) t := fun t ↦ by
    have hofR : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ + α * (s : ℂ)) α t := by
      simpa using (hofR.const_mul α).const_add c₀
    exact hlin.cexp
  have hderiv1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Complex.exp (c₀ + α * (s : ℂ))) t) =
      fun t : ℝ ↦ Complex.exp (c₀ + α * (t : ℂ)) * α := funext fun t ↦ (h1 t).deriv
  rw [hderiv1, ((h1 0).mul_const α).deriv]
  simp [sq, mul_comm, mul_left_comm]

/-- Every 2D plane wave $u(x) = \exp(i (k_1 x_0 + k_2 x_1))$ satisfying the dispersion relation
$k_1^2 + k_2^2 = \hat k^2$ is a smooth solution of the 2D complex Helmholtz equation. -/
theorem isHelmholtz2DSol_planeWave {k₁ k₂ kHat : ℂ} (hk : k₁ ^ 2 + k₂ ^ 2 = kHat ^ 2) :
    IsHelmholtz2DSol kHat
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.I * k₁) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
      (Complex.I * k₂) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1))) = fun x ↦ Complex.exp (φ x) := by
    ext x; simp [φ, mul_add, mul_assoc, mul_left_comm]
  have hu_smooth : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1))) :=
    hu_eq ▸ Complex.contDiff_exp.comp φ.contDiff
  refine ⟨hu_smooth, fun x ↦ ?_⟩
  rw [helmholtz2DOp_eq_coord_second_deriv kHat hu_smooth x]
  change deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      Complex.exp (Complex.I * (k₁ * (x + s • e₀) 0 + k₂ * (x + s • e₀) 1))) t) 0 +
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      Complex.exp (Complex.I * (k₁ * (x + s • e₁) 0 + k₂ * (x + s • e₁) 1))) t) 0 +
    kHat ^ 2 * Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1)) = 0
  have he00 : e₀ 0 = 1 := by simp [e₀]
  have he01 : e₀ 1 = 0 := by simp [e₀]
  have he10 : e₁ 0 = 0 := by simp [e₁]
  have he11 : e₁ 1 = 1 := by simp [e₁]
  have hdir0 : (fun s : ℝ ↦
      Complex.exp (Complex.I * (k₁ * (x + s • e₀) 0 + k₂ * (x + s • e₀) 1))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1) +
        (Complex.I * k₁) * (s : ℂ)) := by
    ext s; congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he01, mul_one, mul_zero,
      add_zero]
    push_cast; ring
  have hdir1 : (fun s : ℝ ↦
      Complex.exp (Complex.I * (k₁ * (x + s • e₁) 0 + k₂ * (x + s • e₁) 1))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1) +
        (Complex.I * k₂) * (s : ℂ)) := by
    ext s; congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he10, he11, mul_one, mul_zero,
      add_zero]
    push_cast; ring
  rw [hdir0, hdir1, second_dir_deriv_planeWave, second_dir_deriv_planeWave]
  calc (Complex.I * k₁) ^ 2 * Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1)) +
        (Complex.I * k₂) ^ 2 * Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1)) +
        kHat ^ 2 * Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1))
      = (Complex.I ^ 2 * (k₁ ^ 2 + k₂ ^ 2) + kHat ^ 2) *
          Complex.exp (Complex.I * (k₁ * x 0 + k₂ * x 1)) := by ring
    _ = 0 := by rw [Complex.I_sq, hk]; ring

/-- Acoustic horn efficiency functional $s(b, \xi) = \left|\int_\Gamma u(b, \xi, t)\,d\mu_\Gamma(t)
- 1\right|$ for a real-valued inlet flux density `u`. -/
noncomputable def hornEfficiency {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ] (μΓ : Measure Γ)
    (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ) (b : EuclideanSpace ℝ (Fin n)) (ξ : Ξ) : ℝ :=
  |(∫ t, u b ξ t ∂μΓ) - 1|

theorem hornEfficiency_def {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ] (μΓ : Measure Γ)
    (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    hornEfficiency μΓ u b = fun ξ ↦ |(∫ t, u b ξ t ∂μΓ) - 1| := by rfl

@[simp, grind =] theorem hornEfficiency_apply {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ) (b : EuclideanSpace ℝ (Fin n))
    (ξ : Ξ) : hornEfficiency μΓ u b ξ = |(∫ t, u b ξ t ∂μΓ) - 1| := by rfl

/-- Complex-valued acoustic horn efficiency functional $s_{\mathbb{C}}(b, \xi) =
\left\|\int_\Gamma u(b, \xi, t)\,d\mu_\Gamma(t) - 1\right\|$ for a complex Helmholtz velocity
field `u`. -/
noncomputable def hornEfficiencyComplex {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℂ)
    (b : EuclideanSpace ℝ (Fin n)) (ξ : Ξ) : ℝ := ‖(∫ t, u b ξ t ∂μΓ) - 1‖

theorem hornEfficiencyComplex_def {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ] (μΓ : Measure Γ)
    (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℂ) (b : EuclideanSpace ℝ (Fin n)) :
    hornEfficiencyComplex μΓ u b = fun ξ ↦ ‖(∫ t, u b ξ t ∂μΓ) - 1‖ := by rfl

@[simp, grind =] theorem hornEfficiencyComplex_apply {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℂ) (b : EuclideanSpace ℝ (Fin n))
    (ξ : Ξ) : hornEfficiencyComplex μΓ u b ξ = ‖(∫ t, u b ξ t ∂μΓ) - 1‖ := by rfl

/-- Compatibility of `hornEfficiencyComplex` with `hornEfficiency` for real-valued inlet fields
embedded into `ℂ`. -/
theorem hornEfficiencyComplex_ofReal {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ] (μΓ : Measure Γ)
    (u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ) (b : EuclideanSpace ℝ (Fin n)) (ξ : Ξ) :
    hornEfficiencyComplex μΓ (fun b' ξ' t ↦ (u b' ξ' t : ℂ)) b ξ = hornEfficiency μΓ u b ξ := by
  simp only [hornEfficiencyComplex_apply, hornEfficiency_apply]
  have hint : (∫ t, (u b ξ t : ℂ) ∂μΓ) = ((∫ t, u b ξ t ∂μΓ : ℝ) : ℂ) :=
    Complex.ofRealLI.integral_comp_comm (u b ξ)
  rw [hint, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Robust acoustic design objective $f(b) = \mathbb{E}[s(b, \omega)] + 3\sqrt{\mathbb{V}[s(b,
\omega)]}$. -/
noncomputable def robustDesignObj {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μω : Measure Ω)
    (s : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ ω, s b ω ∂μω) + 3 * Real.sqrt (ProbabilityTheory.variance (s b) μω)

theorem robustDesignObj_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μω : Measure Ω)
    (s : EuclideanSpace ℝ (Fin n) → Ω → ℝ) : robustDesignObj μω s =
      fun b ↦ (∫ ω, s b ω ∂μω) + 3 * Real.sqrt (ProbabilityTheory.variance (s b) μω) := by rfl

@[simp, grind =] theorem robustDesignObj_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μω : Measure Ω) (s : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    robustDesignObj μω s b =
      (∫ ω, s b ω ∂μω) + 3 * Real.sqrt (ProbabilityTheory.variance (s b) μω) := by rfl

/-- Batch sample mean $\bar s(b, \Xi) = \frac{1}{N}\sum_{i=0}^{N-1} s(b, \xi_i)$, defined via
`ProbabilityTheory.sampleMean`. -/
noncomputable def batchSampleMean {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n))
    (batch : Fin N → Ξ) : ℝ := ProbabilityTheory.sampleMean (fun i ↦ s b (batch i))

theorem batchSampleMean_def {n N : ℕ} {Ξ : Type*} (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : batchSampleMean (N := N) s b =
      fun batch ↦ ProbabilityTheory.sampleMean (fun i ↦ s b (batch i)) := by rfl

@[simp, grind =] theorem batchSampleMean_apply {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n)) (batch : Fin N → Ξ) :
    batchSampleMean s b batch = ProbabilityTheory.sampleMean (fun i ↦ s b (batch i)) := by rfl

/-- Batch sample variance $S(b, \Xi)^2 = \frac{1}{N-1}\sum_{i=0}^{N-1} (s(b, \xi_i) - \bar s(b,
\Xi))^2$, defined via `ProbabilityTheory.unbiasedSampleVariance`. -/
noncomputable def batchSampleVar {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n))
    (batch : Fin N → Ξ) : ℝ := ProbabilityTheory.unbiasedSampleVariance (fun i ↦ s b (batch i))

theorem batchSampleVar_def {n N : ℕ} {Ξ : Type*} (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : batchSampleVar (N := N) s b =
      fun batch ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ s b (batch i)) := by rfl

@[simp, grind =] theorem batchSampleVar_apply {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n)) (batch : Fin N → Ξ) :
    batchSampleVar s b batch =
      ProbabilityTheory.unbiasedSampleVariance (fun i ↦ s b (batch i)) := by rfl

/-- Noisy batch approximation $\tilde f(b, \Xi) = \bar s(b, \Xi) + 3\sqrt{S(b, \Xi)^2}$ of the
robust design objective, defined via `batchSampleMean` and
`ProbabilityTheory.unbiasedSampleStdDev`. -/
noncomputable def noisyDesignObj {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n))
    (batch : Fin N → Ξ) : ℝ :=
  batchSampleMean s b batch + 3 * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b (batch i))

theorem noisyDesignObj_def {n N : ℕ} {Ξ : Type*} (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : noisyDesignObj (N := N) s b = fun batch ↦
      batchSampleMean s b batch +
        3 * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b (batch i)) := by rfl

@[simp, grind =] theorem noisyDesignObj_apply {n N : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (b : EuclideanSpace ℝ (Fin n)) (batch : Fin N → Ξ) :
    noisyDesignObj s b batch =
      batchSampleMean s b batch +
        3 * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b (batch i)) := by rfl

end HelmholtzAndDesignProblem

/-! ### 2. Analytical Sample-Approximation Gradients and Inlet Chain Rule -/

section AnalyticalGradients

private lemma hasGradientAt_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f g : F → ℝ} {f' g' x : F} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f g : F → ℝ} {f' g' x : F} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_sub_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y - c) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact hf.hasFDerivAt.sub_const c

private lemma hasGradientAt_const_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c + f y) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact hf.hasFDerivAt.const_add c

private lemma hasGradientAt_const_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_div_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y / c) (c⁻¹ • f') x := by
  simpa only [div_eq_inv_mul] using hasGradientAt_const_smul c⁻¹ hf

private lemma hasGradientAt_sum {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {s : Finset ι} {f : ι → F → ℝ} {f' : ι → F} {x : F}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  have hsum : HasFDerivAt (∑ i ∈ s, f i)
      (∑ i ∈ s, InnerProductSpace.toDual ℝ F (f' i)) x :=
    HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt
  have heq : (∑ i ∈ s, f i) = fun y ↦ ∑ i ∈ s, f i y := by ext y; simp
  rwa [heq] at hsum

private lemma hasGradientAt_comp_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {φ : ℝ → ℝ} {φ' : ℝ} {f : F → ℝ} {f' x : F}
    {y : ℝ} (hφ : HasDerivAt φ φ' y) (hf : HasGradientAt f f' x) (hy : y = f x) :
    HasGradientAt (fun z ↦ φ (f z)) (φ' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hφ.comp_hasFDerivAt_of_eq x hf.hasFDerivAt hy

/-- Analytical gradient of `batchSampleMean`: if each realization $b \mapsto s(b, \xi_i)$ has
gradient `gs i` at `b₀`, then $\bar s(\cdot, \Xi)$ has gradient $\frac{1}{N}\sum_i g_i$ at `b₀`. -/
theorem hasGradientAt_batchSampleMean {n N : ℕ} {Ξ : Type*}
    {s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ} {batch : Fin N → Ξ}
    {gs : Fin N → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hgs : ∀ i, HasGradientAt (fun b ↦ s b (batch i)) (gs i) b₀) :
    HasGradientAt (fun b ↦ batchSampleMean s b batch) ((N : ℝ)⁻¹ • ∑ i, gs i) b₀ := by
  simp only [batchSampleMean_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  exact hasGradientAt_div_const (hasGradientAt_sum fun i _ ↦ hgs i) (N : ℝ)

/-- `gradient` formula for `batchSampleMean` at `b₀`. -/
theorem gradient_batchSampleMean {n N : ℕ} {Ξ : Type*}
    {s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ} {batch : Fin N → Ξ}
    {gs : Fin N → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hgs : ∀ i, HasGradientAt (fun b ↦ s b (batch i)) (gs i) b₀) :
    gradient (fun b ↦ batchSampleMean s b batch) b₀ = (N : ℝ)⁻¹ • ∑ i, gs i :=
  (hasGradientAt_batchSampleMean hgs).gradient

/-- Analytical gradient of the batch sample standard deviation
`ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b (batch i))` whenever the sample standard
deviation at `b₀` is strictly positive. -/
theorem hasGradientAt_unbiasedSampleStdDev_batch {n N : ℕ} {Ξ : Type*}
    {s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ} {batch : Fin N → Ξ}
    {gs : Fin N → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hgs : ∀ i, HasGradientAt (fun b ↦ s b (batch i)) (gs i) b₀)
    (hpos : 0 < ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i))) :
    HasGradientAt (fun b ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b (batch i)))
      ((((N : ℝ) - 1) * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i)))⁻¹ •
        ∑ i, (s b₀ (batch i) - batchSampleMean s b₀ batch) •
          (gs i - (N : ℝ)⁻¹ • ∑ j, gs j)) b₀ := by
  obtain ⟨hN, hvar_pos⟩ := two_le_and_unbiasedSampleVariance_pos_of_unbiasedSampleStdDev_pos hpos
  have hN_sub : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hmean : HasGradientAt (fun b ↦ ProbabilityTheory.sampleMean (fun i ↦ s b (batch i)))
      ((N : ℝ)⁻¹ • ∑ j, gs j) b₀ := by
    simpa only [batchSampleMean_apply] using hasGradientAt_batchSampleMean hgs
  have hterm : ∀ i : Fin N, HasGradientAt
      (fun b ↦ (s b (batch i) - ProbabilityTheory.sampleMean (fun j ↦ s b (batch j))) ^ 2)
      ((2 * (s b₀ (batch i) - batchSampleMean s b₀ batch)) •
        (gs i - (N : ℝ)⁻¹ • ∑ j, gs j)) b₀ := fun i ↦ by
    have hdiff := hasGradientAt_sub (hgs i) hmean
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2)
        (2 * (s b₀ (batch i) - batchSampleMean s b₀ batch))
        (s b₀ (batch i) - ProbabilityTheory.sampleMean (fun j ↦ s b₀ (batch j))) := by
      simpa only [batchSampleMean_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        hasDerivAt_pow 2 (s b₀ (batch i) - ProbabilityTheory.sampleMean (fun j ↦ s b₀ (batch j)))
    exact hasGradientAt_comp_hasDerivAt hpow hdiff rfl
  have hvar_grad : HasGradientAt
      (fun b ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ s b (batch i)))
      (((N : ℝ) - 1)⁻¹ • ∑ i, (2 * (s b₀ (batch i) - batchSampleMean s b₀ batch)) •
        (gs i - (N : ℝ)⁻¹ • ∑ j, gs j)) b₀ := by
    simp only [ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin]
    exact hasGradientAt_div_const (hasGradientAt_sum fun i _ ↦ hterm i) ((N : ℝ) - 1)
  have hsqrt_deriv : HasDerivAt Real.sqrt
      (1 / (2 * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i))))
      (ProbabilityTheory.unbiasedSampleVariance (fun i ↦ s b₀ (batch i))) := by
    rw [ProbabilityTheory.unbiasedSampleStdDev_def]
    exact Real.hasDerivAt_sqrt hvar_pos.ne'
  have hcomp := hasGradientAt_comp_hasDerivAt hsqrt_deriv hvar_grad rfl
  have hvec_eq :
      (1 / (2 * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i)))) •
          (((N : ℝ) - 1)⁻¹ • ∑ i, (2 * (s b₀ (batch i) - batchSampleMean s b₀ batch)) •
            (gs i - (N : ℝ)⁻¹ • ∑ j, gs j)) =
        (((N : ℝ) - 1) * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i)))⁻¹ •
          ∑ i, (s b₀ (batch i) - batchSampleMean s b₀ batch) •
            (gs i - (N : ℝ)⁻¹ • ∑ j, gs j) := by
    simp_rw [mul_smul, ← Finset.smul_sum, smul_smul]
    congr 1; field_simp [hpos.ne', hN_sub]
  rw [hvec_eq] at hcomp
  simpa only [ProbabilityTheory.unbiasedSampleStdDev_def] using hcomp

/-- Analytical gradient of the noisy batch design objective `noisyDesignObj` when the batch sample
standard deviation at `b₀` is strictly positive. -/
theorem hasGradientAt_noisyDesignObj {n N : ℕ} {Ξ : Type*}
    {s : EuclideanSpace ℝ (Fin n) → Ξ → ℝ} {batch : Fin N → Ξ}
    {gs : Fin N → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hgs : ∀ i, HasGradientAt (fun b ↦ s b (batch i)) (gs i) b₀)
    (hpos : 0 < ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i))) :
    HasGradientAt (fun b ↦ noisyDesignObj s b batch)
      (((N : ℝ)⁻¹ • ∑ i, gs i) +
        (3 : ℝ) •
          ((((N : ℝ) - 1) * ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ s b₀ (batch i)))⁻¹ •
            ∑ i, (s b₀ (batch i) - batchSampleMean s b₀ batch) •
              (gs i - (N : ℝ)⁻¹ • ∑ j, gs j))) b₀ := by
  simp only [noisyDesignObj_apply]
  exact hasGradientAt_add (hasGradientAt_batchSampleMean hgs)
    (hasGradientAt_const_smul 3 (hasGradientAt_unbiasedSampleStdDev_batch hgs hpos))

/-- Literal sign factor $2\mathds{1}_{I \ge 0} - 1$ testing nonnegativity of the inlet integral
`I` rather than comparison against `1`. -/
noncomputable def paperInletSign (I : ℝ) : ℝ := if 0 ≤ I then 1 else -1

theorem paperInletSign_def (I : ℝ) : paperInletSign I = if 0 ≤ I then 1 else -1 := by rfl

@[simp, grind =]
theorem paperInletSign_of_nonneg {I : ℝ} (hI : 0 ≤ I) : paperInletSign I = 1 := by
  simp [paperInletSign_def, hI]

@[simp, grind =]
theorem paperInletSign_of_neg {I : ℝ} (hI : I < 0) : paperInletSign I = -1 := by
  simp [paperInletSign_def, not_le.mpr hI]

/-- Repaired sign factor $2\mathds{1}_{I > 1} - 1$ matching the chain rule for $|I - 1|$ away from
the nondifferentiable kink `I = 1`. -/
noncomputable def repairedInletSign (I : ℝ) : ℝ := if 1 < I then 1 else -1

theorem repairedInletSign_def (I : ℝ) : repairedInletSign I = if 1 < I then 1 else -1 := by rfl

@[simp, grind =]
theorem repairedInletSign_of_one_lt {I : ℝ} (hI : 1 < I) : repairedInletSign I = 1 := by
  simp [repairedInletSign_def, hI]

@[simp, grind =]
theorem repairedInletSign_of_le_one {I : ℝ} (hI : I ≤ 1) : repairedInletSign I = -1 := by
  simp [repairedInletSign_def, not_lt.mpr hI]

/-- **Concrete `EuclideanSpace ℝ (Fin 6)` counterexample to `paperInletSign`**: on the unit inlet
segment `[0, 1]` with smooth velocity field $u(b, \cdot, t) = \frac{1}{2} + \frac{1}{4} b_0$ at
$b_0 = 0$, the inlet integral is $1/2 \in [0, 1)$, `hornEfficiency` is smooth near $b_0$ with
nonzero gradient $-\frac{1}{4} e_0$, and the `paperInletSign` formula produces the opposite vector
$+\frac{1}{4} e_0$. -/
theorem hornEfficiency_gradient_ne_paperInletSign_counterexample :
    let μΓ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let u : EuclideanSpace ℝ (Fin 6) → Unit → ℝ → ℝ := fun b _ _ ↦ 1 / 2 + (1 / 4) * b 0
    let b₀ : EuclideanSpace ℝ (Fin 6) := 0
    0 ≤ (∫ t, u b₀ () t ∂μΓ) ∧
      HasGradientAt (fun b ↦ hornEfficiency μΓ u b ())
        (-(1 / 4 : ℝ) • EuclideanSpace.single 0 1) b₀ ∧
      gradient (fun b ↦ hornEfficiency μΓ u b ()) b₀ ≠
        paperInletSign (∫ t, u b₀ () t ∂μΓ) •
          ∫ t, gradient (fun b ↦ u b () t) b₀ ∂μΓ := by
  intro μΓ u b₀
  have hμ_univ : μΓ.real Set.univ = 1 := by simp [μΓ, Measure.real, Real.volume_Icc]
  have hint_u : ∀ b : EuclideanSpace ℝ (Fin 6),
      ∫ t, u b () t ∂μΓ = 1 / 2 + (1 / 4) * b 0 := fun b ↦ by
    simp only [u, integral_const, hμ_univ, one_smul]
  have hb0_apply : b₀ 0 = 0 := rfl
  have hint_b0 : ∫ t, u b₀ () t ∂μΓ = 1 / 2 := by rw [hint_u b₀, hb0_apply]; ring
  have hcoord_grad : HasGradientAt (fun b : EuclideanSpace ℝ (Fin 6) ↦ b 0)
      (EuclideanSpace.single 0 1) b₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))
        (EuclideanSpace.single 0 1) = EuclideanSpace.proj (𝕜 := ℝ) 0 := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hdual]; exact (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hu_grad : ∀ t : ℝ, HasGradientAt (fun b ↦ u b () t)
      ((1 / 4 : ℝ) • EuclideanSpace.single 0 1) b₀ := fun _ ↦
    hasGradientAt_const_add (1 / 2 : ℝ) (hasGradientAt_const_smul (1 / 4 : ℝ) hcoord_grad)
  have heff_grad : HasGradientAt (fun b ↦ hornEfficiency μΓ u b ())
      (-(1 / 4 : ℝ) • EuclideanSpace.single 0 1) b₀ := by
    have hI_sub : HasGradientAt (fun b : EuclideanSpace ℝ (Fin 6) ↦ (∫ t, u b () t ∂μΓ) - 1)
        ((1 / 4 : ℝ) • EuclideanSpace.single 0 1) b₀ := by
      simp_rw [hint_u]; exact hasGradientAt_sub_const (hu_grad 0) 1
    have habs : HasDerivAt abs (-1) ((∫ t, u b₀ () t ∂μΓ) - 1) :=
      hasDerivAt_abs_neg (by rw [hint_b0]; norm_num)
    simpa only [hornEfficiency_apply, neg_smul, one_smul] using
      hasGradientAt_comp_hasDerivAt habs hI_sub rfl
  refine ⟨by rw [hint_b0]; positivity, heff_grad, ?_⟩
  rw [heff_grad.gradient, hint_b0, paperInletSign_of_nonneg (by positivity), one_smul]
  have hgrad_u_eq : (fun t : ℝ ↦ gradient (fun b ↦ u b () t) b₀) =
      fun _ ↦ (1 / 4 : ℝ) • EuclideanSpace.single 0 1 := funext fun t ↦ (hu_grad t).gradient
  rw [hgrad_u_eq, integral_const, hμ_univ, one_smul]
  intro hEq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) hEq
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at h0
  linarith

/-- **Leibniz differentiation under the integral sign for Riesz gradients**: if `b ↦ u b t` has
gradient `gu t` at `b₀` for `μΓ`-almost every `t` and satisfies a uniform local Lipschitz bound
with `μΓ`-integrable modulus `bound`, then `gu` is `μΓ`-integrable and `b ↦ ∫ t, u b t ∂μΓ` has
gradient `∫ t, gu t ∂μΓ` at `b₀`. -/
theorem hasGradientAt_integral_of_dominated_loc_of_lip {n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} {u : EuclideanSpace ℝ (Fin n) → Γ → ℝ}
    {gu : Γ → EuclideanSpace ℝ (Fin n)} {bound : Γ → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ 𝓝 b₀)
    (hu_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (u b) μΓ)
    (hu_int : Integrable (u b₀) μΓ)
    (hgu_meas : AEStronglyMeasurable gu μΓ)
    (hlip : ∀ᵐ t ∂μΓ, LipschitzOnWith (Real.nnabs (bound t)) (fun b ↦ u b t) s)
    (hbound_int : Integrable bound μΓ)
    (hgrad : ∀ᵐ t ∂μΓ, HasGradientAt (fun b ↦ u b t) (gu t) b₀) :
    Integrable gu μΓ ∧ HasGradientAt (fun b ↦ ∫ t, u b t ∂μΓ) (∫ t, gu t ∂μΓ) b₀ := by
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  let F' : Γ → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fun t ↦ L (gu t)
  have hF'_meas : AEStronglyMeasurable F' μΓ := L.continuous.comp_aestronglyMeasurable hgu_meas
  have hdiff : ∀ᵐ t ∂μΓ, HasFDerivAt (fun b ↦ u b t) (F' t) b₀ :=
    hgrad.mono fun _ ht ↦ ht.hasFDerivAt
  obtain ⟨hF'_int, hI_fderiv⟩ :=
    hasFDerivAt_integral_of_dominated_loc_of_lip hs hu_meas hu_int hF'_meas hlip hbound_int hdiff
  have hgu_int : Integrable gu μΓ := by
    have heq : gu = fun t ↦ L.symm (F' t) := by ext t i; simp [F', L]
    rw [heq]; exact L.symm.toContinuousLinearMap.integrable_comp hF'_int
  refine ⟨hgu_int, ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hint_eq : ∫ t, F' t ∂μΓ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∫ t, gu t ∂μΓ) :=
    L.toContinuousLinearMap.integral_comp_comm hgu_int
  rwa [← hint_eq]

/-- **Repaired chain rule for `hornEfficiency`**: whenever $I(b) = \int_\Gamma u(b, \xi, t)\,
d\mu_\Gamma(t)$ has gradient `gI` at `b₀` and $I(b_0) \ne 1$, `hornEfficiency` has gradient
`repairedInletSign (I b₀) • gI` at `b₀`. -/
theorem hasGradientAt_hornEfficiency {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} {u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ}
    {gI b₀ : EuclideanSpace ℝ (Fin n)} {ξ : Ξ}
    (hI : HasGradientAt (fun b ↦ ∫ t, u b ξ t ∂μΓ) gI b₀)
    (hne : (∫ t, u b₀ ξ t ∂μΓ) ≠ 1) :
    HasGradientAt (fun b ↦ hornEfficiency μΓ u b ξ)
      (repairedInletSign (∫ t, u b₀ ξ t ∂μΓ) • gI) b₀ := by
  have hsub : HasGradientAt (fun b ↦ (∫ t, u b ξ t ∂μΓ) - 1) gI b₀ :=
    hasGradientAt_sub_const hI 1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [repairedInletSign_of_le_one hlt.le]
    simpa only [hornEfficiency_apply] using
      hasGradientAt_comp_hasDerivAt (hasDerivAt_abs_neg (sub_neg.mpr hlt)) hsub rfl
  · rw [repairedInletSign_of_one_lt hgt]
    simpa only [hornEfficiency_apply] using
      hasGradientAt_comp_hasDerivAt (hasDerivAt_abs_pos (sub_pos.mpr hgt)) hsub rfl

/-- **Combined parametric-integral and chain-rule gradient for `hornEfficiency`**: under uniform
local Lipschitz domination of `u` and `(∫ t, u b₀ ξ t ∂μΓ) ≠ 1`, `hornEfficiency` has gradient
`repairedInletSign (∫ t, u b₀ ξ t ∂μΓ) • ∫ t, gu t ∂μΓ` at `b₀`. -/
theorem hasGradientAt_hornEfficiency_of_dominated_loc_of_lip {n : ℕ} {Ξ Γ : Type*}
    [MeasurableSpace Γ] {μΓ : Measure Γ} {u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℝ}
    {gu : Γ → EuclideanSpace ℝ (Fin n)} {bound : Γ → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {b₀ : EuclideanSpace ℝ (Fin n)} {ξ : Ξ}
    (hs : s ∈ 𝓝 b₀)
    (hu_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (u b ξ) μΓ)
    (hu_int : Integrable (u b₀ ξ) μΓ)
    (hgu_meas : AEStronglyMeasurable gu μΓ)
    (hlip : ∀ᵐ t ∂μΓ, LipschitzOnWith (Real.nnabs (bound t)) (fun b ↦ u b ξ t) s)
    (hbound_int : Integrable bound μΓ)
    (hgrad : ∀ᵐ t ∂μΓ, HasGradientAt (fun b ↦ u b ξ t) (gu t) b₀)
    (hne : (∫ t, u b₀ ξ t ∂μΓ) ≠ 1) :
    HasGradientAt (fun b ↦ hornEfficiency μΓ u b ξ)
      (repairedInletSign (∫ t, u b₀ ξ t ∂μΓ) • ∫ t, gu t ∂μΓ) b₀ :=
  hasGradientAt_hornEfficiency
    (hasGradientAt_integral_of_dominated_loc_of_lip hs hu_meas hu_int hgu_meas hlip hbound_int
      hgrad).2 hne

/-- **Complex-valued Fréchet chain rule for `hornEfficiencyComplex`**: if the complex inlet flux
integral $I_{\mathbb{C}}(b) = \int_\Gamma u(b, \xi, t)\,d\mu_\Gamma(t)$ has real Fréchet
derivative `Ic'` at `b₀` and $I_{\mathbb{C}}(b_0) \ne 1$, then `hornEfficiencyComplex` has Fréchet
derivative `‖Ic b₀ - 1‖⁻¹ • (innerSL ℝ (Ic b₀ - 1)).comp Ic'` at `b₀`. -/
theorem hasFDerivAt_hornEfficiencyComplex {n : ℕ} {Ξ Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} {u : EuclideanSpace ℝ (Fin n) → Ξ → Γ → ℂ}
    {Ic' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ} {b₀ : EuclideanSpace ℝ (Fin n)} {ξ : Ξ}
    (hIc : HasFDerivAt (fun b ↦ ∫ t, u b ξ t ∂μΓ) Ic' b₀)
    (hne : (∫ t, u b₀ ξ t ∂μΓ) ≠ 1) :
    HasFDerivAt (fun b ↦ hornEfficiencyComplex μΓ u b ξ)
      (‖(∫ t, u b₀ ξ t ∂μΓ) - 1‖⁻¹ •
        (innerSL ℝ ((∫ t, u b₀ ξ t ∂μΓ) - 1)).comp Ic') b₀ := by
  let w : EuclideanSpace ℝ (Fin n) → ℂ := fun b ↦ (∫ t, u b ξ t ∂μΓ) - 1
  have hw_norm_pos : 0 < ‖w b₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw_sq_ne : ‖w b₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_norm_pos.ne'
  have hcomp : HasFDerivAt (fun b ↦ Real.sqrt (‖w b‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖w b₀‖ ^ 2))) • ((2 : ℝ) • (innerSL ℝ (w b₀)).comp Ic')) b₀ := by
    simpa only [two_smul] using (hIc.sub_const 1).norm_sq.sqrt hw_sq_ne
  have hfun_eq : (fun b ↦ Real.sqrt (‖w b‖ ^ 2)) = fun b ↦ hornEfficiencyComplex μΓ u b ξ := by
    ext b; simp [w, hornEfficiencyComplex_apply, Real.sqrt_sq (norm_nonneg _)]
  have hlin_eq :
      (1 / (2 * Real.sqrt (‖w b₀‖ ^ 2))) • ((2 : ℝ) • (innerSL ℝ (w b₀)).comp Ic') =
        ‖w b₀‖⁻¹ • (innerSL ℝ (w b₀)).comp Ic' := by
    rw [Real.sqrt_sq (norm_nonneg _), smul_smul]
    congr 1; field_simp [hw_norm_pos.ne']
  rwa [hfun_eq, hlin_eq] at hcomp

end AnalyticalGradients

end Papers.arxiv_2401_15007
