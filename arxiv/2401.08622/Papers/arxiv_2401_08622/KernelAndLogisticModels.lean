module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08622.GaussMarkov
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2401_08622.MultivariateLinearRegression

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Embedded Linear Models, Kernel Ridge Regression, MMLM, and Logistic Regression

Formalization of `statmod.tex`, lines 644--1053, under standard
Lean axioms:
1. Embedded linear models (ELM): population parameter identification, MSE optimality, sample OLS
   normal equations, sinusoidal basis model, and the `n = 10` salary polynomial OLS examples.
2. Kernel ridge regression (KRLM) and the RKHS representer theorem on Mathlib's `RKHS`.
3. Multiple multivariate linear models (MMLM) via `Matrix.kronecker` (`⊗ₖ`), column and row
   vectorizations, and the `2 × 2` Kronecker example.
4. Generalized linear models, logit/sigmoid duality, `0/1` loss non-attainment, logistic loss
   calculus, kernel logistic regression, and Newton--IRLS quadratic minimization.

Includes formalizations and counterexamples for source discrepancies at `statmod.tex:660-661`,
`694`, `769-770`, `916`, `1016`, `1025-1028`, and `1032`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Submodule
open scoped BigOperators ENNReal Kronecker Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2401_08622

/-! ### 1. Embedded Linear Models (ELM) -/

section PopulationELM

variable {Ω D κ : Type*}

/-- Embedded feature random vector $\phi(X)(\omega) = \phi(X(\omega))$. -/
def elmFeature (φ : D → κ → ℝ) (X : Ω → D) : Ω → κ → ℝ := fun ω ↦ φ (X ω)
/-- Definitional unfolding of `elmFeature`. -/
theorem elmFeature_def :
    (elmFeature : (D → κ → ℝ) → (Ω → D) → Ω → κ → ℝ) = fun φ X ω ↦ φ (X ω) := by rfl
/-- Coordinatewise evaluation of `elmFeature`. -/
@[simp, grind =] theorem elmFeature_apply (φ : D → κ → ℝ) (X : Ω → D) (ω : Ω) (j : κ) :
    elmFeature φ X ω j = φ (X ω) j := by rfl

section PopulationELMParams
variable [m₀ : MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]

/-- Population ELM parameter identification from $\mathbb{E}[Y \mid \phi(X)] = \theta_0 +
\theta^{\top} \phi(X)$ a.e. when $\mathrm{Cov}(\phi(X))$ is invertible. -/
theorem popElm_params_of_condExp_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → D} {φ : D → κ → ℝ} {Y : Ω → ℝ} (hφX : Measurable (elmFeature φ X))
    (hφX2 : ∀ j, MemLp (fun ω ↦ φ (X ω) j) 2 P) (hY2 : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix (elmFeature φ X) P).det) {θ₀ : ℝ} {θ : κ → ℝ}
    (hlin : P[Y | MeasurableSpace.comap (elmFeature φ X) inferInstance] =ᵐ[P]
      fun ω ↦ θ₀ + θ ⬝ᵥ φ (X ω)) :
    θ = popSlopes (elmFeature φ X) Y P ∧ θ₀ = popInterceptVec (elmFeature φ X) Y P ∧
      (∀ᵐ ω ∂P, P[Y | MeasurableSpace.comap (elmFeature φ X) inferInstance] ω =
        (∫ ω', Y ω' ∂P) + popCrossCov (elmFeature φ X) Y P ⬝ᵥ
          ((popCovMatrix (elmFeature φ X) P)⁻¹ *ᵥ
            (φ (X ω) - popMeanVec (elmFeature φ X) P))) :=
  popMultivariate_params_of_condExp_affine hφX hφX2 hY2 hSigma hlin

/-- Best affine predictor optimality for ELM in the embedded feature space $\phi(X)$. -/
theorem popElm_mse_le_and_eq_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → D} {φ : D → κ → ℝ} {Y : Ω → ℝ}
    (hφX2 : ∀ j, MemLp (fun ω ↦ φ (X ω) j) 2 P) (hY2 : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix (elmFeature φ X) P).det) (a : ℝ) (b : κ → ℝ) :
    ∫ ω, (Y ω - (popInterceptVec (elmFeature φ X) Y P +
        popSlopes (elmFeature φ X) Y P ⬝ᵥ φ (X ω))) ^ 2 ∂P ≤
      ∫ ω, (Y ω - (a + b ⬝ᵥ φ (X ω))) ^ 2 ∂P ∧
    (∫ ω, (Y ω - (a + b ⬝ᵥ φ (X ω))) ^ 2 ∂P =
      ∫ ω, (Y ω - (popInterceptVec (elmFeature φ X) Y P +
        popSlopes (elmFeature φ X) Y P ⬝ᵥ φ (X ω))) ^ 2 ∂P ↔
      a = popInterceptVec (elmFeature φ X) Y P ∧ b = popSlopes (elmFeature φ X) Y P) :=
  ⟨popMultivariate_mse_le hφX2 hY2 hSigma a b, popMultivariate_mse_eq_iff hφX2 hY2 hSigma a b⟩

end PopulationELMParams

/-- Source erratum: replacing $\phi(X)$ by $X$ in the centered predictor formula fails for
$X \sim \mathrm{Unif}\{-1, 0, 1\}$, $\phi(x) = x^2$, and $Y = X^2$, giving constant $2/3 \neq Y$
at every outcome whereas the $\phi(X)$-formula recovers $Y$ identically. -/
theorem popElm_untransformed_cov_erratum :
    let P : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
    let X : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
    let Xvec : Fin 3 → Fin 1 → ℝ := fun ω _ ↦ X ω
    let φ : ℝ → Fin 1 → ℝ := fun x _ ↦ x ^ 2
    let Y : Fin 3 → ℝ := fun ω ↦ (X ω) ^ 2
    IsProbabilityMeasure P ∧ popMeanVec Xvec P = ![0] ∧ popCovMatrix Xvec P = ![![2 / 3]] ∧
      popCrossCov Xvec Y P = ![0] ∧
      (∀ ω : Fin 3, (∫ ω', Y ω' ∂P) + popCrossCov Xvec Y P ⬝ᵥ
        ((popCovMatrix Xvec P)⁻¹ *ᵥ (Xvec ω - popMeanVec Xvec P)) = 2 / 3 ∧
        (2 / 3 : ℝ) ≠ Y ω) ∧
      popCovMatrix (elmFeature φ X) P = ![![2 / 9]] ∧
      popCrossCov (elmFeature φ X) Y P = ![2 / 9] ∧
      popSlopes (elmFeature φ X) Y P = ![1] ∧ popInterceptVec (elmFeature φ X) Y P = 0 ∧
      (∀ ω : Fin 3, popInterceptVec (elmFeature φ X) Y P +
        popSlopes (elmFeature φ X) Y P ⬝ᵥ elmFeature φ X ω = Y ω) := by
  intro P X Xvec φ Y
  have hP : IsProbabilityMeasure P :=
    ⟨by simp [P, smul_apply, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have hpm : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂P = (f 0 + f 1 + f 2) / 3 := fun f ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp [P, Measure.real, smul_apply, Fin.sum_univ_three]; ring
  have hcov : ∀ f g : Fin 3 → ℝ, cov[f, g; P] = (f 0 * g 0 + f 1 * g 1 + f 2 * g 2) / 3 -
      ((f 0 + f 1 + f 2) / 3) * ((g 0 + g 1 + g 2) / 3) := fun f g ↦ by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]; simp only [Pi.mul_apply, hpm]
  have hXm : popMeanVec Xvec P = ![0] := by
    ext j; fin_cases j; rw [popMeanVec_apply, hpm]; norm_num [Xvec, X]
  have hXc : popCovMatrix Xvec P = ![![2 / 3]] := by
    ext j k; fin_cases j; fin_cases k; rw [popCovMatrix_apply, hcov]; norm_num [Xvec, X]
  have hXY : popCrossCov Xvec Y P = ![0] := by
    ext j; fin_cases j; rw [popCrossCov_apply, hcov]; norm_num [Xvec, Y, X]
  have hφc : popCovMatrix (elmFeature φ X) P = ![![2 / 9]] := by
    ext j k; fin_cases j; fin_cases k
    rw [popCovMatrix_apply, hcov]; norm_num [elmFeature_apply, φ, X]
  have hφY : popCrossCov (elmFeature φ X) Y P = ![2 / 9] := by
    ext j; fin_cases j; rw [popCrossCov_apply, hcov]; norm_num [elmFeature_apply, φ, Y, X]
  have hφInv : (popCovMatrix (elmFeature φ X) P)⁻¹ = ![![9 / 2]] := by
    rw [hφc]; refine Matrix.inv_eq_right_inv ?_
    ext j k; fin_cases j; fin_cases k
    change ∑ l : Fin 1, (![![2 / 9]] : Matrix (Fin 1) (Fin 1) ℝ) 0 l *
      (![![9 / 2]] : Matrix (Fin 1) (Fin 1) ℝ) l 0 = 1
    simp
  have hsl : popSlopes (elmFeature φ X) Y P = ![1] := by
    rw [popSlopes_def]; dsimp only; rw [hφInv, hφY]
    ext j; fin_cases j; simp [Matrix.mulVec, dotProduct]
  have hYm : ∫ ω, Y ω ∂P = 2 / 3 := by rw [hpm]; norm_num [Y, X]
  have hint : popInterceptVec (elmFeature φ X) Y P = 0 := by
    rw [popInterceptVec_apply, hYm, hsl]
    simp [dotProduct, popMeanVec_apply, hpm, elmFeature_apply, φ, X]; norm_num
  refine ⟨hP, hXm, hXc, hXY, fun ω ↦ ⟨by rw [hYm, hXY]; simp [dotProduct],
    by fin_cases ω <;> norm_num [Y, X]⟩, hφc, hφY, hsl, hint, fun ω ↦ by
    rw [hint, hsl]; fin_cases ω <;> simp [dotProduct, elmFeature_apply, φ, X, Y]⟩

end PopulationELM

section SampleELM

variable {ι D : Type*}

/-- Embedded sample design matrix $X_{\phi} = (\mathbf{1}, \phi_1(x), \dots, \phi_p(x))$. -/
def elmDesignMatrix {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D) : Matrix ι (Fin (p + 1)) ℝ :=
  interceptDesignMatrix (Matrix.of fun i j ↦ φ (x i) j)
/-- Definitional unfolding of `elmDesignMatrix`. -/
theorem elmDesignMatrix_def {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D) :
    elmDesignMatrix φ x = interceptDesignMatrix (Matrix.of fun i j ↦ φ (x i) j) := by rfl
/-- Entrywise evaluation of `elmDesignMatrix`. -/
@[simp, grind =] theorem elmDesignMatrix_apply {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D) (i : ι)
    (j : Fin (p + 1)) : elmDesignMatrix φ x i j = Fin.cases (1 : ℝ) (fun k ↦ φ (x i) k) j := by
  rw [elmDesignMatrix_def]; cases j using Fin.cases with | zero => simp | succ k => simp
/-- Zero-th column of `elmDesignMatrix` is the all-ones intercept column. -/
theorem elmDesignMatrix_apply_zero {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D) (i : ι) :
    elmDesignMatrix φ x i 0 = 1 := by simp
/-- Successor columns of `elmDesignMatrix` evaluate the basis features $\phi_k(x_i)$. -/
theorem elmDesignMatrix_apply_succ {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D) (i : ι)
    (k : Fin p) : elmDesignMatrix φ x i k.succ = φ (x i) k := by simp
/-- Matrix-vector product `(elmDesignMatrix φ x *ᵥ θ) i = θ 0 + ∑ k, φ (x i) k * θ k.succ`. -/
@[simp] theorem elmDesignMatrix_mulVec {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D)
    (θ : Fin (p + 1) → ℝ) (i : ι) :
    (elmDesignMatrix φ x *ᵥ θ) i = θ 0 + ∑ k : Fin p, φ (x i) k * θ k.succ := by
  rw [elmDesignMatrix_def, interceptDesignMatrix_mulVec]; rfl

/-- Sample ELM normal equations, global OLS minimizer uniqueness, and MSE optimality. -/
theorem elm_ols_normalEq_optimality_and_unbiased [Fintype ι] {p : ℕ} (φ : D → Fin p → ℝ)
    (x : ι → D) (hX : Function.Injective (elmDesignMatrix φ x).mulVec) (y : ι → ℝ) :
    IsUnit (gramMatrix (elmDesignMatrix φ x)).det ∧
      gramMatrix (elmDesignMatrix φ x) *ᵥ multipleOlsEstimate (elmDesignMatrix φ x) y =
        (elmDesignMatrix φ x)ᵀ *ᵥ y ∧
      (∀ θ : Fin (p + 1) → ℝ,
        olsObjective (elmDesignMatrix φ x) y (multipleOlsEstimate (elmDesignMatrix φ x) y) ≤
          olsObjective (elmDesignMatrix φ x) y θ) ∧
      (∀ θ : Fin (p + 1) → ℝ,
        IsMinOn (olsObjective (elmDesignMatrix φ x) y) Set.univ θ ↔
          θ = multipleOlsEstimate (elmDesignMatrix φ x) y) := by
  obtain ⟨hunit, _, hnorm, _, hmin, hiff, _⟩ := smlm_ols_normalEq_and_optimality hX y
  exact ⟨hunit, hnorm, hmin, hiff⟩

/-- Unbiasedness $\mathbb{E}[\mathbf{y}] = X_{\phi}\theta$ and $\mathbb{E}[\hat{\theta}] = \theta$
for the sample ELM OLS estimator. -/
theorem elm_ols_unbiased [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (φ : D → Fin p → ℝ) (x : ι → D)
    (hX : Function.Injective (elmDesignMatrix φ x).mulVec) (θ : Fin (p + 1) → ℝ)
    {u : Ω → ι → ℝ} (hu_int : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hu_mean : ∀ i, ∫ ω, u ω i ∂P = 0) :
    let Y := fun ω ↦ elmDesignMatrix φ x *ᵥ θ + u ω
    estimatorMean P Y = elmDesignMatrix φ x *ᵥ θ ∧
      estimatorMean P (fun ω ↦ multipleOlsEstimate (elmDesignMatrix φ x) (Y ω)) = θ :=
  smlm_ols_unbiased hX θ hu_int hu_mean

end SampleELM

/-- Sinusoidal basis features $(\cos(\pi x), \sin(\pi x), \cos(2\pi x), \sin(2\pi x))$. -/
noncomputable def sinusoidalFeatures (x : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (Real.pi * x), Real.sin (Real.pi * x),
    Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)]
/-- Definitional unfolding of `sinusoidalFeatures`. -/
theorem sinusoidalFeatures_def : sinusoidalFeatures = fun x ↦ ![Real.cos (Real.pi * x),
    Real.sin (Real.pi * x), Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)] := by rfl
/-- Coordinatewise evaluation of `sinusoidalFeatures`. -/
@[simp] theorem sinusoidalFeatures_apply (x : ℝ) (j : Fin 4) : sinusoidalFeatures x j =
    ![Real.cos (Real.pi * x), Real.sin (Real.pi * x),
      Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)] j := by rfl

/-- Noise-free sinusoidal regression function. -/
noncomputable def sinusoidalTrueSignal (x : ℝ) : ℝ :=
  1 + Real.cos (Real.pi * x) + Real.sin (Real.pi * x) +
    Real.cos (2 * Real.pi * x) + Real.sin (2 * Real.pi * x)
/-- Definitional unfolding of `sinusoidalTrueSignal`. -/
theorem sinusoidalTrueSignal_def : sinusoidalTrueSignal = fun x ↦ 1 + Real.cos (Real.pi * x) +
    Real.sin (Real.pi * x) + Real.cos (2 * Real.pi * x) + Real.sin (2 * Real.pi * x) := by rfl
/-- Pointwise evaluation of `sinusoidalTrueSignal`. -/
@[simp] theorem sinusoidalTrueSignal_apply (x : ℝ) : sinusoidalTrueSignal x =
    1 + Real.cos (Real.pi * x) + Real.sin (Real.pi * x) +
      Real.cos (2 * Real.pi * x) + Real.sin (2 * Real.pi * x) := by rfl

/-- Printed synthetic sinusoidal fit. -/
noncomputable def sinusoidalPrintedFit (x : ℝ) : ℝ :=
  1.07 + 1.05 * Real.cos (Real.pi * x) + 1.16 * Real.sin (Real.pi * x) +
    1.15 * Real.cos (2 * Real.pi * x) + 0.98 * Real.sin (2 * Real.pi * x)
/-- Definitional unfolding of `sinusoidalPrintedFit`. -/
theorem sinusoidalPrintedFit_def : sinusoidalPrintedFit = fun x ↦
    1.07 + 1.05 * Real.cos (Real.pi * x) + 1.16 * Real.sin (Real.pi * x) +
      1.15 * Real.cos (2 * Real.pi * x) + 0.98 * Real.sin (2 * Real.pi * x) := by rfl
/-- Pointwise evaluation of `sinusoidalPrintedFit`. -/
@[simp] theorem sinusoidalPrintedFit_apply (x : ℝ) : sinusoidalPrintedFit x =
    1.07 + 1.05 * Real.cos (Real.pi * x) + 1.16 * Real.sin (Real.pi * x) +
      1.15 * Real.cos (2 * Real.pi * x) + 0.98 * Real.sin (2 * Real.pi * x) := by rfl

/-- Both `sinusoidalTrueSignal` and `sinusoidalPrintedFit` lie in the `elmDesignMatrix` model,
and evaluating at `{0, 1, 1/2, -1/2, 1/4}` gives full column rank and invertible Gram matrix. -/
theorem sinusoidal_elm_structure_and_full_rank :
    (∀ x : ℝ, (elmDesignMatrix sinusoidalFeatures ![x] *ᵥ ![1, 1, 1, 1, 1]) 0 =
      sinusoidalTrueSignal x) ∧
    (∀ x : ℝ, (elmDesignMatrix sinusoidalFeatures ![x] *ᵥ ![1.07, 1.05, 1.16, 1.15, 0.98]) 0 =
      sinusoidalPrintedFit x) ∧
    let nodes : Fin 5 → ℝ := ![0, 1, 1 / 2, -(1 / 2), 1 / 4]
    Function.Injective (elmDesignMatrix sinusoidalFeatures nodes).mulVec ∧
      IsUnit (gramMatrix (elmDesignMatrix sinusoidalFeatures nodes)).det := by
  refine ⟨fun x ↦ by simp [Fin.sum_univ_four]; ring,
    fun x ↦ by simp [Fin.sum_univ_four]; ring, ?_⟩
  intro nodes
  have hinj : Function.Injective (elmDesignMatrix sinusoidalFeatures nodes).mulVec := by
    change Function.Injective (elmDesignMatrix sinusoidalFeatures nodes).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have row : ∀ i : Fin 5, v 0 + Real.cos (Real.pi * nodes i) * v 1 +
        Real.sin (Real.pi * nodes i) * v 2 + Real.cos (2 * Real.pi * nodes i) * v 3 +
        Real.sin (2 * Real.pi * nodes i) * v 4 = 0 := fun i ↦ by
      have hi := congrFun (show elmDesignMatrix sinusoidalFeatures nodes *ᵥ v = 0 from hv) i
      simp [Fin.sum_univ_four] at hi; linarith
    have h0 : v 0 + v 1 + v 3 = 0 := by simpa [nodes] using row 0
    have h1 : v 0 - v 1 + v 3 = 0 := by
      have hr := row 1
      simp [nodes, Real.cos_two_pi, Real.sin_two_pi] at hr; linarith
    have h2 : v 0 + v 2 - v 3 = 0 := by
      have hr := row 2
      rw [show nodes 2 = 1 / 2 by rfl, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
        show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring] at hr; simp at hr; linarith
    have h3 : v 0 - v 2 - v 3 = 0 := by
      have hr := row 3
      rw [show nodes 3 = -(1 / 2) by rfl, show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring,
        show (2 : ℝ) * Real.pi * -(1 / 2) = -Real.pi by ring] at hr; simp at hr; linarith
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hv4 : v 4 = 0 := by
      have hr := row 4
      rw [show nodes 4 = 1 / 4 by rfl, hv0, hv1, hv2, hv3,
        show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring] at hr; simpa using hr
    ext k; fin_cases k <;> simp [hv0, hv1, hv2, hv3, hv4]
  exact ⟨hinj, (isUnit_det_gramMatrix_iff_injective _).mpr hinj⟩

/-- Polynomial Vandermonde design matrix $(x_i^j)_{i \in \iota, 0 \le j \le d}$. -/
def polyDesignMatrix {ι : Type*} (x : ι → ℝ) (d : ℕ) : Matrix ι (Fin (d + 1)) ℝ :=
  Matrix.of fun i (j : Fin (d + 1)) ↦ x i ^ (j : ℕ)
/-- Definitional unfolding of `polyDesignMatrix`. -/
theorem polyDesignMatrix_def {ι : Type*} (x : ι → ℝ) (d : ℕ) :
    polyDesignMatrix x d = Matrix.of fun i (j : Fin (d + 1)) ↦ x i ^ (j : ℕ) := by rfl
/-- Entrywise evaluation of `polyDesignMatrix`. -/
@[simp] theorem polyDesignMatrix_apply {ι : Type*} (x : ι → ℝ) (d : ℕ) (i : ι)
    (j : Fin (d + 1)) : polyDesignMatrix x d i j = x i ^ (j : ℕ) := by rfl
/-- `polyDesignMatrix x d` equals `elmDesignMatrix` with monomial features $t \mapsto t^{k+1}$. -/
theorem polyDesignMatrix_eq_elmDesignMatrix {ι : Type*} (x : ι → ℝ) (d : ℕ) :
    polyDesignMatrix x d = elmDesignMatrix (fun t (k : Fin d) ↦ t ^ (k.1 + 1)) x := by
  ext i j; cases j using Fin.cases with | zero => simp | succ k => simp

/-- Position levels $x = (1, 2, \dots, 10)$ of the $n = 10$ salary table. -/
def salaryPositions : Fin 10 → ℝ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
/-- Definitional unfolding of `salaryPositions`. -/
theorem salaryPositions_def : salaryPositions = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by rfl
/-- Coordinatewise evaluation of `salaryPositions`. -/
@[simp] theorem salaryPositions_apply (i : Fin 10) :
    salaryPositions i = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10] i := by rfl

/-- Salaries $y$ (in dollars) for the $n = 10$ employees. -/
def salaryValues : Fin 10 → ℝ :=
  ![45000, 50000, 60000, 80000, 110000, 150000, 200000, 300000, 500000, 1000000]
/-- Definitional unfolding of `salaryValues`. -/
theorem salaryValues_def : salaryValues =
    ![45000, 50000, 60000, 80000, 110000, 150000, 200000, 300000, 500000, 1000000] := by rfl
/-- Coordinatewise evaluation of `salaryValues`. -/
@[simp] theorem salaryValues_apply (i : Fin 10) : salaryValues i =
    ![45000, 50000, 60000, 80000, 110000, 150000, 200000, 300000, 500000, 1000000] i := by rfl

/-- 8-point training-split position levels omitting $x \in \{3, 9\}$. -/
def salaryTrainPositions : Fin 8 → ℝ := ![1, 2, 4, 5, 6, 7, 8, 10]
/-- Definitional unfolding of `salaryTrainPositions`. -/
theorem salaryTrainPositions_def : salaryTrainPositions = ![1, 2, 4, 5, 6, 7, 8, 10] := by rfl
/-- Coordinatewise evaluation of `salaryTrainPositions`. -/
@[simp] theorem salaryTrainPositions_apply (i : Fin 8) :
    salaryTrainPositions i = ![1, 2, 4, 5, 6, 7, 8, 10] i := by rfl

/-- 8-point training-split salaries omitting $x \in \{3, 9\}$. -/
def salaryTrainValues : Fin 8 → ℝ :=
  ![45000, 50000, 80000, 110000, 150000, 200000, 300000, 1000000]
/-- Definitional unfolding of `salaryTrainValues`. -/
theorem salaryTrainValues_def : salaryTrainValues =
    ![45000, 50000, 80000, 110000, 150000, 200000, 300000, 1000000] := by rfl
/-- Coordinatewise evaluation of `salaryTrainValues`. -/
@[simp] theorem salaryTrainValues_apply (i : Fin 8) : salaryTrainValues i =
    ![45000, 50000, 80000, 110000, 150000, 200000, 300000, 1000000] i := by rfl

private lemma polyDesignMatrix_inj_of_prefix {n d : ℕ} (hdn : d + 1 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective fun k : Fin (d + 1) ↦ x ⟨k, by omega⟩) :
    Function.Injective (polyDesignMatrix x d).mulVec := by
  intro u v huv; rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx fun k ↦ ?_
  have hsub : (polyDesignMatrix x d *ᵥ (u - v)) ⟨k, by omega⟩ = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]; rfl
  simpa [Matrix.mulVec, dotProduct] using hsub

private lemma poly_ols_of_normalEq {n d : ℕ} {x y : Fin n → ℝ}
    (hinj : Function.Injective (polyDesignMatrix x d).mulVec) (θ : Fin (d + 1) → ℝ)
    (hnorm : gramMatrix (polyDesignMatrix x d) *ᵥ θ = (polyDesignMatrix x d)ᵀ *ᵥ y) :
    multipleOlsEstimate (polyDesignMatrix x d) y = θ :=
  ((isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    ((isUnit_det_gramMatrix_iff_injective (polyDesignMatrix x d)).mpr hinj) y θ).mp
    ((isMinOn_olsObjective_iff_normalEq (polyDesignMatrix x d) y θ).mpr hnorm)).symm

private lemma salary_normalEq_check {n d : ℕ} (x y : Fin n → ℝ)
    (g : Fin (d + 1) → Fin (d + 1) → ℝ) (r θ : Fin (d + 1) → ℝ)
    (hg : ∀ j k, gramMatrix (polyDesignMatrix x d) j k = g j k)
    (hr : ∀ j, ((polyDesignMatrix x d)ᵀ *ᵥ y) j = r j)
    (hsum : ∀ j, ∑ k : Fin (d + 1), g j k * θ k = r j) :
    gramMatrix (polyDesignMatrix x d) *ᵥ θ = (polyDesignMatrix x d)ᵀ *ᵥ y := by
  ext j; rw [hr j]; simp only [Matrix.mulVec, dotProduct, hg, hsum]

private def salaryPowTable : Fin 9 → ℝ :=
  ![10, 55, 385, 3025, 25333, 220825, 1978405, 18080425, 167731333]
private def salaryMomentTable : Fin 5 → ℝ :=
  ![2495000, 20395000, 179715000, 1640035000, 15278835000]
private def salaryTrainPowTable : Fin 9 → ℝ :=
  ![8, 43, 295, 2269, 18691, 161533, 1446235, 13295269, 124678051]
private def salaryTrainMomentTable : Fin 5 → ℝ :=
  ![1935000, 15715000, 138675000, 1273915000, 11993475000]

private lemma salary_gram_entry {d : ℕ} (hd : d ≤ 4) (j k : Fin (d + 1)) :
    gramMatrix (polyDesignMatrix salaryPositions d) j k =
      salaryPowTable ⟨j.1 + k.1, by omega⟩ := by
  rw [gramMatrix_apply, show (∑ i : Fin 10, polyDesignMatrix salaryPositions d i j *
      polyDesignMatrix salaryPositions d i k) = ∑ i : Fin 10, salaryPositions i ^ (j.1 + k.1)
    from Finset.sum_congr rfl fun i _ ↦ by simp [← pow_add]]
  generalize hm : (⟨j.1 + k.1, by omega⟩ : Fin 9) = m
  rw [show (j : ℕ) + (k : ℕ) = m from congrArg Fin.val hm]
  fin_cases m <;> simp [salaryPositions, salaryPowTable, Fin.sum_univ_succ] <;> norm_num

private lemma salary_rhs_entry {d : ℕ} (hd : d ≤ 4) (j : Fin (d + 1)) :
    ((polyDesignMatrix salaryPositions d)ᵀ *ᵥ salaryValues) j =
      salaryMomentTable ⟨j.1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, polyDesignMatrix_apply]
  generalize hm : (⟨j.1, by omega⟩ : Fin 5) = m
  rw [show (j : ℕ) = m from congrArg Fin.val hm]
  fin_cases m <;> simp [salaryPositions, salaryValues, salaryMomentTable, Fin.sum_univ_succ] <;>
    norm_num

private lemma salaryTrain_gram_entry {d : ℕ} (hd : d ≤ 4) (j k : Fin (d + 1)) :
    gramMatrix (polyDesignMatrix salaryTrainPositions d) j k =
      salaryTrainPowTable ⟨j.1 + k.1, by omega⟩ := by
  rw [gramMatrix_apply, show (∑ i : Fin 8, polyDesignMatrix salaryTrainPositions d i j *
      polyDesignMatrix salaryTrainPositions d i k) =
      ∑ i : Fin 8, salaryTrainPositions i ^ (j.1 + k.1)
    from Finset.sum_congr rfl fun i _ ↦ by simp [← pow_add]]
  generalize hm : (⟨j.1 + k.1, by omega⟩ : Fin 9) = m
  rw [show (j : ℕ) + (k : ℕ) = m from congrArg Fin.val hm]
  fin_cases m <;> simp [salaryTrainPositions, salaryTrainPowTable, Fin.sum_univ_succ] <;> norm_num

private lemma salaryTrain_rhs_entry {d : ℕ} (hd : d ≤ 4) (j : Fin (d + 1)) :
    ((polyDesignMatrix salaryTrainPositions d)ᵀ *ᵥ salaryTrainValues) j =
      salaryTrainMomentTable ⟨j.1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, polyDesignMatrix_apply]
  generalize hm : (⟨j.1, by omega⟩ : Fin 5) = m
  rw [show (j : ℕ) = m from congrArg Fin.val hm]
  fin_cases m <;>
    simp [salaryTrainPositions, salaryTrainValues, salaryTrainMomentTable, Fin.sum_univ_succ] <;>
    norm_num

private lemma salary_five_inj :
    Function.Injective fun k : Fin 5 ↦ salaryPositions ⟨k.1, by omega⟩ := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [salaryPositions] at hab

private lemma salaryTrain_five_inj :
    Function.Injective fun k : Fin 5 ↦ salaryTrainPositions ⟨k.1, by omega⟩ := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [salaryTrainPositions] at hab

/-- Full-sample $n = 10$ quadratic OLS: exact Gram matrix, normal-equation RHS, full rank, and
exact rational OLS estimate `(696500 / 3, -4384750 / 33, 213750 / 11)`. -/
theorem salary_full_deg2_ols :
    let X := polyDesignMatrix salaryPositions 2
    let θHat : Fin 3 → ℝ := ![696500 / 3, -(4384750 / 33), 213750 / 11]
    Function.Injective X.mulVec ∧
      gramMatrix X = ![![10, 55, 385], ![55, 385, 3025], ![385, 3025, 25333]] ∧
      Xᵀ *ᵥ salaryValues = ![2495000, 20395000, 179715000] ∧
      gramMatrix X *ᵥ θHat = Xᵀ *ᵥ salaryValues ∧
      multipleOlsEstimate X salaryValues = θHat := by
  intro X θHat
  have hinj : Function.Injective X.mulVec := polyDesignMatrix_inj_of_prefix (by omega)
    (salary_five_inj.comp (Fin.castLE_injective (by omega)))
  have hgram : gramMatrix X = ![![10, 55, 385], ![55, 385, 3025], ![385, 3025, 25333]] := by
    ext j k; rw [salary_gram_entry (d := 2) (by omega)]
    fin_cases j <;> fin_cases k <;> norm_num [salaryPowTable]
  have hrhs : Xᵀ *ᵥ salaryValues = ![2495000, 20395000, 179715000] := by
    ext j; rw [salary_rhs_entry (d := 2) (by omega)]; fin_cases j <;> norm_num [salaryMomentTable]
  have hnorm : gramMatrix X *ᵥ θHat = Xᵀ *ᵥ salaryValues := by
    rw [hgram, hrhs]; ext j; fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, θHat] <;> norm_num
  exact ⟨hinj, hgram, hrhs, hnorm, poly_ols_of_normalEq hinj θHat hnorm⟩

/-- Full-sample $n = 10$ degree-4 polynomial OLS: full rank, exact normal equations, and exact
rational OLS estimate. -/
theorem salary_full_deg4_ols :
    let X := polyDesignMatrix salaryPositions 4
    let θHat : Fin 5 → ℝ :=
      ![552500 / 3, -(90520000 / 429), 40654375 / 429, -(2211250 / 143), 29375 / 33]
    Function.Injective X.mulVec ∧ gramMatrix X *ᵥ θHat = Xᵀ *ᵥ salaryValues ∧
      multipleOlsEstimate X salaryValues = θHat := by
  intro X θHat
  have hinj : Function.Injective X.mulVec := polyDesignMatrix_inj_of_prefix (by omega)
    (salary_five_inj.comp (Fin.castLE_injective (by omega)))
  have hnorm := salary_normalEq_check salaryPositions salaryValues _ _ θHat
    (salary_gram_entry (d := 4) (by omega)) (salary_rhs_entry (d := 4) (by omega)) fun j ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases j <;> norm_num [salaryPowTable, salaryMomentTable, θHat]
  exact ⟨hinj, hnorm, poly_ols_of_normalEq hinj θHat hnorm⟩

/-- On the 8-point training split omitting `x ∈ {3, 9}`, the exact quadratic and quartic OLS
estimates match the printed 3-significant-figure coefficients within rounding bounds. -/
theorem salary_train_split_matches_peeblm02_caption :
    let X2 := polyDesignMatrix salaryTrainPositions 2
    let θ2 : Fin 3 → ℝ := ![171688750 / 763, -(320395625 / 2289), 47748125 / 2289]
    let X4 := polyDesignMatrix salaryTrainPositions 4
    let θ4 : Fin 5 → ℝ :=
      ![7489551250 / 55279, -(261640772500 / 1824207), 35524054375 / 521202,
        -(1008425625 / 86867), 369544375 / 521202]
    multipleOlsEstimate X2 salaryTrainValues = θ2 ∧
      |θ2 0 - 2.25e5| < 500 ∧ |θ2 1 - (-1.40e5)| < 500 ∧ |θ2 2 - 2.09e4| < 50 ∧
      multipleOlsEstimate X4 salaryTrainValues = θ4 ∧
      |θ4 0 - 1.35e5| < 500 ∧ |θ4 1 - (-1.43e5)| < 500 ∧ |θ4 2 - 6.82e4| < 50 ∧
      |θ4 3 - (-1.16e4)| < 50 ∧ |θ4 4 - 7.09e2| < 0.5 := by
  intro X2 θ2 X4 θ4
  have hinj2 : Function.Injective X2.mulVec := polyDesignMatrix_inj_of_prefix (by omega)
    (salaryTrain_five_inj.comp (Fin.castLE_injective (by omega)))
  have hinj4 : Function.Injective X4.mulVec := polyDesignMatrix_inj_of_prefix (by omega)
    (salaryTrain_five_inj.comp (Fin.castLE_injective (by omega)))
  have hnorm2 := salary_normalEq_check salaryTrainPositions salaryTrainValues _ _ θ2
    (salaryTrain_gram_entry (d := 2) (by omega)) (salaryTrain_rhs_entry (d := 2) (by omega))
    fun j ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases j <;> norm_num [salaryTrainPowTable, salaryTrainMomentTable, θ2]
  have hnorm4 := salary_normalEq_check salaryTrainPositions salaryTrainValues _ _ θ4
    (salaryTrain_gram_entry (d := 4) (by omega)) (salaryTrain_rhs_entry (d := 4) (by omega))
    fun j ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases j <;> norm_num [salaryTrainPowTable, salaryTrainMomentTable, θ4]
  refine ⟨poly_ols_of_normalEq hinj2 θ2 hnorm2, ?_, ?_, ?_,
    poly_ols_of_normalEq hinj4 θ4 hnorm4, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [θ2, θ4] <;> norm_num

/-- Source erratum: the printed parameter display `(10.73, 0.8726)^T` has two entries for a
three-parameter model and disagrees with both the quadratic OLS and the simple linear OLS
`(-586000 / 3, 2669000 / 33)` on the salary table, while the printed 8-point rounded polynomial
is strictly suboptimal for full-sample `n = 10` OLS. -/
theorem salary_copy_paste_and_caption_erratum :
    let X1 := polyDesignMatrix salaryPositions 1
    let X2 := polyDesignMatrix salaryPositions 2
    let θ1 : Fin 2 → ℝ := ![-(586000 / 3), 2669000 / 33]
    multipleOlsEstimate X1 salaryValues = θ1 ∧
      multipleOlsEstimate X1 salaryValues 0 ≠ (10.73 : ℝ) ∧
      multipleOlsEstimate X1 salaryValues 1 ≠ (0.8726 : ℝ) ∧
      multipleOlsEstimate X2 salaryValues 0 ≠ (10.73 : ℝ) ∧
      multipleOlsEstimate X2 salaryValues 1 ≠ (0.8726 : ℝ) ∧
      olsObjective X2 salaryValues (multipleOlsEstimate X2 salaryValues) <
        olsObjective X2 salaryValues ![2.25e5, -1.40e5, 2.09e4] := by
  intro X1 X2 θ1
  have hinj1 : Function.Injective X1.mulVec := polyDesignMatrix_inj_of_prefix (by omega)
    (salary_five_inj.comp (Fin.castLE_injective (by omega)))
  have hest1 := poly_ols_of_normalEq hinj1 θ1 (salary_normalEq_check salaryPositions salaryValues
    _ _ θ1 (salary_gram_entry (d := 1) (by omega)) (salary_rhs_entry (d := 1) (by omega))
    fun j ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases j <;> norm_num [salaryPowTable, salaryMomentTable, θ1])
  obtain ⟨hinj2, _, _, _, hest2⟩ := salary_full_deg2_ols
  have hunit2 : IsUnit (gramMatrix X2).det := (isUnit_det_gramMatrix_iff_injective X2).mpr hinj2
  have hlt : olsObjective X2 salaryValues (multipleOlsEstimate X2 salaryValues) <
      olsObjective X2 salaryValues ![2.25e5, -1.40e5, 2.09e4] := by
    refine lt_of_le_of_ne (olsObjective_multipleOlsEstimate_le hunit2 salaryValues _) fun h ↦ ?_
    have heq := (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit2 salaryValues
      ![2.25e5, -1.40e5, 2.09e4]).mp fun θ _ ↦
        h ▸ olsObjective_multipleOlsEstimate_le hunit2 salaryValues θ
    have h0 := congrFun heq 0; rw [hest2] at h0; norm_num at h0
  exact ⟨hest1, by rw [hest1]; dsimp [θ1]; norm_num, by rw [hest1]; dsimp [θ1]; norm_num,
    by rw [hest2]; norm_num, by rw [hest2]; norm_num, hlt⟩

/-! ### 2. Kernel Ridge Regression (KRLM) and the RKHS Representer Theorem -/

section KernelRidgeRegression

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Regularized empirical risk objective
$\frac{1}{n}\sum_{i=1}^n \ell(y_i, f(x_i)) + \lambda \|f\|_{\mathcal{H}}^2$. -/
noncomputable def krlmGeneralObj {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) (f : H) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (y i) (f (x i)) + lam * ‖f‖ ^ 2
/-- Definitional unfolding of `krlmGeneralObj`. -/
theorem krlmGeneralObj_def {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    krlmGeneralObj H ℓ x y lam = fun f ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (y i) (f (x i)) + lam * ‖f‖ ^ 2 := by rfl
/-- Evaluation of `krlmGeneralObj`. -/
@[simp] theorem krlmGeneralObj_apply {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) (f : H) : krlmGeneralObj H ℓ x y lam f =
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (y i) (f (x i)) + lam * ‖f‖ ^ 2 := by rfl

/-- Primal KRR objective
$\frac{1}{n}\sum_{i=1}^n (y_i - f(x_i))^2 + \lambda \|f\|_{\mathcal{H}}^2$. -/
noncomputable def krrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) : ℝ :=
  krlmGeneralObj H (fun yi fi ↦ (yi - fi) ^ 2) x y lam f
/-- Definitional unfolding of `krrObjective`. -/
theorem krrObjective_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    krrObjective H x y lam = fun f ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i)) ^ 2 + lam * ‖f‖ ^ 2 := by rfl
/-- Evaluation of `krrObjective`. -/
@[simp] theorem krrObjective_apply {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) :
    krrObjective H x y lam f =
      (1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i)) ^ 2 + lam * ‖f‖ ^ 2 := by rfl

/-- Dual KRR objective
$\frac{1}{n}(K\alpha - y)^{\top}(K\alpha - y) + \lambda \alpha^{\top} K \alpha$. -/
noncomputable def krrDualObjective {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ((K *ᵥ α) i - y i) ^ 2 + lam * (α ⬝ᵥ (K *ᵥ α))
/-- Definitional unfolding of `krrDualObjective`. -/
theorem krrDualObjective_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    krrDualObjective K y lam = fun α ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, ((K *ᵥ α) i - y i) ^ 2 + lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl
/-- Evaluation of `krrDualObjective`. -/
@[simp] theorem krrDualObjective_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : krrDualObjective K y lam α =
      (1 / (n : ℝ)) * ∑ i : Fin n, ((K *ᵥ α) i - y i) ^ 2 + lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl

section WithCompleteSpace

variable [CompleteSpace H]

/-- Finite-dimensional RKHS subspace spanned by $\{k(x_i, \cdot)\}_{i=1}^n$. -/
noncomputable def rkhsSpan {n : ℕ} (x : Fin n → X) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ RKHS.kerFun H (x i) (1 : ℝ))
/-- Definitional unfolding of `rkhsSpan`. -/
theorem rkhsSpan_def {n : ℕ} (x : Fin n → X) : rkhsSpan H x =
    Submodule.span ℝ (Set.range fun i : Fin n ↦ RKHS.kerFun H (x i) (1 : ℝ)) := by rfl
/-- Membership in `rkhsSpan` characterizes finite linear combinations of kernel sections. -/
@[simp] theorem mem_rkhsSpan_iff {n : ℕ} (x : Fin n → X) (f : H) : f ∈ rkhsSpan H x ↔
    ∃ α : Fin n → ℝ, ∑ i : Fin n, α i • RKHS.kerFun H (x i) (1 : ℝ) = f := by
  rw [rkhsSpan_def, Submodule.mem_span_range_iff_exists_fun]

/-- Kernel Gram matrix $K_{ij} = k(x_i, x_j)$ in a scalar-valued RKHS. -/
noncomputable def rkhsGramMatrix {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) (1 : ℝ)
/-- Definitional unfolding of `rkhsGramMatrix`. -/
theorem rkhsGramMatrix_def {n : ℕ} (x : Fin n → X) :
    rkhsGramMatrix H x = Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) (1 : ℝ) := by rfl
/-- Entrywise evaluation of `rkhsGramMatrix`. -/
@[simp] theorem rkhsGramMatrix_apply {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    rkhsGramMatrix H x i j = RKHS.kernel H (x i) (x j) (1 : ℝ) := by rfl

/-- Kernel expansion $f_{\alpha} = \sum_{i=1}^n \alpha_i k(x_i, \cdot) \in \mathcal{H}$. -/
noncomputable def rkhsComb {n : ℕ} (x : Fin n → X) (α : Fin n → ℝ) : H :=
  ∑ i : Fin n, α i • RKHS.kerFun H (x i) (1 : ℝ)
/-- Definitional unfolding of `rkhsComb`. -/
theorem rkhsComb_def {n : ℕ} (x : Fin n → X) (α : Fin n → ℝ) :
    rkhsComb H x α = ∑ i : Fin n, α i • RKHS.kerFun H (x i) (1 : ℝ) := by rfl
/-- Pointwise evaluation of a kernel expansion `rkhsComb`. -/
@[simp] theorem rkhsComb_apply {n : ℕ} (x : Fin n → X) (α : Fin n → ℝ) (z : X) :
    rkhsComb H x α z = ∑ i : Fin n, α i * RKHS.kernel H z (x i) (1 : ℝ) := by
  rw [rkhsComb_def, ← RKHS.eval_apply z (∑ i : Fin n, α i • RKHS.kerFun H (x i) (1 : ℝ)),
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, RKHS.eval_apply, RKHS.kerFun_apply]

/-- Sample-point vector evaluation $(f_{\alpha}(x_1), \dots, f_{\alpha}(x_n))^{\top} = K \alpha$. -/
theorem rkhsComb_eval_eq_mulVec {n : ℕ} (x : Fin n → X) (α : Fin n → ℝ) :
    (fun i : Fin n ↦ rkhsComb H x α (x i)) = rkhsGramMatrix H x *ᵥ α := by
  ext i; rw [rkhsComb_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rkhsGramMatrix_apply, mul_comm]

private lemma inner_kerFun_one_eq_kernel {y z : X} :
    ⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H z (1 : ℝ)⟫ = RKHS.kernel H y z (1 : ℝ) := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply, conj_trivial, mul_one]

/-- Squared Hilbert norm $\|\sum_i \alpha_i k(x_i, \cdot)\|_{\mathcal{H}}^2$ equals
$\alpha^{\top} K \alpha$. -/
theorem norm_rkhsComb_sq {n : ℕ} (x : Fin n → X) (α : Fin n → ℝ) :
    ‖rkhsComb H x α‖ ^ 2 = α ⬝ᵥ (rkhsGramMatrix H x *ᵥ α) := by
  rw [rkhsComb_def, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    inner_kerFun_one_eq_kernel, dotProduct, Matrix.mulVec, Finset.mul_sum, rkhsGramMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `rkhsGramMatrix H x` is symmetric and positive semidefinite. -/
theorem posSemidef_rkhsGramMatrix {n : ℕ} (x : Fin n → X) : (rkhsGramMatrix H x).PosSemidef := by
  have hsym : (rkhsGramMatrix H x).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, rkhsGramMatrix_apply]
    rw [← inner_kerFun_one_eq_kernel H, real_inner_comm, inner_kerFun_one_eq_kernel H]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun α ↦ ?_
  rw [star_trivial, ← norm_rkhsComb_sq H x α]; exact sq_nonneg _

/-- Representer theorem: projecting onto $S = \mathrm{span}\{k(x_i, \cdot)\}$ preserves sample
evaluations $f(x_i)$ and strictly decreases $\|f\|_{\mathcal{H}}^2$ when $f \notin S$, so for
$\lambda > 0$ every minimizer of `krlmGeneralObj` has a finite kernel expansion. -/
theorem rkhs_representer_theorem {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ f : H, ∃ fS ∈ rkhsSpan H x,
      (∀ i : Fin n, f (x i) = fS (x i)) ∧ ‖f‖ ^ 2 = ‖fS‖ ^ 2 + ‖f - fS‖ ^ 2 ∧
      krlmGeneralObj H ℓ x y lam fS ≤ krlmGeneralObj H ℓ x y lam f ∧
      (f ∉ rkhsSpan H x → krlmGeneralObj H ℓ x y lam fS < krlmGeneralObj H ℓ x y lam f)) ∧
    (∀ fHat : H, IsMinOn (krlmGeneralObj H ℓ x y lam) Set.univ fHat →
      ∃ α : Fin n → ℝ, rkhsComb H x α = fHat) := by
  have : FiniteDimensional ℝ (rkhsSpan H x) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace (rkhsSpan H x) := FiniteDimensional.completeSpace ℝ (rkhsSpan H x)
  have hproj : ∀ f : H, ∃ fS ∈ rkhsSpan H x,
      (∀ i : Fin n, f (x i) = fS (x i)) ∧ ‖f‖ ^ 2 = ‖fS‖ ^ 2 + ‖f - fS‖ ^ 2 ∧
      krlmGeneralObj H ℓ x y lam fS ≤ krlmGeneralObj H ℓ x y lam f ∧
      (f ∉ rkhsSpan H x → krlmGeneralObj H ℓ x y lam fS < krlmGeneralObj H ℓ x y lam f) := by
    intro f; let fS : H := (rkhsSpan H x).starProjection f
    refine ⟨fS, Submodule.starProjection_apply_mem (rkhsSpan H x) f, ?_⟩
    have horth : f - fS ∈ (rkhsSpan H x)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hev : ∀ i : Fin n, f (x i) = fS (x i) := fun i ↦ by
      have h0 : ⟪RKHS.kerFun H (x i) (1 : ℝ), f - fS⟫ = 0 :=
        (Submodule.mem_orthogonal (rkhsSpan H x) (f - fS)).mp horth _
          (by rw [rkhsSpan_def]; exact Submodule.subset_span ⟨i, rfl⟩)
      rw [real_inner_comm, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul] at h0
      change (f - fS) (x i) = 0 at h0; rw [RKHS.coe_sub, Pi.sub_apply] at h0; linarith
    have hnorm : ‖f‖ ^ 2 = ‖fS‖ ^ 2 + ‖f - fS‖ ^ 2 := by
      conv_lhs => rw [← add_sub_cancel fS f]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real
        ((Submodule.mem_orthogonal (rkhsSpan H x) (f - fS)).mp horth fS
          (Submodule.starProjection_apply_mem (rkhsSpan H x) f))
    have hloss : (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (y i) (fS (x i)) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (y i) (f (x i)) :=
      congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hev i])
    refine ⟨hev, hnorm, by
        simp only [krlmGeneralObj_apply, hloss, hnorm]; nlinarith [sq_nonneg ‖f - fS‖],
      fun hnot ↦ ?_⟩
    have hpos : 0 < ‖f - fS‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hnot (sub_eq_zero.mp h0 ▸ Submodule.starProjection_apply_mem (rkhsSpan H x) f))
    simp only [krlmGeneralObj_apply, hloss, hnorm]; nlinarith
  refine ⟨hproj, fun fHat hmin ↦ ?_⟩
  have hmem : fHat ∈ rkhsSpan H x := by
    by_contra hnot; obtain ⟨fS, _, _, _, _, hlt⟩ := hproj fHat
    linarith [hlt hnot, show krlmGeneralObj H ℓ x y lam fHat ≤ krlmGeneralObj H ℓ x y lam fS from
      hmin (Set.mem_univ _)]
  obtain ⟨α, hα⟩ := (mem_rkhsSpan_iff H x fHat).mp hmem; exact ⟨α, by rw [rkhsComb_def, hα]⟩

/-- Evaluating `krrObjective` on `rkhsComb H x α` equals `krrDualObjective (rkhsGramMatrix H x)`. -/
theorem krrObjective_rkhsComb {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (α : Fin n → ℝ) :
    krrObjective H x y lam (rkhsComb H x α) = krrDualObjective (rkhsGramMatrix H x) y lam α := by
  rw [krrObjective_apply, krrDualObjective_apply, norm_rkhsComb_sq H]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [congrFun (rkhsComb_eval_eq_mulVec H x α) i, sub_sq_comm]

end WithCompleteSpace

/-- For PSD $K$, $\lambda > 0$, and $n \ge 1$, $K + (\lambda n) I$ is positive definite, hence
invertible. -/
theorem posDef_add_smul_one {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      IsUnit (K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  have hpd := Matrix.PosDef.posSemidef_add hK
    (Matrix.PosDef.one.smul (mul_pos hlam (Nat.cast_pos.mpr (NeZero.pos n))))
  ⟨hpd, hpd.isUnit⟩

private lemma weighted_ridge_min_iff {n : ℕ} [NeZero n] {K W : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hW : W.PosDef) (z : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hunit : IsUnit (W * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (α : Fin n → ℝ) :
    let obj : (Fin n → ℝ) → ℝ := fun β ↦
      (1 / (n : ℝ)) * ((K *ᵥ β - z) ⬝ᵥ (W *ᵥ (K *ᵥ β - z))) + lam * (β ⬝ᵥ (K *ᵥ β))
    let A := W * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let αHat := A⁻¹ *ᵥ (W *ᵥ z)
    let δ := α - αHat
    obj α = obj αHat +
        ((1 / (n : ℝ)) * ((K *ᵥ δ) ⬝ᵥ (W *ᵥ (K *ᵥ δ))) + lam * (δ ⬝ᵥ (K *ᵥ δ))) ∧
    obj αHat ≤ obj α ∧ (IsMinOn obj Set.univ α ↔ K *ᵥ δ = 0) ∧
    (K *ᵥ δ = 0 ↔ K *ᵥ (A *ᵥ α - W *ᵥ z) = 0) := by
  intro obj A αHat δ
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsymK : Kᵀ = K := (Matrix.isHermitian_iff_isSymm.mp hK.isHermitian).eq
  have hsymW : Wᵀ = W := (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian).eq
  have hAα : A *ᵥ αHat = W *ᵥ z := by
    dsimp [αHat]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((A.isUnit_iff_isUnit_det).mp hunit), Matrix.one_mulVec]
  have hWKαHat : W *ᵥ (K *ᵥ αHat - z) = -((lam * (n : ℝ)) • αHat) := by
    have hsplit : A *ᵥ αHat = W *ᵥ (K *ᵥ αHat) + (lam * (n : ℝ)) • αHat := by
      dsimp [A]; rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, ← hAα, hsplit]; ext i; simp
  have hsymK_dot : ∀ u v : Fin n → ℝ, (K *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (K *ᵥ v) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymK, dotProduct_comm]
  have hsymW_dot : ∀ u v : Fin n → ℝ, u ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (W *ᵥ u) := fun u v ↦ by
    rw [dotProduct_comm u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymW]
  have hquad_exp : ∀ β : Fin n → ℝ, obj β = obj αHat +
      ((1 / (n : ℝ)) * ((K *ᵥ (β - αHat)) ⬝ᵥ (W *ᵥ (K *ᵥ (β - αHat)))) +
        lam * ((β - αHat) ⬝ᵥ (K *ᵥ (β - αHat)))) := fun β ↦ by
    set d := β - αHat; have hβ : β = αHat + d := by dsimp [d]; abel
    have hKd : K *ᵥ β - z = (K *ᵥ αHat - z) + K *ᵥ d := by
      rw [hβ, Matrix.mulVec_add]; ext i; simp; ring
    have hW_quad : (K *ᵥ β - z) ⬝ᵥ (W *ᵥ (K *ᵥ β - z)) =
        (K *ᵥ αHat - z) ⬝ᵥ (W *ᵥ (K *ᵥ αHat - z)) +
          2 * ((K *ᵥ d) ⬝ᵥ (W *ᵥ (K *ᵥ αHat - z))) + (K *ᵥ d) ⬝ᵥ (W *ᵥ (K *ᵥ d)) := by
      rw [hKd, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hsymW_dot (K *ᵥ αHat - z) (K *ᵥ d)]; ring
    have hcross : (K *ᵥ d) ⬝ᵥ (W *ᵥ (K *ᵥ αHat - z)) =
        -((lam * (n : ℝ)) * (d ⬝ᵥ (K *ᵥ αHat))) := by
      rw [hWKαHat, dotProduct_neg, dotProduct_smul, smul_eq_mul, hsymK_dot d αHat]
    have hK_quad : β ⬝ᵥ (K *ᵥ β) =
        αHat ⬝ᵥ (K *ᵥ αHat) + 2 * (d ⬝ᵥ (K *ᵥ αHat)) + d ⬝ᵥ (K *ᵥ d) := by
      conv_lhs => rw [hβ, Matrix.mulVec_add]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm αHat (K *ᵥ d),
        hsymK_dot d αHat]; ring
    dsimp only [obj]; rw [hW_quad, hcross, hK_quad]; have : (n : ℝ) ≠ 0 := hn.ne'; field_simp; ring
  have hnonneg : ∀ d : Fin n → ℝ,
      0 ≤ (1 / (n : ℝ)) * ((K *ᵥ d) ⬝ᵥ (W *ᵥ (K *ᵥ d))) + lam * (d ⬝ᵥ (K *ᵥ d)) := fun d ↦ by
    have hw1 := hW.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ d)
    have hk1 := hK.dotProduct_mulVec_nonneg d; rw [star_trivial] at hw1 hk1
    exact add_nonneg (mul_nonneg (by positivity) hw1) (mul_nonneg hlam.le hk1)
  have hexpand := hquad_exp α
  refine ⟨hexpand, by rw [hexpand]; exact le_add_of_nonneg_right (hnonneg δ),
    ⟨fun hmin ↦ ?_, fun h0 β _ ↦ ?_⟩, ?_⟩
  · have hle' : obj α ≤ obj αHat := hmin (Set.mem_univ _)
    have hw1 := hW.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ δ)
    have hk1 := hK.dotProduct_mulVec_nonneg δ; rw [star_trivial] at hw1 hk1
    have h1 : 0 ≤ (1 / (n : ℝ)) * ((K *ᵥ δ) ⬝ᵥ (W *ᵥ (K *ᵥ δ))) := mul_nonneg (by positivity) hw1
    have hdot0 : δ ⬝ᵥ (K *ᵥ δ) = 0 := by nlinarith [hexpand, hnonneg δ]
    rw [← star_trivial δ] at hdot0; exact hK.dotProduct_mulVec_zero_iff.mp hdot0
  · change obj α ≤ obj β
    rw [hexpand, show (1 / (n : ℝ)) * ((K *ᵥ δ) ⬝ᵥ (W *ᵥ (K *ᵥ δ))) + lam * (δ ⬝ᵥ (K *ᵥ δ)) = 0
      by simp [h0], add_zero, hquad_exp β]; exact le_add_of_nonneg_right (hnonneg (β - αHat))
  · have hKAδ : K *ᵥ (A *ᵥ δ) = K *ᵥ (W *ᵥ (K *ᵥ δ)) + (lam * (n : ℝ)) • (K *ᵥ δ) := by
      dsimp [A]; rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [show A *ᵥ α - W *ᵥ z = A *ᵥ δ by dsimp [δ]; rw [Matrix.mulVec_sub, hAα]]
    refine ⟨fun h0 ↦ by simp [hKAδ, h0], fun hKA0 ↦ ?_⟩
    have hdot0 : δ ⬝ᵥ (K *ᵥ (A *ᵥ δ)) = 0 := by rw [hKA0, dotProduct_zero]
    rw [hKAδ, dotProduct_add, dotProduct_smul, smul_eq_mul, ← hsymK_dot] at hdot0
    have hk1 := hK.dotProduct_mulVec_nonneg δ; rw [star_trivial] at hk1
    have hnon2 : 0 ≤ (lam * (n : ℝ)) * (δ ⬝ᵥ (K *ᵥ δ)) := mul_nonneg (mul_pos hlam hn).le hk1
    by_contra hne; have hpos := hW.dotProduct_mulVec_pos hne; rw [star_trivial] at hpos; linarith

/-- Exact KRR quadratic decomposition, global dual optimality characterization
$\alpha - (K + \lambda n I)^{-1} y \in \ker(K) \iff K((K + \lambda n I)\alpha - y) = 0$,
and optimality of $\hat{\alpha} = (K + \lambda n I)^{-1} y$. -/
theorem krrDualObjective_min_iff {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (α : Fin n → ℝ) :
    let M := K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let αHat := M⁻¹ *ᵥ y
    let δ := α - αHat
    krrDualObjective K y lam α = krrDualObjective K y lam αHat +
        ((1 / (n : ℝ)) * ∑ i : Fin n, (K *ᵥ δ) i ^ 2 + lam * (δ ⬝ᵥ (K *ᵥ δ))) ∧
    krrDualObjective K y lam αHat ≤ krrDualObjective K y lam α ∧
    (IsMinOn (krrDualObjective K y lam) Set.univ α ↔ K *ᵥ δ = 0) ∧
    (K *ᵥ δ = 0 ↔ K *ᵥ (M *ᵥ α - y) = 0) := by
  have hunit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) * K +
      (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.one_mul]; exact (posDef_add_smul_one hK hlam).2
  have hw := weighted_ridge_min_iff hK Matrix.PosDef.one y hlam hunit α
  have h1 : (fun β : Fin n → ℝ ↦ (1 / (n : ℝ)) * ((K *ᵥ β - y) ⬝ᵥ (K *ᵥ β - y)) +
      lam * (β ⬝ᵥ (K *ᵥ β))) = krrDualObjective K y lam := by
    ext β; simp [krrDualObjective_apply, dotProduct, sq]
  have h2 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = ∑ i : Fin n, u i ^ 2 := fun u ↦ by simp [dotProduct, sq]
  simp only [Matrix.one_mul, Matrix.one_mulVec] at hw
  simp only [h1] at hw; simp only [h2] at hw; exact hw

/-- Unique RKHS global minimizer $\hat{f} = \sum_i \hat{\alpha}_i k(x_i, \cdot)$ with
$\hat{\alpha} = (K + \lambda n I)^{-1} y$. -/
theorem krr_unique_rkhs_minimizer [CompleteSpace H] {n : ℕ} [NeZero n] (x : Fin n → X)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let K := rkhsGramMatrix H x
    let αHat := (K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y
    let fHat := rkhsComb H x αHat
    IsMinOn (krrObjective H x y lam) Set.univ fHat ∧
      ∀ f : H, IsMinOn (krrObjective H x y lam) Set.univ f ↔ f = fHat := by
  intro K αHat fHat
  have hK : K.PosSemidef := posSemidef_rkhsGramMatrix H x
  have hrep := rkhs_representer_theorem H (fun yi fi ↦ (yi - fi) ^ 2) x y hlam
  have hfHat_min : IsMinOn (krrObjective H x y lam) Set.univ fHat := fun f _ ↦ by
    obtain ⟨fS, hfS_mem, _, _, hfS, _⟩ := hrep.1 f
    obtain ⟨α, hα⟩ := (mem_rkhsSpan_iff H x fS).mp hfS_mem
    have hdual := (krrDualObjective_min_iff hK y hlam α).2.1
    rw [← krrObjective_rkhsComb H x y lam αHat, ← krrObjective_rkhsComb H x y lam α,
      ← show fS = rkhsComb H x α by rw [rkhsComb_def, hα]] at hdual
    exact hdual.trans hfS
  refine ⟨hfHat_min, fun f ↦ ⟨fun hf ↦ ?_, fun heq ↦ heq ▸ hfHat_min⟩⟩
  obtain ⟨α, rfl⟩ := hrep.2 f hf
  have hmin_dual : IsMinOn (krrDualObjective K y lam) Set.univ α := fun β _ ↦ by
    change krrDualObjective K y lam α ≤ krrDualObjective K y lam β
    rw [← krrObjective_rkhsComb H x y lam α, ← krrObjective_rkhsComb H x y lam β]
    exact hf (Set.mem_univ _)
  have hKδ : K *ᵥ (α - αHat) = 0 := (krrDualObjective_min_iff hK y hlam α).2.2.1.mp hmin_dual
  have hf0 : rkhsComb H x (α - αHat) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_rkhsComb_sq H, hKδ, dotProduct_zero]))
  exact sub_eq_zero.mp ((show rkhsComb H x (α - αHat) = rkhsComb H x α - fHat by
    simp only [rkhsComb_def, fHat, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]) ▸ hf0)

/-- Source erratum: the true KRR gradient factors as $\frac{2}{n} K((K + \lambda n I)\alpha - y)$;
replacing `(K + λ n I) α` by `K α + λ n 1` fails whenever `α ≠ 1`. -/
theorem krr_gradient_grouping_erratum :
    (∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ) (lam : ℝ), (n : ℝ) ≠ 0 →
      (2 / (n : ℝ)) • (K *ᵥ (K *ᵥ α - y)) + (2 * lam) • (K *ᵥ α) =
        (2 / (n : ℝ)) •
          (K *ᵥ ((K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ α - y))) ∧
    (let K : Matrix (Fin 2) (Fin 2) ℝ := 1; let α : Fin 2 → ℝ := ![1, 0]; let lam : ℝ := 1
     K *ᵥ α + (lam * 2) • (fun _ : Fin 2 ↦ (1 : ℝ)) ≠
       (K + (lam * 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ α) := by
  refine ⟨fun K y α lam hn ↦ ?_, fun h ↦ ?_⟩
  · ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_smul]; field_simp; ring
  · have h1 := congrFun h 1; simp [Matrix.add_mulVec, Matrix.smul_mulVec] at h1

end KernelRidgeRegression

/-! ### 3. Multiple Multivariate Linear Model (MMLM) -/

/-- First $2 \times 2$ factor matrix $A$ in the Kronecker product example. -/
def mmlmExampleA : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![1, 3]]
/-- Definitional unfolding of `mmlmExampleA`. -/
theorem mmlmExampleA_def : mmlmExampleA = ![![2, 0], ![1, 3]] := by rfl
/-- Entrywise evaluation of `mmlmExampleA`. -/
@[simp] theorem mmlmExampleA_apply (i j : Fin 2) :
    mmlmExampleA i j = ![![2, 0], ![1, 3]] i j := by rfl

/-- Second $2 \times 2$ factor matrix $B$ in the Kronecker product example. -/
def mmlmExampleB : Matrix (Fin 2) (Fin 2) ℝ := ![![5, -1], ![-1, 4]]
/-- Definitional unfolding of `mmlmExampleB`. -/
theorem mmlmExampleB_def : mmlmExampleB = ![![5, -1], ![-1, 4]] := by rfl
/-- Entrywise evaluation of `mmlmExampleB`. -/
@[simp] theorem mmlmExampleB_apply (i j : Fin 2) :
    mmlmExampleB i j = ![![5, -1], ![-1, 4]] i j := by rfl

/-- Exact verification of the $2 \times 2$ Kronecker product example via
`Matrix.kronecker` (`⊗ₖ`). -/
theorem mmlm_kronecker_two_by_two_example :
    (mmlmExampleA ⊗ₖ mmlmExampleB).submatrix (@finProdFinEquiv 2 2).symm
        (@finProdFinEquiv 2 2).symm =
      ![![10, -2, 0, 0], ![-2, 8, 0, 0], ![5, -1, 15, -3], ![-1, 4, -3, 12]] := by
  have hs : ∀ k : Fin 4, (@finProdFinEquiv 2 2).symm k = ![(0, 0), (0, 1), (1, 0), (1, 1)] k :=
    fun k ↦ by fin_cases k <;> decide
  ext i j; simp only [Matrix.submatrix_apply, hs]
  fin_cases i <;> fin_cases j <;> simp [Matrix.kroneckerMap_apply] <;> norm_num

/-- Column-major matrix vectorization $\mathrm{vec}(M)$ stacking columns $M_{\cdot j}$. -/
def vecCol {ι κ α : Type*} (M : Matrix ι κ α) : κ × ι → α := fun p ↦ M p.2 p.1
/-- Definitional unfolding of `vecCol`. -/
theorem vecCol_def {ι κ α : Type*} (M : Matrix ι κ α) : vecCol M = fun p ↦ M p.2 p.1 := by rfl
/-- Entrywise evaluation of `vecCol`. -/
@[simp] theorem vecCol_apply {ι κ α : Type*} (M : Matrix ι κ α) (j : κ) (i : ι) :
    vecCol M (j, i) = M i j := by rfl

/-- Row-major matrix vectorization stacking rows $M_{i \cdot}$. -/
def vecRow {ι κ α : Type*} (M : Matrix ι κ α) : ι × κ → α := fun p ↦ M p.1 p.2
/-- Definitional unfolding of `vecRow`. -/
theorem vecRow_def {ι κ α : Type*} (M : Matrix ι κ α) : vecRow M = fun p ↦ M p.1 p.2 := by rfl
/-- Entrywise evaluation of `vecRow`. -/
@[simp] theorem vecRow_apply {ι κ α : Type*} (M : Matrix ι κ α) (i : ι) (j : κ) :
    vecRow M (i, j) = M i j := by rfl

/-- Row vectorization of $M$ equals column vectorization of $M^{\top}$. -/
theorem vecRow_eq_vecCol_transpose {ι κ α : Type*} (M : Matrix ι κ α) :
    vecRow M = vecCol Mᵀ := by ext ⟨i, j⟩; rfl

/-- Column-picture Kronecker identity $\mathrm{vec}(X \Theta) = (I_{\rho} \otimes X)
\mathrm{vec}(\Theta)$ and column-wise decomposition of $Y = X \Theta + E$. -/
theorem mmlm_column_picture {ι κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (Θ : Matrix κ ρ ℝ) (E : Matrix ι ρ ℝ) :
    vecCol (X * Θ) = ((1 : Matrix ρ ρ ℝ) ⊗ₖ X) *ᵥ vecCol Θ ∧
      vecCol (X * Θ + E) = ((1 : Matrix ρ ρ ℝ) ⊗ₖ X) *ᵥ vecCol Θ + vecCol E ∧
      (∀ j : ρ, (fun i : ι ↦ (X * Θ + E) i j) =
        X *ᵥ (fun k : κ ↦ Θ k j) + fun i : ι ↦ E i j) := by
  have hmul : vecCol (X * Θ) = ((1 : Matrix ρ ρ ℝ) ⊗ₖ X) *ᵥ vecCol Θ := by
    ext ⟨j, i⟩; rw [vecCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine ⟨hmul, ?_, fun j ↦ ?_⟩
  · ext ⟨j, i⟩; simpa [vecCol_apply] using congrArg (· + E i j) (congrFun hmul (j, i))
  · ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Row-picture Kronecker identity $\mathrm{vec}((X \Theta)^{\top}) =
(X \otimes I_{\rho})\mathrm{vec}(\Theta^{\top})$ and row-wise decomposition
of $Y = X \Theta + E$. -/
theorem mmlm_row_picture {ι κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (Θ : Matrix κ ρ ℝ) (E : Matrix ι ρ ℝ) :
    vecCol (X * Θ)ᵀ = (X ⊗ₖ (1 : Matrix ρ ρ ℝ)) *ᵥ vecCol Θᵀ ∧
      vecCol (X * Θ + E)ᵀ = (X ⊗ₖ (1 : Matrix ρ ρ ℝ)) *ᵥ vecCol Θᵀ + vecCol Eᵀ ∧
      (∀ i : ι, (fun j : ρ ↦ (X * Θ + E) i j) = Θᵀ *ᵥ (X i) + E i) ∧
      (∀ i : ι, (Matrix.replicateRow Unit (X i) ⊗ₖ (1 : Matrix ρ ρ ℝ)) *ᵥ vecCol Θᵀ +
          vecCol (Matrix.replicateRow Unit (E i))ᵀ =
        vecCol (Matrix.replicateRow Unit (fun j : ρ ↦ (X * Θ + E) i j))ᵀ) := by
  have hmul : vecCol (X * Θ)ᵀ = (X ⊗ₖ (1 : Matrix ρ ρ ℝ)) *ᵥ vecCol Θᵀ := by
    ext ⟨i, j⟩; rw [vecCol_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine ⟨hmul, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext ⟨i, j⟩; simpa [vecCol_apply] using congrArg (· + E i j) (congrFun hmul (i, j))
  · ext j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  · ext ⟨_, j⟩; rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Matrix.one_apply, Matrix.mul_apply]

/-- Source erratum: for a $1 \times d$ covariate row $X_i$ and $d \times p$ parameter matrix
$\Theta$, the Kronecker product $X_i \otimes \Theta$ has dimensions $d \times (dp)$ rather than
$1 \times p$ whenever $d \ge 2$ and $p \ge 1$. -/
theorem mmlm_row_kronecker_dimension_erratum {d p : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) :
    Fintype.card (Fin 1 × Fin d) ≠ Fintype.card (Fin 1) ∧
      Fintype.card (Fin d × Fin p) ≠ Fintype.card (Fin p) ∧
      Fintype.card ((Fin 1 × Fin d) × (Fin d × Fin p)) ≠ Fintype.card (Fin 1 × Fin p) := by
  simp only [Fintype.card_prod, Fintype.card_fin, one_mul]
  have h1 : 2 * p ≤ d * p := Nat.mul_le_mul_right p hd
  have h2 : 4 * p ≤ d * (d * p) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right p (Nat.mul_le_mul hd hd)
  exact ⟨by omega, by omega, by omega⟩

/-! ### 4. Generalized Linear Models, Logistic Regression, and Kernel Logistic Regression -/

/-- Logit (log-odds) transformation $\mathrm{logit}(p) = \log(p / (1 - p))$. -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))
/-- Definitional unfolding of `logit`. -/
theorem logit_def : logit = fun p ↦ Real.log (p / (1 - p)) := by rfl
/-- Evaluation of `logit`. -/
@[simp] theorem logit_apply (p : ℝ) : logit p = Real.log (p / (1 - p)) := by rfl

/-- Sigmoid rational-exponential representation $\sigma(u) = e^u / (1 + e^u)$. -/
theorem sigmoid_eq_exp_div (u : ℝ) : Real.sigmoid u = Real.exp u / (1 + Real.exp u) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have : 1 + Real.exp u ≠ 0 := by positivity
  field_simp; ring

/-- Logit is left-inverse to sigmoid on all of $\mathbb{R}$: $\mathrm{logit}(\sigma(u)) = u$. -/
theorem logit_sigmoid (u : ℝ) : logit (Real.sigmoid u) = u := by
  rw [logit_apply, ← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg, Real.exp_neg]
  have : (0 : ℝ) < 1 + (Real.exp u)⁻¹ := by positivity
  have : (0 : ℝ) < 1 + Real.exp u := by positivity
  rw [show (1 + (Real.exp u)⁻¹)⁻¹ / (1 + Real.exp u)⁻¹ = Real.exp u by field_simp; ring,
    Real.log_exp]

/-- Sigmoid is left-inverse to logit on $(0, 1)$: $\sigma(\mathrm{logit}(p)) = p$. -/
theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Real.sigmoid (logit p) = p := by
  rw [Real.sigmoid_def, logit_apply, Real.exp_neg, Real.exp_log (div_pos hp0 (sub_pos.mpr hp1))]
  field_simp; ring

/-- Decision boundary $p = 1/2 \iff \mathrm{logit}(1/2) = 0 \iff \sigma(0) = 1/2$. -/
theorem glm_decision_boundary : logit (1 / 2) = 0 ∧ Real.sigmoid 0 = 1 / 2 :=
  ⟨by rw [logit_apply]; norm_num, by rw [Real.sigmoid_zero]; norm_num⟩

/-- Binary $0/1$ misclassification loss $\ell_{0/1}(y, v) = \mathbf{1}_{y v \le 0}$. -/
noncomputable def zeroOneLoss (y v : ℝ) : ℝ := if 0 < y * v then 0 else 1
/-- Definitional unfolding of `zeroOneLoss`. -/
theorem zeroOneLoss_def : zeroOneLoss = fun y v ↦ if 0 < y * v then 0 else 1 := by rfl
/-- Evaluation of `zeroOneLoss`. -/
@[simp] theorem zeroOneLoss_apply (y v : ℝ) : zeroOneLoss y v = if 0 < y * v then 0 else 1 := by
  rfl

/-- Equivalence of `zeroOneLoss y v` with `if y = Real.sign v then 0 else 1` for
$y \in \{-1, 1\}$. -/
theorem zeroOneLoss_eq_sign {y v : ℝ} (hy : y = 1 ∨ y = -1) :
    zeroOneLoss y v = if y = Real.sign v then 0 else 1 := by
  rw [zeroOneLoss_apply]
  rcases lt_trichotomy v 0 with hv | rfl | hv <;>
    [rw [Real.sign_of_neg hv]; rw [Real.sign_zero]; rw [Real.sign_of_pos hv]] <;>
    rcases hy with rfl | rfl <;> split_ifs <;> first | rfl | linarith | simp_all

/-- Positive scaling invariance $\ell_{0/1}(y, c v) = \ell_{0/1}(y, v)$ for $c > 0$. -/
theorem zeroOneLoss_smul_pos (y v : ℝ) {c : ℝ} (hc : 0 < c) :
    zeroOneLoss y (c * v) = zeroOneLoss y v := by
  simp only [zeroOneLoss_apply, show y * (c * v) = c * (y * v) by ring,
    mul_pos_iff_of_pos_left hc]

/-- Non-attainment of the regularized $0/1$-loss infimum: for strictly separable data and
$\lambda > 0$, $n \ge 1$, the objective has infimum $0$ over $\mathcal{H}$ yet attains
no minimum. -/
theorem zeroOneLoss_krlm_nonattainment {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] {n : ℕ} [NeZero n] (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {f₀ : H} (hsep : ∀ i : Fin n, 0 < y i * f₀ (x i)) :
    let obj := krlmGeneralObj H zeroOneLoss x y lam
    (∀ f : H, 0 < obj f) ∧ (∀ ε : ℝ, 0 < ε → ∃ f : H, obj f < ε) ∧
      IsGLB (Set.range obj) 0 ∧ (¬ ∃ f : H, obj f = 0) ∧ (¬ ∃ f : H, IsMinOn obj Set.univ f) := by
  intro obj
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpos : ∀ f : H, 0 < obj f := fun f ↦ by
    dsimp only [obj]; rw [krlmGeneralObj_apply]
    by_cases hf : f = 0
    · subst hf; simp [zeroOneLoss_apply, hn.ne']
    · have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, zeroOneLoss (y i) (f (x i)) := mul_nonneg
        (by positivity)
        (Finset.sum_nonneg fun i _ ↦ by rw [zeroOneLoss_apply]; split_ifs <;> norm_num)
      linarith [mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hf))]
  have hlt_eps : ∀ ε : ℝ, 0 < ε → ∃ f : H, obj f < ε := fun ε hε ↦ by
    let c : ℝ := Real.sqrt (ε / (2 * lam * (‖f₀‖ ^ 2 + 1)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hloss0 : ∀ i : Fin n, zeroOneLoss (y i) ((c • f₀) (x i)) = 0 := fun i ↦ by
      rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, zeroOneLoss_smul_pos _ _ hc_pos,
        zeroOneLoss_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hsep i) h
    have hlt1 : ‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hcsq : c ^ 2 = ε / (2 * lam * (‖f₀‖ ^ 2 + 1)) := Real.sq_sqrt (by positivity)
    refine ⟨c • f₀, ?_⟩
    simp only [obj, krlmGeneralObj_apply, hloss0, Finset.sum_const_zero, mul_zero, zero_add,
      norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, hcsq]
    rw [show lam * (ε / (2 * lam * (‖f₀‖ ^ 2 + 1)) * ‖f₀‖ ^ 2) =
      (ε / 2) * (‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 + 1)) by field_simp]; nlinarith
  refine ⟨hpos, hlt_eps, ⟨fun _ ⟨f, hf⟩ ↦ hf ▸ (hpos f).le, fun b hb ↦ by
    by_contra hlt; obtain ⟨f, hf⟩ := hlt_eps b (lt_of_not_ge hlt); linarith [hb ⟨f, rfl⟩]⟩,
    fun ⟨f, hf⟩ ↦ (hpos f).ne' hf, fun ⟨f, hf⟩ ↦ by
      obtain ⟨g, hg⟩ := hlt_eps (obj f) (hpos f)
      have hle : obj f ≤ obj g := hf (Set.mem_univ g); linarith⟩

/-- Logistic loss $\ell_{\mathrm{logistic}}(u) = \log(1 + e^{-u})$. -/
noncomputable def logisticLoss (u : ℝ) : ℝ := Real.log (1 + Real.exp (-u))
/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def : logisticLoss = fun u ↦ Real.log (1 + Real.exp (-u)) := by rfl
/-- Evaluation of `logisticLoss`. -/
@[simp] theorem logisticLoss_apply (u : ℝ) : logisticLoss u = Real.log (1 + Real.exp (-u)) := by
  rfl

/-- Strict positivity $\ell_{\mathrm{logistic}}(u) > 0$ for all $u \in \mathbb{R}$. -/
theorem logisticLoss_pos (u : ℝ) : 0 < logisticLoss u :=
  Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos (-u)))

/-- Probabilistic form $\ell_{\mathrm{logistic}}(u) = -\log(\sigma(u))$. -/
theorem logisticLoss_eq_neg_log_sigmoid (u : ℝ) :
    logisticLoss u = -Real.log (Real.sigmoid u) := by
  rw [logisticLoss_apply, Real.sigmoid_def, Real.log_inv, neg_neg]

/-- First derivative of logistic loss: $\ell'_{\mathrm{logistic}}(u) = -\sigma(-u)$. -/
theorem hasDerivAt_logisticLoss (u : ℝ) : HasDerivAt logisticLoss (-Real.sigmoid (-u)) u := by
  have h2 := (((hasDerivAt_neg u).exp).const_add 1).log (by positivity)
  have hval : (Real.exp (-u) * -1) / (1 + Real.exp (-u)) = -Real.sigmoid (-u) := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
    have : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity
    have : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp; ring
  rwa [← logisticLoss_def, hval] at h2

/-- Pointwise derivative value `deriv logisticLoss u = -Real.sigmoid (-u)`. -/
theorem deriv_logisticLoss_eq (u : ℝ) : deriv logisticLoss u = -Real.sigmoid (-u) :=
  (hasDerivAt_logisticLoss u).deriv

/-- Second derivative of logistic loss: $\ell''_{\mathrm{logistic}}(u) = \sigma(u)\sigma(-u)$. -/
theorem hasDerivAt_deriv_logisticLoss (u : ℝ) :
    HasDerivAt (deriv logisticLoss) (Real.sigmoid u * Real.sigmoid (-u)) u := by
  have hfun : deriv logisticLoss = fun t ↦ Real.sigmoid t - 1 := funext fun t ↦ by
    rw [deriv_logisticLoss_eq, Real.sigmoid_neg]; ring
  rw [hfun]; simpa [Real.sigmoid_neg] using (Real.hasDerivAt_sigmoid u).sub_const 1

/-- Second derivative value `(deriv^[2] logisticLoss) u = Real.sigmoid u * Real.sigmoid (-u)`. -/
theorem deriv2_logisticLoss_eq (u : ℝ) :
    (deriv^[2] logisticLoss) u = Real.sigmoid u * Real.sigmoid (-u) :=
  (hasDerivAt_deriv_logisticLoss u).deriv

/-- Strict convexity of `logisticLoss` on $\mathbb{R}$. -/
theorem strictConvexOn_logisticLoss : StrictConvexOn ℝ Set.univ logisticLoss :=
  strictConvexOn_of_deriv2_pos' convex_univ
    (fun x _ ↦ (hasDerivAt_logisticLoss x).differentiableAt.continuousAt.continuousWithinAt)
    fun u _ ↦ by
      rw [deriv2_logisticLoss_eq]; exact mul_pos (Real.sigmoid_pos u) (Real.sigmoid_pos (-u))

section KLRObjectives

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Primal kernel logistic regression objective
$\frac{1}{n}\sum_{i=1}^n \ell_{\mathrm{logistic}}(y_i f(x_i)) + \lambda \|f\|_{\mathcal{H}}^2$. -/
noncomputable def klrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) : ℝ :=
  krlmGeneralObj H (fun yi fi ↦ logisticLoss (yi * fi)) x y lam f
/-- Definitional unfolding of `klrObjective`. -/
theorem klrObjective_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    klrObjective H x y lam = fun f ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * f (x i)) + lam * ‖f‖ ^ 2 := by rfl
/-- Evaluation of `klrObjective`. -/
@[simp] theorem klrObjective_apply {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) :
    klrObjective H x y lam f =
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * f (x i)) + lam * ‖f‖ ^ 2 := by rfl

/-- Dual KLR objective $\frac{1}{n}\sum_{i=1}^n \ell_{\mathrm{logistic}}(y_i (K\alpha)_i) +
\lambda \alpha^{\top} K \alpha$. -/
noncomputable def klrDualObjective {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * (K *ᵥ α) i) + lam * (α ⬝ᵥ (K *ᵥ α))
/-- Definitional unfolding of `klrDualObjective`. -/
theorem klrDualObjective_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    klrDualObjective K y lam = fun α ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * (K *ᵥ α) i) +
        lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl
/-- Evaluation of `klrDualObjective`. -/
@[simp] theorem klrDualObjective_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : klrDualObjective K y lam α =
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * (K *ᵥ α) i) +
        lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl

/-- Evaluation of `klrObjective` on `rkhsComb H x α` equals
`klrDualObjective (rkhsGramMatrix H x)`. -/
theorem klrObjective_rkhsComb [CompleteSpace H] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) :
    klrObjective H x y lam (rkhsComb H x α) =
      klrDualObjective (rkhsGramMatrix H x) y lam α := by
  rw [klrObjective_apply, klrDualObjective_apply, norm_rkhsComb_sq H]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun (rkhsComb_eval_eq_mulVec H x α) i]

/-- Representer reduction for KLR: for $\lambda > 0$, any minimizer $\hat{f}$ of `klrObjective`
expands as $\sum_{i=1}^n \alpha_i k(x_i, \cdot)$ minimizing `klrDualObjective`. -/
theorem klr_representer_reduction [CompleteSpace H] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (fHat : H)
    (hmin : IsMinOn (klrObjective H x y lam) Set.univ fHat) :
    ∃ α : Fin n → ℝ, rkhsComb H x α = fHat ∧
      IsMinOn (klrDualObjective (rkhsGramMatrix H x) y lam) Set.univ α := by
  obtain ⟨α, hα⟩ :=
    (rkhs_representer_theorem H (fun yi fi ↦ logisticLoss (yi * fi)) x y hlam).2 fHat hmin
  refine ⟨α, hα, fun β _ ↦ ?_⟩
  change klrDualObjective (rkhsGramMatrix H x) y lam α ≤
    klrDualObjective (rkhsGramMatrix H x) y lam β
  rw [← klrObjective_rkhsComb H x y lam α, ← klrObjective_rkhsComb H x y lam β, hα]
  exact hmin (Set.mem_univ _)

end KLRObjectives

/-- Score weight $P_i(\alpha) = \ell'_{\mathrm{logistic}}(y_i (K\alpha)_i) =
-\sigma(-y_i (K\alpha)_i)$. -/
noncomputable def klrGradCoeff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ)
    (i : Fin n) : ℝ := -Real.sigmoid (-(y i * (K *ᵥ α) i))
/-- Definitional unfolding of `klrGradCoeff`. -/
theorem klrGradCoeff_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ) :
    klrGradCoeff K y α = fun i ↦ -Real.sigmoid (-(y i * (K *ᵥ α) i)) := by rfl
/-- Coordinatewise evaluation of `klrGradCoeff`. -/
@[simp] theorem klrGradCoeff_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ)
    (i : Fin n) : klrGradCoeff K y α i = -Real.sigmoid (-(y i * (K *ᵥ α) i)) := by rfl

/-- IRLS diagonal weight $W_i(\alpha) = \ell''_{\mathrm{logistic}}(y_i (K\alpha)_i) =
\sigma(y_i (K\alpha)_i) \sigma(-y_i (K\alpha)_i)$. -/
noncomputable def klrWeight {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ)
    (i : Fin n) : ℝ := Real.sigmoid (y i * (K *ᵥ α) i) * Real.sigmoid (-(y i * (K *ᵥ α) i))
/-- Definitional unfolding of `klrWeight`. -/
theorem klrWeight_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ) :
    klrWeight K y α = fun i ↦
      Real.sigmoid (y i * (K *ᵥ α) i) * Real.sigmoid (-(y i * (K *ᵥ α) i)) := by rfl
/-- Coordinatewise evaluation of `klrWeight`. -/
@[simp] theorem klrWeight_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ)
    (i : Fin n) : klrWeight K y α i =
      Real.sigmoid (y i * (K *ᵥ α) i) * Real.sigmoid (-(y i * (K *ᵥ α) i)) := by rfl

/-- Positivity $W_i(\alpha) > 0$ of every IRLS weight. -/
theorem klrWeight_pos {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α : Fin n → ℝ) (i : Fin n) :
    0 < klrWeight K y α i := mul_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _)

private lemma symm_dotProduct_mulVec {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (u v : Fin n → ℝ) : (K *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (K *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]

private lemma hasDerivAt_klrMargin {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α v : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y i * (K *ᵥ (α + s • v)) i) (y i * (K *ᵥ v) i) t := by
  rw [show (fun s : ℝ ↦ y i * (K *ᵥ (α + s • v)) i) =
      fun s ↦ y i * (K *ᵥ α) i + s * (y i * (K *ᵥ v) i) from funext fun s ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  simpa using ((hasDerivAt_id' t).mul_const (y i * (K *ᵥ v) i)).const_add (y i * (K *ᵥ α) i)

/-- Exact directional first derivative of `klrDualObjective` along $v$ at $t \in \mathbb{R}$,
showing the true regularization term is $2 \lambda K \alpha$. -/
theorem klrDualObjective_hasDerivAt {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (y : Fin n → ℝ) (lam : ℝ) (α v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ klrDualObjective K y lam (α + s • v))
      (v ⬝ᵥ ((1 / (n : ℝ)) • (K *ᵥ fun i ↦ klrGradCoeff K y (α + t • v) i * y i) +
        (2 * lam) • (K *ᵥ (α + t • v)))) t := by
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
    simpa only [Function.comp_def, klrGradCoeff_apply] using
      (hasDerivAt_logisticLoss (y i * (K *ᵥ (α + t • v)) i)).comp t
        (hasDerivAt_klrMargin K y α v i t)).const_mul (1 / (n : ℝ))
  have hsym : α ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ α) :=
    (symm_dotProduct_mulVec hK α v).symm.trans (dotProduct_comm _ _)
  have hquad : HasDerivAt (fun s : ℝ ↦ lam * ((α + s • v) ⬝ᵥ (K *ᵥ (α + s • v))))
      (2 * lam * (v ⬝ᵥ (K *ᵥ (α + t • v)))) t := by
    rw [show (fun s : ℝ ↦ lam * ((α + s • v) ⬝ᵥ (K *ᵥ (α + s • v)))) =
        (fun s ↦ lam * (α ⬝ᵥ (K *ᵥ α)) + s * (2 * lam * (v ⬝ᵥ (K *ᵥ α)))) +
          fun s ↦ s ^ 2 * (lam * (v ⬝ᵥ (K *ᵥ v))) from funext fun s ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym, Pi.add_apply]; ring]
    convert (((hasDerivAt_id' t).mul_const (2 * lam * (v ⬝ᵥ (K *ᵥ α)))).const_add
      (lam * (α ⬝ᵥ (K *ᵥ α)))).add (((hasDerivAt_pow 2 t)).mul_const
        (lam * (v ⬝ᵥ (K *ᵥ v)))) using 1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [one_mul, Nat.cast_ofNat]; ring
  rw [show (fun s : ℝ ↦ klrDualObjective K y lam (α + s • v)) = fun s ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss (y i * (K *ᵥ (α + s • v)) i) +
        lam * ((α + s • v) ⬝ᵥ (K *ᵥ (α + s • v))) from funext fun s ↦ klrDualObjective_apply ..]
  convert hsum.add hquad using 1
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← symm_dotProduct_mulVec hK]
  congr 2; simp only [dotProduct, klrGradCoeff_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact directional second derivative of `klrDualObjective` along $v$ at $\alpha$ for
$y_i \in \{-1, 1\}$, showing the true regularization term is $2 \lambda K$. -/
theorem klrDualObjective_hasDerivAt_deriv {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (lam : ℝ) (α v : Fin n → ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ klrDualObjective K y lam (α + s • v))
      (v ⬝ᵥ (((1 / (n : ℝ)) • (K * Matrix.diagonal (klrWeight K y α) * K) +
        (2 * lam) • K) *ᵥ v)) (0 : ℝ) := by
  have hderiv_fun : (deriv fun s : ℝ ↦ klrDualObjective K y lam (α + s • v)) = fun t ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, (klrGradCoeff K y (α + t • v) i * y i) * (K *ᵥ v) i +
        2 * lam * (v ⬝ᵥ (K *ᵥ (α + t • v))) := funext fun t ↦ by
    rw [(klrDualObjective_hasDerivAt hK y lam α v t).deriv, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← symm_dotProduct_mulVec hK]
    congr 2; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad_deriv : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ klrGradCoeff K y (α + t • v) i)
      (klrWeight K y α i * (y i * (K *ᵥ v) i)) (0 : ℝ) := fun i ↦ by
    rw [show (fun t : ℝ ↦ klrGradCoeff K y (α + t • v) i) =
        fun t ↦ deriv logisticLoss (y i * (K *ᵥ (α + t • v)) i) from funext fun t ↦ by
      rw [deriv_logisticLoss_eq, klrGradCoeff_apply]]
    simpa [Function.comp_def, klrWeight_apply] using
      (hasDerivAt_deriv_logisticLoss (y i * (K *ᵥ (α + (0 : ℝ) • v)) i)).comp (0 : ℝ)
        (hasDerivAt_klrMargin K y α v i 0)
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hgrad_deriv i).mul_const (y i)).mul_const ((K *ᵥ v) i)).const_mul (1 / (n : ℝ))
  have hquad : HasDerivAt (fun t : ℝ ↦ 2 * lam * (v ⬝ᵥ (K *ᵥ (α + t • v))))
      (2 * lam * (v ⬝ᵥ (K *ᵥ v))) (0 : ℝ) := by
    rw [show (fun t : ℝ ↦ 2 * lam * (v ⬝ᵥ (K *ᵥ (α + t • v)))) = fun t ↦
        2 * lam * (v ⬝ᵥ (K *ᵥ α)) + t * (2 * lam * (v ⬝ᵥ (K *ᵥ v))) from funext fun t ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * lam * (v ⬝ᵥ (K *ᵥ v)))).const_add
      (2 * lam * (v ⬝ᵥ (K *ᵥ α)))
  rw [hderiv_fun]; convert hsum.add hquad using 1
  have hy2 : ∀ i : Fin n, y i * y i = 1 := fun i ↦ by rcases hy i with h | h <;> rw [h] <;> norm_num
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← symm_dotProduct_mulVec hK]
  congr 2; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by
    calc (K *ᵥ v) i * (klrWeight K y α i * (K *ᵥ v) i)
        = klrWeight K y α i * (K *ᵥ v) i * (y i * y i) * (K *ᵥ v) i := by rw [hy2 i]; ring
      _ = klrWeight K y α i * (y i * (K *ᵥ v) i) * y i * (K *ᵥ v) i := by ring

/-- IRLS weighted quadratic objective $\frac{1}{n}(K\alpha - z)^{\top} W (K\alpha - z) +
\lambda \alpha^{\top} K \alpha$. -/
noncomputable def klrQuadObjective {n : ℕ} (K W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((K *ᵥ α - z) ⬝ᵥ (W *ᵥ (K *ᵥ α - z))) + lam * (α ⬝ᵥ (K *ᵥ α))
/-- Definitional unfolding of `klrQuadObjective`. -/
theorem klrQuadObjective_def {n : ℕ} (K W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (lam : ℝ) :
    klrQuadObjective K W z lam = fun α ↦
      (1 / (n : ℝ)) * ((K *ᵥ α - z) ⬝ᵥ (W *ᵥ (K *ᵥ α - z))) + lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl
/-- Evaluation of `klrQuadObjective`. -/
@[simp] theorem klrQuadObjective_apply {n : ℕ} (K W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (lam : ℝ) (α : Fin n → ℝ) : klrQuadObjective K W z lam α =
      (1 / (n : ℝ)) * ((K *ᵥ α - z) ⬝ᵥ (W *ᵥ (K *ᵥ α - z))) + lam * (α ⬝ᵥ (K *ᵥ α)) := by rfl

/-- Second-order Taylor matching between `klrDualObjective` around $\alpha_0$ and the IRLS
weighted least-squares quadratic with working response $z = K\alpha_0 - W^{-1}(P \odot y)$ and
leading factor $1 / (2n)$. -/
theorem klrQuadObjective_taylor_relation {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (lam : ℝ) (α₀ v : Fin n → ℝ)
    (t : ℝ) :
    let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (klrWeight K y α₀)
    let z : Fin n → ℝ := fun i ↦
      (K *ᵥ α₀) i - (klrWeight K y α₀ i)⁻¹ * (klrGradCoeff K y α₀ i * y i)
    let q : (Fin n → ℝ) → ℝ := fun α ↦
      (1 / (2 * (n : ℝ))) * ((K *ᵥ α - z) ⬝ᵥ (W *ᵥ (K *ᵥ α - z))) + lam * (α ⬝ᵥ (K *ᵥ α))
    q (α₀ + t • v) - q α₀ =
      t * (deriv (fun s : ℝ ↦ klrDualObjective K y lam (α₀ + s • v)) (0 : ℝ)) +
        (t ^ 2 / 2) *
          (deriv (deriv fun s : ℝ ↦ klrDualObjective K y lam (α₀ + s • v)) (0 : ℝ)) := by
  intro W z q
  have hd1 := (klrDualObjective_hasDerivAt hK y lam α₀ v 0).deriv
  have hd2 := (klrDualObjective_hasDerivAt_deriv hK hy lam α₀ v).deriv
  simp only [zero_smul, add_zero] at hd1; rw [hd1, hd2]
  have hW_diag : ∀ a b : Fin n → ℝ, a ⬝ᵥ (W *ᵥ b) =
      ∑ i : Fin n, a i * klrWeight K y α₀ i * b i := fun a b ↦ by
    simp only [W, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hq1 : (K *ᵥ (α₀ + t • v) - z) ⬝ᵥ (W *ᵥ (K *ᵥ (α₀ + t • v) - z)) -
      (K *ᵥ α₀ - z) ⬝ᵥ (W *ᵥ (K *ᵥ α₀ - z)) =
      2 * t * ((K *ᵥ v) ⬝ᵥ (fun i ↦ klrGradCoeff K y α₀ i * y i)) +
        t ^ 2 * ((K *ᵥ v) ⬝ᵥ (W *ᵥ (K *ᵥ v))) := by
    rw [hW_diag, hW_diag, hW_diag, show (K *ᵥ v) ⬝ᵥ (fun i ↦ klrGradCoeff K y α₀ i * y i) =
      ∑ i : Fin n, (K *ᵥ v) i * (klrGradCoeff K y α₀ i * y i) from rfl,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (K *ᵥ (α₀ + t • v) - z) i = (K *ᵥ α₀ - z) i + t * (K *ᵥ v) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp only [Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, z]; ring
    have hKαz : (K *ᵥ α₀ - z) i = (klrWeight K y α₀ i)⁻¹ * (klrGradCoeff K y α₀ i * y i) := by
      simp only [Pi.sub_apply, z]; ring
    have hw : klrWeight K y α₀ i ≠ 0 := (klrWeight_pos K y α₀ i).ne'
    rw [hsplit, hKαz]; field_simp; ring
  have hsym : α₀ ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ α₀) :=
    (symm_dotProduct_mulVec hK α₀ v).symm.trans (dotProduct_comm _ _)
  have hq2 : (α₀ + t • v) ⬝ᵥ (K *ᵥ (α₀ + t • v)) - α₀ ⬝ᵥ (K *ᵥ α₀) =
      2 * t * (v ⬝ᵥ (K *ᵥ α₀)) + t ^ 2 * (v ⬝ᵥ (K *ᵥ v)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]; rw [hsym]; ring
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← symm_dotProduct_mulVec hK v (fun i ↦ klrGradCoeff K y α₀ i * y i), Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← symm_dotProduct_mulVec hK v (W *ᵥ (K *ᵥ v))]
  dsimp only [q]
  have hhalf : (1 : ℝ) / (2 * (n : ℝ)) = (1 / 2) * (1 / (n : ℝ)) := by
    simp only [one_div, mul_inv_rev]; ring
  have hdiff : (1 / (2 * (n : ℝ))) * ((K *ᵥ (α₀ + t • v) - z) ⬝ᵥ (W *ᵥ (K *ᵥ (α₀ + t • v) - z))) +
        lam * ((α₀ + t • v) ⬝ᵥ (K *ᵥ (α₀ + t • v))) -
        ((1 / (2 * (n : ℝ))) * ((K *ᵥ α₀ - z) ⬝ᵥ (W *ᵥ (K *ᵥ α₀ - z))) +
          lam * (α₀ ⬝ᵥ (K *ᵥ α₀))) =
      (1 / (2 * (n : ℝ))) * ((K *ᵥ (α₀ + t • v) - z) ⬝ᵥ (W *ᵥ (K *ᵥ (α₀ + t • v) - z)) -
        (K *ᵥ α₀ - z) ⬝ᵥ (W *ᵥ (K *ᵥ α₀ - z))) +
        lam * ((α₀ + t • v) ⬝ᵥ (K *ᵥ (α₀ + t • v)) - α₀ ⬝ᵥ (K *ᵥ α₀)) := by ring
  rw [hdiff, hq1, hq2, hhalf]; ring

/-- Invertibility of $W K + (\lambda n) I$ for positive diagonal $W$, PSD $K$, $\lambda > 0$,
and $n \ge 1$, proved via similarity to $W^{1/2} K W^{1/2} + (\lambda n) I$. -/
theorem isUnit_diagonal_mul_add_smul_one {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Matrix.diagonal w * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (w i)
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
  let SInv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (s i)⁻¹
  have hs : ∀ i : Fin n, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hw i)
  have hS : IsUnit S := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hs i).ne'.isUnit)
  have hSInv : IsUnit SInv :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (inv_ne_zero (hs i).ne').isUnit)
  have hSSInv : S * SInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hs i).ne'
  have hSS : S * S = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hw i).le
  have hSKS : (S * K * S).PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same S
  have hM := (Matrix.PosDef.posSemidef_add hSKS
    (Matrix.PosDef.one.smul (mul_pos hlam (Nat.cast_pos.mpr (NeZero.pos n))))).isUnit
  have hfac : Matrix.diagonal w * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      S * (S * K * S + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) * SInv := by
    rw [Matrix.mul_add, Matrix.add_mul, ← hSS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hSSInv, show S * (S * K * S) * SInv = S * S * K by
        calc S * (S * K * S) * SInv = S * S * K * (S * SInv) := by simp only [Matrix.mul_assoc]
          _ = S * S * K := by rw [hSSInv, Matrix.mul_one]]
  rw [hfac]; exact (hS.mul hM).mul hSInv

/-- Exact IRLS quadratic decomposition, optimality characterization
$K((WK + \lambda n I)\alpha - Wz) = 0 \iff \alpha - (WK + \lambda n I)^{-1} W z \in \ker(K)$,
and global optimality of $\hat{\alpha} = (WK + \lambda n I)^{-1} W z$. -/
theorem klrQuadObjective_min_iff {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) (z : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : Fin n → ℝ) :
    let W := Matrix.diagonal w
    let A := W * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let αHat := A⁻¹ *ᵥ (W *ᵥ z)
    let δ := α - αHat
    klrQuadObjective K W z lam α = klrQuadObjective K W z lam αHat +
        ((1 / (n : ℝ)) * ((K *ᵥ δ) ⬝ᵥ (W *ᵥ (K *ᵥ δ))) + lam * (δ ⬝ᵥ (K *ᵥ δ))) ∧
    klrQuadObjective K W z lam αHat ≤ klrQuadObjective K W z lam α ∧
    (IsMinOn (klrQuadObjective K W z lam) Set.univ α ↔ K *ᵥ δ = 0) ∧
    (K *ᵥ δ = 0 ↔ K *ᵥ (A *ᵥ α - W *ᵥ z) = 0) :=
  weighted_ridge_min_iff hK (Matrix.PosDef.diagonal hw) z hlam
    (isUnit_diagonal_mul_add_smul_one hK hw hlam) α

/-- Source erratum: the printed RKHS norm identity omits the square on $\|f\|_{\mathcal{H}}$;
on a 1-point unit-kernel RKHS with $\alpha = (2)$, $\|f\|_{\mathcal{H}} = 2 \neq 4 =
\alpha^{\top} K \alpha = \|f\|_{\mathcal{H}}^2$. -/
theorem klr_missing_norm_sq_erratum :
    ∃ (inst : RKHS ℝ ℝ Unit ℝ),
      let x : Fin 1 → Unit := fun _ ↦ ()
      let α : Fin 1 → ℝ := ![2]
      let f : ℝ := @rkhsComb ℝ Unit _ _ inst _ 1 x α
      ‖f‖ = 2 ∧ α ⬝ᵥ (@rkhsGramMatrix ℝ Unit _ _ inst _ 1 x *ᵥ α) = 4 ∧
        ‖f‖ ≠ α ⬝ᵥ (@rkhsGramMatrix ℝ Unit _ _ inst _ 1 x *ᵥ α) ∧
        ‖f‖ ^ 2 = α ⬝ᵥ (@rkhsGramMatrix ℝ Unit _ _ inst _ 1 x *ᵥ α) := by
  let inst : RKHS ℝ ℝ Unit ℝ :=
    { coeCLM := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
      coeCLM_injective := fun a b h ↦ by simpa using congrFun h () }
  refine ⟨inst, ?_⟩
  let x : Fin 1 → Unit := fun _ ↦ ()
  let α : Fin 1 → ℝ := ![2]
  have hker : RKHS.kerFun ℝ () (1 : ℝ) = (1 : ℝ) :=
    ext_inner_right ℝ fun g ↦ by rw [RKHS.kerFun_inner]; simp [RCLike.inner_apply]; rfl
  have hf_val : rkhsComb ℝ x α = (2 : ℝ) := by
    rw [rkhsComb_def, Fin.sum_univ_one]; change α 0 * RKHS.kerFun ℝ () (1 : ℝ) = 2
    rw [hker]; norm_num [α]
  have hnorm : ‖rkhsComb ℝ x α‖ = 2 := by rw [hf_val]; norm_num
  have hsq : α ⬝ᵥ (rkhsGramMatrix ℝ x *ᵥ α) = 4 := by
    rw [← norm_rkhsComb_sq ℝ x α, hnorm]; norm_num
  exact ⟨hnorm, hsq, by rw [hnorm, hsq]; norm_num, by rw [hnorm, hsq]; norm_num⟩

/-- Source discrepancies: differentiating $\lambda \alpha^{\top} K \alpha$ produces
$2\lambda K \alpha$ and $2\lambda K$ rather than $\lambda K \alpha$ and $\lambda K$, and the IRLS
normal equation factors $(2/n) K W (K\alpha - z) + 2\lambda K\alpha$ as
$(2/n) K((WK + \lambda n I)\alpha - Wz)$ (fixing the printed `K α - x` typo and omitted `α` after
`WK + λ n I`). -/
theorem klr_grad_hess_factor_two_and_irls_erratum :
    (∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (y α v : Fin n → ℝ) (lam : ℝ),
      lam ≠ 0 → v ⬝ᵥ (K *ᵥ α) ≠ 0 →
        v ⬝ᵥ ((1 / (n : ℝ)) • (K *ᵥ fun i ↦ klrGradCoeff K y α i * y i) + (2 * lam) • (K *ᵥ α)) ≠
          v ⬝ᵥ ((1 / (n : ℝ)) • (K *ᵥ fun i ↦ klrGradCoeff K y α i * y i) + lam • (K *ᵥ α))) ∧
    (∀ {n : ℕ} (K W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (lam : ℝ),
      lam ≠ 0 → v ⬝ᵥ (K *ᵥ v) ≠ 0 →
        v ⬝ᵥ (((1 / (n : ℝ)) • (K * W * K) + (2 * lam) • K) *ᵥ v) ≠
          v ⬝ᵥ (((1 / (n : ℝ)) • (K * W * K) + lam • K) *ᵥ v)) ∧
    (∀ {n : ℕ} (K W : Matrix (Fin n) (Fin n) ℝ) (z α : Fin n → ℝ) (lam : ℝ), (n : ℝ) ≠ 0 →
      (2 / (n : ℝ)) • (K *ᵥ (W *ᵥ (K *ᵥ α - z))) + (2 * lam) • (K *ᵥ α) =
        (2 / (n : ℝ)) •
          (K *ᵥ ((W * K + (lam * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ α - W *ᵥ z))) := by
  refine ⟨fun K y α v lam hlam hdot h ↦ ?_, fun K W v lam hlam hdot h ↦ ?_,
    fun K W z α lam hn ↦ ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp (by linarith : lam * (v ⬝ᵥ (K *ᵥ α)) = 0)).elim hlam hdot
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp (by linarith : lam * (v ⬝ᵥ (K *ᵥ v)) = 0)).elim hlam hdot
  · ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]; field_simp; ring

end Papers.arxiv_2401_08622
