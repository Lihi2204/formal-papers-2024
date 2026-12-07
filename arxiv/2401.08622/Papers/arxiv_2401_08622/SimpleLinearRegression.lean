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

public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Probability.Kernel.ConditionalDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2401_08622.ConcentrationInequalities

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Moments.Covariance

/-!
# Diffusion PDE Erratum, Conditional Expectation LMS, and Population Linear Models

Formalization of the introduction diffusion-equation example and Chapter "Statistical Modelling"
(LMS estimation via conditional expectation, population simple linear models, signal detection,
and the `[BT08]` uniform-noise conditional expectation example) under standard Lean axioms.

Includes counterexamples and errata for source discrepancies:
- Diffusion PDE typo: `∂u/∂t = D ∂²u/∂x²` vs printed `D ∂²u/∂t² = 0` on `u(x, t) = x^2 + 2Dt`.
- Uniform-noise joint density support typo: `θ ∈ [4, 6]` vs `[4, 10]` (where `[4, 6]` integrates
  to `1 / 3 ≠ 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2401_08622

/-! ### 1. Diffusion PDE Example and Erratum -/

section DiffusionPDE

/-- Exact classical heat-equation solution $u(x, t) = x^2 + 2 D t$ with diffusivity $D$. -/
def heatSolution (D x t : ℝ) : ℝ := x ^ 2 + 2 * D * t

/-- Definitional unfolding of `heatSolution`. -/
theorem heatSolution_def :
    (heatSolution : ℝ → ℝ → ℝ → ℝ) = fun D x t ↦ x ^ 2 + 2 * D * t := by rfl

/-- Pointwise evaluation of `heatSolution`. -/
@[simp, grind =]
theorem heatSolution_apply (D x t : ℝ) : heatSolution D x t = x ^ 2 + 2 * D * t := by rfl

private lemma deriv_x_heatSolution (D t : ℝ) :
    (fun y ↦ deriv (fun z ↦ heatSolution D z t) y) = fun y ↦ 2 * y := by
  funext y
  have h1 : HasDerivAt (fun z ↦ z ^ 2 + 2 * D * t) (2 * y) y := by
    convert (hasDerivAt_pow 2 y).add_const (2 * D * t) using 1; ring
  simp only [heatSolution_apply]
  exact h1.deriv

/-- Time derivative $\partial_t u(x, t) = 2 D$ of `heatSolution`. -/
theorem hasDerivAt_t_heatSolution (D x t : ℝ) :
    HasDerivAt (fun s ↦ heatSolution D x s) (2 * D) t := by
  convert ((hasDerivAt_id t).const_mul (2 * D)).const_add (x ^ 2) using 1
  · funext s; simp [heatSolution_apply]
  · ring

/-- Second spatial derivative $\partial_{xx} u(x, t) = 2$ of `heatSolution`. -/
theorem hasDerivAt_xx_heatSolution (D x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ heatSolution D z t) y) 2 x := by
  rw [deriv_x_heatSolution]; simpa using (hasDerivAt_id x).const_mul (2 : ℝ)

/-- `heatSolution` satisfies the 1D diffusion equation $\partial_t u = D \partial_{xx} u$. -/
theorem heatSolution_satisfies_diffusion_pde (D x t : ℝ) :
    deriv (fun s ↦ heatSolution D x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ heatSolution D z t) y) x := by
  rw [(hasDerivAt_t_heatSolution D x t).deriv, (hasDerivAt_xx_heatSolution D x t).deriv]; ring

/-- Counterexample refuting the printed second time derivative $\partial_t u = D \partial_{tt} u$:
for `heatSolution D` with $D \ne 0$, $\partial_t u = 2 D \ne 0 = D \partial_{tt} u$. -/
theorem diffusion_pde_time_deriv_counterexample {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    deriv (fun s ↦ heatSolution D x s) t = 2 * D ∧
      D * deriv (fun s ↦ deriv (fun r ↦ heatSolution D x r) s) t = 0 ∧
      deriv (fun s ↦ heatSolution D x s) t ≠
        D * deriv (fun s ↦ deriv (fun r ↦ heatSolution D x r) s) t := by
  have hdt : (fun s ↦ deriv (fun r ↦ heatSolution D x r) s) = fun _ ↦ 2 * D :=
    funext fun s ↦ (hasDerivAt_t_heatSolution D x s).deriv
  have h1 : deriv (fun s ↦ heatSolution D x s) t = 2 * D :=
    (hasDerivAt_t_heatSolution D x t).deriv
  have h2 : D * deriv (fun s ↦ deriv (fun r ↦ heatSolution D x r) s) t = 0 := by
    rw [hdt, deriv_const, mul_zero]
  exact ⟨h1, h2, by rw [h1, h2]; exact mul_ne_zero two_ne_zero hD⟩

end DiffusionPDE

/-! ### 2. Conditional Expectation as Least-Mean-Square Estimator -/

section ConditionalExpectationLMS

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- The conditional expectation error $Y - \mathbb{E}[Y \mid m]$ has zero expectation. -/
theorem integral_sub_condExp_eq_zero [IsFiniteMeasure P] (hm : m ≤ m₀) {Y : Ω → ℝ}
    (hY : Integrable Y P) : ∫ ω, (Y ω - (P[Y | m]) ω) ∂P = 0 := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  rw [integral_sub hY integrable_condExp, integral_condExp hm, sub_self]

/-- Orthogonality of $Y - \mathbb{E}[Y \mid m]$ to every $m$-measurable $L^2$ estimator $Z$. -/
theorem integral_sub_condExp_mul_eq_zero [IsFiniteMeasure P] (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, (Y ω - (P[Y | m]) ω) * Z ω ∂P = 0 := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hYZ : Integrable (fun ω ↦ Y ω * Z ω) P := hY.integrable_mul hZ
  have hEZ : Integrable (fun ω ↦ (P[Y | m]) ω * Z ω) P := (hY.condExp one_le_two).integrable_mul hZ
  have hint : ∫ ω, Y ω * Z ω ∂P = ∫ ω, (P[Y | m]) ω * Z ω ∂P :=
    (integral_condExp hm).symm.trans (integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_right hZm hYZ (hY.integrable one_le_two)))
  simp_rw [sub_mul]; rw [integral_sub hYZ hEZ, hint, sub_self]

/-- Uncorrelatedness $\mathrm{Cov}(X, Y - \mathbb{E}[Y \mid X]) = 0$ for $L^2$ variables. -/
theorem covariance_sub_condExp_eq_zero [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    cov[X, fun ω ↦ Y ω - (P[Y | MeasurableSpace.comap X inferInstance]) ω; P] = 0 := by
  have hm := hX.comap_le
  have hXm : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] X P :=
    (stronglyMeasurable_iff_measurable.mpr (comap_measurable X)).aestronglyMeasurable
  have hE2 := hY2.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two
  change cov[X, Y - P[Y | MeasurableSpace.comap X inferInstance]; P] = 0
  rw [covariance_eq_sub hX2 (hY2.sub hE2)]
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [integral_sub_condExp_eq_zero hm (hY2.integrable one_le_two), mul_zero, sub_zero]
  simp_rw [mul_comm (X _)]
  exact integral_sub_condExp_mul_eq_zero hm hY2 hX2 hXm

/-- Pythagorean MSE decomposition around conditional expectation:
$\mathbb{E}[(Y - Z)^2] = \mathbb{E}[(Y - \mathbb{E}[Y \mid m])^2] +
\mathbb{E}[(\mathbb{E}[Y \mid m] - Z)^2]$. -/
theorem integral_sq_sub_eq_condExp_add [IsFiniteMeasure P] (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, (Y ω - Z ω) ^ 2 ∂P =
      ∫ ω, (Y ω - (P[Y | m]) ω) ^ 2 ∂P + ∫ ω, ((P[Y | m]) ω - Z ω) ^ 2 ∂P := by
  have hE2 := hY.condExp (m := m) one_le_two
  have hYE : MemLp (fun ω ↦ Y ω - (P[Y | m]) ω) 2 P := hY.sub hE2
  have hEZ : MemLp (fun ω ↦ (P[Y | m]) ω - Z ω) 2 P := hE2.sub hZ
  have h12 : Integrable (fun ω ↦ (Y ω - (P[Y | m]) ω) ^ 2 + ((P[Y | m]) ω - Z ω) ^ 2) P :=
    hYE.integrable_sq.add hEZ.integrable_sq
  have hcross : ∫ ω, 2 * ((Y ω - (P[Y | m]) ω) * ((P[Y | m]) ω - Z ω)) ∂P = 0 := by
    rw [integral_const_mul, integral_sub_condExp_mul_eq_zero hm hY hEZ
      (stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm), mul_zero]
  have hexp : ∀ ω, (Y ω - Z ω) ^ 2 = ((Y ω - (P[Y | m]) ω) ^ 2 + ((P[Y | m]) ω - Z ω) ^ 2) +
      2 * ((Y ω - (P[Y | m]) ω) * ((P[Y | m]) ω - Z ω)) := fun ω ↦ by ring
  simp_rw [hexp]
  have h2c : Integrable (fun ω ↦ 2 * ((Y ω - (P[Y | m]) ω) * ((P[Y | m]) ω - Z ω))) P :=
    (hYE.integrable_mul hEZ).const_mul 2
  rw [integral_add h12 h2c,
    integral_add hYE.integrable_sq hEZ.integrable_sq, hcross, add_zero]

/-- Conditional expectation minimizes MSE over all $m$-measurable $L^2$ estimators. -/
theorem condExp_le_mse [IsFiniteMeasure P] (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, (Y ω - (P[Y | m]) ω) ^ 2 ∂P ≤ ∫ ω, (Y ω - Z ω) ^ 2 ∂P := by
  rw [integral_sq_sub_eq_condExp_add hm hY hZ hZm]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- An $m$-measurable $L^2$ estimator achieves minimum MSE iff it agrees a.e. with
$\mathbb{E}[Y \mid m]$. -/
theorem condExp_eq_mse_iff_ae_eq [IsFiniteMeasure P] (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, (Y ω - Z ω) ^ 2 ∂P = ∫ ω, (Y ω - (P[Y | m]) ω) ^ 2 ∂P ↔ Z =ᵐ[P] P[Y | m] := by
  have hEZ : MemLp (fun ω ↦ (P[Y | m]) ω - Z ω) 2 P := (hY.condExp (m := m) one_le_two).sub hZ
  rw [integral_sq_sub_eq_condExp_add hm hY hZ hZm, add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hEZ.integrable_sq]
  exact ⟨fun h ↦ h.mono fun ω hω ↦ by linarith [sq_eq_zero_iff.mp hω],
    fun h ↦ h.mono fun ω hω ↦ by simp [hω]⟩

/-- Specialization of LMS optimality to measurable predictors $g \circ X$. -/
theorem condExp_comp_le_mse [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : MemLp Y 2 P) {g : ℝ → ℝ} (hg : Measurable g) (hgX : MemLp (g ∘ X) 2 P) :
    ∫ ω, (Y ω - (P[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 ∂P ≤
      ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P :=
  condExp_le_mse hX.comap_le hY hgX
    (stronglyMeasurable_iff_measurable.mpr (hg.comp (comap_measurable X))).aestronglyMeasurable

end ConditionalExpectationLMS

/-! ### 3. Population Linear Model (SULM) and Signal Detection -/

section PopulationLinearModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population simple linear regression slope $\theta_1 = \mathrm{Cov}(X, Y) / \mathrm{Var}(X)$. -/
noncomputable def popSlope (X Y : Ω → ℝ) (P : Measure Ω) : ℝ := cov[X, Y; P] / Var[X; P]

/-- Definitional unfolding of `popSlope`. -/
theorem popSlope_def :
    (popSlope : (Ω → ℝ) → (Ω → ℝ) → Measure Ω → ℝ) = fun X Y P ↦ cov[X, Y; P] / Var[X; P] := by
  rfl

/-- Pointwise evaluation of `popSlope`. -/
@[simp, grind =]
theorem popSlope_apply (X Y : Ω → ℝ) (P : Measure Ω) :
    popSlope X Y P = cov[X, Y; P] / Var[X; P] := by rfl

/-- Population simple linear regression intercept $\theta_0 = \mathbb{E}[Y] - \theta_1
\mathbb{E}[X]$. -/
noncomputable def popIntercept (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, Y ω ∂P) - popSlope X Y P * ∫ ω, X ω ∂P

/-- Definitional unfolding of `popIntercept`. -/
theorem popIntercept_def : (popIntercept : (Ω → ℝ) → (Ω → ℝ) → Measure Ω → ℝ) =
    fun X Y P ↦ (∫ ω, Y ω ∂P) - popSlope X Y P * ∫ ω, X ω ∂P := by rfl

/-- Pointwise evaluation of `popIntercept`. -/
@[simp, grind =]
theorem popIntercept_apply (X Y : Ω → ℝ) (P : Measure Ω) :
    popIntercept X Y P = (∫ ω, Y ω ∂P) - popSlope X Y P * ∫ ω, X ω ∂P := by rfl

/-- Zero mean of the population linear-model residual $Y - (\theta_0 + \theta_1 X)$. -/
theorem popLinear_residual_mean_zero {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) :
    ∫ ω, (Y ω - (popIntercept X Y P + popSlope X Y P * X ω)) ∂P = 0 := by
  have haff : Integrable (fun ω ↦ popIntercept X Y P + popSlope X Y P * X ω) P :=
    (integrable_const _).add (hX.const_mul _)
  rw [integral_sub hY haff, integral_add (integrable_const _) (hX.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, popIntercept_apply]
  ring

/-- Uncorrelatedness of $X$ and the population linear-model residual $Y - (\theta_0 + \theta_1 X)$.
-/
theorem popLinear_residual_cov_zero {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hvar : Var[X; P] ≠ 0) :
    cov[X, fun ω ↦ Y ω - (popIntercept X Y P + popSlope X Y P * X ω); P] = 0 := by
  have haff : MemLp (fun ω ↦ popIntercept X Y P + popSlope X Y P * X ω) 2 P :=
    (memLp_const _).add (hX.const_mul _)
  rw [covariance_fun_sub_right hX hY haff,
    covariance_const_add_right ((hX.integrable one_le_two).const_mul _),
    covariance_const_mul_right, covariance_self hX.aemeasurable, popSlope_apply,
    div_mul_cancel₀ _ hvar, sub_self]

/-- Exact quadratic excess identity for affine predictors of $Y$ from $X$. -/
theorem popAffine_mse_eq_add {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hvar : Var[X; P] ≠ 0) (a b : ℝ) :
    ∫ ω, (Y ω - (a + b * X ω)) ^ 2 ∂P =
      ∫ ω, (Y ω - (popIntercept X Y P + popSlope X Y P * X ω)) ^ 2 ∂P +
        ∫ ω, ((popIntercept X Y P + popSlope X Y P * X ω) - (a + b * X ω)) ^ 2 ∂P := by
  set θ₀ := popIntercept X Y P
  set θ₁ := popSlope X Y P
  have hR : MemLp (fun ω ↦ Y ω - (θ₀ + θ₁ * X ω)) 2 P :=
    hY.sub ((memLp_const θ₀).add (hX.const_mul θ₁))
  have hD : MemLp (fun ω ↦ (θ₀ + θ₁ * X ω) - (a + b * X ω)) 2 P :=
    ((memLp_const θ₀).add (hX.const_mul θ₁)).sub ((memLp_const a).add (hX.const_mul b))
  have hRX : ∫ ω, X ω * (Y ω - (θ₀ + θ₁ * X ω)) ∂P = 0 := by
    have hcov := covariance_eq_sub hX hR
    rw [popLinear_residual_cov_zero hX hY hvar,
      popLinear_residual_mean_zero (hX.integrable one_le_two) (hY.integrable one_le_two),
      mul_zero, sub_zero] at hcov
    exact hcov.symm
  have hcross : ∫ ω, 2 * ((Y ω - (θ₀ + θ₁ * X ω)) * ((θ₀ + θ₁ * X ω) - (a + b * X ω))) ∂P = 0 := by
    have hsplit : (fun ω ↦ (Y ω - (θ₀ + θ₁ * X ω)) * ((θ₀ + θ₁ * X ω) - (a + b * X ω))) =
        fun ω ↦ (θ₀ - a) * (Y ω - (θ₀ + θ₁ * X ω)) +
          (θ₁ - b) * (X ω * (Y ω - (θ₀ + θ₁ * X ω))) := funext fun ω ↦ by ring
    have ha1 : Integrable (fun ω ↦ (θ₀ - a) * (Y ω - (θ₀ + θ₁ * X ω))) P :=
      (hR.integrable one_le_two).const_mul _
    have ha2 : Integrable (fun ω ↦ (θ₁ - b) * (X ω * (Y ω - (θ₀ + θ₁ * X ω)))) P :=
      (hX.integrable_mul hR).const_mul _
    rw [integral_const_mul, hsplit, integral_add ha1 ha2, integral_const_mul, integral_const_mul,
      popLinear_residual_mean_zero (hX.integrable one_le_two) (hY.integrable one_le_two), hRX]
    ring
  have hexp : ∀ ω, (Y ω - (a + b * X ω)) ^ 2 = ((Y ω - (θ₀ + θ₁ * X ω)) ^ 2 +
      ((θ₀ + θ₁ * X ω) - (a + b * X ω)) ^ 2) +
      2 * ((Y ω - (θ₀ + θ₁ * X ω)) * ((θ₀ + θ₁ * X ω) - (a + b * X ω))) := fun ω ↦ by ring
  have hRD : Integrable (fun ω ↦ (Y ω - (θ₀ + θ₁ * X ω)) ^ 2 +
      ((θ₀ + θ₁ * X ω) - (a + b * X ω)) ^ 2) P := hR.integrable_sq.add hD.integrable_sq
  have h2c : Integrable
      (fun ω ↦ 2 * ((Y ω - (θ₀ + θ₁ * X ω)) * ((θ₀ + θ₁ * X ω) - (a + b * X ω)))) P :=
    (hR.integrable_mul hD).const_mul 2
  simp_rw [hexp]
  rw [integral_add hRD h2c,
    integral_add hR.integrable_sq hD.integrable_sq, hcross, add_zero]

/-- Minimum linear MSE equals $\mathrm{Var}(Y) - \mathrm{Cov}(X, Y)^2 / \mathrm{Var}(X)$. -/
theorem popLinear_mse_eq {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hvar : Var[X; P] ≠ 0) :
    ∫ ω, (Y ω - (popIntercept X Y P + popSlope X Y P * X ω)) ^ 2 ∂P =
      Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P] := by
  set θ₁ := popSlope X Y P
  have hYc : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) 2 P := hY.sub (memLp_const _)
  have hXc : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂P) 2 P := hX.sub (memLp_const _)
  have h12 : Integrable (fun ω ↦ (Y ω - ∫ ω', Y ω' ∂P) ^ 2 +
      θ₁ ^ 2 * (X ω - ∫ ω', X ω' ∂P) ^ 2) P :=
    hYc.integrable_sq.add (hXc.integrable_sq.const_mul _)
  have hrew : ∀ ω, (Y ω - (popIntercept X Y P + θ₁ * X ω)) ^ 2 =
      ((Y ω - ∫ ω', Y ω' ∂P) ^ 2 + θ₁ ^ 2 * (X ω - ∫ ω', X ω' ∂P) ^ 2) -
        2 * θ₁ * ((X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P)) := fun ω ↦ by
    rw [popIntercept_apply]; ring
  have h2c : Integrable
      (fun ω ↦ 2 * θ₁ * ((X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P))) P :=
    (hXc.integrable_mul hYc).const_mul _
  simp_rw [hrew]
  rw [integral_sub h12 h2c,
    integral_add hYc.integrable_sq (hXc.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul,
    ← variance_eq_integral hY.aemeasurable, ← variance_eq_integral hX.aemeasurable]
  change Var[Y; P] + θ₁ ^ 2 * Var[X; P] - 2 * θ₁ * cov[X, Y; P] = _
  dsimp [θ₁]; rw [popSlope_apply]; field_simp [hvar]; ring

/-- Affine LMS optimality of `(popIntercept X Y P, popSlope X Y P)`. -/
theorem popLinear_mse_le {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hvar : Var[X; P] ≠ 0) (a b : ℝ) :
    ∫ ω, (Y ω - (popIntercept X Y P + popSlope X Y P * X ω)) ^ 2 ∂P ≤
      ∫ ω, (Y ω - (a + b * X ω)) ^ 2 ∂P := by
  rw [popAffine_mse_eq_add hX hY hvar a b]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Strict uniqueness of the optimal affine predictor whenever `0 < Var[X; P]`. -/
theorem popLinear_mse_eq_iff {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hvar : 0 < Var[X; P]) (a b : ℝ) :
    ∫ ω, (Y ω - (a + b * X ω)) ^ 2 ∂P =
        ∫ ω, (Y ω - (popIntercept X Y P + popSlope X Y P * X ω)) ^ 2 ∂P ↔
      a = popIntercept X Y P ∧ b = popSlope X Y P := by
  rw [popAffine_mse_eq_add hX hY hvar.ne' a b, add_eq_left]
  set θ₀ := popIntercept X Y P; set θ₁ := popSlope X Y P
  have hD : MemLp (fun ω ↦ (θ₀ + θ₁ * X ω) - (a + b * X ω)) 2 P :=
    ((memLp_const θ₀).add (hX.const_mul θ₁)).sub ((memLp_const a).add (hX.const_mul b))
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hD.integrable_sq]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact Eventually.of_forall fun _ ↦ by simp⟩
  have hae : ∀ᵐ ω ∂P, (θ₁ - b) * X ω = a - θ₀ := h.mono fun ω hω ↦ by
    linarith [sq_eq_zero_iff.mp hω]
  have hb : b = θ₁ := by
    by_contra hne
    have hXc : X =ᵐ[P] fun _ ↦ (a - θ₀) / (θ₁ - b) :=
      hae.mono fun ω hω ↦ (eq_div_iff (sub_ne_zero.mpr (Ne.symm hne))).mpr (by linarith)
    have h0 : Var[X; P] = 0 := by
      rw [variance_congr hXc, variance_eq_sub (memLp_const _), integral_const]; simp
    exact hvar.ne' h0
  obtain ⟨ω, hω⟩ := hae.exists
  rw [hb, sub_self, zero_mul] at hω
  exact ⟨by linarith, hb⟩

/-- Identification of parameters when $\mathbb{E}[Y \mid X] = \theta_0 + \theta_1 X$ a.e. -/
theorem popLinear_params_of_condExp_affine {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) (hvar : Var[X; P] ≠ 0)
    {θ₀ θ₁ : ℝ}
    (hlin : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ θ₀ + θ₁ * X ω) :
    θ₁ = popSlope X Y P ∧ θ₀ = popIntercept X Y P := by
  have hm := hX.comap_le
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hE : ∫ ω, Y ω ∂P = θ₀ + θ₁ * ∫ ω, X ω ∂P := by
    rw [← integral_condExp hm, integral_congr_ae hlin,
      integral_add (integrable_const _) ((hX2.integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hE2 := hY2.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two
  have hErr2 := hY2.sub hE2
  have hsplit : Y = (Y - P[Y | MeasurableSpace.comap X inferInstance]) +
      P[Y | MeasurableSpace.comap X inferInstance] := by ext ω; simp
  have hcov : cov[X, Y; P] = θ₁ * Var[X; P] := by
    have h1 := covariance_add_right hX2 hErr2 hE2
    rw [← hsplit] at h1
    have h0 : cov[X, Y - P[Y | MeasurableSpace.comap X inferInstance]; P] = 0 :=
      covariance_sub_condExp_eq_zero hX hX2 hY2
    rw [h0, zero_add] at h1
    rw [h1, TauCeti.covariance_congr_ae EventuallyEq.rfl hlin,
      covariance_const_add_right ((hX2.integrable one_le_two).const_mul _),
      covariance_const_mul_right, covariance_self hX2.aemeasurable]
  have h1 : θ₁ = popSlope X Y P := by rw [popSlope_apply, hcov, mul_div_cancel_right₀ _ hvar]
  exact ⟨h1, by rw [popIntercept_apply, ← h1, hE]; ring⟩

/-- Variance additivity $\mathrm{Var}(S + E) = \mathrm{Var}(S) + \mathrm{Var}(E)$ for
uncorrelated $L^2$ signal and noise. -/
theorem signalDetection_var_add {P : Measure Ω} [IsProbabilityMeasure P] {S E : Ω → ℝ}
    (hS : MemLp S 2 P) (hE : MemLp E 2 P) (hcov : cov[S, E; P] = 0) :
    Var[fun ω ↦ S ω + E ω; P] = Var[S; P] + Var[E; P] := by
  have hSE : MemLp (S + E) 2 P := hS.add hE
  change Var[S + E; P] = Var[S; P] + Var[E; P]
  rw [← covariance_self hSE.aemeasurable, ← covariance_self hS.aemeasurable,
    ← covariance_self hE.aemeasurable]
  rw [covariance_add_left hS hE hSE, covariance_add_right hS hS hE,
    covariance_add_right hE hS hE, hcov, covariance_comm E S, hcov]
  ring

/-- Signal-detection linear LMS estimator for $Y = S + E$ with uncorrelated signal and noise. -/
theorem signalDetection_lms_estimator {P : Measure Ω} [IsProbabilityMeasure P] {S E : Ω → ℝ}
    (hS : MemLp S 2 P) (hE : MemLp E 2 P) (hcov : cov[S, E; P] = 0)
    (hvar : Var[S; P] + Var[E; P] ≠ 0) :
    let Y := fun ω ↦ S ω + E ω
    popSlope Y S P = Var[S; P] / (Var[S; P] + Var[E; P]) ∧
      (∀ ω, popIntercept Y S P + popSlope Y S P * Y ω =
        (∫ ω', S ω' ∂P) + (Var[S; P] / (Var[S; P] + Var[E; P])) * (Y ω - ∫ ω', Y ω' ∂P)) ∧
      (∀ a b, ∫ ω, (S ω - (popIntercept Y S P + popSlope Y S P * Y ω)) ^ 2 ∂P ≤
        ∫ ω, (S ω - (a + b * Y ω)) ^ 2 ∂P) := by
  intro Y
  have hvarY : Var[Y; P] ≠ 0 := by rw [signalDetection_var_add hS hE hcov]; exact hvar
  have hcovY : cov[Y, S; P] = Var[S; P] := by
    change cov[S + E, S; P] = Var[S; P]
    rw [covariance_add_left hS hE hS, covariance_self hS.aemeasurable, covariance_comm E S,
      hcov, add_zero]
  have hslope : popSlope Y S P = Var[S; P] / (Var[S; P] + Var[E; P]) := by
    rw [popSlope_apply, signalDetection_var_add hS hE hcov, hcovY]
  exact ⟨hslope, fun ω ↦ by rw [popIntercept_apply, hslope]; ring,
    fun a b ↦ popLinear_mse_le (hS.add hE) hS hvarY a b⟩

/-- Independent-noise corollary of `signalDetection_lms_estimator`. -/
theorem signalDetection_lms_estimator_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {S E : Ω → ℝ} (hS : MemLp S 2 P) (hE : MemLp E 2 P) (hind : IndepFun S E P)
    (hvar : Var[S; P] + Var[E; P] ≠ 0) :
    let Y := fun ω ↦ S ω + E ω
    popSlope Y S P = Var[S; P] / (Var[S; P] + Var[E; P]) ∧
      (∀ ω, popIntercept Y S P + popSlope Y S P * Y ω =
        (∫ ω', S ω' ∂P) + (Var[S; P] / (Var[S; P] + Var[E; P])) * (Y ω - ∫ ω', Y ω' ∂P)) ∧
      (∀ a b, ∫ ω, (S ω - (popIntercept Y S P + popSlope Y S P * Y ω)) ^ 2 ∂P ≤
        ∫ ω, (S ω - (a + b * Y ω)) ^ 2 ∂P) :=
  signalDetection_lms_estimator hS hE (hind.covariance_eq_zero hS hE) hvar

end PopulationLinearModel

/-! ### 4. Uniform-Noise Conditional Expectation `[BT08]` and Support Erratum -/

section UniformNoiseBT08

/-- Joint density $f_{\Theta, X}(\theta, x) = \frac{1}{12}\mathbf{1}_{[4, 10]}(\theta)
\mathbf{1}_{[\theta - 1, \theta + 1]}(x)$ for $\Theta \sim \mathcal{U}(4, 10)$ and
$X = \Theta + W$, $W \sim \mathcal{U}(-1, 1)$. -/
noncomputable def btUniformNoisePDF (θ x : ℝ) : ℝ :=
  if 4 ≤ θ ∧ θ ≤ 10 ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then (12 : ℝ)⁻¹ else 0

/-- Definitional unfolding of `btUniformNoisePDF`. -/
theorem btUniformNoisePDF_def : (btUniformNoisePDF : ℝ → ℝ → ℝ) =
    fun θ x ↦ if 4 ≤ θ ∧ θ ≤ 10 ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then (12 : ℝ)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `btUniformNoisePDF`. -/
@[simp, grind =]
theorem btUniformNoisePDF_apply (θ x : ℝ) : btUniformNoisePDF θ x =
    if 4 ≤ θ ∧ θ ≤ 10 ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then (12 : ℝ)⁻¹ else 0 := by rfl

private lemma btUniformNoisePDF_eq_indicator_x (x θ : ℝ) :
    btUniformNoisePDF θ x =
      (Icc (max 4 (x - 1)) (min 10 (x + 1))).indicator (fun _ ↦ (12 : ℝ)⁻¹) θ := by
  rw [btUniformNoisePDF_apply]
  by_cases h : 4 ≤ θ ∧ θ ≤ 10 ∧ x - 1 ≤ θ ∧ θ ≤ x + 1
  · have hm : θ ∈ Icc (max 4 (x - 1)) (min 10 (x + 1)) :=
      ⟨max_le h.1 h.2.2.1, le_min h.2.1 h.2.2.2⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, indicator_of_mem hm]
  · have hnot : θ ∉ Icc (max 4 (x - 1)) (min 10 (x + 1)) := fun hm ↦
      h ⟨(le_max_left _ _).trans hm.1, hm.2.trans (min_le_left _ _),
        (le_max_right _ _).trans hm.1, hm.2.trans (min_le_right _ _)⟩
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, indicator_of_notMem hnot]

private lemma measurableSet_btStrip (a b : ℝ) :
    MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1} := by
  simp only [Set.ofPred_and]
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le (measurable_snd.sub_const 1) measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_snd.add_const 1))))

private lemma lintegral_btStrip {a b : ℝ} (_hab : a ≤ b) :
    (∫⁻ p : ℝ × ℝ,
        if a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1 then ENNReal.ofReal (12 : ℝ)⁻¹
        else 0) = ENNReal.ofReal ((b - a) / 6) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      if a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1 then ENNReal.ofReal (12 : ℝ)⁻¹
      else 0) := measurable_const.ite (measurableSet_btStrip a b) measurable_const
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ θ : ℝ, (∫⁻ x : ℝ,
      if a ≤ θ ∧ θ ≤ b ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then ENNReal.ofReal (12 : ℝ)⁻¹ else 0) =
      (Icc a b).indicator (fun _ ↦ ENNReal.ofReal (6 : ℝ)⁻¹) θ := fun θ ↦ by
    by_cases hθ : θ ∈ Icc a b
    · have hfn : (fun x : ℝ ↦
          if a ≤ θ ∧ θ ≤ b ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then ENNReal.ofReal (12 : ℝ)⁻¹ else 0) =
          (Icc (θ - 1) (θ + 1)).indicator (fun _ ↦ ENNReal.ofReal (12 : ℝ)⁻¹) := funext fun x ↦ by
        by_cases hx : x ∈ Icc (θ - 1) (θ + 1)
        · have hc : a ≤ θ ∧ θ ≤ b ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 :=
            ⟨hθ.1, hθ.2, by linarith [hx.2], by linarith [hx.1]⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, indicator_of_mem hx]
        · have hc : ¬(a ≤ θ ∧ θ ≤ b ∧ x - 1 ≤ θ ∧ θ ≤ x + 1) :=
            fun h ↦ hx ⟨by linarith [h.2.2.2], by linarith [h.2.2.1]⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, indicator_of_notMem hx]
      rw [hfn, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        show θ + 1 - (θ - 1) = 2 by ring, ← ENNReal.ofReal_mul (by norm_num), indicator_of_mem hθ]
      norm_num
    · have hfn : ∀ x : ℝ,
          (if a ≤ θ ∧ θ ≤ b ∧ x - 1 ≤ θ ∧ θ ≤ x + 1 then ENNReal.ofReal (12 : ℝ)⁻¹ else 0) = 0 :=
        fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hθ
      simp_rw [hfn, lintegral_zero, indicator_of_notMem hθ]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- Joint probability measure of $(\Theta, X)$ on $\mathbb{R} \times \mathbb{R}$ for the
`[BT08]` uniform-noise model. -/
noncomputable def btUniformNoiseMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (btUniformNoisePDF p.1 p.2))

/-- Definitional unfolding of `btUniformNoiseMeasure`. -/
theorem btUniformNoiseMeasure_def : btUniformNoiseMeasure =
    volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (btUniformNoisePDF p.1 p.2)) := by rfl

/-- `btUniformNoiseMeasure` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureBtUniformNoiseMeasure :
    IsProbabilityMeasure btUniformNoiseMeasure := by
  refine ⟨?_⟩
  rw [btUniformNoiseMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hfn : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (btUniformNoisePDF p.1 p.2)) =
      fun p : ℝ × ℝ ↦
        if 4 ≤ p.1 ∧ p.1 ≤ 10 ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1 then ENNReal.ofReal (12 : ℝ)⁻¹
        else 0 := funext fun p ↦ by rw [btUniformNoisePDF_apply]; split_ifs <;> simp
  rw [hfn, lintegral_btStrip (by norm_num)]; norm_num

/-- `btUniformNoiseMeasure` has bivariate Lebesgue density `btUniformNoisePDF`. -/
theorem hasBivariatePDF_btUniformNoise :
    HasBivariatePDF Prod.fst Prod.snd btUniformNoiseMeasure btUniformNoisePDF :=
  ⟨measurable_fst, measurable_snd, measurable_const.ite (measurableSet_btStrip 4 10)
      measurable_const,
    fun θ x ↦ by dsimp [btUniformNoisePDF]; split_ifs <;> norm_num,
    by rw [Measure.map_id', btUniformNoiseMeasure_def]⟩

private lemma integral_btUniformNoisePDF_slice (x a b : ℝ) (hab : a ≤ b)
    (hslice : ∀ θ, btUniformNoisePDF θ x = (Icc a b).indicator (fun _ ↦ (12 : ℝ)⁻¹) θ) :
    ∫ θ, btUniformNoisePDF θ x = (b - a) / 12 := by
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hab,
    smul_eq_mul]
  ring

private lemma btUniformNoise_condExp_of_slice {x a b : ℝ} (hab : a < b)
    (hslice : ∀ θ, btUniformNoisePDF θ x = (Icc a b).indicator (fun _ ↦ (12 : ℝ)⁻¹) θ) :
    (∫ θ, θ * condPDF (fun u v ↦ btUniformNoisePDF v u) x θ) = (a + b) / 2 := by
  have hint : Integrable (fun θ ↦ btUniformNoisePDF θ x) volume := by
    simp_rw [hslice]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hmarg := integral_btUniformNoisePDF_slice x a b hab.le hslice
  have hne : ∫ θ, btUniformNoisePDF θ x ≠ 0 := by
    rw [hmarg]; exact div_ne_zero (sub_ne_zero.mpr hab.ne') (by norm_num)
  have hcond : (fun θ ↦ θ * condPDF (fun u v ↦ btUniformNoisePDF v u) x θ) =
      fun θ ↦ ((Icc a b).indicator (fun t ↦ (12 : ℝ)⁻¹ * t) θ) /
        (∫ t, btUniformNoisePDF t x) := funext fun θ ↦ by
    rw [condPDF_of_integrable_of_integral_ne_zero hint hne, hslice]
    by_cases hθ : θ ∈ Icc a b
    · simp only [hθ, indicator_of_mem, div_eq_mul_inv]; ring
    · simp [hθ]
  rw [hcond, integral_div, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const_mul,
    integral_id, hmarg]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hba]; ring

/-- Piecewise marginal density of $X = \Theta + W$ on $[3, 5)$, $[5, 9]$, $(9, 11]$, and outside. -/
theorem btUniformNoise_marginal_x (x : ℝ) :
    (x < 3 → ∫ θ, btUniformNoisePDF θ x = 0) ∧
      (x ∈ Ico 3 5 → ∫ θ, btUniformNoisePDF θ x = (x - 3) / 12) ∧
      (x ∈ Icc 5 9 → ∫ θ, btUniformNoisePDF θ x = 1 / 6) ∧
      (x ∈ Ioc 9 11 → ∫ θ, btUniformNoisePDF θ x = (11 - x) / 12) ∧
      (11 < x → ∫ θ, btUniformNoisePDF θ x = 0) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : ∀ θ, btUniformNoisePDF θ x = 0 := fun θ ↦ by
      rw [btUniformNoisePDF_eq_indicator_x, indicator_of_notMem]
      intro h; linarith [le_max_left 4 (x - 1) |>.trans h.1, h.2.trans (min_le_right 10 (x + 1))]
    simp_rw [h0, integral_zero]
  · linarith [integral_btUniformNoisePDF_slice x 4 (x + 1) (by linarith [hx.1]) fun θ ↦ by
      rw [btUniformNoisePDF_eq_indicator_x, max_eq_left (by linarith [hx.2]),
        min_eq_right (by linarith [hx.2])]]
  · linarith [integral_btUniformNoisePDF_slice x (x - 1) (x + 1) (by linarith) fun θ ↦ by
      rw [btUniformNoisePDF_eq_indicator_x, max_eq_right (by linarith [hx.1]),
        min_eq_right (by linarith [hx.2])]]
  · linarith [integral_btUniformNoisePDF_slice x (x - 1) 10 (by linarith [hx.2]) fun θ ↦ by
      rw [btUniformNoisePDF_eq_indicator_x, max_eq_right (by linarith [hx.1]),
        min_eq_left (by linarith [hx.1])]]
  · have h0 : ∀ θ, btUniformNoisePDF θ x = 0 := fun θ ↦ by
      rw [btUniformNoisePDF_eq_indicator_x, indicator_of_notMem]
      intro h; linarith [le_max_right 4 (x - 1) |>.trans h.1, h.2.trans (min_le_left 10 (x + 1))]
    simp_rw [h0, integral_zero]

/-- Three-piece linear conditional expectation $\mathbb{E}[\Theta \mid X = x]$ for `[BT08]` on
$(3, 5]$, $[5, 9]$, and $[9, 11)$, together with the almost-sure conditional expectation bridge. -/
theorem btUniformNoise_condExp_piecewise :
    let g := fun u v ↦ btUniformNoisePDF v u
    (∀ x ∈ Ioc (3 : ℝ) 5, ∫ θ, θ * condPDF g x θ = (x + 5) / 2) ∧
      (∀ x ∈ Icc (5 : ℝ) 9, ∫ θ, θ * condPDF g x θ = x) ∧
      (∀ x ∈ Ico (9 : ℝ) 11, ∫ θ, θ * condPDF g x θ = (x + 9) / 2) ∧
      btUniformNoiseMeasure[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[
        btUniformNoiseMeasure] fun p ↦ ∫ θ, θ * condPDF g p.2 θ := by
  intro g
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · linarith [btUniformNoise_condExp_of_slice (x := x) (a := 4) (b := x + 1)
      (by linarith [hx.1]) fun θ ↦ by
        rw [btUniformNoisePDF_eq_indicator_x, max_eq_left (by linarith [hx.2]),
          min_eq_right (by linarith [hx.2])]]
  · linarith [btUniformNoise_condExp_of_slice (x := x) (a := x - 1) (b := x + 1)
      (by linarith) fun θ ↦ by
        rw [btUniformNoisePDF_eq_indicator_x, max_eq_right (by linarith [hx.1]),
          min_eq_right (by linarith [hx.2])]]
  · linarith [btUniformNoise_condExp_of_slice (x := x) (a := x - 1) (b := 10)
      (by linarith [hx.2]) fun θ ↦ by
        rw [btUniformNoisePDF_eq_indicator_x, max_eq_right (by linarith [hx.1]),
          min_eq_left (by linarith [hx.1])]]
  · have hint : Integrable (id ∘ Prod.fst : ℝ × ℝ → ℝ) btUniformNoiseMeasure := by
      change Integrable (fun ω : ℝ × ℝ ↦ ω.1) btUniformNoiseMeasure
      rw [hasBivariatePDF_btUniformNoise.integrable_mul_iff (φ := fun θ _ ↦ θ) measurable_fst]
      have hbd : Integrable (fun p : ℝ × ℝ ↦ (Icc (4 : ℝ) 10 ×ˢ Icc (3 : ℝ) 11).indicator
          (fun q : ℝ × ℝ ↦ |q.1|) p) volume :=
        ((continuous_abs.comp continuous_fst).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).integrable_indicator
          (measurableSet_Icc.prod measurableSet_Icc)
      refine hbd.mono' (measurable_fst.mul
        hasBivariatePDF_btUniformNoise.measurable_uncurry).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [btUniformNoisePDF_apply]
      by_cases hp : 4 ≤ p.1 ∧ p.1 ≤ 10 ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1
      · have hmem : p ∈ Icc (4 : ℝ) 10 ×ˢ Icc (3 : ℝ) 11 :=
          ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.1, hp.2.2.2], by linarith [hp.2.1, hp.2.2.1]⟩⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hp hc, indicator_of_mem hmem, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (12 : ℝ)⁻¹)]
        linarith [abs_nonneg p.1]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hp, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) p
    exact hasBivariatePDF_btUniformNoise.swap.condExp_comp_ae_eq_integral_condPDF
      measurable_id hint

/-- Erratum (`statmod.tex:132`): the printed support $\theta \in [4, 6]$ omits $\theta \in (6, 10]$
and restricts total mass to $1/3 \ne 1$, whereas $\theta = 8, x = 8$ gives valid density
$1/12 \ne 0$. -/
theorem btUniformNoise_support_erratum :
    btUniformNoisePDF 8 8 = (12 : ℝ)⁻¹ ∧ (12 : ℝ)⁻¹ ≠ 0 ∧ (8 : ℝ) ∉ Icc (4 : ℝ) 6 ∧
      (∫⁻ p : ℝ × ℝ,
          if 4 ≤ p.1 ∧ p.1 ≤ 6 ∧ p.2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1 then ENNReal.ofReal (12 : ℝ)⁻¹
          else 0) = ENNReal.ofReal (1 / 3 : ℝ) := by
  refine ⟨by norm_num [btUniformNoisePDF_apply], by norm_num, by norm_num [mem_Icc], ?_⟩
  rw [lintegral_btStrip (by norm_num)]; norm_num

end UniformNoiseBT08

end Papers.arxiv_2401_08622
