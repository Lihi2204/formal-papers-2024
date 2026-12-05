module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismihan Bayramoglu, Pelin Ersin, "The
   multivariate local dependence function", arXiv:2411.05512 (arXiv:2411.05512v1),
   https://arxiv.org/abs/2411.05512. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2411_05512.Predictor

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The Bairamov–Kotz Bivariate Local Dependence Function

This module formalizes under standard Lean axioms the bivariate local dependence theory, its six
structural properties, boundary behavior, and centered bivariate normal specialization from the
introductory and preliminary sections of Bayramoglu and Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`), building on the conditional
predictor infrastructure in `Papers.«arxiv-2411.05512».Predictor`:

1. **Bairamov–Kotz Bivariate Local Dependence (`bivLocalDep`, `bivLocalDepAux`)**: Moment definition
   $H(x, y)$, conditional residuals `bivResidX` and `bivResidY`, standardized conditional residuals
   $\phi_X(y)$ (`bivStdResidX`) and $\phi_Y(x)$ (`bivStdResidY`), the standardized rational surface
   $h(\rho; t, s) = \frac{\rho + t s}{\sqrt{1 + t^2}\sqrt{1 + s^2}}$, equivalence of the moment and
   standardized formulas, and generalized-inverse recovery
   $h(\rho; t, s) = H(\phi_Y^{-1}(s), \phi_X^{-1}(t))$.
2. **Main Bivariate Properties and Boundary Analysis**: Vanishing under independence, sharp unit
   bounds $|H(x, y)| \le 1$, extremal correlation $|\rho| = 1$ (and hence $\rho \neq 0$) whenever
   $|H(x, y)| = 1$ under positive variances, vanishing-surface zero-correlation and regression
   dichotomy, standardized-residual equality up to sign at $|\rho| = 1$, stationary value
   $H(x^\ast, y^\ast) = \rho$, critical-point derivative and strict saddle-point geometry when
   $|\rho| < 1$ under continuous strictly monotone residuals, and global-extremum counterexamples at
   the degenerate boundaries $|\rho| = 1$ and $\rho = 0$ (constant residuals).
3. **Centered Bivariate Normal Example**: Positive definiteness, inverse, and density identification
   for the $2 \times 2$ Gaussian covariance matrix `bivNormalCov` against
   `TauCeti.Probability.multivariateGaussianPDFReal` and `bivNormalPDF`, linear conditional
   regressions $\mathbb{E}[Y \mid X = x] = \rho \frac{\sigma_Y}{\sigma_X} x$ and
   $\mathbb{E}[X \mid Y = y] = \rho \frac{\sigma_X}{\sigma_Y} y$ almost everywhere, exact
   general-variance and unit-variance local dependence formulas (including
   $H_{\mathcal{N}}(x, y) = h(\rho; x\rho, y\rho)$ for unit variances), and explicit pointwise and
   measure-theoretic counterexamples to the unscaled general-variance numerator printed in the
   source text.

## Main declarations

* `Papers.«arxiv-2411.05512».bivResidX`, `Papers.«arxiv-2411.05512».bivResidY`,
  `Papers.«arxiv-2411.05512».bivStdResidX`, `Papers.«arxiv-2411.05512».bivStdResidY`,
  `Papers.«arxiv-2411.05512».bivLocalDep`, `Papers.«arxiv-2411.05512».bivLocalDepAux`:
  Bairamov–Kotz bivariate local dependence function and standardized rational surface.
* `Papers.«arxiv-2411.05512».bivLocalDep_eq_stdResid_div`,
  `Papers.«arxiv-2411.05512».bivLocalDep_eq_bivLocalDepAux`,
  `Papers.«arxiv-2411.05512».bivLocalDepAux_eq_bivLocalDep_of_rightInv`: standardized ratio and
  generalized-inverse representations of $H(x, y)$.
* `Papers.«arxiv-2411.05512».bivLocalDep_ae_eq_zero_of_indepFun`,
  `Papers.«arxiv-2411.05512».abs_bivLocalDep_le_one`,
  `Papers.«arxiv-2411.05512».abs_pearsonCorr_eq_one_of_abs_bivLocalDep_eq_one`,
  `Papers.«arxiv-2411.05512».pearsonCorr_ne_zero_of_abs_bivLocalDep_eq_one`,
  `Papers.«arxiv-2411.05512».bivLocalDep_ae_eq_zero_cases`,
  `Papers.«arxiv-2411.05512».bivStdResid_eq_or_eq_neg_of_abs_pearsonCorr_eq_one`,
  `Papers.«arxiv-2411.05512».saddlePoint_bivLocalDepAux_zero`,
  `Papers.«arxiv-2411.05512».not_isLocalMax_bivLocalDep_of_strictMono`,
  `Papers.«arxiv-2411.05512».not_isLocalMin_bivLocalDep_of_strictMono`: all six properties of the
  bivariate local dependence function.
* `Papers.«arxiv-2411.05512».bivNormalCov`, `Papers.«arxiv-2411.05512».bivNormalLocalDep`,
  `Papers.«arxiv-2411.05512».multivariateGaussianPDFReal_bivNormalCov`,
  `Papers.«arxiv-2411.05512».condExpAt_bivCoordX_bivNormal_ae`,
  `Papers.«arxiv-2411.05512».condExpAt_bivCoordY_bivNormal_ae`,
  `Papers.«arxiv-2411.05512».bivLocalDep_bivNormal_ae_eq`,
  `Papers.«arxiv-2411.05512».bivNormalLocalDep_one_one`,
  `Papers.«arxiv-2411.05512».bivNormalLocalDep_one_one_eq_bivLocalDepAux`: centered bivariate normal
  covariance matrix, density agreement, linear regressions, general-variance local dependence
  formula, and unit-variance specializations.

## Source correspondence

* Section 1 (`The_multivariate_local_dependence_function.tex`, lines 69–106) and Section 2
  (lines 131–172) of `arXiv:2411.05512v1`: `bivResidX`, `bivResidY`, `bivStdResidX`,
  `bivStdResidY`, `bivLocalDep`, `bivLocalDepAux`, `bivLocalDep_eq_stdResid_div`,
  `bivLocalDep_eq_bivLocalDepAux`, `bivLocalDepAux_eq_bivLocalDep_of_rightInv`,
  `bivNormalLocalDep_one_one_eq_bivLocalDepAux`.
* Section 2.1, `\label{Theorem 1}` (lines 181–219) of `arXiv:2411.05512v1`:
  properties $1^\circ$–$6^\circ$ of $H(x, y)$ (`bivLocalDep_ae_eq_zero_of_indepFun`,
  `bivLocalDep_ae_eq_zero_joint_of_indepFun`, `abs_bivLocalDep_le_one`,
  `pearsonCorr_ne_zero_of_abs_bivLocalDep_eq_one`, `bivLocalDep_ae_eq_zero_cases`,
  `bivStdResid_eq_or_eq_neg_of_abs_pearsonCorr_eq_one`,
  `bivLocalDep_eq_pearsonCorr_of_stdResid_eq_zero`, `saddlePoint_bivLocalDepAux_zero`,
  `not_isLocalMax_bivLocalDep_of_strictMono`, `not_isLocalMin_bivLocalDep_of_strictMono`).
* Section 2.2, Example 1 and `\label{bn1}` (lines 223–237) of `arXiv:2411.05512v1`:
  `bivNormalCov`, `multivariateGaussianPDFReal_bivNormalCov`, `condExpAt_bivCoordX_bivNormal_ae`,
  `condExpAt_bivCoordY_bivNormal_ae`, `bivNormalLocalDep`, `bivLocalDep_bivNormal_ae_eq`,
  `bivNormalLocalDep_one_one`, `bivLocalDep_bivNormal_unit_ae_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology
open scoped RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2411_05512

/-! ### 1. Bairamov–Kotz Bivariate Local Dependence Function -/

section BairamovKotzDefinition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unstandardized conditional residual $\mathbb{E}[X] - \mathbb{E}[X \mid Y = y]$ of `X` given
`Y = y`. -/
def bivResidX (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (y : ℝ) : ℝ :=
  (∫ ω, X ω ∂P) - condExpAt X Y P y

/-- Definitional unfolding of `bivResidX`. -/
theorem bivResidX_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (y : ℝ) :
    bivResidX X Y P y = (∫ ω, X ω ∂P) - condExpAt X Y P y := by rfl

/-- Unstandardized conditional residual $\mathbb{E}[Y] - \mathbb{E}[Y \mid X = x]$ of `Y` given
`X = x`. -/
def bivResidY (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) : ℝ :=
  (∫ ω, Y ω ∂P) - condExpAt Y X P x

/-- Definitional unfolding of `bivResidY`. -/
theorem bivResidY_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    bivResidY X Y P x = (∫ ω, Y ω ∂P) - condExpAt Y X P x := by rfl

/-- Standardized conditional residual
$\phi_X(y) = \frac{\mathbb{E}[X] - \mathbb{E}[X \mid Y = y]}{\sigma_X}$ of `X` given `Y = y`. -/
def bivStdResidX (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (y : ℝ) : ℝ :=
  bivResidX X Y P y / √Var[X; P]

/-- Definitional unfolding of `bivStdResidX`. -/
theorem bivStdResidX_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (y : ℝ) :
    bivStdResidX X Y P y = bivResidX X Y P y / √Var[X; P] := by rfl

/-- Standardized conditional residual
$\phi_Y(x) = \frac{\mathbb{E}[Y] - \mathbb{E}[Y \mid X = x]}{\sigma_Y}$ of `Y` given `X = x`. -/
def bivStdResidY (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) : ℝ :=
  bivResidY X Y P x / √Var[Y; P]

/-- Definitional unfolding of `bivStdResidY`. -/
theorem bivStdResidY_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    bivStdResidY X Y P x = bivResidY X Y P x / √Var[Y; P] := by rfl

/-- Symmetry connecting `bivResidY X Y P` and `bivResidX Y X P`. -/
@[simp, grind =]
theorem bivResidY_eq_bivResidX_swap (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    bivResidY X Y P x = bivResidX Y X P x := by rfl

/-- Symmetry connecting `bivStdResidY X Y P` and `bivStdResidX Y X P`. -/
@[simp, grind =]
theorem bivStdResidY_eq_bivStdResidX_swap (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : ℝ) :
    bivStdResidY X Y P x = bivStdResidX Y X P x := by rfl

/-- Measurability of `bivResidX`. -/
@[fun_prop]
theorem measurable_bivResidX (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (bivResidX X Y P) :=
  measurable_const.sub (measurable_condExpAt X Y P)

/-- Measurability of `bivResidY`. -/
@[fun_prop]
theorem measurable_bivResidY (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (bivResidY X Y P) :=
  measurable_const.sub (measurable_condExpAt Y X P)

/-- Measurability of `bivStdResidX`. -/
@[fun_prop]
theorem measurable_bivStdResidX (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (bivStdResidX X Y P) :=
  (measurable_bivResidX X Y P).div_const _

/-- Measurability of `bivStdResidY`. -/
@[fun_prop]
theorem measurable_bivStdResidY (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (bivStdResidY X Y P) :=
  (measurable_bivResidY X Y P).div_const _

/-- **Bairamov–Kotz bivariate local dependence function** $H(x, y)$ of real random variables `X`
and `Y` at a point `p = (x, y) : ℝ × ℝ`:
$$H(x, y) = \frac{\mathbb{E}[(X - \mathbb{E}[X \mid Y = y])(Y - \mathbb{E}[Y \mid X = x])]}
  {\sqrt{\mathbb{E}[(X - \mathbb{E}[X \mid Y = y])^2]}
   \sqrt{\mathbb{E}[(Y - \mathbb{E}[Y \mid X = x])^2]}}.$$ -/
def bivLocalDep (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ × ℝ) : ℝ :=
  (∫ ω, (X ω - condExpAt X Y P p.2) * (Y ω - condExpAt Y X P p.1) ∂P) /
    (√(∫ ω, (X ω - condExpAt X Y P p.2) ^ 2 ∂P) *
      √(∫ ω, (Y ω - condExpAt Y X P p.1) ^ 2 ∂P))

/-- Definitional unfolding of `bivLocalDep`. -/
theorem bivLocalDep_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ × ℝ) :
    bivLocalDep X Y P p =
      (∫ ω, (X ω - condExpAt X Y P p.2) * (Y ω - condExpAt Y X P p.1) ∂P) /
        (√(∫ ω, (X ω - condExpAt X Y P p.2) ^ 2 ∂P) *
          √(∫ ω, (Y ω - condExpAt Y X P p.1) ^ 2 ∂P)) := by rfl

/-- Symmetry of `bivLocalDep` under swapping `(X, Y)` and `(x, y)`. -/
theorem bivLocalDep_swap (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x y : ℝ) :
    bivLocalDep Y X P (y, x) = bivLocalDep X Y P (x, y) := by
  simp only [bivLocalDep]
  have hnum : (∫ ω, (Y ω - condExpAt Y X P x) * (X ω - condExpAt X Y P y) ∂P) =
      ∫ ω, (X ω - condExpAt X Y P y) * (Y ω - condExpAt Y X P x) ∂P := by
    congr with ω; ring
  rw [hnum, mul_comm (√(∫ ω, (Y ω - condExpAt Y X P x) ^ 2 ∂P))]

/-- Standardized rational local dependence surface
$$h(\rho; t, s) = \frac{\rho + t s}{\sqrt{1 + t^2}\sqrt{1 + s^2}}.$$ -/
def bivLocalDepAux (ρ t s : ℝ) : ℝ :=
  (ρ + t * s) / (√(1 + t ^ 2) * √(1 + s ^ 2))

/-- Definitional unfolding of `bivLocalDepAux`. -/
theorem bivLocalDepAux_def (ρ t s : ℝ) :
    bivLocalDepAux ρ t s = (ρ + t * s) / (√(1 + t ^ 2) * √(1 + s ^ 2)) := by rfl

/-- At `(t, s) = (0, 0)`, the standardized surface `bivLocalDepAux ρ 0 0` equals `ρ`. -/
@[simp, grind =]
theorem bivLocalDepAux_zero_right_zero_left (ρ : ℝ) :
    bivLocalDepAux ρ 0 0 = ρ := by simp [bivLocalDepAux]

/-- Symmetry of `bivLocalDepAux ρ` in its two standardized residual coordinates. -/
theorem bivLocalDepAux_comm (ρ t s : ℝ) :
    bivLocalDepAux ρ t s = bivLocalDepAux ρ s t := by
  simp only [bivLocalDepAux, mul_comm t s, mul_comm (√(1 + t ^ 2))]

/-- Simultaneous sign-flip invariance of `bivLocalDepAux ρ` in `(t, s)`. -/
@[simp, grind =]
theorem bivLocalDepAux_neg_neg (ρ t s : ℝ) :
    bivLocalDepAux ρ (-t) (-s) = bivLocalDepAux ρ t s := by simp [bivLocalDepAux]

/-- Negating `ρ` and one coordinate negates `bivLocalDepAux`. -/
theorem bivLocalDepAux_neg_rho_neg_right (ρ t s : ℝ) :
    bivLocalDepAux (-ρ) t (-s) = -bivLocalDepAux ρ t s := by
  simp only [bivLocalDepAux, mul_neg, neg_sq]; ring

/-- **Standardized ratio representation of `bivLocalDep`**: for square-integrable random variables
`X` and `Y` with nonzero variances under a probability measure `P`,
$$H(x, y) = \frac{\rho_{X,Y} + \phi_X(y)\phi_Y(x)}
  {\sqrt{1 + \phi_Y(x)^2}\sqrt{1 + \phi_X(y)^2}}.$$ -/
theorem bivLocalDep_eq_stdResid_div {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (x y : ℝ) :
    bivLocalDep X Y P (x, y) =
      (ProbabilityTheory.pearsonCorr X Y P + bivStdResidX X Y P y * bivStdResidY X Y P x) /
        (√(1 + bivStdResidY X Y P x ^ 2) * √(1 + bivStdResidX X Y P y ^ 2)) := by
  have hVX_pos : 0 < Var[X; P] := (variance_nonneg X P).lt_of_ne' hVX
  have hVY_pos : 0 < Var[Y; P] := (variance_nonneg Y P).lt_of_ne' hVY
  have hσX : 0 < √Var[X; P] := Real.sqrt_pos.mpr hVX_pos
  have hσY : 0 < √Var[Y; P] := Real.sqrt_pos.mpr hVY_pos
  have hσX2 : √Var[X; P] ^ 2 = Var[X; P] := Real.sq_sqrt hVX_pos.le
  have hσY2 : √Var[Y; P] ^ 2 = Var[Y; P] := Real.sq_sqrt hVY_pos.le
  have hnum := integral_sub_mul_sub_eq_covariance_add hX hY (condExpAt X Y P y) (condExpAt Y X P x)
  have hdX := integral_sub_condExpAt_sq (W := Y) hX y
  have hdY := integral_sub_condExpAt_sq (W := X) hY x
  rw [bivLocalDep, hnum, hdX, hdY, ProbabilityTheory.pearsonCorr_def,
    bivStdResidX, bivStdResidY, ← bivResidX, ← bivResidY]
  have hsqX : √(Var[X; P] + bivResidX X Y P y ^ 2) =
      √Var[X; P] * √(1 + (bivResidX X Y P y / √Var[X; P]) ^ 2) := by
    have hfac : Var[X; P] + bivResidX X Y P y ^ 2 =
        √Var[X; P] ^ 2 * (1 + (bivResidX X Y P y / √Var[X; P]) ^ 2) := by
      rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hσX.ne'), hσX2]
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσX.le]
  have hsqY : √(Var[Y; P] + bivResidY X Y P x ^ 2) =
      √Var[Y; P] * √(1 + (bivResidY X Y P x / √Var[Y; P]) ^ 2) := by
    have hfac : Var[Y; P] + bivResidY X Y P x ^ 2 =
        √Var[Y; P] ^ 2 * (1 + (bivResidY X Y P x / √Var[Y; P]) ^ 2) := by
      rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hσY.ne'), hσY2]
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσY.le]
  rw [hsqX, hsqY]
  have hd1 : 0 < √(1 + (bivResidX X Y P y / √Var[X; P]) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd2 : 0 < √(1 + (bivResidY X Y P x / √Var[Y; P]) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hσX.ne', hσY.ne', hd1.ne', hd2.ne']

/-- **Equivalence with the standardized surface `bivLocalDepAux`**:
$H(x, y) = h(\rho_{X,Y}; \phi_X(y), \phi_Y(x))$. -/
theorem bivLocalDep_eq_bivLocalDepAux {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (x y : ℝ) :
    bivLocalDep X Y P (x, y) =
      bivLocalDepAux (ProbabilityTheory.pearsonCorr X Y P)
        (bivStdResidX X Y P y) (bivStdResidY X Y P x) := by
  rw [bivLocalDep_eq_stdResid_div hX hY hVX hVY x y, bivLocalDepAux,
    mul_comm (√(1 + bivStdResidY X Y P x ^ 2))]

/-- **Generalized-inverse representation**: whenever `invY` and `invX` satisfy
`bivStdResidY X Y P (invY s) = s` and `bivStdResidX X Y P (invX t) = t` (in particular for right
inverses of strictly monotone standardized residuals),
$h(\rho_{X,Y}; t, s) = H(\phi_Y^{-1}(s), \phi_X^{-1}(t))$. -/
theorem bivLocalDepAux_eq_bivLocalDep_of_rightInv {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) {invX invY : ℝ → ℝ} {t s : ℝ}
    (ht : bivStdResidX X Y P (invX t) = t) (hs : bivStdResidY X Y P (invY s) = s) :
    bivLocalDepAux (ProbabilityTheory.pearsonCorr X Y P) t s =
      bivLocalDep X Y P (invY s, invX t) := by
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY (invY s) (invX t), ht, hs]

end BairamovKotzDefinition

/-! ### 2. Properties of the Bivariate Local Dependence Function -/

section BairamovKotzProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Product-marginal a.e. vanishing under independence**: if `X` and `Y` are independent
square-integrable random variables under `P`, then `bivLocalDep X Y P p = 0` for
`(P.map X).prod (P.map Y)`-almost every `p`. -/
theorem bivLocalDep_ae_eq_zero_of_indepFun {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hind : X ⟂ᵢ[P] Y) :
    ∀ᵐ p ∂(P.map X).prod (P.map Y), bivLocalDep X Y P p = 0 := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hXY : condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P :=
    condExpAt_ae_eq_integral_of_indepFun hY.aemeasurable hXi hind
  have hYX : condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P :=
    condExpAt_ae_eq_integral_of_indepFun hX.aemeasurable hYi hind.symm
  have hcov : cov[X, Y; P] = 0 := hind.covariance_eq_zero hX hY
  have hp1 : ∀ᵐ p : ℝ × ℝ ∂(P.map X).prod (P.map Y), condExpAt Y X P p.1 = ∫ ω, Y ω ∂P :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hYX
  have hp2 : ∀ᵐ p : ℝ × ℝ ∂(P.map X).prod (P.map Y), condExpAt X Y P p.2 = ∫ ω, X ω ∂P :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hXY
  filter_upwards [hp1, hp2] with p hpY hpX
  rw [bivLocalDep, integral_sub_mul_sub_eq_covariance_add hX hY, hpX, hpY, hcov, sub_self,
    sub_self, mul_zero, add_zero, zero_div]

/-- **Joint-law a.e. vanishing under independence**: if `X` and `Y` are independent
square-integrable random variables under `P`, then `bivLocalDep X Y P p = 0` for
`P.map (fun ω ↦ (X ω, Y ω))`-almost every `p`. -/
theorem bivLocalDep_ae_eq_zero_joint_of_indepFun {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hind : X ⟂ᵢ[P] Y) :
    ∀ᵐ p ∂P.map (fun ω ↦ (X ω, Y ω)), bivLocalDep X Y P p = 0 := by
  rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact bivLocalDep_ae_eq_zero_of_indepFun hX hY hind

private lemma bivLocalDepAux_denom_sq_sub_num_sq (ρ t s : ℝ) :
    (1 + t ^ 2) * (1 + s ^ 2) - (ρ + t * s) ^ 2 =
      (1 - ρ ^ 2) * (1 + s ^ 2) + (t - ρ * s) ^ 2 := by
  ring

/-- **Unit bound for `bivLocalDepAux`**: whenever `|ρ| ≤ 1`, the standardized local dependence
surface satisfies `|bivLocalDepAux ρ t s| ≤ 1` for all `t s : ℝ`. -/
theorem abs_bivLocalDepAux_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (t s : ℝ) :
    |bivLocalDepAux ρ t s| ≤ 1 := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
    linarith
  have hden_pos : 0 < √(1 + t ^ 2) * √(1 + s ^ 2) := by positivity
  rw [bivLocalDepAux, abs_div, abs_of_pos hden_pos, div_le_one hden_pos,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hid := bivLocalDepAux_denom_sq_sub_num_sq ρ t s
  have hpos : 0 ≤ (1 - ρ ^ 2) * (1 + s ^ 2) + (t - ρ * s) ^ 2 := by positivity
  linarith

/-- **Unit bound `|H(x, y)| ≤ 1`**: for any square-integrable random variables `X` and `Y` under a
finite measure `P` and every point `p : ℝ × ℝ`, `|bivLocalDep X Y P p| ≤ 1`. -/
theorem abs_bivLocalDep_le_one {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (p : ℝ × ℝ) :
    |bivLocalDep X Y P p| ≤ 1 := by
  let U : Ω → ℝ := fun ω ↦ X ω - condExpAt X Y P p.2
  let V : Ω → ℝ := fun ω ↦ Y ω - condExpAt Y X P p.1
  have hU : MemLp U 2 P := hX.sub (memLp_const _)
  have hV : MemLp V 2 P := hY.sub (memLp_const _)
  have hU_nn : 0 ≤ ∫ ω, U ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hd_nn : 0 ≤ √(∫ ω, U ω ^ 2 ∂P) * √(∫ ω, V ω ^ 2 ∂P) := by positivity
  rw [bivLocalDep]
  change |(∫ ω, U ω * V ω ∂P) / (√(∫ ω, U ω ^ 2 ∂P) * √(∫ ω, V ω ^ 2 ∂P))| ≤ 1
  rw [abs_div, abs_of_nonneg hd_nn]
  by_cases hd : √(∫ ω, U ω ^ 2 ∂P) * √(∫ ω, V ω ^ 2 ∂P) = 0
  · simp [hd]
  · rw [div_le_one (hd_nn.lt_of_ne' hd), ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hU_nn]
    exact Real.sqrt_le_sqrt (integral_mul_sq_le_integral_sq_mul hU hV)

/-- Range membership form of the unit bound: `bivLocalDep X Y P p ∈ Set.Icc (-1) 1`. -/
theorem bivLocalDep_mem_Icc {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (p : ℝ × ℝ) :
    bivLocalDep X Y P p ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_bivLocalDep_le_one hX hY p)

/-- Characterization of unit magnitude on the standardized surface `bivLocalDepAux` when `|ρ| ≤ 1`:
`|bivLocalDepAux ρ t s| = 1 ↔ |ρ| = 1 ∧ t = ρ * s`. -/
theorem abs_bivLocalDepAux_eq_one_iff {ρ : ℝ} (hρ : |ρ| ≤ 1) (t s : ℝ) :
    |bivLocalDepAux ρ t s| = 1 ↔ |ρ| = 1 ∧ t = ρ * s := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
    linarith
  have hs_pos : 0 < 1 + s ^ 2 := by positivity
  have ht_pos : 0 < 1 + t ^ 2 := by positivity
  have hden_pos : 0 < √(1 + t ^ 2) * √(1 + s ^ 2) := by positivity
  have hden_sq : (√(1 + t ^ 2) * √(1 + s ^ 2)) ^ 2 = (1 + t ^ 2) * (1 + s ^ 2) := by
    rw [mul_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt hs_pos.le]
  constructor
  · intro heq
    rw [bivLocalDepAux, abs_div, abs_of_pos hden_pos, div_eq_one_iff_eq hden_pos.ne'] at heq
    have hsq : (ρ + t * s) ^ 2 = (1 + t ^ 2) * (1 + s ^ 2) := by
      calc
        (ρ + t * s) ^ 2 = |ρ + t * s| ^ 2 := (sq_abs _).symm
        _ = (√(1 + t ^ 2) * √(1 + s ^ 2)) ^ 2 := by rw [heq]
        _ = (1 + t ^ 2) * (1 + s ^ 2) := hden_sq
    have hzero : (1 - ρ ^ 2) * (1 + s ^ 2) + (t - ρ * s) ^ 2 = 0 := by
      linarith [bivLocalDepAux_denom_sq_sub_num_sq ρ t s]
    have hterm1 : (1 - ρ ^ 2) * (1 + s ^ 2) = 0 := by
      nlinarith [mul_nonneg h1ρ hs_pos.le, sq_nonneg (t - ρ * s)]
    have hterm2 : (t - ρ * s) ^ 2 = 0 := by linarith
    have hρ2 : ρ ^ 2 = 1 := by
      rcases mul_eq_zero.mp hterm1 with h | h <;> linarith
    have habsρ : |ρ| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, hρ2, Real.sqrt_one]
    exact ⟨habsρ, sub_eq_zero.mp (sq_eq_zero_iff.mp hterm2)⟩
  · rintro ⟨habsρ, hts⟩
    have hρ2 : ρ ^ 2 = 1 := by
      calc
        ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
        _ = 1 := by rw [habsρ, one_pow]
    rw [bivLocalDepAux, abs_div, abs_of_pos hden_pos, div_eq_one_iff_eq hden_pos.ne']
    have hnum : ρ + t * s = ρ * (1 + s ^ 2) := by rw [hts]; ring
    have ht1 : 1 + t ^ 2 = 1 + s ^ 2 := by rw [hts, mul_pow, hρ2, one_mul]
    rw [hnum, abs_mul, habsρ, one_mul, ht1, abs_of_pos hs_pos, Real.mul_self_sqrt hs_pos.le]

/-- **Sharp extremal-correlation implication (`|H(x, y)| = 1` forces `|ρ| = 1`)**: for
square-integrable random variables `X` and `Y` with nonzero variances under a probability measure
`P`, if `|bivLocalDep X Y P p| = 1` at some point `p : ℝ × ℝ`, then
`|ProbabilityTheory.pearsonCorr X Y P| = 1`. -/
theorem abs_pearsonCorr_eq_one_of_abs_bivLocalDep_eq_one {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) {p : ℝ × ℝ}
    (hp : |bivLocalDep X Y P p| = 1) :
    |ProbabilityTheory.pearsonCorr X Y P| = 1 := by
  rcases p with ⟨x, y⟩
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x y] at hp
  exact ((abs_bivLocalDepAux_eq_one_iff
    (ProbabilityTheory.abs_pearsonCorr_le_one hX hY) _ _).mp hp).1

/-- **Nonzero correlation from unit local dependence (`|H(x, y)| = 1` implies `ρ ≠ 0`)**: under
nonzero variances `Var[X; P] ≠ 0` and `Var[Y; P] ≠ 0`, if `|bivLocalDep X Y P p| = 1` at some
point `p : ℝ × ℝ`, then `ProbabilityTheory.pearsonCorr X Y P ≠ 0`. -/
theorem pearsonCorr_ne_zero_of_abs_bivLocalDep_eq_one {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) {p : ℝ × ℝ}
    (hp : |bivLocalDep X Y P p| = 1) :
    ProbabilityTheory.pearsonCorr X Y P ≠ 0 := by
  have habs := abs_pearsonCorr_eq_one_of_abs_bivLocalDep_eq_one hX hY hVX hVY hp
  intro h0
  simp [h0] at habs

/-- Product-marginal a.e. vanishing of `bivLocalDep` forces
`ProbabilityTheory.pearsonCorr X Y P = 0`. -/
theorem pearsonCorr_eq_zero_of_bivLocalDep_ae_eq_zero {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (hzero : ∀ᵐ p ∂(P.map X).prod (P.map Y), bivLocalDep X Y P p = 0) :
    ProbabilityTheory.pearsonCorr X Y P = 0 := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hprod_ae : (fun p : ℝ × ℝ ↦ bivStdResidY X Y P p.1 * bivStdResidX X Y P p.2) =ᵐ[
      (P.map X).prod (P.map Y)] fun _ ↦ -ProbabilityTheory.pearsonCorr X Y P := by
    filter_upwards [hzero] with ⟨x, y⟩ hxy
    rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x y, bivLocalDepAux] at hxy
    have hden : √(1 + bivStdResidX X Y P y ^ 2) * √(1 + bivStdResidY X Y P x ^ 2) ≠ 0 :=
      by positivity
    have hnum := (div_eq_zero_iff.mp hxy).resolve_right hden
    linarith
  have hmean_X : ∫ y, bivStdResidX X Y P y ∂P.map Y = 0 := by
    unfold bivStdResidX bivResidX
    rw [integral_div, integral_sub (integrable_const _)
      (integrable_condExpAt_map hY.aemeasurable hXi), integral_const, probReal_univ, one_smul,
      integral_condExpAt_map hY.aemeasurable hXi, sub_self, zero_div]
  have hint := integral_congr_ae hprod_ae
  rw [integral_prod_mul (bivStdResidY X Y P) (bivStdResidX X Y P), hmean_X, mul_zero,
    integral_const, probReal_univ, one_smul] at hint
  linarith

/-- **Regression dichotomy when `H = 0` almost everywhere on the product marginals**: if
`bivLocalDep X Y P = 0` almost everywhere under `(P.map X).prod (P.map Y)` for square-integrable
random variables with nonzero variances, then `pearsonCorr X Y P = 0` and either:
1. both conditional expectations equal their unconditional means almost everywhere
   (regression independence),
2. `condExpAt X Y P` equals `∫ X` almost everywhere while `condExpAt Y X P` is not almost everywhere
   constant on `P.map X`, or
3. `condExpAt Y X P` equals `∫ Y` almost everywhere while `condExpAt X Y P` is not almost everywhere
   constant on `P.map Y`. -/
theorem bivLocalDep_ae_eq_zero_cases {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (hzero : ∀ᵐ p ∂(P.map X).prod (P.map Y), bivLocalDep X Y P p = 0) :
    ProbabilityTheory.pearsonCorr X Y P = 0 ∧
      ((condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P) ∧
          (condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P) ∨
        (condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P) ∧
          ¬(∃ c : ℝ, condExpAt Y X P =ᵐ[P.map X] fun _ ↦ c) ∨
        (condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P) ∧
          ¬(∃ c : ℝ, condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ c)) := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hρ : ProbabilityTheory.pearsonCorr X Y P = 0 :=
    pearsonCorr_eq_zero_of_bivLocalDep_ae_eq_zero hX hY hVX hVY hzero
  refine ⟨hρ, ?_⟩
  have hσX : √Var[X; P] ≠ 0 := (Real.sqrt_pos.mpr ((variance_nonneg X P).lt_of_ne' hVX)).ne'
  have hσY : √Var[Y; P] ≠ 0 := (Real.sqrt_pos.mpr ((variance_nonneg Y P).lt_of_ne' hVY)).ne'
  have hprod_res : ∀ᵐ p : ℝ × ℝ ∂(P.map X).prod (P.map Y),
      (fun x ↦ |bivResidY X Y P x|) p.1 * (fun y ↦ |bivResidX X Y P y|) p.2 = 0 := by
    filter_upwards [hzero] with ⟨x, y⟩ hxy
    rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x y, hρ, bivLocalDepAux, zero_add] at hxy
    have hden : √(1 + bivStdResidX X Y P y ^ 2) * √(1 + bivStdResidY X Y P x ^ 2) ≠ 0 :=
      by positivity
    have hmul := (div_eq_zero_iff.mp hxy).resolve_right hden
    rw [bivStdResidX, bivStdResidY, div_mul_div_comm, div_eq_zero_iff] at hmul
    have hmul' := hmul.resolve_right (mul_ne_zero hσX hσY)
    change |bivResidY X Y P x| * |bivResidX X Y P y| = 0
    rw [← abs_mul, mul_comm (bivResidY X Y P x), hmul', abs_zero]
  have hint_prod : ∫ p, (fun x ↦ |bivResidY X Y P x|) p.1 *
      (fun y ↦ |bivResidX X Y P y|) p.2 ∂(P.map X).prod (P.map Y) = 0 :=
    integral_eq_zero_of_ae hprod_res
  rw [integral_prod_mul (fun x ↦ |bivResidY X Y P x|) (fun y ↦ |bivResidX X Y P y|)] at hint_prod
  have hint_absX : Integrable (fun y ↦ |bivResidX X Y P y|) (P.map Y) :=
    ((integrable_const _).sub (integrable_condExpAt_map hY.aemeasurable hXi)).abs
  have hint_absY : Integrable (fun x ↦ |bivResidY X Y P x|) (P.map X) :=
    ((integrable_const _).sub (integrable_condExpAt_map hX.aemeasurable hYi)).abs
  have hconstX : ∀ c : ℝ, (condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ c) → c = ∫ ω, X ω ∂P := fun c hc ↦ by
    have hi := integral_congr_ae hc
    rw [integral_condExpAt_map hY.aemeasurable hXi, integral_const, probReal_univ, one_smul] at hi
    exact hi.symm
  have hconstY : ∀ c : ℝ, (condExpAt Y X P =ᵐ[P.map X] fun _ ↦ c) → c = ∫ ω, Y ω ∂P := fun c hc ↦ by
    have hi := integral_congr_ae hc
    rw [integral_condExpAt_map hX.aemeasurable hYi, integral_const, probReal_univ, one_smul] at hi
    exact hi.symm
  rcases mul_eq_zero.mp hint_prod with hIY | hIX
  · have haeY : condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_absY).mp hIY]
        with x hx
      have hx0 : bivResidY X Y P x = 0 := abs_eq_zero.mp hx
      rw [bivResidY] at hx0
      linarith
    by_cases hEX : ∃ c : ℝ, condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ c
    · rcases hEX with ⟨c, hc⟩
      exact Or.inl ⟨hconstX c hc ▸ hc, haeY⟩
    · exact Or.inr (Or.inr ⟨haeY, hEX⟩)
  · have haeX : condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_absX).mp hIX]
        with y hy
      have hy0 : bivResidX X Y P y = 0 := abs_eq_zero.mp hy
      rw [bivResidX] at hy0
      linarith
    by_cases hEY : ∃ c : ℝ, condExpAt Y X P =ᵐ[P.map X] fun _ ↦ c
    · rcases hEY with ⟨c, hc⟩
      exact Or.inl ⟨haeX, hconstY c hc ▸ hc⟩
    · exact Or.inr (Or.inl ⟨haeX, hEY⟩)

/-- Pointwise everywhere corollary of the vanishing-surface dichotomy: if
`∀ p, bivLocalDep X Y P p = 0`, the same zero-correlation and regression dichotomy holds. -/
theorem bivLocalDep_eq_zero_forall_cases {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (hzero : ∀ p : ℝ × ℝ, bivLocalDep X Y P p = 0) :
    ProbabilityTheory.pearsonCorr X Y P = 0 ∧
      ((condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P) ∧
          (condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P) ∨
        (condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ ∫ ω, X ω ∂P) ∧
          ¬(∃ c : ℝ, condExpAt Y X P =ᵐ[P.map X] fun _ ↦ c) ∨
        (condExpAt Y X P =ᵐ[P.map X] fun _ ↦ ∫ ω, Y ω ∂P) ∧
          ¬(∃ c : ℝ, condExpAt X Y P =ᵐ[P.map Y] fun _ ↦ c)) :=
  bivLocalDep_ae_eq_zero_cases hX hY hVX hVY (.of_forall hzero)

/-- **Standardized residual equality up to sign from unit local dependence**: if
`|pearsonCorr X Y P| = 1` and `|bivLocalDep X Y P (x, y)| = 1` for square-integrable random
variables `X` and `Y`, then the standardized conditional residuals agree up to a sign:
`bivStdResidX X Y P y = bivStdResidY X Y P x ∨ bivStdResidX X Y P y = -bivStdResidY X Y P x`. -/
theorem bivStdResid_eq_or_eq_neg_of_abs_bivLocalDep_eq_one {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hρ : |ProbabilityTheory.pearsonCorr X Y P| = 1) {x y : ℝ}
    (hH : |bivLocalDep X Y P (x, y)| = 1) :
    bivStdResidX X Y P y = bivStdResidY X Y P x ∨
      bivStdResidX X Y P y = -bivStdResidY X Y P x := by
  have hVX : Var[X; P] ≠ 0 := fun h0 ↦ by simp [ProbabilityTheory.pearsonCorr_def, h0] at hρ
  have hVY : Var[Y; P] ≠ 0 := fun h0 ↦ by simp [ProbabilityTheory.pearsonCorr_def, h0] at hρ
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x y] at hH
  have hts := ((abs_bivLocalDepAux_eq_one_iff hρ.le _ _).mp hH).2
  rcases (abs_eq (zero_le_one' ℝ)).mp hρ with hpos | hneg
  · left; rwa [hpos, one_mul] at hts
  · right; rwa [hneg, neg_one_mul] at hts

/-- **Standardized residual equality up to sign when `|ρ| = 1` and `H(x, y) = 1`**: if
`|pearsonCorr X Y P| = 1` and `bivLocalDep X Y P (x, y) = 1`, then `bivStdResidX X Y P y` equals
`bivStdResidY X Y P x` up to a sign. -/
theorem bivStdResid_eq_or_eq_neg_of_abs_pearsonCorr_eq_one {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hρ : |ProbabilityTheory.pearsonCorr X Y P| = 1) {x y : ℝ}
    (hH : bivLocalDep X Y P (x, y) = 1) :
    bivStdResidX X Y P y = bivStdResidY X Y P x ∨
      bivStdResidX X Y P y = -bivStdResidY X Y P x :=
  bivStdResid_eq_or_eq_neg_of_abs_bivLocalDep_eq_one hX hY hρ (by rw [hH, abs_one])

/-- **Stationary value at zero standardized residuals**: at any point `(xStar, yStar)` satisfying
`bivStdResidX X Y P yStar = 0` and `bivStdResidY X Y P xStar = 0` (equivalently
$\mathbb{E}[X \mid Y = y^\ast] = \mathbb{E}[X]$ and $\mathbb{E}[Y \mid X = x^\ast] = \mathbb{E}[Y]$
under nonzero variances),
`bivLocalDep X Y P (xStar, yStar) = ProbabilityTheory.pearsonCorr X Y P`. -/
theorem bivLocalDep_eq_pearsonCorr_of_stdResid_eq_zero {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) {xStar yStar : ℝ}
    (hx : bivStdResidY X Y P xStar = 0) (hy : bivStdResidX X Y P yStar = 0) :
    bivLocalDep X Y P (xStar, yStar) = ProbabilityTheory.pearsonCorr X Y P := by
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY xStar yStar, hx, hy,
    bivLocalDepAux_zero_right_zero_left]

/-- Exact diagonal increment of `bivLocalDepAux ρ`:
$h(\rho; t, t) - h(\rho; 0, 0) = \frac{(1 - \rho) t^2}{1 + t^2}$. -/
theorem bivLocalDepAux_diag_sub (ρ t : ℝ) :
    bivLocalDepAux ρ t t - bivLocalDepAux ρ 0 0 = (1 - ρ) * t ^ 2 / (1 + t ^ 2) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  rw [bivLocalDepAux, bivLocalDepAux_zero_right_zero_left, Real.mul_self_sqrt ht.le]
  field_simp [ht.ne']
  ring

/-- Exact anti-diagonal increment of `bivLocalDepAux ρ`:
$h(\rho; t, -t) - h(\rho; 0, 0) = -\frac{(1 + \rho) t^2}{1 + t^2}$. -/
theorem bivLocalDepAux_antidiag_sub (ρ t : ℝ) :
    bivLocalDepAux ρ t (-t) - bivLocalDepAux ρ 0 0 = -((1 + ρ) * t ^ 2 / (1 + t ^ 2)) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  rw [bivLocalDepAux, neg_sq, bivLocalDepAux_zero_right_zero_left, Real.mul_self_sqrt ht.le]
  field_simp [ht.ne']
  ring

/-- Strict upward curvature of `bivLocalDepAux ρ` along `s = t` whenever `ρ < 1` and `t ≠ 0`. -/
theorem bivLocalDepAux_lt_diag {ρ t : ℝ} (hρ : ρ < 1) (ht : t ≠ 0) :
    bivLocalDepAux ρ 0 0 < bivLocalDepAux ρ t t := by
  have hsub := bivLocalDepAux_diag_sub ρ t
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hpos : 0 < (1 - ρ) * t ^ 2 / (1 + t ^ 2) := by positivity
  linarith

/-- Strict downward curvature of `bivLocalDepAux ρ` along `s = -t` whenever `-1 < ρ` and `t ≠ 0`. -/
theorem bivLocalDepAux_antidiag_lt {ρ t : ℝ} (hρ : -1 < ρ) (ht : t ≠ 0) :
    bivLocalDepAux ρ t (-t) < bivLocalDepAux ρ 0 0 := by
  have hsub := bivLocalDepAux_antidiag_sub ρ t
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hpos : 0 < (1 + ρ) * t ^ 2 / (1 + t ^ 2) := by positivity
  linarith

/-- Vanishing Fréchet derivative of `(t, s) ↦ bivLocalDepAux ρ t s` at the origin `(0, 0)` for
every `ρ : ℝ`. -/
theorem hasFDerivAt_bivLocalDepAux_zero (ρ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * |ρ| + 1, Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one)
    fun ⟨t, s⟩ hp ↦ ?_⟩
  have hnorm_lt : ‖(t, s)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp
  change ‖bivLocalDepAux ρ (0 + t) (0 + s) - bivLocalDepAux ρ 0 0 - 0‖ ≤
    (2 * |ρ| + 1) * ‖‖(t, s)‖ ^ 2‖
  rw [zero_add, zero_add, bivLocalDepAux_zero_right_zero_left, sub_zero]
  have ht1 : 1 ≤ √(1 + t ^ 2) := by
    calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hs1 : 1 ≤ √(1 + s ^ 2) := by
    calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  let D := √(1 + t ^ 2) * √(1 + s ^ 2)
  have hD1 : 1 ≤ D := by nlinarith
  have hD_pos : 0 < D := by linarith
  have hD_sq : D ^ 2 = 1 + t ^ 2 + s ^ 2 + t ^ 2 * s ^ 2 := by
    dsimp only [D]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hts_norm : |t * s| ≤ ‖(t, s)‖ ^ 2 := by
    rw [abs_mul, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    exact mul_le_mul (le_max_left |t| |s|) (le_max_right |t| |s|) (abs_nonneg _) (by positivity)
  have ht_norm : t ^ 2 ≤ ‖(t, s)‖ ^ 2 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) (le_max_left |t| |s|) 2
  have hs_norm : s ^ 2 ≤ ‖(t, s)‖ ^ 2 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) (le_max_right |t| |s|) 2
  have ht_lt_one : t ^ 2 ≤ 1 := by nlinarith [norm_nonneg (t, s)]
  have hDm1 : D - 1 ≤ 2 * ‖(t, s)‖ ^ 2 := by
    have hid : (D - 1) * (D + 1) = t ^ 2 + s ^ 2 + t ^ 2 * s ^ 2 := by linarith [hD_sq]
    have hprod : (D - 1) * (D + 1) ≤ 4 * ‖(t, s)‖ ^ 2 := by nlinarith
    nlinarith
  have hrew : bivLocalDepAux ρ t s - ρ = (t * s - ρ * (D - 1)) / D := by
    dsimp only [bivLocalDepAux, D]; field_simp [hD_pos.ne']; ring
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖(t, s)‖), abs_div,
    abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have htri : |t * s - ρ * (D - 1)| ≤ |t * s| + |ρ| * (D - 1) := by
    calc
      |t * s - ρ * (D - 1)| = |t * s + -(ρ * (D - 1))| := by ring_nf
      _ ≤ |t * s| + |-(ρ * (D - 1))| := abs_add_le _ _
      _ = |t * s| + |ρ| * (D - 1) := by
        rw [abs_neg, abs_mul ρ (D - 1), abs_of_nonneg (sub_nonneg.mpr hD1)]
  have hnum_le : |t * s - ρ * (D - 1)| ≤ (2 * |ρ| + 1) * ‖(t, s)‖ ^ 2 := by
    nlinarith [abs_nonneg ρ]
  have hcoeff_nn : 0 ≤ (2 * |ρ| + 1) * ‖(t, s)‖ ^ 2 := by positivity
  nlinarith

/-- Critical-point equation `fderiv ℝ (fun p ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) = 0`. -/
@[simp]
theorem fderiv_bivLocalDepAux_zero (ρ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) = 0 :=
  (hasFDerivAt_bivLocalDepAux_zero ρ).fderiv

/-- **No local maximum at `(0, 0)` when `ρ < 1`**: for every `ρ < 1`, `(0, 0)` is not a local
maximum of `(t, s) ↦ bivLocalDepAux ρ t s`. -/
theorem not_isLocalMax_bivLocalDepAux_zero {ρ : ℝ} (hρ : ρ < 1) :
    ¬ IsLocalMax (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) := by
  intro hmax
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  rcases hmax with ⟨ε, hε, hball⟩
  let t := ε / 2
  have ht_pos : 0 < t := half_pos hε
  have ht_mem : dist (t, t) (0, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht_pos, max_self]
    exact half_lt_self hε
  linarith [hball ht_mem, bivLocalDepAux_lt_diag hρ ht_pos.ne']

/-- **No local minimum at `(0, 0)` when `-1 < ρ`**: for every `-1 < ρ`, `(0, 0)` is not a local
minimum of `(t, s) ↦ bivLocalDepAux ρ t s`. -/
theorem not_isLocalMin_bivLocalDepAux_zero {ρ : ℝ} (hρ : -1 < ρ) :
    ¬ IsLocalMin (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) := by
  intro hmin
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  rcases hmin with ⟨ε, hε, hball⟩
  let t := ε / 2
  have ht_pos : 0 < t := half_pos hε
  have ht_mem : dist (t, -t) (0, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_neg,
      abs_of_pos ht_pos, max_self]
    exact half_lt_self hε
  linarith [hball ht_mem, bivLocalDepAux_antidiag_lt hρ ht_pos.ne']

/-- **Strict saddle point of `bivLocalDepAux` at `(0, 0)` for `|ρ| < 1`**: `(0, 0)` is a critical
point of `(t, s) ↦ bivLocalDepAux ρ t s` with value `ρ` that is neither a local maximum nor a
local minimum. -/
theorem saddlePoint_bivLocalDepAux_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    bivLocalDepAux ρ 0 0 = ρ ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) = 0 ∧
      ¬ IsLocalMax (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) ∧
      ¬ IsLocalMin (fun p : ℝ × ℝ ↦ bivLocalDepAux ρ p.1 p.2) (0, 0) :=
  ⟨bivLocalDepAux_zero_right_zero_left ρ, fderiv_bivLocalDepAux_zero ρ,
    not_isLocalMax_bivLocalDepAux_zero (abs_lt.mp hρ).2,
    not_isLocalMin_bivLocalDepAux_zero (abs_lt.mp hρ).1⟩

private lemma exists_mem_ball_eq_of_strictMono_or_anti {φ : ℝ → ℝ} {z : ℝ}
    (hcont : Continuous φ) (hmono : StrictMono φ ∨ StrictAnti φ) (hz : φ z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, (∀ u ∈ Set.Icc (-r) r, ∃ w, |w - z| < ε ∧ φ w = u) := by
  let d := min (ε / 2) 1
  have hd_pos : 0 < d := lt_min (half_pos hε) zero_lt_one
  have hd_lt_ε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hcont_d : ContinuousOn φ (Set.Icc (z - d) (z + d)) := hcont.continuousOn
  rcases hmono with hm | ha
  · have hneg : φ (z - d) < 0 := hz ▸ hm (by linarith)
    have hpos : 0 < φ (z + d) := hz ▸ hm (by linarith)
    let r := min (-φ (z - d)) (φ (z + d))
    refine ⟨r, lt_min (by linarith) hpos, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Set.Icc (φ (z - d)) (φ (z + d)) :=
      ⟨by linarith [hu.1, min_le_left (-φ (z - d)) (φ (z + d))],
       by linarith [hu.2, min_le_right (-φ (z - d)) (φ (z + d))]⟩
    rcases intermediate_value_Icc (by linarith : z - d ≤ z + d) hcont_d hu_mem with ⟨w, hw, hφw⟩
    exact ⟨w, abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩, hφw⟩
  · have hpos : 0 < φ (z - d) := hz ▸ ha (by linarith)
    have hneg : φ (z + d) < 0 := hz ▸ ha (by linarith)
    let r := min (φ (z - d)) (-φ (z + d))
    refine ⟨r, lt_min hpos (by linarith), fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Set.Icc (φ (z + d)) (φ (z - d)) :=
      ⟨by linarith [hu.1, min_le_right (φ (z - d)) (-φ (z + d))],
       by linarith [hu.2, min_le_left (φ (z - d)) (-φ (z + d))]⟩
    rcases intermediate_value_Icc' (by linarith : z - d ≤ z + d) hcont_d hu_mem with ⟨w, hw, hφw⟩
    exact ⟨w, abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩, hφw⟩

/-- **No local maximum in `(x, y)` coordinates when `ρ < 1`**: under continuous and strictly
monotone standardized residuals `bivStdResidX` and `bivStdResidY` vanishing at `(xStar, yStar)`,
`(xStar, yStar)` is not a local maximum of `bivLocalDep X Y P` whenever `pearsonCorr X Y P < 1`. -/
theorem not_isLocalMax_bivLocalDep_of_strictMono {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (hρ : ProbabilityTheory.pearsonCorr X Y P < 1) {xStar yStar : ℝ}
    (hcontX : Continuous (bivStdResidX X Y P)) (hcontY : Continuous (bivStdResidY X Y P))
    (hmonoX : StrictMono (bivStdResidX X Y P) ∨ StrictAnti (bivStdResidX X Y P))
    (hmonoY : StrictMono (bivStdResidY X Y P) ∨ StrictAnti (bivStdResidY X Y P))
    (hx : bivStdResidY X Y P xStar = 0) (hy : bivStdResidX X Y P yStar = 0) :
    ¬ IsLocalMax (bivLocalDep X Y P) (xStar, yStar) := by
  intro hmax
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  rcases hmax with ⟨ε, hε, hball⟩
  rcases exists_mem_ball_eq_of_strictMono_or_anti hcontX hmonoX hy hε with ⟨r₁, hr₁, hsurjX⟩
  rcases exists_mem_ball_eq_of_strictMono_or_anti hcontY hmonoY hx hε with ⟨r₂, hr₂, hsurjY⟩
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  rcases hsurjX r ⟨by linarith [min_le_left r₁ r₂], min_le_left _ _⟩ with ⟨y', hy'_d, hy'_eq⟩
  rcases hsurjY r ⟨by linarith [min_le_right r₁ r₂], min_le_right _ _⟩ with ⟨x', hx'_d, hx'_eq⟩
  have hdist : dist (x', y') (xStar, yStar) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx'_d hy'_d
  have hle := hball hdist
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x' y',
    bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY xStar yStar, hx'_eq, hy'_eq, hx, hy] at hle
  linarith [bivLocalDepAux_lt_diag hρ hr_pos.ne']

/-- **No local minimum in `(x, y)` coordinates when `-1 < ρ`**: under continuous and strictly
monotone standardized residuals `bivStdResidX` and `bivStdResidY` vanishing at `(xStar, yStar)`,
`(xStar, yStar)` is not a local minimum of `bivLocalDep X Y P` whenever
`-1 < pearsonCorr X Y P`. -/
theorem not_isLocalMin_bivLocalDep_of_strictMono {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0)
    (hρ : -1 < ProbabilityTheory.pearsonCorr X Y P) {xStar yStar : ℝ}
    (hcontX : Continuous (bivStdResidX X Y P)) (hcontY : Continuous (bivStdResidY X Y P))
    (hmonoX : StrictMono (bivStdResidX X Y P) ∨ StrictAnti (bivStdResidX X Y P))
    (hmonoY : StrictMono (bivStdResidY X Y P) ∨ StrictAnti (bivStdResidY X Y P))
    (hx : bivStdResidY X Y P xStar = 0) (hy : bivStdResidX X Y P yStar = 0) :
    ¬ IsLocalMin (bivLocalDep X Y P) (xStar, yStar) := by
  intro hmin
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  rcases hmin with ⟨ε, hε, hball⟩
  rcases exists_mem_ball_eq_of_strictMono_or_anti hcontX hmonoX hy hε with ⟨r₁, hr₁, hsurjX⟩
  rcases exists_mem_ball_eq_of_strictMono_or_anti hcontY hmonoY hx hε with ⟨r₂, hr₂, hsurjY⟩
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  rcases hsurjX r ⟨by linarith [min_le_left r₁ r₂], min_le_left _ _⟩ with ⟨y', hy'_d, hy'_eq⟩
  rcases hsurjY (-r) ⟨by linarith [min_le_right r₁ r₂], by linarith⟩ with ⟨x', hx'_d, hx'_eq⟩
  have hdist : dist (x', y') (xStar, yStar) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx'_d hy'_d
  have hge := hball hdist
  rw [bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY x' y',
    bivLocalDep_eq_bivLocalDepAux hX hY hVX hVY xStar yStar, hx'_eq, hy'_eq, hx, hy] at hge
  linarith [bivLocalDepAux_antidiag_lt hρ hr_pos.ne']

/-! #### Boundary Counterexamples at $|\rho| = 1$ -/

/-- **Boundary failure of the saddle-point claim at `ρ = 1`**: `(0, 0)` is a global maximum (and
hence a local maximum, not a saddle point) of `(t, s) ↦ bivLocalDepAux 1 t s` on `ℝ × ℝ`. -/
theorem isMaxOn_bivLocalDepAux_one :
    IsMaxOn (fun p : ℝ × ℝ ↦ bivLocalDepAux 1 p.1 p.2) Set.univ (0, 0) := by
  intro ⟨t, s⟩ _
  change bivLocalDepAux 1 t s ≤ bivLocalDepAux 1 0 0
  rw [bivLocalDepAux_zero_right_zero_left]
  exact (le_abs_self _).trans (abs_bivLocalDepAux_le_one (by norm_num) t s)

/-- Local-maximum corollary at `ρ = 1`: `IsLocalMax (fun p ↦ bivLocalDepAux 1 p.1 p.2) (0, 0)`. -/
theorem isLocalMax_bivLocalDepAux_one :
    IsLocalMax (fun p : ℝ × ℝ ↦ bivLocalDepAux 1 p.1 p.2) (0, 0) :=
  isMaxOn_bivLocalDepAux_one.isLocalMax Filter.univ_mem

/-- **Boundary failure of the saddle-point claim at `ρ = -1`**: `(0, 0)` is a global minimum (and
hence a local minimum, not a saddle point) of `(t, s) ↦ bivLocalDepAux (-1) t s` on `ℝ × ℝ`. -/
theorem isMinOn_bivLocalDepAux_neg_one :
    IsMinOn (fun p : ℝ × ℝ ↦ bivLocalDepAux (-1) p.1 p.2) Set.univ (0, 0) := by
  intro ⟨t, s⟩ _
  change bivLocalDepAux (-1) 0 0 ≤ bivLocalDepAux (-1) t s
  rw [bivLocalDepAux_zero_right_zero_left]
  exact neg_le_of_abs_le (abs_bivLocalDepAux_le_one (by norm_num) t s)

/-- Local-minimum corollary at `ρ = -1`:
`IsLocalMin (fun p ↦ bivLocalDepAux (-1) p.1 p.2) (0, 0)`. -/
theorem isLocalMin_bivLocalDepAux_neg_one :
    IsLocalMin (fun p : ℝ × ℝ ↦ bivLocalDepAux (-1) p.1 p.2) (0, 0) :=
  isMinOn_bivLocalDepAux_neg_one.isLocalMin Filter.univ_mem

/-- **Random-variable boundary witness at `ρ = 1`**: whenever `pearsonCorr X Y P = 1` and
`(xStar, yStar)` is a zero-residual point, `(xStar, yStar)` is a global maximum of
`bivLocalDep X Y P` on `ℝ × ℝ` (attaining `1`), rather than a saddle point. -/
theorem isMaxOn_bivLocalDep_of_pearsonCorr_eq_one {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hρ : ProbabilityTheory.pearsonCorr X Y P = 1) {xStar yStar : ℝ}
    (hx : bivStdResidY X Y P xStar = 0) (hy : bivStdResidX X Y P yStar = 0) :
    IsMaxOn (bivLocalDep X Y P) Set.univ (xStar, yStar) := by
  have hVX : Var[X; P] ≠ 0 := fun h0 ↦ by simp [ProbabilityTheory.pearsonCorr_def, h0] at hρ
  have hVY : Var[Y; P] ≠ 0 := fun h0 ↦ by simp [ProbabilityTheory.pearsonCorr_def, h0] at hρ
  intro p _
  change bivLocalDep X Y P p ≤ bivLocalDep X Y P (xStar, yStar)
  rw [bivLocalDep_eq_pearsonCorr_of_stdResid_eq_zero hX hY hVX hVY hx hy, hρ]
  exact (le_abs_self _).trans (abs_bivLocalDep_le_one hX hY p)

/-- Concrete standard-Gaussian witness of the `ρ = 1` boundary case: for `X = Y = id` under
`gaussianReal 0 1`, `pearsonCorr id id (gaussianReal 0 1) = 1` and `bivLocalDepAux 1` has a local
maximum at `(0, 0)`. -/
theorem pearsonCorr_id_self_gaussianReal_zero_one :
    ProbabilityTheory.pearsonCorr (id : ℝ → ℝ) (id : ℝ → ℝ) (gaussianReal 0 1) = 1 ∧
      IsLocalMax (fun p : ℝ × ℝ ↦
        bivLocalDepAux
          (ProbabilityTheory.pearsonCorr (id : ℝ → ℝ) (id : ℝ → ℝ) (gaussianReal 0 1))
          p.1 p.2) (0, 0) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp (by simp)
  have hV : 0 < Var[(id : ℝ → ℝ); gaussianReal 0 1] := by simp
  have hρ : ProbabilityTheory.pearsonCorr (id : ℝ → ℝ) (id : ℝ → ℝ) (gaussianReal 0 1) = 1 :=
    ProbabilityTheory.pearsonCorr_self hmem hV
  exact ⟨hρ, hρ ▸ isLocalMax_bivLocalDepAux_one⟩

end BairamovKotzProperties

/-! ### 3. Centered Bivariate Normal Local Dependence -/

section BivariateNormalExample

/-- The $2 \times 2$ covariance matrix of a centered bivariate normal vector with standard
deviations `σX`, `σY` and correlation `ρ`:
$$\Sigma = \begin{pmatrix} \sigma_X^2 & \sigma_X \sigma_Y \rho \\
  \sigma_X \sigma_Y \rho & \sigma_Y^2 \end{pmatrix}.$$ -/
def bivNormalCov (σX σY ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σX ^ 2, σX * σY * ρ], ![σX * σY * ρ, σY ^ 2]]

/-- Definitional unfolding of `bivNormalCov`. -/
theorem bivNormalCov_def (σX σY ρ : ℝ) :
    bivNormalCov σX σY ρ = Matrix.of ![![σX ^ 2, σX * σY * ρ], ![σX * σY * ρ, σY ^ 2]] := by rfl

/-- Symmetry (Hermitianness) of `bivNormalCov σX σY ρ`. -/
theorem isHermitian_bivNormalCov (σX σY ρ : ℝ) :
    (bivNormalCov σX σY ρ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivNormalCov]

/-- Determinant of `bivNormalCov σX σY ρ`: $\det \Sigma = \sigma_X^2 \sigma_Y^2 (1 - \rho^2)$. -/
@[simp, grind =]
theorem det_bivNormalCov (σX σY ρ : ℝ) :
    (bivNormalCov σX σY ρ).det = σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) := by
  rw [bivNormalCov, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Positive semidefiniteness of `bivNormalCov σX σY ρ` whenever `|ρ| ≤ 1`. -/
theorem posSemidef_bivNormalCov {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivNormalCov σX σY ρ).PosSemidef := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
    linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_bivNormalCov σX σY ρ) fun v ↦ ?_
  have hexp : star v ⬝ᵥ (bivNormalCov σX σY ρ *ᵥ v) =
      (σX * v 0 + ρ * (σY * v 1)) ^ 2 + (1 - ρ ^ 2) * (σY * v 1) ^ 2 := by
    simp [bivNormalCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]; positivity

/-- Strict positive definiteness of `bivNormalCov σX σY ρ` when `0 < σX`, `0 < σY`, and
`|ρ| < 1`. -/
theorem posDef_bivNormalCov {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) :
    (bivNormalCov σX σY ρ).PosDef := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_bivNormalCov σX σY ρ, fun v hv ↦ ?_⟩
  have hexp : star v ⬝ᵥ (bivNormalCov σX σY ρ *ᵥ v) =
      (σX * v 0 + ρ * (σY * v 1)) ^ 2 + (1 - ρ ^ 2) * (σY * v 1) ^ 2 := by
    simp [bivNormalCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
    simpa [hv1] using sq_pos_of_ne_zero (mul_ne_zero hσX.ne' hv0)
  · have hpos : 0 < (1 - ρ ^ 2) * (σY * v 1) ^ 2 :=
      mul_pos h1ρ (sq_pos_of_ne_zero (mul_ne_zero hσY.ne' hv1))
    linarith [sq_nonneg (σX * v 0 + ρ * (σY * v 1))]

/-- Explicit $2 \times 2$ inverse formula for `bivNormalCov σX σY ρ`. -/
theorem inv_bivNormalCov (σX σY ρ : ℝ) :
    (bivNormalCov σX σY ρ)⁻¹ =
      (σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2))⁻¹ •
        Matrix.of ![![σY ^ 2, -(σX * σY * ρ)], ![-(σX * σY * ρ), σX ^ 2]] := by
  rw [Matrix.inv_def, det_bivNormalCov, Ring.inverse_eq_inv, bivNormalCov, Matrix.adjugate_fin_two]
  rfl

/-- First coordinate projection `z ↦ z 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def bivCoordX (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0

/-- Definitional unfolding of `bivCoordX` as a function. -/
theorem bivCoordX_def : bivCoordX = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := by rfl

/-- Second coordinate projection `z ↦ z 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def bivCoordY (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 1

/-- Definitional unfolding of `bivCoordY` as a function. -/
theorem bivCoordY_def : bivCoordY = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := by rfl

/-- Pointwise evaluation of `bivCoordX`. -/
@[simp, grind =]
theorem bivCoordX_apply (z : EuclideanSpace ℝ (Fin 2)) : bivCoordX z = z 0 := by rfl

/-- Pointwise evaluation of `bivCoordY`. -/
@[simp, grind =]
theorem bivCoordY_apply (z : EuclideanSpace ℝ (Fin 2)) : bivCoordY z = z 1 := by rfl

/-- Exact agreement between `TauCeti.Probability.multivariateGaussianPDFReal 0 (bivNormalCov ...)`
and the classical textbook formula `bivNormalPDF σX σY ρ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem multivariateGaussianPDFReal_bivNormalCov {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (bivNormalCov σX σY ρ) z =
      bivNormalPDF σX σY ρ (z 0, z 1) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  have h2pi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    have hcard : (-(Fintype.card (Fin 2) : ℝ) / 2) = -1 := by norm_num
    rw [hcard, Real.rpow_neg_one]
  have hdet_rpow : (bivNormalCov σX σY ρ).det ^ (-(1 : ℝ) / 2) =
      (σX * σY * √(1 - ρ ^ 2))⁻¹ := by
    rw [det_bivNormalCov]
    have hpos : 0 < σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) := by positivity
    have hsqrt : √(σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2)) = σX * σY * √(1 - ρ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σX),
        Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
    rw [← hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
    congr 1; ring
  have hquad : ⟪z - 0, (bivNormalCov σX σY ρ)⁻¹.toEuclideanLin (z - 0)⟫ =
      (1 - ρ ^ 2)⁻¹ *
        ((z 0) ^ 2 / σX ^ 2 - 2 * ρ * (z 0 * z 1) / (σX * σY) + (z 1) ^ 2 / σY ^ 2) := by
    rw [sub_zero, inv_bivNormalCov σX σY ρ]
    simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, Fin.sum_univ_two]
    field_simp [hσX.ne', hσY.ne', h1ρ.ne']
    ring
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 (bivNormalCov σX σY ρ)) z,
    h2pi, hdet_rpow, hquad, bivNormalPDF_def]
  congr 1
  · field_simp [Real.pi_ne_zero, hσX.ne', hσY.ne', (Real.sqrt_pos.mpr h1ρ).ne']
  · congr 1; field_simp [h1ρ.ne']

/-- General-variance local dependence formula for a centered bivariate normal pair $(X, Y)$ with
standard deviations `σX`, `σY` and correlation `ρ`:
$$H_{\mathcal{N}}(x, y) = \frac{\sigma_X \sigma_Y \rho + \rho^2 x y}
  {\sqrt{\sigma_X^2 + \rho^2 (\sigma_X^2 / \sigma_Y^2) y^2}
   \sqrt{\sigma_Y^2 + \rho^2 (\sigma_Y^2 / \sigma_X^2) x^2}}.$$ -/
def bivNormalLocalDep (σX σY ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (σX * σY * ρ + ρ ^ 2 * p.1 * p.2) /
    (√(σX ^ 2 + ρ ^ 2 * (σX ^ 2 / σY ^ 2) * p.2 ^ 2) *
      √(σY ^ 2 + ρ ^ 2 * (σY ^ 2 / σX ^ 2) * p.1 ^ 2))

/-- Definitional unfolding of `bivNormalLocalDep`. -/
theorem bivNormalLocalDep_def (σX σY ρ : ℝ) (p : ℝ × ℝ) :
    bivNormalLocalDep σX σY ρ p =
      (σX * σY * ρ + ρ ^ 2 * p.1 * p.2) /
        (√(σX ^ 2 + ρ ^ 2 * (σX ^ 2 / σY ^ 2) * p.2 ^ 2) *
          √(σY ^ 2 + ρ ^ 2 * (σY ^ 2 / σX ^ 2) * p.1 ^ 2)) := by
  rfl

/-- **Unit-variance bivariate normal formula** (`σX = 1`, `σY = 1`):
$$H_{\mathcal{N}}(x, y) = \frac{\rho + \rho^2 x y}{\sqrt{1 + \rho^2 y^2}\sqrt{1 + \rho^2 x^2}}.$$ -/
@[simp, grind =]
theorem bivNormalLocalDep_one_one (ρ x y : ℝ) :
    bivNormalLocalDep 1 1 ρ (x, y) =
      (ρ + ρ ^ 2 * x * y) / (√(1 + ρ ^ 2 * y ^ 2) * √(1 + ρ ^ 2 * x ^ 2)) := by
  simp [bivNormalLocalDep]

/-- Equivalence between `bivNormalLocalDep σX σY ρ (x, y)` and the standardized surface
`bivLocalDepAux ρ (-ρ * (y / σY)) (-ρ * (x / σX))` for `0 < σX` and `0 < σY`. -/
theorem bivNormalLocalDep_eq_bivLocalDepAux {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (x y : ℝ) :
    bivNormalLocalDep σX σY ρ (x, y) =
      bivLocalDepAux ρ (-ρ * (y / σY)) (-ρ * (x / σX)) := by
  have h1 : √(σX ^ 2 + ρ ^ 2 * (σX ^ 2 / σY ^ 2) * y ^ 2) =
      σX * √(1 + (-ρ * (y / σY)) ^ 2) := by
    have hfac : σX ^ 2 + ρ ^ 2 * (σX ^ 2 / σY ^ 2) * y ^ 2 =
        σX ^ 2 * (1 + (-ρ * (y / σY)) ^ 2) := by field_simp [hσY.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg σX), Real.sqrt_sq hσX.le]
  have h2 : √(σY ^ 2 + ρ ^ 2 * (σY ^ 2 / σX ^ 2) * x ^ 2) =
      σY * √(1 + (-ρ * (x / σX)) ^ 2) := by
    have hfac : σY ^ 2 + ρ ^ 2 * (σY ^ 2 / σX ^ 2) * x ^ 2 =
        σY ^ 2 * (1 + (-ρ * (x / σX)) ^ 2) := by field_simp [hσX.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg σY), Real.sqrt_sq hσY.le]
  rw [bivNormalLocalDep, h1, h2, bivLocalDepAux]
  have hd1 : 0 < √(1 + (-ρ * (y / σY)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd2 : 0 < √(1 + (-ρ * (x / σX)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hσX.ne', hσY.ne', hd1.ne', hd2.ne']

/-- Unit-variance standardized-surface identity
$H_{\mathcal{N}}(x, y) = h(\rho; x \rho, y \rho)$ for all `ρ x y : ℝ`. -/
theorem bivNormalLocalDep_one_one_eq_bivLocalDepAux (ρ x y : ℝ) :
    bivNormalLocalDep 1 1 ρ (x, y) = bivLocalDepAux ρ (x * ρ) (y * ρ) := by
  rw [bivNormalLocalDep_one_one, bivLocalDepAux]
  have hx : (x * ρ) ^ 2 = ρ ^ 2 * x ^ 2 := by ring
  have hy : (y * ρ) ^ 2 = ρ ^ 2 * y ^ 2 := by ring
  rw [hx, hy, mul_comm (√(1 + ρ ^ 2 * y ^ 2))]
  congr 1
  ring

/-- Measurability of `bivCoordX`. -/
@[fun_prop]
theorem measurable_bivCoordX : Measurable bivCoordX := by
  rw [bivCoordX_def]
  fun_prop

/-- Measurability of `bivCoordY`. -/
@[fun_prop]
theorem measurable_bivCoordY : Measurable bivCoordY := by
  rw [bivCoordY_def]
  fun_prop

/-- Square-integrability of `bivCoordX` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem memLp_two_bivCoordX_bivNormal (σX σY ρ : ℝ) :
    MemLp bivCoordX 2 (multivariateGaussian 0 (bivNormalCov σX σY ρ)) := by
  rw [bivCoordX_def]
  exact ((IsGaussian.hasGaussianLaw_id
    (μ := multivariateGaussian 0 (bivNormalCov σX σY ρ))).map_fun
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).memLp (by simp)

/-- Square-integrability of `bivCoordY` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem memLp_two_bivCoordY_bivNormal (σX σY ρ : ℝ) :
    MemLp bivCoordY 2 (multivariateGaussian 0 (bivNormalCov σX σY ρ)) := by
  rw [bivCoordY_def]
  exact ((IsGaussian.hasGaussianLaw_id
    (μ := multivariateGaussian 0 (bivNormalCov σX σY ρ))).map_fun
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).memLp (by simp)

/-- Zero mean of `bivCoordX` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem integral_bivCoordX_bivNormal (σX σY ρ : ℝ) :
    ∫ z, bivCoordX z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ) = 0 := by
  calc
    ∫ z, bivCoordX z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ)
      = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (∫ z, z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm IsGaussian.integrable_id
    _ = 0 := by rw [integral_id_multivariateGaussian]; simp

/-- Zero mean of `bivCoordY` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem integral_bivCoordY_bivNormal (σX σY ρ : ℝ) :
    ∫ z, bivCoordY z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ) = 0 := by
  calc
    ∫ z, bivCoordY z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ)
      = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          (∫ z, z ∂multivariateGaussian 0 (bivNormalCov σX σY ρ)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm IsGaussian.integrable_id
    _ = 0 := by rw [integral_id_multivariateGaussian]; simp

/-- Variance of `bivCoordX` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)` when `|ρ| ≤ 1`. -/
theorem variance_bivCoordX_bivNormal {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Var[bivCoordX; multivariateGaussian 0 (bivNormalCov σX σY ρ)] = σX ^ 2 := by
  rw [bivCoordX_def, ProbabilityTheory.variance_eval_multivariateGaussian
    (posSemidef_bivNormalCov hρ) 0]
  simp [bivNormalCov]

/-- Variance of `bivCoordY` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)` when `|ρ| ≤ 1`. -/
theorem variance_bivCoordY_bivNormal {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Var[bivCoordY; multivariateGaussian 0 (bivNormalCov σX σY ρ)] = σY ^ 2 := by
  rw [bivCoordY_def, ProbabilityTheory.variance_eval_multivariateGaussian
    (posSemidef_bivNormalCov hρ) 1]
  simp [bivNormalCov]

/-- Covariance of `(bivCoordX, bivCoordY)` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`
when `|ρ| ≤ 1`. -/
theorem covariance_bivCoord_bivNormal {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    cov[bivCoordX, bivCoordY; multivariateGaussian 0 (bivNormalCov σX σY ρ)] = σX * σY * ρ := by
  rw [bivCoordX_def, bivCoordY_def, ProbabilityTheory.covariance_eval_multivariateGaussian
    (posSemidef_bivNormalCov hρ) 0 1]
  simp [bivNormalCov]

/-- Pearson correlation of `(bivCoordX, bivCoordY)` under
`multivariateGaussian 0 (bivNormalCov σX σY ρ)` when `0 < σX`, `0 < σY`, and `|ρ| ≤ 1`. -/
theorem pearsonCorr_bivCoord_bivNormal {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    ProbabilityTheory.pearsonCorr bivCoordX bivCoordY
        (multivariateGaussian 0 (bivNormalCov σX σY ρ)) = ρ := by
  rw [ProbabilityTheory.pearsonCorr_def, covariance_bivCoord_bivNormal hρ,
    variance_bivCoordX_bivNormal hρ, variance_bivCoordY_bivNormal hρ,
    Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
  field_simp [hσX.ne', hσY.ne']

/-- Marginal law of `bivCoordX` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem map_bivCoordX_bivNormal {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (bivNormalCov σX σY ρ)).map bivCoordX =
      gaussianReal 0 (σX ^ 2).toNNReal := by
  rw [bivCoordX_def]
  simpa [bivNormalCov] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) (posSemidef_bivNormalCov hρ)
      (i := (0 : Fin 2))).map_eq

/-- Marginal law of `bivCoordY` under `multivariateGaussian 0 (bivNormalCov σX σY ρ)`. -/
theorem map_bivCoordY_bivNormal {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (bivNormalCov σX σY ρ)).map bivCoordY =
      gaussianReal 0 (σY ^ 2).toNNReal := by
  rw [bivCoordY_def]
  simpa [bivNormalCov] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) (posSemidef_bivNormalCov hρ)
      (i := (1 : Fin 2))).map_eq

private lemma condExpAt_linear_of_gaussianResidual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} {a : ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hmeasV : Measurable V)
    (hmU : ∫ ω, U ω ∂P = 0) (hmV : ∫ ω, V ω ∂P = 0)
    (hind : (fun ω ↦ U ω - a * V ω) ⟂ᵢ[P] V) :
    condExpAt U V P =ᵐ[P.map V] fun v ↦ a * v := by
  let R : Ω → ℝ := fun ω ↦ U ω - a * V ω
  have hR_int : Integrable R P :=
    (hU.integrable one_le_two).sub ((hV.integrable one_le_two).const_mul a)
  have hmR : ∫ ω, R ω ∂P = 0 := by
    rw [integral_sub (hU.integrable one_le_two) ((hV.integrable one_le_two).const_mul a),
      integral_const_mul, hmU, hmV, mul_zero, sub_self]
  have hcondR : P[R | MeasurableSpace.comap V inferInstance] =ᵐ[P] 0 := by
    calc
      P[R | MeasurableSpace.comap V inferInstance]
        =ᵐ[P] fun ω ↦ condExpAt R V P (V ω) :=
          (condExpAt_comp_ae_eq_condExp hmeasV hR_int).symm
      _ =ᵐ[P] fun _ ↦ ∫ ω', R ω' ∂P :=
          QuasiMeasurePreserving.ae_eq_comp
            ⟨hmeasV.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
            (condExpAt_ae_eq_integral_of_indepFun hmeasV.aemeasurable hR_int hind)
      _ =ᵐ[P] 0 := by rw [hmR]; rfl
  have haV_meas : StronglyMeasurable[MeasurableSpace.comap V inferInstance]
      (fun ω ↦ a * V ω) :=
    ((measurable_id.const_mul a).stronglyMeasurable).comp_measurable
      (Measurable.of_comap_le le_rfl)
  have haV_cond : P[fun ω ↦ a * V ω | MeasurableSpace.comap V inferInstance] =
      fun ω ↦ a * V ω :=
    condExp_of_stronglyMeasurable hmeasV.comap_le haV_meas
      ((hV.integrable one_le_two).const_mul a)
  have hU_eq : U = R + fun ω ↦ a * V ω := by
    ext ω; change U ω = (U ω - a * V ω) + a * V ω; ring
  have hcondU : (fun ω ↦ condExpAt U V P (V ω)) =ᵐ[P] fun ω ↦ a * V ω := by
    calc
      (fun ω ↦ condExpAt U V P (V ω))
        =ᵐ[P] P[U | MeasurableSpace.comap V inferInstance] :=
          condExpAt_comp_ae_eq_condExp hmeasV (hU.integrable one_le_two)
      _ =ᵐ[P] P[R | MeasurableSpace.comap V inferInstance] +
            P[fun ω ↦ a * V ω | MeasurableSpace.comap V inferInstance] := by
          rw [hU_eq]; exact condExp_add hR_int ((hV.integrable one_le_two).const_mul a) _
      _ =ᵐ[P] fun ω ↦ a * V ω := by
          filter_upwards [hcondR] with ω hω
          simp [hω, haV_cond]
  have hset : MeasurableSet {v : ℝ | condExpAt U V P v = a * v} :=
    measurableSet_eq_fun (measurable_condExpAt U V P) (measurable_id.const_mul a)
  exact (ae_map_iff hmeasV.aemeasurable hset).mpr hcondU

private lemma condExpAt_proj_bivNormal_ae {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1) (i j : Fin 2)
    {σj : ℝ} (hσj : 0 < σj)
    (hmap : (multivariateGaussian 0 (bivNormalCov σX σY ρ)).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) = gaussianReal 0 (σj ^ 2).toNNReal)
    {a : ℝ} (hslope : (bivNormalCov σX σY ρ) i j - a * (bivNormalCov σX σY ρ) j j = 0) :
    condExpAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j)
        (multivariateGaussian 0 (bivNormalCov σX σY ρ)) =ᵐ[volume] fun v ↦ a * v := by
  let P := multivariateGaussian 0 (bivNormalCov σX σY ρ)
  have hPSD := posSemidef_bivNormalCov (σX := σX) (σY := σY) hρ
  have hmem (k : Fin 2) : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) 2 P :=
    ((IsGaussian.hasGaussianLaw_id (μ := P)).map_fun
      (EuclideanSpace.proj (𝕜 := ℝ) k)).memLp (by simp)
  have hmean (k : Fin 2) : ∫ z, z k ∂P = 0 := by
    calc
      ∫ z, z k ∂P = (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ z, z ∂P) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm IsGaussian.integrable_id
      _ = 0 := by rw [integral_id_multivariateGaussian]; simp
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i) - a • (EuclideanSpace.proj (𝕜 := ℝ) j)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hgauss : HasGaussianLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z i - a * z j, z j)) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hcov0 : ∀ u v : ℝ, cov[fun z ↦ ⟪u, z i - a * z j⟫, fun z ↦ ⟪v, z j⟫; P] = 0 := by
    intro u v
    have heq1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, z i - a * z j⟫) =
        fun z ↦ u * (z i - a * z j) := by ext z; simp [mul_comm]
    have heq2 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z j⟫) =
        fun z ↦ v * z j := by ext z; simp [mul_comm]
    rw [heq1, heq2, covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sub_left (hmem i) ((hmem j).const_mul a) (hmem j),
      covariance_const_mul_left,
      ProbabilityTheory.covariance_eval_multivariateGaussian hPSD i j,
      ProbabilityTheory.covariance_eval_multivariateGaussian hPSD j j,
      hslope, mul_zero, mul_zero]
  have hind : (fun z ↦ z i - a * z j) ⟂ᵢ[P] (fun z ↦ z j) :=
    hgauss.indepFun_of_covariance_inner hcov0
  have hae_map := condExpAt_linear_of_gaussianResidual (hmem i) (hmem j)
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable (hmean i) (hmean j) hind
  rw [hmap] at hae_map
  have hv_ne : (σj ^ 2).toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr (sq_pos_of_pos hσj)]
  exact (gaussianReal_absolutelyContinuous' 0 hv_ne).ae_eq hae_map

/-- **Linear Gaussian regression $\mathbb{E}[X \mid Y = y] = \rho (\sigma_X / \sigma_Y) y$**:
under `multivariateGaussian 0 (bivNormalCov σX σY ρ)` with `0 < σY` and `|ρ| ≤ 1`,
`condExpAt bivCoordX bivCoordY` equals `fun y ↦ ρ * (σX / σY) * y` almost everywhere with respect
to Lebesgue measure (`volume`). -/
theorem condExpAt_bivCoordX_bivNormal_ae {σX σY ρ : ℝ} (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    condExpAt bivCoordX bivCoordY (multivariateGaussian 0 (bivNormalCov σX σY ρ)) =ᵐ[volume]
      fun y ↦ ρ * (σX / σY) * y := by
  rw [bivCoordX_def, bivCoordY_def]
  refine condExpAt_proj_bivNormal_ae hρ 0 1 hσY (bivCoordY_def ▸ map_bivCoordY_bivNormal hρ) ?_
  simp only [bivNormalCov, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hσY.ne']
  ring

/-- **Linear Gaussian regression $\mathbb{E}[Y \mid X = x] = \rho (\sigma_Y / \sigma_X) x$**:
under `multivariateGaussian 0 (bivNormalCov σX σY ρ)` with `0 < σX` and `|ρ| ≤ 1`,
`condExpAt bivCoordY bivCoordX` equals `fun x ↦ ρ * (σY / σX) * x` almost everywhere with respect
to Lebesgue measure (`volume`). -/
theorem condExpAt_bivCoordY_bivNormal_ae {σX σY ρ : ℝ} (hσX : 0 < σX) (hρ : |ρ| ≤ 1) :
    condExpAt bivCoordY bivCoordX (multivariateGaussian 0 (bivNormalCov σX σY ρ)) =ᵐ[volume]
      fun x ↦ ρ * (σY / σX) * x := by
  rw [bivCoordY_def, bivCoordX_def]
  refine condExpAt_proj_bivNormal_ae hρ 1 0 hσX (bivCoordX_def ▸ map_bivCoordX_bivNormal hρ) ?_
  simp only [bivNormalCov, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hσX.ne']
  ring

/-- **Centered bivariate normal local dependence for general variances**: for `0 < σX`, `0 < σY`,
and `|ρ| ≤ 1`, the Bairamov–Kotz local dependence function of `(bivCoordX, bivCoordY)` under
`multivariateGaussian 0 (bivNormalCov σX σY ρ)` agrees almost everywhere on `ℝ × ℝ` with
`bivNormalLocalDep σX σY ρ`. -/
theorem bivLocalDep_bivNormal_ae_eq {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    bivLocalDep bivCoordX bivCoordY (multivariateGaussian 0 (bivNormalCov σX σY ρ)) =ᵐ[volume]
      bivNormalLocalDep σX σY ρ := by
  let P := multivariateGaussian 0 (bivNormalCov σX σY ρ)
  have hVX : Var[bivCoordX; P] ≠ 0 := by
    rw [variance_bivCoordX_bivNormal hρ]; exact (sq_pos_of_pos hσX).ne'
  have hVY : Var[bivCoordY; P] ≠ 0 := by
    rw [variance_bivCoordY_bivNormal hρ]; exact (sq_pos_of_pos hσY).ne'
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hp1 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      condExpAt bivCoordY bivCoordX P p.1 = ρ * (σY / σX) * p.1 :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
      (condExpAt_bivCoordY_bivNormal_ae hσX hρ)
  have hp2 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      condExpAt bivCoordX bivCoordY P p.2 = ρ * (σX / σY) * p.2 :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
      (condExpAt_bivCoordX_bivNormal_ae hσY hρ)
  filter_upwards [hp1, hp2] with ⟨x, y⟩ hx hy
  rw [bivLocalDep_eq_bivLocalDepAux (memLp_two_bivCoordX_bivNormal σX σY ρ)
      (memLp_two_bivCoordY_bivNormal σX σY ρ) hVX hVY x y,
    pearsonCorr_bivCoord_bivNormal hσX hσY hρ,
    bivNormalLocalDep_eq_bivLocalDepAux hσX hσY x y]
  congr 1
  · rw [bivStdResidX, bivResidX, integral_bivCoordX_bivNormal, variance_bivCoordX_bivNormal hρ,
      Real.sqrt_sq hσX.le, hy]
    field_simp [hσX.ne', hσY.ne']; ring
  · rw [bivStdResidY, bivResidY, integral_bivCoordY_bivNormal, variance_bivCoordY_bivNormal hρ,
      Real.sqrt_sq hσY.le, hx]
    field_simp [hσX.ne', hσY.ne']; ring

/-- **Unit-variance centered bivariate normal local dependence**: for `σX = 1`, `σY = 1`, and
`|ρ| ≤ 1`,
$$H(x, y) = \frac{\rho + \rho^2 x y}{\sqrt{1 + \rho^2 y^2}\sqrt{1 + \rho^2 x^2}}$$
almost everywhere on `ℝ × ℝ`. -/
theorem bivLocalDep_bivNormal_unit_ae_eq {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivLocalDep bivCoordX bivCoordY (multivariateGaussian 0 (bivNormalCov 1 1 ρ)) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        (ρ + ρ ^ 2 * p.1 * p.2) / (√(1 + ρ ^ 2 * p.2 ^ 2) * √(1 + ρ ^ 2 * p.1 ^ 2)) := by
  filter_upwards [bivLocalDep_bivNormal_ae_eq zero_lt_one zero_lt_one hρ] with ⟨x, y⟩ hxy
  rw [hxy, bivNormalLocalDep_one_one]

/-- **Constant-residual witness at `ρ = 0` (`|ρ| < 1`)**: when `ρ = 0`, `bivNormalLocalDep σX σY 0`
is identically `0` on `ℝ × ℝ`, so `(0, 0)` is simultaneously a local maximum and a local minimum
rather than a strict saddle point, illustrating the necessity of strict monotonicity of the
standardized residuals. -/
theorem isLocalMax_and_isLocalMin_bivNormalLocalDep_zero (σX σY : ℝ) :
    (∀ p : ℝ × ℝ, bivNormalLocalDep σX σY 0 p = 0) ∧
      IsLocalMax (bivNormalLocalDep σX σY 0) (0, 0) ∧
      IsLocalMin (bivNormalLocalDep σX σY 0) (0, 0) := by
  have h0 : ∀ p : ℝ × ℝ, bivNormalLocalDep σX σY 0 p = 0 := fun p ↦ by simp [bivNormalLocalDep]
  have hfun : bivNormalLocalDep σX σY 0 = fun _ ↦ 0 := funext h0
  refine ⟨h0, ?_, ?_⟩ <;> rw [hfun]
  · exact isLocalMax_const
  · exact isLocalMin_const

/-- Under the standard isotropic bivariate normal law `multivariateGaussian 0 (bivNormalCov 1 1 0)`,
`|pearsonCorr bivCoordX bivCoordY| = 0 < 1` and `bivLocalDep bivCoordX bivCoordY` vanishes almost
everywhere with respect to Lebesgue measure on `ℝ × ℝ`. -/
theorem bivLocalDep_bivNormal_zero_corr_ae_eq :
    |ProbabilityTheory.pearsonCorr bivCoordX bivCoordY
        (multivariateGaussian 0 (bivNormalCov 1 1 0))| < 1 ∧
      bivLocalDep bivCoordX bivCoordY (multivariateGaussian 0 (bivNormalCov 1 1 0)) =ᵐ[volume]
        0 := by
  have hcorr : ProbabilityTheory.pearsonCorr bivCoordX bivCoordY
      (multivariateGaussian 0 (bivNormalCov 1 1 0)) = 0 :=
    pearsonCorr_bivCoord_bivNormal zero_lt_one zero_lt_one (by norm_num)
  refine ⟨by simp [hcorr], ?_⟩
  filter_upwards [bivLocalDep_bivNormal_ae_eq (ρ := 0) zero_lt_one zero_lt_one (by norm_num)]
    with p hp
  rw [hp, (isLocalMax_and_isLocalMin_bivNormalLocalDep_zero 1 1).1 p]
  rfl

/-- **Pointwise counterexample to the unscaled bivariate normal numerator at `(0, 0)`**: for
`σX = 2`, `σY = 1`, and `ρ = 1 / 2`, the general-variance bivariate normal local dependence value
at `(0, 0)` is `bivNormalLocalDep 2 1 (1 / 2) (0, 0) = 1 / 2`, whereas replacing `σX * σY * ρ` by
`ρ` in the numerator gives `1 / 4 ≠ 1 / 2`. -/
theorem bivNormalLocalDep_counterexample_at_origin :
    bivNormalLocalDep 2 1 (1 / 2) (0, 0) = 1 / 2 ∧
      ((1 / 2 : ℝ) + (1 / 2) ^ 2 * 0 * 0) /
          (√(2 ^ 2 + (1 / 2) ^ 2 * (2 ^ 2 / 1 ^ 2) * 0 ^ 2) *
            √(1 ^ 2 + (1 / 2) ^ 2 * (1 ^ 2 / 2 ^ 2) * 0 ^ 2)) ≠
        bivNormalLocalDep 2 1 (1 / 2) (0, 0) := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : bivNormalLocalDep 2 1 (1 / 2) (0, 0) = 1 / 2 := by
    rw [bivNormalLocalDep]
    norm_num [hsqrt4]
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num [hsqrt4]

/-- **Measure-theoretic counterexample to the unscaled bivariate normal numerator**: on the
nondegenerate centered bivariate normal law `multivariateGaussian 0 (bivNormalCov 2 1 (1 / 2))`
(`σX = 2 > 0`, `σY = 1 > 0`, `|ρ| = 1 / 2 < 1`), `bivLocalDep bivCoordX bivCoordY` is *not* almost
everywhere equal on `ℝ × ℝ` to the expression with unscaled leading term `ρ` in the numerator. -/
theorem not_bivLocalDep_bivNormal_ae_eq_unscaled :
    ¬(bivLocalDep bivCoordX bivCoordY (multivariateGaussian 0 (bivNormalCov 2 1 (1 / 2))) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        ((1 / 2 : ℝ) + (1 / 2) ^ 2 * p.1 * p.2) /
          (√(2 ^ 2 + (1 / 2) ^ 2 * (2 ^ 2 / 1 ^ 2) * p.2 ^ 2) *
            √(1 ^ 2 + (1 / 2) ^ 2 * (1 ^ 2 / 2 ^ 2) * p.1 ^ 2))) := by
  intro hbad
  have htrue := bivLocalDep_bivNormal_ae_eq (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
  have heq_ae : bivNormalLocalDep 2 1 (1 / 2) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        ((1 / 2 : ℝ) + (1 / 2) ^ 2 * p.1 * p.2) /
          (√(2 ^ 2 + (1 / 2) ^ 2 * (2 ^ 2 / 1 ^ 2) * p.2 ^ 2) *
            √(1 ^ 2 + (1 / 2) ^ 2 * (1 ^ 2 / 2 ^ 2) * p.1 ^ 2)) :=
    htrue.symm.trans hbad
  have hcont1 : Continuous (bivNormalLocalDep 2 1 (1 / 2)) := by
    unfold bivNormalLocalDep
    refine Continuous.div ?_ ?_ (fun p ↦ by positivity) <;> fun_prop
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦
      ((1 / 2 : ℝ) + (1 / 2) ^ 2 * p.1 * p.2) /
        (√(2 ^ 2 + (1 / 2) ^ 2 * (2 ^ 2 / 1 ^ 2) * p.2 ^ 2) *
          √(1 ^ 2 + (1 / 2) ^ 2 * (1 ^ 2 / 2 ^ 2) * p.1 ^ 2))) := by
    refine Continuous.div ?_ ?_ (fun p ↦ by positivity) <;> fun_prop
  have hfun := (Continuous.ae_eq_iff_eq volume hcont1 hcont2).mp heq_ae
  exact bivNormalLocalDep_counterexample_at_origin.2 (congr_fun hfun (0, 0)).symm

end BivariateNormalExample

end Papers.arxiv_2411_05512
