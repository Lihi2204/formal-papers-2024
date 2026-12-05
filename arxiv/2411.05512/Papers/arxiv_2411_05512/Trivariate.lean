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
public import Papers.arxiv_2411_05512.Gaussian
public import Papers.arxiv_2411_05512.Predictor

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The Three-Variate Local Dependence Function

This module formalizes under standard Lean axioms the three-variate total local dependence
function, its moment and standardized representations, its structural properties, sharp repaired
magnitude bounds, trivariate normal formulas, and numerical table benchmarks from Bayramoglu and
Ersin, *The multivariate local dependence function* (`arXiv:2411.05512v1`), building on
`Papers.«arxiv-2411.05512».Predictor` and `Papers.«arxiv-2411.05512».Gaussian`:

1. **Conditioning, Residuals, and Moment Expansion**: Bivariate-conditioning residuals
   `trivResidX`, `trivResidY`, `trivResidZ`, mean-square best-predictor optimality
   `integral_sub_condExpAt_biv_sq_le` for bivariate conditioning `(Y, Z)`, standardized residuals
   `trivStdResidX`, `trivStdResidY`, `trivStdResidZ`, third-moment numerator `trivLocalDepNum`,
   denominator product `trivLocalDepDenomSq`, moment-ratio local dependence `trivLocalDep`,
   standardized third central moment `trivCorr`, exact third-moment expansion `trivLocalDepNum_eq`,
   and equivalence with `trivLocalDep_eq_stdResid_div` and rational surface `trivLocalDepAux`
   (`trivLocalDep_eq_trivLocalDepAux`, `trivLocalDepAux_eq_trivLocalDep_of_rightInv`), together with
   correlation-equivariant symmetry and the characterization `ρXY = ρYZ ∧ ρYZ = ρXZ` of pure
   `(t, s, w)` symmetry.
2. **Properties, Repaired Bounds, and Parity Witness**: Joint-independence product-copula CDF
   factorization and marginal/joint-law almost-everywhere vanishing of `trivLocalDep`; sharp
   repaired standardized Cauchy–Schwarz and $L^3$ Hölder bounds replacing the unguarded unit bound,
   backed by Lebesgue-almost-everywhere and Gaussian-almost-everywhere counterexamples on
   `paperCovMatrix2`; the pairwise-independence reduction together with a Rademacher parity witness
   on `Bool × Bool` that is pairwise independent with `trivCorr = 1` and not jointly independent;
   and evaluation `trivLocalDep = trivCorr` at zero-residual points.
3. **Trivariate Gaussian Specialization and Table Benchmarks**: Explicit closed-form surface
   `trivGaussianLocalDep`, Lebesgue-almost-everywhere agreement
   `trivLocalDep_multivariateGaussian_ae_eq` for any mean `μ` and positive-definite covariance `S`,
   vanishing at the origin and oddness for centered Gaussians, and verified rational enclosures on
   `paperCovMatrix1` at `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)`, `(0, 1, 1)`, and `(0, -1, -20)`.

## Main declarations

* `Papers.«arxiv-2411.05512».trivResidX`, `Papers.«arxiv-2411.05512».trivResidY`,
  `Papers.«arxiv-2411.05512».trivResidZ`, `Papers.«arxiv-2411.05512».trivStdResidX`,
  `Papers.«arxiv-2411.05512».trivStdResidY`, `Papers.«arxiv-2411.05512».trivStdResidZ`:
  bivariate-conditioning unstandardized and standardized residuals.
* `Papers.«arxiv-2411.05512».integral_sub_condExpAt_biv_sq_le`: bivariate-conditioning mean-square
  best-predictor optimality $\mathbb{E}[(X - \mathbb{E}[X \mid Y, Z])^2] \le
  \mathbb{E}[(X - a(Y, Z))^2]$.
* `Papers.«arxiv-2411.05512».trivLocalDepNum`, `Papers.«arxiv-2411.05512».trivLocalDepDenomSq`,
  `Papers.«arxiv-2411.05512».trivLocalDep`, `Papers.«arxiv-2411.05512».trivCorr`,
  `Papers.«arxiv-2411.05512».trivLocalDepAux`: moment-ratio and standardized-surface definitions.
* `Papers.«arxiv-2411.05512».trivLocalDepNum_eq`,
  `Papers.«arxiv-2411.05512».trivLocalDep_eq_stdResid_div`,
  `Papers.«arxiv-2411.05512».trivLocalDep_eq_trivLocalDepAux`,
  `Papers.«arxiv-2411.05512».trivLocalDepAux_eq_trivLocalDep_of_rightInv`,
  `Papers.«arxiv-2411.05512».trivLocalDepAux_symm_iff`: moment expansion, standardized ratio
  equivalence, generalized-inverse recovery, and pure-variable symmetry characterization.
* `Papers.«arxiv-2411.05512».probReal_le_and_le_and_le_of_iIndepFun`,
  `Papers.«arxiv-2411.05512».trivLocalDep_ae_eq_zero_of_iIndepFun`,
  `Papers.«arxiv-2411.05512».trivLocalDep_ae_eq_zero_joint_of_iIndepFun`,
  `Papers.«arxiv-2411.05512».abs_trivLocalDep_le_sqrt`,
  `Papers.«arxiv-2411.05512».abs_trivLocalDepNum_le_rpow_mul`,
  `Papers.«arxiv-2411.05512».trivLocalDep_eq_of_pairwise_indepFun`,
  `Papers.«arxiv-2411.05512».trivLocalDep_eq_trivCorr_of_condExpAt_eq_integral`: joint-independence
  vanishing, repaired magnitude bounds, pairwise-independence formula, and zero-residual evaluation.
* `Papers.«arxiv-2411.05512».rademacherParityX`, `Papers.«arxiv-2411.05512».rademacherParityY`,
  `Papers.«arxiv-2411.05512».rademacherParityZ`: pairwise-independent Rademacher parity witness on
  `Bool × Bool` with `trivCorr = 1` and non-joint independence.
* `Papers.«arxiv-2411.05512».trivGaussianLocalDep`,
  `Papers.«arxiv-2411.05512».trivLocalDep_multivariateGaussian_ae_eq`,
  `Papers.«arxiv-2411.05512».one_lt_trivGaussianLocalDep_paperCovMatrix2_neg_two_zero_neg_three`,
  `Papers.«arxiv-2411.05512».not_ae_volume_abs_trivLocalDep_paperCovMatrix2_le_one`,
  `Papers.«arxiv-2411.05512».not_ae_gaussian_abs_trivLocalDep_paperCovMatrix2_le_one`: closed-form
  trivariate Gaussian local dependence and counterexamples to the unit bound on `paperCovMatrix2`.

## Source correspondence

* Section 3 (`The_multivariate_local_dependence_function.tex`, lines 292–335, `\label{0}`,
  `\label{01}`, `\label{02}`, `\label{1}`) of `arXiv:2411.05512v1`: `trivResidX`, `trivResidY`,
  `trivResidZ`, `integral_sub_condExpAt_biv_sq_le`, `trivStdResidX`, `trivStdResidY`,
  `trivStdResidZ`, `trivLocalDepNum`, `trivLocalDepDenomSq`, `trivLocalDep`.
* Section 3 (lines 336–444, `\label{2}`, `\label{3}`, `\label{1.01}`, `\label{1.1}`–`\label{1.4}`)
  of `arXiv:2411.05512v1`: `trivCorr`, `trivLocalDepNum_eq`, `integral_sub_condExpAt_trivX_sq`,
  `integral_sub_condExpAt_trivY_sq`, `integral_sub_condExpAt_trivZ_sq`,
  `trivLocalDep_eq_stdResid_div`, `trivLocalDepAux`, `trivLocalDep_eq_trivLocalDepAux`,
  `trivLocalDepAux_eq_trivLocalDep_of_rightInv`, `trivLocalDepAux_symm_iff`,
  `trivLocalDepAux_paperCovMatrix1_not_symm`.
* Section 3 (lines 447–469, `\label{c1}`) of `arXiv:2411.05512v1`:
  `probReal_le_and_le_and_le_of_iIndepFun`, `trivLocalDep_ae_eq_zero_of_iIndepFun`,
  `trivLocalDep_ae_eq_zero_joint_of_iIndepFun`, `abs_trivLocalDepAux_le_sqrt`,
  `abs_trivLocalDep_le_sqrt`, `abs_trivLocalDepNum_le_rpow_mul`,
  `trivLocalDep_eq_of_pairwise_indepFun`, `trivLocalDep_eq_trivCorr_of_condExpAt_eq_integral`.
* Section 3 and Section 3.1 (lines 519–968, `\label{nn1}`, `\label{nn2}`, `\label{tab:table1}`,
  `\label{tab:table4}`) of `arXiv:2411.05512v1`: `trivGaussianLocalDep`,
  `trivLocalDep_multivariateGaussian_ae_eq`, `trivGaussianLocalDep_zero_origin`,
  `trivGaussianLocalDep_zero_neg`, `trivGaussianLocalDep_paperCovMatrix1_zero`,
  `trivGaussianLocalDep_paperCovMatrix1_001_mem_Ioo`,
  `trivGaussianLocalDep_paperCovMatrix1_010_mem_Ioo`,
  `trivGaussianLocalDep_paperCovMatrix1_011_mem_Ioo`,
  `trivGaussianLocalDep_paperCovMatrix1_0_neg1_neg20`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology
open scoped RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2411_05512

/-! ### 1. Conditioning, Residuals, Moment Expansion, and Auxiliary Surface -/

section TrivariateDefinition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unstandardized bivariate-conditioning residual
$\xi_X(y, z) = \mathbb{E}[X] - \mathbb{E}[X \mid Y = y, Z = z]$. -/
def trivResidX (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (yz : ℝ × ℝ) : ℝ :=
  (∫ ω, X ω ∂P) - condExpAt X (fun ω ↦ (Y ω, Z ω)) P yz

/-- Definitional unfolding of `trivResidX`. -/
theorem trivResidX_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (yz : ℝ × ℝ) :
    trivResidX X Y Z P yz = (∫ ω, X ω ∂P) - condExpAt X (fun ω ↦ (Y ω, Z ω)) P yz := by rfl

/-- Unstandardized bivariate-conditioning residual
$\xi_Y(x, z) = \mathbb{E}[Y] - \mathbb{E}[Y \mid X = x, Z = z]$. -/
def trivResidY (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xz : ℝ × ℝ) : ℝ :=
  (∫ ω, Y ω ∂P) - condExpAt Y (fun ω ↦ (X ω, Z ω)) P xz

/-- Definitional unfolding of `trivResidY`. -/
theorem trivResidY_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xz : ℝ × ℝ) :
    trivResidY X Y Z P xz = (∫ ω, Y ω ∂P) - condExpAt Y (fun ω ↦ (X ω, Z ω)) P xz := by rfl

/-- Unstandardized bivariate-conditioning residual
$\xi_Z(x, y) = \mathbb{E}[Z] - \mathbb{E}[Z \mid X = x, Y = y]$. -/
def trivResidZ (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xy : ℝ × ℝ) : ℝ :=
  (∫ ω, Z ω ∂P) - condExpAt Z (fun ω ↦ (X ω, Y ω)) P xy

/-- Definitional unfolding of `trivResidZ`. -/
theorem trivResidZ_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xy : ℝ × ℝ) :
    trivResidZ X Y Z P xy = (∫ ω, Z ω ∂P) - condExpAt Z (fun ω ↦ (X ω, Y ω)) P xy := by rfl

/-- Measurability of `trivResidX`. -/
@[fun_prop]
theorem measurable_trivResidX (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivResidX X Y Z P) :=
  measurable_const.sub (measurable_condExpAt X (fun ω ↦ (Y ω, Z ω)) P)

/-- Measurability of `trivResidY`. -/
@[fun_prop]
theorem measurable_trivResidY (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivResidY X Y Z P) :=
  measurable_const.sub (measurable_condExpAt Y (fun ω ↦ (X ω, Z ω)) P)

/-- Measurability of `trivResidZ`. -/
@[fun_prop]
theorem measurable_trivResidZ (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivResidZ X Y Z P) :=
  measurable_const.sub (measurable_condExpAt Z (fun ω ↦ (X ω, Y ω)) P)

/-- **Bivariate-conditioning mean-square best-predictor optimality**: among all measurable bivariate
predictors `a : ℝ × ℝ → ℝ` with `ω ↦ a (Y ω, Z ω)` in $L^2(P)$, the conditional expectation
predictor `condExpAt X (fun ω ↦ (Y ω, Z ω)) P` minimizes the mean-square error
$\mathbb{E}[(X - a(Y, Z))^2]$. -/
theorem integral_sub_condExpAt_biv_sq_le {X Y Z : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : Measurable Y) (hZ : Measurable Z) (hX : MemLp X 2 P)
    {a : ℝ × ℝ → ℝ} (ha : Measurable a) (haYZ : MemLp (fun ω ↦ a (Y ω, Z ω)) 2 P) :
    ∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (Y ω, Z ω)) ^ 2 ∂P ≤
      ∫ ω, (X ω - a (Y ω, Z ω)) ^ 2 ∂P :=
  integral_sub_condExpAt_sq_le (hY.prodMk hZ) hX ha haYZ

/-- Standardized bivariate-conditioning residual
$\varphi_X(y, z) = \xi_X(y, z) / \sqrt{\mathrm{Var}(X)}$. -/
def trivStdResidX (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (yz : ℝ × ℝ) : ℝ :=
  trivResidX X Y Z P yz / √Var[X; P]

/-- Definitional unfolding of `trivStdResidX`. -/
theorem trivStdResidX_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (yz : ℝ × ℝ) :
    trivStdResidX X Y Z P yz = trivResidX X Y Z P yz / √Var[X; P] := by rfl

/-- Standardized bivariate-conditioning residual
$\varphi_Y(x, z) = \xi_Y(x, z) / \sqrt{\mathrm{Var}(Y)}$. -/
def trivStdResidY (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xz : ℝ × ℝ) : ℝ :=
  trivResidY X Y Z P xz / √Var[Y; P]

/-- Definitional unfolding of `trivStdResidY`. -/
theorem trivStdResidY_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xz : ℝ × ℝ) :
    trivStdResidY X Y Z P xz = trivResidY X Y Z P xz / √Var[Y; P] := by rfl

/-- Standardized bivariate-conditioning residual
$\varphi_Z(x, y) = \xi_Z(x, y) / \sqrt{\mathrm{Var}(Z)}$. -/
def trivStdResidZ (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xy : ℝ × ℝ) : ℝ :=
  trivResidZ X Y Z P xy / √Var[Z; P]

/-- Definitional unfolding of `trivStdResidZ`. -/
theorem trivStdResidZ_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (xy : ℝ × ℝ) :
    trivStdResidZ X Y Z P xy = trivResidZ X Y Z P xy / √Var[Z; P] := by rfl

/-- Measurability of `trivStdResidX`. -/
@[fun_prop]
theorem measurable_trivStdResidX (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivStdResidX X Y Z P) :=
  (measurable_trivResidX X Y Z P).div_const _

/-- Measurability of `trivStdResidY`. -/
@[fun_prop]
theorem measurable_trivStdResidY (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivStdResidY X Y Z P) :=
  (measurable_trivResidY X Y Z P).div_const _

/-- Measurability of `trivStdResidZ`. -/
@[fun_prop]
theorem measurable_trivStdResidZ (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (trivStdResidZ X Y Z P) :=
  (measurable_trivResidZ X Y Z P).div_const _

/-- Numerator $B(x, y, z)$ of the three-variate local dependence function at `p = (x, y, z)`:
$$B(x, y, z) = \mathbb{E}\bigl[(X - \mathbb{E}[X \mid Y = y, Z = z])
  (Y - \mathbb{E}[Y \mid X = x, Z = z])(Z - \mathbb{E}[Z \mid X = x, Y = y])\bigr].$$ -/
def trivLocalDepNum (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ × ℝ × ℝ) : ℝ :=
  ∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (p.2.1, p.2.2)) *
    (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (p.1, p.2.2)) *
    (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (p.1, p.2.1)) ∂P

/-- Definitional unfolding of `trivLocalDepNum`. -/
theorem trivLocalDepNum_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ × ℝ × ℝ) :
    trivLocalDepNum X Y Z P p =
      ∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (p.2.1, p.2.2)) *
        (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (p.1, p.2.2)) *
        (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (p.1, p.2.1)) ∂P := by rfl

/-- Squared denominator $Q(x, y, z)$ of the three-variate local dependence function at
`p = (x, y, z)`:
$$Q(x, y, z) = \mathbb{E}[(X - \mathbb{E}[X \mid Y = y, Z = z])^2]
  \mathbb{E}[(Y - \mathbb{E}[Y \mid X = x, Z = z])^2]
  \mathbb{E}[(Z - \mathbb{E}[Z \mid X = x, Y = y])^2].$$ -/
def trivLocalDepDenomSq (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ × ℝ × ℝ) : ℝ :=
  (∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (p.2.1, p.2.2)) ^ 2 ∂P) *
    (∫ ω, (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (p.1, p.2.2)) ^ 2 ∂P) *
    (∫ ω, (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (p.1, p.2.1)) ^ 2 ∂P)

/-- Definitional unfolding of `trivLocalDepDenomSq`. -/
theorem trivLocalDepDenomSq_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ × ℝ × ℝ) :
    trivLocalDepDenomSq X Y Z P p =
      (∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (p.2.1, p.2.2)) ^ 2 ∂P) *
        (∫ ω, (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (p.1, p.2.2)) ^ 2 ∂P) *
        (∫ ω, (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (p.1, p.2.1)) ^ 2 ∂P) := by rfl

/-- **Three-variate total local dependence function**
$H(x, y, z) = B(x, y, z) / \sqrt{Q(x, y, z)}$ of real random variables `X`, `Y`, `Z` under a
finite measure `P` at `p = (x, y, z) : ℝ × ℝ × ℝ`. -/
def trivLocalDep (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ × ℝ × ℝ) : ℝ :=
  trivLocalDepNum X Y Z P p / √(trivLocalDepDenomSq X Y Z P p)

/-- Definitional unfolding of `trivLocalDep`. -/
theorem trivLocalDep_def (X Y Z : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ × ℝ × ℝ) :
    trivLocalDep X Y Z P p =
      trivLocalDepNum X Y Z P p / √(trivLocalDepDenomSq X Y Z P p) := by rfl

/-- Standardized third central mixed moment
$\rho_{X,Y,Z} = \frac{\mathbb{E}[(X - \mathbb{E}[X])(Y - \mathbb{E}[Y])(Z - \mathbb{E}[Z])]}
  {\sqrt{\mathrm{Var}(X)}\sqrt{\mathrm{Var}(Y)}\sqrt{\mathrm{Var}(Z)}}$. -/
def trivCorr (X Y Z : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) * (Z ω - ∫ ω', Z ω' ∂P) ∂P) /
    (√Var[X; P] * √Var[Y; P] * √Var[Z; P])

/-- Definitional unfolding of `trivCorr`. -/
theorem trivCorr_def (X Y Z : Ω → ℝ) (P : Measure Ω) :
    trivCorr X Y Z P =
      (∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) * (Z ω - ∫ ω', Z ω' ∂P) ∂P) /
        (√Var[X; P] * √Var[Y; P] * √Var[Z; P]) := by rfl

private lemma three_mul_le_add_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  linarith

private lemma integrable_abs_cube_of_memLp_three {U : Ω → ℝ} {P : Measure Ω}
    (hU : MemLp U 3 P) :
    Integrable (fun ω ↦ |U ω| ^ 3) P := by
  have hnorm := hU.integrable_norm_rpow (by simp : (3 : ℝ≥0∞) ≠ 0) (by simp : (3 : ℝ≥0∞) ≠ ⊤)
  refine hnorm.congr (.of_forall fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  exact Real.rpow_natCast |U ω| 3

/-- Product of three $L^3(P)$ real functions is $P$-integrable on any measure space. -/
theorem integrable_mul_mul_of_memLp_three {U V W : Ω → ℝ} {P : Measure Ω}
    (hU : MemLp U 3 P) (hV : MemLp V 3 P) (hW : MemLp W 3 P) :
    Integrable (fun ω ↦ U ω * V ω * W ω) P := by
  have hdom : Integrable (fun ω ↦ (|U ω| ^ 3 + |V ω| ^ 3 + |W ω| ^ 3) / 3) P :=
    (((integrable_abs_cube_of_memLp_three hU).add
      (integrable_abs_cube_of_memLp_three hV)).add
      (integrable_abs_cube_of_memLp_three hW)).div_const 3
  refine hdom.mono'
    ((hU.aestronglyMeasurable.mul hV.aestronglyMeasurable).mul hW.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hle := three_mul_le_add_cube (abs_nonneg (U ω)) (abs_nonneg (V ω)) (abs_nonneg (W ω))
  linarith

private lemma memLp_two_of_memLp_three {U : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : MemLp U 3 P) : MemLp U 2 P :=
  hU.mono_exponent (by norm_num)

private lemma integral_add4 {f₁ f₂ f₃ f₄ : Ω → ℝ} {P : Measure Ω}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
  have h12 : ∫ ω, (f₁ ω + f₂ ω) ∂P = (∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P := integral_add h₁ h₂
  have h123 : ∫ ω, ((f₁ ω + f₂ ω) + f₃ ω) ∂P =
      (∫ ω, (f₁ ω + f₂ ω) ∂P) + ∫ ω, f₃ ω ∂P := integral_add (h₁.add h₂) h₃
  have h1234 : ∫ ω, (((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) ∂P =
      (∫ ω, ((f₁ ω + f₂ ω) + f₃ ω) ∂P) + ∫ ω, f₄ ω ∂P :=
    integral_add ((h₁.add h₂).add h₃) h₄
  rw [h1234, h123, h12]

/-- **Third-moment expansion of `trivLocalDepNum`**: for $L^3(P)$ random variables `X`, `Y`, `Z`
under a probability measure `P`, the numerator $B(x, y, z)$ decomposes into the third central mixed
moment plus the three covariance-residual products plus the product of all three residuals. -/
theorem trivLocalDepNum_eq {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P) (x y z : ℝ) :
    trivLocalDepNum X Y Z P (x, y, z) =
      (∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) * (Z ω - ∫ ω', Z ω' ∂P) ∂P) +
        cov[Y, Z; P] * trivResidX X Y Z P (y, z) +
        cov[X, Z; P] * trivResidY X Y Z P (x, z) +
        cov[X, Y; P] * trivResidZ X Y Z P (x, y) +
        trivResidX X Y Z P (y, z) * trivResidY X Y Z P (x, z) * trivResidZ X Y Z P (x, y) := by
  let mX := ∫ ω, X ω ∂P; let mY := ∫ ω, Y ω ∂P; let mZ := ∫ ω, Z ω ∂P
  let rX := trivResidX X Y Z P (y, z); let rY := trivResidY X Y Z P (x, z)
  let rZ := trivResidZ X Y Z P (x, y)
  let DX : Ω → ℝ := fun ω ↦ X ω - mX; let DY : Ω → ℝ := fun ω ↦ Y ω - mY
  let DZ : Ω → ℝ := fun ω ↦ Z ω - mZ
  have hDX3 : MemLp DX 3 P := hX.sub (memLp_const mX)
  have hDY3 : MemLp DY 3 P := hY.sub (memLp_const mY)
  have hDZ3 : MemLp DZ 3 P := hZ.sub (memLp_const mZ)
  have hDX2 := memLp_two_of_memLp_three hDX3; have hDY2 := memLp_two_of_memLp_three hDY3
  have hDZ2 := memLp_two_of_memLp_three hDZ3
  have hc {U : Ω → ℝ} (hU : MemLp U 3 P) : ∫ ω, (U ω - ∫ ω', U ω' ∂P) ∂P = 0 := by
    rw [integral_sub (hU.integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hi3 : Integrable (fun ω ↦ DX ω * DY ω * DZ ω) P :=
    integrable_mul_mul_of_memLp_three hDX3 hDY3 hDZ3
  have hiYZ : Integrable (fun ω ↦ rX * (DY ω * DZ ω)) P := (hDY2.integrable_mul hDZ2).const_mul rX
  have hiXZ : Integrable (fun ω ↦ rY * (DX ω * DZ ω)) P := (hDX2.integrable_mul hDZ2).const_mul rY
  have hiXY : Integrable (fun ω ↦ rZ * (DX ω * DY ω)) P := (hDX2.integrable_mul hDY2).const_mul rZ
  have hiX : Integrable (fun ω ↦ (rY * rZ) * DX ω) P := (hDX2.integrable one_le_two).const_mul _
  have hiY : Integrable (fun ω ↦ (rX * rZ) * DY ω) P := (hDY2.integrable one_le_two).const_mul _
  have hiZ : Integrable (fun ω ↦ (rX * rY) * DZ ω) P := (hDZ2.integrable one_le_two).const_mul _
  have hi0 : Integrable (fun _ : Ω ↦ rX * rY * rZ) P := integrable_const _
  let S1 : Ω → ℝ := fun ω ↦ DX ω * DY ω * DZ ω + rX * (DY ω * DZ ω) +
    rY * (DX ω * DZ ω) + rZ * (DX ω * DY ω)
  let S2 : Ω → ℝ := fun ω ↦ (rY * rZ) * DX ω + (rX * rZ) * DY ω + (rX * rY) * DZ ω + rX * rY * rZ
  have hS1 : Integrable S1 P := ((hi3.add hiYZ).add hiXZ).add hiXY
  have hS2 : Integrable S2 P := ((hiX.add hiY).add hiZ).add hi0
  have hrew : (fun ω ↦ (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (y, z)) *
      (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (x, z)) *
      (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (x, y))) = fun ω ↦ S1 ω + S2 ω := by
    ext ω; dsimp only [S1, S2, DX, DY, DZ, rX, rY, rZ, mX, mY, mZ,
      trivResidX, trivResidY, trivResidZ]; ring
  have hI1 : ∫ ω, S1 ω ∂P = (∫ ω, DX ω * DY ω * DZ ω ∂P) +
      cov[Y, Z; P] * rX + cov[X, Z; P] * rY + cov[X, Y; P] * rZ := by
    dsimp only [S1]
    rw [integral_add4 hi3 hiYZ hiXZ hiXY, integral_const_mul, integral_const_mul,
      integral_const_mul, covariance, covariance, covariance]
    dsimp only [DX, DY, DZ, mX, mY, mZ]; ring
  have hI2 : ∫ ω, S2 ω ∂P = rX * rY * rZ := by
    dsimp only [S2]
    rw [integral_add4 hiX hiY hiZ hi0, integral_const_mul, integral_const_mul, integral_const_mul,
      hc hX, hc hY, hc hZ, integral_const, probReal_univ, one_smul]; ring
  rw [trivLocalDepNum_def]
  change ∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (y, z)) *
    (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (x, z)) *
    (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (x, y)) ∂P = _
  rw [hrew, integral_add hS1 hS2, hI1, hI2]

/-- Variance-bias identity for the `X` factor of `trivLocalDepDenomSq`:
$\mathbb{E}[(X - \mathbb{E}[X \mid Y = y, Z = z])^2] = \mathrm{Var}(X) + \xi_X(y, z)^2$. -/
theorem integral_sub_condExpAt_trivX_sq {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (yz : ℝ × ℝ) :
    ∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P yz) ^ 2 ∂P =
      Var[X; P] + trivResidX X Y Z P yz ^ 2 :=
  integral_sub_condExpAt_sq hX yz

/-- Variance-bias identity for the `Y` factor of `trivLocalDepDenomSq`:
$\mathbb{E}[(Y - \mathbb{E}[Y \mid X = x, Z = z])^2] = \mathrm{Var}(Y) + \xi_Y(x, z)^2$. -/
theorem integral_sub_condExpAt_trivY_sq {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : MemLp Y 2 P) (xz : ℝ × ℝ) :
    ∫ ω, (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P xz) ^ 2 ∂P =
      Var[Y; P] + trivResidY X Y Z P xz ^ 2 :=
  integral_sub_condExpAt_sq hY xz

/-- Variance-bias identity for the `Z` factor of `trivLocalDepDenomSq`:
$\mathbb{E}[(Z - \mathbb{E}[Z \mid X = x, Y = y])^2] = \mathrm{Var}(Z) + \xi_Z(x, y)^2$. -/
theorem integral_sub_condExpAt_trivZ_sq {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : MemLp Z 2 P) (xy : ℝ × ℝ) :
    ∫ ω, (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P xy) ^ 2 ∂P =
      Var[Z; P] + trivResidZ X Y Z P xy ^ 2 :=
  integral_sub_condExpAt_sq hZ xy

/-- **Standardized ratio representation of `trivLocalDep`**: for $L^3(P)$ random variables `X`,
`Y`, `Z` with nonzero variances under a probability measure `P`, the moment-ratio definition
`trivLocalDep X Y Z P (x, y, z)` equals the standardized total local dependence ratio in terms of
`trivCorr`, `pearsonCorr`, and `trivStdResid{X,Y,Z}`. -/
theorem trivLocalDep_eq_stdResid_div {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0) (x y z : ℝ) :
    trivLocalDep X Y Z P (x, y, z) =
      (trivCorr X Y Z P +
        ProbabilityTheory.pearsonCorr X Y P * trivStdResidZ X Y Z P (x, y) +
        ProbabilityTheory.pearsonCorr Y Z P * trivStdResidX X Y Z P (y, z) +
        ProbabilityTheory.pearsonCorr X Z P * trivStdResidY X Y Z P (x, z) +
        trivStdResidX X Y Z P (y, z) * trivStdResidY X Y Z P (x, z) *
          trivStdResidZ X Y Z P (x, y)) /
      (√(1 + trivStdResidX X Y Z P (y, z) ^ 2) *
        √(1 + trivStdResidY X Y Z P (x, z) ^ 2) *
        √(1 + trivStdResidZ X Y Z P (x, y) ^ 2)) := by
  have hVX_pos : 0 < Var[X; P] := (variance_nonneg X P).lt_of_ne' hVX
  have hVY_pos : 0 < Var[Y; P] := (variance_nonneg Y P).lt_of_ne' hVY
  have hVZ_pos : 0 < Var[Z; P] := (variance_nonneg Z P).lt_of_ne' hVZ
  have hσX : 0 < √Var[X; P] := Real.sqrt_pos.mpr hVX_pos
  have hσY : 0 < √Var[Y; P] := Real.sqrt_pos.mpr hVY_pos
  have hσZ : 0 < √Var[Z; P] := Real.sqrt_pos.mpr hVZ_pos
  have hfac (V r : ℝ) (hV : 0 < V) :
      √(V + r ^ 2) = √V * √(1 + (r / √V) ^ 2) := by
    have hV2 : √V ^ 2 = V := Real.sq_sqrt hV.le
    have h1 : V + r ^ 2 = √V ^ 2 * (1 + (r / √V) ^ 2) := by
      rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 (Real.sqrt_pos.mpr hV).ne'),
        hV2]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_pos.mpr hV).le]
  have hdX := integral_sub_condExpAt_trivX_sq (Y := Y) (Z := Z) (memLp_two_of_memLp_three hX) (y, z)
  have hdY := integral_sub_condExpAt_trivY_sq (X := X) (Z := Z) (memLp_two_of_memLp_three hY) (x, z)
  have hdZ := integral_sub_condExpAt_trivZ_sq (X := X) (Y := Y) (memLp_two_of_memLp_three hZ) (x, y)
  have hQ : √(trivLocalDepDenomSq X Y Z P (x, y, z)) =
      (√Var[X; P] * √Var[Y; P] * √Var[Z; P]) *
        (√(1 + trivStdResidX X Y Z P (y, z) ^ 2) *
          √(1 + trivStdResidY X Y Z P (x, z) ^ 2) *
          √(1 + trivStdResidZ X Y Z P (x, y) ^ 2)) := by
    rw [trivLocalDepDenomSq_def]
    change √((∫ ω, (X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (y, z)) ^ 2 ∂P) *
      (∫ ω, (Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (x, z)) ^ 2 ∂P) *
      (∫ ω, (Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (x, y)) ^ 2 ∂P)) = _
    rw [hdX, hdY, hdZ,
      Real.sqrt_mul (mul_nonneg (by positivity) (by positivity)),
      Real.sqrt_mul (by positivity),
      hfac _ _ hVX_pos, hfac _ _ hVY_pos, hfac _ _ hVZ_pos,
      ← trivStdResidX_def, ← trivStdResidY_def, ← trivStdResidZ_def]
    ring
  rw [trivLocalDep_def, trivLocalDepNum_eq hX hY hZ x y z, hQ,
    trivCorr_def, ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def,
    ProbabilityTheory.pearsonCorr_def, trivStdResidX_def, trivStdResidY_def, trivStdResidZ_def]
  have hd1 : 0 < √(1 + (trivResidX X Y Z P (y, z) / √Var[X; P]) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hd2 : 0 < √(1 + (trivResidY X Y Z P (x, z) / √Var[Y; P]) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hd3 : 0 < √(1 + (trivResidZ X Y Z P (x, y) / √Var[Z; P]) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  field_simp [hσX.ne', hσY.ne', hσZ.ne', hd1.ne', hd2.ne', hd3.ne']
  ring

/-- Standardized rational local dependence surface
$$h(t, s, w) = \frac{\rho_{X,Y,Z} + t \rho_{X,Y} + s \rho_{Y,Z} + w \rho_{X,Z} + t s w}
  {\sqrt{1 + t^2}\sqrt{1 + s^2}\sqrt{1 + w^2}}.$$ -/
def trivLocalDepAux (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) : ℝ :=
  (ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) /
    (√(1 + t ^ 2) * √(1 + s ^ 2) * √(1 + w ^ 2))

/-- Definitional unfolding of `trivLocalDepAux`. -/
theorem trivLocalDepAux_def (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) :
    trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w =
      (ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) /
        (√(1 + t ^ 2) * √(1 + s ^ 2) * √(1 + w ^ 2)) := by rfl

/-- At `(t, s, w) = (0, 0, 0)`, `trivLocalDepAux` evaluates to `ρXYZ`. -/
@[simp, grind =]
theorem trivLocalDepAux_zero (ρXYZ ρXY ρYZ ρXZ : ℝ) :
    trivLocalDepAux ρXYZ ρXY ρYZ ρXZ 0 0 0 = ρXYZ := by
  simp [trivLocalDepAux]

/-- Continuity of `(t, s, w) ↦ trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w`. -/
@[fun_prop]
theorem continuous_trivLocalDepAux (ρXYZ ρXY ρYZ ρXZ : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ trivLocalDepAux ρXYZ ρXY ρYZ ρXZ p.1 p.2.1 p.2.2) := by
  unfold trivLocalDepAux
  refine Continuous.div ?_ ?_ (fun p ↦ by positivity) <;> fun_prop

/-- **Representation via `trivLocalDepAux`**:
$H(x, y, z) = h(\varphi_Z(x, y), \varphi_X(y, z), \varphi_Y(x, z))$. -/
theorem trivLocalDep_eq_trivLocalDepAux {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0) (x y z : ℝ) :
    trivLocalDep X Y Z P (x, y, z) =
      trivLocalDepAux (trivCorr X Y Z P)
        (ProbabilityTheory.pearsonCorr X Y P)
        (ProbabilityTheory.pearsonCorr Y Z P)
        (ProbabilityTheory.pearsonCorr X Z P)
        (trivStdResidZ X Y Z P (x, y))
        (trivStdResidX X Y Z P (y, z))
        (trivStdResidY X Y Z P (x, z)) := by
  rw [trivLocalDep_eq_stdResid_div hX hY hZ hVX hVY hVZ x y z, trivLocalDepAux_def]
  congr 1 <;> ring

/-- **Inverse-system recovery**: if `(ψ₁(t, s, w), ψ₂(t, s, w), ψ₃(t, s, w))` solves the residual
system `φZ(x, y) = t`, `φX(y, z) = s`, `φY(x, z) = w`, then
$h(t, s, w) = H(\psi_1(t, s, w), \psi_2(t, s, w), \psi_3(t, s, w))$. -/
theorem trivLocalDepAux_eq_trivLocalDep_of_rightInv {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0)
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ → ℝ → ℝ} {t s w : ℝ}
    (ht : trivStdResidZ X Y Z P (ψ₁ t s w, ψ₂ t s w) = t)
    (hs : trivStdResidX X Y Z P (ψ₂ t s w, ψ₃ t s w) = s)
    (hw : trivStdResidY X Y Z P (ψ₁ t s w, ψ₃ t s w) = w) :
    trivLocalDepAux (trivCorr X Y Z P)
        (ProbabilityTheory.pearsonCorr X Y P)
        (ProbabilityTheory.pearsonCorr Y Z P)
        (ProbabilityTheory.pearsonCorr X Z P) t s w =
      trivLocalDep X Y Z P (ψ₁ t s w, ψ₂ t s w, ψ₃ t s w) := by
  rw [trivLocalDep_eq_trivLocalDepAux hX hY hZ hVX hVY hVZ, ht, hs, hw]

/-- Equivariance of `trivLocalDepAux` under simultaneous transposition of `(t, s)` and
`(ρXY, ρYZ)`. -/
theorem trivLocalDepAux_swap_ts (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) :
    trivLocalDepAux ρXYZ ρYZ ρXY ρXZ s t w = trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w := by
  simp only [trivLocalDepAux]
  congr 1 <;> ring

/-- Equivariance of `trivLocalDepAux` under simultaneous transposition of `(s, w)` and
`(ρYZ, ρXZ)`. -/
theorem trivLocalDepAux_swap_sw (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) :
    trivLocalDepAux ρXYZ ρXY ρXZ ρYZ t w s = trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w := by
  simp only [trivLocalDepAux]
  congr 1 <;> ring

/-- Equivariance of `trivLocalDepAux` under simultaneous transposition of `(t, w)` and
`(ρXY, ρXZ)`. -/
theorem trivLocalDepAux_swap_tw (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) :
    trivLocalDepAux ρXYZ ρXZ ρYZ ρXY w s t = trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w := by
  simp only [trivLocalDepAux]
  congr 1 <;> ring

/-- **Exact symmetry characterization for `trivLocalDepAux`**: for fixed correlations, `(t, s, w) ↦
trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w` is symmetric in `(t, s, w)` if and only if
`ρXY = ρYZ ∧ ρYZ = ρXZ`. -/
theorem trivLocalDepAux_symm_iff (ρXYZ ρXY ρYZ ρXZ : ℝ) :
    (∀ t s w : ℝ,
      trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w = trivLocalDepAux ρXYZ ρXY ρYZ ρXZ s t w ∧
        trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w = trivLocalDepAux ρXYZ ρXY ρYZ ρXZ w s t) ↔
      (ρXY = ρYZ ∧ ρYZ = ρXZ) := by
  constructor
  · intro h
    have h1 := (h 1 0 0).1
    have h2 := (h 1 0 0).2
    have hd : √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
    have hd' : √(1 + (0 : ℝ) ^ 2) * √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) =
        √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) := by ring
    have hd'' : √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (1 : ℝ) ^ 2) =
        √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) := by ring
    rw [trivLocalDepAux, trivLocalDepAux, hd', div_left_inj₀ hd] at h1
    rw [trivLocalDepAux, trivLocalDepAux, hd'', div_left_inj₀ hd] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ t s w
    refine ⟨?_, ?_⟩
    · simpa using (trivLocalDepAux_swap_ts ρXYZ ρXY ρXY ρXY t s w).symm
    · simpa using (trivLocalDepAux_swap_tw ρXYZ ρXY ρXY ρXY t s w).symm

/-- Concrete asymmetry witness on the correlations of `paperCovMatrix1` (`ρXY = 1 / 2`,
`ρYZ = 2 / 5`, `ρXZ = 3 / 10`): swapping `t = 1` and `s = 0` changes `trivLocalDepAux`. -/
theorem trivLocalDepAux_paperCovMatrix1_not_symm :
    trivLocalDepAux 0 (paperCovMatrix1 0 1) (paperCovMatrix1 1 2) (paperCovMatrix1 0 2) 1 0 0 ≠
      trivLocalDepAux 0 (paperCovMatrix1 0 1) (paperCovMatrix1 1 2) (paperCovMatrix1 0 2) 0 1 0 :=
  by
  simp only [trivLocalDepAux, paperCovMatrix1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hd : √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
  have hd' : √(1 + (0 : ℝ) ^ 2) * √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) =
      √(1 + (1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2) := by ring
  rw [hd', ne_eq, div_left_inj₀ hd]
  norm_num

end TrivariateDefinition

/-! ### 2. Properties, Sharp Repaired Bounds, and Pairwise-Independent Parity Witness -/

section TrivariateProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma quasiMeasurePreserving_proj12 {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite ν] [SFinite κ] :
    QuasiMeasurePreserving (fun p : α × β × γ ↦ (p.1, p.2.1))
      (μ.prod (ν.prod κ)) (μ.prod ν) := by
  let g : α × β × γ → α × β := fun p ↦ (p.1, p.2.1)
  have hg : Measurable g := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨hg.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
  change (Measure.map g (μ.prod (ν.prod κ))) s = 0
  rw [Measure.map_apply hg hs, Measure.prod_apply (hs.preimage hg)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h0] with x hx
  have hpre : Prod.mk x ⁻¹' (g ⁻¹' s) = (Prod.mk x ⁻¹' s) ×ˢ Set.univ := by ext ⟨y, z⟩; simp [g]
  simp [hpre, Measure.prod_prod, hx]

private lemma quasiMeasurePreserving_proj13 {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite ν] [SFinite κ] :
    QuasiMeasurePreserving (fun p : α × β × γ ↦ (p.1, p.2.2))
      (μ.prod (ν.prod κ)) (μ.prod κ) := by
  let g : α × β × γ → α × γ := fun p ↦ (p.1, p.2.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine ⟨hg.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
  change (Measure.map g (μ.prod (ν.prod κ))) s = 0
  rw [Measure.map_apply hg hs, Measure.prod_apply (hs.preimage hg)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h0] with x hx
  have hpre : Prod.mk x ⁻¹' (g ⁻¹' s) = Set.univ ×ˢ (Prod.mk x ⁻¹' s) := by ext ⟨y, z⟩; simp [g]
  simp [hpre, Measure.prod_prod, hx]

/-- **Product-copula joint CDF factorization under mutual independence**: if `![X, Y, Z]` are
mutually independent `AEMeasurable` real random variables under `P`, then
$P(X \le x, Y \le y, Z \le z) = P(X \le x) P(Y \le y) P(Z \le z)$ for all `x y z : ℝ`. -/
theorem probReal_le_and_le_and_le_of_iIndepFun {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hind : iIndepFun ![X, Y, Z] P) (x y z : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y ∧ Z ω ≤ z} =
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y} * P.real {ω | Z ω ≤ z} := by
  let W : Fin 3 → Ω → ℝ := ![X, Y, Z]
  have hWm : ∀ i : Fin 3, AEMeasurable (W i) P := fun i ↦ by fin_cases i <;> simp [W, hX, hY, hZ]
  let S : Fin 3 → Set ℝ := ![Set.Iic x, Set.Iic y, Set.Iic z]
  have hSm : ∀ i : Fin 3, MeasurableSet (S i) := fun i ↦ by
    fin_cases i <;> simp [S, measurableSet_Iic]
  have hpre : (fun ω i ↦ W i ω) ⁻¹' Set.univ.pi S = {ω | X ω ≤ x ∧ Y ω ≤ y ∧ Z ω ≤ z} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨by simpa [W, S] using h 0, by simpa [W, S] using h 1,
      by simpa [W, S] using h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa [W, S]⟩
  have hmeas : P {ω | X ω ≤ x ∧ Y ω ≤ y ∧ Z ω ≤ z} =
      P {ω | X ω ≤ x} * P {ω | Y ω ≤ y} * P {ω | Z ω ≤ z} := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable (.of_eval hWm) (.univ_pi hSm),
      hind.map_fun_eq_pi_map hWm, Measure.pi_pi, Fin.prod_univ_three]
    simp only [W, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Measure.map_apply_of_aemeasurable hX measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hY measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hZ measurableSet_Iic]; rfl
  simp only [measureReal_def, hmeas, ENNReal.toReal_mul]

private lemma integral_mul_mul_sub_eq_zero_of_iIndepFun {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hind : iIndepFun ![X, Y, Z] P) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) * (Z ω - ∫ ω', Z ω' ∂P) ∂P = 0 := by
  let W : Fin 3 → Ω → ℝ := ![X, Y, Z]
  have hWm : ∀ i : Fin 3, AEMeasurable (W i) P := fun i ↦ by
    fin_cases i <;> simp [W, hX.aemeasurable, hY.aemeasurable, hZ.aemeasurable]
  have hYZ_X : (fun ω ↦ (Y ω, Z ω)) ⟂ᵢ[P] X :=
    hind.indepFun_prodMk₀ hWm 1 2 0 (by decide) (by decide)
  let mX := ∫ ω, X ω ∂P; let mY := ∫ ω, Y ω ∂P; let mZ := ∫ ω, Z ω ∂P
  have hind_prod : (fun ω ↦ X ω - mX) ⟂ᵢ[P] (fun ω ↦ (Y ω - mY) * (Z ω - mZ)) :=
    hYZ_X.symm.comp (measurable_id.sub_const mX)
      ((measurable_fst.sub_const mY).mul (measurable_snd.sub_const mZ))
  have hDX_int := (hX.integrable (by norm_num)).sub (integrable_const mX)
  have hDYZ_int := ((memLp_two_of_memLp_three hY).sub (memLp_const mY)).integrable_mul
    ((memLp_two_of_memLp_three hZ).sub (memLp_const mZ))
  have hassoc : (fun ω ↦ (X ω - mX) * (Y ω - mY) * (Z ω - mZ)) =
      fun ω ↦ (X ω - mX) * ((Y ω - mY) * (Z ω - mZ)) := by ext ω; ring
  rw [hassoc, hind_prod.integral_fun_mul_eq_mul_integral
    hDX_int.aestronglyMeasurable hDYZ_int.aestronglyMeasurable,
    integral_sub (hX.integrable (by norm_num)) (integrable_const mX),
    integral_const, probReal_univ, one_smul, sub_self, zero_mul]

/-- **Product-marginal a.e. vanishing under mutual independence**: if `![X, Y, Z]` are mutually
independent $L^3(P)$ random variables under a probability measure `P`, then
`trivLocalDep X Y Z P p = 0` for `(P.map X).prod ((P.map Y).prod (P.map Z))`-almost every `p`. -/
theorem trivLocalDep_ae_eq_zero_of_iIndepFun {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hind : iIndepFun ![X, Y, Z] P) :
    ∀ᵐ p ∂(P.map X).prod ((P.map Y).prod (P.map Z)), trivLocalDep X Y Z P p = 0 := by
  let W : Fin 3 → Ω → ℝ := ![X, Y, Z]
  have hWm : ∀ i : Fin 3, AEMeasurable (W i) P := fun i ↦ by
    fin_cases i <;> simp [W, hX.aemeasurable, hY.aemeasurable, hZ.aemeasurable]
  have hX2 := memLp_two_of_memLp_three hX; have hY2 := memLp_two_of_memLp_three hY
  have hZ2 := memLp_two_of_memLp_three hZ
  have hindXY : X ⟂ᵢ[P] Y := hind.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have hindXZ : X ⟂ᵢ[P] Z := hind.indepFun (by decide : (0 : Fin 3) ≠ 2)
  have hindYZ : Y ⟂ᵢ[P] Z := hind.indepFun (by decide : (1 : Fin 3) ≠ 2)
  have hcX : condExpAt X (fun ω ↦ (Y ω, Z ω)) P =ᵐ[(P.map Y).prod (P.map Z)]
      fun _ ↦ ∫ ω, X ω ∂P := by
    rw [← hindYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]
    exact condExpAt_ae_eq_integral_of_indepFun (hY.aemeasurable.prodMk hZ.aemeasurable)
      (hX.integrable (by norm_num)) (hind.indepFun_prodMk₀ hWm 1 2 0 (by decide) (by decide)).symm
  have hcY : condExpAt Y (fun ω ↦ (X ω, Z ω)) P =ᵐ[(P.map X).prod (P.map Z)]
      fun _ ↦ ∫ ω, Y ω ∂P := by
    rw [← hindXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable]
    exact condExpAt_ae_eq_integral_of_indepFun (hX.aemeasurable.prodMk hZ.aemeasurable)
      (hY.integrable (by norm_num)) (hind.indepFun_prodMk₀ hWm 0 2 1 (by decide) (by decide)).symm
  have hcZ : condExpAt Z (fun ω ↦ (X ω, Y ω)) P =ᵐ[(P.map X).prod (P.map Y)]
      fun _ ↦ ∫ ω, Z ω ∂P := by
    rw [← hindXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    exact condExpAt_ae_eq_integral_of_indepFun (hX.aemeasurable.prodMk hY.aemeasurable)
      (hZ.integrable (by norm_num)) (hind.indepFun_prodMk₀ hWm 0 1 2 (by decide) (by decide)).symm
  have hprob {U : Ω → ℝ} (hU : AEMeasurable U P) : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have := hprob hX.aemeasurable; have := hprob hY.aemeasurable; have := hprob hZ.aemeasurable
  have hpX := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd (μ := P.map X) (ν := (P.map Y).prod (P.map Z))) hcX
  have hpY := QuasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_proj13 (P.map X) (P.map Y) (P.map Z)) hcY
  have hpZ := QuasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_proj12 (P.map X) (P.map Y) (P.map Z)) hcZ
  filter_upwards [hpX, hpY, hpZ] with ⟨x, y, z⟩ hx hy hz
  change condExpAt X (fun ω ↦ (Y ω, Z ω)) P (y, z) = ∫ ω, X ω ∂P at hx
  change condExpAt Y (fun ω ↦ (X ω, Z ω)) P (x, z) = ∫ ω, Y ω ∂P at hy
  change condExpAt Z (fun ω ↦ (X ω, Y ω)) P (x, y) = ∫ ω, Z ω ∂P at hz
  rw [trivLocalDep_def, trivLocalDepNum_eq hX hY hZ x y z, trivResidX_def, trivResidY_def,
    trivResidZ_def, hx, hy, hz, integral_mul_mul_sub_eq_zero_of_iIndepFun hX hY hZ hind,
    hindXY.covariance_eq_zero hX2 hY2, hindXZ.covariance_eq_zero hX2 hZ2,
    hindYZ.covariance_eq_zero hY2 hZ2]
  simp

/-- **Joint-law a.e. vanishing under mutual independence**: if `![X, Y, Z]` are mutually independent
$L^3(P)$ random variables under a probability measure `P`, then `trivLocalDep X Y Z P p = 0` for
`P.map (fun ω ↦ (X ω, Y ω, Z ω))`-almost every `p`. -/
theorem trivLocalDep_ae_eq_zero_joint_of_iIndepFun {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hind : iIndepFun ![X, Y, Z] P) :
    ∀ᵐ p ∂P.map (fun ω ↦ (X ω, Y ω, Z ω)), trivLocalDep X Y Z P p = 0 := by
  let W : Fin 3 → Ω → ℝ := ![X, Y, Z]
  have hWm : ∀ i : Fin 3, AEMeasurable (W i) P := fun i ↦ by
    fin_cases i <;> simp [W, hX.aemeasurable, hY.aemeasurable, hZ.aemeasurable]
  have hindX_YZ : X ⟂ᵢ[P] (fun ω ↦ (Y ω, Z ω)) :=
    (hind.indepFun_prodMk₀ hWm 1 2 0 (by decide) (by decide)).symm
  have hindYZ : Y ⟂ᵢ[P] Z := hind.indepFun (by decide : (1 : Fin 3) ≠ 2)
  rw [hindX_YZ.map_prod_eq_prod_map_map hX.aemeasurable (hY.aemeasurable.prodMk hZ.aemeasurable),
    hindYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]
  exact trivLocalDep_ae_eq_zero_of_iIndepFun hX hY hZ hind

/-- **Sharp standardized Cauchy–Schwarz bound for `trivLocalDepAux`**: for all real parameters
`ρXYZ`, `ρXY`, `ρYZ`, `ρXZ` and coordinates `t`, `s`, `w`,
$$|h(t, s, w)| \le \sqrt{1 + \rho_{X,Y}^2 + \rho_{Y,Z}^2 + \rho_{X,Z}^2 + \rho_{X,Y,Z}^2}.$$ -/
theorem abs_trivLocalDepAux_le_sqrt (ρXYZ ρXY ρYZ ρXZ t s w : ℝ) :
    |trivLocalDepAux ρXYZ ρXY ρYZ ρXZ t s w| ≤
      √(1 + ρXY ^ 2 + ρYZ ^ 2 + ρXZ ^ 2 + ρXYZ ^ 2) := by
  let U := 1 + ρXY ^ 2 + ρYZ ^ 2 + ρXZ ^ 2 + ρXYZ ^ 2
  let D := √(1 + t ^ 2) * √(1 + s ^ 2) * √(1 + w ^ 2)
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hD_pos : 0 < D := by positivity
  have hD_sq : D ^ 2 = (1 + t ^ 2) * (1 + s ^ 2) * (1 + w ^ 2) := by
    dsimp only [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have hlagrange :
      U * (1 + t ^ 2 + s ^ 2 + w ^ 2 + t ^ 2 * s ^ 2 * w ^ 2) -
        (ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) ^ 2 =
      (ρXYZ * t - ρXY) ^ 2 + (ρXYZ * s - ρYZ) ^ 2 + (ρXYZ * w - ρXZ) ^ 2 +
        (ρXYZ * t * s * w - 1) ^ 2 + (ρXY * s - ρYZ * t) ^ 2 + (ρXY * w - ρXZ * t) ^ 2 +
        (ρXY * t * s * w - t) ^ 2 + (ρYZ * w - ρXZ * s) ^ 2 + (ρYZ * t * s * w - s) ^ 2 +
        (ρXZ * t * s * w - w) ^ 2 := by dsimp only [U]; ring
  have hexcess : (1 + t ^ 2) * (1 + s ^ 2) * (1 + w ^ 2) -
      (1 + t ^ 2 + s ^ 2 + w ^ 2 + t ^ 2 * s ^ 2 * w ^ 2) =
      t ^ 2 * s ^ 2 + t ^ 2 * w ^ 2 + s ^ 2 * w ^ 2 := by ring
  have hsq_le : (ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) ^ 2 ≤ U * D ^ 2 := by
    have h1 : 0 ≤ U * (1 + t ^ 2 + s ^ 2 + w ^ 2 + t ^ 2 * s ^ 2 * w ^ 2) -
        (ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) ^ 2 := by rw [hlagrange]; positivity
    have h2 : 0 ≤ U * ((1 + t ^ 2) * (1 + s ^ 2) * (1 + w ^ 2) -
        (1 + t ^ 2 + s ^ 2 + w ^ 2 + t ^ 2 * s ^ 2 * w ^ 2)) := by
      rw [hexcess]; exact mul_nonneg hU_nn (by positivity)
    rw [hD_sq]; linarith
  change |(ρXYZ + t * ρXY + s * ρYZ + w * ρXZ + t * s * w) / D| ≤ √U
  rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hD_pos.le, ← Real.sqrt_mul hU_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Sharp standardized Cauchy–Schwarz bound for `trivLocalDep`**: for $L^3(P)$ random variables
`X`, `Y`, `Z` with nonzero variances under a probability measure `P` and every `p : ℝ × ℝ × ℝ`,
$$|H(p)| \le
  \sqrt{1 + \rho_{X,Y}^2 + \rho_{Y,Z}^2 + \rho_{X,Z}^2 + \rho_{X,Y,Z}^2}.$$ -/
theorem abs_trivLocalDep_le_sqrt {X Y Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0) (p : ℝ × ℝ × ℝ) :
    |trivLocalDep X Y Z P p| ≤
      √(1 + ProbabilityTheory.pearsonCorr X Y P ^ 2 +
        ProbabilityTheory.pearsonCorr Y Z P ^ 2 +
        ProbabilityTheory.pearsonCorr X Z P ^ 2 +
        trivCorr X Y Z P ^ 2) := by
  rcases p with ⟨x, y, z⟩
  rw [trivLocalDep_eq_trivLocalDepAux hX hY hZ hVX hVY hVZ x y z]
  exact abs_trivLocalDepAux_le_sqrt _ _ _ _ _ _ _

private lemma integral_add3 {f₁ f₂ f₃ : Ω → ℝ} {P : Measure Ω}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂P = (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P := by
  have h12 : ∫ ω, (f₁ ω + f₂ ω) ∂P = (∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P := integral_add h₁ h₂
  have h123 : ∫ ω, ((f₁ ω + f₂ ω) + f₃ ω) ∂P =
      (∫ ω, (f₁ ω + f₂ ω) ∂P) + ∫ ω, f₃ ω ∂P := integral_add (h₁.add h₂) h₃
  rw [h123, h12]

private lemma abs_integral_mul_mul_le_rpow {U V W : Ω → ℝ} {P : Measure Ω}
    (hU : MemLp U 3 P) (hV : MemLp V 3 P) (hW : MemLp W 3 P) :
    |∫ ω, U ω * V ω * W ω ∂P| ≤
      (∫ ω, |U ω| ^ 3 ∂P) ^ ((1 : ℝ) / 3) * (∫ ω, |V ω| ^ 3 ∂P) ^ ((1 : ℝ) / 3) *
        (∫ ω, |W ω| ^ 3 ∂P) ^ ((1 : ℝ) / 3) := by
  let IU := ∫ ω, |U ω| ^ 3 ∂P; let IV := ∫ ω, |V ω| ^ 3 ∂P; let IW := ∫ ω, |W ω| ^ 3 ∂P
  have hIU_nn : 0 ≤ IU := integral_nonneg fun _ ↦ by positivity
  have hIV_nn : 0 ≤ IV := integral_nonneg fun _ ↦ by positivity
  have hIW_nn : 0 ≤ IW := integral_nonneg fun _ ↦ by positivity
  have hU3 := integrable_abs_cube_of_memLp_three hU
  have hV3 := integrable_abs_cube_of_memLp_three hV
  have hW3 := integrable_abs_cube_of_memLp_three hW
  have hzero {F : Ω → ℝ} (hF : Integrable (fun ω ↦ |F ω| ^ 3) P) (h0 : ∫ ω, |F ω| ^ 3 ∂P = 0) :
      ∀ᵐ ω ∂P, F ω = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hF).mp h0] with ω hω
    exact abs_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hω)
  by_cases hprod0 : IU * IV * IW = 0
  · have h0 : ∫ ω, U ω * V ω * W ω ∂P = 0 := by
      rcases mul_eq_zero.mp hprod0 with hUV | hW0
      · rcases mul_eq_zero.mp hUV with hU0 | hV0
        · refine integral_eq_zero_of_ae ?_; filter_upwards [hzero hU3 hU0] with ω hω; simp [hω]
        · refine integral_eq_zero_of_ae ?_; filter_upwards [hzero hV3 hV0] with ω hω; simp [hω]
      · refine integral_eq_zero_of_ae ?_; filter_upwards [hzero hW3 hW0] with ω hω; simp [hω]
    rw [h0, abs_zero]; positivity
  · have hIU0 : IU ≠ 0 := fun h ↦ hprod0 (by simp [h])
    have hIV0 : IV ≠ 0 := fun h ↦ hprod0 (by simp [h])
    have hIW0 : IW ≠ 0 := fun h ↦ hprod0 (by simp [h])
    let A := IU ^ ((1 : ℝ) / 3); let B := IV ^ ((1 : ℝ) / 3); let C := IW ^ ((1 : ℝ) / 3)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (hIU_nn.lt_of_ne' hIU0) _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (hIV_nn.lt_of_ne' hIV0) _
    have hC_pos : 0 < C := Real.rpow_pos_of_pos (hIW_nn.lt_of_ne' hIW0) _
    have hABC_pos : 0 < A * B * C := by positivity
    have hcube (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have hdom_int : Integrable (fun ω ↦
        (|U ω| ^ 3 / IU + |V ω| ^ 3 / IV + |W ω| ^ 3 / IW) / 3) P :=
      (((hU3.div_const IU).add (hV3.div_const IV)).add (hW3.div_const IW)).div_const 3
    have hpwise (ω : Ω) : |U ω * V ω * W ω| / (A * B * C) ≤
        (|U ω| ^ 3 / IU + |V ω| ^ 3 / IV + |W ω| ^ 3 / IW) / 3 := by
      have h := three_mul_le_add_cube (div_nonneg (abs_nonneg (U ω)) hA_pos.le)
        (div_nonneg (abs_nonneg (V ω)) hB_pos.le) (div_nonneg (abs_nonneg (W ω)) hC_pos.le)
      rw [div_mul_div_comm, div_mul_div_comm, ← abs_mul, ← abs_mul, div_pow, div_pow, div_pow,
        hcube IU hIU_nn, hcube IV hIV_nn, hcube IW hIW_nn] at h
      linarith
    have hint_le := integral_mono ((integrable_mul_mul_of_memLp_three hU hV hW).abs.div_const _)
      hdom_int hpwise
    rw [integral_div, integral_div,
      integral_add3 (hU3.div_const IU) (hV3.div_const IV) (hW3.div_const IW),
      integral_div, integral_div, integral_div,
      div_self hIU0, div_self hIV0, div_self hIW0] at hint_le
    exact (div_le_one hABC_pos).mp (le_trans
      (div_le_div_of_nonneg_right abs_integral_le_integral_abs hABC_pos.le) (by linarith))

/-- **Sharp $L^3$ Hölder bound for `trivLocalDepNum`**: for $L^3(P)$ random variables `X`, `Y`, `Z`
under any finite measure `P` and every `p : ℝ × ℝ × ℝ`,
$$|B(p)| \le \mathbb{E}[|X - \mathbb{E}[X \mid Y, Z](p)|^3]^{1/3}
  \mathbb{E}[|Y - \mathbb{E}[Y \mid X, Z](p)|^3]^{1/3}
  \mathbb{E}[|Z - \mathbb{E}[Z \mid X, Y](p)|^3]^{1/3}.$$ -/
theorem abs_trivLocalDepNum_le_rpow_mul {X Y Z : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P) (p : ℝ × ℝ × ℝ) :
    |trivLocalDepNum X Y Z P p| ≤
      (∫ ω, |X ω - condExpAt X (fun ω' ↦ (Y ω', Z ω')) P (p.2.1, p.2.2)| ^ 3 ∂P) ^ ((1 : ℝ) / 3) *
        (∫ ω, |Y ω - condExpAt Y (fun ω' ↦ (X ω', Z ω')) P (p.1, p.2.2)| ^ 3 ∂P) ^ ((1 : ℝ) / 3) *
        (∫ ω, |Z ω - condExpAt Z (fun ω' ↦ (X ω', Y ω')) P (p.1, p.2.1)| ^ 3 ∂P) ^ ((1 : ℝ) / 3) :=
  abs_integral_mul_mul_le_rpow
    (hX.sub (memLp_const _)) (hY.sub (memLp_const _)) (hZ.sub (memLp_const _))

/-- **Pairwise-independence simplification of `trivLocalDep`**: if `X`, `Y`, `Z` belong to
$L^3(P)$ with nonzero variances under a probability measure `P` and are pairwise independent
(`X ⟂ᵢ[P] Y`, `X ⟂ᵢ[P] Z`, `Y ⟂ᵢ[P] Z`), then all pairwise correlation terms drop out at every
point `(x, y, z) : ℝ × ℝ × ℝ`:
$$H(x, y, z) = \frac{\rho_{X,Y,Z} + \varphi_X(y, z)\varphi_Y(x, z)\varphi_Z(x, y)}
  {\sqrt{1 + \varphi_X(y, z)^2}\sqrt{1 + \varphi_Y(x, z)^2}\sqrt{1 + \varphi_Z(x, y)^2}}.$$ -/
theorem trivLocalDep_eq_of_pairwise_indepFun {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0)
    (hXY : X ⟂ᵢ[P] Y) (hXZ : X ⟂ᵢ[P] Z) (hYZ : Y ⟂ᵢ[P] Z) (x y z : ℝ) :
    trivLocalDep X Y Z P (x, y, z) =
      (trivCorr X Y Z P +
        trivStdResidX X Y Z P (y, z) * trivStdResidY X Y Z P (x, z) *
          trivStdResidZ X Y Z P (x, y)) /
      (√(1 + trivStdResidX X Y Z P (y, z) ^ 2) *
        √(1 + trivStdResidY X Y Z P (x, z) ^ 2) *
        √(1 + trivStdResidZ X Y Z P (x, y) ^ 2)) := by
  have hX2 := memLp_two_of_memLp_three hX; have hY2 := memLp_two_of_memLp_three hY
  have hZ2 := memLp_two_of_memLp_three hZ
  rw [trivLocalDep_eq_stdResid_div hX hY hZ hVX hVY hVZ x y z,
    hXY.pearsonCorr_eq_zero hX2 hY2, hXZ.pearsonCorr_eq_zero hX2 hZ2,
    hYZ.pearsonCorr_eq_zero hY2 hZ2]
  ring_nf

/-- **Zero-residual stationary evaluation**: if `(x₁, y₁, z₁)` satisfies
$\mathbb{E}[X \mid Y = y_1, Z = z_1] = \mathbb{E}[X]$,
$\mathbb{E}[Y \mid X = x_1, Z = z_1] = \mathbb{E}[Y]$, and
$\mathbb{E}[Z \mid X = x_1, Y = y_1] = \mathbb{E}[Z]$, then
`trivLocalDep X Y Z P (x₁, y₁, z₁) = trivCorr X Y Z P`. -/
theorem trivLocalDep_eq_trivCorr_of_condExpAt_eq_integral {X Y Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 3 P) (hY : MemLp Y 3 P) (hZ : MemLp Z 3 P)
    (hVX : Var[X; P] ≠ 0) (hVY : Var[Y; P] ≠ 0) (hVZ : Var[Z; P] ≠ 0)
    {x₁ y₁ z₁ : ℝ}
    (hx : condExpAt X (fun ω ↦ (Y ω, Z ω)) P (y₁, z₁) = ∫ ω, X ω ∂P)
    (hy : condExpAt Y (fun ω ↦ (X ω, Z ω)) P (x₁, z₁) = ∫ ω, Y ω ∂P)
    (hz : condExpAt Z (fun ω ↦ (X ω, Y ω)) P (x₁, y₁) = ∫ ω, Z ω ∂P) :
    trivLocalDep X Y Z P (x₁, y₁, z₁) = trivCorr X Y Z P := by
  have hsX : trivStdResidX X Y Z P (y₁, z₁) = 0 := by
    rw [trivStdResidX_def, trivResidX_def, hx, sub_self, zero_div]
  have hsY : trivStdResidY X Y Z P (x₁, z₁) = 0 := by
    rw [trivStdResidY_def, trivResidY_def, hy, sub_self, zero_div]
  have hsZ : trivStdResidZ X Y Z P (x₁, y₁) = 0 := by
    rw [trivStdResidZ_def, trivResidZ_def, hz, sub_self, zero_div]
  rw [trivLocalDep_eq_trivLocalDepAux hX hY hZ hVX hVY hVZ x₁ y₁ z₁, hsX, hsY, hsZ,
    trivLocalDepAux_zero]

/-! #### Pairwise-Independent Rademacher Parity Witness -/

/-- First Rademacher coordinate on `Bool × Bool`: `p ↦ rademacherBool p.1`. -/
def rademacherParityX (p : Bool × Bool) : ℝ := ProbabilityTheory.rademacherBool p.1

/-- Definitional unfolding of `rademacherParityX`. -/
theorem rademacherParityX_def (p : Bool × Bool) :
    rademacherParityX p = ProbabilityTheory.rademacherBool p.1 := by rfl

/-- Second Rademacher coordinate on `Bool × Bool`: `p ↦ rademacherBool p.2`. -/
def rademacherParityY (p : Bool × Bool) : ℝ := ProbabilityTheory.rademacherBool p.2

/-- Definitional unfolding of `rademacherParityY`. -/
theorem rademacherParityY_def (p : Bool × Bool) :
    rademacherParityY p = ProbabilityTheory.rademacherBool p.2 := by rfl

/-- Product parity Rademacher random variable on `Bool × Bool`:
`p ↦ rademacherBool p.1 * rademacherBool p.2`. -/
def rademacherParityZ (p : Bool × Bool) : ℝ :=
  ProbabilityTheory.rademacherBool p.1 * ProbabilityTheory.rademacherBool p.2

/-- Definitional unfolding of `rademacherParityZ`. -/
theorem rademacherParityZ_def (p : Bool × Bool) :
    rademacherParityZ p =
      ProbabilityTheory.rademacherBool p.1 * ProbabilityTheory.rademacherBool p.2 := by rfl

private lemma integral_fairBoolProd (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂(ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [integral_prod f Integrable.of_finite]
  simp only [ProbabilityTheory.integral_fairBoolMeasure]; ring

private lemma probReal_fairBoolProd (S : Set (Bool × Bool)) :
    (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure).real S =
      (S.indicator 1 (false, false) + S.indicator 1 (false, true) +
        S.indicator 1 (true, false) + S.indicator 1 (true, true)) / 4 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_fairBoolProd]

/-- Each variable in the Rademacher parity triple belongs to $L^3$ under
`fairBoolMeasure.prod fairBoolMeasure`. -/
theorem memLp_three_rademacherParity :
    MemLp rademacherParityX 3
        (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) ∧
      MemLp rademacherParityY 3
        (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) ∧
      MemLp rademacherParityZ 3
        (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun ⟨b₁, b₂⟩ ↦ ?_) <;>
    cases b₁ <;> cases b₂ <;> simp [rademacherParityX, rademacherParityY, rademacherParityZ]

/-- Each variable in the Rademacher parity triple has unit variance under
`fairBoolMeasure.prod fairBoolMeasure`. -/
theorem variance_rademacherParity :
    Var[rademacherParityX;
        ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure] = 1 ∧
      Var[rademacherParityY;
        ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure] = 1 ∧
      Var[rademacherParityZ;
        ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_fairBoolProd]
      simp [integral_fairBoolProd, rademacherParityX, rademacherParityY, rademacherParityZ]
      norm_num

/-- **Pairwise independence of the Rademacher parity triple** under
`fairBoolMeasure.prod fairBoolMeasure`. -/
theorem pairwise_indepFun_rademacherParity :
    rademacherParityX
        ⟂ᵢ[ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure]
      rademacherParityY ∧
      rademacherParityX
        ⟂ᵢ[ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure]
      rademacherParityZ ∧
      rademacherParityY
        ⟂ᵢ[ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure]
      rademacherParityZ := by
  classical
  let μ := ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure
  have hmk {f g : Bool × Bool → ℝ}
      (heq : ∀ s t : Set ℝ,
        μ.real (f ⁻¹' s ∩ g ⁻¹' t) = μ.real (f ⁻¹' s) * μ.real (g ⁻¹' t)) : f ⟂ᵢ[μ] g := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)), ENNReal.toReal_mul]
    exact heq s t
  refine ⟨hmk fun s t ↦ ?_, hmk fun s t ↦ ?_, hmk fun s t ↦ ?_⟩ <;>
    · simp only [μ, probReal_fairBoolProd]
      by_cases hs1 : (-1 : ℝ) ∈ s <;> by_cases hs2 : (1 : ℝ) ∈ s <;>
        by_cases ht1 : (-1 : ℝ) ∈ t <;> by_cases ht2 : (1 : ℝ) ∈ t <;>
        simp [rademacherParityX, rademacherParityY, rademacherParityZ,
          hs1, hs2, ht1, ht2] <;> norm_num

/-- The Rademacher parity triple has standardized third central mixed moment `trivCorr = 1`. -/
theorem trivCorr_rademacherParity :
    trivCorr rademacherParityX rademacherParityY rademacherParityZ
      (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) = 1 := by
  obtain ⟨hVX, hVY, hVZ⟩ := variance_rademacherParity
  rw [trivCorr_def, hVX, hVY, hVZ, integral_fairBoolProd]
  simp [integral_fairBoolProd, rademacherParityX, rademacherParityY, rademacherParityZ]
  norm_num

/-- **Non-joint independence of the Rademacher parity triple**: despite being pairwise independent,
`![rademacherParityX, rademacherParityY, rademacherParityZ]` are not mutually independent under
`fairBoolMeasure.prod fairBoolMeasure`. -/
theorem not_iIndepFun_rademacherParity :
    ¬ iIndepFun ![rademacherParityX, rademacherParityY, rademacherParityZ]
      (ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure) := by
  intro hind
  obtain ⟨hX, hY, hZ⟩ := memLp_three_rademacherParity
  have hm0 := integral_mul_mul_sub_eq_zero_of_iIndepFun hX hY hZ hind
  have hc1 := trivCorr_rademacherParity
  rw [trivCorr_def, hm0, zero_div] at hc1
  norm_num at hc1

end TrivariateProperties

/-! ### 3. Trivariate Gaussian Local Dependence and Unit-Bound Counterexamples -/

section TrivariateGaussian

/-- Closed-form three-variate Gaussian local dependence function at `p = (x, y, z) : ℝ × ℝ × ℝ`
for mean vector `μ : EuclideanSpace ℝ (Fin 3)` and $3 \times 3$ covariance matrix `S`. -/
def trivGaussianLocalDep (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  trivLocalDepAux 0
    (S 0 1 / (√(S 0 0) * √(S 1 1)))
    (S 1 2 / (√(S 1 1) * √(S 2 2)))
    (S 0 2 / (√(S 0 0) * √(S 2 2)))
    ((μ 2 - trivGaussianCondMeanZ μ S (p.1, p.2.1)) / √(S 2 2))
    ((μ 0 - trivGaussianCondMeanX μ S (p.2.1, p.2.2)) / √(S 0 0))
    ((μ 1 - trivGaussianCondMeanY μ S (p.1, p.2.2)) / √(S 1 1))

/-- Definitional formula for `trivGaussianLocalDep`. -/
theorem trivGaussianLocalDep_def (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivGaussianLocalDep μ S = fun p ↦
      trivLocalDepAux 0
        (S 0 1 / (√(S 0 0) * √(S 1 1)))
        (S 1 2 / (√(S 1 1) * √(S 2 2)))
        (S 0 2 / (√(S 0 0) * √(S 2 2)))
        ((μ 2 - trivGaussianCondMeanZ μ S (p.1, p.2.1)) / √(S 2 2))
        ((μ 0 - trivGaussianCondMeanX μ S (p.2.1, p.2.2)) / √(S 0 0))
        ((μ 1 - trivGaussianCondMeanY μ S (p.1, p.2.2)) / √(S 1 1)) := by rfl

/-- Pointwise evaluation of `trivGaussianLocalDep`. -/
@[simp, grind =]
theorem trivGaussianLocalDep_apply (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (p : ℝ × ℝ × ℝ) :
    trivGaussianLocalDep μ S p =
      trivLocalDepAux 0
        (S 0 1 / (√(S 0 0) * √(S 1 1)))
        (S 1 2 / (√(S 1 1) * √(S 2 2)))
        (S 0 2 / (√(S 0 0) * √(S 2 2)))
        ((μ 2 - trivGaussianCondMeanZ μ S (p.1, p.2.1)) / √(S 2 2))
        ((μ 0 - trivGaussianCondMeanX μ S (p.2.1, p.2.2)) / √(S 0 0))
        ((μ 1 - trivGaussianCondMeanY μ S (p.1, p.2.2)) / √(S 1 1)) := by rfl

/-- Continuity of `trivGaussianLocalDep μ S` on `ℝ × ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_trivGaussianLocalDep (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (trivGaussianLocalDep μ S) := by
  have hcomp : trivGaussianLocalDep μ S =
      (fun q : ℝ × ℝ × ℝ ↦ trivLocalDepAux 0
        (S 0 1 / (√(S 0 0) * √(S 1 1)))
        (S 1 2 / (√(S 1 1) * √(S 2 2)))
        (S 0 2 / (√(S 0 0) * √(S 2 2))) q.1 q.2.1 q.2.2) ∘
      (fun p : ℝ × ℝ × ℝ ↦
        ((μ 2 - trivGaussianCondMeanZ μ S (p.1, p.2.1)) / √(S 2 2),
          ((μ 0 - trivGaussianCondMeanX μ S (p.2.1, p.2.2)) / √(S 0 0),
            (μ 1 - trivGaussianCondMeanY μ S (p.1, p.2.2)) / √(S 1 1)))) := by
    ext p; rfl
  rw [hcomp]
  exact (continuous_trivLocalDepAux _ _ _ _).comp (by fun_prop)

private lemma integral_eval_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i ∂(multivariateGaussian μ S) = μ i := by
  calc
    ∫ v : EuclideanSpace ℝ (Fin 3), v i ∂(multivariateGaussian μ S)
      = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, v ∂(multivariateGaussian μ S)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm IsGaussian.integrable_id
    _ = μ i := by rw [integral_id_multivariateGaussian]; rfl

/-- **Lebesgue-a.e. agreement of `trivLocalDep` and `trivGaussianLocalDep`**: for every mean vector
`μ : EuclideanSpace ℝ (Fin 3)` and positive-definite covariance `S : Matrix (Fin 3) (Fin 3) ℝ`,
the three-variate local dependence function of the coordinates under `multivariateGaussian μ S`
agrees almost everywhere on `ℝ × ℝ × ℝ` with `trivGaussianLocalDep μ S`. -/
theorem trivLocalDep_multivariateGaussian_ae_eq (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    trivLocalDep (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (fun v ↦ v 1) (fun v ↦ v 2)
      (multivariateGaussian μ S) =ᵐ[volume] trivGaussianLocalDep μ S := by
  let P := multivariateGaussian μ S
  let X : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v 0
  let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v 1
  let Z : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v 2
  have hX3 := memLp_three_eval_multivariateGaussian μ S 0
  have hY3 := memLp_three_eval_multivariateGaussian μ S 1
  have hZ3 := memLp_three_eval_multivariateGaussian μ S 2
  have hVX : Var[X; P] ≠ 0 := (variance_eval_multivariateGaussian_pos μ hS 0).ne'
  have hVY : Var[Y; P] ≠ 0 := (variance_eval_multivariateGaussian_pos μ hS 1).ne'
  have hVZ : Var[Z; P] ≠ 0 := (variance_eval_multivariateGaussian_pos μ hS 2).ne'
  have hcX : condExpAt X (fun v ↦ (Y v, Z v)) P =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      trivGaussianCondMeanX μ S := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    filter_upwards [condDistrib_integral_trivGaussianX_ae_eq μ hS] with yz hyz
    rwa [condExpAt_def]
  have hcY : condExpAt Y (fun v ↦ (X v, Z v)) P =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      trivGaussianCondMeanY μ S := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    filter_upwards [condDistrib_integral_trivGaussianY_ae_eq μ hS] with xz hxz
    rwa [condExpAt_def]
  have hcZ : condExpAt Z (fun v ↦ (X v, Y v)) P =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      trivGaussianCondMeanZ μ S := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    filter_upwards [condDistrib_integral_trivGaussianZ_ae_eq μ hS] with xy hxy
    rwa [condExpAt_def]
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  have hpX := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ).prod (volume : Measure ℝ))) hcX
  have hpY := QuasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_proj13 (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
    hcY
  have hpZ := QuasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_proj12 (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
    hcZ
  have hm0 := integral_eval_multivariateGaussian μ S 0
  have hm1 := integral_eval_multivariateGaussian μ S 1
  have hm2 := integral_eval_multivariateGaussian μ S 2
  have htriv : trivCorr X Y Z P = 0 := by
    rw [trivCorr_def]
    change (∫ v, (v 0 - ∫ v', v' 0 ∂P) * (v 1 - ∫ v', v' 1 ∂P) * (v 2 - ∫ v', v' 2 ∂P) ∂P) / _ = 0
    rw [hm0, hm1, hm2, integral_mul_mul_sub_multivariateGaussian_eq_zero μ S, zero_div]
  have hPSD := hS.posSemidef
  filter_upwards [hpX, hpY, hpZ] with ⟨x, y, z⟩ hx hy hz
  change condExpAt X (fun v ↦ (Y v, Z v)) P (y, z) = trivGaussianCondMeanX μ S (y, z) at hx
  change condExpAt Y (fun v ↦ (X v, Z v)) P (x, z) = trivGaussianCondMeanY μ S (x, z) at hy
  change condExpAt Z (fun v ↦ (X v, Y v)) P (x, y) = trivGaussianCondMeanZ μ S (x, y) at hz
  rw [trivLocalDep_eq_trivLocalDepAux hX3 hY3 hZ3 hVX hVY hVZ x y z, htriv,
    ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def,
    ProbabilityTheory.pearsonCorr_def, trivStdResidX_def, trivStdResidY_def, trivStdResidZ_def,
    trivResidX_def, trivResidY_def, trivResidZ_def, hx, hy, hz, hm0, hm1, hm2,
    variance_eval_multivariateGaussian_eq μ hPSD 0, variance_eval_multivariateGaussian_eq μ hPSD 1,
    variance_eval_multivariateGaussian_eq μ hPSD 2,
    covariance_eval_multivariateGaussian_eq μ hPSD 0 1,
    covariance_eval_multivariateGaussian_eq μ hPSD 1 2,
    covariance_eval_multivariateGaussian_eq μ hPSD 0 2, trivGaussianLocalDep_apply]

/-- For a centered trivariate Gaussian (`μ = 0`), `trivGaussianLocalDep 0 S (0, 0, 0) = 0`. -/
theorem trivGaussianLocalDep_zero_origin (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivGaussianLocalDep 0 S (0, 0, 0) = 0 := by simp [trivGaussianLocalDep_apply]

/-- Oddness of `trivGaussianLocalDep 0 S` under simultaneous sign reflection
`(x, y, z) ↦ (-x, -y, -z)`. -/
theorem trivGaussianLocalDep_zero_neg (S : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) :
    trivGaussianLocalDep 0 S (-x, -y, -z) = -trivGaussianLocalDep 0 S (x, y, z) := by
  have hx : -trivGaussianCondMeanX 0 S (-y, -z) = trivGaussianCondMeanX 0 S (y, z) := by
    simp only [trivGaussianCondMeanX_apply, PiLp.zero_apply]; ring
  have hy : -trivGaussianCondMeanY 0 S (-x, -z) = trivGaussianCondMeanY 0 S (x, z) := by
    simp only [trivGaussianCondMeanY_apply, PiLp.zero_apply]; ring
  have hz : -trivGaussianCondMeanZ 0 S (-x, -y) = trivGaussianCondMeanZ 0 S (x, y) := by
    simp only [trivGaussianCondMeanZ_apply, PiLp.zero_apply]; ring
  simp only [trivGaussianLocalDep_apply, PiLp.zero_apply, zero_sub, hx, hy, hz, neg_div,
    trivLocalDepAux_def, neg_sq]; ring

/-- **Pointwise counterexample to `|H(x, y, z)| ≤ 1` on `paperCovMatrix2`**: at `(-2, 0, -3)`,
`trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3)` strictly exceeds `1`
(specifically `(553 / 120) / (√(277 / 81) * √2 * √(185 / 64)) > 1`, since
`51245 / 2592 < 305809 / 14400`). -/
theorem one_lt_trivGaussianLocalDep_paperCovMatrix2_neg_two_zero_neg_three :
    1 < trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3) := by
  rw [trivGaussianLocalDep_apply, trivGaussianCondMeanX_paperCovMatrix2_zero_neg_three,
    trivGaussianCondMeanY_paperCovMatrix2_neg_two_neg_three,
    trivGaussianCondMeanZ_paperCovMatrix2_neg_two_zero]
  simp only [PiLp.zero_apply, paperCovMatrix2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sqrt_one, mul_one, div_one,
    trivLocalDepAux_def]
  let D := √(1 + ((0 - -(14 / 9 : ℝ))) ^ 2) * √(1 + ((0 - -(1 : ℝ))) ^ 2) *
    √(1 + ((0 - -(11 / 8 : ℝ))) ^ 2)
  have hD_pos : 0 < D := by positivity
  have hD_sq : D ^ 2 = 51245 / 2592 := by
    dsimp only [D]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num
  have hnum : (0 : ℝ) + (0 - -(14 / 9)) * (4 / 5) + (0 - -1) * (2 / 5) +
      (0 - -(11 / 8)) * (3 / 5) + (0 - -(14 / 9)) * (0 - -1) * (0 - -(11 / 8)) = 553 / 120 := by
    norm_num
  change 1 < ((0 : ℝ) + (0 - -(14 / 9)) * (4 / 5) + (0 - -1) * (2 / 5) +
    (0 - -(11 / 8)) * (3 / 5) + (0 - -(14 / 9)) * (0 - -1) * (0 - -(11 / 8))) / D
  rw [hnum, one_lt_div hD_pos, ← Real.sqrt_sq hD_pos.le, hD_sq,
    show (553 / 120 : ℝ) = √((553 / 120 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Lebesgue-a.e. refutation of `|H(x, y, z)| ≤ 1`** on `multivariateGaussian 0 paperCovMatrix2`:
it is false that `|trivLocalDep X Y Z (multivariateGaussian 0 paperCovMatrix2) p| ≤ 1` for
Lebesgue-almost-every `p : ℝ × ℝ × ℝ`. -/
theorem not_ae_volume_abs_trivLocalDep_paperCovMatrix2_le_one :
    ¬ (∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)),
      |trivLocalDep (fun v ↦ v 0) (fun v ↦ v 1) (fun v ↦ v 2)
        (multivariateGaussian 0 paperCovMatrix2) p| ≤ 1) := by
  intro hbad
  have hae : (fun p : ℝ × ℝ × ℝ ↦ max |trivGaussianLocalDep 0 paperCovMatrix2 p| 1) =ᵐ[volume]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [trivLocalDep_multivariateGaussian_ae_eq 0 posDef_paperCovMatrix2, hbad]
      with p hp hle
    rw [← hp, max_eq_right hle]
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ max |trivGaussianLocalDep 0 paperCovMatrix2 p| 1) :=
    (continuous_trivGaussianLocalDep 0 paperCovMatrix2).abs.max continuous_const
  have heval := congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae)
    (-2, 0, -3)
  have hle1 : |trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3)| ≤ 1 :=
    (le_max_left _ 1).trans heval.le
  linarith [le_abs_self (trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3)),
    one_lt_trivGaussianLocalDep_paperCovMatrix2_neg_two_zero_neg_three]

/-- **Gaussian-law a.e. refutation of `|H(x, y, z)| ≤ 1`** on
`multivariateGaussian 0 paperCovMatrix2`: it is false that
`|trivLocalDep X Y Z (multivariateGaussian 0 paperCovMatrix2) (v 0, v 1, v 2)| ≤ 1` for
`multivariateGaussian 0 paperCovMatrix2`-almost-every `v`. -/
theorem not_ae_gaussian_abs_trivLocalDep_paperCovMatrix2_le_one :
    ¬ (∀ᵐ v ∂multivariateGaussian 0 paperCovMatrix2,
      |trivLocalDep (fun u ↦ u 0) (fun u ↦ u 1) (fun u ↦ u 2)
        (multivariateGaussian 0 paperCovMatrix2) (v 0, v 1, v 2)| ≤ 1) := by
  intro hbad
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))
  have hψ_apply (v : EuclideanSpace ℝ (Fin 3)) : ψ v = (v 0, v 1, v 2) := by
    simp only [ψ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  have hmp : MeasurePreserving ψ volume volume := by
    have hmp2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
      (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
    rw [← Measure.volume_eq_prod ℝ (Fin 2 → ℝ), ← Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hmp2
    exact hmp2.comp ((measurePreserving_piFinSuccAbove
      (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0).comp (PiLp.volume_preserving_ofLp (Fin 3)))
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) paperCovMatrix2
  have hP_with : P = (volume : Measure (EuclideanSpace ℝ (Fin 3))).withDensity
      fun v ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0 paperCovMatrix2 v) := by
    rw [show P = multivariateGaussian 0 paperCovMatrix2 from rfl,
      TauCeti.Probability.multivariateGaussian_eq_withDensity posDef_paperCovMatrix2 0]
    exact withDensity_congr_ae (.of_forall fun v ↦
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 paperCovMatrix2) v)
  have hP_ac_vol : P ≪ volume := by rw [hP_with]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac_P : (volume : Measure (EuclideanSpace ℝ (Fin 3))) ≪ P := by
    rw [hP_with]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 paperCovMatrix2).aemeasurable
      (.of_forall fun v ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos
        posDef_paperCovMatrix2.det_pos 0 v)
  have hqmp : QuasiMeasurePreserving ψ P volume :=
    ⟨ψ.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply ψ.measurable hs]
      exact hP_ac_vol (by rwa [← hmp.map_eq, Measure.map_apply ψ.measurable hs] at h0)⟩
  have hae_P := hqmp.ae_eq_comp (trivLocalDep_multivariateGaussian_ae_eq 0 posDef_paperCovMatrix2)
  have hae_max_P : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      max |trivGaussianLocalDep 0 paperCovMatrix2 (v 0, v 1, v 2)| 1) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_P, hbad] with v hv hle
    simp only [Function.comp_apply, hψ_apply] at hv
    rw [← hv, max_eq_right hle]
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
      max |trivGaussianLocalDep 0 paperCovMatrix2 (v 0, v 1, v 2)| 1) :=
    ((continuous_trivGaussianLocalDep 0 paperCovMatrix2).comp (by fun_prop)).abs.max
      continuous_const
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, 0, -3]
  have hv₀ : (v₀ 0, v₀ 1, v₀ 2) = (-2, 0, -3) := by simp [v₀]
  have heval := congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).mp
    (hvol_ac_P.ae_eq hae_max_P)) v₀
  dsimp only at heval; rw [hv₀] at heval
  have hle1 : |trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3)| ≤ 1 :=
    (le_max_left _ 1).trans heval.le
  linarith [le_abs_self (trivGaussianLocalDep 0 paperCovMatrix2 (-2, 0, -3)),
    one_lt_trivGaussianLocalDep_paperCovMatrix2_neg_two_zero_neg_three]

end TrivariateGaussian

/-! ### 4. Verified Benchmarks on `paperCovMatrix1` -/

section TrivariateBenchmarks

private lemma neg_div_sqrt_mem_Ioo {N D a b : ℝ} (hN : 0 < N) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hlo : a ^ 2 * D < N ^ 2) (hhi : N ^ 2 < b ^ 2 * D) :
    -(N / √D) ∈ Set.Ioo (-b) (-a) := by
  have hsD : 0 < √D := Real.sqrt_pos.mpr hD
  have hsqD : √D ^ 2 = D := Real.sq_sqrt hD.le
  have halt : a < N / √D := by
    rw [lt_div_iff₀ hsD, ← Real.sqrt_sq (mul_nonneg ha.le hsD.le), mul_pow, hsqD,
      ← Real.sqrt_sq hN.le]
    exact Real.sqrt_lt_sqrt (by positivity) hlo
  have hblt : N / √D < b := by
    rw [div_lt_iff₀ hsD, ← Real.sqrt_sq hN.le, ← Real.sqrt_sq (mul_nonneg hb.le hsD.le),
      mul_pow, hsqD]
    exact Real.sqrt_lt_sqrt (by positivity) hhi
  exact ⟨by linarith, by linarith⟩

private lemma trivGaussianLocalDep_paperCovMatrix1_eq (x y z : ℝ) :
    trivGaussianLocalDep 0 paperCovMatrix1 (x, y, z) =
      (-((2 / 15) * x + (1 / 3) * y) * (1 / 2) +
        -((19 / 42) * y + (5 / 42) * z) * (2 / 5) +
        -((38 / 91) * x + (25 / 91) * z) * (3 / 10) +
        (-((2 / 15) * x + (1 / 3) * y)) * (-((19 / 42) * y + (5 / 42) * z)) *
          (-((38 / 91) * x + (25 / 91) * z))) /
      (√(1 + ((2 / 15) * x + (1 / 3) * y) ^ 2) *
        √(1 + ((19 / 42) * y + (5 / 42) * z) ^ 2) *
        √(1 + ((38 / 91) * x + (25 / 91) * z) ^ 2)) := by
  rw [trivGaussianLocalDep_apply, trivGaussianCondMeanX_paperCovMatrix1,
    trivGaussianCondMeanY_paperCovMatrix1, trivGaussianCondMeanZ_paperCovMatrix1]
  simp only [PiLp.zero_apply, paperCovMatrix1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sqrt_one, mul_one, div_one,
    zero_sub, trivLocalDepAux_def, neg_sq]
  congr 1; ring

private lemma sqrt_mul_three_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    √(a₁ / b₁ ^ 2) * √(a₂ / b₂ ^ 2) * √(a₃ / b₃ ^ 2) = √(a₁ * a₂ * a₃) / (b₁ * b₂ * b₃) := by
  rw [Real.sqrt_div ha₁, Real.sqrt_div ha₂, Real.sqrt_div ha₃,
    Real.sqrt_sq hb₁, Real.sqrt_sq hb₂, Real.sqrt_sq hb₃,
    div_mul_div_comm, div_mul_div_comm, ← Real.sqrt_mul ha₁, ← Real.sqrt_mul (mul_nonneg ha₁ ha₂)]

/-- Exact benchmark value at `(0, 0, 0)` on `paperCovMatrix1`:
`trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 0) = 0`. -/
theorem trivGaussianLocalDep_paperCovMatrix1_zero :
    trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 0) = 0 :=
  trivGaussianLocalDep_zero_origin paperCovMatrix1

/-- Verified benchmark enclosure at `(0, 0, 1)` on `paperCovMatrix1`:
`trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 1) = -497 / √15932834 ∈ (-0.1246, -0.1244)`. -/
theorem trivGaussianLocalDep_paperCovMatrix1_001_mem_Ioo :
    trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 1) = -(497 / √15932834) ∧
      trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 1) ∈ Set.Ioo (-0.1246) (-0.1244) := by
  have heq : trivGaussianLocalDep 0 paperCovMatrix1 (0, 0, 1) = -(497 / √15932834) := by
    rw [trivGaussianLocalDep_paperCovMatrix1_eq]
    have hnum : -((2 / 15 : ℝ) * 0 + 1 / 3 * 0) * (1 / 2) +
        -(19 / 42 * 0 + 5 / 42 * 1) * (2 / 5) + -(38 / 91 * 0 + 25 / 91 * 1) * (3 / 10) +
        -((2 / 15) * 0 + 1 / 3 * 0) * -(19 / 42 * 0 + 5 / 42 * 1) *
          -(38 / 91 * 0 + 25 / 91 * 1) = -(71 / 546) := by norm_num
    have hd : √(1 + ((2 / 15 : ℝ) * 0 + 1 / 3 * 0) ^ 2) *
        √(1 + (19 / 42 * 0 + 5 / 42 * 1) ^ 2) *
        √(1 + (38 / 91 * 0 + 25 / 91 * 1) ^ 2) = √15932834 / 3822 := by
      rw [show (1 : ℝ) + ((2 / 15) * 0 + 1 / 3 * 0) ^ 2 = 1 / 1 ^ 2 by norm_num,
        show (1 : ℝ) + (19 / 42 * 0 + 5 / 42 * 1) ^ 2 = 1789 / 42 ^ 2 by norm_num,
        show (1 : ℝ) + (38 / 91 * 0 + 25 / 91 * 1) ^ 2 = 8906 / 91 ^ 2 by norm_num,
        sqrt_mul_three_eq (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]; norm_num
    rw [hnum, hd]; have hs : √(15932834 : ℝ) ≠ 0 := by positivity
    field_simp [hs]; ring
  refine ⟨heq, heq ▸ neg_div_sqrt_mem_Ioo ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- Verified benchmark enclosure at `(0, 1, 0)` on `paperCovMatrix1`:
`trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 0) = -219 / √531250 ∈ (-0.3006, -0.3004)`. -/
theorem trivGaussianLocalDep_paperCovMatrix1_010_mem_Ioo :
    trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 0) = -(219 / √531250) ∧
      trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 0) ∈ Set.Ioo (-0.3006) (-0.3004) := by
  have heq : trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 0) = -(219 / √531250) := by
    rw [trivGaussianLocalDep_paperCovMatrix1_eq]
    have hnum : -((2 / 15 : ℝ) * 0 + 1 / 3 * 1) * (1 / 2) +
        -(19 / 42 * 1 + 5 / 42 * 0) * (2 / 5) + -(38 / 91 * 0 + 25 / 91 * 0) * (3 / 10) +
        -((2 / 15) * 0 + 1 / 3 * 1) * -(19 / 42 * 1 + 5 / 42 * 0) *
          -(38 / 91 * 0 + 25 / 91 * 0) = -(73 / 210) := by norm_num
    have hd : √(1 + ((2 / 15 : ℝ) * 0 + 1 / 3 * 1) ^ 2) *
        √(1 + (19 / 42 * 1 + 5 / 42 * 0) ^ 2) *
        √(1 + (38 / 91 * 0 + 25 / 91 * 0) ^ 2) = √531250 / 630 := by
      rw [show (1 : ℝ) + ((2 / 15) * 0 + 1 / 3 * 1) ^ 2 = 10 / 3 ^ 2 by norm_num,
        show (1 : ℝ) + (19 / 42 * 1 + 5 / 42 * 0) ^ 2 = 53125 / 210 ^ 2 by norm_num,
        show (1 : ℝ) + (38 / 91 * 0 + 25 / 91 * 0) ^ 2 = 1 / 1 ^ 2 by norm_num,
        sqrt_mul_three_eq (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]; norm_num
    rw [hnum, hd]; have hs : √(531250 : ℝ) ≠ 0 := by positivity
    field_simp [hs]; ring
  refine ⟨heq, heq ▸ neg_div_sqrt_mem_Ioo ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- Verified benchmark enclosure at `(0, 1, 1)` on `paperCovMatrix1`:
`trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 1) = -2532 / √36180625 ∈ (-0.4210, -0.4208)`. -/
theorem trivGaussianLocalDep_paperCovMatrix1_011_mem_Ioo :
    trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 1) = -(2532 / √36180625) ∧
      trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 1) ∈ Set.Ioo (-0.4210) (-0.4208) := by
  have heq : trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 1) = -(2532 / √36180625) := by
    rw [trivGaussianLocalDep_paperCovMatrix1_eq]
    have hnum : -((2 / 15 : ℝ) * 0 + 1 / 3 * 1) * (1 / 2) +
        -(19 / 42 * 1 + 5 / 42 * 1) * (2 / 5) + -(38 / 91 * 0 + 25 / 91 * 1) * (3 / 10) +
        -((2 / 15) * 0 + 1 / 3 * 1) * -(19 / 42 * 1 + 5 / 42 * 1) *
          -(38 / 91 * 0 + 25 / 91 * 1) = -(1688 / 3185) := by norm_num
    have hd : √(1 + ((2 / 15 : ℝ) * 0 + 1 / 3 * 1) ^ 2) *
        √(1 + (19 / 42 * 1 + 5 / 42 * 1) ^ 2) *
        √(1 + (38 / 91 * 0 + 25 / 91 * 1) ^ 2) = √36180625 / 4777.5 := by
      rw [show (1 : ℝ) + ((2 / 15) * 0 + 1 / 3 * 1) ^ 2 = 10 / 3 ^ 2 by norm_num,
        show (1 : ℝ) + (19 / 42 * 1 + 5 / 42 * 1) ^ 2 = 65 / 7 ^ 2 by norm_num,
        show (1 : ℝ) + (38 / 91 * 0 + 25 / 91 * 1) ^ 2 = 55662.5 / 227.5 ^ 2 by norm_num,
        sqrt_mul_three_eq (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]; norm_num
    rw [hnum, hd]; have hs : √(36180625 : ℝ) ≠ 0 := by positivity
    field_simp [hs]; norm_num
  refine ⟨heq, heq ▸ neg_div_sqrt_mem_Ioo ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- **Oddness and strict positivity at `(0, -1, -20)` on `paperCovMatrix1`**:
`trivGaussianLocalDep 0 paperCovMatrix1 (0, -1, -20)` equals
`-trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 20)` and is strictly positive. -/
theorem trivGaussianLocalDep_paperCovMatrix1_0_neg1_neg20 :
    trivGaussianLocalDep 0 paperCovMatrix1 (0, -1, -20) =
        -trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 20) ∧
      0 < trivGaussianLocalDep 0 paperCovMatrix1 (0, -1, -20) := by
  have hodd : trivGaussianLocalDep 0 paperCovMatrix1 (0, -1, -20) =
      -trivGaussianLocalDep 0 paperCovMatrix1 (0, 1, 20) := by
    simpa using trivGaussianLocalDep_zero_neg paperCovMatrix1 0 1 20
  refine ⟨hodd, ?_⟩
  rw [hodd, trivGaussianLocalDep_paperCovMatrix1_eq, ← neg_div]
  exact div_pos (by norm_num) (by positivity)

end TrivariateBenchmarks

end Papers.arxiv_2411_05512
