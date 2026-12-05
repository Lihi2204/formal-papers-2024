module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Quantile

/-!
# Closed-Form Gaussian Mixture CVaR and Low-Rank Quadratic Taylor Sampling

Analytic truncated-normal call-option expectations, closed-form Gaussian and Gaussian-mixture
linear Taylor CVaR identities, the repaired standard-normal sampling equivalence and moment
identities for low-rank quadratic Taylor approximations, and genuine-carrier counterexamples to
the literal sampling formula.

## Main declarations

* `Papers.«arxiv-2408.06615».callPriceMeasure_gaussianReal`,
  `Papers.«arxiv-2408.06615».measureReal_Ioi_valueAtRisk_gaussianReal`,
  `Papers.«arxiv-2408.06615».expectedShortfall_gaussianReal`,
  `Papers.«arxiv-2408.06615».rvExpectedShortfall_linearTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».rvExpectedShortfall_linearTaylorApprox_multivariateGaussian`:
  exact Gaussian excess-loss / call payoff formula and closed-form linear Taylor CVaR on Hilbert
  and Euclidean spaces.
* `Papers.«arxiv-2408.06615».mixtureTaylorCVaR_linearTaylorApprox_eq_expectedShortfall`,
  `Papers.«arxiv-2408.06615».sum_weights_measureReal_Ioi_valueAtRisk_gaussianMixtureMeasure`,
  `Papers.«arxiv-2408.06615».mixtureTaylorCVaR_linearTaylorApprox_eq_closedForm`:
  pushforward equivalence, VaR tail equation, and closed-form linear Gaussian mixture CVaR on
  Euclidean spaces (with `hilbertGaussian` Hilbert-space counterparts
  `..._hilbertGaussian_eq_expectedShortfall` and `..._hilbertGaussian_eq_closedForm`).
* `Papers.«arxiv-2408.06615».orthonormal_inv_sqrt_of_inv_orthonormal`,
  `Papers.«arxiv-2408.06615».matrixPrecondHessian_eigenvector_of_genEigenpair`,
  `Papers.«arxiv-2408.06615».sub_sum_inner_sq_nonneg_of_inv_orthonormal`:
  generalized Hessian eigenproblem equivalence and nonnegativity of residual linear variance.
* `Papers.«arxiv-2408.06615».map_lowRankQuadTaylorApprox_multivariateGaussian_eq`,
  `Papers.«arxiv-2408.06615».integral_lowRankQuadTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».variance_lowRankQuadTaylorApprox_multivariateGaussian`:
  repaired $(r_{\mathcal{H}} + 1)$-dimensional standard-normal sampling equivalence and moments.
* `Papers.«arxiv-2408.06615».exists_counterexample_literal_lowRank_radical_neg_and_law_ne`,
  `Papers.«arxiv-2408.06615».exists_counterexample_literal_lowRank_missing_half_law_ne`:
  smooth $C^3$ counterexamples on $\mathbb{R}^2$ to the literal sampling display.

## Source correspondence

* `taylorgm_main.tex` Section 2.1 (`\label{eq:hessian_ghep}`, lines 151–158), Section 3.1
  (lines 290–387, eq. `(3.9)`, `\label{eq:cvar_lin_mix_min}`, `\label{eq:cvar_lin_mix}`), and
  `appendix_low_rank_quad.tex` (Appendix A, lines 1–77) of `arXiv:2408.06615v1`.

## Formalization notes

* In `taylorgm_main.tex` Section 3.1.1 (low-rank sampling display at lines 320–324) and
  `appendix_low_rank_quad.tex` lines 69 and 73–75, the transcribed low-rank quadratic sampling
  display omits the square on $\langle g, \phi_j \rangle_{\mathcal{M}}$ inside the square root
  (present at `appendix_low_rank_quad.tex:63`) and the factor $1/2$ on $\lambda_j y_j^2$ (present
  at `appendix_low_rank_quad.tex:46`). See `Papers/arxiv-2408.06615/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Section 3: Truncated normal call option and closed-form Gaussian / mixture CVaR -/

section GaussianCVaR

private lemma setIntegral_id_Ioi_gaussianReal_zero_one (c : ℝ) :
    ∫ z in Set.Ioi c, z ∂gaussianReal 0 1 = (√(2 * π))⁻¹ * Real.exp (-c ^ 2 / 2) := by
  have hind : ∫ z in Set.Ioi c, z ∂gaussianReal 0 1 =
      ∫ z, (Set.Ioi c).indicator (fun x : ℝ ↦ x) z ∂gaussianReal 0 1 :=
    (integral_indicator measurableSet_Ioi).symm
  rw [hind, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • (Set.Ioi c).indicator (fun x : ℝ ↦ x) z) =
      (Set.Ioi c).indicator (fun z : ℝ ↦ gaussianPDFReal 0 1 z * z) := by
    ext z; by_cases hz : z ∈ Set.Ioi c <;> simp [hz]
  rw [heq, integral_indicator measurableSet_Ioi]
  let F : ℝ → ℝ := fun z ↦ -(√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2)
  have hderiv : ∀ z ∈ Set.Ici c, HasDerivAt F (gaussianPDFReal 0 1 z * z) z := fun z _ ↦ by
    refine (((hasDerivAt_pow 2 z).fun_neg.div_const 2).exp.const_mul (-(√(2 * π))⁻¹)).congr_deriv ?_
    rw [congrFun (gaussianPDFReal_def 0 1) z]
    simp only [NNReal.coe_one, mul_one, sub_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hint_all : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * z) volume := by
    have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (TauCeti.integrable_pow_gaussianReal 0 1 1).congr (.of_forall fun z ↦ by simp)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hid
    simpa using hid
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ -z ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const
        (by norm_num : (0 : ℝ) < 2)
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(√(2 * π))⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_all.integrableOn htend]; simp [F]

private lemma callPriceMeasure_gaussianReal_zero_one (c : ℝ) :
    callPriceMeasure (gaussianReal 0 1) c =
      (√(2 * π))⁻¹ * Real.exp (-c ^ 2 / 2) - c * (gaussianReal 0 1).real (Set.Ioi c) := by
  rw [callPriceMeasure_apply]
  have hind : (fun y : ℝ ↦ callPayoff c y) = (Set.Ioi c).indicator (fun y ↦ y - c) := by
    ext y; by_cases hy : c < y
    · simp [Set.mem_Ioi.mpr hy, hy.le]
    · simp [Set.mem_Ioi, hy, le_of_not_gt hy]
  have hid_int : IntegrableOn (fun y : ℝ ↦ y) (Set.Ioi c) (gaussianReal 0 1) :=
    ((TauCeti.integrable_pow_gaussianReal 0 1 1).congr (.of_forall fun z ↦ by simp)).integrableOn
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_sub hid_int (integrable_const c).integrableOn,
    setIntegral_id_Ioi_gaussianReal_zero_one, setIntegral_const, smul_eq_mul]; ring

/-- Closed-form call-option expectation $\mathbb{E}[(X - \gamma)^+]$ for a normal distribution
$X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$. -/
theorem callPriceMeasure_gaussianReal (μ γ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    callPriceMeasure (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) γ =
      σ / √(2 * π) * Real.exp (-(γ - μ) ^ 2 / (2 * σ ^ 2)) +
        (μ - γ) * (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi γ) := by
  set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) = gaussianReal μ v := by
    have hcomp : (fun z : ℝ ↦ μ + σ * z) = (μ + ·) ∘ (σ * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]; simp [v]
  let c := (γ - μ) / σ
  conv_lhs => rw [← hmap, callPriceMeasure_apply, integral_map (by fun_prop)
    (lipschitzWith_one_callPayoff_right γ).continuous.aestronglyMeasurable]
  have hpay (z : ℝ) : callPayoff γ (μ + σ * z) = σ * callPayoff c z := by
    simp only [callPayoff_apply]
    have hsub : μ + σ * z - γ = σ * (z - c) := by dsimp [c]; field_simp; ring
    rw [hsub, mul_max_of_nonneg (z - c) 0 hσ.le, mul_zero]
  simp_rw [hpay]
  rw [integral_const_mul, ← callPriceMeasure_apply, callPriceMeasure_gaussianReal_zero_one]
  have htail : (gaussianReal 0 1).real (Set.Ioi c) = (gaussianReal μ v).real (Set.Ioi γ) := by
    rw [← hmap]; simp only [measureReal_def]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 2; ext z; simp only [Set.mem_preimage, Set.mem_Ioi, c, div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  have hexp : -c ^ 2 / 2 = -(γ - μ) ^ 2 / (2 * σ ^ 2) := by dsimp [c]; field_simp
  have hpi : √(2 * π) ≠ 0 := by positivity
  rw [htail, hexp]; dsimp [c]; field_simp [hσ.ne', hpi]; ring

private lemma measureReal_Ioi_valueAtRisk_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ν.real (Set.Ioi (valueAtRisk ν α)) = 1 - α := by
  rw [valueAtRisk_apply]
  set t := ν.quantile α
  have hcdf : cdf ν t = α := Measure.cdf_quantile_of_noAtoms ν hα.1 hα.2
  rw [cdf_eq_real] at hcdf
  have hunion : ν.real (Set.Iic t ∪ Set.Ioi t) = ν.real (Set.Iic t) + ν.real (Set.Ioi t) :=
    measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  rw [Set.Iic_union_Ioi, probReal_univ, hcdf] at hunion; linarith

/-- For $\alpha \in (0, 1)$ and $\sigma > 0$, the upper tail probability of
$\mathcal{N}(\mu, \sigma^2)$ above its $\alpha$-Value-at-Risk equals $1 - \alpha$. -/
theorem measureReal_Ioi_valueAtRisk_gaussianReal (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).real
        (Set.Ioi (valueAtRisk (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) α)) = 1 - α := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h; exact (pow_pos hσ 2).ne' (congrArg NNReal.toReal h)
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  exact measureReal_Ioi_valueAtRisk_of_noAtoms _ hα

/-- Closed-form conditional value-at-risk (expected shortfall) of a normal distribution
$\mathcal{N}(\mu, \sigma^2)$ for $\alpha \in (0, 1)$ and $\sigma > 0$. -/
theorem expectedShortfall_gaussianReal (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))
    expectedShortfall ν α =
      μ + (1 - α)⁻¹ * (σ / √(2 * π)) * Real.exp (-(valueAtRisk ν α - μ) ^ 2 / (2 * σ ^ 2)) := by
  intro ν
  have hid : Integrable id ν :=
    (TauCeti.integrable_pow_gaussianReal μ _ 1).congr (.of_forall fun x ↦ by simp)
  rw [← rockafellarUryasevObj_valueAtRisk hid hα, rockafellarUryasevObj_eq_add_callPriceMeasure,
    callPriceMeasure_gaussianReal μ _ hσ, measureReal_Ioi_valueAtRisk_gaussianReal μ hσ hα]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [h1α]; ring

end GaussianCVaR

section LinearMixtureCVaR

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Under $\nu = \mathcal{N}(\bar{m}, \mathcal{C})$ with positive semidefinite $\mathcal{C}$, the
law of the linear Taylor approximation $Q_{\mathrm{lin}}(m) = Q(\bar{m}) + \langle g, m - \bar{m}
\rangle$ is the univariate Gaussian $\mathcal{N}(Q(\bar{m}), \langle g, \mathcal{C} g \rangle)$. -/
theorem map_linearTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian mBar C).map (linearTaylorApprox Q mBar g) =
      gaussianReal (Q mBar) (⟪g, Matrix.toEuclideanLin C g⟫).toNNReal := by
  set ν := multivariateGaussian mBar C
  have hgl : HasGaussianLaw (fun m ↦ ⟪g, m⟫) ν :=
    (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun (innerSL ℝ g)
  have hmean : ν[fun m ↦ ⟪g, m⟫] = ⟪g, mBar⟫ := by
    change ∫ m, (innerSL ℝ g) m ∂ν = ⟪g, mBar⟫
    rw [(innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, innerSL_apply_apply]
  have hvar : Var[fun m ↦ ⟪g, m⟫; ν] = ⟪g, Matrix.toEuclideanLin C g⟫ := by
    rw [← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id g g,
      covarianceBilin_multivariateGaussian hC, ← Matrix.inner_toEuclideanCLM,
      Matrix.toEuclideanCLM_apply]
  have hcomp : linearTaylorApprox Q mBar g =
      (fun y : ℝ ↦ (Q mBar - ⟪g, mBar⟫) + y) ∘ fun m ↦ ⟪g, m⟫ := by
    ext m; simp only [Function.comp_apply, linearTaylorApprox_apply, inner_sub_right]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hgl.map_eq_gaussianReal, hmean, hvar,
    gaussianReal_map_const_add]
  congr 1; ring

/-- Closed-form random-variable expected shortfall of `linearTaylorApprox Q mBar g` under
`multivariateGaussian mBar C` when the linear standard deviation $\sigma > 0$ satisfies
$\sigma^2 = \langle g, \mathcal{C} g \rangle$. -/
theorem rvExpectedShortfall_linearTaylorApprox_multivariateGaussian
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {σ α : ℝ} (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = ⟪g, Matrix.toEuclideanLin C g⟫) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := multivariateGaussian mBar C
    let tStar := rvValueAtRisk ν α (linearTaylorApprox Q mBar g)
    rvExpectedShortfall ν α (linearTaylorApprox Q mBar g) =
      Q mBar + (1 - α)⁻¹ * (σ / √(2 * π)) * Real.exp (-(tStar - Q mBar) ^ 2 / (2 * σ ^ 2)) := by
  intro ν tStar
  have hv : (⟪g, Matrix.toEuclideanLin C g⟫).toNNReal = .mk (σ ^ 2) (sq_nonneg σ) := by
    ext; simp [← hσ_sq, sq_nonneg σ]
  rw [rvExpectedShortfall_apply, map_linearTaylorApprox_multivariateGaussian Q mBar g hC, hv]
  have ht : tStar = valueAtRisk (gaussianReal (Q mBar) (.mk (σ ^ 2) (sq_nonneg σ))) α := by
    dsimp [tStar]
    rw [rvValueAtRisk_apply, map_linearTaylorApprox_multivariateGaussian Q mBar g hC, hv]
  rw [ht]; exact expectedShortfall_gaussianReal (Q mBar) hσ hα

private lemma integrable_max_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - t) 0) (gaussianReal μ v) :=
  (integrable_callPayoff_of_integrable_id
    ((TauCeti.integrable_pow_gaussianReal μ v 1).congr (.of_forall fun x ↦ by simp)) t).congr
    (.of_forall fun x ↦ callPayoff_apply t x)

/-- The Rockafellar–Uryasev variational objective for the linear Gaussian mixture Taylor CVaR
estimator coincides with `rockafellarUryasevObj` of the induced 1D Gaussian mixture
$\sum_i w_i \mathcal{N}(Q(\bar{m}_i), \langle g_i, \mathcal{C}_i g_i \rangle)$. -/
theorem mixtureTaylorCVaRObj_linearTaylorApprox_eq (α : ℝ) (w : StdSimplex ℝ≥0 κ)
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι) {C : κ → Matrix ι ι ℝ}
    (hC : ∀ i, 0 < w.weights i → (C i).PosSemidef) (t : ℝ) :
    mixtureTaylorCVaRObj α w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) t =
      rockafellarUryasevObj (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫).toNNReal)) α t := by
  have hint_mix : Integrable (fun x : ℝ ↦ max (x - t) 0)
      (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫).toNNReal)) :=
    TauCeti.Probability.integrable_gaussianMixtureMeasure_iff.mpr fun _ _ ↦
      integrable_max_sub_gaussianReal _ _ t
  rw [mixtureTaylorCVaRObj_apply, rockafellarUryasevObj_apply,
    TauCeti.Probability.integral_gaussianMixtureMeasure hint_mix]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · have hcont : Continuous (fun x : ℝ ↦ max (x - t) 0) := by fun_prop
    have hlin : Continuous (linearTaylorApprox Q (mBar i) (g i)) := by
      rw [linearTaylorApprox_def]; fun_prop
    rw [← integral_map hlin.aemeasurable hcont.aestronglyMeasurable,
      map_linearTaylorApprox_multivariateGaussian Q (mBar i) (g i) (hC i hw_pos)]

/-- For $\alpha \in (0, 1)$, the linear Gaussian mixture Taylor CVaR estimator equals the expected
shortfall of the induced 1D Gaussian mixture $\sum_i w_i \mathcal{N}(Q(\bar{m}_i), \sigma_i^2)$. -/
theorem mixtureTaylorCVaR_linearTaylorApprox_eq_expectedShortfall {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : κ → EuclideanSpace ℝ ι) {C : κ → Matrix ι ι ℝ}
    (hC : ∀ i, 0 < w.weights i → (C i).PosSemidef) :
    mixtureTaylorCVaR α w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      expectedShortfall (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫).toNNReal)) α := by
  set μ_mix := TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
    (fun i ↦ (⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫).toNNReal)
  have hobj := funext (mixtureTaylorCVaRObj_linearTaylorApprox_eq α w Q mBar g hC)
  have hid : Integrable id μ_mix :=
    (TauCeti.Probability.integrable_pow_gaussianMixtureMeasure w _ _ 1).congr
      (.of_forall fun x ↦ by simp)
  have hleast := isLeast_range_rockafellarUryasevObj hid hα
  rw [mixtureTaylorCVaR_def, hobj]
  exact le_antisymm (csInf_le hleast.bddBelow hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2)

/-- First-order quantile optimality identity $\sum_i w_i \mathbb{P}[X_i > t^*] = 1 - \alpha$ at
$t^* = \mathrm{VaR}_\alpha(\nu_{\mathrm{mix}})$ for any 1D Gaussian mixture whose positively
weighted components have nonzero variance. -/
theorem sum_weights_measureReal_Ioi_valueAtRisk_gaussianMixtureMeasure {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (m : κ → ℝ) {v : κ → ℝ≥0}
    (hv : ∀ i, 0 < w.weights i → v i ≠ 0) :
    let μ_mix := TauCeti.Probability.gaussianMixtureMeasure w m v
    ∑ i, (w.weights i : ℝ) * (gaussianReal (m i) (v i)).real (Set.Ioi (valueAtRisk μ_mix α)) =
      1 - α := by
  intro μ_mix
  have := TauCeti.Probability.nullSingletonClass_gaussianMixtureMeasure (p := w) (m := m) hv
  rw [← measureReal_Ioi_valueAtRisk_of_noAtoms μ_mix hα]
  have hind (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (s : Set ℝ) (hs : MeasurableSet s) :
      μ₀.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind μ_mix _ measurableSet_Ioi, TauCeti.Probability.integral_gaussianMixtureMeasure
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, ← hind _ _ measurableSet_Ioi]).symm

/-- Closed-form linear Gaussian mixture Taylor CVaR formula in terms of the mixture Value-at-Risk
$t^* = \mathrm{VaR}_\alpha(\nu_{\mathrm{mix}})$ and component standard deviations $\sigma_i > 0$. -/
theorem mixtureTaylorCVaR_linearTaylorApprox_eq_closedForm {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (w : StdSimplex ℝ≥0 κ) (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι)
    {C : κ → Matrix ι ι ℝ} (hC : ∀ i, 0 < w.weights i → (C i).PosSemidef)
    {σ : κ → ℝ} (hσ : ∀ i, 0 < w.weights i → 0 < σ i)
    (hσ_sq : ∀ i, 0 < w.weights i → (σ i) ^ 2 = ⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫) :
    let v_lin : κ → ℝ≥0 := fun i ↦ (⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫).toNNReal
    let tStar := valueAtRisk (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
      v_lin) α
    mixtureTaylorCVaR α w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      tStar + (1 - α)⁻¹ * ∑ i, (w.weights i : ℝ) *
        (σ i / √(2 * π) * Real.exp (-(tStar - Q (mBar i)) ^ 2 / (2 * (σ i) ^ 2)) +
          (Q (mBar i) - tStar) *
            (gaussianReal (Q (mBar i)) (.mk ((σ i) ^ 2) (sq_nonneg _))).real (Set.Ioi tStar)) := by
  intro v_lin tStar
  set μ_mix := TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i)) v_lin
  have hid : Integrable id μ_mix :=
    (TauCeti.Probability.integrable_pow_gaussianMixtureMeasure w _ _ 1).congr
      (.of_forall fun x ↦ by simp)
  rw [mixtureTaylorCVaR_linearTaylorApprox_eq_expectedShortfall hα w Q mBar g hC,
    ← rockafellarUryasevObj_valueAtRisk hid hα,
    ← mixtureTaylorCVaRObj_linearTaylorApprox_eq α w Q mBar g hC tStar, mixtureTaylorCVaRObj_apply]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · have hcont : Continuous (fun x : ℝ ↦ max (x - tStar) 0) := by fun_prop
    have hlin : Continuous (linearTaylorApprox Q (mBar i) (g i)) := by
      rw [linearTaylorApprox_def]; fun_prop
    have hv_eq : v_lin i = .mk ((σ i) ^ 2) (sq_nonneg _) := by
      ext; simp [v_lin, ← hσ_sq i hw_pos, sq_nonneg (σ i)]
    rw [← integral_map hlin.aemeasurable hcont.aestronglyMeasurable,
      map_linearTaylorApprox_multivariateGaussian Q (mBar i) (g i) (hC i hw_pos)]
    simp_rw [← callPayoff_apply, ← callPriceMeasure_apply]
    change (w.weights i : ℝ) * callPriceMeasure (gaussianReal (Q (mBar i)) (v_lin i)) tStar = _
    rw [hv_eq, callPriceMeasure_gaussianReal (Q (mBar i)) tStar (hσ i hw_pos)]

end LinearMixtureCVaR

section HilbertLinearMixtureCVaR

variable {κ M : Type*} [Fintype κ] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Under a separable Hilbert-space Gaussian measure $\nu = \mathcal{N}(\bar{m}, \mathcal{C})$
with positive trace-class covariance $\mathcal{C}$, the law of $Q_{\mathrm{lin}}(m) = Q(\bar{m})
+ \langle g, m - \bar{m} \rangle$ is the univariate Gaussian $\mathcal{N}(Q(\bar{m}),
\langle g, \mathcal{C} g \rangle)$. -/
theorem map_linearTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    (hilbertGaussian mBar C).map (linearTaylorApprox Q mBar g) =
      gaussianReal (Q mBar) (⟪g, C g⟫).toNNReal := by
  set ν := hilbertGaussian mBar C
  have hgl : HasGaussianLaw (fun m ↦ ⟪g, m⟫) ν :=
    (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun (innerSL ℝ g)
  have hmean : ν[fun m ↦ ⟪g, m⟫] = ⟪g, mBar⟫ := by
    change ∫ m, (innerSL ℝ g) m ∂ν = ⟪g, mBar⟫
    rw [(innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
      integral_hilbertGaussian, innerSL_apply_apply]
  have hvar : Var[fun m ↦ ⟪g, m⟫; ν] = ⟪g, C g⟫ := by
    rw [← covariance_self (Continuous.aemeasurable (by fun_prop : Continuous fun m : M ↦ ⟪g, m⟫)),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id g g,
      ← inner_centeredCovarianceOperator,
      centeredCovarianceOperator_hilbertGaussian mBar hpos htc, real_inner_comm]
  have hcomp : linearTaylorApprox Q mBar g =
      (fun y : ℝ ↦ (Q mBar - ⟪g, mBar⟫) + y) ∘ fun m ↦ ⟪g, m⟫ := by
    ext m; simp only [Function.comp_apply, linearTaylorApprox_apply, inner_sub_right]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hgl.map_eq_gaussianReal, hmean, hvar,
    gaussianReal_map_const_add]
  congr 1; ring

/-- Closed-form random-variable expected shortfall of `linearTaylorApprox Q mBar g` under
`hilbertGaussian mBar C` when $\sigma > 0$ satisfies $\sigma^2 = \langle g, \mathcal{C} g
\rangle$. -/
theorem rvExpectedShortfall_linearTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {σ α : ℝ} (hσ : 0 < σ) (hσ_sq : σ ^ 2 = ⟪g, C g⟫) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := hilbertGaussian mBar C
    let tStar := rvValueAtRisk ν α (linearTaylorApprox Q mBar g)
    rvExpectedShortfall ν α (linearTaylorApprox Q mBar g) =
      Q mBar + (1 - α)⁻¹ * (σ / √(2 * π)) * Real.exp (-(tStar - Q mBar) ^ 2 / (2 * σ ^ 2)) := by
  intro ν tStar
  have hv : (⟪g, C g⟫).toNNReal = .mk (σ ^ 2) (sq_nonneg σ) := by
    ext; simp [← hσ_sq, sq_nonneg σ]
  rw [rvExpectedShortfall_apply, map_linearTaylorApprox_hilbertGaussian Q mBar g hpos htc, hv]
  have ht : tStar = valueAtRisk (gaussianReal (Q mBar) (.mk (σ ^ 2) (sq_nonneg σ))) α := by
    dsimp [tStar]
    rw [rvValueAtRisk_apply, map_linearTaylorApprox_hilbertGaussian Q mBar g hpos htc, hv]
  rw [ht]; exact expectedShortfall_gaussianReal (Q mBar) hσ hα

/-- On a separable Hilbert space $M$, the Rockafellar–Uryasev variational objective for the linear
Gaussian mixture Taylor CVaR estimator coincides with `rockafellarUryasevObj` of the induced 1D
Gaussian mixture $\sum_i w_i \mathcal{N}(Q(\bar{m}_i), \langle g_i, \mathcal{C}_i g_i \rangle)$.
-/
theorem mixtureTaylorCVaRObj_linearTaylorApprox_hilbertGaussian_eq (α : ℝ)
    (w : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar g : κ → M) {C : κ → M →L[ℝ] M}
    (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (t : ℝ) :
    mixtureTaylorCVaRObj α w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) t =
      rockafellarUryasevObj (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, C i (g i)⟫).toNNReal)) α t := by
  have hint_mix : Integrable (fun x : ℝ ↦ max (x - t) 0)
      (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, C i (g i)⟫).toNNReal)) :=
    TauCeti.Probability.integrable_gaussianMixtureMeasure_iff.mpr fun _ _ ↦
      integrable_max_sub_gaussianReal _ _ t
  rw [mixtureTaylorCVaRObj_apply, rockafellarUryasevObj_apply,
    TauCeti.Probability.integral_gaussianMixtureMeasure hint_mix]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · have hcont : Continuous (fun x : ℝ ↦ max (x - t) 0) := by fun_prop
    have hlin : Continuous (linearTaylorApprox Q (mBar i) (g i)) := by
      rw [linearTaylorApprox_def]; fun_prop
    rw [← integral_map hlin.aemeasurable hcont.aestronglyMeasurable,
      map_linearTaylorApprox_hilbertGaussian Q (mBar i) (g i) (hpos i hw_pos) (htc i hw_pos)]

/-- For $\alpha \in (0, 1)$ on a separable Hilbert space $M$, the linear Gaussian mixture Taylor
CVaR estimator equals `expectedShortfall` of the induced 1D Gaussian mixture
$\sum_i w_i \mathcal{N}(Q(\bar{m}_i), \langle g_i, \mathcal{C}_i g_i \rangle)$. -/
theorem mixtureTaylorCVaR_linearTaylorApprox_hilbertGaussian_eq_expectedShortfall {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar g : κ → M)
    {C : κ → M →L[ℝ] M} (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    mixtureTaylorCVaR α w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      expectedShortfall (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
        (fun i ↦ (⟪g i, C i (g i)⟫).toNNReal)) α := by
  set μ_mix := TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
    (fun i ↦ (⟪g i, C i (g i)⟫).toNNReal)
  have hobj := funext
    (mixtureTaylorCVaRObj_linearTaylorApprox_hilbertGaussian_eq α w Q mBar g hpos htc)
  have hid : Integrable id μ_mix :=
    (TauCeti.Probability.integrable_pow_gaussianMixtureMeasure w _ _ 1).congr
      (.of_forall fun x ↦ by simp)
  have hleast := isLeast_range_rockafellarUryasevObj hid hα
  rw [mixtureTaylorCVaR_def, hobj]
  exact le_antisymm (csInf_le hleast.bddBelow hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2)

/-- Closed-form linear Gaussian mixture Taylor CVaR formula on a separable Hilbert space $M$ in
terms of the mixture Value-at-Risk $t^* = \mathrm{VaR}_\alpha(\nu_{\mathrm{mix}})$ and
component standard deviations $\sigma_i > 0$. -/
theorem mixtureTaylorCVaR_linearTaylorApprox_hilbertGaussian_eq_closedForm {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar g : κ → M)
    {C : κ → M →L[ℝ] M} (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {σ : κ → ℝ} (hσ : ∀ i, 0 < w.weights i → 0 < σ i)
    (hσ_sq : ∀ i, 0 < w.weights i → (σ i) ^ 2 = ⟪g i, C i (g i)⟫) :
    let v_lin : κ → ℝ≥0 := fun i ↦ (⟪g i, C i (g i)⟫).toNNReal
    let tStar := valueAtRisk (TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i))
      v_lin) α
    mixtureTaylorCVaR α w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      tStar + (1 - α)⁻¹ * ∑ i, (w.weights i : ℝ) *
        (σ i / √(2 * π) * Real.exp (-(tStar - Q (mBar i)) ^ 2 / (2 * (σ i) ^ 2)) +
          (Q (mBar i) - tStar) *
            (gaussianReal (Q (mBar i)) (.mk ((σ i) ^ 2) (sq_nonneg _))).real (Set.Ioi tStar)) := by
  intro v_lin tStar
  set μ_mix := TauCeti.Probability.gaussianMixtureMeasure w (fun i ↦ Q (mBar i)) v_lin
  have hid : Integrable id μ_mix :=
    (TauCeti.Probability.integrable_pow_gaussianMixtureMeasure w _ _ 1).congr
      (.of_forall fun x ↦ by simp)
  rw [mixtureTaylorCVaR_linearTaylorApprox_hilbertGaussian_eq_expectedShortfall
      hα w Q mBar g hpos htc,
    ← rockafellarUryasevObj_valueAtRisk hid hα,
    ← mixtureTaylorCVaRObj_linearTaylorApprox_hilbertGaussian_eq α w Q mBar g hpos htc tStar,
    mixtureTaylorCVaRObj_apply]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · have hcont : Continuous (fun x : ℝ ↦ max (x - tStar) 0) := by fun_prop
    have hlin : Continuous (linearTaylorApprox Q (mBar i) (g i)) := by
      rw [linearTaylorApprox_def]; fun_prop
    have hv_eq : v_lin i = .mk ((σ i) ^ 2) (sq_nonneg _) := by
      ext; simp [v_lin, ← hσ_sq i hw_pos, sq_nonneg (σ i)]
    rw [← integral_map hlin.aemeasurable hcont.aestronglyMeasurable,
      map_linearTaylorApprox_hilbertGaussian Q (mBar i) (g i) (hpos i hw_pos) (htc i hw_pos)]
    simp_rw [← callPayoff_apply, ← callPriceMeasure_apply]
    change (w.weights i : ℝ) * callPriceMeasure (gaussianReal (Q (mBar i)) (v_lin i)) tStar = _
    rw [hv_eq, callPriceMeasure_gaussianReal (Q (mBar i)) tStar (hσ i hw_pos)]

end HilbertLinearMixtureCVaR

/-! ### Appendix A: Low-rank quadratic Taylor sampling and genuine-carrier counterexamples -/

section LowRankSampling

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {rH : ℕ}

private lemma sqrt_mul_inv_sqrt_self {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    CFC.sqrt C * (CFC.sqrt C)⁻¹ = 1 ∧ (CFC.sqrt C)⁻¹ * CFC.sqrt C = 1 ∧
      C⁻¹ = (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ ∧ ((CFC.sqrt C)⁻¹)ᵀ = (CFC.sqrt C)⁻¹ := by
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hdet_ne : (CFC.sqrt C).det ≠ 0 := fun hz ↦
    hC.det_pos.ne' (by rw [← hsq, Matrix.det_mul, hz, zero_mul])
  have hu : IsUnit (CFC.sqrt C).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hinv : C⁻¹ = (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ := by simpa using hC.inv_sub_eq_conjugate 0
  have hsc : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    simpa [Matrix.star_eq_conjTranspose] using (CFC.sqrt_nonneg C).star_eq
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, hinv,
    by rw [Matrix.transpose_nonsing_inv, hsc]⟩

private lemma isSelfAdjoint_inv_sqrt {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)⁻¹) := by
  have hherm : ((CFC.sqrt C)⁻¹).IsHermitian := by
    simpa [Matrix.IsHermitian] using (sqrt_mul_inv_sqrt_self hC).2.2.2
  exact hherm.isSelfAdjoint.map _

/-- If $\phi_1, \dots, \phi_{r_{\mathcal{H}}}$ are $\mathcal{C}^{-1}$-orthonormal for positive
definite $\mathcal{C}$, then the whitened directions $\psi_j = \mathcal{C}^{-1/2} \phi_j$ form an
orthonormal family in $\mathbb{R}^n$. -/
theorem orthonormal_inv_sqrt_of_inv_orthonormal {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : Fin rH → EuclideanSpace ℝ ι}
    (hφ : ∀ i j : Fin rH, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) :
    Orthonormal ℝ (fun j : Fin rH ↦ Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ (φ j)) := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [← Matrix.toEuclideanCLM_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, (isSelfAdjoint_inv_sqrt hC).adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    ← (sqrt_mul_inv_sqrt_self hC).2.2.1, Matrix.toEuclideanCLM_apply]
  exact hφ i j

/-- Generalized eigenpairs $H_2 \phi_j = \lambda_j \mathcal{C}^{-1} \phi_j$ transform under
$\psi_j = \mathcal{C}^{-1/2} \phi_j$ into ordinary eigenpairs $\mathcal{H} \psi_j = \lambda_j
\psi_j$ of `matrixPrecondHessian C H2`. -/
theorem matrixPrecondHessian_eigenvector_of_genEigenpair {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (H2 : Matrix ι ι ℝ) {lam : Fin rH → ℝ} {φ : Fin rH → EuclideanSpace ℝ ι} (j : Fin rH)
    (heig : Matrix.toEuclideanLin H2 (φ j) = lam j • Matrix.toEuclideanLin C⁻¹ (φ j)) :
    let ψ := Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ (φ j)
    Matrix.toEuclideanLin (matrixPrecondHessian C H2) ψ = lam j • ψ := by
  intro ψ
  obtain ⟨hmul1, _, hinv, _⟩ := sqrt_mul_inv_sqrt_self hC
  have hφ_eq : Matrix.toEuclideanLin (CFC.sqrt C) ψ = φ j := by
    dsimp [ψ]
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmul1, map_one,
      one_apply_eq_self]
  rw [matrixPrecondHessian_def, ← Matrix.toEuclideanCLM_apply, map_mul, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [Matrix.toEuclideanCLM_apply]
  rw [hφ_eq, heig, map_smul, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hinv,
    ← Matrix.mul_assoc, hmul1, Matrix.one_mul, Matrix.toEuclideanCLM_apply]

/-- Nonnegativity of the residual linear variance $\langle g, \mathcal{C} g \rangle -
\sum_{j=1}^{r_{\mathcal{H}}} \langle g, \phi_j \rangle^2 \ge 0$ for any
$\mathcal{C}^{-1}$-orthonormal family $\phi$ and positive definite $\mathcal{C}$. -/
theorem sub_sum_inner_sq_nonneg_of_inv_orthonormal (g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {φ : Fin rH → EuclideanSpace ℝ ι}
    (hφ : ∀ i j : Fin rH, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) :
    0 ≤ ⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2 := by
  let ψ : Fin rH → EuclideanSpace ℝ ι := fun j ↦ Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ (φ j)
  have horth : Orthonormal ℝ ψ := orthonormal_inv_sqrt_of_inv_orthonormal hC hφ
  let x := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g
  have hsymm : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) :=
    (CFC.sqrt_nonneg C).isSelfAdjoint.map _
  have hbessel := horth.sum_inner_products_le (s := Finset.univ) x
  have hx_sq : ‖x‖ ^ 2 = ⟪g, Matrix.toEuclideanLin C g⟫ := by
    rw [← real_inner_self_eq_norm_sq]; dsimp [x]
    rw [← ContinuousLinearMap.adjoint_inner_right, hsymm.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg, Matrix.toEuclideanCLM_apply]
  have hinn (j : Fin rH) : ‖⟪ψ j, x⟫‖ ^ 2 = ⟪g, φ j⟫ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]; dsimp [x, ψ]
    rw [← Matrix.toEuclideanCLM_apply (CFC.sqrt C)⁻¹, ← ContinuousLinearMap.adjoint_inner_right,
      hsymm.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      (sqrt_mul_inv_sqrt_self hC).1, map_one, one_apply_eq_self]
  simp_rw [hinn, hx_sq] at hbessel; linarith

private lemma map_sum_mul_pi_gaussianReal {m : ℕ} (c : Fin m → ℝ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun z : Fin m → ℝ ↦ ∑ k, c k * z k) =
      gaussianReal 0 (.mk (∑ k, (c k) ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
  have hcomp : (fun z : Fin m → ℝ ↦ ∑ k, c k * z k) = (innerSL ℝ v) ∘ WithLp.toLp 2 := by
    ext z; simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hgl : HasGaussianLaw (innerSL ℝ v) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (IsGaussian.hasGaussianLaw_id).map (innerSL ℝ v)
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian (ι := Fin m),
    hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]
  congr 1; ext
  simp [Real.coe_toNNReal', EuclideanSpace.norm_eq, v, Real.sq_sqrt (Finset.sum_nonneg
    fun _ _ ↦ sq_nonneg _), Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- Repaired distributional equivalence for low-rank quadratic Taylor sampling: under
$m \sim \mathcal{N}(\bar{m}, \mathcal{C})$ with positive definite $\mathcal{C}$ and
$\mathcal{C}^{-1}$-orthonormal $\phi_1, \dots, \phi_{r_{\mathcal{H}}}$, the law of
`lowRankQuadTaylorApprox` equals the law of `lowRankQuadSampleRV` applied to $r_{\mathcal{H}} + 1$
independent standard normal random variables. -/
theorem map_lowRankQuadTaylorApprox_multivariateGaussian_eq
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (lam : Fin rH → ℝ)
    {φ : Fin rH → EuclideanSpace ℝ ι}
    (hφ : ∀ i j : Fin rH, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) :
    (multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q mBar g C lam φ) =
      (Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1).map
        (lowRankQuadSampleRV Q mBar g C lam φ) := by
  obtain ⟨hmul1, _, hinv, _⟩ := sqrt_mul_inv_sqrt_self hC
  let ψ : Fin rH → EuclideanSpace ℝ ι := fun j ↦ Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ (φ j)
  have horth : Orthonormal ℝ ψ := orthonormal_inv_sqrt_of_inv_orthonormal hC hφ
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range ψ)
  let b_perp := stdOrthonormalBasis ℝ Kᗮ
  let m' := Module.finrank ℝ Kᗮ
  let B_vec : Fin m' ⊕ Fin rH → EuclideanSpace ℝ ι :=
    Sum.elim (fun k ↦ (b_perp k : EuclideanSpace ℝ ι)) ψ
  have hB_orth : Orthonormal ℝ B_vec := by
    rw [orthonormal_iff_ite]; rintro (k₁ | j₁) (k₂ | j₂)
    · simpa [B_vec] using orthonormal_iff_ite.mp b_perp.orthonormal k₁ k₂
    · simp only [B_vec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]; exact (b_perp k₁).2 (ψ j₂) (Submodule.subset_span ⟨j₂, rfl⟩)
    · simp only [B_vec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact (b_perp k₂).2 (ψ j₁) (Submodule.subset_span ⟨j₁, rfl⟩)
    · simpa [B_vec] using orthonormal_iff_ite.mp horth j₁ j₂
  have hcard : Fintype.card (Fin m' ⊕ Fin rH) = Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    have hK_dim : Module.finrank ℝ K = rH := by
      simpa [K] using finrank_span_eq_card horth.linearIndependent
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    simp only [Fintype.card_sum, Fintype.card_fin, m']; omega
  let B : OrthonormalBasis (Fin m' ⊕ Fin rH) ℝ (EuclideanSpace ℝ ι) :=
    (basisOfLinearIndependentOfCardEqFinrank' B_vec hB_orth.linearIndependent
      hcard).toOrthonormalBasis (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank'])
  have hB_apply (s : Fin m' ⊕ Fin rH) : B s = B_vec s := by
    simp [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hsymm_sqrt : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) :=
    (CFC.sqrt_nonneg C).isSelfAdjoint.map _
  let xg := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g
  let c_perp : Fin m' → ℝ := fun k ↦ ⟪xg, B (.inl k)⟫
  let ζ₁ : (Fin rH → ℝ) → ℝ := fun z₂ ↦
    Q mBar + ∑ j : Fin rH, (⟪g, φ j⟫ * z₂ j + (1 / 2 : ℝ) * lam j * (z₂ j) ^ 2)
  have hsqrt_ψ (j : Fin rH) : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (ψ j) = φ j := by
    dsimp [ψ]
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, hmul1, map_one, one_apply_eq_self]
  have hg_inr (j : Fin rH) : ⟪xg, B (.inr j)⟫ = ⟪g, φ j⟫ := by
    rw [hB_apply]; dsimp [B_vec, xg]
    rw [← ContinuousLinearMap.adjoint_inner_right, hsymm_sqrt.adjoint_eq, hsqrt_ψ]
  have hquad_inr (j : Fin rH) (z : Fin m' ⊕ Fin rH → ℝ) :
      ⟪Matrix.toEuclideanLin C⁻¹ (φ j),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ s, z s • B s)⟫ = z (.inr j) := by
    rw [← ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)),
      hsymm_sqrt.adjoint_eq, ← Matrix.toEuclideanCLM_apply C⁻¹, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, hinv, ← Matrix.mul_assoc, hmul1, Matrix.one_mul]
    have hψ_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)⁻¹ (φ j) = B (.inr j) := by
      rw [hB_apply]; rfl
    rw [hψ_eq, inner_sum]
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal (.inr j)]
    rw [Finset.sum_eq_single (.inr j)]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let gMap : (Fin m' ⊕ Fin rH → ℝ) → EuclideanSpace ℝ ι := fun z ↦
    mBar + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ s, z s • B s)
  have hmv : multivariateGaussian mBar C =
      (Measure.pi fun _ : Fin m' ⊕ Fin rH ↦ gaussianReal 0 1).map gMap := by
    dsimp only [multivariateGaussian, gMap]
    rw [stdGaussian_eq_map_pi_orthonormalBasis B, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hlhs_fn (z : Fin m' ⊕ Fin rH → ℝ) :
      lowRankQuadTaylorApprox Q mBar g C lam φ (gMap z) =
        (∑ k : Fin m', c_perp k * z (.inl k)) + ζ₁ (fun j ↦ z (.inr j)) := by
    dsimp only [gMap]
    rw [lowRankQuadTaylorApprox_apply, add_sub_cancel_left]
    simp_rw [hquad_inr _ z]
    have hlin : ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ s, z s • B s)⟫ =
        (∑ k : Fin m', c_perp k * z (.inl k)) + ∑ j : Fin rH, ⟪g, φ j⟫ * z (.inr j) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hsymm_sqrt.adjoint_eq, inner_sum,
        Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]; dsimp [c_perp, xg]; ring
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_smul_right]; change z (.inr j) * ⟪xg, B (.inr j)⟫ = _; rw [hg_inr]; ring
    have hsum_j : (∑ j : Fin rH, ⟪g, φ j⟫ * z (.inr j)) +
        (1 / 2 : ℝ) * ∑ j : Fin rH, lam j * z (.inr j) ^ 2 =
        ∑ j : Fin rH, (⟪g, φ j⟫ * z (.inr j) + (1 / 2 : ℝ) * lam j * z (.inr j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]; dsimp only [ζ₁]; linarith [hsum_j]
  let σ' := √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2)
  have hσ'_sq : ∑ k : Fin m', (c_perp k) ^ 2 = σ' ^ 2 := by
    have hparseval := B.sum_sq_inner_left xg
    rw [Fintype.sum_sum_type] at hparseval; simp_rw [hg_inr] at hparseval
    have hxg_sq : ‖xg‖ ^ 2 = ⟪g, Matrix.toEuclideanLin C g⟫ := by
      rw [← real_inner_self_eq_norm_sq]; dsimp [xg]
      rw [← ContinuousLinearMap.adjoint_inner_right, hsymm_sqrt.adjoint_eq,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg, Matrix.toEuclideanCLM_apply]
    rw [Real.sq_sqrt (sub_sum_inner_sq_nonneg_of_inv_orthonormal g hC hφ), ← hxg_sq, ← hparseval]
    dsimp [c_perp]; ring
  let addZeta : ℝ × (Fin rH → ℝ) → ℝ := fun p ↦ p.1 + ζ₁ p.2
  have hadd_meas : Measurable addZeta := by unfold addZeta ζ₁; fun_prop
  have hlhs_eq : (multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q mBar g C lam φ) =
      ((gaussianReal 0 (.mk (σ' ^ 2) (sq_nonneg σ'))).prod
        (Measure.pi fun _ : Fin rH ↦ gaussianReal 0 1)).map addZeta := by
    rw [hmv, Measure.map_map (by rw [lowRankQuadTaylorApprox_def]; fun_prop)
      (by unfold gMap; fun_prop)]
    let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m' ⊕ Fin rH ↦ ℝ)
    have hmp_sum := measurePreserving_sumPiEquivProdPi (fun _ : Fin m' ⊕ Fin rH ↦ gaussianReal 0 1)
    have hcomp1 : (lowRankQuadTaylorApprox Q mBar g C lam φ ∘ gMap) =
        (addZeta ∘ Prod.map (fun z₁ : Fin m' → ℝ ↦ ∑ k, c_perp k * z₁ k) id) ∘ eSum := by
      ext z; dsimp only [Function.comp_apply, eSum]; rw [hlhs_fn]; rfl
    rw [hcomp1, ← Measure.map_map (hadd_meas.comp (by fun_prop)) eSum.measurable, hmp_sum.map_eq,
      ← Measure.map_map hadd_meas (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      map_sum_mul_pi_gaussianReal]
    congr 4
  have hrhs_eq : (Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1).map
      (lowRankQuadSampleRV Q mBar g C lam φ) =
      ((gaussianReal 0 (.mk (σ' ^ 2) (sq_nonneg σ'))).prod
        (Measure.pi fun _ : Fin rH ↦ gaussianReal 0 1)).map addZeta := by
    let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rH + 1) ↦ ℝ) 0
    have hmp_fin := measurePreserving_piFinSuccAbove (fun _ : Fin (rH + 1) ↦ gaussianReal 0 1) 0
    have heFin (y : Fin (rH + 1) → ℝ) : eFin y = (y 0, fun j ↦ y j.succ) := by
      simp [eFin, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero, Fin.tail_def]
    have hcomp2 : lowRankQuadSampleRV Q mBar g C lam φ =
        (addZeta ∘ Prod.map (fun y₀ : ℝ ↦ σ' * y₀) id) ∘ eFin := by
      ext y; simp only [Function.comp_apply, heFin, lowRankQuadSampleRV_apply, addZeta, ζ₁,
        Prod.map_apply, id_eq, σ']; ring
    rw [hcomp2, ← Measure.map_map (hadd_meas.comp (by fun_prop)) eFin.measurable, hmp_fin.map_eq,
      ← Measure.map_map hadd_meas (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      gaussianReal_map_const_mul]; simp
  rw [hlhs_eq, hrhs_eq]

private lemma memLp_linQuad1D (c lam : ℝ) :
    MemLp (fun t : ℝ ↦ c * t + (1 / 2 : ℝ) * lam * t ^ 2) 2 (gaussianReal 0 1) := by
  let q : Polynomial ℝ :=
    Polynomial.C c * Polynomial.X + Polynomial.C ((1 / 2 : ℝ) * lam) * Polynomial.X ^ 2
  exact (TauCeti.memLp_two_eval_gaussianReal 0 1 q).ae_eq (.of_forall fun t ↦ by simp [q])

private lemma integral_linQuad1D (c lam : ℝ) :
    ∫ t : ℝ, (c * t + (1 / 2 : ℝ) * lam * t ^ 2) ∂gaussianReal 0 1 = (1 / 2 : ℝ) * lam := by
  have h1 : Integrable (fun t : ℝ ↦ c * t) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 1).const_mul c |>.congr (.of_forall fun t ↦ by simp)
  have h2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * lam * t ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul ((1 / 2 : ℝ) * lam)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]; simp

private lemma variance_linQuad1D (c lam : ℝ) :
    Var[fun t : ℝ ↦ c * t + (1 / 2 : ℝ) * lam * t ^ 2; gaussianReal 0 1] =
      c ^ 2 + (1 / 2 : ℝ) * lam ^ 2 := by
  have hm3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hm4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hv := variance_eq_sub (memLp_linQuad1D c lam); rw [integral_linQuad1D] at hv
  have h2 : Integrable (fun t : ℝ ↦ c ^ 2 * t ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (c ^ 2)
  have h3 : Integrable (fun t : ℝ ↦ c * lam * t ^ 3) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 3).const_mul (c * lam)
  have h23 : Integrable (fun t : ℝ ↦ c ^ 2 * t ^ 2 + c * lam * t ^ 3) (gaussianReal 0 1) :=
    h2.add h3
  have h4 : Integrable (fun t : ℝ ↦ (1 / 4 : ℝ) * lam ^ 2 * t ^ 4) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul ((1 / 4 : ℝ) * lam ^ 2)
  have hsq (t : ℝ) : ((fun s : ℝ ↦ c * s + (1 / 2 : ℝ) * lam * s ^ 2) ^ 2) t =
      (c ^ 2 * t ^ 2 + c * lam * t ^ 3) + (1 / 4 : ℝ) * lam ^ 2 * t ^ 4 := by
    dsimp [Pi.pow_apply]; ring
  rw [hv]; simp_rw [hsq]; rw [integral_add h23 h4, integral_add h2 h3]
  simp only [integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, hm3, hm4,
    NNReal.coe_one]; ring

/-- Expectation of `lowRankQuadTaylorApprox` under $\mathcal{N}(\bar{m}, \mathcal{C})$ with
positive definite $\mathcal{C}$ and $\mathcal{C}^{-1}$-orthonormal $\phi$:
$\mathbb{E}_{\nu}[Q_{\mathrm{quad},\mathrm{LR}}] = Q(\bar{m}) + \frac{1}{2}\sum_j \lambda_j$. -/
theorem integral_lowRankQuadTaylorApprox_multivariateGaussian
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (lam : Fin rH → ℝ)
    {φ : Fin rH → EuclideanSpace ℝ ι}
    (hφ : ∀ i j : Fin rH, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) :
    ∫ m, lowRankQuadTaylorApprox Q mBar g C lam φ m ∂multivariateGaussian mBar C =
      Q mBar + (1 / 2 : ℝ) * ∑ j : Fin rH, lam j := by
  have hlaw := map_lowRankQuadTaylorApprox_multivariateGaussian_eq Q mBar g hC lam hφ
  have hcont_lr : Continuous (lowRankQuadTaylorApprox Q mBar g C lam φ) := by
    rw [lowRankQuadTaylorApprox_def]; fun_prop
  have hcont_rv : Continuous (lowRankQuadSampleRV Q mBar g C lam φ) := by
    rw [lowRankQuadSampleRV_def]; fun_prop
  calc
    ∫ m, lowRankQuadTaylorApprox Q mBar g C lam φ m ∂multivariateGaussian mBar C
      = ∫ x, x ∂(multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q mBar g C lam φ) :=
        (integral_map hcont_lr.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ y, lowRankQuadSampleRV Q mBar g C lam φ y
          ∂(Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1) := by
        rw [hlaw]; exact integral_map hcont_rv.aemeasurable aestronglyMeasurable_id
    _ = Q mBar + (1 / 2 : ℝ) * ∑ j : Fin rH, lam j := ?_
  let P := Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1
  let σ' := √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2)
  let X : Fin (rH + 1) → ℝ → ℝ :=
    Fin.cases (fun t ↦ σ' * t + (1 / 2 : ℝ) * 0 * t ^ 2)
      (fun j t ↦ ⟪g, φ j⟫ * t + (1 / 2 : ℝ) * lam j * t ^ 2)
  have hX (k : Fin (rH + 1)) : MemLp (X k) 2 (gaussianReal 0 1) := by
    cases k using Fin.cases <;> exact memLp_linQuad1D _ _
  have hrv (y : Fin (rH + 1) → ℝ) :
      lowRankQuadSampleRV Q mBar g C lam φ y = Q mBar + ∑ k : Fin (rH + 1), X k (y k) := by
    rw [lowRankQuadSampleRV_apply, Fin.sum_univ_succ]; simp [X, σ']; ring
  simp_rw [hrv]
  have hf_int (k : Fin (rH + 1)) : Integrable (fun y : Fin (rH + 1) → ℝ ↦ X k (y k)) P :=
    ((hX k).comp_measurePreserving (measurePreserving_eval _ k)).integrable one_le_two
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hf_int k),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ ↦ hf_int k]
  have heval (k : Fin (rH + 1)) : ∫ y, X k (y k) ∂P = ∫ t, X k t ∂gaussianReal 0 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin (rH + 1) ↦ gaussianReal 0 1) k
    have hc : Continuous (X k) := by cases k using Fin.cases <;> dsimp [X] <;> fun_prop
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map (measurable_pi_apply k).aemeasurable hc.aestronglyMeasurable).symm
  simp_rw [heval]; rw [Fin.sum_univ_succ]
  simp only [X, Fin.cases_zero, Fin.cases_succ, integral_linQuad1D]
  simp [← Finset.mul_sum]

/-- Variance of `lowRankQuadTaylorApprox` under $\mathcal{N}(\bar{m}, \mathcal{C})$ with positive
definite $\mathcal{C}$ and $\mathcal{C}^{-1}$-orthonormal $\phi$:
$\mathrm{Var}_{\nu}[Q_{\mathrm{quad},\mathrm{LR}}] = \langle g, \mathcal{C} g \rangle +
\frac{1}{2}\sum_j \lambda_j^2$. -/
theorem variance_lowRankQuadTaylorApprox_multivariateGaussian
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (lam : Fin rH → ℝ)
    {φ : Fin rH → EuclideanSpace ℝ ι}
    (hφ : ∀ i j : Fin rH, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) :
    Var[lowRankQuadTaylorApprox Q mBar g C lam φ; multivariateGaussian mBar C] =
      ⟪g, Matrix.toEuclideanLin C g⟫ + (1 / 2 : ℝ) * ∑ j : Fin rH, (lam j) ^ 2 := by
  have hlaw := map_lowRankQuadTaylorApprox_multivariateGaussian_eq Q mBar g hC lam hφ
  have hcont_lr : Continuous (lowRankQuadTaylorApprox Q mBar g C lam φ) := by
    rw [lowRankQuadTaylorApprox_def]; fun_prop
  have hcont_rv : Continuous (lowRankQuadSampleRV Q mBar g C lam φ) := by
    rw [lowRankQuadSampleRV_def]; fun_prop
  calc
    Var[lowRankQuadTaylorApprox Q mBar g C lam φ; multivariateGaussian mBar C]
      = Var[id; (multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q mBar g C lam φ)] :=
        (variance_map aemeasurable_id hcont_lr.aemeasurable).symm
    _ = Var[lowRankQuadSampleRV Q mBar g C lam φ;
          Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1] := by
        rw [hlaw, variance_map aemeasurable_id hcont_rv.aemeasurable]; rfl
    _ = ⟪g, Matrix.toEuclideanLin C g⟫ + (1 / 2 : ℝ) * ∑ j : Fin rH, (lam j) ^ 2 := ?_
  let σ' := √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2)
  let X : Fin (rH + 1) → ℝ → ℝ :=
    Fin.cases (fun t ↦ σ' * t + (1 / 2 : ℝ) * 0 * t ^ 2)
      (fun j t ↦ ⟪g, φ j⟫ * t + (1 / 2 : ℝ) * lam j * t ^ 2)
  have hX (k : Fin (rH + 1)) : MemLp (X k) 2 (gaussianReal 0 1) := by
    cases k using Fin.cases <;> exact memLp_linQuad1D _ _
  have hsum_mem : MemLp (fun y : Fin (rH + 1) → ℝ ↦ ∑ k, X k (y k)) 2
      (Measure.pi fun _ : Fin (rH + 1) ↦ gaussianReal 0 1) :=
    memLp_finsetSum Finset.univ fun k _ ↦
      (hX k).comp_measurePreserving (measurePreserving_eval _ k)
  have hrv : lowRankQuadSampleRV Q mBar g C lam φ =
      fun y : Fin (rH + 1) → ℝ ↦ Q mBar + ∑ k : Fin (rH + 1), X k (y k) := by
    ext y; rw [lowRankQuadSampleRV_apply, Fin.sum_univ_succ]; simp [X, σ']; ring
  rw [hrv, variance_const_add (hX := hsum_mem.aestronglyMeasurable),
    show (fun y : Fin (rH + 1) → ℝ ↦ ∑ k, X k (y k)) = ∑ k, fun y ↦ X k (y k) by ext; simp,
    variance_sum_pi hX, Fin.sum_univ_succ]
  simp only [X, Fin.cases_zero, Fin.cases_succ, variance_linQuad1D, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Real.sq_sqrt (sub_sum_inner_sq_nonneg_of_inv_orthonormal g hC hφ)]; ring

private lemma e0_inv_orthonormal :
    ∀ i j : Fin 1, ⟪(fun _ : Fin 1 ↦ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) i,
      Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        ((fun _ : Fin 1 ↦ EuclideanSpace.single 0 1) j)⟫ = if i = j then 1 else 0 := by
  intro i j; fin_cases i; fin_cases j; simp

private lemma gradient_and_hessian_innerSL (w : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 3 (fun m ↦ (innerSL ℝ w) m) ∧
      w = gradient (fun m ↦ (innerSL ℝ w) m) 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        TauCeti.hessianOperator (fun m ↦ (innerSL ℝ w) m) 0 := by
  refine ⟨(innerSL ℝ w).contDiff, ?_, ?_⟩
  · apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, (innerSL ℝ w).fderiv, innerSL_apply_apply]
  · ext1 x; apply ext_inner_right ℝ; intro y
    have hfd : fderiv ℝ (fun m ↦ (innerSL ℝ w) m) = fun _ ↦ innerSL ℝ w :=
      funext fun _ ↦ (innerSL ℝ w).fderiv
    rw [TauCeti.inner_hessianOperator_left, hfd, fderiv_const_apply]; simp

/-- Smooth genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` to the un-repaired
sampling formula `lowRankQuadSampleRVLiteral` (omitting the square on $\langle g, \phi_j \rangle$
inside the residual-variance radical): for $C = I_2$, $\bar{m} = 0$, $r_{\mathcal{H}} = 1$,
$\mathcal{C}^{-1}$-orthonormal generalized eigenvector $\phi_0 = e_0$, and $H_2 = 0$
($\lambda_0 = 0$),
(1) for $Q_1(m) = \frac{1}{2} m_0$ ($g_1 = \nabla Q_1(0) = \frac{1}{2} e_0$,
$D^2 Q_1(0) = H_2 = 0$), the literal radical argument is strictly negative ($-1/4 < 0$);
(2) for $Q_2(m) = -m_0$ ($g_2 = \nabla Q_2(0) = -e_0$, $D^2 Q_2(0) = H_2 = 0$), the literal
radical argument is strictly positive ($2 > 0$), yet the pushforward law of
`lowRankQuadSampleRVLiteral` disagrees with that of `lowRankQuadTaylorApprox`. -/
theorem exists_counterexample_literal_lowRank_radical_neg_and_law_ne :
    ∃ (C H2 : Matrix (Fin 2) (Fin 2) ℝ) (mBar g₁ g₂ : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 1 → ℝ) (φ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Q₁ Q₂ : EuclideanSpace ℝ (Fin 2) → ℝ),
      C.PosDef ∧ H2.IsSymm ∧ ContDiff ℝ 3 Q₁ ∧ ContDiff ℝ 3 Q₂ ∧
      g₁ = gradient Q₁ mBar ∧ g₂ = gradient Q₂ mBar ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q₁ mBar ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q₂ mBar ∧
      (∀ i j : Fin 1, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) ∧
      (∀ j : Fin 1, Matrix.toEuclideanLin H2 (φ j) = lam j • Matrix.toEuclideanLin C⁻¹ (φ j)) ∧
      ⟪g₁, Matrix.toEuclideanLin C g₁⟫ - (∑ j : Fin 1, ⟪g₁, φ j⟫) < 0 ∧
      0 < ⟪g₂, Matrix.toEuclideanLin C g₂⟫ - (∑ j : Fin 1, ⟪g₂, φ j⟫) ∧
      (multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q₂ mBar g₂ C lam φ) ≠
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
          (lowRankQuadSampleRVLiteral Q₂ mBar g₂ C lam φ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  let g₂ : EuclideanSpace ℝ (Fin 2) := -e₀
  let Q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦ (innerSL ℝ g₁) m
  let Q₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦ (innerSL ℝ g₂) m
  obtain ⟨hQ₁_cd, hg₁, hH₁⟩ := gradient_and_hessian_innerSL g₁
  obtain ⟨hQ₂_cd, hg₂, hH₂⟩ := gradient_and_hessian_innerSL g₂
  refine ⟨1, 0, 0, g₁, g₂, 0, fun _ ↦ e₀, Q₁, Q₂,
    Matrix.PosDef.one, Matrix.isSymm_zero, hQ₁_cd, hQ₂_cd, hg₁, hg₂, hH₁, hH₂,
    e0_inv_orthonormal, fun j ↦ by fin_cases j; simp,
    ?_, by simp [g₂, e₀], fun heq ↦ ?_⟩
  · simp [g₁, e₀, norm_smul, real_inner_smul_left]; norm_num
  · have hv_lhs : Var[id; (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (lowRankQuadTaylorApprox (rH := 1) Q₂ 0 g₂ 1 0 (fun _ ↦ e₀))] = 1 := by
      rw [variance_map aemeasurable_id (by rw [lowRankQuadTaylorApprox_def]; fun_prop)]
      exact (variance_lowRankQuadTaylorApprox_multivariateGaussian Q₂ 0 g₂
        Matrix.PosDef.one 0 e0_inv_orthonormal).trans (by simp [g₂, e₀])
    have hv_rhs : Var[id; (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
        (lowRankQuadSampleRVLiteral (rH := 1) Q₂ 0 g₂ 1 0 (fun _ ↦ e₀))] = 3 := by
      rw [variance_map aemeasurable_id (by rw [lowRankQuadSampleRVLiteral_def]; fun_prop)]
      let X : Fin 2 → ℝ → ℝ := ![fun t ↦ √2 * t + (1 / 2 : ℝ) * 0 * t ^ 2,
        fun t ↦ (-1 : ℝ) * t + (1 / 2 : ℝ) * 0 * t ^ 2]
      have hX (k : Fin 2) : MemLp (X k) 2 (gaussianReal 0 1) := by
        fin_cases k <;> exact memLp_linQuad1D _ _
      have hfn : (id ∘ lowRankQuadSampleRVLiteral (rH := 1) Q₂ 0 g₂ 1 0 (fun _ ↦ e₀)) =
          ∑ k : Fin 2, fun y : Fin 2 → ℝ ↦ X k (y k) := by
        ext y; simp [lowRankQuadSampleRVLiteral_apply, Fin.sum_univ_two, Q₂, g₂, X, e₀]; norm_num
      rw [hfn, variance_sum_pi hX, Fin.sum_univ_two]
      simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, variance_linQuad1D]; norm_num
    rw [heq] at hv_lhs; linarith

/-- Smooth genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` to the un-repaired
sampling formula `lowRankQuadSampleRVLiteral` (omitting the factor $1/2$ on $\lambda_j y_j^2$):
for $C = I_2$, $\bar{m} = 0$, $Q(m) = m_0^2$ ($g = \nabla Q(0) = 0$ and symmetric Hessian
$H_2 = D^2 Q(0) = \mathrm{diag}(2, 0)$), and generalized eigenpair $(\lambda_0, \phi_0) = (2, e_0)$
satisfying $H_2 \phi_0 = \lambda_0 \mathcal{C}^{-1} \phi_0$, the pushforward law of
`lowRankQuadSampleRVLiteral` disagrees with `lowRankQuadTaylorApprox` (expectations $2$ vs $1$). -/
theorem exists_counterexample_literal_lowRank_missing_half_law_ne :
    ∃ (C H2 : Matrix (Fin 2) (Fin 2) ℝ) (mBar g : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 1 → ℝ) (φ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ),
      C.PosDef ∧ H2.IsSymm ∧ ContDiff ℝ 3 Q ∧
      g = gradient Q mBar ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q mBar ∧
      (∀ i j : Fin 1, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) ∧
      (∀ j : Fin 1, Matrix.toEuclideanLin H2 (φ j) = lam j • Matrix.toEuclideanLin C⁻¹ (φ j)) ∧
      (multivariateGaussian mBar C).map (lowRankQuadTaylorApprox Q mBar g C lam φ) ≠
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
          (lowRankQuadSampleRVLiteral Q mBar g C lam φ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦ L m * L m
  let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    L.smulRight ((2 : ℝ) • L)
  have hQ_fderiv : fderiv ℝ Q = M := by
    ext1 m
    have hfd : HasFDerivAt Q ((L m) • L + (L m) • L) m :=
      (L.hasFDerivAt (x := m)).mul (L.hasFDerivAt (x := m))
    rw [hfd.fderiv]; ext y; simp [M]; ring
  have hg0 : (0 : EuclideanSpace ℝ (Fin 2)) = gradient Q 0 := by
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hQ_fderiv]; simp [M]
  have hH2_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q 0 := by
    ext1 x; apply ext_inner_right ℝ; intro y
    rw [TauCeti.inner_hessianOperator_left, hQ_fderiv, M.fderiv]
    simp [M, L, e₀, H2, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    ring
  refine ⟨1, H2, 0, 0, fun _ ↦ 2, fun _ ↦ e₀, Q,
    Matrix.PosDef.one, Matrix.isSymm_diagonal _, L.contDiff.mul L.contDiff, hg0, hH2_eq,
    e0_inv_orthonormal, ?_, fun heq ↦ ?_⟩
  · intro j; fin_cases j; ext k; fin_cases k <;> simp [H2, e₀, Matrix.mulVec_diagonal]
  · have hcont_lr : Continuous (lowRankQuadTaylorApprox (rH := 1) Q 0 0 1
        (fun _ ↦ 2) (fun _ ↦ e₀)) := by rw [lowRankQuadTaylorApprox_def]; fun_prop
    have hcont_lit : Continuous (lowRankQuadSampleRVLiteral (rH := 1) Q 0 0 1
        (fun _ ↦ 2) (fun _ ↦ e₀)) := by rw [lowRankQuadSampleRVLiteral_def]; fun_prop
    have hm_lhs : (∫ x, id x ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (lowRankQuadTaylorApprox (rH := 1) Q 0 0 1 (fun _ ↦ 2) (fun _ ↦ e₀))) = 1 := by
      rw [integral_map hcont_lr.aemeasurable aestronglyMeasurable_id]
      exact (integral_lowRankQuadTaylorApprox_multivariateGaussian Q 0 0 Matrix.PosDef.one _
        e0_inv_orthonormal).trans (by simp [Q, L])
    have hm_rhs : (∫ x, id x ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
        (lowRankQuadSampleRVLiteral (rH := 1) Q 0 0 1 (fun _ ↦ 2) (fun _ ↦ e₀))) = 2 := by
      rw [integral_map hcont_lit.aemeasurable aestronglyMeasurable_id]
      let fq : ℝ → ℝ := fun t ↦ (0 : ℝ) * t + (1 / 2 : ℝ) * 4 * t ^ 2
      have hfn : (fun y : Fin 2 → ℝ ↦
          id (lowRankQuadSampleRVLiteral (rH := 1) Q 0 0 1 (fun _ ↦ 2) (fun _ ↦ e₀) y)) =
          fun y : Fin 2 → ℝ ↦ fq (y 1) := by
        ext y; simp [fq, Q, L, lowRankQuadSampleRVLiteral_apply]; norm_num
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1
      have hcq : Continuous fq := by fun_prop
      simp_rw [hfn]
      rw [← integral_map (measurable_pi_apply 1).aemeasurable hcq.aestronglyMeasurable,
        hmp.map_eq, integral_linQuad1D]; norm_num
    rw [heq] at hm_lhs; linarith

end LowRankSampling

end Papers.arxiv_2408_06615
