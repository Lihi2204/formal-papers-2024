module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2402_06112.Defs
public import TauCeti.Probability.Distributions.FisherSnedecor.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Nested Normal-Linear Models and One-Way ANOVA Intrinsic Bayes Factor Bounds

Formalization of nested normal-linear models under $\pi(\boldsymbol{\theta}_i, \sigma \mid A_i)
= c_i \sigma^{-(1 + q_i)}$, exact multivariate Gaussian and inverse-power-$\sigma$ marginal
integrals, the $F$-statistic identity, and one-way ANOVA under Full Jeffreys, Reference, and
Modified Jeffreys priors for `arXiv:2402.06112`.

## Main declarations

- **Nested normal-linear models**: `rss`, `olsObjective_eq_rss_add_quad`, `rss_le_of_colSpan_le`,
  `fStatistic`, `rss_ratio_eq_one_add_fStatistic`, `linearModelLik`, `linearModelMarginal`,
  `linearModelLik_eq_mul_multivariateGaussianPDFReal`, `integral_linearModelLik_theta`,
  `linearModelMarginal_eq`, `linearModel_bf01_eq`, `linearModel_bf01_conjugateLimit_eq`,
  `linearModel_trained_bf_matched`, `linearModelMarginal_gamma_erratum`,
  `linearModel_bf01_fourPi_erratum`.
- **One-way ANOVA design & RSS**: `anovaDesign₀`, `anovaDesign₁`, `groupSize`, `sum_groupSize`,
  `gramMatrix_anovaDesign₀`, `anovaDesign₀_det`, `gramMatrix_anovaDesign₁`, `anovaDesign₁_det`,
  `anovaDesign₀_injective`, `anovaDesign₁_injective`, `anovaDesign_nested`,
  `rss_anovaDesign₁_le_anovaDesign₀`, `IsAnovaMTS`, `exists_isAnovaMTS`, `anovaMTS_det₁`,
  `anovaMTS_det_ratio_sqrt`, `rss_anovaDesign₀`, `rss_anovaDesign₁` (stated directly on canonical
  `ProbabilityTheory.sampleMean` and `ProbabilityTheory.finsetSampleMean`),
  `anovaProperMTS`, `exists_anovaMTS_sample_rss_eq`, `sSup_anovaMTS_rss_ratio_rpow_eq_one`.
- **ANOVA Spiegelhalter--Smith & IBF bounds**: `anovaGSSA10`, `anovaGESSA10`, `anovaGESSA01`,
  `anovaSSBF01`, `anovaSSBF01OfPValue`, `anovaGSSA10_matched_eq`, `anovaGESSA10_matched_eq`,
  `anovaGESSA10_fullJeffreys_eq`, `anovaGESSA01_fullJeffreys_eq_rss`,
  `anovaGESSA01_fullJeffreys_eq_fStatistic`, `anovaGESSA01_fullJeffreys_max_erratum`,
  `anovaGSSA10_fullJeffreys_eq_rss`, `anovaGSSA10_fullJeffreys_eq_fStatistic`,
  `anovaGSSA10_fullJeffreys_eq_inv_anovaSSBF01`, `tendsto_anovaSSBF01OfPValue_nhdsGT_zero`,
  `anova_referencePrior_bf10_eq`, `anovaMTS_referencePrior_bf01_eq`,
  `anova_referencePrior_trained_bf10_erratum`, `anova_referencePrior_unbounded`,
  `anova_referencePrior_not_bddAbove`, `anovaGESSA10_modifiedJeffreys_eq`,
  `anovaGSSA10_modifiedJeffreys_eq_rss`, `anovaGSSA10_modifiedJeffreys_eq_fStatistic`.

## Source correspondence

From `Paper_2024.tex` (`arXiv:2402.06112`):
- Chapter 7, §7.2 (lines 1393--1464): nested normal-linear models, conjugate-limit Bayes factor
  (Eq. `\eqref{generallmbf}`, line 1410), $F$-statistic identity (lines 1413--1417), multivariate
  Gaussian and inverse-power-$\sigma$ marginals (lines 1429--1442), and matched-exponent trained
  Bayes factor (lines 1455--1464, Eq. `\eqref{BFGSS}`).
- Chapter 7, §7.3 (lines 1468--1554): one-way ANOVA Gram matrices and determinants (lines
  1501--1529), Spiegelhalter--Smith Bayes factor and Fisher--Snedecor p-value calibration (lines
  1537--1542), and general ANOVA SS bounds $B_{10}^{GSSA}$ / $B_{10}^{GESSA}$ (lines 1549--1552).
- Chapter 7, §7.3.1 (lines 1556--1576): Full Jeffreys prior ($q_0 = 1, q_1 = m$) empirical and
  theoretical bounds and equivalence with $B_{01}^{SS}$.
- Chapter 7, §7.3.2 (lines 1578--1584): Reference prior ($q_0 = q_1 = 0$) unboundedness and
  non-existence of the theoretical SS/IBF bound for $m \ge 2$.
- Chapter 7, §7.3.3 (lines 1585--1595): Modified Jeffreys prior ($q_0 = 0, q_1 = m - 1$) empirical
  and theoretical bounds in RSS and $F$-statistic forms.

## Source discrepancies

- Chapter 7, §7.2 (lines 1436, 1439, 1442): the change-of-variables Jacobian $\eta^{-3/2}$ yields
  $\Gamma((n - p_i + q_i)/2)$ rather than $\Gamma((n - p_i + q_i + 3)/2)$
  (`linearModelMarginal_gamma_erratum`, `linearModelMarginal_eq`).
- Chapter 7, §7.2 (lines 1447, 1451): $B^N_{01}$ carries $\pi^{(p_0 - p_1)/2} 2^{(q_0 - q_1)/2}$
  times $\Gamma((n - p_0 + q_0)/2) / \Gamma((n - p_1 + q_1)/2)$, not $\sqrt{(4\pi)^{p_0 - p_1}}$
  (`linearModel_bf01_fourPi_erratum`, `linearModel_bf01_eq`).
- Chapter 7, §7.3.1 (line 1562): $B_{01}^{GESSA_{FJP}}$ in $F$-statistic form takes $\min_\ell$,
  not $\max_\ell$ (`anovaGESSA01_fullJeffreys_max_erratum`,
  `anovaGESSA01_fullJeffreys_eq_fStatistic`).
- Chapter 7, §7.3.2 (line 1580): the boxed Reference-prior formula has RSS exponents $n - 1$ and
  $n - m$, retains $R_1(\mathbf{y}(\ell))$, and retains the non-canceling Gamma ratio
  (`anova_referencePrior_trained_bf10_erratum`, `anova_referencePrior_bf10_eq`,
  `anovaMTS_referencePrior_bf01_eq`). See `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Finset Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2402_06112

/-! ### Private Integral Helpers -/

private lemma integral_multivariateGaussianPDFReal_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have hlaw : multivariateGaussian m S =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S x) := by
    rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def]
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m S x) ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlaw, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))
      (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

private lemma integral_rpow_neg_add_one_mul_exp_Ioi {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * exp (-β / σ ^ 2) =
      (1 / 2) * Real.Gamma a / β ^ a := by
  have h1 : (∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * exp (-β / σ ^ 2)) =
      (1 / 2 : ℝ) * ∫ σ in Ioi (0 : ℝ), (|(-2 : ℝ)| * σ ^ ((-2 : ℝ) - 1)) •
        ((σ ^ (-2 : ℝ)) ^ (a - 1) * exp (-(β * σ ^ (-2 : ℝ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    have hmul : σ ^ ((-2 : ℝ) - 1) * σ ^ (-2 * (a - 1)) = σ ^ (-(2 * a + 1)) := by
      rw [← Real.rpow_add hσ]; congr 1; ring
    simp only [smul_eq_mul, show |(-2 : ℝ)| = 2 by norm_num, (Real.rpow_mul hσ.le _ _).symm]
    rw [show σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ by rw [Real.rpow_neg hσ.le, Real.rpow_two],
      show -(β * (σ ^ 2)⁻¹) = -β / σ ^ 2 by ring, ← hmul]; ring
  rw [h1, integral_comp_rpow_Ioi (g := fun y ↦ y ^ (a - 1) * exp (-(β * y)))
    (p := (-2 : ℝ)) (by norm_num), Real.integral_rpow_mul_exp_neg_mul_Ioi ha hβ,
    Real.div_rpow zero_le_one hβ.le, Real.one_rpow]; ring

/-! ### Section 7.2: Two Nested Normal-Linear Models -/

section NestedLinearModels
variable {n n₀₁ p p₀ p₁ : ℕ}

/-- Residual sum of squares $R(A, \mathbf{y}) = \|\mathbf{y} - A\hat{\boldsymbol{\theta}}\|^2$. -/
def rss (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  olsObjective A y (multipleOlsEstimate A y)

/-- Quadratic decomposition around `multipleOlsEstimate A y` for full-rank `A`. -/
theorem olsObjective_eq_rss_add_quad {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) (y : Fin n → ℝ) (θ : Fin p → ℝ) :
    olsObjective A y θ = rss A y + dotProduct (θ - multipleOlsEstimate A y)
      (gramMatrix A *ᵥ (θ - multipleOlsEstimate A y)) := by
  rw [rss, olsObjective_eq_add_of_normalEq
    (gramMatrix_mulVec_multipleOlsEstimate ((isUnit_det_gramMatrix_iff_injective A).mpr hA) y) θ,
    dotProduct_gramMatrix_mulVec]

/-- Nested-model monotonicity: $\mathrm{col}(A_0) \subseteq \mathrm{col}(A_1)$ with $A_1$ full
rank implies $R_1(\mathbf{y}) \le R_0(\mathbf{y})$. -/
theorem rss_le_of_colSpan_le {A₀ : Matrix (Fin n) (Fin p₀) ℝ} {A₁ : Matrix (Fin n) (Fin p₁) ℝ}
    (hnest : ∀ θ₀, ∃ θ₁, A₀ *ᵥ θ₀ = A₁ *ᵥ θ₁) (hA₁ : Function.Injective A₁.mulVec)
    (y : Fin n → ℝ) : rss A₁ y ≤ rss A₀ y := by
  obtain ⟨θ₁, hθ₁⟩ := hnest (multipleOlsEstimate A₀ y)
  calc rss A₁ y ≤ olsObjective A₁ y θ₁ :=
        olsObjective_multipleOlsEstimate_le ((isUnit_det_gramMatrix_iff_injective A₁).mpr hA₁) y θ₁
    _ = rss A₀ y := by simp only [rss, olsObjective_def, hθ₁]

/-- Classical $F$-statistic for nested normal-linear models with $p_0 < p_1 < n$. -/
def fStatistic (p₀ p₁ n : ℕ) (R₀ R₁ : ℝ) : ℝ :=
  ((R₀ - R₁) / ((p₁ : ℝ) - p₀)) / (R₁ / ((n : ℝ) - p₁))

/-- Exact identity $R_0 / R_1 = 1 + \frac{p_1 - p_0}{n - p_1} F$ relating the RSS ratio to the
$F$-statistic. -/
theorem rss_ratio_eq_one_add_fStatistic (hp : p₀ < p₁) (hn : p₁ < n) {R₀ R₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    R₀ / R₁ = 1 + (((p₁ : ℝ) - p₀) / ((n : ℝ) - p₁)) * fStatistic p₀ p₁ n R₀ R₁ := by
  have hp' : ((p₁ : ℝ) - p₀) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hp)).ne'
  have hn' : ((n : ℝ) - p₁) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hn)).ne'
  rw [fStatistic]; field_simp [hR₁, hp', hn']; ring

/-- Normal-linear likelihood $(2\pi\sigma^2)^{-n/2} \exp(-\|\mathbf{y} - A\theta\|^2 /
(2\sigma^2))$. -/
def linearModelLik (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (σ : ℝ) : ℝ :=
  (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) * exp (-olsObjective A y θ.ofLp / (2 * σ ^ 2))

/-- Marginal density $m(\mathbf{y})$ of a normal-linear model under the power prior
$\pi(\theta, \sigma \mid A) = c \sigma^{-(1 + q)}$. -/
def linearModelMarginal (A : Matrix (Fin n) (Fin p) ℝ) (c q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi (0 : ℝ), (c * σ ^ (-(1 + q))) *
    ∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A y θ σ

private lemma inv_smul_inv_gramMatrix {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (gramMatrix A)⁻¹)⁻¹ = (σ ^ 2)⁻¹ • gramMatrix A := by
  have hSu := (Matrix.isUnit_iff_isUnit_det _).mp
    (((posDef_gramMatrix_iff_injective A).mpr hA).inv.smul (sq_pos_of_pos hσ)).isUnit
  have hmul : ((σ ^ 2) • (gramMatrix A)⁻¹) * ((σ ^ 2)⁻¹ • gramMatrix A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hσ).ne',
      one_smul, Matrix.nonsing_inv_mul _ ((isUnit_det_gramMatrix_iff_injective A).mpr hA)]
  rw [← Matrix.mul_one ((σ ^ 2) • (gramMatrix A)⁻¹)⁻¹, ← hmul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]

/-- Factorization of `linearModelLik` via `multivariateGaussianPDFReal` centered at
`multipleOlsEstimate A y` with covariance $\sigma^2 (A^\top A)^{-1}$. -/
theorem linearModelLik_eq_mul_multivariateGaussianPDFReal {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    {σ : ℝ} (hσ : 0 < σ) :
    linearModelLik A y θ σ =
      ((2 * π) ^ (-((n : ℝ) - p) / 2) * (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
          σ ^ (-((n : ℝ) - p)) * exp (-rss A y / (2 * σ ^ 2))) *
        multivariateGaussianPDFReal (WithLp.toLp 2 (multipleOlsEstimate A y))
          ((σ ^ 2) • (gramMatrix A)⁻¹) θ := by
  set G := gramMatrix A; set S := (σ ^ 2) • G⁻¹
  set m : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (multipleOlsEstimate A y)
  have hdetG := ((posDef_gramMatrix_iff_injective A).mpr hA).det_pos
  have hdetS : S.det ^ (-(1 : ℝ) / 2) = σ ^ (-(p : ℝ)) * G.det ^ ((1 : ℝ) / 2) := by
    rw [show S.det = (σ ^ 2) ^ p * G.det⁻¹ by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'],
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (σ ^ 2) p,
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, ← Real.rpow_mul hσ.le,
      Real.inv_rpow hdetG.le, ← Real.rpow_neg hdetG.le]
    congr 1 <;> (congr 1; push_cast; ring)
  have hexp : exp (-olsObjective A y θ.ofLp / (2 * σ ^ 2)) =
      exp (-rss A y / (2 * σ ^ 2)) * exp (-⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ / 2) := by
    have hin : ⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ = (σ ^ 2)⁻¹ *
        dotProduct (θ.ofLp - multipleOlsEstimate A y)
          (G *ᵥ (θ.ofLp - multipleOlsEstimate A y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        inv_smul_inv_gramMatrix hA hσ, Matrix.smul_mulVec, smul_dotProduct, star_trivial,
        smul_eq_mul, dotProduct_comm]; rfl
    rw [← Real.exp_add, olsObjective_eq_rss_add_quad hA y θ.ofLp, hin]
    congr 1; dsimp only [G]; field_simp [(sq_pos_of_pos hσ).ne']; ring
  have hpref : (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) =
      (2 * π) ^ (-((n : ℝ) - p) / 2) * (2 * π) ^ (-(p : ℝ) / 2) *
        (G.det ^ (-(1 : ℝ) / 2) * G.det ^ ((1 : ℝ) / 2)) *
        (σ ^ (-((n : ℝ) - p)) * σ ^ (-(p : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_add hdetG, ← Real.rpow_add hσ, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    norm_num; congr 1 <;> (congr 1; ring)
  rw [linearModelLik, congrFun (multivariateGaussianPDFReal_def m S) θ, Fintype.card_fin,
    hdetS, hpref, hexp]; ring

/-- Inner multivariate Gaussian Bochner integral over $\boldsymbol{\theta} \in \mathbb{R}^p$. -/
theorem integral_linearModelLik_theta {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A y θ σ =
      (2 * π) ^ (-((n : ℝ) - p) / 2) * (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
        σ ^ (-((n : ℝ) - p)) * exp (-rss A y / (2 * σ ^ 2)) := by
  have hS := ((posDef_gramMatrix_iff_injective A).mpr hA).inv.smul (sq_pos_of_pos hσ)
  simp_rw [linearModelLik_eq_mul_multivariateGaussianPDFReal hA y _ hσ]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hS, mul_one]

/-- Exact marginal density $m(\mathbf{y})$ of a normal-linear model under $c \sigma^{-(1 + q)}$,
with Gamma factor $\Gamma((n - p + q) / 2)$. -/
theorem linearModelMarginal_eq {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) (c q : ℝ) {y : Fin n → ℝ}
    (hR : 0 < rss A y) (hd : 0 < (n : ℝ) - p + q) :
    linearModelMarginal A c q y =
      (c / 2) * π ^ (-((n : ℝ) - p) / 2) * (2 : ℝ) ^ (q / 2) *
        (gramMatrix A).det ^ (-(1 : ℝ) / 2) * rss A y ^ (-((n : ℝ) - p + q) / 2) *
        Real.Gamma (((n : ℝ) - p + q) / 2) := by
  set a : ℝ := ((n : ℝ) - p + q) / 2; set β : ℝ := rss A y / 2
  have hinner : linearModelMarginal A c q y =
      (c * (2 * π) ^ (-((n : ℝ) - p) / 2) * (gramMatrix A).det ^ (-(1 : ℝ) / 2)) *
        ∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * exp (-β / σ ^ 2) := by
    rw [linearModelMarginal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    rw [integral_linearModelLik_theta hA y hσ,
      show -rss A y / (2 * σ ^ 2) = -β / σ ^ 2 by dsimp only [β]; ring,
      show σ ^ (-(2 * a + 1)) = σ ^ (-(1 + q)) * σ ^ (-((n : ℝ) - p)) by
        rw [← Real.rpow_add hσ]; congr 1; dsimp only [a]; ring]; ring
  rw [hinner, integral_rpow_neg_add_one_mul_exp_Ioi (by positivity) (by positivity),
    Real.mul_rpow zero_le_two Real.pi_pos.le, Real.div_rpow hR.le zero_le_two,
    show (2 : ℝ) ^ (q / 2) = (2 : ℝ) ^ (-((n : ℝ) - p) / 2) * (2 : ℝ) ^ a by
      rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp only [a]; ring,
    show rss A y ^ (-((n : ℝ) - p + q) / 2) = (rss A y ^ a)⁻¹ by
      rw [← Real.rpow_neg hR.le]; congr 1; dsimp only [a]; ring]
  field_simp [(Real.rpow_pos_of_pos zero_lt_two a).ne']

private lemma linearModelMarginal_pos {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : Function.Injective A.mulVec) {c q : ℝ} (hc : 0 < c) {y : Fin n → ℝ}
    (hR : 0 < rss A y) (hd : 0 < (n : ℝ) - p + q) : 0 < linearModelMarginal A c q y := by
  rw [linearModelMarginal_eq hA c q hR hd]
  have := ((posDef_gramMatrix_iff_injective A).mpr hA).det_pos
  have := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - p + q) / 2 by positivity); positivity

/-- Exact Bayes factor $B^N_{01}(\mathbf{y}) = m_0(\mathbf{y}) / m_1(\mathbf{y})$. -/
theorem linearModel_bf01_eq {A₀ : Matrix (Fin n) (Fin p₀) ℝ} {A₁ : Matrix (Fin n) (Fin p₁) ℝ}
    (hA₀ : Function.Injective A₀.mulVec) (hA₁ : Function.Injective A₁.mulVec)
    {c₀ c₁ q₀ q₁ : ℝ} (hc₁ : c₁ ≠ 0) {y : Fin n → ℝ}
    (hR₀ : 0 < rss A₀ y) (hR₁ : 0 < rss A₁ y)
    (hd₀ : 0 < (n : ℝ) - p₀ + q₀) (hd₁ : 0 < (n : ℝ) - p₁ + q₁) :
    bayesFactor (linearModelMarginal A₀ c₀ q₀) (linearModelMarginal A₁ c₁ q₁) y =
      (c₀ / c₁) * π ^ (((p₀ : ℝ) - p₁) / 2) * (2 : ℝ) ^ ((q₀ - q₁) / 2) *
        √((gramMatrix A₁).det / (gramMatrix A₀).det) *
        (rss A₁ y ^ (((n : ℝ) - p₁ + q₁) / 2) / rss A₀ y ^ (((n : ℝ) - p₀ + q₀) / 2)) *
        (Real.Gamma (((n : ℝ) - p₀ + q₀) / 2) / Real.Gamma (((n : ℝ) - p₁ + q₁) / 2)) := by
  have hd₀' := ((posDef_gramMatrix_iff_injective A₀).mpr hA₀).det_pos
  have hd₁' := ((posDef_gramMatrix_iff_injective A₁).mpr hA₁).det_pos
  rw [bayesFactor_def, linearModelMarginal_eq hA₀ c₀ q₀ hR₀ hd₀,
    linearModelMarginal_eq hA₁ c₁ q₁ hR₁ hd₁,
    show π ^ (((p₀ : ℝ) - p₁) / 2) = π ^ (-((n : ℝ) - p₀) / 2) / π ^ (-((n : ℝ) - p₁) / 2) by
      rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring,
    show (2 : ℝ) ^ ((q₀ - q₁) / 2) = (2 : ℝ) ^ (q₀ / 2) / (2 : ℝ) ^ (q₁ / 2) by
      rw [← Real.rpow_sub zero_lt_two]; congr 1; ring,
    show √((gramMatrix A₁).det / (gramMatrix A₀).det) =
        (gramMatrix A₀).det ^ (-(1 : ℝ) / 2) / (gramMatrix A₁).det ^ (-(1 : ℝ) / 2) by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hd₀'.le,
        Real.rpow_neg hd₁'.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div hd₁'.le]
      field_simp [(Real.sqrt_pos.mpr hd₀').ne', (Real.sqrt_pos.mpr hd₁').ne'],
    show rss A₁ y ^ (((n : ℝ) - p₁ + q₁) / 2) / rss A₀ y ^ (((n : ℝ) - p₀ + q₀) / 2) =
        rss A₀ y ^ (-((n : ℝ) - p₀ + q₀) / 2) / rss A₁ y ^ (-((n : ℝ) - p₁ + q₁) / 2) by
      rw [show -((n : ℝ) - p₀ + q₀) / 2 = -(((n : ℝ) - p₀ + q₀) / 2) by ring,
        show -((n : ℝ) - p₁ + q₁) / 2 = -(((n : ℝ) - p₁ + q₁) / 2) by ring,
        Real.rpow_neg hR₀.le, Real.rpow_neg hR₁.le, inv_div_inv]]
  field_simp [hc₁, (Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - p₁ + q₁) / 2 by positivity)).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne', (Real.rpow_pos_of_pos zero_lt_two _).ne',
    (Real.rpow_pos_of_pos hd₁' _).ne', (Real.rpow_pos_of_pos hR₁ _).ne']

/-- Smith--Spiegelhalter conjugate-limit Bayes factor for nested normal-linear models under
$p(\boldsymbol{\theta}_i, \sigma \mid A_i) = c_i (2\pi\sigma^2)^{-p_i/2} \sigma^{-1}$:
$B_{01} = (c_0 / c_1)\sqrt{\det(A_1^\top A_1) / \det(A_0^\top A_0)}
(1 + \frac{p_1 - p_0}{n - p_1} F)^{-n/2}$. -/
theorem linearModel_bf01_conjugateLimit_eq {A₀ : Matrix (Fin n) (Fin p₀) ℝ}
    {A₁ : Matrix (Fin n) (Fin p₁) ℝ} (hp : p₀ < p₁) (hn : p₁ < n)
    (hA₀ : Function.Injective A₀.mulVec) (hA₁ : Function.Injective A₁.mulVec)
    {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) {y : Fin n → ℝ}
    (hR₀ : 0 < rss A₀ y) (hR₁ : 0 < rss A₁ y) :
    bayesFactor
      (linearModelMarginal A₀ (c₀ * (2 * π) ^ (-(p₀ : ℝ) / 2)) (p₀ : ℝ))
      (linearModelMarginal A₁ (c₁ * (2 * π) ^ (-(p₁ : ℝ) / 2)) (p₁ : ℝ)) y =
      (c₀ / c₁) * √((gramMatrix A₁).det / (gramMatrix A₀).det) *
        (1 + (((p₁ : ℝ) - p₀) / ((n : ℝ) - p₁)) *
          fStatistic p₀ p₁ n (rss A₀ y) (rss A₁ y)) ^ (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi : 0 < 2 * π := by positivity
  have hc₁' : c₁ * (2 * π) ^ (-(p₁ : ℝ) / 2) ≠ 0 :=
    mul_ne_zero hc₁ (Real.rpow_pos_of_pos h2pi _).ne'
  rw [linearModel_bf01_eq hA₀ hA₁ hc₁' hR₀ hR₁ (by linarith) (by linarith),
    show (n : ℝ) - (p₀ : ℝ) + (p₀ : ℝ) = (n : ℝ) by ring,
    show (n : ℝ) - (p₁ : ℝ) + (p₁ : ℝ) = (n : ℝ) by ring,
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne', mul_one,
    ← rss_ratio_eq_one_add_fStatistic hp hn hR₁.ne',
    show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring,
    Real.rpow_neg (div_nonneg hR₀.le hR₁.le), Real.div_rpow hR₀.le hR₁.le, inv_div,
    show (c₀ * (2 * π) ^ (-(p₀ : ℝ) / 2)) / (c₁ * (2 * π) ^ (-(p₁ : ℝ) / 2)) *
        π ^ (((p₀ : ℝ) - p₁) / 2) * (2 : ℝ) ^ (((p₀ : ℝ) - p₁) / 2) = c₀ / c₁ by
      rw [mul_assoc, ← Real.mul_rpow Real.pi_pos.le zero_le_two, mul_comm π 2,
        ← div_mul_div_comm, ← Real.rpow_sub h2pi, mul_assoc, ← Real.rpow_add h2pi,
        show -(p₀ : ℝ) / 2 - -(p₁ : ℝ) / 2 + ((p₀ : ℝ) - p₁) / 2 = 0 by ring,
        Real.rpow_zero, mul_one]]

/-- Matched-exponent trained Bayes factor: when $q_0 - p_0 = q_1 - p_1$, all $c, \pi, 2, \Gamma$
factors cancel identically between the full sample and the minimal training sample. -/
theorem linearModel_trained_bf_matched
    {A₀ : Matrix (Fin n) (Fin p₀) ℝ} {A₁ : Matrix (Fin n) (Fin p₁) ℝ}
    {A₀_mts : Matrix (Fin n₀₁) (Fin p₀) ℝ} {A₁_mts : Matrix (Fin n₀₁) (Fin p₁) ℝ}
    (hA₀ : Function.Injective A₀.mulVec) (hA₁ : Function.Injective A₁.mulVec)
    (hA₀m : Function.Injective A₀_mts.mulVec) (hA₁m : Function.Injective A₁_mts.mulVec)
    {c₀ c₁ q₀ q₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hq : q₀ - (p₀ : ℝ) = q₁ - (p₁ : ℝ))
    {y : Fin n → ℝ} {y_mts : Fin n₀₁ → ℝ}
    (hR₀ : 0 < rss A₀ y) (hR₁ : 0 < rss A₁ y) (hR₀m : 0 < rss A₀_mts y_mts)
    (hR₁m : 0 < rss A₁_mts y_mts) (hd : 0 < (n : ℝ) - p₀ + q₀) (hdm : 0 < (n₀₁ : ℝ) - p₀ + q₀) :
    bayesFactor (linearModelMarginal A₀ c₀ q₀) (linearModelMarginal A₁ c₁ q₁) y *
        bayesFactor (linearModelMarginal A₁_mts c₁ q₁) (linearModelMarginal A₀_mts c₀ q₀) y_mts =
      √(((gramMatrix A₁).det / (gramMatrix A₀).det) *
        ((gramMatrix A₀_mts).det / (gramMatrix A₁_mts).det) *
        (rss A₁ y ^ ((n : ℝ) + q₁ - p₁) / rss A₀ y ^ ((n : ℝ) + q₀ - p₀)) *
        (rss A₀_mts y_mts ^ ((n₀₁ : ℝ) + q₀ - p₀) /
          rss A₁_mts y_mts ^ ((n₀₁ : ℝ) + q₁ - p₁))) := by
  have heq_n : (n : ℝ) - p₁ + q₁ = (n : ℝ) - p₀ + q₀ := by linarith
  have heq_m : (n₀₁ : ℝ) - p₁ + q₁ = (n₀₁ : ℝ) - p₀ + q₀ := by linarith
  have := ((posDef_gramMatrix_iff_injective A₀).mpr hA₀).det_pos
  have := ((posDef_gramMatrix_iff_injective A₁).mpr hA₁).det_pos
  have := ((posDef_gramMatrix_iff_injective A₀_mts).mpr hA₀m).det_pos
  have := ((posDef_gramMatrix_iff_injective A₁_mts).mpr hA₁m).det_pos
  rw [bayesFactor_eq_inv (linearModelMarginal A₁_mts c₁ q₁),
    linearModel_bf01_eq hA₀ hA₁ hc₁ hR₀ hR₁ hd (heq_n ▸ hd),
    linearModel_bf01_eq hA₀m hA₁m hc₁ hR₀m hR₁m hdm (heq_m ▸ hdm), heq_n, heq_m,
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne',
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne', mul_one, mul_one]
  have hsq : ∀ {x a : ℝ}, 0 < x → x ^ (a / 2) = √(x ^ a) := fun {x a} hx ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
  have hcan : ∀ a b c d e f g : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a * b * c * d * e * (a * b * c * f * g)⁻¹ = d * f⁻¹ * e * g⁻¹ :=
    fun _ _ _ _ _ _ _ ha hb hc ↦ by field_simp [ha, hb, hc]
  rw [hcan _ _ _ _ _ _ _ (div_ne_zero hc₀ hc₁) (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      (Real.rpow_pos_of_pos zero_lt_two _).ne', ← Real.sqrt_inv, inv_div, inv_div,
    hsq hR₁, hsq hR₀, hsq hR₀m, hsq hR₁m, ← Real.sqrt_div (by positivity),
    ← Real.sqrt_div (by positivity), show (n : ℝ) + q₁ - p₁ = (n : ℝ) - p₀ + q₀ by linarith,
    show (n : ℝ) + q₀ - p₀ = (n : ℝ) - p₀ + q₀ by ring,
    show (n₀₁ : ℝ) + q₁ - p₁ = (n₀₁ : ℝ) - p₀ + q₀ by linarith,
    show (n₀₁ : ℝ) + q₀ - p₀ = (n₀₁ : ℝ) - p₀ + q₀ by ring,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]

end NestedLinearModels

/-! ### Section 7.3: One-Way Layout (ANOVA) Design, Gram Determinants, and RSS -/

section AnovaDesign
variable {n m : ℕ}

/-- Null-model ANOVA design matrix $A_0 \in \mathbb{R}^{n \times 1}$. -/
def anovaDesign₀ (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun _ _ ↦ 1
/-- Full-model ANOVA indicator design matrix $A_1 \in \mathbb{R}^{n \times m}$. -/
def anovaDesign₁ (g : Fin n → Fin m) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ if g i = j then 1 else 0
/-- Group sample size $n_j = |\{i \in \mathrm{Fin}\, n \mid g(i) = j\}|$. -/
def groupSize (g : Fin n → Fin m) (j : Fin m) : ℕ := #(Finset.univ.filter fun i ↦ g i = j)

/-- Sum of group sizes equals $n$. -/
theorem sum_groupSize (g : Fin n → Fin m) : ∑ j : Fin m, groupSize g j = n := by
  simpa [groupSize] using Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m))) g
/-- Null ANOVA Gram matrix $A_0^\top A_0 = (n)$. -/
theorem gramMatrix_anovaDesign₀ (n : ℕ) :
    gramMatrix (anovaDesign₀ n) = Matrix.of fun _ _ ↦ (n : ℝ) := by
  ext j k; simp [gramMatrix_apply, anovaDesign₀]
/-- Determinant of the null one-way ANOVA Gram matrix: $\det(A_0^\top A_0) = n$. -/
theorem anovaDesign₀_det (n : ℕ) : (gramMatrix (anovaDesign₀ n)).det = (n : ℝ) := by
  rw [gramMatrix_anovaDesign₀, Matrix.det_fin_one]; rfl
/-- Full one-way ANOVA Gram matrix $A_1^\top A_1 = \mathrm{diag}(n_1, \dots, n_m)$. -/
theorem gramMatrix_anovaDesign₁ (g : Fin n → Fin m) :
    gramMatrix (anovaDesign₁ g) = Matrix.diagonal (fun j ↦ (groupSize g j : ℝ)) := by
  ext j k; simp only [gramMatrix_apply, anovaDesign₁, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; rw [groupSize, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
  · simp only [hjk, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hjk
      all_goals norm_num
/-- Determinant of the full one-way ANOVA Gram matrix:
$\det(A_1^\top A_1) = \prod_{j=1}^m n_j$. -/
theorem anovaDesign₁_det (g : Fin n → Fin m) :
    (gramMatrix (anovaDesign₁ g)).det = ∏ j : Fin m, (groupSize g j : ℝ) := by
  rw [gramMatrix_anovaDesign₁, Matrix.det_diagonal]
/-- Full column rank of `anovaDesign₀ n` for $n > 0$. -/
theorem anovaDesign₀_injective (hn : 0 < n) : Function.Injective (anovaDesign₀ n).mulVec := by
  rw [← isUnit_det_gramMatrix_iff_injective, anovaDesign₀_det, isUnit_iff_ne_zero]
  exact Nat.cast_ne_zero.mpr hn.ne'
/-- Full column rank of `anovaDesign₁ g` when every group is nonempty. -/
theorem anovaDesign₁_injective {g : Fin n → Fin m} (hg : ∀ j, 0 < groupSize g j) :
    Function.Injective (anovaDesign₁ g).mulVec := by
  rw [← isUnit_det_gramMatrix_iff_injective, anovaDesign₁_det, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hg j).ne'
/-- Column-space inclusion $M_0 \subset M_1$ for one-way ANOVA. -/
theorem anovaDesign_nested (g : Fin n → Fin m) (θ₀ : Fin 1 → ℝ) :
    ∃ θ₁ : Fin m → ℝ, anovaDesign₀ n *ᵥ θ₀ = anovaDesign₁ g *ᵥ θ₁ :=
  ⟨fun _ ↦ θ₀ 0, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, anovaDesign₀, anovaDesign₁]⟩
/-- ANOVA RSS monotonicity: $R_1(\mathbf{y}) \le R_0(\mathbf{y})$. -/
theorem rss_anovaDesign₁_le_anovaDesign₀ {g : Fin n → Fin m} (hg : ∀ j, 0 < groupSize g j)
    (y : Fin n → ℝ) : rss (anovaDesign₁ g) y ≤ rss (anovaDesign₀ n) y :=
  rss_le_of_colSpan_le (anovaDesign_nested g) (anovaDesign₁_injective hg) y

/-- One-way ANOVA minimal training sample group assignment: one group of size 2 and all other
groups of size 1. -/
def IsAnovaMTS (g : Fin (m + 1) → Fin m) : Prop :=
  ∃ j₀ : Fin m, groupSize g j₀ = 2 ∧ ∀ j : Fin m, j ≠ j₀ → groupSize g j = 1

/-- Existence of an ANOVA minimal training sample design for every $m > 0$. -/
theorem exists_isAnovaMTS (hm : 0 < m) : ∃ g : Fin (m + 1) → Fin m, IsAnovaMTS g := by
  let g : Fin (m + 1) → Fin m := fun i ↦ if h : i.val < m then ⟨i.val, h⟩ else ⟨0, hm⟩
  refine ⟨g, ⟨0, hm⟩, ?_, fun j hj ↦ ?_⟩
  · rw [groupSize, show (Finset.univ.filter fun i : Fin (m + 1) ↦ g i = ⟨0, hm⟩) =
      {⟨0, Nat.succ_pos m⟩, ⟨m, Nat.lt_succ_self m⟩} by
      ext i; have := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, g, Fin.ext_iff]; split_ifs <;> (dsimp; omega)]
    exact Finset.card_pair (by simp [Fin.ext_iff, hm.ne])
  · have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    rw [groupSize, show (Finset.univ.filter fun i : Fin (m + 1) ↦ g i = j) =
      {⟨j.val, Nat.lt_succ_of_lt j.isLt⟩} by
      ext i; have := i.isLt; have := j.isLt; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, g, Fin.ext_iff]; split_ifs <;> (dsimp; omega)]
    exact Finset.card_singleton _

private lemma groupSize_pos_of_isAnovaMTS {g : Fin (m + 1) → Fin m} (hg : IsAnovaMTS g) :
    ∀ j, 0 < groupSize g j := by
  obtain ⟨j₀, hj₀, hother⟩ := hg; intro j; by_cases h : j = j₀ <;> simp [h, hj₀, hother]
/-- Full-model Gram determinant on an ANOVA minimal training sample:
$\det(A_1(\ell)^\top A_1(\ell)) = 2$. -/
theorem anovaMTS_det₁ {g : Fin (m + 1) → Fin m} (hg : IsAnovaMTS g) :
    (gramMatrix (anovaDesign₁ g)).det = 2 := by
  obtain ⟨j₀, hj₀, hother⟩ := hg
  rw [anovaDesign₁_det, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj₀,
    Finset.prod_eq_one fun j hj ↦ by simp [hother j (Finset.ne_of_mem_erase hj)]]; norm_num
/-- Ratio of Gram determinants on an ANOVA minimal training sample:
$\sqrt{\det(A_0(\ell)^\top A_0(\ell)) / \det(A_1(\ell)^\top A_1(\ell))} = \sqrt{(m + 1) / 2}$. -/
theorem anovaMTS_det_ratio_sqrt {g : Fin (m + 1) → Fin m} (hg : IsAnovaMTS g) :
    √((gramMatrix (anovaDesign₀ (m + 1))).det / (gramMatrix (anovaDesign₁ g)).det) =
      √(((m : ℝ) + 1) / 2) := by
  rw [anovaDesign₀_det, anovaMTS_det₁ hg]; push_cast; rfl

/-- Explicit null ANOVA RSS on canonical `ProbabilityTheory.sampleMean`:
$R_0(\mathbf{y}) = \sum_i (y_i - \bar{y})^2$. -/
theorem rss_anovaDesign₀ (hn : 0 < n) (y : Fin n → ℝ) :
    rss (anovaDesign₀ n) y = ∑ i : Fin n, (y i - sampleMean y) ^ 2 := by
  have hest : multipleOlsEstimate (anovaDesign₀ n) y = fun _ ↦ sampleMean y := by
    symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective _).mpr (anovaDesign₀_injective hn)),
      isMinOn_olsObjective_iff_normalEq]
    ext j; simp only [gramMatrix_anovaDesign₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, sampleMean_apply, Fintype.card_fin, Matrix.transpose_apply, anovaDesign₀,
      one_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  rw [rss, hest, olsObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, anovaDesign₀]

/-- Explicit full ANOVA RSS on canonical `ProbabilityTheory.finsetSampleMean`:
$R_1(\mathbf{y}) = \sum_i (y_i - \bar{y}_{g(i)})^2$. -/
theorem rss_anovaDesign₁ {g : Fin n → Fin m} (hg : ∀ j, 0 < groupSize g j) (y : Fin n → ℝ) :
    rss (anovaDesign₁ g) y =
      ∑ i : Fin n, (y i - finsetSampleMean (Finset.univ.filter fun k ↦ g k = g i) y) ^ 2 := by
  have hest : multipleOlsEstimate (anovaDesign₁ g) y =
      fun j ↦ finsetSampleMean (Finset.univ.filter fun k ↦ g k = j) y := by
    symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective _).mpr (anovaDesign₁_injective hg)),
      isMinOn_olsObjective_iff_normalEq]
    ext j; rw [gramMatrix_anovaDesign₁, Matrix.mulVec_diagonal, finsetSampleMean_apply, groupSize,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hg j).ne')]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, anovaDesign₁, ite_mul, one_mul,
      zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [rss, hest, olsObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, anovaDesign₁]

/-- Domain $D$ of proper ANOVA minimal training samples ($R_1(\mathbf{y}(\ell)) > 0$). -/
def anovaProperMTS (g : Fin (m + 1) → Fin m) : Set (Fin (m + 1) → ℝ) :=
  {y | 0 < rss (anovaDesign₁ g) y}

/-- **Symmetric ANOVA minimal training sample family**: placing `-ε` and `ε` in the size-2 group
and `0` elsewhere gives $R_0(\mathbf{y}_\varepsilon) = R_1(\mathbf{y}_\varepsilon) =
2\varepsilon^2$. -/
theorem exists_anovaMTS_sample_rss_eq {g : Fin (m + 1) → Fin m} (hg : IsAnovaMTS g) (ε : ℝ) :
    ∃ y : Fin (m + 1) → ℝ,
      rss (anovaDesign₀ (m + 1)) y = 2 * ε ^ 2 ∧ rss (anovaDesign₁ g) y = 2 * ε ^ 2 := by
  have hgpos := groupSize_pos_of_isAnovaMTS hg
  obtain ⟨j₀, hj₀, _⟩ := hg; obtain ⟨i₁, i₂, hi_ne, hpair⟩ := Finset.card_eq_two.mp hj₀
  let y : Fin (m + 1) → ℝ := fun i ↦ if i = i₁ then -ε else if i = i₂ then ε else 0
  have hsum : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (y i) = f (-ε) + f ε := fun f hf0 ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset _)) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [y, hi.1, hi.2, hf0],
      Finset.sum_pair hi_ne]; simp [y, hi_ne.symm]
  have hy_group : ∀ j : Fin m, finsetSampleMean (Finset.univ.filter fun k ↦ g k = j) y = 0 :=
    fun j ↦ by
      by_cases hj : j = j₀
      · rw [hj, finsetSampleMean_apply, hpair, Finset.sum_pair hi_ne]; simp [y, hi_ne.symm]
      · have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot : i ∉ ({i₁, i₂} : Finset _) := fun hm ↦ by
              have hmem : i ∈ Finset.univ.filter (fun i ↦ g i = j₀) := hpair.symm ▸ hm
              exact hj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hmem).2)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [y, hnot.1, hnot.2]
        simp [finsetSampleMean_apply, h0]
  have hy_sq : ∑ i, y i ^ 2 = 2 * ε ^ 2 := by rw [hsum (· ^ 2) (by norm_num)]; ring
  refine ⟨y, ?_, ?_⟩
  · rw [rss_anovaDesign₀ (Nat.succ_pos m),
      show sampleMean y = 0 by
        simp [sampleMean_apply, show ∑ i, y i = 0 by simpa using hsum id rfl]]
    simpa only [sub_zero] using hy_sq
  · rw [rss_anovaDesign₁ hgpos]; simp only [hy_group, sub_zero]; exact hy_sq

/-- At `n = 3, p = 1, q = 0` on the full-rank carrier `anovaDesign₀ 3` with `y = ![1, -1, 0]`,
$\Gamma((n - p + q)/2) = \Gamma(1) = 1 \neq \frac{3}{4}\sqrt{\pi} = \Gamma((n - p + q + 3)/2)$
and the exact marginal equals $(4\pi\sqrt{3})^{-1}$. -/
theorem linearModelMarginal_gamma_erratum :
    let y : Fin 3 → ℝ := ![1, -1, 0]
    Real.Gamma (((3 : ℝ) - 1 + 0) / 2) ≠ Real.Gamma (((3 : ℝ) - 1 + 0 + 3) / 2) ∧
      linearModelMarginal (anovaDesign₀ 3) 1 0 y = (4 * π * √3)⁻¹ := by
  intro y; refine ⟨?_, ?_⟩
  · have h52 : Real.Gamma (((3 : ℝ) - 1 + 0 + 3) / 2) = (3 / 4 : ℝ) * √π := by
      rw [show ((3 : ℝ) - 1 + 0 + 3) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [show ((3 : ℝ) - 1 + 0) / 2 = 1 by norm_num, Real.Gamma_one, h52]; intro heq
    have hsq : ((3 / 4 : ℝ) * √π) ^ 2 = 1 := by rw [← heq]; norm_num
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le] at hsq; linarith [Real.pi_gt_three]
  · have hrss : rss (anovaDesign₀ 3) y = 2 := by
      rw [rss_anovaDesign₀ (by norm_num),
        show sampleMean y = 0 by simp [sampleMean_apply, Fin.sum_univ_three, y], Fin.sum_univ_three]
      norm_num [y]
    rw [linearModelMarginal_eq (anovaDesign₀_injective (by norm_num)) 1 0 (by linarith)
      (by norm_num), anovaDesign₀_det, hrss, show ((3 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = (√3)⁻¹ by
        rw [Nat.cast_ofNat, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]]
    push_cast; norm_num; rw [Real.rpow_neg_one π]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)).ne']; ring

/-- For any $r > 0$ and any ANOVA minimal training sample design, the supremum of
$(R_1(\mathbf{y}(\ell)) / R_0(\mathbf{y}(\ell)))^r$ over proper training samples equals $1$. -/
theorem sSup_anovaMTS_rss_ratio_rpow_eq_one {g : Fin (m + 1) → Fin m} (hg : IsAnovaMTS g)
    {r : ℝ} (hr : 0 < r) :
    sSup ((fun y ↦ (rss (anovaDesign₁ g) y / rss (anovaDesign₀ (m + 1)) y) ^ r) ''
      anovaProperMTS g) = 1 := by
  obtain ⟨y₀, hy₀_0, hy₀_1⟩ := exists_anovaMTS_sample_rss_eq hg 1
  have hy₀_mem : y₀ ∈ anovaProperMTS g := by
    change 0 < rss (anovaDesign₁ g) y₀; rw [hy₀_1]; norm_num
  have hy₀_val : (rss (anovaDesign₁ g) y₀ / rss (anovaDesign₀ (m + 1)) y₀) ^ r = 1 := by
    rw [hy₀_1, hy₀_0, div_self (by norm_num), Real.one_rpow]
  have hle : ∀ y ∈ anovaProperMTS g,
      (rss (anovaDesign₁ g) y / rss (anovaDesign₀ (m + 1)) y) ^ r ≤ 1 := fun y hy ↦ by
    have hle' := rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hg) y
    have hR₀ := lt_of_lt_of_le hy hle'
    simpa [Real.one_rpow] using
      Real.rpow_le_rpow (div_nonneg hy.le hR₀.le) ((div_le_one hR₀).mpr hle') hr.le
  refine le_antisymm (csSup_le ⟨1, y₀, hy₀_mem, hy₀_val⟩ ?_)
    (hy₀_val ▸ le_csSup ⟨1, ?_⟩ ⟨y₀, hy₀_mem, rfl⟩) <;> (rintro _ ⟨y, hy, rfl⟩; exact hle y hy)

end AnovaDesign

/-! ### Sections 7.3.1--7.3.3: Full Jeffreys, Reference Prior Non-Existence, Modified Jeffreys -/

section AnovaBayesFactors
variable {n m : ℕ} {ι : Type*}

/-- General Theoretical Spiegelhalter--Smith Bayes factor $B_{10}^{GSSA}$ for one-way ANOVA. -/
def anovaGSSA10 (g : Fin n → Fin m) (g_mts : Fin (m + 1) → Fin m)
    (c₀ c₁ q₀ q₁ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ q₁)
      (linearModelMarginal (anovaDesign₀ n) c₀ q₀) y *
    sSup (bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀)
        (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁) '' anovaProperMTS g_mts)
/-- General Empirical Spiegelhalter--Smith Bayes factor $B_{10}^{GESSA}$ for one-way ANOVA. -/
def anovaGESSA10 (g : Fin n → Fin m) (g_mts : Fin (m + 1) → Fin m)
    (c₀ c₁ q₀ q₁ : ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Fin (m + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ q₁)
      (linearModelMarginal (anovaDesign₀ n) c₀ q₀) y *
    T.sup' hT (fun ℓ ↦ bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀)
      (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁) (yTrain ℓ))
/-- Reciprocal General Empirical Spiegelhalter--Smith Bayes factor $B_{01}^{GESSA}$ for one-way
ANOVA. -/
def anovaGESSA01 (g : Fin n → Fin m) (g_mts : Fin (m + 1) → Fin m)
    (c₀ c₁ q₀ q₁ : ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Fin (m + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (linearModelMarginal (anovaDesign₀ n) c₀ q₀)
      (linearModelMarginal (anovaDesign₁ g) c₁ q₁) y *
    T.inf' hT (fun ℓ ↦ bayesFactor (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁)
      (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀) (yTrain ℓ))
/-- Spiegelhalter--Smith Bayes factor $B_{01}^{SS}$ for one-way ANOVA expressed via $F$. -/
def anovaSSBF01 (g : Fin n → Fin m) (F : ℝ) : ℝ :=
  √((((m : ℝ) + 1) / 2 * ((∏ j : Fin m, (groupSize g j : ℝ)) / (n : ℝ))) /
    (1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) * F) ^ n)
/-- Exact p-value calibration of $B_{01}^{SS}$ via `Measure.quantile` of `fisherSnedecorMeasure`. -/
def anovaSSBF01OfPValue (g : Fin n → Fin m) (p : ℝ) : ℝ :=
  anovaSSBF01 g ((fisherSnedecorMeasure ((m : ℝ) - 1) ((n : ℝ) - m)).quantile (1 - p))

variable {g : Fin n → Fin m} {g_mts : Fin (m + 1) → Fin m} {c₀ c₁ q₀ q₁ : ℝ} {y : Fin n → ℝ}

private lemma anova_matched_bf10_point (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hq : q₀ - 1 = q₁ - (m : ℝ))
    (hR₁ : 0 < rss (anovaDesign₁ g) y) (hd : 0 < (n : ℝ) - 1 + q₀) (hdm : 0 < (m : ℝ) + q₀)
    {d : Fin (m + 1) → ℝ} (hd_mem : d ∈ anovaProperMTS g_mts) :
    0 < bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ q₁)
        (linearModelMarginal (anovaDesign₀ n) c₀ q₀) y ∧
      bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ q₁)
          (linearModelMarginal (anovaDesign₀ n) c₀ q₀) y *
        bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀)
          (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁) d =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ ((n : ℝ) - 1 + q₀) *
        (rss (anovaDesign₁ g_mts) d / rss (anovaDesign₀ (m + 1)) d) ^ ((m : ℝ) + q₀)) := by
  have hm_pos : 0 < m := hgm.elim fun j₀ _ ↦ Fin.pos j₀
  have hn_pos : 0 < n := by
    rw [← sum_groupSize g]; exact Finset.sum_pos (fun j _ ↦ hg j) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hA₀ := anovaDesign₀_injective hn_pos; have hA₁ := anovaDesign₁_injective hg
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  have hR₀m := lt_of_lt_of_le hd_mem
    (rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hgm) d)
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  refine ⟨bayesFactor_pos (linearModelMarginal_pos hA₁ hc₁ hR₁ (by linarith))
    (linearModelMarginal_pos hA₀ hc₀ hR₀ (by simpa using hd)), ?_⟩
  rw [bayesFactor_eq_inv (linearModelMarginal (anovaDesign₁ g) c₁ q₁),
    bayesFactor_eq_inv (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀), ← mul_inv,
    linearModel_trained_bf_matched hA₀ hA₁ (anovaDesign₀_injective (Nat.succ_pos m))
      (anovaDesign₁_injective (groupSize_pos_of_isAnovaMTS hgm)) hc₀.ne' hc₁.ne'
      (by simpa using hq) hR₀ hR₁ hR₀m hd_mem (by simpa using hd) (by push_cast; linarith),
    ← Real.sqrt_inv, anovaMTS_det₁ hgm, anovaDesign₀_det, anovaDesign₀_det, anovaDesign₁_det]
  congr 1
  rw [Real.div_rpow hR₀.le hR₁.le, Real.div_rpow hd_mem.le hR₀m.le, Nat.cast_succ,
    show (n : ℝ) + q₁ - (m : ℕ) = (n : ℝ) - 1 + q₀ by linarith,
    show (n : ℝ) + q₀ - (1 : ℕ) = (n : ℝ) - 1 + q₀ by push_cast; ring,
    show (m : ℝ) + 1 + q₁ - (m : ℕ) = (m : ℝ) + q₀ by linarith,
    show (m : ℝ) + 1 + q₀ - (1 : ℕ) = (m : ℝ) + q₀ by push_cast; ring]
  field_simp [(Nat.cast_pos.mpr hn_pos).ne', hprod.ne', show ((m : ℝ) + 1) ≠ 0 by positivity,
    (Real.rpow_pos_of_pos hR₀ _).ne', (Real.rpow_pos_of_pos hR₁ _).ne',
    (Real.rpow_pos_of_pos hR₀m _).ne', (Real.rpow_pos_of_pos hd_mem _).ne']

/-- Unified closed form of `anovaGSSA10` for any matched-exponent prior $q_0 - 1 = q_1 - m$. -/
theorem anovaGSSA10_matched_eq (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hq : q₀ - 1 = q₁ - (m : ℝ))
    (hR₁ : 0 < rss (anovaDesign₁ g) y) (hd : 0 < (n : ℝ) - 1 + q₀) (hdm : 0 < (m : ℝ) + q₀) :
    anovaGSSA10 g g_mts c₀ c₁ q₀ q₁ y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ ((n : ℝ) - 1 + q₀)) := by
  rw [anovaGSSA10]
  set bf10 := bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ q₁)
    (linearModelMarginal (anovaDesign₀ n) c₀ q₀) y
  set bf01m := bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀)
    (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁)
  set A : ℝ := (2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
    (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ ((n : ℝ) - 1 + q₀)
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  obtain ⟨y₀, hy₀_0, hy₀_1⟩ := exists_anovaMTS_sample_rss_eq hgm 1
  have hy₀_mem : y₀ ∈ anovaProperMTS g_mts := by
    change 0 < rss (anovaDesign₁ g_mts) y₀; rw [hy₀_1]; norm_num
  have ⟨hbf_pos, hy₀_eq⟩ := anova_matched_bf10_point hg hgm hc₀ hc₁ hq hR₁ hd hdm hy₀_mem
  have hle_all : ∀ d ∈ anovaProperMTS g_mts, bf01m d ≤ √A / bf10 := fun d hd_mem ↦ by
    rw [le_div_iff₀' hbf_pos, (anova_matched_bf10_point hg hgm hc₀ hc₁ hq hR₁ hd hdm hd_mem).2]
    have hle' := rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hgm) d
    have hR₀m := lt_of_lt_of_le hd_mem hle'
    have hr : (rss (anovaDesign₁ g_mts) d / rss (anovaDesign₀ (m + 1)) d) ^ ((m : ℝ) + q₀) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow (div_nonneg hd_mem.le hR₀m.le) ((div_le_one hR₀m).mpr hle') hdm.le
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) hr)
  refine le_antisymm ((le_div_iff₀' hbf_pos).mp <| csSup_le ⟨_, y₀, hy₀_mem, rfl⟩
    fun _ ⟨d, hm, h⟩ ↦ h ▸ hle_all d hm) ?_
  have hat : bf10 * bf01m y₀ = √A := by
    rw [hy₀_eq, hy₀_1, hy₀_0, div_self (by norm_num), Real.one_rpow, mul_one]
  exact hat ▸ mul_le_mul_of_nonneg_left
    (le_csSup ⟨_, fun _ ⟨d, hm, h⟩ ↦ h ▸ hle_all d hm⟩ ⟨y₀, hy₀_mem, rfl⟩) hbf_pos.le

/-- Unified closed form of `anovaGESSA10` for any matched-exponent prior $q_0 - 1 = q_1 - m$. -/
theorem anovaGESSA10_matched_eq (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hq : q₀ - 1 = q₁ - (m : ℝ))
    {T : Finset ι} (hT : T.Nonempty) {yTrain : ι → Fin (m + 1) → ℝ}
    (hproper : ∀ ℓ ∈ T, yTrain ℓ ∈ anovaProperMTS g_mts)
    (hR₁ : 0 < rss (anovaDesign₁ g) y) (hd : 0 < (n : ℝ) - 1 + q₀) (hdm : 0 < (m : ℝ) + q₀) :
    anovaGESSA10 g g_mts c₀ c₁ q₀ q₁ T hT yTrain y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ ((n : ℝ) - 1 + q₀) *
        T.sup' hT (fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
          rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ ((m : ℝ) + q₀))) := by
  rw [anovaGESSA10]
  set bf01m := fun ℓ ↦ bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ q₀)
    (linearModelMarginal (anovaDesign₁ g_mts) c₁ q₁) (yTrain ℓ)
  set rpowm := fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
    rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ ((m : ℝ) + q₀)
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  obtain ⟨ℓ₀, hℓ₀, hmax₁⟩ := Finset.exists_mem_eq_sup' hT bf01m
  obtain ⟨ℓ₁, hℓ₁, hmax₂⟩ := Finset.exists_mem_eq_sup' hT rpowm
  have ⟨hbf_pos, hpt₀⟩ := anova_matched_bf10_point hg hgm hc₀ hc₁ hq hR₁ hd hdm (hproper ℓ₀ hℓ₀)
  have hpt₁ := (anova_matched_bf10_point hg hgm hc₀ hc₁ hq hR₁ hd hdm (hproper ℓ₁ hℓ₁)).2
  refine le_antisymm ?_ ?_
  · rw [hmax₁, hpt₀]; exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := rpowm) hℓ₀) (by positivity))
  · rw [hmax₂, ← hpt₁]; exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := bf01m) hℓ₁) hbf_pos.le

/-- Empirical SS Bayes factor $B_{10}^{GESSA}$ for one-way ANOVA under the Full Jeffreys prior
($q_0 = 1$, $q_1 = m$). -/
theorem anovaGESSA10_fullJeffreys_eq (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Fin (m + 1) → ℝ} (hproper : ∀ ℓ ∈ T, yTrain ℓ ∈ anovaProperMTS g_mts)
    (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGESSA10 g g_mts c₀ c₁ 1 (m : ℝ) T hT yTrain y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ n *
        T.sup' hT (fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
          rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr <| by
    rw [← sum_groupSize g]
    exact Finset.sum_pos (fun j _ ↦ hg j) ⟨⟨0, hgm.elim fun j₀ _ ↦ Fin.pos j₀⟩, Finset.mem_univ _⟩
  rw [anovaGESSA10_matched_eq hg hgm hc₀ hc₁ (by ring) hT hproper hR₁ (by linarith) (by positivity)]
  simp only [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, Real.rpow_natCast,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Reciprocal empirical SS Bayes factor $B_{01}^{GESSA}$ for one-way ANOVA under the Full
Jeffreys prior ($q_0 = 1$, $q_1 = m$) in residual-sum-of-squares form. -/
theorem anovaGESSA01_fullJeffreys_eq_rss (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Fin (m + 1) → ℝ} (hproper : ∀ ℓ ∈ T, yTrain ℓ ∈ anovaProperMTS g_mts)
    (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGESSA01 g g_mts c₀ c₁ 1 (m : ℝ) T hT yTrain y =
      √((((m : ℝ) + 1) / 2) * ((∏ j : Fin m, (groupSize g j : ℝ)) / (n : ℝ)) *
        (rss (anovaDesign₁ g) y / rss (anovaDesign₀ n) y) ^ n *
        T.inf' hT (fun ℓ ↦ (rss (anovaDesign₀ (m + 1)) (yTrain ℓ) /
          rss (anovaDesign₁ g_mts) (yTrain ℓ)) ^ (m + 1))) := by
  have hm_pos : 0 < m := hgm.elim fun j₀ _ ↦ Fin.pos j₀
  have hn_pos : 0 < n := by
    rw [← sum_groupSize g]; exact Finset.sum_pos (fun j _ ↦ hg j) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  have hpos_m : ∀ ℓ ∈ T, 0 < bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ 1)
      (linearModelMarginal (anovaDesign₁ g_mts) c₁ (m : ℝ)) (yTrain ℓ) := fun ℓ hℓ ↦ by
    have hR₁m := hproper ℓ hℓ
    have hR₀m := lt_of_lt_of_le hR₁m
      (rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hgm) (yTrain ℓ))
    exact bayesFactor_pos
      (linearModelMarginal_pos (anovaDesign₀_injective (Nat.succ_pos m)) hc₀ hR₀m
        (by push_cast; linarith))
      (linearModelMarginal_pos (anovaDesign₁_injective (groupSize_pos_of_isAnovaMTS hgm)) hc₁ hR₁m
        (by push_cast; linarith))
  have hinv_gessa : anovaGESSA01 g g_mts c₀ c₁ 1 (m : ℝ) T hT yTrain y =
      (anovaGESSA10 g g_mts c₀ c₁ 1 (m : ℝ) T hT yTrain y)⁻¹ := by
    rw [anovaGESSA01, anovaGESSA10, mul_inv, bayesFactor_eq_inv,
      inf'_bayesFactor_eq_inv_sup' hT hpos_m]
  have hinv_inf : (T.sup' hT (fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
        rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1)))⁻¹ =
      T.inf' hT (fun ℓ ↦ (rss (anovaDesign₀ (m + 1)) (yTrain ℓ) /
        rss (anovaDesign₁ g_mts) (yTrain ℓ)) ^ (m + 1)) := by
    obtain ⟨ℓ₁, hℓ₁, hmax⟩ := Finset.exists_mem_eq_sup' hT
      (fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
        rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1))
    obtain ⟨ℓ₂, hℓ₂, hmin⟩ := Finset.exists_mem_eq_inf' hT
      (fun ℓ ↦ (rss (anovaDesign₀ (m + 1)) (yTrain ℓ) /
        rss (anovaDesign₁ g_mts) (yTrain ℓ)) ^ (m + 1))
    have hpos_r : ∀ ℓ ∈ T, 0 < (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
        rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1) := fun ℓ hℓ ↦ by
      have h1 : 0 < rss (anovaDesign₁ g_mts) (yTrain ℓ) := hproper ℓ hℓ
      have h0 := lt_of_lt_of_le h1
        (rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hgm) (yTrain ℓ))
      positivity
    have hrecip : ∀ ℓ, ((rss (anovaDesign₁ g_mts) (yTrain ℓ) /
        rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1))⁻¹ =
        (rss (anovaDesign₀ (m + 1)) (yTrain ℓ) / rss (anovaDesign₁ g_mts) (yTrain ℓ)) ^ (m + 1) :=
      fun ℓ ↦ by rw [← inv_pow, inv_div]
    refine le_antisymm ?_ ?_
    · rw [hmin, ← hrecip ℓ₂]
      exact inv_anti₀ (hpos_r ℓ₂ hℓ₂) (Finset.le_sup'
        (f := fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
          rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ (m + 1)) hℓ₂)
    · rw [hmax, hrecip ℓ₁]
      exact Finset.inf'_le (f := fun ℓ ↦ (rss (anovaDesign₀ (m + 1)) (yTrain ℓ) /
        rss (anovaDesign₁ g_mts) (yTrain ℓ)) ^ (m + 1)) hℓ₁
  rw [hinv_gessa, anovaGESSA10_fullJeffreys_eq hg hgm hc₀ hc₁ hT hproper hR₁, ← Real.sqrt_inv,
    mul_inv, mul_inv, mul_inv, inv_div, inv_div, ← inv_pow, inv_div, hinv_inf]

/-- Repaired $F$-statistic form of $B_{01}^{GESSA_{FJP}}$ for one-way ANOVA ($q_0 = 1$,
$q_1 = m$), taking the minimum (rather than maximum) over observed training samples. -/
theorem anovaGESSA01_fullJeffreys_eq_fStatistic (hm : 1 < m) (hmn : m < n)
    (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    {T : Finset ι} (hT : T.Nonempty) {yTrain : ι → Fin (m + 1) → ℝ}
    (hproper : ∀ ℓ ∈ T, yTrain ℓ ∈ anovaProperMTS g_mts) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGESSA01 g g_mts c₀ c₁ 1 (m : ℝ) T hT yTrain y =
      √((((m : ℝ) + 1) / 2) * ((∏ j : Fin m, (groupSize g j : ℝ)) / (n : ℝ)) *
        (1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) *
          fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y)) ^ (-(n : ℝ)) *
        T.inf' hT (fun ℓ ↦ (1 + (((m : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) - m)) *
          fStatistic 1 m (m + 1) (rss (anovaDesign₀ (m + 1)) (yTrain ℓ))
            (rss (anovaDesign₁ g_mts) (yTrain ℓ))) ^ (m + 1))) := by
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  have hfac : 1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) *
      fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y) =
      rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y := by
    have := rss_ratio_eq_one_add_fStatistic hm hmn hR₁.ne' (R₀ := rss (anovaDesign₀ n) y)
    push_cast at this; exact this.symm
  have hpow : (rss (anovaDesign₁ g) y / rss (anovaDesign₀ n) y) ^ n =
      (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
  rw [anovaGESSA01_fullJeffreys_eq_rss hg hgm hc₀ hc₁ hT hproper hR₁, hpow, ← hfac]
  congr 2; refine Finset.inf'_congr hT rfl fun ℓ hℓ ↦ ?_
  have h1 := hproper ℓ hℓ
  have hrat := rss_ratio_eq_one_add_fStatistic hm (Nat.lt_succ_self m) h1.ne'
    (R₀ := rss (anovaDesign₀ (m + 1)) (yTrain ℓ))
  push_cast at hrat ⊢; rw [hrat]

/-- Theoretical SS Bayes factor $B_{10}^{GSSA}$ under the Full Jeffreys prior ($q_0 = 1, q_1 = m$)
in residual-sum-of-squares form. -/
theorem anovaGSSA10_fullJeffreys_eq_rss (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGSSA10 g g_mts c₀ c₁ 1 (m : ℝ) y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr <| by
    rw [← sum_groupSize g]
    exact Finset.sum_pos (fun j _ ↦ hg j) ⟨⟨0, hgm.elim fun j₀ _ ↦ Fin.pos j₀⟩, Finset.mem_univ _⟩
  rw [anovaGSSA10_matched_eq hg hgm hc₀ hc₁ (by ring) hR₁ (by linarith) (by positivity)]
  simp [Real.rpow_natCast]

/-- Theoretical SS Bayes factor $B_{10}^{GSSA}$ under the Full Jeffreys prior ($q_0 = 1, q_1 = m$)
in $F$-statistic form. -/
theorem anovaGSSA10_fullJeffreys_eq_fStatistic (hm : 1 < m) (hmn : m < n)
    (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGSSA10 g g_mts c₀ c₁ 1 (m : ℝ) y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) *
          fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y)) ^ n) := by
  rw [anovaGSSA10_fullJeffreys_eq_rss hg hgm hc₀ hc₁ hR₁,
    rss_ratio_eq_one_add_fStatistic hm hmn hR₁.ne']; push_cast; rfl

/-- Equivalence of the Full Jeffreys theoretical ANOVA bound and the reciprocal
Spiegelhalter--Smith Bayes factor: $B_{10}^{GSSA_{FJP}} = (B_{01}^{SS})^{-1}$. -/
theorem anovaGSSA10_fullJeffreys_eq_inv_anovaSSBF01 (hm : 1 < m) (hmn : m < n)
    (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGSSA10 g g_mts c₀ c₁ 1 (m : ℝ) y =
      (anovaSSBF01 g (fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y)))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  have hfac : 0 < 1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) *
      fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y) := by
    have heq := rss_ratio_eq_one_add_fStatistic hm hmn hR₁.ne' (R₀ := rss (anovaDesign₀ n) y)
    push_cast at heq; rw [← heq]; positivity
  rw [anovaGSSA10_fullJeffreys_eq_fStatistic hm hmn hg hgm hc₀ hc₁ hR₁, anovaSSBF01,
    ← Real.sqrt_inv]
  congr 1; field_simp [hn_pos.ne', hprod.ne', (pow_pos hfac n).ne',
    show ((m : ℝ) + 1) ≠ 0 by positivity]

/-- As $p \to 0^+$, the Fisher--Snedecor calibrated Bayes factor $B_{01}^{SS}(p)$ converges
to $0$. -/
theorem tendsto_anovaSSBF01OfPValue_nhdsGT_zero (hm : 1 < m) (hmn : m < n) (g : Fin n → Fin m) :
    Tendsto (anovaSSBF01OfPValue g) (𝓝[>] 0) (𝓝 0) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have hnm : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ sub_lt_self 1 (Set.mem_Ioi.mp hp)⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  have hden := (tendsto_pow_atTop (by omega : n ≠ 0)).comp (tendsto_atTop_add_const_left _ (1 : ℝ)
    (((tendsto_quantile_fisherSnedecorMeasure_nhdsLT_one hm1 hnm).comp h1p).const_mul_atTop
      (div_pos hm1 hnm)))
  unfold anovaSSBF01OfPValue anovaSSBF01
  simpa only [Real.sqrt_zero, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hden)

/-- Exact full-sample Bayes factor $B^N_{10}(\mathbf{y})$ for one-way ANOVA under the reference
prior ($q_0 = q_1 = 0$), showing exact RSS exponents $(n - 1)/2$ and $(n - m)/2$ and the
non-canceling Gamma ratio. -/
theorem anova_referencePrior_bf10_eq (hm : 0 < m) (hmn : m < n) (hg : ∀ j, 0 < groupSize g j)
    (hc₁ : c₁ ≠ 0) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    bayesFactor (linearModelMarginal (anovaDesign₁ g) c₁ 0)
        (linearModelMarginal (anovaDesign₀ n) c₀ 0) y =
      (c₁ / c₀) * π ^ (((m : ℝ) - 1) / 2) * √((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (Real.Gamma (((n : ℝ) - m) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)) *
        (rss (anovaDesign₀ n) y ^ (((n : ℝ) - 1) / 2) /
          rss (anovaDesign₁ g) y ^ (((n : ℝ) - m) / 2)) := by
  have hn_pos : 0 < n := by omega
  have hR₀ := lt_of_lt_of_le hR₁ (rss_anovaDesign₁_le_anovaDesign₀ hg y)
  have hprod : (0 : ℝ) < ∏ j : Fin m, (groupSize g j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hg j)
  have hnm : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [bayesFactor_eq_inv, linearModel_bf01_eq (anovaDesign₀_injective hn_pos)
      (anovaDesign₁_injective hg) hc₁ hR₀ hR₁ (by push_cast; linarith) (by linarith),
    anovaDesign₀_det, anovaDesign₁_det, show (2 : ℝ) ^ (((0 : ℝ) - 0) / 2) = 1 by norm_num,
    mul_one, Nat.cast_one, add_zero, add_zero]
  rw [mul_inv, mul_inv, mul_inv, mul_inv, inv_div, inv_div, inv_div, ← Real.sqrt_inv, inv_div,
    ← Real.rpow_neg Real.pi_pos.le, show -((1 - (m : ℝ)) / 2) = ((m : ℝ) - 1) / 2 by ring]; ring

/-- Exact $B^N_{01}(\mathbf{y}(\ell))$ on a proper ANOVA minimal training sample under the
reference prior ($q_0 = q_1 = 0$). -/
theorem anovaMTS_referencePrior_bf01_eq (hgm : IsAnovaMTS g_mts) (hc₁ : c₁ ≠ 0)
    {y_mts : Fin (m + 1) → ℝ} (hy : y_mts ∈ anovaProperMTS g_mts) :
    bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ 0)
        (linearModelMarginal (anovaDesign₁ g_mts) c₁ 0) y_mts =
      (c₀ / c₁) * π ^ ((1 - (m : ℝ)) / 2) * √(2 / ((m : ℝ) + 1)) *
        (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (1 / 2)) *
        (rss (anovaDesign₁ g_mts) y_mts ^ ((1 : ℝ) / 2) /
          rss (anovaDesign₀ (m + 1)) y_mts ^ ((m : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hgm.elim fun j₀ _ ↦ Fin.pos j₀)
  have hR₀m := lt_of_lt_of_le hy
    (rss_anovaDesign₁_le_anovaDesign₀ (groupSize_pos_of_isAnovaMTS hgm) y_mts)
  rw [linearModel_bf01_eq (anovaDesign₀_injective (Nat.succ_pos m))
    (anovaDesign₁_injective (groupSize_pos_of_isAnovaMTS hgm)) hc₁ hR₀m hy
    (by push_cast; linarith) (by push_cast; norm_num),
    anovaMTS_det₁ hgm, anovaDesign₀_det, show (2 : ℝ) ^ (((0 : ℝ) - 0) / 2) = 1 by norm_num,
    mul_one]
  push_cast
  rw [show ((m : ℝ) + 1 - (m : ℝ) + 0) / 2 = (1 : ℝ) / 2 by ring,
    show ((m : ℝ) + 1 - 1 + 0) / 2 = (m : ℝ) / 2 by ring]; ring

/-- Reference prior unboundedness for one-way ANOVA: for $m \ge 2$ and every $M \in \mathbb{R}$,
there exists a proper ANOVA minimal training sample with $B^N_{01}(\mathbf{y}(\ell)) > M$. -/
theorem anova_referencePrior_unbounded (hm : 2 ≤ m) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (M : ℝ) :
    ∃ y_mts ∈ anovaProperMTS g_mts,
      M < bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ 0)
        (linearModelMarginal (anovaDesign₁ g_mts) c₁ 0) y_mts := by
  set C : ℝ := (c₀ / c₁) * π ^ ((1 - (m : ℝ)) / 2) * √(2 / ((m : ℝ) + 1)) *
    (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (1 / 2))
  set α : ℝ := ((m : ℝ) - 1) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hC : 0 < C := by
    have := Real.Gamma_pos_of_pos (show 0 < (m : ℝ) / 2 by positivity)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num); positivity
  have hα : 0 < α := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    dsimp only [α]; linarith
  set K : ℝ := max 1 ((max M 0 + 1) / C); set ε : ℝ := √(K ^ (-(1 / α)) / 2)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hε_sq : 2 * ε ^ 2 = K ^ (-(1 / α)) := by rw [Real.sq_sqrt (by positivity)]; ring
  have h2ε : 0 < 2 * ε ^ 2 := by rw [hε_sq]; positivity
  obtain ⟨y_mts, hy0, hy1⟩ := exists_anovaMTS_sample_rss_eq hgm ε
  have hy_mem : y_mts ∈ anovaProperMTS g_mts := by
    change 0 < rss (anovaDesign₁ g_mts) y_mts; rw [hy1]; exact h2ε
  refine ⟨y_mts, hy_mem, ?_⟩
  rw [anovaMTS_referencePrior_bf01_eq hgm hc₁.ne' hy_mem, hy1, hy0, ← Real.rpow_sub h2ε,
    show (1 : ℝ) / 2 - (m : ℝ) / 2 = -α by dsimp only [α]; ring, hε_sq,
    ← Real.rpow_mul hK.le, show -(1 / α) * -α = 1 by field_simp [hα.ne'], Real.rpow_one]
  linarith [le_max_left M 0, (div_le_iff₀' hC).mp (le_max_right 1 ((max M 0 + 1) / C))]

/-- Reference prior non-existence for one-way ANOVA: for $m \ge 2$, $B^N_{01}(D)$ is unbounded
above on proper minimal training samples, so the theoretical SS/IBF bound does not exist. -/
theorem anova_referencePrior_not_bddAbove (hm : 2 ≤ m) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ¬ BddAbove (bayesFactor (linearModelMarginal (anovaDesign₀ (m + 1)) c₀ 0)
      (linearModelMarginal (anovaDesign₁ g_mts) c₁ 0) '' anovaProperMTS g_mts) := by
  rintro ⟨M, hM⟩
  obtain ⟨y_mts, hy, hgt⟩ := anova_referencePrior_unbounded hm hgm hc₀ hc₁ M
  exact not_lt_of_ge (hM ⟨y_mts, hy, rfl⟩) hgt

/-- Empirical SS Bayes factor $B_{10}^{GESSA}$ for one-way ANOVA under the Modified Jeffreys
prior ($q_0 = 0$, $q_1 = m - 1$). -/
theorem anovaGESSA10_modifiedJeffreys_eq (hn : 2 ≤ n) (hg : ∀ j, 0 < groupSize g j)
    (hgm : IsAnovaMTS g_mts) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    {T : Finset ι} (hT : T.Nonempty) {yTrain : ι → Fin (m + 1) → ℝ}
    (hproper : ∀ ℓ ∈ T, yTrain ℓ ∈ anovaProperMTS g_mts) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGESSA10 g g_mts c₀ c₁ 0 ((m : ℝ) - 1) T hT yTrain y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ (n - 1) *
        T.sup' hT (fun ℓ ↦ (rss (anovaDesign₁ g_mts) (yTrain ℓ) /
          rss (anovaDesign₀ (m + 1)) (yTrain ℓ)) ^ m)) := by
  have hdm : 0 < (m : ℝ) + 0 := by
    rw [add_zero]; exact Nat.cast_pos.mpr (hgm.elim fun j₀ _ ↦ Fin.pos j₀)
  have hdn : 0 < (n : ℝ) - 1 + 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1 : (n : ℝ) - 1 + 0 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [anovaGESSA10_matched_eq hg hgm hc₀ hc₁ (by ring) hT hproper hR₁ hdn hdm, hn1]
  simp only [add_zero, Real.rpow_natCast]

/-- Theoretical SS Bayes factor $B_{10}^{GSSA}$ for one-way ANOVA under the Modified Jeffreys
prior ($q_0 = 0$, $q_1 = m - 1$) in residual-sum-of-squares form. -/
theorem anovaGSSA10_modifiedJeffreys_eq_rss (hn : 2 ≤ n) (hg : ∀ j, 0 < groupSize g j)
    (hgm : IsAnovaMTS g_mts) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGSSA10 g g_mts c₀ c₁ 0 ((m : ℝ) - 1) y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (rss (anovaDesign₀ n) y / rss (anovaDesign₁ g) y) ^ (n - 1)) := by
  have hdm : 0 < (m : ℝ) + 0 := by
    rw [add_zero]; exact Nat.cast_pos.mpr (hgm.elim fun j₀ _ ↦ Fin.pos j₀)
  have hdn : 0 < (n : ℝ) - 1 + 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1 : (n : ℝ) - 1 + 0 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [anovaGSSA10_matched_eq hg hgm hc₀ hc₁ (by ring) hR₁ hdn hdm, hn1, Real.rpow_natCast]

/-- Theoretical SS Bayes factor $B_{10}^{GSSA}$ for one-way ANOVA under the Modified Jeffreys
prior ($q_0 = 0$, $q_1 = m - 1$) in $F$-statistic form. -/
theorem anovaGSSA10_modifiedJeffreys_eq_fStatistic (hm : 1 < m) (hmn : m < n)
    (hg : ∀ j, 0 < groupSize g j) (hgm : IsAnovaMTS g_mts)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hR₁ : 0 < rss (anovaDesign₁ g) y) :
    anovaGSSA10 g g_mts c₀ c₁ 0 ((m : ℝ) - 1) y =
      √((2 / ((m : ℝ) + 1)) * ((n : ℝ) / ∏ j : Fin m, (groupSize g j : ℝ)) *
        (1 + (((m : ℝ) - 1) / ((n : ℝ) - m)) *
          fStatistic 1 m n (rss (anovaDesign₀ n) y) (rss (anovaDesign₁ g) y)) ^ (n - 1)) := by
  rw [anovaGSSA10_modifiedJeffreys_eq_rss (by omega) hg hgm hc₀ hc₁ hR₁,
    rss_ratio_eq_one_add_fStatistic hm hmn hR₁.ne']; push_cast; rfl

/-! ### Counterexamples for Chapter 7 Statement Discrepancies -/

private lemma anova2x2_stats :
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let g_mts : Fin 3 → Fin 2 := ![0, 0, 1]
    let y : Fin 4 → ℝ := ![0, 2, 1, 3]
    let y₁ : Fin 3 → ℝ := ![1, -1, 0]
    let y₂ : Fin 3 → ℝ := ![1, -1, 3]
    (∀ j, groupSize g j = 2) ∧ IsAnovaMTS g_mts ∧
      rss (anovaDesign₀ 4) y = 5 ∧ rss (anovaDesign₁ g) y = 4 ∧
      rss (anovaDesign₀ 3) y₁ = 2 ∧ rss (anovaDesign₁ g_mts) y₁ = 2 ∧
      rss (anovaDesign₀ 3) y₂ = 8 ∧ rss (anovaDesign₁ g_mts) y₂ = 2 := by
  intro g g_mts y y₁ y₂
  have hg : ∀ j : Fin 2, groupSize g j = 2 := fun j ↦ by
    fin_cases j <;> decide
  have hgm : IsAnovaMTS g_mts := ⟨0, by decide, fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · decide⟩
  have hgpos : ∀ j, 0 < groupSize g j := fun j ↦ by rw [hg j]; norm_num
  have hgmpos := groupSize_pos_of_isAnovaMTS hgm
  have hR0y : rss (anovaDesign₀ 4) y = 5 := by
    rw [rss_anovaDesign₀ (by norm_num), Fin.sum_univ_four]
    simp [sampleMean_apply, Fin.sum_univ_four, y]; norm_num
  have hR1y : rss (anovaDesign₁ g) y = 4 := by
    rw [rss_anovaDesign₁ hgpos, Fin.sum_univ_four]
    have hg0 : g 0 = 0 := rfl; have hg1 : g 1 = 0 := rfl
    have hg2 : g 2 = 1 := rfl; have hg3 : g 3 = 1 := rfl
    have hf0 : (Finset.univ.filter fun k : Fin 4 ↦ g k = 0) = {0, 1} := by decide
    have hf1 : (Finset.univ.filter fun k : Fin 4 ↦ g k = 1) = {2, 3} := by decide
    simp only [hg0, hg1, hg2, hg3, hf0, hf1, finsetSampleMean_apply]
    norm_num [y]
  have hR0y1 : rss (anovaDesign₀ 3) y₁ = 2 := by
    rw [rss_anovaDesign₀ (by norm_num), Fin.sum_univ_three]
    simp [sampleMean_apply, Fin.sum_univ_three, y₁]; norm_num
  have hR1y1 : rss (anovaDesign₁ g_mts) y₁ = 2 := by
    rw [rss_anovaDesign₁ hgmpos, Fin.sum_univ_three]
    have h0 : g_mts 0 = 0 := rfl; have h1 : g_mts 1 = 0 := rfl; have h2 : g_mts 2 = 1 := rfl
    have hf0 : (Finset.univ.filter fun k : Fin 3 ↦ g_mts k = 0) = {0, 1} := by decide
    have hf1 : (Finset.univ.filter fun k : Fin 3 ↦ g_mts k = 1) = {2} := by decide
    simp only [h0, h1, h2, hf0, hf1, finsetSampleMean_apply]
    norm_num [y₁]
  have hR0y2 : rss (anovaDesign₀ 3) y₂ = 8 := by
    rw [rss_anovaDesign₀ (by norm_num), Fin.sum_univ_three]
    simp [sampleMean_apply, Fin.sum_univ_three, y₂]; norm_num
  have hR1y2 : rss (anovaDesign₁ g_mts) y₂ = 2 := by
    rw [rss_anovaDesign₁ hgmpos, Fin.sum_univ_three]
    have h0 : g_mts 0 = 0 := rfl; have h1 : g_mts 1 = 0 := rfl; have h2 : g_mts 2 = 1 := rfl
    have hf0 : (Finset.univ.filter fun k : Fin 3 ↦ g_mts k = 0) = {0, 1} := by decide
    have hf1 : (Finset.univ.filter fun k : Fin 3 ↦ g_mts k = 1) = {2} := by decide
    simp only [h0, h1, h2, hf0, hf1, finsetSampleMean_apply]
    norm_num [y₂]
  exact ⟨hg, hgm, hR0y, hR1y, hR0y1, hR1y1, hR0y2, hR1y2⟩

/-- Counterexample on full-rank 2-group ANOVA carriers (`n = 4, m = 2`, `y = ![0, 2, 1, 3]`):
under both matched Full Jeffreys ($q_0 = 1, q_1 = 2$) and unmatched Reference ($q_0 = q_1 = 0$)
priors, the exact Bayes factor $B^N_{01}(\mathbf{y})$ disagrees with the $(4\pi)^{(p_0 - p_1)/2}$
formula with omitted Gamma ratio. -/
theorem linearModel_bf01_fourPi_erratum :
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let y : Fin 4 → ℝ := ![0, 2, 1, 3]
    bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 1)
        (linearModelMarginal (anovaDesign₁ g) 1 2) y = (16 / 25) / √(2 * π) ∧
      bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 1)
          (linearModelMarginal (anovaDesign₁ g) 1 2) y ≠
        √((4 * π) ^ ((1 : ℝ) - 2) *
          ((gramMatrix (anovaDesign₁ g)).det / (gramMatrix (anovaDesign₀ 4)).det) *
          (rss (anovaDesign₁ g) y ^ ((4 : ℝ) + 2 - 2) /
            rss (anovaDesign₀ 4) y ^ ((4 : ℝ) + 1 - 1))) ∧
      bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 0)
          (linearModelMarginal (anovaDesign₁ g) 1 0) y = 2 / (5 * √5) ∧
      bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 0)
          (linearModelMarginal (anovaDesign₁ g) 1 0) y ≠
        √((4 * π) ^ ((1 : ℝ) - 2) *
          ((gramMatrix (anovaDesign₁ g)).det / (gramMatrix (anovaDesign₀ 4)).det) *
          (rss (anovaDesign₁ g) y ^ ((4 : ℝ) + 0 - 2) /
            rss (anovaDesign₀ 4) y ^ ((4 : ℝ) + 0 - 1))) := by
  intro g y
  obtain ⟨hg, _, hR0, hR1, _, _, _, _⟩ := anova2x2_stats
  have hgpos : ∀ j, 0 < groupSize g j := fun j ↦ by rw [hg j]; norm_num
  have hdet0 : (gramMatrix (anovaDesign₀ 4)).det = 4 := by rw [anovaDesign₀_det]; norm_num
  have hdet1 : (gramMatrix (anovaDesign₁ g)).det = 4 := by
    rw [anovaDesign₁_det, Fin.prod_univ_two, hg 0, hg 1]; norm_num
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have h5 : (5 : ℝ) ^ (3 / 2 : ℝ) = 5 * √5 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 5),
      Real.rpow_one, ← Real.sqrt_eq_rpow]; ring
  have hpi_inv : π ^ (-(1 / 2 : ℝ)) = (√π)⁻¹ := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have h2_inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hfjp : bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 1)
      (linearModelMarginal (anovaDesign₁ g) 1 2) y = (16 / 25) / √(2 * π) := by
    rw [linearModel_bf01_eq (anovaDesign₀_injective (by norm_num)) (anovaDesign₁_injective hgpos)
      one_ne_zero (by linarith) (by linarith) (by norm_num) (by norm_num),
      hdet0, hdet1, hR0, hR1]
    norm_num [Real.Gamma_two]
    rw [hpi_inv, h2_inv]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have href : bayesFactor (linearModelMarginal (anovaDesign₀ 4) 1 0)
      (linearModelMarginal (anovaDesign₁ g) 1 0) y = 2 / (5 * √5) := by
    rw [linearModel_bf01_eq (anovaDesign₀_injective (by norm_num)) (anovaDesign₁_injective hgpos)
      one_ne_zero (by linarith) (by linarith) (by norm_num) (by norm_num),
      hdet0, hdet1, hR0, hR1]
    norm_num [hG32, h5, hpi_inv]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)).ne']; ring
  refine ⟨hfjp, fun heq ↦ ?_, href, fun heq ↦ ?_⟩
  · rw [hfjp, hdet0, hdet1, hR0, hR1] at heq
    have hsq := congrArg (· ^ 2) heq
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    norm_num [Real.rpow_neg_one] at hsq
    field_simp [Real.pi_pos.ne'] at hsq
    linarith [Real.pi_pos]
  · rw [href, hdet0, hdet1, hR0, hR1] at heq
    have hsq := congrArg (· ^ 2) heq
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    norm_num [Real.rpow_neg_one] at hsq
    field_simp [Real.pi_pos.ne'] at hsq
    linarith [Real.pi_gt_three]

/-- Counterexample showing the $F$-statistic formula for $B_{01}^{GESSA_{FJP}}$ requires $\min_\ell$
rather than $\max_\ell$: on two proper 2-group ANOVA training samples with $F = 0 < 3 = F'$,
substituting $\max$ yields a value strictly greater than `anovaGESSA01`. -/
theorem anovaGESSA01_fullJeffreys_max_erratum :
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let g_mts : Fin 3 → Fin 2 := ![0, 0, 1]
    let y : Fin 4 → ℝ := ![0, 2, 1, 3]
    let yTrain : Fin 2 → Fin 3 → ℝ := ![![1, -1, 0], ![1, -1, 3]]
    let hT : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    anovaGESSA01 g g_mts 1 1 1 2 Finset.univ hT yTrain y <
      √((((2 : ℝ) + 1) / 2) * ((∏ j : Fin 2, (groupSize g j : ℝ)) / (4 : ℝ)) *
        (1 + (((2 : ℝ) - 1) / ((4 : ℝ) - 2)) *
          fStatistic 1 2 4 (rss (anovaDesign₀ 4) y) (rss (anovaDesign₁ g) y)) ^ (-(4 : ℝ)) *
        Finset.univ.sup' hT (fun ℓ ↦ (1 + (((2 : ℝ) - 1) / (((2 + 1 : ℕ) : ℝ) - 2)) *
          fStatistic 1 2 3 (rss (anovaDesign₀ 3) (yTrain ℓ))
            (rss (anovaDesign₁ g_mts) (yTrain ℓ))) ^ 3)) := by
  intro g g_mts y yTrain hT
  obtain ⟨hg, hgm, hR0, hR1, hR0_1, hR1_1, hR0_2, hR1_2⟩ := anova2x2_stats
  have hgpos : ∀ j, 0 < groupSize g j := fun j ↦ by rw [hg j]; norm_num
  have hprop : ∀ ℓ ∈ (Finset.univ : Finset (Fin 2)), yTrain ℓ ∈ anovaProperMTS g_mts := fun ℓ _ ↦ by
    change 0 < rss (anovaDesign₁ g_mts) (yTrain ℓ)
    fin_cases ℓ
    · change 0 < rss (anovaDesign₁ g_mts) ![1, -1, 0]; linarith
    · change 0 < rss (anovaDesign₁ g_mts) ![1, -1, 3]; linarith
  change anovaGESSA01 g g_mts 1 1 1 ((2 : ℕ) : ℝ) Finset.univ hT yTrain y < _
  rw [anovaGESSA01_fullJeffreys_eq_fStatistic (by norm_num) (by norm_num) hgpos hgm zero_lt_one
    zero_lt_one hT hprop (by linarith)]
  have hprod : (∏ j : Fin 2, (groupSize g j : ℝ)) = 4 := by
    rw [Fin.prod_univ_two, hg 0, hg 1]; norm_num
  have hFy : fStatistic 1 2 4 (rss (anovaDesign₀ 4) y) (rss (anovaDesign₁ g) y) = 1 / 2 := by
    rw [fStatistic, hR0, hR1]; norm_num
  have hF0 : fStatistic 1 2 3 (rss (anovaDesign₀ 3) (yTrain 0))
      (rss (anovaDesign₁ g_mts) (yTrain 0)) = 0 := by
    change fStatistic 1 2 3 (rss (anovaDesign₀ 3) ![1, -1, 0])
      (rss (anovaDesign₁ ![0, 0, 1]) ![1, -1, 0]) = 0
    rw [fStatistic, hR0_1, hR1_1]; norm_num
  have hF1 : fStatistic 1 2 3 (rss (anovaDesign₀ 3) (yTrain 1))
      (rss (anovaDesign₁ g_mts) (yTrain 1)) = 3 := by
    change fStatistic 1 2 3 (rss (anovaDesign₀ 3) ![1, -1, 3])
      (rss (anovaDesign₁ ![0, 0, 1]) ![1, -1, 3]) = 3
    rw [fStatistic, hR0_2, hR1_2]; norm_num
  let term : Fin 2 → ℝ := fun ℓ ↦ (1 + (((2 : ℝ) - 1) / (((2 + 1 : ℕ) : ℝ) - 2)) *
    fStatistic 1 2 3 (rss (anovaDesign₀ 3) (yTrain ℓ)) (rss (anovaDesign₁ g_mts) (yTrain ℓ))) ^ 3
  have ht0 : term 0 = 1 := by dsimp only [term]; rw [hF0]; norm_num
  have ht1 : term 1 = 64 := by dsimp only [term]; rw [hF1]; norm_num
  have hinf : Finset.univ.inf' hT term = 1 := by
    refine le_antisymm (ht0 ▸ Finset.inf'_le (f := term) (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
    fin_cases ℓ
    · change 1 ≤ term 0; rw [ht0]
    · change 1 ≤ term 1; rw [ht1]; norm_num
  have hsup : Finset.univ.sup' hT term = 64 := by
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ _ ↦ ?_)
      (ht1 ▸ Finset.le_sup' (f := term) (Finset.mem_univ 1))
    fin_cases ℓ
    · change term 0 ≤ 64; rw [ht0]; norm_num
    · change term 1 ≤ 64; rw [ht1]
  have hinf_lhs : (Finset.univ.inf' hT fun ℓ ↦ (1 + (((2 : ℕ) : ℝ) - 1) /
      (((2 + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * fStatistic 1 2 (2 + 1)
        (rss (anovaDesign₀ (2 + 1)) (yTrain ℓ)) (rss (anovaDesign₁ g_mts) (yTrain ℓ))) ^ (2 + 1)) =
      1 := by
    convert hinf using 2
  rw [hprod, hFy, hinf_lhs]
  change _ < √((((2 : ℝ) + 1) / 2) * (4 / 4) * (1 + (2 - 1) / (4 - 2) * (1 / 2)) ^ (-(4 : ℝ)) *
    Finset.univ.sup' hT term)
  rw [hsup]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num [Real.rpow_neg])

/-- Counterexample on genuine 2-group ANOVA carriers (`n = 4, m = 2`, `y = ![0, 2, 1, 3]`,
`y_mts = ![1, -1, 0]`): the exact reference-prior ($q_0 = q_1 = 0$) trained Bayes factor
$B^N_{10}(\mathbf{y}) B^N_{01}(\mathbf{y}(\ell))$ equals $5\sqrt{5} / (2\pi\sqrt{3})$, strictly
disagreeing with the unshifted-exponent formula
$\sqrt{\frac{2}{3} \frac{4}{4} \frac{R_0(\mathbf{y})^5}{R_1(\mathbf{y})^1}
(1 / R_0(\mathbf{y}(\ell)))^2} = \sqrt{3125 / 24}$. -/
theorem anova_referencePrior_trained_bf10_erratum :
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let g_mts : Fin 3 → Fin 2 := ![0, 0, 1]
    let y : Fin 4 → ℝ := ![0, 2, 1, 3]
    let y_mts : Fin 3 → ℝ := ![1, -1, 0]
    bayesFactor (linearModelMarginal (anovaDesign₁ g) 1 0)
        (linearModelMarginal (anovaDesign₀ 4) 1 0) y *
      bayesFactor (linearModelMarginal (anovaDesign₀ 3) 1 0)
        (linearModelMarginal (anovaDesign₁ g_mts) 1 0) y_mts = 5 * √5 / (2 * π * √3) ∧
    bayesFactor (linearModelMarginal (anovaDesign₁ g) 1 0)
        (linearModelMarginal (anovaDesign₀ 4) 1 0) y *
      bayesFactor (linearModelMarginal (anovaDesign₀ 3) 1 0)
        (linearModelMarginal (anovaDesign₁ g_mts) 1 0) y_mts ≠
      √(((gramMatrix (anovaDesign₁ g_mts)).det / (gramMatrix (anovaDesign₀ 3)).det) *
        ((gramMatrix (anovaDesign₀ 4)).det / (gramMatrix (anovaDesign₁ g)).det) *
        (rss (anovaDesign₀ 4) y ^ (4 + 1) / rss (anovaDesign₁ g) y ^ (4 - (2 + 1))) *
        (1 / rss (anovaDesign₀ 3) y_mts) ^ 2) := by
  intro g g_mts y y_mts
  obtain ⟨hg, hgm, hR0, hR1, hR0m, hR1m, _, _⟩ := anova2x2_stats
  have hgpos : ∀ j, 0 < groupSize g j := fun j ↦ by rw [hg j]; norm_num
  have hprod : (∏ j : Fin 2, (groupSize g j : ℝ)) = 4 := by
    rw [Fin.prod_univ_two, hg 0, hg 1]; norm_num
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have h5 : (5 : ℝ) ^ (3 / 2 : ℝ) = 5 * √5 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 5),
      Real.rpow_one, ← Real.sqrt_eq_rpow]; ring
  have hval : bayesFactor (linearModelMarginal (anovaDesign₁ g) 1 0)
        (linearModelMarginal (anovaDesign₀ 4) 1 0) y *
      bayesFactor (linearModelMarginal (anovaDesign₀ 3) 1 0)
        (linearModelMarginal (anovaDesign₁ g_mts) 1 0) y_mts = 5 * √5 / (2 * π * √3) := by
    rw [anova_referencePrior_bf10_eq (by norm_num) (by norm_num) hgpos one_ne_zero (by linarith),
      anovaMTS_referencePrior_bf01_eq hgm one_ne_zero (by change 0 < rss _ _; linarith),
      hprod, hR0, hR1, hR0m, hR1m]
    norm_num [hG32, h5, Real.Gamma_one_half_eq]
    rw [show π ^ ((1 / 2 : ℝ)) = √π by rw [← Real.sqrt_eq_rpow],
      show π ^ (-(1 / 2 : ℝ)) = (√π)⁻¹ by rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow],
      show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 by rw [← Real.sqrt_eq_rpow]]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
      (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)).ne']
    rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]; ring
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval, anovaMTS_det₁ hgm, anovaDesign₀_det, anovaDesign₀_det, anovaDesign₁_det, hprod,
    hR0, hR1, hR0m] at heq
  have hsq := congrArg (· ^ 2) heq
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq
  have hpi2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlt : 125 / (4 * π ^ 2 * 3) < 3125 / 24 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

end AnovaBayesFactors

end Papers.arxiv_2402_06112
