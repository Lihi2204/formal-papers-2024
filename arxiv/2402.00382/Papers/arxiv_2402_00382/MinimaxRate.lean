module

public import PaperLib.Statistics.HighDimensional.SequenceMinimax
public import Papers.arxiv_2402_00382.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_00382.SoftThresholdOLS
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Minimax Estimation Rates and Gaussian Sequence-Model Reduction

Exact decision-theoretic reduction from fixed-design Gaussian linear regression over bounded
minimum-singular-value design classes $\mathcal{X}_{n, d}(B)$ to the $d$-dimensional Gaussian
sequence model under arbitrary convex losses, together with non-asymptotic minimax $\ell_2^2$
estimation rates over weak-sparsity ($p \in (0, 1]$) and hard-sparsity ($p = 0$) $\ell_p$ balls
for both $\mathcal{X}_{n, d}(B)$ and $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$.

## Main declarations

- **Convex-loss minimax risks & reduction**: `Papers.«arxiv-2402.00382».convexLossExp`,
  `Papers.«arxiv-2402.00382».convexLossExp_eq_lintegral_of_nonneg`,
  `Papers.«arxiv-2402.00382».seqMinimaxRisk`,
  `Papers.«arxiv-2402.00382».regMinimaxRisk`, `Papers.«arxiv-2402.00382».reductionEstimator`,
  `Papers.«arxiv-2402.00382».measurable_reductionEstimator`,
  `Papers.«arxiv-2402.00382».regMinimaxRisk_eq_seqMinimaxRisk`,
  `Papers.«arxiv-2402.00382».regMinimaxRisk_ne_seqMinimaxRisk_of_lt`.
- **Sparse regression minimax risks & bridge**: `Papers.«arxiv-2402.00382».sparseRegMinimaxRisk`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal`,
  `Papers.«arxiv-2402.00382».diagSparseRegMinimaxRisk`,
  `Papers.«arxiv-2402.00382».diagSparseRegMinimaxRiskReal`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRisk_le_diagSparseRegMinimaxRisk`,
  `Papers.«arxiv-2402.00382».gaussianSeqMinimaxRisk_toEReal_eq_seqMinimaxRisk`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRisk_toEReal_eq_regMinimaxRisk`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRisk_eq_gaussianSeqMinimaxRisk`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_eq_gaussianSeqMinimaxRiskReal`.
- **Gaussian sequence-model & sparse regression rates**:
  `Papers.«arxiv-2402.00382».inv_log_exp_mul_eq_one_div`,
  `Papers.«arxiv-2402.00382».gaussianSeqMinimaxRiskReal_weak_sparse_bounds`,
  `Papers.«arxiv-2402.00382».gaussianSeqMinimaxRiskReal_weak_sparse_bounds_six`,
  `Papers.«arxiv-2402.00382».gaussianSeqMinimaxRiskReal_hard_sparse_bounds`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_weak_sparse_bounds`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_hard_sparse_bounds`,
  `Papers.«arxiv-2402.00382».exists_universal_constants_sparseRegMinimaxRiskReal`,
  `Papers.«arxiv-2402.00382».diagSparseRegMinimaxRiskReal_weak_sparse_bounds`,
  `Papers.«arxiv-2402.00382».diagSparseRegMinimaxRiskReal_hard_sparse_bounds`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_weak_sparse_witness`.

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Section 1, Eq. (4): `sparseRegMinimaxRisk`, `sparseRegMinimaxRiskReal`,
  `diagSparseRegMinimaxRisk`, `diagSparseRegMinimaxRiskReal`,
  `sparseRegMinimaxRisk_le_diagSparseRegMinimaxRisk`.
- Section 1.2, Theorem 1(a)–(b):
  `sparseRegMinimaxRiskReal_weak_sparse_bounds`, `sparseRegMinimaxRiskReal_hard_sparse_bounds`,
  `exists_universal_constants_sparseRegMinimaxRiskReal`,
  `diagSparseRegMinimaxRiskReal_weak_sparse_bounds`,
  `diagSparseRegMinimaxRiskReal_hard_sparse_bounds`, `sparseRegMinimaxRiskReal_weak_sparse_witness`.
- Section 3.1, Eqs. (9a)–(9b): `convexLossExp`, `convexLossExp_eq_lintegral_of_nonneg`,
  `seqMinimaxRisk`, `regMinimaxRisk`, `gaussianSeqMinimaxRisk_toEReal_eq_seqMinimaxRisk`,
  `sparseRegMinimaxRisk_toEReal_eq_regMinimaxRisk`.
- Section 3.1, Eq. (10) and Proposition 1: `reductionEstimator`,
  `measurable_reductionEstimator`, `regMinimaxRisk_eq_seqMinimaxRisk`,
  `regMinimaxRisk_ne_seqMinimaxRisk_of_lt`, `sparseRegMinimaxRisk_eq_gaussianSeqMinimaxRisk`,
  `sparseRegMinimaxRiskReal_eq_gaussianSeqMinimaxRiskReal`.
- Appendix A, Propositions 2–3:
  `inv_log_exp_mul_eq_one_div`, `gaussianSeqMinimaxRiskReal_weak_sparse_bounds`,
  `gaussianSeqMinimaxRiskReal_weak_sparse_bounds_six`,
  `gaussianSeqMinimaxRiskReal_hard_sparse_bounds`.

## Formalization notes

- **Section 3.1, Proposition 1 (lines 795–806) — omitted dimension-sample condition $d \le n$**:
  Line 796 states "Fix $n, d \ge 1$ and $\sigma, B > 0$" without assuming $d \le n$, whereas
  Section 1.2 (line 183) assumes $n \ge d \ge 1$ so that $\mathcal{X}_{n, d}(B)$ is nonempty, and
  line 837 selects $X_\star \in \mathbb{R}^{n \times d}$ satisfying
  $\frac{1}{n} X_\star^{\mathsf{T}} X_\star = \frac{1}{B} I_d$, which exists iff $d \le n$. When
  $1 \le n < d$ and $B > 0$, $\mathcal{X}_{n, d}(B) = \emptyset$ (`designClass_eq_empty_of_lt`), so
  at $n = 1, d = 2, \sigma = 1, B = 1$, $\Theta = B_0(1)$, and
  $\ell(\theta, u) = \|u - \theta\|_2^2$, `regMinimaxRisk` equals $\bot = -\infty$ whereas
  `seqMinimaxRisk` is at least $3 / 500 > 0$ (`regMinimaxRisk_ne_seqMinimaxRisk_of_lt`). Adding
  $d \le n$ (`regMinimaxRisk_eq_seqMinimaxRisk`) restores the identity.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2402_00382

/-! ### 1. Extended-Real Convex-Loss Expectation and Markov-Averaging Jensen Inequality -/

section ConvexLossExpectation
/-- Extended-real loss expectation $\mathbb{E}_{\omega \sim \mu}[f(h(\omega))]$, equal to
`(∫ ω, f (h ω) ∂μ : EReal)` when `ω ↦ f (h ω)` is `μ`-integrable and `⊤` otherwise. -/
noncomputable def convexLossExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : Ω → EuclideanSpace ℝ (Fin d)) : EReal :=
  @dite _ (Integrable (fun ω ↦ f (h ω)) μ) (Classical.propDecidable _)
    (fun _ ↦ ((∫ ω, f (h ω) ∂μ : ℝ) : EReal)) (fun _ ↦ ⊤)
lemma convexLossExp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : Ω → EuclideanSpace ℝ (Fin d)) :
    convexLossExp μ f h = @dite _ (Integrable (fun ω ↦ f (h ω)) μ) (Classical.propDecidable _)
      (fun _ ↦ ((∫ ω, f (h ω) ∂μ : ℝ) : EReal)) (fun _ ↦ ⊤) := by rfl

/-- Evaluation of `convexLossExp` when `ω ↦ f (h ω)` is `μ`-integrable. -/
theorem convexLossExp_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h : Ω → EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun ω ↦ f (h ω)) μ) :
    convexLossExp μ f h = ((∫ ω, f (h ω) ∂μ : ℝ) : EReal) := by simp [convexLossExp_def, hf]

/-- Evaluation of `convexLossExp` when `ω ↦ f (h ω)` is not `μ`-integrable. -/
theorem convexLossExp_of_not_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h : Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ¬ Integrable (fun ω ↦ f (h ω)) μ) : convexLossExp μ f h = ⊤ := by
  simp [convexLossExp_def, hf]

@[simp, grind =]
theorem convexLossExp_zero_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (h : Ω → EuclideanSpace ℝ (Fin d)) : convexLossExp μ 0 h = 0 := by
  rw [convexLossExp_of_integrable (integrable_zero _ _ μ)]; simp

/-- For nonnegative `f` with `ω ↦ f (h ω)` measurable, `convexLossExp μ f h` equals
`(∫⁻ ω, ENNReal.ofReal (f (h ω)) ∂μ).toEReal`. -/
theorem convexLossExp_eq_lintegral_of_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {h : Ω → EuclideanSpace ℝ (Fin d)}
    (hnn : ∀ u, 0 ≤ f u) (hmeas : Measurable (fun ω ↦ f (h ω))) :
    convexLossExp μ f h = (∫⁻ ω, ENNReal.ofReal (f (h ω)) ∂μ).toEReal := by
  by_cases hf : Integrable (fun ω ↦ f (h ω)) μ
  · rw [convexLossExp_of_integrable hf,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun ω ↦ hnn (h ω))]
    change ((∫ ω, f (h ω) ∂μ : ℝ) : EReal) = ((ENNReal.ofReal (∫ ω, f (h ω) ∂μ)) : EReal)
    rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun ω ↦ hnn (h ω))]
  · rw [convexLossExp_of_not_integrable hf]
    have hnot_lt : ¬ (∫⁻ ω, ENNReal.ofReal (f (h ω)) ∂μ) < ⊤ := fun hlt ↦
      hf ⟨hmeas.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ hnn (h ω))).mpr hlt⟩
    rw [top_unique (not_lt.mp hnot_lt)]; rfl
private lemma exists_subgradient_zero_of_convexOn_univ {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ g : EuclideanSpace ℝ (Fin d), ∀ u, f 0 + ⟪g, u⟫ ≤ f u := by
  obtain ⟨g, hg⟩ :=
    hf.exists_forall_add_inner_le isOpen_univ (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
  exact ⟨g, fun u ↦ by simpa only [sub_zero, real_inner_comm g u] using hg u (Set.mem_univ u)⟩
private lemma convexLossExp_integral_prod_le_of_map_eq
    {Ω₁ Ω₂ Ω : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ : Measure Ω}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Ψ : Ω₁ × Ω₂ → Ω} (hΨ : Measurable Ψ) (hmap : (μ₁.prod μ₂).map Ψ = μ)
    {d : ℕ} {h : Ω → EuclideanSpace ℝ (Fin d)} (hh_meas : Measurable h) (hh_int : Integrable h μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Integrable (fun ω₁ ↦ ∫ ω₂, h (Ψ (ω₁, ω₂)) ∂μ₂) μ₁ ∧
      convexLossExp μ₁ f (fun ω₁ ↦ ∫ ω₂, h (Ψ (ω₁, ω₂)) ∂μ₂) ≤ convexLossExp μ f h := by
  have h_prod : Integrable (fun p ↦ h (Ψ p)) (μ₁.prod μ₂) :=
    (integrable_map_measure hh_meas.aestronglyMeasurable hΨ.aemeasurable).mp (hmap.symm ▸ hh_int)
  set hBar : Ω₁ → EuclideanSpace ℝ (Fin d) := fun ω₁ ↦ ∫ ω₂, h (Ψ (ω₁, ω₂)) ∂μ₂
  have hBar_int : Integrable hBar μ₁ := h_prod.integral_prod_left
  have hBar_meas : Measurable hBar :=
    (hh_meas.comp hΨ).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hBar_int, ?_⟩
  by_cases hf_int : Integrable (fun ω ↦ f (h ω)) μ
  · have hf_cont : Continuous f := hf.locallyLipschitz.continuous
    have hf_meas : Measurable (fun ω ↦ f (h ω)) := hf_cont.measurable.comp hh_meas
    have hf_prod : Integrable (fun p ↦ f (h (Ψ p))) (μ₁.prod μ₂) :=
      (integrable_map_measure hf_meas.aestronglyMeasurable hΨ.aemeasurable).mp (hmap.symm ▸ hf_int)
    let U : Ω₁ → ℝ := fun ω₁ ↦ ∫ ω₂, f (h (Ψ (ω₁, ω₂))) ∂μ₂
    have hU_int : Integrable U μ₁ := hf_prod.integral_prod_left
    have hae_jensen : ∀ᵐ ω₁ ∂μ₁, f (hBar ω₁) ≤ U ω₁ := by
      filter_upwards [h_prod.prod_right_ae, hf_prod.prod_right_ae] with ω₁ h1 h2
      exact hf.map_integral_le hf_cont.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h1 h2
    obtain ⟨g, hg⟩ := exists_subgradient_zero_of_convexOn_univ hf
    let L : Ω₁ → ℝ := fun ω₁ ↦ f 0 + ⟪g, hBar ω₁⟫
    have hL_int : Integrable L μ₁ :=
      (integrable_const (f 0)).add ((innerSL ℝ g).integrable_comp hBar_int)
    have hfBar_int : Integrable (fun ω₁ ↦ f (hBar ω₁)) μ₁ := by
      refine (hL_int.norm.add hU_int.norm).mono'
        (hf_cont.measurable.comp hBar_meas).aestronglyMeasurable ?_
      filter_upwards [hae_jensen] with ω₁ hω₁
      have hlo : L ω₁ ≤ f (hBar ω₁) := hg (hBar ω₁)
      simp only [Real.norm_eq_abs, Pi.add_apply]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (L ω₁), abs_nonneg (U ω₁)],
        by linarith [le_abs_self (U ω₁), abs_nonneg (L ω₁)]⟩
    have hint_le : (∫ ω₁, f (hBar ω₁) ∂μ₁) ≤ ∫ ω, f (h ω) ∂μ :=
      (integral_mono_ae hfBar_int hU_int hae_jensen).trans_eq ((integral_prod _ hf_prod).symm.trans
        (by rw [← hmap, integral_map hΨ.aemeasurable hf_meas.aestronglyMeasurable]))
    rw [convexLossExp_of_integrable hfBar_int, convexLossExp_of_integrable hf_int]
    exact EReal.coe_le_coe_iff.mpr hint_le
  · rw [convexLossExp_of_not_integrable hf_int]; exact le_top
end ConvexLossExpectation

/-! ### 2. General Convex-Loss Minimax Risks and Exact Gaussian Sequence-Model Reduction -/

section GeneralConvexReduction
/-- General Gaussian sequence-model minimax risk $\mathfrak{M}_{\mathrm{seq}}(\Theta, \ell, \nu)$
over measurable estimators $\hat{\mu} : \mathbb{R}^d \to \mathbb{R}^d$ that are
$\mathsf{N}(\mu^\star, \nu^2 I_d)$-integrable for every $\mu^\star \in \Theta$. -/
noncomputable def seqMinimaxRisk {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ) : EReal :=
  ⨅ (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : Measurable μHat ∧ ∀ μStar ∈ Θ,
      Integrable μHat (multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))),
    ⨆ μStar ∈ Θ,
      convexLossExp (multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (ℓ μStar) μHat
lemma seqMinimaxRisk_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ) :
    seqMinimaxRisk Θ ℓ ν =
      ⨅ (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_ : Measurable μHat ∧ ∀ μStar ∈ Θ,
          Integrable μHat (multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))),
        ⨆ μStar ∈ Θ,
          convexLossExp (multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
            (ℓ μStar) μHat := by rfl

/-- General fixed-design linear regression minimax risk
$\mathfrak{M}_{\mathrm{reg}}(\Theta, \ell, \sigma, B, n)$ over `designClass n d B`, infimized over
estimators measurable and integrable against `linearRegMeasure X θstar σ` on
$\mathcal{X}_{n, d}(B) \times \Theta$. -/
noncomputable def regMinimaxRisk {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (σ B : ℝ) (n : ℕ) : EReal :=
  ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (_ : ∀ X ∈ designClass n d B,
      Measurable (θHat X) ∧ ∀ θstar ∈ Θ, Integrable (θHat X) (linearRegMeasure X θstar σ)),
    ⨆ X ∈ designClass n d B, ⨆ θstar ∈ Θ,
      convexLossExp (linearRegMeasure X θstar σ) (ℓ θstar) (θHat X)
lemma regMinimaxRisk_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (σ B : ℝ) (n : ℕ) :
    regMinimaxRisk Θ ℓ σ B n =
      ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
        (_ : ∀ X ∈ designClass n d B,
          Measurable (θHat X) ∧ ∀ θstar ∈ Θ, Integrable (θHat X) (linearRegMeasure X θstar σ)),
        ⨆ X ∈ designClass n d B, ⨆ θstar ∈ Θ,
          convexLossExp (linearRegMeasure X θstar σ) (ℓ θstar) (θHat X) := by rfl

/-- Randomized-OLS reduction estimator $\tilde{\theta}(X, y) = \mathbb{E}_{\xi \sim \mathsf{N}(0,
W)}[\hat{\mu}(\hat{\theta}^{\mathsf{OLS}}(X, y) + \xi)]$ with
$W = \frac{\sigma^2 B}{n} I_d - \sigma^2 (X^{\mathsf{T}} X)^{-1}$. -/
noncomputable def reductionEstimator {n d : ℕ} (σ B : ℝ)
    (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ξ, μHat (olsEstimate X y + ξ) ∂multivariateGaussian 0
    ((σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ) - σ ^ 2 • (Xᵀ * X)⁻¹)
lemma reductionEstimator_def {n d : ℕ} (σ B : ℝ)
    (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    reductionEstimator σ B μHat X y = ∫ ξ, μHat (olsEstimate X y + ξ) ∂multivariateGaussian 0
      ((σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ) - σ ^ 2 • (Xᵀ * X)⁻¹) := by rfl

/-- For any measurable `μHat`, `reductionEstimator σ B μHat X` is measurable in `y`. -/
@[fun_prop]
theorem measurable_reductionEstimator {n d : ℕ} (σ B : ℝ)
    {μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hμHat : Measurable μHat)
    (X : Matrix (Fin n) (Fin d) ℝ) : Measurable (reductionEstimator σ B μHat X) := by
  rw [show reductionEstimator σ B μHat X = _ from funext (reductionEstimator_def σ B μHat X)]
  exact (hμHat.comp (((measurable_olsEstimate X).comp measurable_fst).add
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
private lemma map_olsEstimate_add_noise {n d : ℕ} (hn : 1 ≤ n) {σ B : ℝ} (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B)
    (θstar : EuclideanSpace ℝ (Fin d)) :
    let W := (σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ) - σ ^ 2 • (Xᵀ * X)⁻¹
    ((linearRegMeasure X θstar σ).prod (multivariateGaussian 0 W)).map
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦ olsEstimate X p.1 + p.2) =
      multivariateGaussian θstar ((σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro W
  have hpos : (Xᵀ * X).PosDef := posDef_gram_of_mem_designClass hn hB hX
  have hS_ols : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    (Matrix.posDef_inv_iff.mpr hpos).posSemidef.smul (sq_nonneg σ)
  have hW : W.PosSemidef := posSemidef_seq_sub_ols_cov hn hB σ hX
  have hprod : ((linearRegMeasure X θstar σ).prod (multivariateGaussian 0 W)).map
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦ olsEstimate X p.1 + p.2) =
      ((linearRegMeasure X θstar σ).map (olsEstimate X)) ∗ (multivariateGaussian 0 W) := by
    rw [Measure.conv]; conv_rhs => rw [← Measure.map_id (μ := multivariateGaussian 0 W)]
    rw [Measure.map_prod_map _ _ (measurable_olsEstimate X) measurable_id,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hprod, map_olsEstimate_linearRegMeasure hpos θstar σ,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian θstar 0 hS_ols hW, add_zero]
  congr 1; dsimp only [W]; abel
private noncomputable def ancillaryDesign (n d : ℕ) : Matrix (Fin n) (Fin (n - d)) ℝ :=
  Matrix.of fun i k ↦ if i.1 = d + k.1 then (1 : ℝ) else 0
private noncomputable def embedObs {n d : ℕ} (B : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin (n - d))) :
    EuclideanSpace ℝ (Fin n) :=
  (scaledIdentityDesign n d B).toEuclideanLin z + (ancillaryDesign n d).toEuclideanLin u
private lemma embedObs_cov_sum_eq {n d : ℕ} (hn : 1 ≤ n) {σ B : ℝ} (hB : 0 < B) :
    scaledIdentityDesign n d B * ((σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (scaledIdentityDesign n d B)ᵀ +
      ancillaryDesign n d * (σ ^ 2 • (1 : Matrix (Fin (n - d)) (Fin (n - d)) ℝ)) *
        (ancillaryDesign n d)ᵀ = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i i'
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, scaledIdentityDesign_apply, ancillaryDesign,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hii : i = i'
  · subst hii; simp only [↓reduceIte, mul_one]
    by_cases hid : i.1 < d
    · have h2 : (∑ k : Fin (n - d), (if i.1 = d + k.1 then (1 : ℝ) else 0) *
          if i.1 = d + k.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [show i.1 ≠ d + k.1 by omega]
      rw [h2, mul_zero, add_zero, Finset.sum_eq_single ⟨i.1, hid⟩]
      · simp only [↓reduceIte, ← sq, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hB.le)]
        field_simp [hB.ne', hn_pos.ne']
      · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    · have h1 : (∑ j : Fin d, (if i.1 = j.1 then √((n : ℝ) / B) else 0) *
          if i.1 = j.1 then √((n : ℝ) / B) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 by omega]
      let k₀ : Fin (n - d) := ⟨i.1 - d, by omega⟩
      have hk₀ : i.1 = d + k₀.1 := by dsimp only [k₀]; omega
      rw [h1, mul_zero, zero_add, Finset.sum_eq_single k₀]
      · simp only [hk₀, ↓reduceIte, mul_one]
      · intro k _ hk; simp [show i.1 ≠ d + k.1 from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ k₀))
  · simp only [hii, ↓reduceIte, mul_zero]
    have h1 : (∑ j : Fin d, (if i.1 = j.1 then √((n : ℝ) / B) else 0) *
        if i'.1 = j.1 then √((n : ℝ) / B) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with ha hb; · exact False.elim (hii (Fin.ext (ha.trans hb.symm)))
      all_goals simp
    have h2 : (∑ k : Fin (n - d), (if i.1 = d + k.1 then (1 : ℝ) else 0) *
        if i'.1 = d + k.1 then 1 else 0) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with ha hb; · exact False.elim (hii (Fin.ext (ha.trans hb.symm)))
      all_goals simp
    rw [h1, h2]; ring
private lemma map_embedObs_prod_multivariateGaussian {n d : ℕ} (hn : 1 ≤ n)
    {σ B : ℝ} (hB : 0 < B) (θstar : EuclideanSpace ℝ (Fin d)) :
    let P_seq := multivariateGaussian θstar ((σ ^ 2 * B / n) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let P_anc := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin (n - d)) (Fin (n - d)) ℝ))
    (P_seq.prod P_anc).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) ↦ embedObs B p.1 p.2) =
      linearRegMeasure (scaledIdentityDesign n d B) θstar σ := by
  intro P_seq P_anc
  let X_star := scaledIdentityDesign n d B; let J := ancillaryDesign n d
  let S₁ : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2 * B / n) • 1
  let S₂ : Matrix (Fin (n - d)) (Fin (n - d)) ℝ := σ ^ 2 • 1
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hS₂ : S₂.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hL₁ : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ X_star.toEuclideanLin z + 0) :=
    (X_star.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hL₂ : Measurable (fun u : EuclideanSpace ℝ (Fin (n - d)) ↦ J.toEuclideanLin u + 0) :=
    (J.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hconv : (P_seq.prod P_anc).map (fun p ↦ embedObs B p.1 p.2) =
      (P_seq.map (fun z ↦ X_star.toEuclideanLin z + 0)) ∗
        (P_anc.map (fun u ↦ J.toEuclideanLin u + 0)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ hL₁ hL₂, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp [embedObs, X_star, J]
  have hcov₁_psd : (X_star * S₁ * X_starᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₁.mul_mul_conjTranspose_same X_star
  have hcov₂_psd : (J * S₂ * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₂.mul_mul_conjTranspose_same J
  rw [hconv, TauCeti.Probability.map_affine_multivariateGaussian θstar hS₁ X_star 0,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hS₂ J 0,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hcov₁_psd hcov₂_psd,
    linearRegMeasure_def]
  congr 1; · simp [X_star]
  exact embedObs_cov_sum_eq hn hB

/-- Exact decision-theoretic equivalence between fixed-design Gaussian linear regression over
`designClass n d B` and the $d$-dimensional Gaussian sequence model at noise scale
$\sqrt{\sigma^2 B / n}$: for $1 \le d \le n$, $0 < \sigma$, $0 < B$, and any $\Theta \subseteq
\mathbb{R}^d$ and $\ell$ with $\ell(\theta, \cdot)$ convex on $\mathbb{R}^d$ for every
$\theta \in \Theta$, `regMinimaxRisk Θ ℓ σ B n` equals
`seqMinimaxRisk Θ ℓ (Real.sqrt (σ ^ 2 * B / n))`. -/
theorem regMinimaxRisk_eq_seqMinimaxRisk {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv : ∀ θ ∈ Θ, ConvexOn ℝ Set.univ (ℓ θ)) :
    regMinimaxRisk Θ ℓ σ B n = seqMinimaxRisk Θ ℓ (Real.sqrt (σ ^ 2 * B / n)) := by
  have hn : 1 ≤ n := hd.trans hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ν : ℝ := Real.sqrt (σ ^ 2 * B / n)
  have hν_sq : ν ^ 2 = σ ^ 2 * B / n := Real.sq_sqrt (by positivity)
  apply le_antisymm
  · rw [seqMinimaxRisk_def]; refine le_iInf₂ fun μHat ⟨hμ_meas, hμ_int⟩ ↦ ?_
    let θHat := reductionEstimator (n := n) σ B μHat
    have hstep : ∀ X ∈ designClass n d B, ∀ θstar ∈ Θ,
        Integrable (θHat X) (linearRegMeasure X θstar σ) ∧
          convexLossExp (linearRegMeasure X θstar σ) (ℓ θstar) (θHat X) ≤
            convexLossExp (multivariateGaussian θstar
              (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) (ℓ θstar) μHat := fun X hX θstar hθ ↦ by
      have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
          olsEstimate X p.1 + p.2 :=
        ((measurable_olsEstimate X).comp measurable_fst).add measurable_snd
      obtain ⟨h1, h2⟩ := convexLossExp_integral_prod_le_of_map_eq hΨ
        (map_olsEstimate_add_noise hn hB hX θstar) hμ_meas (hν_sq ▸ hμ_int θstar hθ)
        (hconv θstar hθ)
      exact ⟨h1, hν_sq ▸ h2⟩
    rw [regMinimaxRisk_def]
    refine (iInf₂_le θHat fun X hX ↦ ⟨measurable_reductionEstimator σ B hμ_meas X,
      fun θstar hθ ↦ (hstep X hX θstar hθ).1⟩).trans
        (iSup₂_le fun X hX ↦ iSup₂_le fun θstar hθ ↦ (hstep X hX θstar hθ).2.trans
          (le_iSup₂ (f := fun μStar (_ : μStar ∈ Θ) ↦
            convexLossExp (multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
              (ℓ μStar) μHat) θstar hθ))
  · rw [regMinimaxRisk_def]; refine le_iInf₂ fun θHat hθ_adm ↦ ?_
    let X_star := scaledIdentityDesign n d B
    have hX_star : X_star ∈ designClass n d B := scaledIdentityDesign_mem_designClass hdn hB
    obtain ⟨hθ_meas, hθ_int⟩ := hθ_adm X_star hX_star
    let P_anc := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin (n - d)) (Fin (n - d)) ℝ))
    let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ embedObs B p.1 p.2
    have hΨ : Measurable Ψ :=
      ((X_star.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add
        ((ancillaryDesign n d).toEuclideanLin.toContinuousLinearMap.continuous.comp
          continuous_snd)).measurable
    let μTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ∫ u, θHat X_star (Ψ (z, u)) ∂P_anc
    have hμ_meas : Measurable μTilde :=
      (hθ_meas.comp hΨ).stronglyMeasurable.integral_prod_right'.measurable
    have hstep : ∀ θstar ∈ Θ,
        Integrable μTilde
          (multivariateGaussian θstar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
          convexLossExp (multivariateGaussian θstar
              (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) (ℓ θstar) μTilde ≤
            convexLossExp (linearRegMeasure X_star θstar σ) (ℓ θstar) (θHat X_star) :=
      fun θstar hθ ↦ by
        rw [hν_sq]
        exact convexLossExp_integral_prod_le_of_map_eq hΨ
          (map_embedObs_prod_multivariateGaussian hn hB θstar) hθ_meas (hθ_int θstar hθ)
          (hconv θstar hθ)
    rw [seqMinimaxRisk_def]
    refine (iInf₂_le μTilde ⟨hμ_meas, fun θstar hθ ↦ (hstep θstar hθ).1⟩).trans ?_
    exact (iSup₂_le fun θstar hθ ↦ (hstep θstar hθ).2.trans
      (le_iSup₂ (f := fun θ' (_ : θ' ∈ Θ) ↦
        convexLossExp (linearRegMeasure X_star θ' σ) (ℓ θ') (θHat X_star)) θstar hθ)).trans
      (le_iSup₂ (f := fun X (_ : X ∈ designClass n d B) ↦
        ⨆ θstar ∈ Θ, convexLossExp (linearRegMeasure X θstar σ) (ℓ θstar) (θHat X)) X_star hX_star)

end GeneralConvexReduction

/-! ### 3. Sparse Regression Minimax Risk and Bridge to `gaussianSeqMinimaxRisk` -/

section SparseRegressionBridge
/-- Minimax $\ell_2^2$ estimation risk $\mathfrak{M}_{n, d}(p, \sigma, R, B)$ over
`designClass n d B` and `EuclideanSpace.lpQuasiBall p R`, infimized over all measurable
fixed-design estimators. -/
noncomputable def sparseRegMinimaxRisk (n d : ℕ) (p σ R B : ℝ) : ℝ≥0∞ :=
  ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (_ : ∀ X ∈ designClass n d B, Measurable (θHat X)),
    ⨆ X ∈ designClass n d B, ⨆ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2) ∂linearRegMeasure X θstar σ
lemma sparseRegMinimaxRisk_def (n d : ℕ) (p σ R B : ℝ) :
    sparseRegMinimaxRisk n d p σ R B =
      ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
        (_ : ∀ X ∈ designClass n d B, Measurable (θHat X)),
        ⨆ X ∈ designClass n d B, ⨆ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
          ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2) ∂linearRegMeasure X θstar σ := by rfl

/-- Real-valued minimax $\ell_2^2$ estimation risk `(sparseRegMinimaxRisk n d p σ R B).toReal`. -/
noncomputable def sparseRegMinimaxRiskReal (n d : ℕ) (p σ R B : ℝ) : ℝ :=
  (sparseRegMinimaxRisk n d p σ R B).toReal
lemma sparseRegMinimaxRiskReal_def (n d : ℕ) (p σ R B : ℝ) :
    sparseRegMinimaxRiskReal n d p σ R B = (sparseRegMinimaxRisk n d p σ R B).toReal := by rfl
@[simp] lemma sparseRegMinimaxRiskReal_nonneg (n d : ℕ) (p σ R B : ℝ) :
    0 ≤ sparseRegMinimaxRiskReal n d p σ R B := ENNReal.toReal_nonneg

/-- Minimax $\ell_2^2$ estimation risk over `diagDesignClass n d B` and
`EuclideanSpace.lpQuasiBall p R`, infimized over all measurable fixed-design estimators. -/
noncomputable def diagSparseRegMinimaxRisk (n d : ℕ) (p σ R B : ℝ) : ℝ≥0∞ :=
  ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (_ : ∀ X ∈ diagDesignClass n d B, Measurable (θHat X)),
    ⨆ X ∈ diagDesignClass n d B, ⨆ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2) ∂linearRegMeasure X θstar σ
lemma diagSparseRegMinimaxRisk_def (n d : ℕ) (p σ R B : ℝ) :
    diagSparseRegMinimaxRisk n d p σ R B =
      ⨅ (θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
        (_ : ∀ X ∈ diagDesignClass n d B, Measurable (θHat X)),
        ⨆ X ∈ diagDesignClass n d B, ⨆ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
          ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2) ∂linearRegMeasure X θstar σ := by rfl

/-- Real-valued minimax $\ell_2^2$ estimation risk over `diagDesignClass n d B`. -/
noncomputable def diagSparseRegMinimaxRiskReal (n d : ℕ) (p σ R B : ℝ) : ℝ :=
  (diagSparseRegMinimaxRisk n d p σ R B).toReal
lemma diagSparseRegMinimaxRiskReal_def (n d : ℕ) (p σ R B : ℝ) :
    diagSparseRegMinimaxRiskReal n d p σ R B =
      (diagSparseRegMinimaxRisk n d p σ R B).toReal := by rfl
@[simp] lemma diagSparseRegMinimaxRiskReal_nonneg (n d : ℕ) (p σ R B : ℝ) :
    0 ≤ diagSparseRegMinimaxRiskReal n d p σ R B := ENNReal.toReal_nonneg

/-- Monotonicity of minimax risk along $\mathcal{X}_{n, d}(B) \subseteq
\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for $1 \le n$ and $0 < B$. -/
theorem sparseRegMinimaxRisk_le_diagSparseRegMinimaxRisk {n d : ℕ} (hn : 1 ≤ n)
    (p σ R : ℝ) {B : ℝ} (hB : 0 < B) :
    sparseRegMinimaxRisk n d p σ R B ≤ diagSparseRegMinimaxRisk n d p σ R B := by
  have hsub := designClass_subset_diagDesignClass (d := d) hn hB
  rw [sparseRegMinimaxRisk_def, diagSparseRegMinimaxRisk_def]
  refine le_iInf₂ fun θHat hθ ↦ (iInf₂_le θHat fun X hX ↦ hθ X (hsub hX)).trans ?_
  exact iSup₂_le fun X hX ↦ le_iSup₂_of_le X (hsub hX) le_rfl
private lemma convexOn_norm_sub_sq {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - θ‖ ^ 2 := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • u + b • v - θ = a • (u - θ) + b • (v - θ) := by
    calc a • u + b • v - θ = a • u + b • v - (a + b) • θ := by rw [hab, one_smul]
      _ = a • (u - θ) + b • (v - θ) := by module
  have htri : ‖a • (u - θ) + b • (v - θ)‖ ≤ a * ‖u - θ‖ + b * ‖v - θ‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hid : (a * ‖u - θ‖ + b * ‖v - θ‖) ^ 2 =
      (a + b) * (a * ‖u - θ‖ ^ 2 + b * ‖v - θ‖ ^ 2) - a * b * (‖u - θ‖ - ‖v - θ‖) ^ 2 := by ring
  rw [hab, one_mul] at hid; dsimp only; simp only [smul_eq_mul, hcomb]
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u - θ‖ - ‖v - θ‖))]
private lemma integrable_of_lintegral_norm_sub_sq_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {h : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : Measurable h) (θ : EuclideanSpace ℝ (Fin d))
    (hlt : (∫⁻ ω, ENNReal.ofReal (‖h ω - θ‖ ^ 2) ∂μ) < ⊤) : Integrable h μ := by
  have hsq_int : Integrable (fun ω ↦ ‖h ω - θ‖ ^ 2) μ :=
    ⟨(((hh.sub measurable_const).norm).pow_const 2).aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hlt⟩
  refine ((integrable_const (1 + ‖θ‖)).add hsq_int).mono' hh.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply]
  have htri : ‖h ω‖ ≤ ‖h ω - θ‖ + ‖θ‖ := by
    simpa only [sub_add_cancel] using norm_add_le (h ω - θ) θ
  nlinarith [sq_nonneg (‖h ω - θ‖ - 1)]
private lemma coe_ennreal_biSup_of_nonempty {α : Type*} {s : Set α} (hs : s.Nonempty)
    (g : α → ℝ≥0∞) : ((⨆ a ∈ s, g a : ℝ≥0∞) : EReal) = ⨆ a ∈ s, (g a : EReal) := by
  obtain ⟨a₀, ha₀⟩ := hs; apply le_antisymm
  · set M : EReal := ⨆ a ∈ s, (g a : EReal)
    have hM_nn : 0 ≤ M := (EReal.coe_ennreal_nonneg (g a₀)).trans
      (le_iSup₂ (f := fun a (_ : a ∈ s) ↦ (g a : EReal)) a₀ ha₀)
    have hle : (⨆ a ∈ s, g a : ℝ≥0∞) ≤ M.toENNReal := iSup₂_le fun a ha ↦ by
      simpa only [EReal.toENNReal_coe] using
        EReal.toENNReal_le_toENNReal (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ (g b : EReal)) a ha)
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_eq (EReal.coe_toENNReal hM_nn)
  · exact iSup₂_le fun a ha ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ g b) a ha)
private lemma le_coe_ennreal_biInf {α : Type*} {P : α → Prop} {F : α → ℝ≥0∞} {y : EReal}
    (hy : ∀ a, P a → y ≤ (F a : EReal)) : y ≤ ((⨅ a, ⨅ (_ : P a), F a : ℝ≥0∞) : EReal) := by
  rcases le_total y 0 with hy0 | hy0
  · exact hy0.trans (EReal.coe_ennreal_nonneg _)
  · have hle : y.toENNReal ≤ ⨅ a, ⨅ (_ : P a), F a := le_iInf₂ fun a ha ↦ by
      simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hy a ha)
    exact (EReal.coe_toENNReal hy0).symm.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle)
private lemma biSup_lintegral_sq_toEReal_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ.Nonempty)
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω) {h : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : Measurable h) :
    ((⨆ θ ∈ Θ, ∫⁻ ω, ENNReal.ofReal (‖h ω - θ‖ ^ 2) ∂P θ : ℝ≥0∞) : EReal) =
      ⨆ θ ∈ Θ, convexLossExp (P θ) (fun u ↦ ‖u - θ‖ ^ 2) h := by
  rw [coe_ennreal_biSup_of_nonempty hΘ]
  exact iSup_congr fun θ ↦ iSup_congr fun _ ↦ (convexLossExp_eq_lintegral_of_nonneg (P θ)
    (fun _ ↦ sq_nonneg _) (((hh.sub measurable_const).norm).pow_const 2)).symm

/-- For $0 \le p$ and $0 \le R$, `(gaussianSeqMinimaxRisk d p R ν).toEReal` coincides with
`seqMinimaxRisk` over `EuclideanSpace.lpQuasiBall p R` under squared Euclidean loss. -/
theorem gaussianSeqMinimaxRisk_toEReal_eq_seqMinimaxRisk (d : ℕ) {p R : ℝ} (hp : 0 ≤ p)
    (hR : 0 ≤ R) (ν : ℝ) :
    (gaussianSeqMinimaxRisk d p R ν).toEReal =
      seqMinimaxRisk (EuclideanSpace.lpQuasiBall (ι := Fin d) p R) (fun θ u ↦ ‖u - θ‖ ^ 2) ν := by
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.lpQuasiBall p R
  have hΘ : Θ.Nonempty := ⟨0, EuclideanSpace.zero_mem_lpQuasiBall hp hR⟩
  let P := fun μStar ↦ multivariateGaussian μStar (ν ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  rw [gaussianSeqMinimaxRisk_def, seqMinimaxRisk_def]; apply le_antisymm
  · refine le_iInf₂ fun μHat ⟨hmeas, _⟩ ↦ ?_
    rw [← biSup_lintegral_sq_toEReal_eq hΘ P hmeas]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le μHat hmeas)
  · refine le_coe_ennreal_biInf fun μHat hmeas ↦ ?_
    set R_μ : ℝ≥0∞ := ⨆ μStar ∈ Θ, ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2) ∂P μStar
    rcases eq_or_ne R_μ ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · have hint : ∀ μStar ∈ Θ, Integrable μHat (P μStar) := fun μStar hμStar ↦
        integrable_of_lintegral_norm_sub_sq_lt_top hmeas μStar
          ((le_iSup₂ (f := fun μ' (_ : μ' ∈ Θ) ↦
            ∫⁻ y, ENNReal.ofReal (‖μHat y - μ'‖ ^ 2) ∂P μ') μStar hμStar).trans_lt hfin.lt_top)
      exact (iInf₂_le μHat ⟨hmeas, hint⟩).trans_eq (biSup_lintegral_sq_toEReal_eq hΘ P hmeas).symm

/-- For $d \le n$, $0 \le p$, $0 \le R$, and $0 < B$, `(sparseRegMinimaxRisk n d p σ R B).toEReal`
coincides with `regMinimaxRisk` over `EuclideanSpace.lpQuasiBall p R` under squared Euclidean
loss. -/
theorem sparseRegMinimaxRisk_toEReal_eq_regMinimaxRisk {n d : ℕ} (hdn : d ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (σ : ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    (sparseRegMinimaxRisk n d p σ R B).toEReal =
      regMinimaxRisk (EuclideanSpace.lpQuasiBall (ι := Fin d) p R)
        (fun θ u ↦ ‖u - θ‖ ^ 2) σ B n := by
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.lpQuasiBall p R
  have hΘ : Θ.Nonempty := ⟨0, EuclideanSpace.zero_mem_lpQuasiBall hp hR⟩
  have hX_ne : (designClass n d B).Nonempty := ⟨_, scaledIdentityDesign_mem_designClass hdn hB⟩
  have hsup_eq : ∀ {θHat : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin d)}, (∀ X ∈ designClass n d B, Measurable (θHat X)) →
      ((⨆ X ∈ designClass n d B, ⨆ θstar ∈ Θ, ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2)
          ∂linearRegMeasure X θstar σ : ℝ≥0∞) : EReal) =
        ⨆ X ∈ designClass n d B, ⨆ θstar ∈ Θ,
          convexLossExp (linearRegMeasure X θstar σ) (fun u ↦ ‖u - θstar‖ ^ 2) (θHat X) :=
    fun hmeas ↦ (coe_ennreal_biSup_of_nonempty hX_ne _).trans (iSup_congr fun X ↦
      iSup_congr fun hX ↦ biSup_lintegral_sq_toEReal_eq hΘ (fun θ ↦ linearRegMeasure X θ σ)
        (hmeas X hX))
  rw [sparseRegMinimaxRisk_def, regMinimaxRisk_def]; apply le_antisymm
  · refine le_iInf₂ fun θHat hθ ↦ ?_
    rw [← hsup_eq fun X hX ↦ (hθ X hX).1]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le θHat fun X hX ↦ (hθ X hX).1)
  · refine le_coe_ennreal_biInf fun θHat hmeas ↦ ?_
    set R_θ : ℝ≥0∞ := ⨆ X ∈ designClass n d B, ⨆ θstar ∈ Θ,
      ∫⁻ y, ENNReal.ofReal (‖θHat X y - θstar‖ ^ 2) ∂linearRegMeasure X θstar σ
    rcases eq_or_ne R_θ ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · refine (iInf₂_le θHat fun X hX ↦ ⟨hmeas X hX, fun θstar hθ ↦
        integrable_of_lintegral_norm_sub_sq_lt_top (hmeas X hX) θstar ?_⟩).trans_eq
          (hsup_eq hmeas).symm
      have h1 := le_iSup₂ (f := fun θ' (_ : θ' ∈ Θ) ↦
        ∫⁻ y, ENNReal.ofReal (‖θHat X y - θ'‖ ^ 2) ∂linearRegMeasure X θ' σ) θstar hθ
      have h2 := le_iSup₂ (f := fun X' (_ : X' ∈ designClass n d B) ↦
        ⨆ θ' ∈ Θ, ∫⁻ y, ENNReal.ofReal (‖θHat X' y - θ'‖ ^ 2) ∂linearRegMeasure X' θ' σ) X hX
      exact (h1.trans h2).trans_lt hfin.lt_top

/-- Exact reduction of `sparseRegMinimaxRisk` to `gaussianSeqMinimaxRisk` at noise level
$\sqrt{\sigma^2 B / n}$ for $1 \le d \le n$, $0 \le p$, $0 < \sigma$, $0 \le R$, and $0 < B$. -/
theorem sparseRegMinimaxRisk_eq_gaussianSeqMinimaxRisk {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {p σ R B : ℝ} (hp : 0 ≤ p) (hσ : 0 < σ) (hR : 0 ≤ R) (hB : 0 < B) :
    sparseRegMinimaxRisk n d p σ R B =
      gaussianSeqMinimaxRisk d p R (Real.sqrt (σ ^ 2 * B / n)) := by
  apply EReal.coe_ennreal_injective
  calc (sparseRegMinimaxRisk n d p σ R B).toEReal
      = regMinimaxRisk (EuclideanSpace.lpQuasiBall (ι := Fin d) p R)
          (fun θ u ↦ ‖u - θ‖ ^ 2) σ B n :=
        sparseRegMinimaxRisk_toEReal_eq_regMinimaxRisk hdn hp σ hR hB
    _ = seqMinimaxRisk (EuclideanSpace.lpQuasiBall (ι := Fin d) p R) (fun θ u ↦ ‖u - θ‖ ^ 2)
          (Real.sqrt (σ ^ 2 * B / n)) :=
        regMinimaxRisk_eq_seqMinimaxRisk hd hdn hσ hB _ _ (fun θ _ ↦ convexOn_norm_sub_sq θ)
    _ = (gaussianSeqMinimaxRisk d p R (Real.sqrt (σ ^ 2 * B / n))).toEReal :=
        (gaussianSeqMinimaxRisk_toEReal_eq_seqMinimaxRisk d hp hR _).symm

/-- Real-valued exact reduction of `sparseRegMinimaxRiskReal` to `gaussianSeqMinimaxRiskReal` at
noise level $\sqrt{\sigma^2 B / n}$ for $1 \le d \le n$, $0 \le p$, $0 < \sigma$, $0 \le R$, and
$0 < B$. -/
theorem sparseRegMinimaxRiskReal_eq_gaussianSeqMinimaxRiskReal {n d : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ n) {p σ R B : ℝ} (hp : 0 ≤ p) (hσ : 0 < σ) (hR : 0 ≤ R) (hB : 0 < B) :
    sparseRegMinimaxRiskReal n d p σ R B =
      gaussianSeqMinimaxRiskReal d p R (Real.sqrt (σ ^ 2 * B / n)) := by
  rw [sparseRegMinimaxRiskReal_def, gaussianSeqMinimaxRiskReal_def,
    sparseRegMinimaxRisk_eq_gaussianSeqMinimaxRisk hd hdn hp hσ hR hB]

/-- Concrete high-dimensional ($n < d$) counterexample showing that the equality between
`regMinimaxRisk` and `seqMinimaxRisk` fails when $d \le n$ is omitted: at $n = 1, d = 2,
\sigma = 1, B = 1$, $\Theta = B_0(1)$, and $\ell(\theta, u) = \|u - \theta\|_2^2$, every
$\ell(\theta, \cdot)$ is convex, `regMinimaxRisk Θ ℓ 1 1 1 = ⊥`, and
`seqMinimaxRisk Θ ℓ (Real.sqrt (1 ^ 2 * 1 / 1)) ≥ 3 / 500 > 0`. -/
theorem regMinimaxRisk_ne_seqMinimaxRisk_of_lt :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpQuasiBall 0 1
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ u ↦ ‖u - θ‖ ^ 2
    (∀ θ ∈ Θ, ConvexOn ℝ Set.univ (ℓ θ)) ∧ regMinimaxRisk Θ ℓ 1 1 1 = ⊥ ∧
      ((3 / 500 : ℝ) : EReal) ≤ seqMinimaxRisk Θ ℓ (Real.sqrt (1 ^ 2 * 1 / (1 : ℝ))) ∧
      regMinimaxRisk Θ ℓ 1 1 1 ≠ seqMinimaxRisk Θ ℓ (Real.sqrt (1 ^ 2 * 1 / (1 : ℝ))) := by
  intro Θ ℓ
  have hempty : designClass 1 2 1 = ∅ :=
    designClass_eq_empty_of_lt (by norm_num) (by norm_num) (by norm_num)
  have hreg_bot : regMinimaxRisk Θ ℓ 1 1 1 = ⊥ := by
    rw [regMinimaxRisk_def, ← le_bot_iff]
    refine (iInf₂_le (fun _ _ ↦ 0) fun X hX ↦ ?_).trans (by simp [hempty])
    rw [hempty] at hX; exact False.elim hX
  have hs : (1 : ℕ) ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
  have hfin : gaussianSeqMinimaxRisk 2 0 1 1 < ⊤ := by
    simpa using
      (gaussianSeqMinimaxRiskReal_zero_upper (d := 2) (s := 1) (by norm_num) hs zero_lt_one).1
  have hlo_seq := gaussianSeqMinimaxRiskReal_zero_lower (d := 2) (s := 1) (by norm_num) hs
    zero_lt_one
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * 2 / 1) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_pos 1]))
  have hlo_real : (3 / 500 : ℝ) ≤ gaussianSeqMinimaxRiskReal 2 0 1 1 :=
    (by nlinarith : (3 / 500 : ℝ) ≤ (3 / 500 : ℝ) * 1 ^ 2 * 1 * Real.log (Real.exp 1 * 2 / 1)).trans
      (by simpa using hlo_seq)
  have hseq_eq : seqMinimaxRisk Θ ℓ 1 = ((gaussianSeqMinimaxRiskReal 2 0 1 1 : ℝ) : EReal) := by
    rw [← gaussianSeqMinimaxRisk_toEReal_eq_seqMinimaxRisk 2 le_rfl zero_le_one 1,
      (ENNReal.ofReal_toReal hfin.ne).symm, ← gaussianSeqMinimaxRiskReal_def]
    exact EReal.coe_ennreal_ofReal.trans
      (congrArg Real.toEReal (max_eq_left (gaussianSeqMinimaxRiskReal_nonneg 2 0 1 1)))
  have hseq_ge :
      ((3 / 500 : ℝ) : EReal) ≤ seqMinimaxRisk Θ ℓ (Real.sqrt (1 ^ 2 * 1 / (1 : ℝ))) := by
    rw [show Real.sqrt (1 ^ 2 * 1 / (1 : ℝ)) = 1 by norm_num, hseq_eq]
    exact EReal.coe_le_coe_iff.mpr hlo_real
  refine ⟨fun θ _ ↦ convexOn_norm_sub_sq θ, hreg_bot, hseq_ge, fun heq ↦ ?_⟩
  rw [hreg_bot] at heq
  exact absurd (heq ▸ hseq_ge) (not_le_of_gt (EReal.bot_lt_coe (3 / 500 : ℝ)))

end SparseRegressionBridge

/-! ### 4. Gaussian Sequence-Model, Design-Class, and Diagonal-Class Minimax Rates -/

section MinimaxRateTheorems
private lemma one_le_log_exp_mul_rpow_of_le {d : ℕ} (hd : 1 ≤ d) {p τ : ℝ} (hp : 0 < p)
    (hτ : 0 < τ) (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ τ ^ 2) :
    1 ≤ Real.log (Real.exp 1 * d * τ ^ p) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (d : ℝ) ^ (-(2 / p)) ≤ τ ^ 2 := by
    simpa only [one_div, Real.rpow_neg hd_pos.le] using hlo
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) h1 (by positivity : 0 ≤ p / 2)
  rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp.ne'],
    Real.rpow_neg_one, ← Real.rpow_two τ, ← Real.rpow_mul hτ.le,
    show (2 : ℝ) * (p / 2) = p by ring] at hpow
  have hdtp := (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hpow hd_pos.le)
  rw [mul_assoc]
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hdtp))

/-- Algebraic identity $(\log(e d))^{-1} = 1 / (1 + \log d)$ for every integer $d \ge 1$. -/
theorem inv_log_exp_mul_eq_one_div {d : ℕ} (hd : 1 ≤ d) :
    (Real.log (Real.exp 1 * d))⁻¹ = 1 / (1 + Real.log d) := by
  rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr hd).ne', Real.log_exp, one_div]

/-- Non-asymptotic Gaussian sequence-model minimax risk sandwich under weak sparsity
($p \in (0, 1]$) with explicit constants $7 / 2000$ and $1203$. -/
theorem gaussianSeqMinimaxRiskReal_weak_sparse_bounds {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) (hε : 0 < ε)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2) (hhi : (ε / R) ^ 2 ≤ 1 / (1 + Real.log d)) :
    let τ := ε / R
    7 / 2000 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) ≤
        gaussianSeqMinimaxRiskReal d p R ε ∧
      gaussianSeqMinimaxRiskReal d p R ε ≤
        1203 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) :=
  ⟨gaussianSeqMinimaxRiskReal_lp_lower hd hp hR hε hlo hhi,
   gaussianSeqMinimaxRiskReal_lp_upper_1203 hd hp hR hε hlo hhi⟩

/-- Sharpened non-asymptotic Gaussian sequence-model minimax risk sandwich under weak sparsity
($p \in (0, 1]$) with explicit constants $7 / 2000$ and $6$. -/
theorem gaussianSeqMinimaxRiskReal_weak_sparse_bounds_six {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) (hε : 0 < ε) (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2)
    (hhi : (ε / R) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τ := ε / R
    7 / 2000 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) ≤
        gaussianSeqMinimaxRiskReal d p R ε ∧
      gaussianSeqMinimaxRiskReal d p R ε ≤
        6 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) := by
  have hhi' := hhi.trans_eq (inv_log_exp_mul_eq_one_div hd)
  exact ⟨gaussianSeqMinimaxRiskReal_lp_lower hd hp hR hε hlo hhi',
    (gaussianSeqMinimaxRiskReal_lp_upper hd hp hR hε hlo hhi').2⟩

/-- Non-asymptotic Gaussian sequence-model minimax risk sandwich under hard sparsity ($p = 0$,
$s \in \{1, \dots, d\}$) with explicit constants $3 / 500$ and $2$. -/
theorem gaussianSeqMinimaxRiskReal_hard_sparse_bounds {d s : ℕ} (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {ε : ℝ} (hε : 0 < ε) :
    3 / 500 * ε ^ 2 * s * Real.log (Real.exp 1 * d / s) ≤ gaussianSeqMinimaxRiskReal d 0 s ε ∧
      gaussianSeqMinimaxRiskReal d 0 s ε ≤ 2 * ε ^ 2 * s * Real.log (Real.exp 1 * d / s) :=
  ⟨gaussianSeqMinimaxRiskReal_zero_lower hd hs hε,
   (gaussianSeqMinimaxRiskReal_zero_upper hd hs hε).2⟩

/-- Explicit non-asymptotic minimax $\ell_2^2$ rate sandwich for sparse linear regression over
`designClass n d B` in the weak-sparsity regime $p \in (0, 1]$ and
$d^{-2 / p} \le \tau_n^2 \le (\log(e d))^{-1}$, with constants $7 / 2000$ and $6$. -/
theorem sparseRegMinimaxRiskReal_weak_sparse_bounds {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τn : ℝ := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    7 / 2000 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) ≤
        sparseRegMinimaxRiskReal n d p σ R B ∧
      sparseRegMinimaxRiskReal n d p σ R B ≤
        6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hdn)
  set ε : ℝ := Real.sqrt (σ ^ 2 * B / n)
  have hτ_eq : ε / R = τn := by
    dsimp only [ε, τn]
    rw [← Real.sqrt_sq hR.le, ← Real.sqrt_div (by positivity), Real.sq_sqrt (sq_nonneg R), div_div,
      mul_comm (n : ℝ) (R ^ 2)]
  rw [sparseRegMinimaxRiskReal_eq_gaussianSeqMinimaxRiskReal hd hdn hp.1.le hσ hR.le hB, ← hτ_eq]
  exact gaussianSeqMinimaxRiskReal_weak_sparse_bounds_six hd hp hR
    (Real.sqrt_pos.mpr (by positivity)) (hτ_eq.symm ▸ hlo) (hτ_eq.symm ▸ hhi)

/-- Explicit non-asymptotic minimax $\ell_2^2$ rate sandwich for sparse linear regression over
`designClass n d B` in the hard-sparsity regime $p = 0$, $s \in \{1, \dots, d\}$, with constants
$3 / 500$ and $2$. -/
theorem sparseRegMinimaxRiskReal_hard_sparse_bounds {n d s : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    3 / 500 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) ≤
        sparseRegMinimaxRiskReal n d 0 σ s B ∧
      sparseRegMinimaxRiskReal n d 0 σ s B ≤
        2 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hdn)
  set ε : ℝ := Real.sqrt (σ ^ 2 * B / n)
  have hε_sq : ε ^ 2 = σ ^ 2 * B / n := Real.sq_sqrt (by positivity)
  rw [sparseRegMinimaxRiskReal_eq_gaussianSeqMinimaxRiskReal hd hdn le_rfl hσ (Nat.cast_nonneg s)
    hB]
  change 3 / 500 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) ≤
      gaussianSeqMinimaxRiskReal d 0 s ε ∧
    gaussianSeqMinimaxRiskReal d 0 s ε ≤ 2 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s)
  rw [← hε_sq]
  exact gaussianSeqMinimaxRiskReal_hard_sparse_bounds hd hs (Real.sqrt_pos.mpr (by positivity))

/-- Universal-constant minimax rate characterization for sparse linear regression over
`designClass n d B`, simultaneously covering weak sparsity ($p \in (0, 1]$) and hard sparsity
($p = 0$, $s \in \{1, \dots, d\}$) with parameter-independent constants $0 < c_\ell < c_u$
(witnessed by $c_\ell = 7 / 2000$ and $c_u = 6$). -/
theorem exists_universal_constants_sparseRegMinimaxRiskReal :
    ∃ c_l c_u : ℝ, 0 < c_l ∧ c_l < c_u ∧
      (∀ {n d : ℕ}, 1 ≤ d → d ≤ n → ∀ {p σ R B : ℝ},
        p ∈ Set.Ioc 0 1 → 0 < σ → 0 < R → 0 < B →
        1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 →
        (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹ →
        let τn : ℝ := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
        c_l * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) ≤
            sparseRegMinimaxRiskReal n d p σ R B ∧
          sparseRegMinimaxRiskReal n d p σ R B ≤
            c_u * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2)) ∧
      (∀ {n d s : ℕ}, 1 ≤ d → d ≤ n → s ∈ Finset.Icc 1 d → ∀ {σ B : ℝ},
        0 < σ → 0 < B →
        c_l * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) ≤
            sparseRegMinimaxRiskReal n d 0 σ s B ∧
          sparseRegMinimaxRiskReal n d 0 σ s B ≤
            c_u * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s)) := by
  refine ⟨7 / 2000, 6, by norm_num, by norm_num,
    fun {n d} hd hdn {p σ R B} hp hσ hR hB hlo hhi ↦
      sparseRegMinimaxRiskReal_weak_sparse_bounds hd hdn hp hσ hR hB hlo hhi,
    fun {n d s} hd hdn hs {σ B} hσ hB ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := sparseRegMinimaxRiskReal_hard_sparse_bounds (n := n) hd hdn hs hσ hB
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d / s) := by
    rw [mul_div_assoc]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
      ((one_le_div hs_pos).mpr (Nat.cast_le.mpr hsd)))
  have hfac_nn : 0 ≤ (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by positivity
  exact ⟨(by nlinarith : 7 / 2000 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) ≤
      3 / 500 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s)).trans hlo,
    hhi.trans (by nlinarith)⟩
private lemma diagSparseRegMinimaxRisk_le_of_stols_sSup_le {n d : ℕ} (hn : 1 ≤ n)
    {p σ R B η M : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hη : 0 < η) (hM : 0 ≤ M)
    (hsSup : sSup ((fun X ↦ sSup ((fun θstar ↦
        ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
          EuclideanSpace.lpQuasiBall (ι := Fin d) p R)) '' diagDesignClass n d B) ≤ M) :
    diagSparseRegMinimaxRisk n d p σ R B < ⊤ ∧ diagSparseRegMinimaxRiskReal n d p σ R B ≤ M := by
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.lpQuasiBall p R
  let f : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun X θstar ↦ ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ
  set C_unif : ℝ := 2 * (d : ℝ) * (σ ^ 2 * B / n) + (d : ℝ) * η ^ 2
  have hpt_unif : ∀ X ∈ diagDesignClass n d B, ∀ θstar, f X θstar ≤ C_unif := fun X hX θstar ↦ by
    have hbase :=
      integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass hn hσ hB hη hX θstar
    rw [stolsRiskBound_def] at hbase
    have ht1 := mul_le_of_le_one_right (by positivity : 0 ≤ (d : ℝ) * (σ ^ 2 * B / n))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        0 ≤ (η / Real.sqrt (σ ^ 2 * B / n)) ^ 2 / 2)))
    have ht2 : (∑ i : Fin d, min (θstar i ^ 2) (σ ^ 2 * B / n)) ≤ (d : ℝ) * (σ ^ 2 * B / n) :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq (by simp)
    have ht3 : (∑ i : Fin d, min (θstar i ^ 2) (η ^ 2)) ≤ (d : ℝ) * η ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq (by simp)
    dsimp only [f, C_unif]; linarith
  have hb_in : ∀ X ∈ diagDesignClass n d B, BddAbove (f X '' Θ) := fun X hX ↦
    ⟨C_unif, by rintro _ ⟨θstar, -, rfl⟩; exact hpt_unif X hX θstar⟩
  have hb_out : BddAbove ((fun X ↦ sSup (f X '' Θ)) '' diagDesignClass n d B) := by
    refine ⟨max C_unif 0, ?_⟩; rintro _ ⟨X, hX, rfl⟩
    rcases Θ.eq_empty_or_nonempty with hΘe | hΘne
    · simp [hΘe]
    · exact (csSup_le (hΘne.image _) (by rintro _ ⟨θ, _, rfl⟩; exact hpt_unif X hX θ)).trans
        (le_max_left _ _)
  have hle : diagSparseRegMinimaxRisk n d p σ R B ≤ ENNReal.ofReal M := by
    rw [diagSparseRegMinimaxRisk_def]
    refine (iInf₂_le (stolsEstimate η) fun X _ ↦ measurable_stolsEstimate η X).trans
      (iSup₂_le fun X hX ↦ iSup₂_le fun θstar hθ ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stolsEstimate_sub_sq η X θstar σ)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((le_csSup (hb_in X hX) ⟨θstar, hθ, rfl⟩).trans ((le_csSup hb_out ⟨X, hX, rfl⟩).trans hsSup))
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, (diagSparseRegMinimaxRiskReal_def ..).trans_le
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM))⟩

/-- Non-asymptotic minimax $\ell_2^2$ rate sandwich over `diagDesignClass n d B` in the
weak-sparsity regime $p \in (0, 1]$ and $d^{-2 / p} \le \tau_n^2 \le (\log(e d))^{-1}$, with
constants $7 / 2000$ and $6$. -/
theorem diagSparseRegMinimaxRiskReal_weak_sparse_bounds {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τn : ℝ := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    7 / 2000 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) ≤
        diagSparseRegMinimaxRiskReal n d p σ R B ∧
      diagSparseRegMinimaxRiskReal n d p σ R B ≤
        6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn; have hn : 1 ≤ n := hd.trans hdn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_ge1 := one_le_log_exp_mul_rpow_of_le hd hp.1 (Real.sqrt_pos.mpr (by positivity)) hlo
  obtain ⟨hfin, hup⟩ := diagSparseRegMinimaxRisk_le_of_stols_sSup_le hn hσ hB
    (Real.sqrt_pos.mpr (by positivity)) (by positivity)
    (stols_weak_sparse_risk_le_diagDesignClass hn hd hp hσ hR hB hlo hhi)
  exact ⟨(sparseRegMinimaxRiskReal_weak_sparse_bounds hd hdn hp hσ hR hB hlo hhi).1.trans
    (ENNReal.toReal_mono hfin.ne (sparseRegMinimaxRisk_le_diagSparseRegMinimaxRisk hn p σ R hB)),
    hup⟩

/-- Non-asymptotic minimax $\ell_2^2$ rate sandwich over `diagDesignClass n d B` in the
hard-sparsity regime $p = 0$, $s \in \{1, \dots, d\}$, with constants $3 / 500$ and $6$. -/
theorem diagSparseRegMinimaxRiskReal_hard_sparse_bounds {n d s : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    3 / 500 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) ≤
        diagSparseRegMinimaxRiskReal n d 0 σ s B ∧
      diagSparseRegMinimaxRiskReal n d 0 σ s B ≤
        6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  have hn : 1 ≤ n := hd.trans hdn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d / s) := by
    rw [mul_div_assoc]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (le_mul_of_one_le_right (Real.exp_pos 1).le ((one_le_div hs_pos).mpr (Nat.cast_le.mpr hsd))))
  obtain ⟨hfin, hup⟩ := diagSparseRegMinimaxRisk_le_of_stols_sSup_le hn hσ hB
    (Real.sqrt_pos.mpr (by positivity)) (by positivity)
    (stols_hard_sparse_risk_le_diagDesignClass hn hd hs hσ hB)
  exact ⟨(sparseRegMinimaxRiskReal_hard_sparse_bounds hd hdn hs hσ hB).1.trans
    (ENNReal.toReal_mono hfin.ne (sparseRegMinimaxRisk_le_diagSparseRegMinimaxRisk hn 0 σ s hB)),
    hup⟩

/-- Concrete non-degenerate intended-domain witness at $(n, d, p, \sigma, R, B) =
(100, 10, 1 / 2, 1, 1, 10)$ verifying joint satisfiability of all moderate-SNR weak-sparsity
regime hypotheses and strict positivity of `sparseRegMinimaxRiskReal`. -/
theorem sparseRegMinimaxRiskReal_weak_sparse_witness :
    let τn : ℝ := Real.sqrt (1 ^ 2 * 10 / (1 ^ 2 * (100 : ℝ)))
    1 / (10 : ℝ) ^ (2 / (1 / 2 : ℝ)) ≤ τn ^ 2 ∧ τn ^ 2 ≤ (Real.log (Real.exp 1 * 10))⁻¹ ∧
      0 < sparseRegMinimaxRiskReal 100 10 (1 / 2) 1 1 10 ∧
      7 / 2000 * (τn ^ 2 * Real.log (Real.exp 1 * 10 * τn ^ (1 / 2 : ℝ))) ^ (3 / 4 : ℝ) ≤
        sparseRegMinimaxRiskReal 100 10 (1 / 2) 1 1 10 ∧
      sparseRegMinimaxRiskReal 100 10 (1 / 2) 1 1 10 ≤
        6 * (τn ^ 2 * Real.log (Real.exp 1 * 10 * τn ^ (1 / 2 : ℝ))) ^ (3 / 4 : ℝ) := by
  intro τn
  have hτ_sq : τn ^ 2 = 1 / 10 := by dsimp only [τn]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlo : 1 / (10 : ℝ) ^ (2 / (1 / 2 : ℝ)) ≤ τn ^ 2 := by
    rw [hτ_sq, show (2 / (1 / 2 : ℝ)) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hlog_le10 : Real.log (Real.exp 1 * 10) ≤ 10 := by
    have hlt : Real.exp 1 * 10 ≤ Real.exp 10 := calc
      Real.exp 1 * 10 ≤ 30 := by linarith [Real.exp_one_lt_three]
      _ ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_le_log (by positivity) hlt).trans_eq (Real.log_exp 10)
  have hhi : τn ^ 2 ≤ (Real.log (Real.exp 1 * 10))⁻¹ := by
    rw [hτ_sq, one_div]
    exact inv_anti₀ (Real.log_pos (by linarith [Real.one_le_exp zero_le_one])) hlog_le10
  have hbounds := sparseRegMinimaxRiskReal_weak_sparse_bounds (n := 100) (d := 10)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ zero_lt_one zero_lt_one (by norm_num)
    hlo hhi
  change 7 / 2000 * 1 ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * 10 * τn ^ (1 / 2 : ℝ))) ^
      (1 - (1 / 2 : ℝ) / 2) ≤ sparseRegMinimaxRiskReal 100 10 (1 / 2) 1 1 10 ∧
    sparseRegMinimaxRiskReal 100 10 (1 / 2) 1 1 10 ≤
      6 * 1 ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * 10 * τn ^ (1 / 2 : ℝ))) ^
        (1 - (1 / 2 : ℝ) / 2) at hbounds
  rw [one_pow, mul_one, mul_one, show (1 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at hbounds
  have hlog_ge1 := one_le_log_exp_mul_rpow_of_le (d := 10) (by norm_num) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) hlo
  have hbase_pos : 0 < τn ^ 2 * Real.log (Real.exp 1 * 10 * τn ^ (1 / 2 : ℝ)) :=
    mul_pos (by linarith) (zero_lt_one.trans_le hlog_ge1)
  exact ⟨hlo, hhi, (mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase_pos _)).trans_le hbounds.1,
    hbounds.1, hbounds.2⟩
end MinimaxRateTheorems

end Papers.arxiv_2402_00382
