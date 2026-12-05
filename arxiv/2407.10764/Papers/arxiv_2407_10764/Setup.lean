module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yijie Wang, Grani A. Hanasusanto, and Chin Pang Ho, "Generalization Bounds for Contextual Stochastic
Optimization using Kernel Regression", arXiv:2407.10764 (snapshot dated 2024-07-15),
https://arxiv.org/abs/2407.10764. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_10764/README.md. -/

public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Setup and Deterministic Estimates for Kernel Contextual Stochastic Optimization

Canonical formalization of the problem setup, Nadaraya--Watson estimator with a spherical kernel,
optimal bandwidth and sample complexity formulas, Euclidean ball-volume lower bounds, covering
number bounds, and deterministic bias and algebraic estimates for arXiv:2407.10764 (snapshot dated
2024-07-15).

## Main declarations

- `Papers.arxiv_2407_10764.conditionalLoss`: true conditional expected loss
  $\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ against the regular conditional kernel.
- `Papers.arxiv_2407_10764.condExp_eq_conditionalLoss_ae`: identification with Mathlib's
  conditional expectation `condExp`.
- `Papers.arxiv_2407_10764.sphericalKernel`,
  `Papers.arxiv_2407_10764.nwExpectedLoss`: spherical Nadaraya--Watson estimator
  $\hat{\mathbb{E}}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ built on
  `ProbabilityTheory.nadarayaWatsonEstimator`.
- `Papers.arxiv_2407_10764.conditionalExpectationSurrogate`,
  `Papers.arxiv_2407_10764.abs_conditionalLoss_sub_surrogate_le_of_nonempty`,
  `Papers.arxiv_2407_10764.abs_conditionalLoss_sub_surrogate_le_one_of_empty`: conditional
  surrogate $\tilde m(\bm\gamma)$ and its deterministic bias bounds.
- `Papers.arxiv_2407_10764.unitBallVolumeConst`,
  `Papers.arxiv_2407_10764.measureReal_closedBall_ge_of_density_lower`: Euclidean ball
  volume constant $c = \pi^{p/2} / \Gamma(p/2 + 1)$ and density-based ball mass lower bound.
- `Papers.arxiv_2407_10764.optimalBandwidth`,
  `Papers.arxiv_2407_10764.optimalSuboptimalityError`,
  `Papers.arxiv_2407_10764.sampleComplexityThreshold`: optimal bandwidth $h(n)$,
  suboptimality error term, and sample complexity lower bound.
- `Papers.arxiv_2407_10764.exists_finset_isCover_diam`: Euclidean covering net of size at
  most $3^d (D/\tau)^d$ for $0 < \tau \le D$.

## Source correspondence

From `Manuscript.tex` (snapshot dated 2024-07-15):

- `\label{eq:conditional_expectation_problem}`: `conditionalLoss`,
  `condExp_eq_conditionalLoss_ae`.
- `\label{eq:nadaraya-watson}`, `\label{eq:naive_kernel}`: `sphericalKernel`, `nwExpectedLoss`.
- Proof of `\label{thm:navie_finite_bd}` (lines 286--327, 381--391):
  `conditionalExpectationSurrogate`, `abs_conditionalLoss_sub_surrogate_le_of_nonempty`,
  `abs_conditionalLoss_sub_surrogate_le_one_of_empty`, `unitBallVolumeConst`,
  `measureReal_closedBall_ge_of_density_lower`, `one_sub_exp_neg_two_mul_sq_ge`,
  `two_mul_pow_sub_le_two_exp`.
- Proof of `\label{thm:suboptimality}` (line 401): `exists_finset_isCover_diam`.

## Formalization Notes

In `\label{eq:naive_kernel}` (line 193), the kernel $\mathcal{K}(\bm\theta)$ is written as
$\mathbb{I}(\lVert \bm\theta \rVert \le h)$ while evaluated at $(\bm\gamma - \bm\gamma^i)/h$ in
`\label{eq:nadaraya-watson}`; Proposition 1 (lines 271--276) clarifies that the indicator weight
is $\mathbb{I}(\lVert \bm\gamma - \bm\gamma^i \rVert \le h)$, i.e. `sphericalKernel` evaluated on
`dist γ γ_i / h`. The density lower bound $c \underline{f} h^p \le p_h$ requires the ball
$\overline{B}(\bm\gamma, h)$ to lie a.e. in the support of $f$
(`measureReal_closedBall_ge_of_density_lower`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_10764

section ConditionalObjective

variable {d p q : ℕ}

/-- True conditional expected loss $\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$
defined by integrating $\ell(\bm x, \cdot)$ against a regular conditional kernel `κ γ` on
$\mathbb{R}^q$ given $\bm\gamma \in \mathbb{R}^p$ (such as `μ₀.condKernel`). -/
noncomputable def conditionalLoss
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ξ, ℓ x ξ ∂(κ γ)

/-- Unfolding lemma for `conditionalLoss`. -/
lemma conditionalLoss_def
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ) :
    conditionalLoss κ ℓ = fun x γ ↦ ∫ ξ, ℓ x ξ ∂(κ γ) := rfl

/-- Pointwise evaluation of `conditionalLoss`. -/
@[simp, grind =] lemma conditionalLoss_apply
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin p)) :
    conditionalLoss κ ℓ x γ = ∫ ξ, ℓ x ξ ∂(κ γ) := rfl

/-- For $\ell(\bm x, \cdot) \in [0, 1]$, `conditionalLoss` is nonnegative. -/
theorem conditionalLoss_nonneg
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))}
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    (γ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ conditionalLoss κ ℓ x γ := by
  rw [conditionalLoss_apply]
  exact integral_nonneg fun ξ ↦ (hℓ_range ξ).1

/-- For a Markov kernel `κ` and $\ell(\bm x, \cdot) \in [0, 1]$, `conditionalLoss` is at most
$1$. -/
theorem conditionalLoss_le_one
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_meas : Measurable (ℓ x))
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    (γ : EuclideanSpace ℝ (Fin p)) :
    conditionalLoss κ ℓ x γ ≤ 1 := by
  rw [conditionalLoss_apply]
  have hint : Integrable (ℓ x) (κ γ) :=
    Integrable.of_mem_Icc 0 1 hℓ_meas.aemeasurable (ae_of_all _ hℓ_range)
  have hle : ∫ ξ, ℓ x ξ ∂(κ γ) ≤ ∫ _, (1 : ℝ) ∂(κ γ) :=
    integral_mono hint (integrable_const 1) fun ξ ↦ (hℓ_range ξ).2
  simpa using hle

/-- For a Markov kernel `κ` and $\ell(\bm x, \cdot) \in [0, 1]$, `conditionalLoss` lies in
$[0, 1]$. -/
theorem conditionalLoss_mem_Icc
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_meas : Measurable (ℓ x))
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    (γ : EuclideanSpace ℝ (Fin p)) :
    conditionalLoss κ ℓ x γ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨conditionalLoss_nonneg hℓ_range γ, conditionalLoss_le_one hℓ_meas hℓ_range γ⟩

/-- $L_x$-Lipschitz continuity of $\ell(\cdot, \bm\xi)$ transfers to
`conditionalLoss κ ℓ · γ`. -/
theorem conditionalLoss_abs_sub_le
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {Lx : ℝ} (hℓ_meas : ∀ x, Measurable (ℓ x))
    (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin p)) :
    |conditionalLoss κ ℓ x₁ γ - conditionalLoss κ ℓ x₂ γ| ≤ Lx * dist x₁ x₂ := by
  rw [conditionalLoss_apply, conditionalLoss_apply]
  have h1 : Integrable (ℓ x₁) (κ γ) :=
    Integrable.of_mem_Icc 0 1 (hℓ_meas x₁).aemeasurable (ae_of_all _ (hℓ_range x₁))
  have h2 : Integrable (ℓ x₂) (κ γ) :=
    Integrable.of_mem_Icc 0 1 (hℓ_meas x₂).aemeasurable (ae_of_all _ (hℓ_range x₂))
  rw [← integral_sub h1 h2]
  have hnorm : ‖∫ ξ, (ℓ x₁ ξ - ℓ x₂ ξ) ∂(κ γ)‖ ≤
      ∫ ξ, ‖ℓ x₁ ξ - ℓ x₂ ξ‖ ∂(κ γ) := norm_integral_le_integral_norm _
  have hbound : ∫ ξ, ‖ℓ x₁ ξ - ℓ x₂ ξ‖ ∂(κ γ) ≤
      ∫ _, Lx * dist x₁ x₂ ∂(κ γ) := by
    refine integral_mono (h1.sub h2).norm (integrable_const _) fun ξ ↦ ?_
    simpa only [Real.norm_eq_abs] using hℓ_lip x₁ x₂ ξ
  have hconst : ∫ _, Lx * dist x₁ x₂ ∂(κ γ) = Lx * dist x₁ x₂ := by simp
  simpa only [Real.norm_eq_abs] using hnorm.trans (hbound.trans_eq hconst)

/-- Identification of `conditionalLoss` with Mathlib's conditional expectation
`P₀[fun ω ↦ ℓ x (ξ₀ ω) | MeasurableSpace.comap γ₀ inferInstance]` for any regular conditional
distribution kernel `κ` disintegrating `μ₀`. -/
theorem condExp_eq_conditionalLoss_ae
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γ₀ : Ω₀ → EuclideanSpace ℝ (Fin p)} {ξ₀ : Ω₀ → EuclideanSpace ℝ (Fin q)}
    (hγ₀ : Measurable γ₀) (hξ₀ : Measurable ξ₀)
    (h_law : HasLaw (fun ω ↦ (γ₀ ω, ξ₀ ω)) μ₀ P₀)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_meas : Measurable (ℓ x))
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) :
    P₀[fun ω ↦ ℓ x (ξ₀ ω) | MeasurableSpace.comap γ₀ inferInstance] =ᵐ[P₀]
      fun ω ↦ conditionalLoss κ ℓ x (γ₀ ω) := by
  have hint : Integrable (fun ω ↦ ℓ x (ξ₀ ω)) P₀ :=
    Integrable.of_mem_Icc 0 1 (hℓ_meas.comp hξ₀).aemeasurable
      (ae_of_all _ fun ω ↦ hℓ_range (ξ₀ ω))
  have hcond := condExp_ae_eq_integral_condDistrib hγ₀ hξ₀.aemeasurable
    hℓ_meas.stronglyMeasurable hint
  have hfst : P₀.map γ₀ = μ₀.fst := by
    rw [← Measure.fst_map_prodMk hγ₀ hξ₀, h_law.map_eq]
  have hdis : P₀.map (fun ω ↦ (γ₀ ω, ξ₀ ω)) = P₀.map γ₀ ⊗ₘ κ := by
    rw [h_law.map_eq, hfst, hκ]
  have hker : condDistrib ξ₀ γ₀ P₀ =ᵐ[P₀.map γ₀] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hγ₀.aemeasurable hξ₀.aemeasurable hdis
  filter_upwards [hcond, ae_of_ae_map hγ₀.aemeasurable hker] with ω hω hωk
  rw [hω, hωk, conditionalLoss_apply]

end ConditionalObjective

section NadarayaWatsonSetup

/-- Spherical boxcar kernel $K(u) = \mathbf{1}_{[0, 1]}(u)$ used in the Nadaraya--Watson
estimator. -/
noncomputable def sphericalKernel : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1

/-- Unfolding lemma for `sphericalKernel`. -/
lemma sphericalKernel_def : sphericalKernel = (Set.Icc (0 : ℝ) 1).indicator 1 := rfl

/-- Pointwise evaluation of `sphericalKernel`. -/
@[simp, grind =] lemma sphericalKernel_apply (u : ℝ) :
    sphericalKernel u = if u ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  rw [sphericalKernel_def, Set.indicator_apply, Pi.one_apply]

/-- `sphericalKernel` is pointwise nonnegative. -/
lemma sphericalKernel_nonneg (u : ℝ) : 0 ≤ sphericalKernel u := by
  rw [sphericalKernel_apply]
  split_ifs <;> norm_num

/-- `sphericalKernel` is Borel measurable. -/
lemma measurable_sphericalKernel : Measurable sphericalKernel :=
  measurable_const.indicator measurableSet_Icc

/-- For $h > 0$, `sphericalKernel (dist γ θ / h)` evaluates to
$\mathbf{1}(\|\gamma - \theta\| \le h)$. -/
lemma sphericalKernel_div_eq_ite {E : Type*} [PseudoMetricSpace E] {h : ℝ} (hh : 0 < h)
    (γ θ : E) :
    sphericalKernel (dist γ θ / h) = if dist γ θ ≤ h then 1 else 0 := by
  rw [sphericalKernel_apply]
  have hiff : dist γ θ / h ∈ Set.Icc (0 : ℝ) 1 ↔ dist γ θ ≤ h :=
    ⟨fun hmem ↦ (div_le_one hh).mp hmem.2, fun hle ↦ ⟨div_nonneg dist_nonneg hh.le,
      (div_le_one hh).mpr hle⟩⟩
  simp only [hiff]

variable {n d p q : ℕ}

/-- Data-driven spherical Nadaraya--Watson estimator
$\hat{\mathbb{E}}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ of the conditional expected loss from
samples $\{(\bm\gamma^i, \bm\xi^i)\}_{i=1}^n$, returning $0$ when no sample covariate lies in
$\overline{B}(\bm\gamma, h)$. -/
noncomputable def nwExpectedLoss (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp (fun i ↦ ℓ x (ξSamp i)) γ

/-- Unfolding lemma for `nwExpectedLoss`. -/
lemma nwExpectedLoss_def (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) :
    nwExpectedLoss h γSamp ξSamp ℓ γ =
      fun x ↦ ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp
        (fun i ↦ ℓ x (ξSamp i)) γ := rfl

/-- Pointwise evaluation of `nwExpectedLoss`. -/
@[simp, grind =] lemma nwExpectedLoss_apply (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    nwExpectedLoss h γSamp ξSamp ℓ γ x =
      ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp
        (fun i ↦ ℓ x (ξSamp i)) γ := rfl

private lemma nadarayaWatsonDenom_spherical_eq_card {E : Type*} [PseudoMetricSpace E]
    {h : ℝ} (hh : 0 < h) (γSamp : Fin n → E) (γ : E) :
    ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h γSamp γ =
      ((Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).card : ℝ) := by
  rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
  simp_rw [sphericalKernel_div_eq_ite hh]
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- When no covariate sample lies within distance $h$ of $\gamma$, `nwExpectedLoss` equals $0$. -/
theorem nwExpectedLoss_of_count_eq_zero {h : ℝ} (hh : 0 < h)
    {γSamp : Fin n → EuclideanSpace ℝ (Fin p)} (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    {γ : EuclideanSpace ℝ (Fin p)} (x : EuclideanSpace ℝ (Fin d))
    (hempty : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h) = ∅) :
    nwExpectedLoss h γSamp ξSamp ℓ γ x = 0 := by
  rw [nwExpectedLoss_apply]
  refine ProbabilityTheory.nadarayaWatsonEstimator_of_denom_eq_zero _ ?_
  rw [nadarayaWatsonDenom_spherical_eq_card hh, hempty, Finset.card_empty, Nat.cast_zero]

/-- When at least one covariate sample lies within distance $h$ of $\gamma$, `nwExpectedLoss`
equals the average of $\ell(\bm x, \bm\xi^i)$ over samples in $\overline{B}(\bm\gamma, h)$. -/
theorem nwExpectedLoss_of_count_ne_zero {h : ℝ} (hh : 0 < h)
    {γSamp : Fin n → EuclideanSpace ℝ (Fin p)} (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    {γ : EuclideanSpace ℝ (Fin p)} (x : EuclideanSpace ℝ (Fin d))
    (hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).Nonempty) :
    nwExpectedLoss h γSamp ξSamp ℓ γ x =
      (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h, ℓ x (ξSamp i)) /
        ((Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).card : ℝ) := by
  rw [nwExpectedLoss_apply]
  have hdenom : ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h γSamp γ ≠ 0 := by
    rw [nadarayaWatsonDenom_spherical_eq_card hh]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  rw [ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero _ hdenom,
    nadarayaWatsonDenom_spherical_eq_card hh]
  congr 1
  simp_rw [sphericalKernel_div_eq_ite hh, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]

/-- When $\ell(\bm x, \cdot) \in [0, 1]$, `nwExpectedLoss` lies in $[0, 1]$. -/
theorem nwExpectedLoss_mem_Icc {h : ℝ} (hh : 0 < h)
    (γSamp : Fin n → EuclideanSpace ℝ (Fin p)) (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (γ : EuclideanSpace ℝ (Fin p)) {x : EuclideanSpace ℝ (Fin d)}
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) :
    nwExpectedLoss h γSamp ξSamp ℓ γ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).Nonempty
  · have hdenom : ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h γSamp γ ≠ 0 := by
      rw [nadarayaWatsonDenom_spherical_eq_card hh]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    rw [nwExpectedLoss_apply]
    exact ⟨ProbabilityTheory.le_nadarayaWatsonEstimator hdenom sphericalKernel_nonneg
        fun i ↦ (hℓ_range (ξSamp i)).1,
      ProbabilityTheory.nadarayaWatsonEstimator_le hdenom sphericalKernel_nonneg
        fun i ↦ (hℓ_range (ξSamp i)).2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [nwExpectedLoss_of_count_eq_zero hh ξSamp ℓ x hne]
    exact ⟨le_rfl, zero_le_one⟩

/-- $L_x$-Lipschitz continuity of $\ell(\cdot, \bm\xi)$ transfers to
`nwExpectedLoss`. -/
theorem nwExpectedLoss_abs_sub_le {h : ℝ} (hh : 0 < h)
    (γSamp : Fin n → EuclideanSpace ℝ (Fin p)) (ξSamp : Fin n → EuclideanSpace ℝ (Fin q))
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {Lx : ℝ} (hLx : 0 ≤ Lx)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (γ : EuclideanSpace ℝ (Fin p)) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    |nwExpectedLoss h γSamp ξSamp ℓ γ x₁ - nwExpectedLoss h γSamp ξSamp ℓ γ x₂| ≤
      Lx * dist x₁ x₂ := by
  by_cases hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).Nonempty
  · rw [nwExpectedLoss_of_count_ne_zero hh _ _ _ hne,
      nwExpectedLoss_of_count_ne_zero hh _ _ _ hne]
    let S := Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_pos,
      div_le_iff₀ hcard_pos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S, |ℓ x₁ (ξSamp i) - ℓ x₂ (ξSamp i)|
        ≤ ∑ _ ∈ S, (Lx * dist x₁ x₂) :=
          Finset.sum_le_sum fun i _ ↦ hℓ_lip x₁ x₂ (ξSamp i)
      _ = Lx * dist x₁ x₂ * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [nwExpectedLoss_of_count_eq_zero hh _ _ _ hne,
      nwExpectedLoss_of_count_eq_zero hh _ _ _ hne, sub_self, abs_zero]
    exact mul_nonneg hLx dist_nonneg

/-- Conditional-mean Nadaraya--Watson surrogate $\tilde m(\bm\gamma)$ obtained by replacing each
response $\ell(\bm x, \bm\xi^i)$ with $\mathbb{E}_{\bm\gamma^i}[\ell(\bm x, \tilde{\bm\xi})]$. -/
noncomputable def conditionalExpectationSurrogate
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp
    (fun i ↦ conditionalLoss κ ℓ x (γSamp i)) γ

/-- Unfolding lemma for `conditionalExpectationSurrogate`. -/
lemma conditionalExpectationSurrogate_def
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) :
    conditionalExpectationSurrogate κ h γSamp ℓ γ =
      fun x ↦ ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp
        (fun i ↦ conditionalLoss κ ℓ x (γSamp i)) γ := rfl

/-- Pointwise evaluation of `conditionalExpectationSurrogate`. -/
@[simp, grind =] lemma conditionalExpectationSurrogate_apply
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    (h : ℝ) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    conditionalExpectationSurrogate κ h γSamp ℓ γ x =
      ProbabilityTheory.nadarayaWatsonEstimator sphericalKernel h γSamp
        (fun i ↦ conditionalLoss κ ℓ x (γSamp i)) γ := rfl

/-- When no covariate sample lies within distance $h$ of $\gamma$,
`conditionalExpectationSurrogate` equals $0$. -/
theorem conditionalExpectationSurrogate_of_count_eq_zero
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    {h : ℝ} (hh : 0 < h) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (hempty : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h) = ∅) :
    conditionalExpectationSurrogate κ h γSamp ℓ γ x = 0 := by
  rw [conditionalExpectationSurrogate_apply]
  refine ProbabilityTheory.nadarayaWatsonEstimator_of_denom_eq_zero _ ?_
  rw [nadarayaWatsonDenom_spherical_eq_card hh, hempty, Finset.card_empty, Nat.cast_zero]

/-- When at least one covariate sample lies within distance $h$ of $\gamma$,
`conditionalExpectationSurrogate` equals the average of `conditionalLoss κ ℓ x (γSamp i)` over
samples in $\overline{B}(\bm\gamma, h)$. -/
theorem conditionalExpectationSurrogate_of_count_ne_zero
    (κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    {h : ℝ} (hh : 0 < h) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ)
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).Nonempty) :
    conditionalExpectationSurrogate κ h γSamp ℓ γ x =
      (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h,
        conditionalLoss κ ℓ x (γSamp i)) /
          ((Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).card : ℝ) := by
  rw [conditionalExpectationSurrogate_apply]
  have hdenom : ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h γSamp γ ≠ 0 := by
    rw [nadarayaWatsonDenom_spherical_eq_card hh]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  rw [ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero _ hdenom,
    nadarayaWatsonDenom_spherical_eq_card hh]
  congr 1
  simp_rw [sphericalKernel_div_eq_ite hh, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]

/-- Deterministic conditional bias bound: when at least one covariate sample lies in
$\overline{B}(\bm\gamma, h)$, the difference
$|\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})] - \tilde m(\bm\gamma)|$ is at most
$L_\gamma h$. -/
theorem abs_conditionalLoss_sub_surrogate_le_of_nonempty
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))}
    {h : ℝ} (hh : 0 < h) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
    (hm_lip : ∀ γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    (γ : EuclideanSpace ℝ (Fin p))
    (hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h).Nonempty) :
    |conditionalLoss κ ℓ x γ - conditionalExpectationSurrogate κ h γSamp ℓ γ x| ≤
      Lγ * h := by
  rw [conditionalExpectationSurrogate_of_count_ne_zero κ hh γSamp ℓ γ x hne]
  let S := Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hdiff : conditionalLoss κ ℓ x γ -
        (∑ i ∈ S, conditionalLoss κ ℓ x (γSamp i)) / (S.card : ℝ) =
      (∑ i ∈ S, (conditionalLoss κ ℓ x γ - conditionalLoss κ ℓ x (γSamp i))) /
        (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ S, |conditionalLoss κ ℓ x γ - conditionalLoss κ ℓ x (γSamp i)|
      ≤ ∑ i ∈ S, Lγ * dist γ (γSamp i) :=
        Finset.sum_le_sum fun i _ ↦ hm_lip γ (γSamp i)
    _ ≤ ∑ _ ∈ S, Lγ * h := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 hLγ
    _ = Lγ * h * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- When no covariate sample lies in $\overline{B}(\bm\gamma, h)$, the bias
$|\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})] - \tilde m(\bm\gamma)|$ is at most $1$. -/
theorem abs_conditionalLoss_sub_surrogate_le_one_of_empty
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    {h : ℝ} (hh : 0 < h) (γSamp : Fin n → EuclideanSpace ℝ (Fin p))
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_meas : Measurable (ℓ x))
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) (γ : EuclideanSpace ℝ (Fin p))
    (hempty : (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i) ≤ h) = ∅) :
    |conditionalLoss κ ℓ x γ - conditionalExpectationSurrogate κ h γSamp ℓ γ x| ≤ 1 := by
  rw [conditionalExpectationSurrogate_of_count_eq_zero κ hh γSamp ℓ γ x hempty, sub_zero]
  have hmem := conditionalLoss_mem_Icc (κ := κ) hℓ_meas hℓ_range γ
  exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩

end NadarayaWatsonSetup

section BallVolumeAndCovering

/-- Volume constant $c = \pi^{p/2} / \Gamma(p/2 + 1)$ of the unit Euclidean ball in $\mathbb{R}^p$.
-/
noncomputable def unitBallVolumeConst (p : ℕ) : ℝ :=
  Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2 + 1)

/-- Unfolding lemma for `unitBallVolumeConst`. -/
lemma unitBallVolumeConst_def (p : ℕ) :
    unitBallVolumeConst p = Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2 + 1) := rfl

/-- Positivity of `unitBallVolumeConst p` for every dimension $p \in \mathbb{N}$. -/
theorem unitBallVolumeConst_pos (p : ℕ) : 0 < unitBallVolumeConst p := by
  rw [unitBallVolumeConst_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- Exact real Lebesgue volume of a closed Euclidean ball of radius $h \ge 0$ in $\mathbb{R}^p$
($p \ge 1$): $\mathrm{vol}(\overline{B}(\bm\gamma, h)) = c h^p$. -/
theorem volume_closedBall_toReal_eq {p : ℕ} [NeZero p]
    (γ : EuclideanSpace ℝ (Fin p)) {h : ℝ} (hh : 0 ≤ h) :
    (volume (Metric.closedBall γ h)).toReal = unitBallVolumeConst p * h ^ p := by
  have hnonempty : Nonempty (Fin p) := ⟨0⟩
  rw [EuclideanSpace.volume_closedBall (Fin p) γ h, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal, mul_comm, unitBallVolumeConst_def]
  · congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf
  · exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) p)
      (Real.Gamma_pos_of_pos (by positivity)).le

/-- Lower bound on the probability mass $\mathbb{P}(\|\bm\gamma - \tilde{\bm\gamma}\| \le h)$
when the marginal covariate distribution $\mu_0.\mathrm{fst}$ has density $f$ bounded below by
$\underline{f} > 0$ almost everywhere on $\overline{B}(\bm\gamma, h)$. -/
theorem measureReal_closedBall_ge_of_density_lower {p q : ℕ} [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure μ₀]
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    (γ : EuclideanSpace ℝ (Fin p)) {h : ℝ} (hh : 0 ≤ h)
    (hf_ball : ∀ᵐ θ ∂volume.restrict (Metric.closedBall γ h), f θ ≠ 0) :
    unitBallVolumeConst p * fLower * h ^ p ≤ μ₀.fst.real (Metric.closedBall γ h) := by
  have hle_enn : ENNReal.ofReal fLower * volume (Metric.closedBall γ h) ≤
      μ₀.fst (Metric.closedBall γ h) := by
    rw [hf_dens, withDensity_apply _ measurableSet_closedBall]
    calc ENNReal.ofReal fLower * volume (Metric.closedBall γ h)
        = ∫⁻ _ in Metric.closedBall γ h, ENNReal.ofReal fLower ∂volume := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ θ in Metric.closedBall γ h, ENNReal.ofReal (f θ) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hf_ball] with θ hθ
          exact ENNReal.ofReal_le_ofReal (hf_lower θ hθ)
  have hfin_lhs : ENNReal.ofReal fLower * volume (Metric.closedBall γ h) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hfin_rhs : μ₀.fst (Metric.closedBall γ h) ≠ ⊤ := measure_ne_top _ _
  have hle_real := (ENNReal.toReal_le_toReal hfin_lhs hfin_rhs).mpr hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfLower_pos.le,
    volume_closedBall_toReal_eq γ hh] at hle_real
  rw [measureReal_def]
  linarith

/-- Covering net bound in $\mathbb{R}^d$: any nonempty bounded feasible set $\mathcal{X}$ with
diameter $D = \mathrm{diam}(\mathcal{X})$ admits for every $0 < \tau \le D$ an internal
$\tau$-cover $\mathcal{X}_\tau \subseteq \mathcal{X}$ of cardinality at most $3^d (D/\tau)^d$. -/
theorem exists_finset_isCover_diam {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ Metric.diam 𝒳) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ 𝒳 ∧
      Metric.IsCover τ.toNNReal 𝒳 N ∧
      (N.card : ℝ) ≤ (3 : ℝ) ^ d * (Metric.diam 𝒳 / τ) ^ d := by
  obtain ⟨x₀, hx₀⟩ := h𝒳_ne
  let D := Metric.diam 𝒳
  let r : ℝ≥0 := ⟨D, Metric.diam_nonneg⟩
  let ε : ℝ≥0 := ⟨τ, hτ_pos.le⟩
  have hε : ε ≠ 0 := fun h ↦ hτ_pos.ne' (congrArg Subtype.val h)
  have hsub : 𝒳 ⊆ Metric.closedBall x₀ (r : ℝ) := fun x hx ↦ by
    rw [Metric.mem_closedBall]
    exact Metric.dist_le_diam_of_mem h𝒳_bdd hx hx₀
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hε hsub
  have hε_eq : τ.toNNReal = ε := Real.toNNReal_of_nonneg hτ_pos.le
  refine ⟨N, hN_sub, hε_eq ▸ hN_cov, ?_⟩
  rw [finrank_euclideanSpace_fin] at hN_card
  have hratio : 1 ≤ D / τ := (one_le_div hτ_pos).mpr hτ_le
  have hbase : 1 + 2 * (r : ℝ) / (ε : ℝ) ≤ 3 * (D / τ) := by
    change 1 + 2 * D / τ ≤ 3 * (D / τ)
    linarith [mul_div_assoc (2 : ℝ) D τ]
  have hpow : (1 + 2 * (r : ℝ) / (ε : ℝ)) ^ d ≤ (3 * (D / τ)) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  exact hN_card.trans (hpow.trans_eq (mul_pow 3 (D / τ) d))

end BallVolumeAndCovering

section ElementaryInequalities

/-- Elementary exponential bound $1 - \exp(-2\epsilon^2) \ge \epsilon^2 / 2$ for
$\epsilon \in [0, 1]$, via convexity of $\exp$ on $[-2, 0]$. -/
theorem one_sub_exp_neg_two_mul_sq_ge {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ε ^ 2 / 2 ≤ 1 - Real.exp (-2 * ε ^ 2) := by
  have hx₀ : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hx₁ : ε ^ 2 ≤ 1 := by nlinarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
    (sub_nonneg.mpr hx₁) hx₀ (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hexp2_ge : (5 : ℝ) ≤ Real.exp 2 := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hexp_neg2_le : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2_ge
  have hlin : Real.exp (-2 * ε ^ 2) ≤ 1 - (4 / 5) * ε ^ 2 := by
    have hmul : ε ^ 2 * Real.exp (-2 : ℝ) ≤ ε ^ 2 * (1 / 5) :=
      mul_le_mul_of_nonneg_left hexp_neg2_le hx₀
    have heq : ε ^ 2 * (-2 : ℝ) = -2 * ε ^ 2 := by ring
    rw [heq] at hconv
    linarith
  linarith

/-- Binomial-to-exponential tail bound: for $p_h \in [0, 1]$, $\epsilon \in \mathbb{R}$, and
$n \in \mathbb{N}$,
$2(1 - p_h + p_h e^{-2\epsilon^2})^n - (1 - p_h)^n \le 2 \exp(-n p_h (1 - e^{-2\epsilon^2}))$. -/
theorem two_mul_pow_sub_le_two_exp (n : ℕ) {p_h ε : ℝ} (hp₀ : 0 ≤ p_h) (hp₁ : p_h ≤ 1) :
    2 * (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n - (1 - p_h) ^ n ≤
      2 * Real.exp (-(n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2))) := by
  have h1mp_nn : 0 ≤ 1 - p_h := sub_nonneg.mpr hp₁
  have hbase_nn : 0 ≤ 1 - p_h + p_h * Real.exp (-2 * ε ^ 2) :=
    add_nonneg h1mp_nn (mul_nonneg hp₀ (Real.exp_pos _).le)
  have hexp_step : 1 - p_h + p_h * Real.exp (-2 * ε ^ 2) ≤
      Real.exp (-p_h * (1 - Real.exp (-2 * ε ^ 2))) := by
    have h := Real.add_one_le_exp (-p_h * (1 - Real.exp (-2 * ε ^ 2)))
    linarith
  have hpow : (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n ≤
      Real.exp (-(n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2))) := by
    calc (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n
        ≤ (Real.exp (-p_h * (1 - Real.exp (-2 * ε ^ 2)))) ^ n :=
          pow_le_pow_left₀ hbase_nn hexp_step n
      _ = Real.exp ((n : ℝ) * (-p_h * (1 - Real.exp (-2 * ε ^ 2)))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-(n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2))) := by
          congr 1; ring
  have hdrop : 0 ≤ (1 - p_h) ^ n := pow_nonneg h1mp_nn n
  linarith

end ElementaryInequalities

section BandwidthAndComplexityFormulas

/-- Optimal kernel bandwidth scaling
$h(n) = (2 L_\gamma^2 n c \underline{f} / (p^2 \log(2 \cdot 3^d (D/\tau)^d / \delta)))^{-1/(p+2)}$
with explicit covering-number constant $3^d$ for $\mathbb{R}^d$. -/
noncomputable def optimalBandwidth (n d p : ℕ) (D τ δ Lγ fLower : ℝ) : ℝ :=
  ((2 * Lγ ^ 2 * (n : ℝ) * unitBallVolumeConst p * fLower) /
    ((p : ℝ) ^ 2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ))) ^ (-1 / ((p : ℝ) + 2))

/-- Unfolding lemma for `optimalBandwidth`. -/
lemma optimalBandwidth_def (n d p : ℕ) (D τ δ Lγ fLower : ℝ) :
    optimalBandwidth n d p D τ δ Lγ fLower =
      ((2 * Lγ ^ 2 * (n : ℝ) * unitBallVolumeConst p * fLower) /
        ((p : ℝ) ^ 2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ))) ^
          (-1 / ((p : ℝ) + 2)) := rfl

/-- Positivity of `optimalBandwidth` under the regime conditions $n \ge 1$, $p \ge 1$,
$0 < \tau \le D$, $0 < \delta < 1$, $L_\gamma > 0$, $\underline{f} > 0$. -/
theorem optimalBandwidth_pos {n d p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {D τ δ Lγ fLower : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ D)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hLγ : 0 < Lγ) (hfLower : 0 < fLower) :
    0 < optimalBandwidth n d p D τ δ Lγ fLower := by
  rw [optimalBandwidth_def]
  have hc := unitBallVolumeConst_pos p
  have hratio : 1 ≤ D / τ := (one_le_div hτ_pos).mpr hτ_le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hDt : (1 : ℝ) ≤ (D / τ) ^ d := one_le_pow₀ hratio
  have harg_gt : 1 < 2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ := by
    rw [lt_div_iff₀ hδ₀, one_mul]
    have hprod : 1 ≤ (3 : ℝ) ^ d * (D / τ) ^ d := by
      simpa using mul_le_mul h3d hDt zero_le_one (by positivity)
    linarith [hδ₁]
  have hlog_pos : 0 < Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ) := Real.log_pos harg_gt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  exact Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _

/-- Suboptimality error bound term under optimal bandwidth scaling with covering constant $3^d$. -/
noncomputable def optimalSuboptimalityError (n d p : ℕ) (D τ δ Lx Lγ fLower : ℝ) : ℝ :=
  2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
      (((p : ℝ) + 2) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
      ((2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)) /
        ((n : ℝ) * unitBallVolumeConst p * fLower)) ^ (1 / ((p : ℝ) + 2)) +
    4 * Lx * τ

/-- Unfolding lemma for `optimalSuboptimalityError`. -/
lemma optimalSuboptimalityError_def (n d p : ℕ) (D τ δ Lx Lγ fLower : ℝ) :
    optimalSuboptimalityError n d p D τ δ Lx Lγ fLower =
      2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
          (((p : ℝ) + 2) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
          ((2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)) /
            ((n : ℝ) * unitBallVolumeConst p * fLower)) ^ (1 / ((p : ℝ) + 2)) +
        4 * Lx * τ := rfl

/-- Sample complexity lower bound threshold guaranteeing $\epsilon$-suboptimality with probability
at least $1 - \delta$, using covering constant $3^d$. -/
noncomputable def sampleComplexityThreshold (d p : ℕ) (D δ Lx Lγ fLower ε : ℝ) : ℝ :=
  (2 ^ (2 * p + 3) * Lγ ^ p * ((p : ℝ) + 2) ^ (p + 2) *
      Real.log (2 * (3 : ℝ) ^ d * (8 * D * Lx / ε) ^ d / δ)) /
    ((p : ℝ) ^ p * ε ^ (p + 2) * unitBallVolumeConst p * fLower)

/-- Unfolding lemma for `sampleComplexityThreshold`. -/
lemma sampleComplexityThreshold_def (d p : ℕ) (D δ Lx Lγ fLower ε : ℝ) :
    sampleComplexityThreshold d p D δ Lx Lγ fLower ε =
      (2 ^ (2 * p + 3) * Lγ ^ p * ((p : ℝ) + 2) ^ (p + 2) *
          Real.log (2 * (3 : ℝ) ^ d * (8 * D * Lx / ε) ^ d / δ)) /
        ((p : ℝ) ^ p * ε ^ (p + 2) * unitBallVolumeConst p * fLower) := rfl

end BandwidthAndComplexityFormulas

end Papers.arxiv_2407_10764
