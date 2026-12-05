module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20934.OptimalDiffusion
public import TauCeti.Probability.Distributions.Hyperexponential.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Hyperexponential.Moments

/-!
# Two-Component Hyperexponential Optimal Diffusion Process (Section 5.3)

This module formalizes **Section 5.3** (Diffusion Processes with Non-Polynomial Variance Function:
two-component hyperexponential distribution) of Saber Jafarizadeh, *Optimal Diffusion Processes*
(`arXiv:2412.20934v1`, `Diffusion_Process_ArXiv_Format.tex`, lines 4357–4540), together with a
compiling counterexample to the printed sign error in the optimal variance function, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-component hyperexponential stationary density on $(0, \infty)$**:
   `hyperexpTwoSimplex`, `hyperexpTwoRates`, `hyperexpTwoDensity`,
   `hyperexpTwoDensity_eq_hyperexponentialPDFReal`, and `isStationaryDensityOn_hyperexpTwoDensity`.
2. **Moments, CDF, optimal variance function, and optimal convergence rate**:
   `firstMoment_hyperexpTwoDensity` ($m_1 = p_1/\eta_1 + p_2/\eta_2$),
   `stationaryVariance_hyperexpTwoDensity`
   ($m_2 - m_1^2 = p_1/\eta_1^2 + p_2/\eta_2^2 + p_1 p_2 (1/\eta_1 - 1/\eta_2)^2$),
   `cdfOn_hyperexpTwoDensity` ($\Pi(x) = 1 - p_1 e^{-\eta_1 x} - p_2 e^{-\eta_2 x}$),
   `optimalVarianceFn_hyperexpTwoDensity`, `optimalRate_hyperexpTwoDensity`, and
   `hyperexpTwoDiffusion_optimal`.
3. **Section 5.3 erratum counterexample**:
   `hyperexpTwo_printed_variance_counterexample`.

## Main declarations

* `Papers.arxiv_2412_20934.hyperexpTwoSimplex`,
  `Papers.arxiv_2412_20934.hyperexpTwoRates`,
  `Papers.arxiv_2412_20934.hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.hyperexpTwoDensity_eq_hyperexponentialPDFReal`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.firstMoment_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.cdfOn_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.optimalVarianceFn_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.optimalRate_hyperexpTwoDensity`,
  `Papers.arxiv_2412_20934.hyperexpTwoDiffusion_optimal`,
  `Papers.arxiv_2412_20934.hyperexpTwo_printed_variance_counterexample`.

## Source correspondence

Corresponds to `Diffusion_Process_ArXiv_Format.tex`
(`arXiv:2412.20934v1`), Section 5.3 (`\label{eq:Eq1079}`–`\label{eq:Eq1101}`, lines 4357–4540).

## Formalization Notes

* **Section 5.3 (`V^*(x)` formula, lines 4500–4509)**: the second component inside the parentheses
  of $\sigma^2(x)/2$ is printed with a minus sign
  $- p_2 e^{-\eta_2 x}(x + p_1(1/\eta_2 - 1/\eta_1))$ instead of
  $+ p_2 e^{-\eta_2 x}(x + p_1(1/\eta_2 - 1/\eta_1))$, making the printed variance function
  strictly negative (`hyperexpTwo_printed_variance_counterexample`).
-/

public section

noncomputable section

open Convexity Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_20934

section HyperexponentialDiffusion

/-- Two-point probability simplex weight vector `![p₁, p₂]` in
`Convexity.StdSimplex ℝ≥0 (Fin 2)`. -/
@[expose] def hyperexpTwoSimplex (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![Real.toNNReal p₁, Real.toNNReal p₂]
  nonneg := fun _ ↦ NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Fin.sum_univ_two, Finsupp.equivFunOnFinite_symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ext
    simp only [NNReal.coe_add, Real.coe_toNNReal _ hp₁, Real.coe_toNNReal _ hp₂, hp,
      NNReal.coe_one]

/-- Two-component rate vector `![η₁, η₂]` on `Fin 2`. -/
@[expose] def hyperexpTwoRates (η₁ η₂ : ℝ) : Fin 2 → ℝ :=
  ![η₁, η₂]

/-- Stationary probability density on `(0, ∞)` of the two-component hyperexponential distribution
(eq. 40): $\pi(x) = p_1 \eta_1 e^{-\eta_1 x} + p_2 \eta_2 e^{-\eta_2 x}$ for
$x > 0$ and $0$ otherwise. -/
@[expose] def hyperexpTwoDensity (p₁ p₂ η₁ η₂ x : ℝ) : ℝ :=
  if 0 < x then p₁ * η₁ * Real.exp (-η₁ * x) + p₂ * η₂ * Real.exp (-η₂ * x) else 0

/-- Definitional function equality for `hyperexpTwoDensity`. -/
lemma hyperexpTwoDensity_def (p₁ p₂ η₁ η₂ : ℝ) :
    hyperexpTwoDensity p₁ p₂ η₁ η₂ = fun x ↦
      if 0 < x then p₁ * η₁ * Real.exp (-η₁ * x) + p₂ * η₂ * Real.exp (-η₂ * x) else 0 := rfl

/-- Pointwise evaluation of `hyperexpTwoDensity`. -/
@[simp, grind =] lemma hyperexpTwoDensity_apply (p₁ p₂ η₁ η₂ x : ℝ) :
    hyperexpTwoDensity p₁ p₂ η₁ η₂ x =
      if 0 < x then p₁ * η₁ * Real.exp (-η₁ * x) + p₂ * η₂ * Real.exp (-η₂ * x) else 0 := rfl

/-- Identification of `hyperexpTwoDensity` with `TauCeti.Probability.hyperexponentialPDFReal` on
`Fin 2`. -/
theorem hyperexpTwoDensity_eq_hyperexponentialPDFReal
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (x : ℝ) :
    hyperexpTwoDensity p₁ p₂ η₁ η₂ x =
      TauCeti.Probability.hyperexponentialPDFReal
        (hyperexpTwoSimplex p₁ p₂ hp₁ hp₂ hp) (hyperexpTwoRates η₁ η₂) x := by
  have hr : ∀ i : Fin 2,
      0 < (hyperexpTwoSimplex p₁ p₂ hp₁ hp₂ hp).weights i → 0 < hyperexpTwoRates η₁ η₂ i := by
    intro i _
    fin_cases i <;> simp [hyperexpTwoRates, hη₁, hη₂]
  by_cases hx : 0 < x
  · simp only [hyperexpTwoDensity_apply, hx, ↓reduceIte]
    rw [TauCeti.Probability.hyperexponentialPDFReal_of_pos hr hx, Fin.sum_univ_two]
    simp [hyperexpTwoSimplex, hyperexpTwoRates, Real.coe_toNNReal _ hp₁,
      Real.coe_toNNReal _ hp₂, neg_mul]
  · simp only [hyperexpTwoDensity_apply, hx, ↓reduceIte]
    rw [TauCeti.Probability.hyperexponentialPDFReal_of_not_pos (fun h ↦ hx h.2)]

private lemma isStationaryDensityOn_and_measure_hyperexpTwo
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    IsStationaryDensityOn 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) ∧
      stationaryMeasure 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) =
        TauCeti.Probability.hyperexponentialMeasure
          (hyperexpTwoSimplex p₁ p₂ hp₁.le hp₂.le hp) (hyperexpTwoRates η₁ η₂) := by
  let w := hyperexpTwoSimplex p₁ p₂ hp₁.le hp₂.le hp
  let r := hyperexpTwoRates η₁ η₂
  have hr : ∀ i : Fin 2, 0 < w.weights i → 0 < r i := by
    intro i _; fin_cases i <;> simp [r, hyperexpTwoRates, hη₁, hη₂]
  have : IsProbabilityMeasure (TauCeti.Probability.hyperexponentialMeasure w r) :=
    TauCeti.Probability.isProbabilityMeasure_hyperexponentialMeasure hr
  have hμ : TauCeti.Probability.hyperexponentialMeasure w r =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hyperexpTwoDensity p₁ p₂ η₁ η₂ x)) := by
    rw [TauCeti.Probability.hyperexponentialMeasure_eq_withDensity]
    congr 1; funext x
    rw [TauCeti.Probability.hyperexponentialPDF_eq_ofReal,
      hyperexpTwoDensity_eq_hyperexponentialPDFReal hp₁.le hp₂.le hp hη₁ hη₂]
  have hcont : ContinuousOn (hyperexpTwoDensity p₁ p₂ η₁ η₂) (openInterval 0 ⊤) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, openInterval_coe_top]
    have hc : ContinuousOn
        (fun x : ℝ ↦ p₁ * η₁ * Real.exp (-η₁ * x) + p₂ * η₂ * Real.exp (-η₂ * x)) (Set.Ioi 0) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).continuousOn
    exact hc.congr fun x hx ↦ by
      rw [hyperexpTwoDensity_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hpos : ∀ x ∈ openInterval 0 ⊤, 0 < hyperexpTwoDensity p₁ p₂ η₁ η₂ x := by
    intro x hx
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, openInterval_coe_top, Set.mem_Ioi] at hx
    simp only [hyperexpTwoDensity_apply, hx, ↓reduceIte]
    positivity
  have hoff : ∀ x ∉ openInterval 0 ⊤, hyperexpTwoDensity p₁ p₂ η₁ η₂ x = 0 := by
    intro x hx
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, openInterval_coe_top, Set.mem_Ioi] at hx
    simp only [hyperexpTwoDensity_apply, hx, ↓reduceIte]
  have hmem : MemLp id 2 (TauCeti.Probability.hyperexponentialMeasure w r) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_pow_hyperexponentialMeasure w r 2
  exact isStationaryDensityOn_of_withDensity (EReal.coe_lt_top 0) hμ hcont hpos hoff hmem

/-- `hyperexpTwoDensity p₁ p₂ η₁ η₂` is a stationary probability density on `(0, ∞)` whenever
$p_1, p_2 > 0$, $p_1 + p_2 = 1$, and $\eta_1, \eta_2 > 0$. -/
theorem isStationaryDensityOn_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    IsStationaryDensityOn 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) :=
  (isStationaryDensityOn_and_measure_hyperexpTwo hp₁ hp₂ hp hη₁ hη₂).1

/-- First moment $m_1 = p_1/\eta_1 + p_2/\eta_2$ of `hyperexpTwoDensity` (eq. 41). -/
theorem firstMoment_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    firstMoment 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) = p₁ / η₁ + p₂ / η₂ := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_hyperexpTwo hp₁ hp₂ hp hη₁ hη₂
  have hr : ∀ i : Fin 2,
      0 < (hyperexpTwoSimplex p₁ p₂ hp₁.le hp₂.le hp).weights i → 0 < hyperexpTwoRates η₁ η₂ i := by
    intro i _; fin_cases i <;> simp [hyperexpTwoRates, hη₁, hη₂]
  rw [firstMoment_eq_integral hπ, hμ,
    TauCeti.Probability.integral_id_hyperexponentialMeasure hr, Fin.sum_univ_two]
  simp [hyperexpTwoSimplex, hyperexpTwoRates, Real.coe_toNNReal _ hp₁.le,
    Real.coe_toNNReal _ hp₂.le]

/-- Stationary variance
$m_2 - m_1^2 = p_1/\eta_1^2 + p_2/\eta_2^2 + p_1 p_2 (1/\eta_1 - 1/\eta_2)^2$
of `hyperexpTwoDensity` (eq. 42). -/
theorem stationaryVariance_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    stationaryVariance 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) =
      p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2 := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_hyperexpTwo hp₁ hp₂ hp hη₁ hη₂
  have hr : ∀ i : Fin 2,
      0 < (hyperexpTwoSimplex p₁ p₂ hp₁.le hp₂.le hp).weights i → 0 < hyperexpTwoRates η₁ η₂ i := by
    intro i _; fin_cases i <;> simp [hyperexpTwoRates, hη₁, hη₂]
  rw [stationaryVariance_eq_variance hπ, hμ,
    TauCeti.Probability.variance_id_hyperexponentialMeasure hr]
  simp only [Fin.sum_univ_two, hyperexpTwoSimplex, hyperexpTwoRates,
    Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.coe_toNNReal _ hp₁.le, Real.coe_toNNReal _ hp₂.le]
  have h1 : p₂ = 1 - p₁ := by linarith
  rw [h1]
  have hη1 : η₁ ≠ 0 := hη₁.ne'
  have hη2 : η₂ ≠ 0 := hη₂.ne'
  field_simp [hη1, hη2]
  ring

/-- Cumulative distribution function $\Pi(x) = 1 - p_1 e^{-\eta_1 x} - p_2 e^{-\eta_2 x}$ for
`x > 0` on `(0, ∞)` (eq. 43). -/
theorem cdfOn_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ x : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hx : 0 < x) :
    cdfOn 0 (hyperexpTwoDensity p₁ p₂ η₁ η₂) x =
      1 - p₁ * Real.exp (-η₁ * x) - p₂ * Real.exp (-η₂ * x) := by
  have hπ := isStationaryDensityOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂
  let F : ℝ → ℝ := fun y ↦ 1 - p₁ * Real.exp (-η₁ * y) - p₂ * Real.exp (-η₂ * y)
  have hderiv : ∀ y ∈ openInterval 0 ⊤, HasDerivAt F (hyperexpTwoDensity p₁ p₂ η₁ η₂ y) y := by
    intro y hy
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, openInterval_coe_top, Set.mem_Ioi] at hy
    simp only [hyperexpTwoDensity_apply, hy, ↓reduceIte]
    have hd1 : HasDerivAt (fun z : ℝ ↦ p₁ * Real.exp (-η₁ * z)) _ y :=
      (((hasDerivAt_id y).const_mul (-η₁)).exp).const_mul p₁
    have hd2 : HasDerivAt (fun z : ℝ ↦ p₂ * Real.exp (-η₂ * z)) _ y :=
      (((hasDerivAt_id y).const_mul (-η₂)).exp).const_mul p₂
    refine (((hasDerivAt_const y (1 : ℝ)).sub hd1).sub hd2).congr_deriv ?_
    simp only [id_eq]
    ring
  have hcontF : Continuous F := by
    dsimp [F]; fun_prop
  have hright : Tendsto F (rightFilter 0) (nhds 0) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, rightFilter_coe]
    have hF0 : F 0 = 0 := by
      dsimp [F]; simp; linarith
    conv_rhs => rw [← hF0]
    exact hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto F (leftFilter (x : EReal)) (nhds (F x)) := by
    rw [leftFilter_coe]
    exact hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint_sub : IntegrableOn (hyperexpTwoDensity p₁ p₂ η₁ η₂) (openInterval 0 (x : EReal)) :=
    hπ.integrable.integrableOn
  rw [cdfOn_apply, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    integral_openInterval_of_hasDerivAt_of_tendsto (EReal.coe_lt_coe hx)
      (fun y hy ↦ hderiv y ⟨hy.1, EReal.coe_lt_top y⟩) hint_sub hright hleft, sub_zero]

/-- Closed-form optimal variance function $\frac{1}{2}\sigma^*(x)^2$ on `(0, ∞)` for the
two-component hyperexponential stationary distribution (corrected eq. 44):
$$\frac{\sigma^*(x)^2}{2} = \frac{\widehat{\sigma}^2}{2(m_2 - m_1^2)\pi(x)}
\left(p_1 e^{-\eta_1 x}\left(x + p_2\left(\frac{1}{\eta_1} - \frac{1}{\eta_2}\right)\right) +
p_2 e^{-\eta_2 x}\left(x + p_1\left(\frac{1}{\eta_2} - \frac{1}{\eta_1}\right)\right)\right).$$ -/
theorem optimalVarianceFn_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ σ_hat_sq x : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hx : 0 < x) :
    optimalVarianceFn 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) σ_hat_sq x =
      (σ_hat_sq / (2 * (p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2) *
          hyperexpTwoDensity p₁ p₂ η₁ η₂ x)) *
        (p₁ * Real.exp (-η₁ * x) * (x + p₂ * (1 / η₁ - 1 / η₂)) +
          p₂ * Real.exp (-η₂ * x) * (x + p₁ * (1 / η₂ - 1 / η₁))) := by
  have hπ := isStationaryDensityOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂
  have hx_mem : x ∈ openInterval 0 ⊤ := by simp [hx]
  let G : ℝ → ℝ := fun y ↦
    y - (p₁ / η₁) * (1 - Real.exp (-η₁ * y)) - (p₂ / η₂) * (1 - Real.exp (-η₂ * y))
  have hderivG : ∀ y ∈ openInterval 0 (x : EReal),
      HasDerivAt G (cdfOn 0 (hyperexpTwoDensity p₁ p₂ η₁ η₂) y) y := by
    intro y hy
    have hy0 : 0 < y := EReal.coe_lt_coe_iff.mp hy.1
    rw [cdfOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂ hy0]
    have hd1 : HasDerivAt (fun z : ℝ ↦ (p₁ / η₁) * (1 - Real.exp (-η₁ * z))) _ y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).const_mul (-η₁)).exp)).const_mul _
    have hd2 : HasDerivAt (fun z : ℝ ↦ (p₂ / η₂) * (1 - Real.exp (-η₂ * z))) _ y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).const_mul (-η₂)).exp)).const_mul _
    refine (((hasDerivAt_id y).sub hd1).sub hd2).congr_deriv ?_
    simp only [id_eq]
    field_simp [hη₁.ne', hη₂.ne']
    ring
  have hcontG : Continuous G := by
    dsimp [G]; fun_prop
  have hrightG : Tendsto G (rightFilter 0) (nhds 0) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, rightFilter_coe]
    have hG0 : G 0 = 0 := by dsimp [G]; simp
    conv_rhs => rw [← hG0]
    exact hcontG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleftG : Tendsto G (leftFilter (x : EReal)) (nhds (G x)) := by
    rw [leftFilter_coe]
    exact hcontG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint_cdf :
      ∫ z in openInterval 0 (x : EReal), cdfOn 0 (hyperexpTwoDensity p₁ p₂ η₁ η₂) z = G x := by
    have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
    rw [h0] at hderivG hrightG ⊢
    rw [integral_openInterval_of_hasDerivAt_of_tendsto (EReal.coe_lt_coe hx)
      hderivG (integrableOn_cdfOn_left hπ hx_mem) hrightG hleftG, sub_zero]
  rw [optimalVarianceFn_eq_cdf_formula hπ hx_mem,
    firstMoment_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂,
    stationaryVariance_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂,
    cdfOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂ hx, hint_cdf]
  dsimp [G]
  have hcomb :
      (p₁ / η₁ + p₂ / η₂ - x) * (1 - p₁ * Real.exp (-η₁ * x) - p₂ * Real.exp (-η₂ * x)) +
        (x - p₁ / η₁ * (1 - Real.exp (-η₁ * x)) - p₂ / η₂ * (1 - Real.exp (-η₂ * x))) =
      p₁ * Real.exp (-η₁ * x) * (x + p₂ * (1 / η₁ - 1 / η₂)) +
        p₂ * Real.exp (-η₂ * x) * (x + p₁ * (1 / η₂ - 1 / η₁)) := by
    have h1 : p₂ = 1 - p₁ := by linarith
    rw [h1]
    ring
  rw [hcomb, ← mul_assoc]
  congr 1
  have hπx : hyperexpTwoDensity p₁ p₂ η₁ η₂ x ≠ 0 := (hπ.pos_on x hx_mem).ne'
  have hv : p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2 ≠ 0 := by positivity
  field_simp [hπx, hv]

/-- Closed-form optimal convergence rate $\lambda_1^*$ for the two-component hyperexponential
stationary distribution (eq. 45):
$\lambda_1^* = \frac{\widehat{\sigma}^2 / 2}
{p_1/\eta_1^2 + p_2/\eta_2^2 + p_1 p_2 (1/\eta_1 - 1/\eta_2)^2}$. -/
theorem optimalRate_hyperexpTwoDensity
    {p₁ p₂ η₁ η₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (σ_hat_sq : ℝ) :
    optimalRate 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) σ_hat_sq =
      (σ_hat_sq / 2) /
        (p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2) := by
  rw [optimalRate_def, stationaryVariance_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂]
  have hv : 0 < p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2 := by positivity
  field_simp [hv.ne']

/-- Global optimality of `(optimalDrift, optimalVolatility)` for the two-component
hyperexponential stationary distribution on `(0, ∞)` (`0 < σ_hat_sq`). -/
theorem hyperexpTwoDiffusion_optimal
    {p₁ p₂ η₁ η₂ σ_hat_sq : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hσ : 0 < σ_hat_sq) :
    let π := hyperexpTwoDensity p₁ p₂ η₁ η₂
    IsReversibleDiffusionOn 0 ⊤ (optimalDrift 0 ⊤ π σ_hat_sq) (optimalVolatility 0 ⊤ π σ_hat_sq) π ∧
      averageVariance 0 ⊤ (optimalVolatility 0 ⊤ π σ_hat_sq) π = σ_hat_sq / 2 ∧
      spectralGap 0 ⊤ (optimalVolatility 0 ⊤ π σ_hat_sq) π =
        (σ_hat_sq / 2) /
          (p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2) := by
  intro π
  have hπ := isStationaryDensityOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂
  obtain ⟨hrev, _, havg, _, _, _, hgap, _⟩ := optimal_diffusion_theorem hπ hσ
  exact ⟨hrev, havg, hgap.trans (optimalRate_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂ σ_hat_sq)⟩

/-- Counterexample (Section 5.3, eq. 44): at `p₁ = 1/2, p₂ = 1/2, η₁ = 4, η₂ = 1, σ_hat_sq = 2,
x = 1/8`, the printed formula with a minus sign `- p₂ * exp(-η₂ x) * (x + p₁ * (1/η₂ - 1/η₁))` is
strictly negative, whereas the true optimal variance function `optimalVarianceFn` is strictly
positive. -/
theorem hyperexpTwo_printed_variance_counterexample :
    let p₁ : ℝ := 1 / 2
    let p₂ : ℝ := 1 / 2
    let η₁ : ℝ := 4
    let η₂ : ℝ := 1
    let σ_hat_sq : ℝ := 2
    let x : ℝ := 1 / 8
    let printedVar : ℝ :=
      (σ_hat_sq / (2 * (p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2) *
          hyperexpTwoDensity p₁ p₂ η₁ η₂ x)) *
        (p₁ * Real.exp (-η₁ * x) * (x + p₂ * (1 / η₁ - 1 / η₂)) -
          p₂ * Real.exp (-η₂ * x) * (x + p₁ * (1 / η₂ - 1 / η₁)))
    printedVar < 0 ∧
      0 < optimalVarianceFn 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) σ_hat_sq x := by
  intro p₁ p₂ η₁ η₂ σ_hat_sq x printedVar
  have hp₁ : 0 < p₁ := by norm_num
  have hp₂ : 0 < p₂ := by norm_num
  have hp : p₁ + p₂ = 1 := by norm_num
  have hη₁ : 0 < η₁ := by norm_num
  have hη₂ : 0 < η₂ := by norm_num
  have hx : 0 < x := by norm_num
  have hπ := isStationaryDensityOn_hyperexpTwoDensity hp₁ hp₂ hp hη₁ hη₂
  have hpos_true : 0 < optimalVarianceFn 0 ⊤ (hyperexpTwoDensity p₁ p₂ η₁ η₂) σ_hat_sq x :=
    optimalVarianceFn_pos hπ (by norm_num) (by simp [hx])
  have hπ_pos : 0 < hyperexpTwoDensity p₁ p₂ η₁ η₂ x := hπ.pos_on x (by simp [hx])
  have hpref_pos :
      0 < σ_hat_sq / (2 * (p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2) *
        hyperexpTwoDensity p₁ p₂ η₁ η₂ x) := by
    have hv : 0 < p₁ / η₁ ^ 2 + p₂ / η₂ ^ 2 + p₁ * p₂ * (1 / η₁ - 1 / η₂) ^ 2 := by norm_num
    have hσ : 0 < σ_hat_sq := by norm_num
    positivity
  have hbracket_neg :
      p₁ * Real.exp (-η₁ * x) * (x + p₂ * (1 / η₁ - 1 / η₂)) -
        p₂ * Real.exp (-η₂ * x) * (x + p₁ * (1 / η₂ - 1 / η₁)) < 0 := by
    dsimp [p₁, p₂, η₁, η₂, x]
    norm_num
    linarith [Real.exp_pos (-(1 / 2 : ℝ)), Real.exp_pos (-(1 / 8 : ℝ))]
  exact ⟨mul_neg_of_pos_of_neg hpref_pos hbracket_neg, hpos_true⟩

end HyperexponentialDiffusion

end Papers.arxiv_2412_20934
