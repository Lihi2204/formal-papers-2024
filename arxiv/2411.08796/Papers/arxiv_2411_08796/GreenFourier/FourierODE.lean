module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.GreenFourier.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Green Kernel Fourier Transform ODE and Explicit Quadrature Formula

First-order frequency ODE (`\eqref{eq:ecuacion}`), homogeneous integrating factor `H(z)`, explicit
quadrature representation (`\eqref{eq:Ggorro}`), and zero-frequency limit for the Lévy-driven
Ornstein–Uhlenbeck process with positive exponential jumps (`lines 850–906` of
`arXiv:2411.08796v1`).

## Main declarations

* `Papers.«arxiv-2411.08796».hasDerivAt_levyOUGreenFourier`,
  `Papers.«arxiv-2411.08796».deriv_levyOUGreenFourier`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_ode`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_one_ode`.
* `Papers.«arxiv-2411.08796».levyOUHomogeneousFactor`,
  `Papers.«arxiv-2411.08796».levyOUHomogeneousFactor_def`,
  `Papers.«arxiv-2411.08796».levyOUHomogeneousFactor_apply`,
  `Papers.«arxiv-2411.08796».levyOUHomogeneousFactor_ode`,
  `Papers.«arxiv-2411.08796».intervalIntegrable_levyOUGreenIntegrand`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_eq_homogeneous_integral`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_eq_explicit_integral`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_one_eq_explicit_integral`,
  `Papers.«arxiv-2411.08796».tendsto_levyOUGreenFourier_zero`,
  `Papers.«arxiv-2411.08796».tendsto_explicit_levyOUGreenFourier_zero`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`,
  `\label{section:application}`):
  * `\label{eq:ecuacion}` (`lines 850–863`): `hasDerivAt_levyOUGreenFourier`,
    `deriv_levyOUGreenFourier`, `levyOUGreenFourier_ode`, `levyOUGreenFourier_one_ode`.
  * `\label{eq:Ggorro}` and zero-frequency limit (`lines 871–906`): `levyOUHomogeneousFactor`,
    `levyOUHomogeneousFactor_ode`, `intervalIntegrable_levyOUGreenIntegrand`,
    `levyOUGreenFourier_eq_homogeneous_integral`, `levyOUGreenFourier_eq_explicit_integral`,
    `levyOUGreenFourier_one_eq_explicit_integral`, `tendsto_levyOUGreenFourier_zero`,
    `tendsto_explicit_levyOUGreenFourier_zero`.

## Formalization notes

* Section 4, lines 851–905 (`\eqref{eq:ecuacion}` and `\eqref{eq:Ggorro}`, `arXiv:2411.08796v1`):
  continuing the specialization from lines 831–843, the diffusion terms are written with unit
  volatility $\sigma = 1$ ($\frac{z^2}{2}$ in `\eqref{eq:ecuacion}` and
  $e^{\mp \frac{z^2}{4\gamma}}$ in $H(z)$ and `\eqref{eq:Ggorro}`), specializing the general
  volatility parameter $\sigma$ of line 754. Both the general-$\sigma$ formulas
  (`levyOUGreenFourier_ode`, `levyOUGreenFourier_eq_explicit_integral`) and their $\sigma = 1$
  specializations (`levyOUGreenFourier_one_ode`, `levyOUGreenFourier_one_eq_explicit_integral`)
  are formalized here.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

private lemma norm_exp_I_mul_real_eq_one (z y : ℝ) :
    ‖Complex.exp (Complex.I * (z : ℂ) * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (z : ℂ) * (y : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

private lemma integral_exp_neg_mul_Ioi_zero {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) = 1 / α := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]; simp [one_div]

/-! ### Frequency derivative and first-order ODE for the Green Fourier transform -/

section GreenFourierODE

private lemma hasDerivAt_levyOUCharFun {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (γ σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (levyOUCharFun γ σ lam β x t) (deriv (levyOUCharFun γ σ lam β x t) z) z := by
  let P := levyOUNoiseMeasure lam β
  let X : LevyOUNoiseSpace → ℝ := fun ω ↦ levyOUProcess γ σ lam β x t ω
  have hX_int : Integrable X P := integrable_levyOUProcess_and_parts hlam hβ ht
  have haes (u : ℝ) :
      AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ))) P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.comp_aemeasurable
      hX_int.aemeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun (u : ℝ) ω ↦ Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)))
    (F' := fun (u : ℝ) ω ↦ Complex.I * (X ω : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)))
    (x₀ := z) (bound := fun ω ↦ |X ω|) (s := univ) univ_mem (.of_forall haes)
    (Integrable.of_bound (haes z) 1 (ae_of_all _ fun ω ↦ (norm_exp_I_mul_real_eq_one z _).le))
    (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable.comp_aemeasurable
      hX_int.aemeasurable).mul (haes z))
    (ae_of_all _ fun ω (u : ℝ) _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_exp_I_mul_real_eq_one u _, mul_one])
    hX_int.abs
    (ae_of_all _ fun ω (u : ℝ) _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ Complex.I * (v : ℂ) * (X ω : ℂ))
          (Complex.I * (X ω : ℂ)) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (X ω : ℂ))
      exact hlin.cexp.congr_deriv (by ring))).2
  rw [funext (levyOUCharFun_def γ σ lam β x t)]; exact hd.differentiableAt.hasDerivAt

private lemma norm_deriv_levyOUCharFun_le {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam)
    (hβ : 0 < β) (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ‖deriv (levyOUCharFun γ σ lam β x t) z‖ ≤
      |x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β := by
  rw [deriv_levyOUCharFun hγ hlam hβ σ x ht z]
  refine (norm_integral_le_integral_norm _).trans ?_
  have heq : (∫ ω, ‖Complex.I * (levyOUProcess γ σ lam β x t ω : ℂ) *
      Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ))‖
      ∂(levyOUNoiseMeasure lam β)) =
      ∫ ω, |levyOUProcess γ σ lam β x t ω| ∂(levyOUNoiseMeasure lam β) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_exp_I_mul_real_eq_one z _, mul_one])
  rw [heq]; exact integral_abs_levyOUProcess_le hγ hlam hβ σ x ht

private lemma aestronglyMeasurable_deriv_levyOUCharFun_Ioi {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x z : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ deriv (levyOUCharFun γ σ lam β x t) z)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun q : LevyOUNoiseSpace × ℝ ↦
      Complex.I * (levyOUProcess γ σ lam β x (max q.2 0) q.1 : ℂ) *
        Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x (max q.2 0) q.1 : ℂ))) :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_levyOUProcess_uncurry γ σ lam β x))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_levyOUProcess_uncurry γ σ lam β x))))
  refine (hm.stronglyMeasurable.integral_prod_left'
    (μ := levyOUNoiseMeasure lam β)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [deriv_levyOUCharFun hγ hlam hβ σ x ht.le z]; simp [max_eq_left ht.le]

private lemma integrableOn_exp_neg_mul_deriv_bound_Ioi {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) *
        (|x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β))
      (Ioi (0 : ℝ)) volume := by
  have h1 := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hα hγ)) 0).const_mul |x|
  have h2 := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul
    (|σ| / Real.sqrt (Real.pi * γ))
  have h3 : IntegrableOn (fun t : ℝ ↦ (lam / β) * (t * Real.exp (-α * t)))
      (Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hα)) 0).const_mul
      ((lam / β) * (2 / α))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg
      (mul_nonneg (div_nonneg hlam hβ.le) (mul_nonneg ht.le (Real.exp_nonneg _)))]
    have ht_exp : t * Real.exp (-α * t) ≤ (2 / α) * Real.exp (-(α / 2) * t) := by
      have hle : α / 2 * t ≤ Real.exp (α / 2 * t) := by linarith [Real.add_one_le_exp (α / 2 * t)]
      calc t * Real.exp (-α * t) = (2 / α) * (α / 2 * t) * Real.exp (-α * t) := by field_simp
        _ ≤ (2 / α) * Real.exp (α / 2 * t) * Real.exp (-α * t) := by gcongr
        _ = (2 / α) * Real.exp (-(α / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (mul_le_mul_of_nonneg_left ht_exp (div_nonneg hlam hβ.le)).trans_eq (by ring)
  refine ((h1.add h2).add h3).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [Pi.add_apply]
    rw [show -(α + γ) * t = -α * t + -γ * t by ring, Real.exp_add]; ring)

private lemma integrableOn_exp_neg_mul_deriv_levyOUCharFun {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-α * t) : ℂ) * deriv (levyOUCharFun γ σ lam β x t) z)
      (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_mul_deriv_bound_Ioi hα hγ hlam hβ σ x).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t))).aestronglyMeasurable).mul
      (aestronglyMeasurable_deriv_levyOUCharFun_Ioi hγ hlam hβ σ x z)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_deriv_levyOUCharFun_le hγ hlam hβ σ x ht.le z) (Real.exp_nonneg _)

/-- Differentiation under the `(0, ∞)` Laplace integral for `levyOUGreenFourier`: when
`0 < α`, `0 < γ`, `0 ≤ lam`, and `0 < β`, `levyOUGreenFourier α γ σ lam β x` has derivative
`∫ t in Ioi 0, e^{-α t} ∂_z h(x, t, z)` at every frequency `z : ℝ`. -/
theorem hasDerivAt_levyOUGreenFourier {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x z : ℝ) :
    HasDerivAt (levyOUGreenFourier α γ σ lam β x)
      (∫ t in Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * deriv (levyOUCharFun γ σ lam β x t) z) z := by
  rw [levyOUGreenFourier_def]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (u : ℝ) (t : ℝ) ↦ (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t u)
    (F' := fun (u : ℝ) (t : ℝ) ↦ (Real.exp (-α * t) : ℂ) * deriv (levyOUCharFun γ σ lam β x t) u)
    (x₀ := z)
    (bound := fun t : ℝ ↦ Real.exp (-α * t) *
      (|x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β))
    (s := univ) univ_mem
    (.of_forall fun u ↦
      (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x u).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z)
    (integrableOn_exp_neg_mul_deriv_levyOUCharFun hα hγ hlam hβ σ x z).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (norm_deriv_levyOUCharFun_le hγ hlam hβ σ x ht.le u) (Real.exp_nonneg _))
    (integrableOn_exp_neg_mul_deriv_bound_Ioi hα hγ hlam hβ σ x)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u _
        exact (hasDerivAt_levyOUCharFun hlam hβ γ σ x ht.le u).const_mul _)).2

/-- Frequency derivative formula `∂_z Ĝ_α(x, z) = ∫_{0}^{∞} e^{-α t} ∂_z h(x, t, z) dt` for
`0 < α`, `0 < γ`, `0 ≤ lam`, `0 < β`, and all `σ x z : ℝ`. -/
theorem deriv_levyOUGreenFourier {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x z : ℝ) :
    deriv (levyOUGreenFourier α γ σ lam β x) z =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * deriv (levyOUCharFun γ σ lam β x t) z :=
  (hasDerivAt_levyOUGreenFourier hα hγ hlam hβ σ x z).deriv

/-- First-order linear frequency ODE for `levyOUGreenFourier` with general volatility `σ`: for
`0 < α`, `0 < γ`, `0 ≤ lam`, `0 < β`, and all `σ x z : ℝ`,
`(α + σ^2 z^2 / 2 - λ i z / (β - i z)) Ĝ_α(x, z) + γ z ∂_z Ĝ_α(x, z) = e^{i z x}`. -/
theorem levyOUGreenFourier_ode {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x z : ℝ) :
    ((α : ℂ) + (σ : ℂ) ^ 2 * (z : ℂ) ^ 2 / 2 -
        (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
      levyOUGreenFourier α γ σ lam β x z +
      (γ : ℂ) * (z : ℂ) * deriv (levyOUGreenFourier α γ σ lam β x) z =
      Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let c₀ : ℂ := -((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
    (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))
  let g : ℝ → ℂ := fun s ↦ -(γ : ℂ) * (z : ℂ) * deriv (levyOUCharFun γ σ lam β x s) z +
    c₀ * levyOUCharFun γ σ lam β x s z
  have hg_exp_int : Integrable (fun s : ℝ ↦ (Real.exp (-α * s) : ℂ) * g s) μ :=
    (((integrableOn_exp_neg_mul_deriv_levyOUCharFun hα hγ hlam hβ σ x z).const_mul
      (-(γ : ℂ) * (z : ℂ))).add
      ((integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z).const_mul c₀)).congr
      (ae_of_all _ fun s ↦ by dsimp only [Pi.add_apply, g]; ring)
  have hg_aesm : AEStronglyMeasurable g μ := by
    have heq : g = fun s : ℝ ↦ (Real.exp (α * s) : ℂ) * ((Real.exp (-α * s) : ℂ) * g s) := by
      ext s; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show α * s + -α * s = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [heq]
    exact ((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s))).aestronglyMeasurable).mul
      hg_exp_int.aestronglyMeasurable
  let K : ℝ → ℝ → ℂ := fun t s ↦ if s ≤ t then (Real.exp (-α * t) : ℂ) * g s else 0
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ (Real.exp (-α * p.1) : ℂ) * g p.2) := by
      ext ⟨t, s⟩; by_cases hst : s ≤ t <;> simp [K, hst]
    rw [heq]
    exact (((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t))).aestronglyMeasurable.comp_fst).mul
      hg_aesm.comp_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hK_slice_t : ∀ s : ℝ, 0 < s →
      Integrable (fun t : ℝ ↦ K t s) μ ∧
        (∫ t, ‖K t s‖ ∂μ) = (Real.exp (-α * s) / α) * ‖g s‖ ∧
        (∫ t, K t s ∂μ) = ((Real.exp (-α * s) / α : ℝ) : ℂ) * g s := fun s hs ↦ by
    have hind : (fun t : ℝ ↦ K t s) =
        (Ici s).indicator (fun t ↦ (Real.exp (-α * t) : ℂ) * g s) := by
      ext t; by_cases hst : s ≤ t <;> simp [K, hst]
    have hres : μ.restrict (Ici s) = volume.restrict (Ioi s) := by
      dsimp only [μ]; rw [Measure.restrict_restrict measurableSet_Ici,
        inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr hs)]
      exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    have hexp_val : ∫ t in Ioi s, Real.exp (-α * t) = Real.exp (-α * s) / α := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) s]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hind, integrable_indicator_iff measurableSet_Ici, IntegrableOn, hres]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) s).ofReal.mul_const (g s)
    · have hn_ind : (fun t : ℝ ↦ ‖K t s‖) =
          (Ici s).indicator (fun t ↦ Real.exp (-α * t) * ‖g s‖) := by
        ext t; by_cases hst : s ≤ t
        · rw [indicator_of_mem (mem_Ici.mpr hst)]
          simp only [K, ite_eq_left_iff.mpr fun h ↦ absurd hst h, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
        · simp [K, hst]
      rw [hn_ind, integral_indicator measurableSet_Ici, hres, integral_mul_const, hexp_val]
    · rw [hind, integral_indicator measurableSet_Ici, hres, integral_mul_const,
        integral_complex_ofReal, hexp_val]
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff' hK_aesm]
    refine ⟨?_, (hg_exp_int.norm.const_mul (1 / α)).congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact (hK_slice_t s hs).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      dsimp only [Function.uncurry]
      rw [(hK_slice_t s hs).2.1, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]; ring
  have hlhs_eq : (∫ t, ∫ s, K t s ∂μ ∂μ) =
      levyOUGreenFourier α γ σ lam β x z -
        (1 / (α : ℂ)) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by
    have hslice_s : ∀ t ∈ Ioi (0 : ℝ), (∫ s, K t s ∂μ) =
        (Real.exp (-α * t) : ℂ) *
          (levyOUCharFun γ σ lam β x t z - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))) := by
      intro t (ht : 0 < t)
      have hind : (fun s : ℝ ↦ K t s) =
          (Iic t).indicator (fun s ↦ (Real.exp (-α * t) : ℂ) * g s) := by
        ext s; by_cases hst : s ≤ t <;> simp [K, hst]
      have hres : μ.restrict (Iic t) = volume.restrict (Ioc (0 : ℝ) t) := by
        dsimp only [μ]; rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      rw [hind, integral_indicator measurableSet_Iic, hres, integral_const_mul,
        ← intervalIntegral.integral_of_le ht.le]
      congr 1; exact (levyOUCharFun_sub_exp_eq_integral hγ hlam hβ σ x ht.le z).symm
    rw [setIntegral_congr_fun measurableSet_Ioi hslice_s]
    have hsub_eq : (fun t : ℝ ↦ (Real.exp (-α * t) : ℂ) *
        (levyOUCharFun γ σ lam β x t z - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)))) =
        fun t ↦ (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z -
          (Real.exp (-α * t) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by
      ext t; ring
    have hi2 : IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-α * t) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).ofReal.mul_const _
    rw [hsub_eq, integral_sub (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z) hi2,
      ← levyOUGreenFourier_apply, integral_mul_const, integral_complex_ofReal,
      integral_exp_neg_mul_Ioi_zero hα]
    push_cast; ring
  have hrhs_eq : (∫ s, ∫ t, K t s ∂μ ∂μ) =
      (1 / (α : ℂ)) * (-(γ : ℂ) * (z : ℂ) * deriv (levyOUGreenFourier α γ σ lam β x) z +
        c₀ * levyOUGreenFourier α γ σ lam β x z) := by
    have hcongr : (∫ s, ∫ t, K t s ∂μ ∂μ) =
        ∫ s, (1 / (α : ℂ)) * ((Real.exp (-α * s) : ℂ) * g s) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [(hK_slice_t s hs).2.2]; push_cast; ring
    rw [hcongr, integral_const_mul]; congr 1
    have hsplit : (fun s : ℝ ↦ (Real.exp (-α * s) : ℂ) * g s) =
        fun s ↦ (-(γ : ℂ) * (z : ℂ)) *
            ((Real.exp (-α * s) : ℂ) * deriv (levyOUCharFun γ σ lam β x s) z) +
          c₀ * ((Real.exp (-α * s) : ℂ) * levyOUCharFun γ σ lam β x s z) := by
      ext s; dsimp only [g]; ring
    rw [hsplit, integral_add
      ((integrableOn_exp_neg_mul_deriv_levyOUCharFun hα hγ hlam hβ σ x z).const_mul _)
      ((integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z).const_mul _),
      integral_const_mul, integral_const_mul,
      ← deriv_levyOUGreenFourier hα hγ hlam hβ σ x z, ← levyOUGreenFourier_apply]
  have hmain := hlhs_eq.symm.trans ((integral_integral_swap hK_int).trans hrhs_eq)
  have hα_inv : (α : ℂ) * (1 / (α : ℂ)) = 1 :=
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hα.ne')
  have hmul : (α : ℂ) * levyOUGreenFourier α γ σ lam β x z -
      Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) =
      -(γ : ℂ) * (z : ℂ) * deriv (levyOUGreenFourier α γ σ lam β x) z +
        c₀ * levyOUGreenFourier α γ σ lam β x z := by
    linear_combination (α : ℂ) * hmain +
      (Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) -
        (γ : ℂ) * (z : ℂ) * deriv (levyOUGreenFourier α γ σ lam β x) z +
        c₀ * levyOUGreenFourier α γ σ lam β x z) * hα_inv
  dsimp only [c₀] at hmul
  linear_combination hmul

/-- Unit-volatility (`σ = 1`) specialization of `ProbabilityTheory.levyOUGreenFourier_ode`:
for `0 < α`, `0 < γ`, `0 ≤ lam`, `0 < β`, and all `x z : ℝ`,
`(α + z^2 / 2 - λ i z / (β - i z)) Ĝ_α(x, z) + γ z ∂_z Ĝ_α(x, z) = e^{i z x}`. -/
theorem levyOUGreenFourier_one_ode {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (x z : ℝ) :
    ((α : ℂ) + (z : ℂ) ^ 2 / 2 -
        (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
      levyOUGreenFourier α γ 1 lam β x z +
      (γ : ℂ) * (z : ℂ) * deriv (levyOUGreenFourier α γ 1 lam β x) z =
      Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by
  simpa using levyOUGreenFourier_ode hα hγ hlam hβ 1 x z

end GreenFourierODE

/-! ### Homogeneous factor, explicit quadrature formula, and zero-frequency limit -/

section HomogeneousAndExplicitFormula

/-- Homogeneous integrating factor
`H(z) = exp(-σ^2 z^2 / (4 γ)) |z|^{-α / γ} (β - i z)^{-λ / γ}` for the Green kernel Fourier
transform ODE. -/
noncomputable def levyOUHomogeneousFactor (α γ σ lam β z : ℝ) : ℂ :=
  Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
    ((|z| ^ (-α / γ) : ℝ) : ℂ) *
    ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)

/-- Definitional unfolding of `ProbabilityTheory.levyOUHomogeneousFactor`. -/
theorem levyOUHomogeneousFactor_def (α γ σ lam β : ℝ) :
    levyOUHomogeneousFactor α γ σ lam β = fun z ↦
      Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
        ((|z| ^ (-α / γ) : ℝ) : ℂ) *
        ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.levyOUHomogeneousFactor`. -/
@[simp, grind =]
theorem levyOUHomogeneousFactor_apply (α γ σ lam β z : ℝ) :
    levyOUHomogeneousFactor α γ σ lam β z =
      Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
        ((|z| ^ (-α / γ) : ℝ) : ℂ) *
        ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ) := rfl

private lemma hasDerivAt_abs_rpow_of_ne_zero (p : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ p) ((p / z) * |z| ^ p) z := by
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hneg_pos : 0 < -z := neg_pos.mpr hz_neg
    have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) ((p * (-z) ^ (p - 1)) * (-1)) z :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hneg_pos.ne')).comp z (hasDerivAt_id z).neg
    have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 z] fun u ↦ (-u) ^ p := by
      filter_upwards [Iio_mem_nhds hz_neg] with u (hu : u < 0); rw [abs_of_neg hu]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_sub_one hneg_pos.ne' p, abs_of_neg hz_neg]; field_simp [hz]
  · have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * z ^ (p - 1)) z :=
      Real.hasDerivAt_rpow_const (p := p) (Or.inl hz_pos.ne')
    have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 z] fun u ↦ u ^ p := by
      filter_upwards [Ioi_mem_nhds hz_pos] with u (hu : 0 < u); rw [abs_of_pos hu]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_sub_one hz_pos.ne' p, abs_of_pos hz_pos]; field_simp [hz]

private lemma sub_I_mul_mem_slitPlane {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    (β : ℂ) - Complex.I * (u : ℂ) ∈ Complex.slitPlane :=
  Or.inl (by simpa using hβ)

private lemma sub_I_mul_ne_zero {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    (β : ℂ) - Complex.I * (u : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_I_mul_mem_slitPlane hβ u)

private lemma continuous_sub_I_mul_cpow {β : ℝ} (hβ : 0 < β) (a : ℂ) :
    Continuous (fun u : ℝ ↦ ((β : ℂ) - Complex.I * (u : ℂ)) ^ a) := by
  have heq : (fun u : ℝ ↦ ((β : ℂ) - Complex.I * (u : ℂ)) ^ a) =
      fun u : ℝ ↦ Complex.exp (Complex.log ((β : ℂ) - Complex.I * (u : ℂ)) * a) := by
    ext u; rw [Complex.cpow_def_of_ne_zero (sub_I_mul_ne_zero hβ u)]
  rw [heq]
  exact Complex.continuous_exp.comp
    ((continuous_iff_continuousAt.mpr fun u ↦
      ContinuousAt.comp (g := Complex.log) (f := fun v : ℝ ↦ (β : ℂ) - Complex.I * (v : ℂ))
        (continuousAt_clog (sub_I_mul_mem_slitPlane hβ u))
        (Continuous.continuousAt (by fun_prop))).mul continuous_const)

/-- Homogeneous ODE satisfied by `levyOUHomogeneousFactor`: for `0 < γ`, `0 < β`, `z ≠ 0`, and all
`α σ lam : ℝ`,
`(α + σ^2 z^2 / 2 - λ i z / (β - i z)) H(z) + γ z H'(z) = 0`. -/
theorem levyOUHomogeneousFactor_ode (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (σ lam : ℝ) {β : ℝ}
    (hβ : 0 < β) {z : ℝ} (hz : z ≠ 0) :
    ((α : ℂ) + (σ : ℂ) ^ 2 * (z : ℂ) ^ 2 / 2 -
        (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
      levyOUHomogeneousFactor α γ σ lam β z +
      (γ : ℂ) * (z : ℂ) * deriv (levyOUHomogeneousFactor α γ σ lam β) z = 0 := by
  let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (-(((σ ^ 2 * u ^ 2 / (4 * γ)) : ℝ) : ℂ))
  let f₂ : ℝ → ℂ := fun u ↦ ((|u| ^ (-α / γ) : ℝ) : ℂ)
  let f₃ : ℝ → ℂ := fun u ↦ ((β : ℂ) - Complex.I * (u : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hbc : (β : ℂ) - Complex.I * (z : ℂ) ≠ 0 := sub_I_mul_ne_zero hβ z
  have hf₁ : HasDerivAt f₁ (f₁ z * (-(σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)))) z := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * z) z :=
      (hasDerivAt_pow 2 z).congr_deriv (by ring)
    have hreal : HasDerivAt (fun u : ℝ ↦ -(σ ^ 2 * u ^ 2 / (4 * γ)))
        (-(σ ^ 2 * z / (2 * γ))) z :=
      (((hsq.const_mul (σ ^ 2)).div_const (4 * γ)).neg).congr_deriv (by field_simp [hγ.ne']; ring)
    have hq : HasDerivAt (fun u : ℝ ↦ -(((σ ^ 2 * u ^ 2 / (4 * γ)) : ℝ) : ℂ))
        (-(σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ))) z := by
      refine (hreal.ofReal_comp.congr_of_eventuallyEq
        (.of_forall fun u ↦ by simp)).congr_deriv ?_
      push_cast; ring
    exact hq.cexp
  have hf₂ : HasDerivAt f₂ (f₂ z * (-(α : ℂ) / ((γ : ℂ) * (z : ℂ)))) z := by
    refine (hasDerivAt_abs_rpow_of_ne_zero (-α / γ) hz).ofReal_comp.congr_deriv ?_
    dsimp only [f₂]; push_cast; field_simp [hγc, hzc]
  have hf₃ : HasDerivAt f₃
      (f₃ z * ((lam : ℂ) * Complex.I / ((γ : ℂ) * ((β : ℂ) - Complex.I * (z : ℂ))))) z := by
    have hf₃_eq : f₃ = fun u : ℝ ↦
        Complex.exp (Complex.log ((β : ℂ) - Complex.I * (u : ℂ)) * (-(lam / γ : ℝ) : ℂ)) := by
      ext u; dsimp only [f₃]; rw [Complex.cpow_def_of_ne_zero (sub_I_mul_ne_zero hβ u)]
    have hd_arg : HasDerivAt (fun u : ℝ ↦ (β : ℂ) - Complex.I * (u : ℂ)) (-Complex.I) z :=
      (((hasDerivAt_const z (β : ℂ)).sub (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I))
        |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hcexp := ((HasDerivAt.clog_real hd_arg (sub_I_mul_mem_slitPlane hβ z)).mul_const
      (-(lam / γ : ℝ) : ℂ)).cexp
    rw [← hf₃_eq] at hcexp
    refine hcexp.congr_deriv ?_
    rw [congrFun hf₃_eq z]; push_cast; field_simp [hγc, hbc]
  have hfun : levyOUHomogeneousFactor α γ σ lam β = f₁ * f₂ * f₃ :=
    levyOUHomogeneousFactor_def α γ σ lam β
  have htot := (hf₁.mul hf₂).mul hf₃
  rw [← hfun] at htot
  rw [htot.deriv, levyOUHomogeneousFactor_apply]
  change ((α : ℂ) + (σ : ℂ) ^ 2 * (z : ℂ) ^ 2 / 2 -
      (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
        (f₁ z * f₂ z * f₃ z) +
      (γ : ℂ) * (z : ℂ) * _ = 0
  dsimp only [Pi.mul_apply]; field_simp [hγc, hzc, hbc]; ring

private lemma greenIntegrand_eq_div_homogeneousFactor (α γ σ lam β x ζ : ℝ) :
    Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) /
        ((ζ : ℂ) * levyOUHomogeneousFactor α γ σ lam β ζ) =
      Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
        Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
        (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
        ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp
  · rw [levyOUHomogeneousFactor_apply, show -α / γ = -(α / γ) by ring,
      Real.rpow_neg (abs_nonneg ζ), Complex.exp_neg, Complex.cpow_neg]
    push_cast
    rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv]; ring

private noncomputable def greenSmoothFactor (γ σ lam β x ζ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
    Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
    ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ)

private noncomputable def greenIntegrand (α γ σ lam β x ζ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
    Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
    (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
    ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ)

private lemma continuous_greenSmoothFactor {β : ℝ} (hβ : 0 < β) (γ σ lam x : ℝ) :
    Continuous (greenSmoothFactor γ σ lam β x) :=
  (Continuous.mul (by fun_prop) (by fun_prop)).mul (continuous_sub_I_mul_cpow hβ _)

private lemma intervalIntegrable_abs_rpow_div {p : ℝ} (hp : 0 < p) (z : ℝ) :
    IntervalIntegrable (fun ζ : ℝ ↦ |ζ| ^ p / ζ) volume (0 : ℝ) z := by
  have hnonneg : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun ζ : ℝ ↦ |ζ| ^ p / ζ) volume (0 : ℝ) c := fun c hc ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
        (by linarith : -1 < p - 1))).congr_fun (fun ζ hζ ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hζ.1, ← Real.rpow_sub_one hζ.1.ne' p]
  rcases le_total 0 z with hz | hz
  · exact hnonneg z hz
  · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
    exact (hnonneg (-z) (neg_nonneg.mpr hz)).neg.congr fun u _ ↦ by rw [abs_neg, div_neg]; rfl

/-- Interval integrability of the Green kernel Fourier integrand on `(0 : ℝ)..z` for `0 < α`,
`0 < γ`, `0 < β`, and all `σ lam x z : ℝ`. -/
theorem intervalIntegrable_levyOUGreenIntegrand {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : 0 < β) (σ lam x z : ℝ) :
    IntervalIntegrable (fun ζ : ℝ ↦
        Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
          Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
          (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
          ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ))
      volume (0 : ℝ) z := by
  have hs_real := intervalIntegrable_abs_rpow_div (div_pos hα hγ) z
  have hs : IntervalIntegrable (fun ζ : ℝ ↦ (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ)) volume 0 z :=
    ⟨hs_real.1.ofReal, hs_real.2.ofReal⟩
  exact (hs.continuousOn_mul (continuous_greenSmoothFactor hβ γ σ lam x).continuousOn).congr
    fun ζ _ ↦ by dsimp only [greenSmoothFactor]; ring

private lemma cpow_div_eq_mul_cpow_neg {w₁ w₂ a : ℂ} (hw₁ : 0 < w₁.re) (hw₂ : 0 < w₂.re) :
    (w₁ / w₂) ^ a = w₂ ^ (-a) * w₁ ^ a := by
  have hw₁0 : w₁ ≠ 0 := fun h ↦ by simp [h] at hw₁
  have hw₂0 : w₂ ≠ 0 := fun h ↦ by simp [h] at hw₂
  have ha1 : |w₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₁)
  have ha2 : |w₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₂)
  have harg_inv : w₂⁻¹.arg = -w₂.arg :=
    Complex.arg_inv w₂ |>.trans (ite_eq_right_iff.mpr fun h ↦ absurd h
      (by linarith [abs_lt.mp ha2, Real.pi_pos]))
  have hlm := (Complex.log_mul_eq_add_log_iff hw₁0 (inv_ne_zero hw₂0)).mpr <| by
    rw [harg_inv]
    exact ⟨by linarith [(abs_lt.mp ha1).1, (abs_lt.mp ha2).2],
      by linarith [(abs_lt.mp ha1).2, (abs_lt.mp ha2).1]⟩
  have hlinv : Complex.log w₂⁻¹ = -Complex.log w₂ :=
    Complex.log_inv w₂ (by linarith [(abs_lt.mp ha2).2, Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hw₁0 hw₂0), div_eq_mul_inv, hlm, hlinv,
    Complex.cpow_def_of_ne_zero hw₁0, Complex.cpow_def_of_ne_zero hw₂0,
    show (Complex.log w₁ + -Complex.log w₂) * a = Complex.log w₂ * (-a) + Complex.log w₁ * a by
      ring, Complex.exp_add]

/-- Explicit quadrature formula for `levyOUGreenFourier` with general volatility `σ` and nonzero
frequency `z ≠ 0`, when `0 < α`, `0 < γ`, `0 ≤ lam`, and `0 < β`. -/
theorem levyOUGreenFourier_eq_explicit_integral {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    levyOUGreenFourier α γ σ lam β x z =
      (1 / (γ : ℂ)) *
        (Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
          ((|z| ^ (-α / γ) : ℝ) : ℂ) *
          ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)) *
        ∫ ζ in (0 : ℝ)..z,
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
            Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
            (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
            ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ) := by
  let G : ℝ → ℂ := greenIntegrand α γ σ lam β x
  let pref : ℂ := (1 / (γ : ℂ)) * levyOUHomogeneousFactor α γ σ lam β z
  let ζf : ℝ → ℝ := fun t ↦ z * Real.exp (-γ * t)
  let ζf' : ℝ → ℝ := fun t ↦ -γ * (z * Real.exp (-γ * t))
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζf (ζf' t) t := fun t ↦
    ((show HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) t by simpa using (hasDerivAt_id t).const_mul (-γ))
      |>.exp.const_mul z).congr_deriv (by dsimp only [ζf']; ring)
  have hG_cont_ne : ContinuousOn G {ζ : ℝ | ζ ≠ 0} := by
    have hphi := (continuous_greenSmoothFactor hβ γ σ lam x).continuousOn (s := {ζ : ℝ | ζ ≠ 0})
    have hs : ContinuousOn (fun ζ : ℝ ↦ (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ)) {ζ : ℝ | ζ ≠ 0} :=
      Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.div
          (continuous_abs.continuousOn.rpow_const fun _ (hζ : _ ≠ 0) ↦ Or.inl (abs_ne_zero.mpr hζ))
          continuousOn_id fun _ hζ ↦ hζ) (mapsTo_univ _ _)
    exact (hphi.mul hs).congr fun ζ _ ↦ by
      dsimp only [G, greenIntegrand, greenSmoothFactor, Pi.mul_apply]; ring
  have hT_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z) =
        pref * ∫ ζ in (ζf T)..z, G ζ := fun T hT ↦ by
    have himg : ζf '' uIcc 0 T ⊆ {ζ : ℝ | ζ ≠ 0} := by
      rintro _ ⟨t, _, rfl⟩; exact mul_ne_zero hz (Real.exp_pos _).ne'
    have hsub := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := T)
      (fun t _ ↦ hζ_deriv t) (by dsimp only [ζf']; fun_prop) (hG_cont_ne.mono himg)
    rw [show ζf 0 = z by simp [ζf], intervalIntegral.integral_symm (ζf T) z] at hsub
    rw [neg_eq_iff_eq_neg.mp hsub.symm, mul_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht; rw [levyOUCharFun_eq hγ hlam hβ σ x ht.1 z]
    have hexp_c : Complex.exp (-(γ : ℂ) * (t : ℂ)) = (Real.exp (-γ * t) : ℂ) := by
      rw [show -(γ : ℂ) * (t : ℂ) = ((-γ * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    have hζ_ne : ζf t ≠ 0 := mul_ne_zero hz (Real.exp_pos _).ne'
    have hz_exp : (z : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ)) = (ζf t : ℂ) := by
      rw [hexp_c]; dsimp only [ζf]; push_cast; ring
    have hexp_split :
        Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ)) -
          ((σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * t)) : ℝ) : ℂ)) =
          Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (ζf t : ℂ) * (x : ℂ)) *
            Complex.exp (((σ ^ 2 * (ζf t) ^ 2 / (4 * γ) : ℝ) : ℂ)) := by
      have hsq : z ^ 2 * Real.exp (-2 * γ * t) = (ζf t) ^ 2 := by
        dsimp only [ζf]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [← Complex.exp_add, ← Complex.exp_add, hexp_c]; congr 1
      rw [show (σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * t)) : ℝ) =
        σ ^ 2 * z ^ 2 / (4 * γ) - σ ^ 2 * (ζf t) ^ 2 / (4 * γ) by rw [← hsq]; ring]
      dsimp only [ζf]; push_cast; ring
    have hrpow_cancel :
        (|z| ^ (-α / γ)) * (|ζf t| ^ (α / γ) / ζf t) * (-ζf' t) = γ * Real.exp (-α * t) := by
      have hz_abs_pos : 0 < |z| := abs_pos.mpr hz
      have hz_rpow : |z| ^ (-α / γ) * |z| ^ (α / γ) = 1 := by
        rw [show -α / γ = -(α / γ) by ring, Real.rpow_neg hz_abs_pos.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hz_abs_pos _).ne']
      rw [show -ζf' t = γ * ζf t by dsimp only [ζf', ζf]; ring,
        show |ζf t| = |z| * Real.exp (-γ * t) by
          dsimp only [ζf]; rw [abs_mul, abs_of_pos (Real.exp_pos _)],
        Real.mul_rpow hz_abs_pos.le (Real.exp_nonneg _),
        show (Real.exp (-γ * t)) ^ (α / γ) = Real.exp (-α * t) by
          rw [← Real.exp_mul]; congr 1; field_simp [hγ.ne']]
      calc |z| ^ (-α / γ) * (|z| ^ (α / γ) * Real.exp (-α * t) / ζf t) * (γ * ζf t)
          = γ * (|z| ^ (-α / γ) * |z| ^ (α / γ)) * Real.exp (-α * t) * (ζf t / ζf t) := by ring
        _ = γ * Real.exp (-α * t) := by rw [hz_rpow, div_self hζ_ne]; ring
    rw [hexp_split, mul_assoc (Complex.I : ℂ) (z : ℂ), hz_exp,
      cpow_div_eq_mul_cpow_neg (by simpa using hβ) (by simpa using hβ)]
    dsimp only [pref, levyOUHomogeneousFactor, G, greenIntegrand, Function.comp_apply]
    rw [Complex.real_smul]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hscale : -((1 / (γ : ℂ)) * ((|z| ^ (-α / γ) : ℝ) : ℂ) *
        (((|ζf t| ^ (α / γ) / ζf t : ℝ) : ℂ) * (ζf' t : ℂ))) = (Real.exp (-α * t) : ℂ) := by
      have h1 : (((|z| ^ (-α / γ) : ℝ) : ℂ) *
          ((|ζf t| ^ (α / γ) / ζf t : ℝ) : ℂ) * (-(ζf' t : ℂ))) =
          ((γ * Real.exp (-α * t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hrpow_cancel]
      calc -((1 / (γ : ℂ)) * ((|z| ^ (-α / γ) : ℝ) : ℂ) *
              (((|ζf t| ^ (α / γ) / ζf t : ℝ) : ℂ) * (ζf' t : ℂ)))
          = (1 / (γ : ℂ)) * (((|z| ^ (-α / γ) : ℝ) : ℂ) *
              ((|ζf t| ^ (α / γ) / ζf t : ℝ) : ℂ) * (-(ζf' t : ℂ))) := by ring
        _ = (1 / (γ : ℂ)) * ((γ * Real.exp (-α * t) : ℝ) : ℂ) := by rw [h1]
        _ = (Real.exp (-α * t) : ℂ) := by push_cast; field_simp [hγc]
    linear_combination
      (Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ζf t : ℂ) * (x : ℂ)) *
        Complex.exp (((σ ^ 2 * (ζf t) ^ 2 / (4 * γ) : ℝ) : ℂ)) *
        ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ) *
        ((β : ℂ) - Complex.I * (ζf t : ℂ)) ^ ((lam / γ : ℝ) : ℂ)) * hscale.symm
  have hlim_lhs : Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z)
      atTop (𝓝 (levyOUGreenFourier α γ σ lam β x z)) := by
    rw [levyOUGreenFourier_apply]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z) tendsto_id
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ ζ in u..z, G ζ) := by
    have hall : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
      (intervalIntegrable_levyOUGreenIntegrand hα hγ hβ σ lam x a).symm.trans
        (intervalIntegrable_levyOUGreenIntegrand hα hγ hβ σ lam x b)
    rw [show (fun u : ℝ ↦ ∫ ζ in u..z, G ζ) = fun u ↦ -(∫ ζ in z..u, G ζ) from
      funext fun u ↦ intervalIntegral.integral_symm z u]
    exact (intervalIntegral.continuous_primitive hall z).neg
  have hζ_zero : Tendsto ζf atTop (𝓝 0) := by
    simpa [ζf] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul z
  have hlim_rhs := (((hprim_cont.tendsto 0).comp hζ_zero).const_mul pref).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact (hT_eq T hT).symm)
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Unit-volatility (`σ = 1`) specialization of
`ProbabilityTheory.levyOUGreenFourier_eq_explicit_integral` for `z ≠ 0`. -/
theorem levyOUGreenFourier_one_eq_explicit_integral {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    levyOUGreenFourier α γ 1 lam β x z =
      (1 / (γ : ℂ)) *
        (Complex.exp (-(((z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
          ((|z| ^ (-α / γ) : ℝ) : ℂ) *
          ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)) *
        ∫ ζ in (0 : ℝ)..z,
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
            Complex.exp (((ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
            (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
            ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ) := by
  simpa using levyOUGreenFourier_eq_explicit_integral hα hγ hlam hβ 1 x hz

/-- Representation of `levyOUGreenFourier` in terms of `levyOUHomogeneousFactor` for `z ≠ 0`,
when `0 < α`, `0 < γ`, `0 ≤ lam`, and `0 < β`. -/
theorem levyOUGreenFourier_eq_homogeneous_integral {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    levyOUGreenFourier α γ σ lam β x z =
      (levyOUHomogeneousFactor α γ σ lam β z / (γ : ℂ)) *
        ∫ ζ in (0 : ℝ)..z,
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) /
            ((ζ : ℂ) * levyOUHomogeneousFactor α γ σ lam β ζ) := by
  rw [levyOUGreenFourier_eq_explicit_integral hα hγ hlam hβ σ x hz, levyOUHomogeneousFactor_apply]
  simp_rw [greenIntegrand_eq_div_homogeneousFactor]; ring

/-- Convergence `levyOUGreenFourier α γ σ lam β x z → 1 / α` as `z → 0` along `𝓝[≠] 0` for
`0 < α` and all real parameters `γ σ lam β x : ℝ`. -/
theorem tendsto_levyOUGreenFourier_zero {α : ℝ} (hα : 0 < α) (γ σ lam β x : ℝ) :
    Tendsto (levyOUGreenFourier α γ σ lam β x) (𝓝[≠] 0) (𝓝 (1 / (α : ℂ))) := by
  rw [← levyOUGreenFourier_zero_freq hα γ σ lam β x]
  exact ((continuous_levyOUGreenFourier hα γ σ lam β x).tendsto 0).mono_left nhdsWithin_le_nhds

/-- Convergence of the explicit quadrature formula for `levyOUGreenFourier` to `1 / α` as
`z → 0` along `𝓝[≠] 0`, for `0 < α`, `0 < γ`, `0 < β`, and all `σ lam x : ℝ`. -/
theorem tendsto_explicit_levyOUGreenFourier_zero {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : 0 < β) (σ lam x : ℝ) :
    Tendsto (fun z : ℝ ↦
        (1 / (γ : ℂ)) *
          (Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
            ((|z| ^ (-α / γ) : ℝ) : ℂ) *
            ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)) *
          ∫ ζ in (0 : ℝ)..z,
            Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
              Complex.exp (((σ ^ 2 * ζ ^ 2 / (4 * γ) : ℝ) : ℂ)) *
              (((|ζ| ^ (α / γ) / ζ) : ℝ) : ℂ) *
              ((β : ℂ) - Complex.I * (ζ : ℂ)) ^ ((lam / γ : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (1 / (α : ℂ))) := by
  let φ := greenSmoothFactor γ σ lam β x
  let G := greenIntegrand α γ σ lam β x
  have hφ_cont : Continuous φ := continuous_greenSmoothFactor hβ γ σ lam x
  have hscale_int : ∀ {z : ℝ}, z ≠ 0 →
      ((|z| ^ (-α / γ) : ℝ) : ℂ) * (∫ ζ in (0 : ℝ)..z, G ζ) =
        ∫ u in (0 : ℝ)..1, ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ (z * u) := fun {z} hz ↦ by
    have hsub : (∫ u in (0 : ℝ)..1, z • G (z * u)) = ∫ ζ in (0 : ℝ)..z, G ζ := by
      have hd : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt (fun v : ℝ ↦ z * v) z u :=
        fun u _ ↦ by simpa using (hasDerivAt_id u).const_mul z
      have hc : ContinuousOn (fun v : ℝ ↦ z * v) (uIcc 0 1) := by fun_prop
      rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
      · simpa using intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := G) hc hd
          fun _ _ ↦ hz_neg.le
      · simpa using intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := G) hc hd
          fun _ _ ↦ hz_pos.le
    rw [← hsub, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo 0 1) ↦ ?_
    have hz_abs_pos : 0 < |z| := abs_pos.mpr hz
    have hz_rpow : |z| ^ (-α / γ) * |z| ^ (α / γ) = 1 := by
      rw [show -α / γ = -(α / γ) by ring, Real.rpow_neg hz_abs_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hz_abs_pos _).ne']
    have hrpow_u : |z| ^ (-α / γ) * (z * (|z * u| ^ (α / γ) / (z * u))) = u ^ (α / γ - 1) := by
      rw [abs_mul, abs_of_pos hu.1, Real.mul_rpow hz_abs_pos.le hu.1.le]
      calc |z| ^ (-α / γ) * (z * (|z| ^ (α / γ) * u ^ (α / γ) / (z * u)))
          = (|z| ^ (-α / γ) * |z| ^ (α / γ)) * (z / z) * (u ^ (α / γ) / u) := by ring
        _ = u ^ (α / γ) / u := by rw [hz_rpow, div_self hz]; ring
        _ = u ^ (α / γ - 1) := (Real.rpow_sub_one hu.1.ne' (α / γ)).symm
    dsimp only [G, greenIntegrand, φ, greenSmoothFactor]; rw [Complex.real_smul]
    have h1 : (((|z| ^ (-α / γ) : ℝ) : ℂ) *
        ((z : ℂ) * (((|z * u| ^ (α / γ) / (z * u)) : ℝ) : ℂ))) =
        ((u ^ (α / γ - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hrpow_u]
    linear_combination
      (Complex.exp (Complex.I * ((z * u : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (((σ ^ 2 * (z * u) ^ 2 / (4 * γ) : ℝ) : ℂ)) *
        ((β : ℂ) - Complex.I * ((z * u : ℝ) : ℂ)) ^ ((lam / γ : ℝ) : ℂ)) * h1
  obtain ⟨B, hB_bd⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    hφ_cont.norm.continuousOn
  let M : ℝ := max B 0
  have hlim_int : Tendsto
      (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ (z * u))
      (𝓝 0) (𝓝 (((γ / α : ℝ) : ℂ) * φ 0)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hdom : IntegrableOn (fun u : ℝ ↦ M * u ^ (α / γ - 1)) (Ioc (0 : ℝ) 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith [div_pos hα hγ] : -1 < α / γ - 1)).1).const_mul M
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun (z : ℝ) (u : ℝ) ↦ ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ (z * u))
      (f := fun u : ℝ ↦ ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ 0)
      (bound := fun u : ℝ ↦ M * u ^ (α / γ - 1)) (l := 𝓝 (0 : ℝ))
      (.of_forall fun z ↦
        ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).mul
          (hφ_cont.comp (by fun_prop)).measurable).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hzu_mem : z * u ∈ Icc (-1 : ℝ) 1 :=
          mem_Icc.mpr (abs_le.mp (by rw [abs_mul, abs_of_pos hu.1]; nlinarith [hu.1, hu.2, hz]))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
          mul_comm M]
        exact mul_le_mul_of_nonneg_left
          ((hB_bd (mem_image_of_mem _ hzu_mem)).trans (le_max_left _ _))
          (Real.rpow_nonneg hu.1.le _))
      hdom
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
        have hmul0 : Tendsto (fun z : ℝ ↦ z * u) (𝓝 0) (𝓝 0) := by
          simpa using (by fun_prop : Continuous fun z : ℝ ↦ z * u).tendsto 0
        exact ((hφ_cont.tendsto 0).comp hmul0).const_mul _)
    have hval : (∫ u in Ioc (0 : ℝ) 1, ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ 0) =
        ((γ / α : ℝ) : ℂ) * φ 0 := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_ofReal,
        integral_rpow (Or.inl (by linarith [div_pos hα hγ] : -1 < α / γ - 1)),
        show α / γ - 1 + 1 = α / γ by ring, Real.one_rpow, Real.zero_rpow (div_pos hα hγ).ne']
      push_cast; field_simp [hα.ne', hγ.ne']; ring
    rwa [hval] at htend
  have hcont_pref : Continuous (fun z : ℝ ↦
      (1 / (γ : ℂ)) * Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
        ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)) :=
    (continuous_const.mul (by fun_prop)).mul (continuous_sub_I_mul_cpow hβ _)
  have hlim_prod := ((hcont_pref.tendsto 0).mul hlim_int).mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hval0 : ((1 / (γ : ℂ)) *
      Complex.exp (-(((σ ^ 2 * (0 : ℝ) ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
      ((β : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ (-(lam / γ : ℝ) : ℂ)) *
      (((γ / α : ℝ) : ℂ) * φ 0) = 1 / (α : ℂ) := by
    dsimp only [φ, greenSmoothFactor]
    rw [show Complex.exp (-(((σ ^ 2 * (0 : ℝ) ^ 2 / (4 * γ)) : ℝ) : ℂ)) = 1 by simp,
      show Complex.exp (((σ ^ 2 * (0 : ℝ) ^ 2 / (4 * γ)) : ℝ) : ℂ) = 1 by simp,
      show Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) = 1 by simp,
      show (β : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = (β : ℂ) by simp]
    have hb_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hcpow_cancel :
        (β : ℂ) ^ (-(lam / γ : ℝ) : ℂ) * (β : ℂ) ^ ((lam / γ : ℝ) : ℂ) = 1 := by
      rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_add,
        show Complex.log (β : ℂ) * -(lam / γ : ℝ) + Complex.log (β : ℂ) * (lam / γ : ℝ) = 0 by ring,
        Complex.exp_zero]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    calc 1 / (γ : ℂ) * 1 * (β : ℂ) ^ (-(lam / γ : ℝ) : ℂ) *
            (((γ / α : ℝ) : ℂ) * (1 * 1 * (β : ℂ) ^ ((lam / γ : ℝ) : ℂ)))
        = (1 / (γ : ℂ) * ((γ / α : ℝ) : ℂ)) *
            ((β : ℂ) ^ (-(lam / γ : ℝ) : ℂ) * (β : ℂ) ^ ((lam / γ : ℝ) : ℂ)) := by ring
      _ = 1 / (α : ℂ) := by rw [hcpow_cancel, mul_one]; push_cast; field_simp [hγc, hαc]
  rw [hval0] at hlim_prod
  refine hlim_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  calc (1 / (γ : ℂ)) * Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
          ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ) *
          ∫ u in (0 : ℝ)..1, ((u ^ (α / γ - 1) : ℝ) : ℂ) * φ (z * u)
      = (1 / (γ : ℂ)) * Complex.exp (-(((σ ^ 2 * z ^ 2 / (4 * γ)) : ℝ) : ℂ)) *
          ((β : ℂ) - Complex.I * (z : ℂ)) ^ (-(lam / γ : ℝ) : ℂ) *
          (((|z| ^ (-α / γ) : ℝ) : ℂ) * ∫ ζ in (0 : ℝ)..z, G ζ) := by rw [hscale_int hz]
    _ = _ := by dsimp only [G, greenIntegrand]; ring

end HomogeneousAndExplicitFormula

end Papers.arxiv_2411_08796
