module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2403_16992.CVBLConditionals
public import Papers.arxiv_2403_16992.ForwardOperators
public import Papers.arxiv_2403_16992.PhasePosterior
public import Papers.arxiv_2403_16992.Preliminaries
public import Papers.arxiv_2403_16992.ProposedMethods
public import Papers.arxiv_2403_16992.VonMisesSampling

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Formalization-Note Counterexamples and Repaired Verifications

Concrete, non-degenerate counterexamples on the canonical carriers of `Papers.«arxiv-2403.16992»`
verifying each statement discrepancy documented in `README.md#formalization-notes` for Green,
Lindbloom, and Gelb (`arXiv:2403.16992v1`) under standard Lean axioms, alongside the corresponding
repaired statements.

## Main declarations

* `erratum_prior_signal_integral_ne_one`: radial Laplace prefactor integral on `ℂ`.
* `erratum_sparseMag_2d_factor_integral_depends_on_tau`,
  `erratum_gaussian2d_exp_mixture_not_integrable_at_zero`: 2D Gaussian normalization and scale-prior
  integrability at the origin.
* `erratum_cond_vonmises_alpha_tilde`: sign-flipped phase interaction parameter counterexample on
  `Fin 2`.
* `erratum_kappamu_pos_u`, `erratum_kappamu_zero_u`: von Mises mean-direction branch
  counterexamples on `Fin 1`.
* `erratum_rejAccCauchy_step5_missing_shift`: unshifted wrapped-Cauchy rejection-sampler output law
  at nonzero location.
* `erratum_classical_lasso_ab_penalty`: realified sparse-signal LASSO penalty counterexample.
* `erratum_pert_bef_opt_prior_mean`, `erratum_pert_bef_opt_posterior_invertible`: transform-domain
  prior mean and posterior law in Gaussian perturbation-optimization.

## Source correspondence

* `2_preliminaries.tex`: `\label{eq:prior_signal}` (`erratum_prior_signal_integral_ne_one`).
* `3_proposed_methods.tex` and `appendix_proofs.tex`:
  - `\label{eq:posterior_signalL1}` (`erratum_sparseMag_2d_factor_integral_depends_on_tau`,
    `erratum_gaussian2d_exp_mixture_not_integrable_at_zero`).
  - `\label{thm:cond_vonmises}` and `\label{eq:kappamu}` (`erratum_cond_vonmises_alpha_tilde`,
    `erratum_kappamu_pos_u`, `erratum_kappamu_zero_u`).
  - `\label{alg:rejAccCauchy}` (`erratum_rejAccCauchy_step5_missing_shift`).
* `4_numerical_results.tex`:
  - `\label{eq:sparsesig_classical_lasso_ab}` (`erratum_classical_lasso_ab_penalty`).
  - `\label{alg:pert_bef_opt}` (`erratum_pert_bef_opt_prior_mean`,
    `erratum_pert_bef_opt_posterior_invertible`).

## Formalization notes

This module supplies the compiling counterexamples and side-by-side repaired verifications for all
seven compiled-source discrepancies recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_16992

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Matrix
open TauCeti.Probability (vonMisesPDFReal vonMisesPDFReal_coe_coe continuous_vonMisesPDFReal
  vonMisesAngleMeasure vonMisesAngleMeasure_eq_withDensity wrappedCauchyAngleMeasure uniformMeasure)
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Matrix RealInnerProductSpace

/-! ### Erratum 1: `eq:prior_signal` (`2_preliminaries.tex:38-40`) normalizing constant on `ℂⁿ` -/

/-- For `n = 1` and `η = 1 > 0`, the unnormalized radial Laplace expression `sparseMagPriorKernel 1`
integrates over `Fin 1 → ℂ` to `π ≠ 1`, whereas `normalizedSparseMagPriorPDF 1` integrates to
`1`. -/
theorem erratum_prior_signal_integral_ne_one :
    (∫ z : Fin 1 → ℂ, sparseMagPriorKernel 1 z) = Real.pi ∧
      (∫ z : Fin 1 → ℂ, sparseMagPriorKernel 1 z) ≠ 1 ∧
      (∫ z : Fin 1 → ℂ, normalizedSparseMagPriorPDF 1 z) = 1 := by
  have hint : (∫ z : Fin 1 → ℂ, sparseMagPriorKernel 1 z) = Real.pi := by
    simpa using integral_sparseMagPriorKernel (n := 1) (η := 1) one_pos
  exact ⟨hint, by rw [hint]; linarith [Real.two_le_pi],
    integral_normalizedSparseMagPriorPDF_eq_one (n := 1) one_pos⟩

/-! ### Erratum 2: `eq:posterior_signalL1` (`3_proposed_methods.tex:22-24, 39-40`) -/

/-- The 2D factor `(√τ_j²)⁻¹ exp(-(a_j² + b_j²) / (2 τ_j²))` integrates over `ℝ × ℝ` to `2π` at
`τ_j² = 1` and `4π` at `τ_j² = 4` (neither normalized to `1` nor constant in `τ_j²`), while
`(2π τ_j²)⁻¹ exp(-(a_j² + b_j²) / (2 τ_j²))` integrates to `1` for every `τ_j² > 0`. -/
theorem erratum_sparseMag_2d_factor_integral_depends_on_tau :
    (∫ p : ℝ × ℝ, (Real.sqrt 1)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * 1))) = 2 * Real.pi ∧
      (∫ p : ℝ × ℝ, (Real.sqrt 4)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * 4))) = 4 * Real.pi ∧
      (2 * Real.pi : ℝ) ≠ 4 * Real.pi ∧
      ∀ {τ : ℝ}, 0 < τ →
        (∫ p : ℝ × ℝ, (2 * Real.pi * τ)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * τ))) = 1 := by
  have h1 : (∫ p : ℝ × ℝ, (Real.sqrt 1)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * 1))) =
      2 * Real.pi := by simpa using integral_unnorm_gaussian2d (τjSq := 1) one_pos
  have h4 : (∫ p : ℝ × ℝ, (Real.sqrt 4)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * 4))) =
      4 * Real.pi := by
    rw [integral_unnorm_gaussian2d (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  refine ⟨h1, h4, by linarith [Real.pi_pos], fun {τ} hτ ↦ ?_⟩
  have hsq : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hrew : (fun p : ℝ × ℝ ↦ (2 * Real.pi * τ)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * τ))) =
      fun p ↦ (2 * Real.pi * Real.sqrt τ)⁻¹ *
        ((Real.sqrt τ)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * τ))) := by
    funext p; conv_lhs => lhs; arg 1; rhs; rw [← Real.mul_self_sqrt hτ.le]
    field_simp [Real.pi_ne_zero, hsq]
  rw [hrew, integral_const_mul, integral_unnorm_gaussian2d hτ, inv_mul_cancel₀ (by positivity)]

/-- At `η = 1 > 0` and `(a_j, b_j) = (0, 0)`, mixing the normalized 2D Gaussian
`(2π τ)⁻¹ exp(-(0² + 0²) / (2τ))` against `exponentialPDFReal (1 / 2) τ` is not integrable on
`(0, ∞)`, whereas mixing against `gammaPDFReal (3 / 2) (1 / 2) τ` integrates to
`normalizedSparseMagPriorPDF 1 ![0] = (2π)⁻¹`. -/
theorem erratum_gaussian2d_exp_mixture_not_integrable_at_zero :
    ¬ IntegrableOn (fun τ : ℝ ↦ (2 * Real.pi * τ)⁻¹ * Real.exp (-(0 ^ 2 + 0 ^ 2) / (2 * τ)) *
        exponentialPDFReal (1 / 2) τ) (Set.Ioi 0) ∧
      (∫ τ in Set.Ioi (0 : ℝ), (2 * Real.pi * τ)⁻¹ * Real.exp (-(0 ^ 2 + 0 ^ 2) / (2 * τ)) *
        gammaPDFReal (3 / 2) (1 / 2) τ) = normalizedSparseMagPriorPDF 1 ![0] := by
  constructor
  · intro hInt
    have hInt_Ioc := hInt.mono_set (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)
    let c : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-(1 / 2))
    have hc : 0 < c := by positivity
    have hle : ∀ᵐ τ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖c * τ⁻¹‖ ≤
        ‖(2 * Real.pi * τ)⁻¹ * Real.exp (-(0 ^ 2 + 0 ^ 2) / (2 * τ)) *
          exponentialPDFReal (1 / 2) τ‖ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun τ ⟨hτ0, hτ1⟩ ↦ ?_
      have hexp_eval : exponentialPDFReal (1 / 2) τ = (1 / 2) * Real.exp (-(1 / 2 * τ)) := by
        rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hτ0.le, Real.rpow_one, Real.Gamma_one,
          div_one, sub_self, Real.rpow_zero, mul_one]
      have hexp_le : Real.exp (-(1 / 2)) ≤ Real.exp (-(1 / 2 * τ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h0 : 0 ≤ c * τ⁻¹ := mul_nonneg hc.le (inv_nonneg.mpr hτ0.le)
      have hHS : c * τ⁻¹ ≤ (2 * Real.pi * τ)⁻¹ * Real.exp (-(0 ^ 2 + 0 ^ 2) / (2 * τ)) *
          exponentialPDFReal (1 / 2) τ := by
        rw [hexp_eval, show -(0 ^ 2 + 0 ^ 2) / (2 * τ) = 0 by ring, Real.exp_zero, mul_one]
        calc c * τ⁻¹ = (4 * Real.pi)⁻¹ * τ⁻¹ * Real.exp (-(1 / 2)) := by dsimp [c]; ring
          _ ≤ (4 * Real.pi)⁻¹ * τ⁻¹ * Real.exp (-(1 / 2 * τ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (2 * Real.pi * τ)⁻¹ * ((1 / 2) * Real.exp (-(1 / 2 * τ))) := by ring
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hHS)]; exact hHS
    have hInt_c : IntegrableOn (fun τ : ℝ ↦ c * τ⁻¹) (Set.Ioc 0 1) :=
      Integrable.mono hInt_Ioc (measurable_const.mul measurable_inv).aestronglyMeasurable hle
    have hInt_inv : IntegrableOn (fun τ : ℝ ↦ τ⁻¹) (Set.Ioc 0 1) := by
      simpa [IntegrableOn, inv_mul_cancel_left₀ hc.ne'] using hInt_c.const_mul c⁻¹
    have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hInt_inv
    rcases intervalIntegrable_inv_iff.mp hII with h01 | hnotmem
    · norm_num at h01
    · exact hnotmem Set.left_mem_uIcc
  · have hmix := gaussian2d_mul_gamma_three_halves_eq_Ioi (η := 1) one_pos 0 0
    rw [show (2⁻¹ * (1 : ℝ)⁻¹ ^ 2 : ℝ) = 1 / 2 by norm_num] at hmix
    rw [hmix, normalizedSparseMagPriorPDF_of_pos one_pos]; simp

/-! ### Private uniqueness helpers for von Mises proportionality on `[-π, π)` -/

private lemma eq_of_exp_cos_sin_eq_const_mul_vonMises_Ico {c₀ u v C μ κ : ℝ}
    (h : ∀ t ∈ Set.Ico (-Real.pi) Real.pi, Real.exp (c₀ + (u * Real.cos t + v * Real.sin t)) =
      C * (vonMisesPDFReal (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi))) :
    κ * Real.cos μ = u ∧ κ * Real.sin μ = v := by
  let D : ℝ := C / (2 * Real.pi * Real.besselI 0 κ)
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  have hrew : ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
      Real.exp (c₀ + (u * Real.cos t + v * Real.sin t)) = D * Real.exp (κ * Real.cos (t - μ)) :=
    fun t ht ↦ by
      rw [h t ht, vonMisesPDFReal_coe_coe]; dsimp [D]; field_simp [Real.two_pi_pos.ne', hI0]
  have h0 := hrew 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_sub,
    Real.cos_neg] at h0
  have hD : D = Real.exp (c₀ + u - κ * Real.cos μ) := by
    rw [Real.exp_sub]; exact eq_div_of_mul_eq (Real.exp_ne_zero _) h0.symm
  have hpi := hrew (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hcos_neg_pi : Real.cos (-Real.pi - μ) = -Real.cos μ := by
    rw [show -Real.pi - μ = -(μ + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
  simp only [Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi, neg_zero, mul_neg, mul_one,
    mul_zero, add_zero, hcos_neg_pi, hD, ← Real.exp_add] at hpi
  have hu : κ * Real.cos μ = u := by linarith [Real.exp_injective hpi]
  have hD' : D = Real.exp c₀ := by rw [hD, hu, add_sub_cancel_right]
  have hhalf := hrew (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add,
    Real.cos_pi_div_two_sub, hD', ← Real.exp_add] at hhalf
  exact ⟨hu, by linarith [Real.exp_injective hhalf]⟩

private lemma phase_kernel_eq_vonMises_imp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : Matrix m n ℂ} {g : n → ℝ} {y : m → ℂ} {σ : ℝ} {a α : n → n → ℝ} {q φ ϕ : n → ℝ} {i : n}
    (hA : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
      (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I))
    (hq : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    {C μ κ : ℝ}
    (hC : ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
      Real.exp (-‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
        phaseVec (Function.update ϕ i t))‖ ^ 2 / σ ^ 2) =
        C * (vonMisesPDFReal (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi))) :
    κ * Real.cos μ = condVonMisesU σ a α q φ ϕ i ∧
      κ * Real.sin μ = condVonMisesV σ a α q φ ϕ i := by
  obtain ⟨c₀, hc₀⟩ := cond_phase_exponent_eq F g y σ a α q φ hA hq ϕ i
  refine eq_of_exp_cos_sin_eq_const_mul_vonMises_Ico (c₀ := c₀) (C := C) fun t ht ↦ ?_
  have hharm := linear_comb_cos_sin_eq_sqrt_cos
    (condVonMisesU σ a α q φ ϕ i) (condVonMisesV σ a α q φ ϕ i) t
  rw [← condVonMisesKappa_def] at hharm
  rw [hharm, ← hc₀ t]
  exact hC t ht

private lemma cexp_pi_div_two_I :
    Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I ∧
      Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
  constructor
  · rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I]
    push_cast; simp
  · rw [show -((Real.pi : ℂ) / 2 * Complex.I) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I]
    push_cast; simp

/-! ### Erratum 3: `thm:cond_vonmises` (`3_proposed_methods.tex:209-215`) `α̃_{i,k}` sign flip -/

/-- Concrete `m = n = 2` counterexample to the sign-flipped interaction angle
`α̃_{i,k} = sgn(k - i) α_{i,k}` with invertible `F`, `g > 0`, `q > 0`, and `α, φ, ϕ ∈ [-π, π)`: at
`i = 1`, `α̃_{1,0}` changes the concentration parameter from `√(8 - 4√2)` to
`κ₁_paper = √(8 + 4√2)`, so `K` is not proportional on `[-π, π)` to
`vonMisesPDFReal μ' κ₁_paper / (2π)` for any location `μ'`, whereas `(condVonMisesU, condVonMisesV)`
without `sgn(k - i)` matches `K`. -/
theorem erratum_cond_vonmises_alpha_tilde :
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
    let g : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℂ := ![1, 1 + Complex.I]
    let σ : ℝ := 1
    let a : Fin 2 → Fin 2 → ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let α : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, Real.pi / 2], ![-(Real.pi / 2), 0]]
    let αTilde : Fin 2 → Fin 2 → ℝ := fun j k ↦ Real.sign ((k : ℤ) - (j : ℤ)) * α j k
    let q : Fin 2 → ℝ := ![1, 1]
    let φ : Fin 2 → ℝ := ![0, 0]
    let ϕ : Fin 2 → ℝ := ![Real.pi / 4, 0]
    let u₁_paper := condVonMisesU σ a αTilde q φ ϕ 1
    let v₁_paper := condVonMisesV σ a αTilde q φ ϕ 1
    let κ₁_paper := condVonMisesKappa u₁_paper v₁_paper
    let μ₁_paper := Real.arctan (-v₁_paper / u₁_paper)
    let u₁ := condVonMisesU σ a α q φ ϕ 1
    let v₁ := condVonMisesV σ a α q φ ϕ 1
    let K : ℝ → ℝ := fun t ↦ Real.exp (-‖WithLp.toLp 2
      (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ phaseVec (Function.update ϕ 1 t))‖ ^ 2 /
        σ ^ 2)
    IsUnit F.det ∧ (∀ j, 0 < g j) ∧ (∀ j, 0 < q j) ∧
      (∀ j k, α j k ∈ Set.Ico (-Real.pi) Real.pi) ∧
      (∀ j, φ j ∈ Set.Ico (-Real.pi) Real.pi) ∧ (∀ j, ϕ j ∈ Set.Ico (-Real.pi) Real.pi) ∧
      (∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
          (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
        (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I)) ∧
      ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
        fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) ∧
      0 < u₁_paper ∧
      (¬ ∃ C : ℝ, ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
        K t = C * (vonMisesPDFReal (μ₁_paper : AddCircle (2 * Real.pi)) κ₁_paper t /
          (2 * Real.pi))) ∧
      (∀ μ' : ℝ, ¬ ∃ C : ℝ, ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
        K t = C * (vonMisesPDFReal (μ' : AddCircle (2 * Real.pi)) κ₁_paper t / (2 * Real.pi))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, K t = C * (vonMisesPDFReal
        (condVonMisesMu u₁ v₁ : AddCircle (2 * Real.pi)) (condVonMisesKappa u₁ v₁) t /
          (2 * Real.pi))) := by
  intro F g y σ a α αTilde q φ ϕ u₁_paper v₁_paper κ₁_paper μ₁_paper u₁ v₁ K
  have hFdet : IsUnit F.det := by rw [Matrix.det_fin_two]; simp [F]
  have hg_pos : ∀ j, 0 < g j := fun j ↦ by fin_cases j <;> norm_num [g]
  have hq_pos : ∀ j, 0 < q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have hα_mem : ∀ j k, α j k ∈ Set.Ico (-Real.pi) Real.pi := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [α] <;> constructor <;> linarith [Real.pi_pos]
  have hφ_mem : ∀ j, φ j ∈ Set.Ico (-Real.pi) Real.pi := fun j ↦ by
    fin_cases j <;> simp [φ] <;> constructor <;> linarith [Real.pi_pos]
  have hϕ_mem : ∀ j, ϕ j ∈ Set.Ico (-Real.pi) Real.pi := fun j ↦ by
    fin_cases j <;> simp [ϕ] <;> constructor <;> linarith [Real.pi_pos]
  have hdiag : Matrix.diagonal (fun r : Fin 2 ↦ (g r : ℂ)) = 1 := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [g]
  have hA_polar : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
      (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I) := by
    intro j k; rw [hdiag, Matrix.mul_one]
    fin_cases j <;> fin_cases k
    · simp [F, a, α, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [F, a, α, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        cexp_pi_div_two_I.1]
    · simp [F, a, α, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        cexp_pi_div_two_I.2]
    · simp [F, a, α, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; norm_num
  have hq_polar : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) := by
    rw [hdiag, Matrix.mul_one]; ext j; fin_cases j <;>
      simp [F, y, q, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hαT10 : αTilde 1 0 = Real.pi / 2 := by
    dsimp [αTilde, α]; push_cast
    rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; ring
  have hcos_3pi4 : Real.cos (Real.pi / 2 + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_four]; ring
  have hsin_3pi4 : Real.sin (Real.pi / 2 + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi_div_four]; ring
  have hu₁_paper_val : u₁_paper = 2 + Real.sqrt 2 := by
    dsimp only [u₁_paper]; rw [condVonMisesU_def, herase1, Finset.sum_singleton, hαT10]
    dsimp [σ, a, q, φ, ϕ]
    simp only [Real.cos_zero, hcos_3pi4]; ring
  have hv₁_paper_val : v₁_paper = -Real.sqrt 2 := by
    dsimp only [v₁_paper]; rw [condVonMisesV_def, herase1, Finset.sum_singleton, hαT10]
    dsimp [σ, a, q, φ, ϕ]
    simp only [Real.sin_zero, hsin_3pi4]; ring
  have hu₁_val : u₁ = 2 - Real.sqrt 2 := by
    dsimp only [u₁]; rw [condVonMisesU_def, herase1, Finset.sum_singleton]
    dsimp [σ, a, α, q, φ, ϕ]
    simp only [Real.cos_zero]
    rw [show -(Real.pi / 2) + Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]; ring
  have hv₁_val : v₁ = Real.sqrt 2 := by
    dsimp only [v₁]; rw [condVonMisesV_def, herase1, Finset.sum_singleton]
    dsimp [σ, a, α, q, φ, ϕ]
    simp only [Real.sin_zero]
    rw [show -(Real.pi / 2) + Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg,
      Real.sin_pi_div_four]; ring
  have hnot_any : ∀ μ' : ℝ, ¬ ∃ C : ℝ, ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
      K t = C * (vonMisesPDFReal (μ' : AddCircle (2 * Real.pi)) κ₁_paper t / (2 * Real.pi)) := by
    intro μ' ⟨C, hC⟩
    obtain ⟨hcos, hsin⟩ := phase_kernel_eq_vonMises_imp hA_polar hq_polar hC
    have hsq_eq : κ₁_paper ^ 2 = u₁ ^ 2 + v₁ ^ 2 := by
      calc κ₁_paper ^ 2 = κ₁_paper ^ 2 * (Real.cos μ' ^ 2 + Real.sin μ' ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (κ₁_paper * Real.cos μ') ^ 2 + (κ₁_paper * Real.sin μ') ^ 2 := by ring
        _ = u₁ ^ 2 + v₁ ^ 2 := by rw [hcos, hsin]
    have hκ_sq : κ₁_paper ^ 2 = 8 + 4 * Real.sqrt 2 := by
      dsimp only [κ₁_paper]
      rw [condVonMisesKappa_def, Real.sq_sqrt (by positivity), hu₁_paper_val, hv₁_paper_val]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have htrue_sq : u₁ ^ 2 + v₁ ^ 2 = 8 - 4 * Real.sqrt 2 := by
      rw [hu₁_val, hv₁_val]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.sqrt_pos.mpr two_pos]
  exact ⟨hFdet, hg_pos, hq_pos, hα_mem, hφ_mem, hϕ_mem, hA_polar, hq_polar,
    by rw [hu₁_paper_val]; positivity, hnot_any μ₁_paper, hnot_any,
    (cond_phase_density_eq_vonMises F g y σ a α q φ hA_polar hq_polar ϕ 1).1⟩

/-! ### Erratum 4: `eq:kappamu` (`3_proposed_methods.tex:224-226`) mean direction on `n = 1` -/

/-- On `m = n = 1` with unitary `F = 1`, `g = ![1] > 0`, `σ = √2 > 0`, and `y = ![e^{i π / 4}]`
(`q = ![1] > 0`, `φ = ![π / 4] ∈ [-π, π)`), `u₀ = cos(π / 4) > 0` and `κ₀ = 1`, and the negated
arctangent formula `μ₀_paper = arctan(-v₀ / u₀) = -π / 4` fails proportionality on `[-π, π)`,
whereas `condVonMisesMu u₀ v₀ = π / 4` matches `K`. -/
theorem erratum_kappamu_pos_u :
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let g : Fin 1 → ℝ := ![1]
    let y : Fin 1 → ℂ := ![Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)]
    let σ : ℝ := Real.sqrt 2
    let a : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let q : Fin 1 → ℝ := ![1]
    let φ : Fin 1 → ℝ := ![Real.pi / 4]
    let ϕ : Fin 1 → ℝ := ![0]
    let u₀ := condVonMisesU σ a α q φ ϕ 0
    let v₀ := condVonMisesV σ a α q φ ϕ 0
    let κ₀ := condVonMisesKappa u₀ v₀
    let μ₀_paper := Real.arctan (-v₀ / u₀)
    let K : ℝ → ℝ := fun t ↦ Real.exp (-‖WithLp.toLp 2
      (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ phaseVec (Function.update ϕ 0 t))‖ ^ 2 /
        σ ^ 2)
    Fᴴ * F = 1 ∧ (∀ j, 0 < g j) ∧ (∀ j, 0 < q j) ∧ (∀ j, φ j ∈ Set.Ico (-Real.pi) Real.pi) ∧
      0 < u₀ ∧ κ₀ = 1 ∧ μ₀_paper = -(Real.pi / 4) ∧
      (¬ ∃ C : ℝ, ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
        K t = C * (vonMisesPDFReal (μ₀_paper : AddCircle (2 * Real.pi)) κ₀ t / (2 * Real.pi))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, K t = C * (vonMisesPDFReal
        (condVonMisesMu u₀ v₀ : AddCircle (2 * Real.pi)) κ₀ t / (2 * Real.pi))) := by
  intro F g y σ a α q φ ϕ u₀ v₀ κ₀ μ₀_paper K
  have hdiag : Matrix.diagonal (fun r : Fin 1 ↦ (g r : ℂ)) = 1 := by
    ext j k; fin_cases j; fin_cases k; simp [g]
  have hA_polar : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
      (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I) := by
    intro j k; fin_cases j; fin_cases k; rw [hdiag]; simp [F, a, α]
  have hq_polar : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) := by
    rw [hdiag]; ext j; fin_cases j; simp [F, y, q, φ]
  have hσ_sq : σ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu₀_val : u₀ = Real.sqrt 2 / 2 := by
    dsimp only [u₀]; rw [condVonMisesU_def, hσ_sq,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]
    simp [q, φ, Real.cos_pi_div_four]
  have hv₀_val : v₀ = Real.sqrt 2 / 2 := by
    dsimp only [v₀]; rw [condVonMisesV_def, hσ_sq,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]
    simp [q, φ, Real.sin_pi_div_four]
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hκ₀ : κ₀ = 1 := by
    dsimp only [κ₀]; rw [condVonMisesKappa_def, hu₀_val, hv₀_val,
      show (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], Real.sqrt_one]
  have hμ₀_paper : μ₀_paper = -(Real.pi / 4) := by
    dsimp [μ₀_paper]
    rw [hu₀_val, hv₀_val, neg_div, div_self (by positivity), Real.arctan_neg, Real.arctan_one]
  refine ⟨by simp [F], fun j ↦ by fin_cases j; norm_num [g], fun j ↦ by fin_cases j; norm_num [q],
    fun j ↦ by fin_cases j; simp [φ]; constructor <;> linarith [Real.pi_pos],
    by rw [hu₀_val]; positivity, hκ₀, hμ₀_paper, ?_,
    (cond_phase_density_eq_vonMises F g y σ a α q φ hA_polar hq_polar ϕ 0).1⟩
  rintro ⟨C, hC⟩
  obtain ⟨_, hsin⟩ := phase_kernel_eq_vonMises_imp hA_polar hq_polar hC
  change κ₀ * Real.sin μ₀_paper = v₀ at hsin
  rw [hκ₀, hμ₀_paper, hv₀_val, one_mul, Real.sin_neg, Real.sin_pi_div_four] at hsin
  linarith

/-- On `m = n = 1` with unitary `F = 1`, `g = ![1] > 0`, `σ = √2 > 0`, and `y = ![-I]`
(`q = ![1] > 0`, `φ = ![-π / 2] ∈ [-π, π)`), `u₀ = 0`, `v₀ = -1 < 0`, and `κ₀ = 1`; setting
`μ₀_paper = π / 2` on the `u_i = 0` branch fails proportionality on `[-π, π)`, whereas
`condVonMisesMu u₀ v₀ = -π / 2` matches `K`. -/
theorem erratum_kappamu_zero_u :
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let g : Fin 1 → ℝ := ![1]
    let y : Fin 1 → ℂ := ![-Complex.I]
    let σ : ℝ := Real.sqrt 2
    let a : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let q : Fin 1 → ℝ := ![1]
    let φ : Fin 1 → ℝ := ![-(Real.pi / 2)]
    let ϕ : Fin 1 → ℝ := ![0]
    let u₀ := condVonMisesU σ a α q φ ϕ 0
    let v₀ := condVonMisesV σ a α q φ ϕ 0
    let κ₀ := condVonMisesKappa u₀ v₀
    let K : ℝ → ℝ := fun t ↦ Real.exp (-‖WithLp.toLp 2
      (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ phaseVec (Function.update ϕ 0 t))‖ ^ 2 /
        σ ^ 2)
    Fᴴ * F = 1 ∧ (∀ j, 0 < g j) ∧ (∀ j, 0 < q j) ∧ (∀ j, φ j ∈ Set.Ico (-Real.pi) Real.pi) ∧
      u₀ = 0 ∧ v₀ = -1 ∧ κ₀ = 1 ∧
      (¬ ∃ C : ℝ, ∀ t ∈ Set.Ico (-Real.pi) Real.pi,
        K t = C * (vonMisesPDFReal ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) κ₀ t /
          (2 * Real.pi))) ∧
      condVonMisesMu u₀ v₀ = -(Real.pi / 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, K t = C * (vonMisesPDFReal
        (condVonMisesMu u₀ v₀ : AddCircle (2 * Real.pi)) κ₀ t / (2 * Real.pi))) := by
  intro F g y σ a α q φ ϕ u₀ v₀ κ₀ K
  have hdiag : Matrix.diagonal (fun r : Fin 1 ↦ (g r : ℂ)) = 1 := by
    ext j k; fin_cases j; fin_cases k; simp [g]
  have hA_polar : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
      (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I) := by
    intro j k; fin_cases j; fin_cases k; rw [hdiag]; simp [F, a, α]
  have hq_polar : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) := by
    rw [hdiag]; ext j; fin_cases j; simp [F, y, q, φ, cexp_pi_div_two_I.2]
  have hσ_sq : σ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu₀_val : u₀ = 0 := by
    dsimp only [u₀]; rw [condVonMisesU_def, hσ_sq,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]; simp [q, φ]
  have hv₀_val : v₀ = -1 := by
    dsimp only [v₀]; rw [condVonMisesV_def, hσ_sq,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]; simp [q, φ]
  have hκ₀ : κ₀ = 1 := by dsimp only [κ₀]; rw [condVonMisesKappa_def, hu₀_val, hv₀_val]; norm_num
  have hμ₀_true : condVonMisesMu u₀ v₀ = -(Real.pi / 2) := by
    rw [condVonMisesMu_eq_piecewise, hu₀_val, hv₀_val]; norm_num
  refine ⟨by simp [F], fun j ↦ by fin_cases j; norm_num [g], fun j ↦ by fin_cases j; norm_num [q],
    fun j ↦ by fin_cases j; simp [φ]; constructor <;> linarith [Real.pi_pos],
    hu₀_val, hv₀_val, hκ₀, ?_, hμ₀_true,
    (cond_phase_density_eq_vonMises F g y σ a α q φ hA_polar hq_polar ϕ 0).1⟩
  rintro ⟨C, hC⟩
  obtain ⟨_, hsin⟩ := phase_kernel_eq_vonMises_imp hA_polar hq_polar hC
  change κ₀ * Real.sin (Real.pi / 2) = v₀ at hsin
  rw [hκ₀, hv₀_val, one_mul, Real.sin_pi_div_two] at hsin
  norm_num at hsin

/-! ### Erratum 5: `alg:rejAccCauchy` Step 5 (`3_proposed_methods.tex:262`) omitted `+ μ` shift -/

/-- Omitting the `+ μ` location shift in wrapped-Cauchy rejection sampling produces
`vonMisesAngleMeasure 0 κ` regardless of `μ`: at `μ = π / 2` and `κ = 1 > 0`, the accepted
unshifted output has law `vonMisesAngleMeasure 0 1`, which strictly differs from the target
`vonMisesAngleMeasure (π / 2) 1`. -/
theorem erratum_rejAccCauchy_step5_missing_shift :
    ((((wrappedCauchyAngleMeasure (0 : AddCircle (2 * Real.pi)) (bestFisherGamma 1)).prod
        (uniformMeasure 0 1))[|
          {p : ℝ × ℝ | p.2 ≤ bestFisherC 1 p.1 * Real.exp (1 - bestFisherC 1 p.1)}])).map Prod.fst =
      vonMisesAngleMeasure (0 : AddCircle (2 * Real.pi)) 1 ∧
      vonMisesAngleMeasure (0 : AddCircle (2 * Real.pi)) 1 ≠
        vonMisesAngleMeasure ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 ∧
      ((((wrappedCauchyAngleMeasure
            ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) (bestFisherGamma 1)).prod
          (uniformMeasure 0 1))[|
            {p : ℝ × ℝ | p.2 ≤ bestFisherC 1 (p.1 - Real.pi / 2) *
              Real.exp (1 - bestFisherC 1 (p.1 - Real.pi / 2))}])).map Prod.fst =
        vonMisesAngleMeasure ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 := by
  refine ⟨by simpa using bestFisher_rejection_cond_eq_vonMisesAngleMeasure (κ := 1) one_pos 0, ?_,
    bestFisher_rejection_cond_eq_vonMisesAngleMeasure (κ := 1) one_pos (Real.pi / 2)⟩
  intro heq
  let B : Set ℝ := Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)
  have hB_sub : B ⊆ Set.Ico (-Real.pi) Real.pi := fun t ht ↦
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  let Z : ℝ := 2 * Real.pi * Real.besselI 0 1
  have hZ : 0 < Z := mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos 1)
  have h0_eq := congrArg (fun ν : Measure ℝ ↦ ν B) heq
  rw [show (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) by simp,
    vonMisesAngleMeasure_eq_withDensity zero_le_one,
    vonMisesAngleMeasure_eq_withDensity zero_le_one,
    withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hB_sub] at h0_eq
  have hupper : ∫⁻ t in B,
      ENNReal.ofReal (vonMisesPDFReal ((0 : ℝ) : AddCircle (2 * Real.pi)) 1 t / (2 * Real.pi)) ≤
      ENNReal.ofReal (1 / Z) * volume B := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun t ht ↦ ?_
    rw [vonMisesPDFReal_coe_coe, one_mul, sub_zero, div_div, mul_comm (Real.besselI 0 1)]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hZ.le)
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2, Real.pi_pos])
  have hlower : ENNReal.ofReal (Real.exp (Real.sqrt 2 / 2) / Z) * volume B ≤
      ∫⁻ t in B, ENNReal.ofReal
        (vonMisesPDFReal ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 t / (2 * Real.pi)) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono
      ((((continuous_vonMisesPDFReal _ _).comp
        (AddCircle.continuous_mk' _)).measurable.div_const _).ennreal_ofReal) fun t ht ↦ ?_
    rw [vonMisesPDFReal_coe_coe, one_mul, div_div, mul_comm (Real.besselI 0 1)]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hZ.le)
    rw [Real.exp_le_exp, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      (by linarith [ht.2])
  have hvol : volume B = ENNReal.ofReal (Real.pi / 4) := by
    dsimp [B]; rw [Real.volume_Ioo]; congr 1; ring
  have hle : ENNReal.ofReal (Real.exp (Real.sqrt 2 / 2) / Z) * ENNReal.ofReal (Real.pi / 4) ≤
      ENNReal.ofReal (1 / Z) * ENNReal.ofReal (Real.pi / 4) := by
    rw [← hvol]; exact hlower.trans (h0_eq ▸ hupper)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hexp_gt : 1 < Real.exp (Real.sqrt 2 / 2) := by
    rw [← Real.exp_zero, Real.exp_lt_exp]; positivity
  have hstrict : 1 / Z * (Real.pi / 4) < Real.exp (Real.sqrt 2 / 2) / Z * (Real.pi / 4) := by gcongr
  linarith

/-! ### Erratum 6: `eq:sparsesig_classical_lasso_ab` (`4_numerical_results.tex:69-79`) -/

/-- On `m = n = 1`, `F = 1`, `y = 0`, `λ = 1 > 0`, `a = ![3]`, and `b = ![4]`, the complex LASSO
objective `classicalLassoObj` equals `30` (matching `classicalLassoRealObj`), whereas replacing the
modulus penalty by `∑ j, √(a_j + b_j)` evaluates to `25 + √7 ≠ 30`. -/
theorem erratum_classical_lasso_ab_penalty :
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let y : Fin 1 → ℂ := 0
    let lam : ℝ := 1
    let a : Fin 1 → ℝ := ![3]
    let b : Fin 1 → ℝ := ![4]
    classicalLassoObj F y lam (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) = 30 ∧
      ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 +
          lam * ∑ j, Real.sqrt (a j + b j) = 25 + Real.sqrt 7 ∧
      (30 : ℝ) ≠ 25 + Real.sqrt 7 ∧
      classicalLassoRealObj F y lam a b = 30 := by
  intro F y lam a b
  have hsqrt25 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hreal : classicalLassoRealObj F y lam a b = 30 := by
    rw [← classicalLassoObj_eq_realObj F y lam a b, classicalLassoObj_def, PiLp.norm_sq_eq_of_L2]
    simp only [F, y, lam, a, b, Matrix.one_mulVec, sub_zero, Fin.sum_univ_one,
      Matrix.cons_val_zero, one_mul]
    have hnorm : ‖((3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * Complex.I‖ = 5 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simpa using hsqrt25
    rw [hnorm]; norm_num
  have hmisfit : ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 = 25 := by
    have hdef := classicalLassoRealObj_def F y lam a b
    rw [hreal] at hdef
    simp only [lam, a, b, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, hsqrt25] at hdef
    linarith
  have hlit : ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 +
      lam * ∑ j, Real.sqrt (a j + b j) = 25 + Real.sqrt 7 := by
    rw [hmisfit]; simp only [lam, a, b, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; norm_num
  have hne : (30 : ℝ) ≠ 25 + Real.sqrt 7 := fun h ↦ by
    have hsq : (Real.sqrt 7) ^ 2 = 25 := by rw [show Real.sqrt 7 = 5 by linarith]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  exact ⟨(classicalLassoObj_eq_realObj F y lam a b).trans hreal, hlit, hne, hreal⟩

/-! ### Erratum 7: `alg:pert_bef_opt` Input prose (`4_numerical_results.tex:106`) -/

private lemma ker_two_fin1 :
    LinearMap.ker (Matrix.mulVecLin (Matrix.of ![![(2 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro x hx; ext i; fin_cases i
  have h0 := congrFun hx 0; simp [Matrix.mulVec, dotProduct] at h0; simpa using h0

private lemma posSemidef_of_pos_fin1 {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  rw [show (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![c] by
    ext i j; fin_cases i; fin_cases j; simp]
  exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; simpa using hc

/-- On `k = n = m = 1`, `L = ![![2]]`, `F = 0`, `μ_p = ![1]`, `y = ![0]`, and `Σ_p = Σ_ℓ = 1`,
pushing `(N(μ_p, Σ_p)).prod (N(y, Σ_ℓ))` forward by `pertOptSample` yields
`N(![1 / 2], ![![1 / 4]])`, which differs from `N(L μ_p, Σ_p) = N(![2], 1)` and satisfies
`L X ~ N(μ_p, Σ_p)`. -/
theorem erratum_pert_bef_opt_prior_mean :
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μp : Fin 1 → ℝ := ![(1 : ℝ)]
    let y : Fin 1 → ℝ := ![(0 : ℝ)]
    let Sp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let step3 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ WithLp.toLp 2 ((Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F)⁻¹ *ᵥ
        ((Lᵀ * Sp⁻¹) *ᵥ p.1.ofLp + (Fᵀ * Sl⁻¹) *ᵥ p.2.ofLp))
    let μOut := multivariateGaussian (WithLp.toLp 2 ![(1 / 2 : ℝ)]) (Matrix.of ![![(1 / 4 : ℝ)]])
    LinearMap.ker (Matrix.mulVecLin L) = ⊥ ∧ Sp.PosDef ∧ Sl.PosDef ∧
      ((multivariateGaussian (WithLp.toLp 2 μp) Sp).prod
          (multivariateGaussian (WithLp.toLp 2 y) Sl)).map step3 = μOut ∧
      μOut ≠ multivariateGaussian (WithLp.toLp 2 (L *ᵥ μp)) Sp ∧
      μOut.map (fun x ↦ WithLp.toLp 2 (L *ᵥ x.ofLp)) =
        multivariateGaussian (WithLp.toLp 2 μp) Sp := by
  intro L F μp y Sp Sl step3 μOut
  have hInv4 : (Matrix.of ![![(4 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of ![![(1 / 4 : ℝ)]] := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hmat : Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F = Matrix.of ![![(4 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [L, F, Sp, Matrix.mul_apply]; norm_num
  have hstep3_eq : step3 = ((1 / 2 : ℝ) • ·) ∘ Prod.fst := by
    funext p; ext i; fin_cases i; dsimp [step3]; rw [hmat, hInv4]
    simp [L, F, Sp, Matrix.mulVec, dotProduct]; ring
  have hPSD_1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hPSD_out := posSemidef_of_pos_fin1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hmap_out : ((multivariateGaussian (WithLp.toLp 2 μp) Sp).prod
      (multivariateGaussian (WithLp.toLp 2 y) Sl)).map step3 = μOut := by
    rw [hstep3_eq, ← Measure.map_map (measurable_const_smul _) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    apply Measure.ext_of_charFun; funext t
    rw [MeasureTheory.charFun_map_smul, charFun_multivariateGaussian hPSD_1,
      charFun_multivariateGaussian hPSD_out]
    congr 1; simp [μp, PiLp.inner_apply, dotProduct, Matrix.mulVec]; ring
  have hne : μOut ≠ multivariateGaussian (WithLp.toLp 2 (L *ᵥ μp)) Sp := fun heq ↦ by
    have hint := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, x ∂ν) heq
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hint
    have h0 := congrFun (congrArg WithLp.ofLp hint) 0
    simp [L, μp, Matrix.mulVec, dotProduct] at h0; norm_num at h0
  have hrepair : μOut.map (fun x ↦ WithLp.toLp 2 (L *ᵥ x.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 μp) Sp := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (L *ᵥ x.ofLp)) = ((2 : ℝ) • ·) from
      by funext x; ext i; fin_cases i; simp [L, Matrix.mulVec, dotProduct]]
    apply Measure.ext_of_charFun; funext t
    rw [MeasureTheory.charFun_map_smul, charFun_multivariateGaussian hPSD_out,
      charFun_multivariateGaussian hPSD_1]
    congr 1; simp [μp, PiLp.inner_apply, dotProduct, Matrix.mulVec]; ring
  exact ⟨ker_two_fin1, Matrix.PosDef.one, Matrix.PosDef.one, hmap_out, hne, hrepair⟩

/-- With invertible forward operator `F = 1`, `L = ![![2]]`, `μ_p = ![1]`, `y = ![0]`, and
`Σ_p = Σ_ℓ = 1`, `pertOptSample` produces `N(![2 / 5], ![![1 / 5]])` (the posterior under
`L X ~ N(μ_p, Σ_p)`), which differs from the posterior `N(![1], ![![1 / 2]])` induced by the prior
`X ~ N(L μ_p, Σ_p)`. -/
theorem erratum_pert_bef_opt_posterior_invertible :
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μp : Fin 1 → ℝ := ![(1 : ℝ)]
    let y : Fin 1 → ℝ := ![(0 : ℝ)]
    let Sp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let step3 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ WithLp.toLp 2 ((Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F)⁻¹ *ᵥ
        ((Lᵀ * Sp⁻¹) *ᵥ p.1.ofLp + (Fᵀ * Sl⁻¹) *ᵥ p.2.ofLp))
    let μStep3 := multivariateGaussian (WithLp.toLp 2 ![(2 / 5 : ℝ)]) (Matrix.of ![![(1 / 5 : ℝ)]])
    let μProsePost := multivariateGaussian
      (WithLp.toLp 2 ((Sp⁻¹ + Fᵀ * Sl⁻¹ * F)⁻¹ *ᵥ (Sp⁻¹ *ᵥ (L *ᵥ μp) + (Fᵀ * Sl⁻¹) *ᵥ y)))
      (Sp⁻¹ + Fᵀ * Sl⁻¹ * F)⁻¹
    F.PosDef ∧ LinearMap.ker (Matrix.mulVecLin L) = ⊥ ∧
      ((multivariateGaussian (WithLp.toLp 2 μp) Sp).prod
          (multivariateGaussian (WithLp.toLp 2 y) Sl)).map step3 = μStep3 ∧
      μStep3 ≠ μProsePost := by
  intro L F μp y Sp Sl step3 μStep3 μProsePost
  have hInv5 : (Matrix.of ![![(5 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of ![![(1 / 5 : ℝ)]] := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hInv2 : (Matrix.of ![![(2 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of ![![(1 / 2 : ℝ)]] := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hmat5 : Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F = Matrix.of ![![(5 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [L, F, Sp, Sl, Matrix.mul_apply]; norm_num
  have hstep3_eq : step3 =
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 + p.2) ∘
        Prod.map ((2 / 5 : ℝ) • ·) ((1 / 5 : ℝ) • ·) := by
    funext p; ext i; fin_cases i; dsimp [step3]; rw [hmat5, hInv5]
    simp [L, F, Sp, Sl, Matrix.mulVec, dotProduct]; ring
  have hPSD_1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hPSD_5 := posSemidef_of_pos_fin1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hmap_out : ((multivariateGaussian (WithLp.toLp 2 μp) Sp).prod
      (multivariateGaussian (WithLp.toLp 2 y) Sl)).map step3 = μStep3 := by
    rw [hstep3_eq,
      ← Measure.map_map (by fun_prop)
        ((measurable_const_smul _).prodMap (measurable_const_smul _)),
      ← Measure.map_prod_map _ _ (measurable_const_smul _) (measurable_const_smul _)]
    have : IsProbabilityMeasure
        ((multivariateGaussian (WithLp.toLp 2 μp) Sp).map ((2 / 5 : ℝ) • ·)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr
        inferInstance
    have : IsProbabilityMeasure
        ((multivariateGaussian (WithLp.toLp 2 y) Sl).map ((1 / 5 : ℝ) • ·)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr
        inferInstance
    apply Measure.ext_of_charFun; funext t
    rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, MeasureTheory.charFun_map_smul,
      MeasureTheory.charFun_map_smul, charFun_multivariateGaussian hPSD_1,
      charFun_multivariateGaussian hPSD_1, charFun_multivariateGaussian hPSD_5, ← Complex.exp_add]
    congr 1; simp [μp, y, PiLp.inner_apply, dotProduct, Matrix.mulVec]; ring
  have hne : μStep3 ≠ μProsePost := fun heq ↦ by
    have hint := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, x ∂ν) heq
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hint
    have hmat2 : Sp⁻¹ + Fᵀ * Sl⁻¹ * F = Matrix.of ![![(2 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j; simp [F, Sp, Sl]; norm_num
    have h0 := congrFun (congrArg WithLp.ofLp hint) 0
    rw [hmat2, hInv2] at h0; simp [L, F, Sp, Sl, μp, y, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  exact ⟨Matrix.PosDef.one, ker_two_fin1, hmap_out, hne⟩

end

end Papers.arxiv_2403_16992

end
