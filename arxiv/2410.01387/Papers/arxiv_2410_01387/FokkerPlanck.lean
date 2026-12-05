module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_01387.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Moments.Variance

/-!
# Feynman–Kac Functional, `FP-GIDP` Structure, and Solutions (`arXiv:2410.01387v1`)

Formalization of Section 4 and Appendix C of `arXiv:2410.01387v1` under standard Lean axioms:
Feynman–Kac trajectory ODEs (`Eq. Fokker-Planck 4`–`6`), `FP-GIDP` reduction &
$\gamma$-independence (`Eq. Fokker-Planck 7`–`8`), constant-coefficient
Gaussian/Fourier/polynomial-CGF propagators (`Eq. Fokker-Planck 9`–`10`), refutation and
sharp repairs for `Eq. Fokker-Planck 11`, and the Appendix C Feynman–Kac expectation generator
identities (`Eq. Feynman-Kac 1`–`3`).
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2410_01387

/-! ### 1. Feynman–Kac Trajectory Functional & ODE (`Eq. Fokker-Planck 4`–`6`) -/

/-- At $t = t_0$, the Feynman–Kac trajectory functional equals `1`. -/
theorem feynmanKacFunctional_self (V f : ℝ → ℝ) (t₀ : ℝ) :
    feynmanKacFunctional V f t₀ t₀ = 1 := by
  simp [feynmanKacFunctional_apply, absorptionAction_apply, sourceResponse_apply]

/-- Derivative of the absorptive action (`Eq. Fokker-Planck 3`):
$\frac{d}{dt}\mathcal{S}_{\eta,I}(t_0, t) = -V(t)$. -/
theorem hasDerivAt_absorptionAction {V : ℝ → ℝ} (hV : Continuous V) (t₀ t : ℝ) :
    HasDerivAt (absorptionAction V t₀) (-V t) t := by
  rw [show absorptionAction V t₀ = fun u ↦ -∫ τ in t₀..u, V τ from
    funext fun u ↦ absorptionAction_def V t₀ u]
  exact (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable t₀ t)
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).neg

/-- ODE for the source response (`Eq. Fokker-Planck 4`):
$\frac{d}{dt}\mathcal{G}(t_0, t) = f(t) - V(t)\mathcal{G}(t_0, t)$. -/
theorem hasDerivAt_sourceResponse {V f : ℝ → ℝ}
    (hV : Continuous V) (hf : Continuous f) (t₀ t : ℝ) :
    HasDerivAt (sourceResponse V f t₀) (f t - V t * sourceResponse V f t₀ t) t := by
  let I : ℝ → ℝ := fun u ↦ ∫ τ in t₀..u, V τ
  have hI : ∀ u, HasDerivAt I (V u) u := fun u ↦ intervalIntegral.integral_hasDerivAt_right
    (hV.intervalIntegrable t₀ u) hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hsr : sourceResponse V f t₀ =
      fun u ↦ Real.exp (-I u) * ∫ s in t₀..u, Real.exp (I s) * f s := by
    ext u; rw [sourceResponse_def]
    have hsplit : ∀ s, -∫ τ in s..u, V τ = -I u + I s := fun s ↦ by
      dsimp [I]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hV.intervalIntegrable (μ := volume) t₀ s) (hV.intervalIntegrable (μ := volume) s u)]
    simp_rw [hsplit, Real.exp_add, mul_assoc, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun s ↦ Real.exp (I s) * f s
  have hg : Continuous g := (Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun u ↦ (hI u).continuousAt)).mul hf
  have hA := (Real.hasDerivAt_exp _).comp t (hI t).neg
  have hB := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [hsr]; refine (hA.mul hB).congr_deriv ?_
  have h1 : Real.exp (-I t) * Real.exp (I t) = 1 := by simp [← Real.exp_add]
  dsimp only [Function.comp_def, g]; linear_combination f t * h1

/-- Trajectory ODE for the Feynman–Kac functional (`Eq. Fokker-Planck 6`):
$\frac{d}{dt}\psi(t_0, t) = f(t) - V(t)\psi(t_0, t)$. -/
theorem hasDerivAt_feynmanKacFunctional {V f : ℝ → ℝ}
    (hV : Continuous V) (hf : Continuous f) (t₀ t : ℝ) :
    HasDerivAt (feynmanKacFunctional V f t₀) (f t - V t * feynmanKacFunctional V f t₀ t) t := by
  rw [show feynmanKacFunctional V f t₀ =
      fun u ↦ Real.exp (absorptionAction V t₀ u) + sourceResponse V f t₀ u from
    funext fun u ↦ feynmanKacFunctional_def V f t₀ u]
  have h1 := (Real.hasDerivAt_exp _).comp t (hasDerivAt_absorptionAction hV t₀ t)
  refine (h1.add (hasDerivAt_sourceResponse hV hf t₀ t)).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

/-! ### 2. Structure of `FP-GIDP(\eta, \gamma)` (`Eq. Fokker-Planck 7`–`8`) -/

private theorem deriv_div_eq_zero_of_proportional {μ σ : ℝ → ℝ → ℝ} {C x t : ℝ}
    (hμ : ∀ y, μ y t = C * σ y t) (hσ : ∀ᶠ y in nhds x, σ y t ≠ 0) :
    deriv (fun y ↦ μ y t / σ y t) x = 0 := by
  have heq : (fun y ↦ μ y t / σ y t) =ᶠ[nhds x] fun _ ↦ C := by
    filter_upwards [hσ] with y hy; rw [hμ y, mul_div_cancel_right₀ C hy]
  rw [heq.deriv_eq, deriv_const]

/-- At $\gamma = 1$ with spatially constant $\sigma(x, t) = \sigma_0(t) \neq 0$, the drift and
$\gamma$-terms combine into $\partial_x(\mu \Psi)$ (`apssamp.tex:403-406`). -/
theorem fpGidpWhiteNoiseOp_gamma_one_homogeneous_sigma
    {μ V Ψ : ℝ → ℝ → ℝ} {σ₀ : ℝ → ℝ} {x t : ℝ} (hσ : σ₀ t ≠ 0)
    (hμ : DifferentiableAt ℝ (fun y ↦ μ y t) x) (hΨ : DifferentiableAt ℝ (fun y ↦ Ψ y t) x) :
    fpGidpWhiteNoiseOp 1 μ (fun _ s ↦ σ₀ s) V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + deriv (fun y ↦ μ y t * Ψ y t) x -
        (σ₀ t ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ Ψ z t) y) x + V x t * Ψ x t := by
  rw [fpGidpWhiteNoiseOp_def, deriv_div_const,
    show (fun y ↦ μ y t * Ψ y t) = (fun y ↦ μ y t) * (fun y ↦ Ψ y t) from rfl, deriv_mul hμ hΨ]
  field_simp; ring

/-- When $\mu(x, t) = C \sigma(x, t)$ near $x$ with $\sigma \neq 0$, `fpGidpWhiteNoiseOp` is
independent of $\gamma$ (`apssamp.tex:415`). -/
theorem fpGidpWhiteNoiseOp_proportional_indep_gamma (γ₁ γ₂ : ℝ)
    {μ σ V Ψ : ℝ → ℝ → ℝ} {C x t : ℝ}
    (hμ : ∀ y, μ y t = C * σ y t) (hσ : ∀ᶠ y in nhds x, σ y t ≠ 0) :
    fpGidpWhiteNoiseOp γ₁ μ σ V Ψ x t = fpGidpWhiteNoiseOp γ₂ μ σ V Ψ x t := by
  rw [fpGidpWhiteNoiseOp_def, fpGidpWhiteNoiseOp_def,
    deriv_div_eq_zero_of_proportional hμ hσ]; ring

/-- When $\mu(x, t) = C \sigma(x, t)$ near $x$ with $\sigma \neq 0$, `fpGidpWhiteNoiseIterOp`
is independent of $\gamma$. -/
theorem fpGidpWhiteNoiseIterOp_proportional_indep_gamma (γ₁ γ₂ : ℝ)
    {μ σ V Ψ : ℝ → ℝ → ℝ} {C x t : ℝ}
    (hμ : ∀ y, μ y t = C * σ y t) (hσ : ∀ᶠ y in nhds x, σ y t ≠ 0) :
    fpGidpWhiteNoiseIterOp γ₁ μ σ V Ψ x t = fpGidpWhiteNoiseIterOp γ₂ μ σ V Ψ x t := by
  rw [fpGidpWhiteNoiseIterOp_def, fpGidpWhiteNoiseIterOp_def,
    deriv_div_eq_zero_of_proportional hμ hσ]; ring

/-- When $\mu(x, t) = C \sigma(x, t)$ near $x$ with $\sigma \neq 0$, `fpGidpPolyOp` is
independent of $\gamma$. -/
theorem fpGidpPolyOp_proportional_indep_gamma (c : ℕ → ℝ) (M : ℕ) (γ₁ γ₂ : ℝ)
    {μ σ V : ℝ → ℝ → ℝ} (Ψ : ℝ → ℝ → ℂ) {C x t : ℝ}
    (hμ : ∀ y, μ y t = C * σ y t) (hσ : ∀ᶠ y in nhds x, σ y t ≠ 0) :
    fpGidpPolyOp c M γ₁ μ σ V Ψ x t = fpGidpPolyOp c M γ₂ μ σ V Ψ x t := by
  rw [fpGidpPolyOp_def, fpGidpPolyOp_def, deriv_div_eq_zero_of_proportional hμ hσ]
  simp only [mul_zero]

/-- For spatially constant $\sigma$, `fpGidpWhiteNoiseIterOp` equals `fpGidpWhiteNoiseOp`. -/
theorem fpGidpWhiteNoiseIterOp_eq_fpGidpWhiteNoiseOp_of_const_sigma
    (γ : ℝ) (μ V Ψ : ℝ → ℝ → ℝ) (σ₀ : ℝ → ℝ) (x t : ℝ) :
    fpGidpWhiteNoiseIterOp γ μ (fun _ s ↦ σ₀ s) V Ψ x t =
      fpGidpWhiteNoiseOp γ μ (fun _ s ↦ σ₀ s) V Ψ x t := by
  rw [fpGidpWhiteNoiseIterOp_def, fpGidpWhiteNoiseOp_def, deriv_const_mul_field]; ring

/-- For differentiable $\sigma$, `fpGidpWhiteNoiseIterOp` and `fpGidpWhiteNoiseOp` differ by
$-\frac{1}{2}\sigma \partial_x\sigma \partial_x\Psi$. -/
theorem fpGidpWhiteNoiseIterOp_sub_fpGidpWhiteNoiseOp
    (γ : ℝ) {μ σ V Ψ : ℝ → ℝ → ℝ} {x t : ℝ} (hσ : DifferentiableAt ℝ (fun y ↦ σ y t) x)
    (hdΨ : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ Ψ z t) y) x) :
    fpGidpWhiteNoiseIterOp γ μ σ V Ψ x t - fpGidpWhiteNoiseOp γ μ σ V Ψ x t =
      -(1 / 2 : ℝ) * σ x t * deriv (fun y ↦ σ y t) x * deriv (fun z ↦ Ψ z t) x := by
  rw [fpGidpWhiteNoiseIterOp_def, fpGidpWhiteNoiseOp_def,
    show (fun y ↦ σ y t * deriv (fun z ↦ Ψ z t) y) =
      (fun y ↦ σ y t) * (fun y ↦ deriv (fun z ↦ Ψ z t) y) from rfl, deriv_mul hσ hdΨ]; ring

/-! ### 3. Homogeneous Constant-Coefficient Solutions (`Eq. Fokker-Planck 9`–`10`) -/

/-- Closed-form constant-coefficient white-noise propagator (`Eq. Fokker-Planck 9` specialized to
$\mathcal{K}_\eta(p) = -p^2/2$). -/
def constCoeffWhiteNoiseSol (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) : ℝ :=
  Real.exp (-(t - t₀) * V₀) / σ₀ * ProbabilityTheory.gaussianPDFReal 0 1
    (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀)

theorem constCoeffWhiteNoiseSol_def (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t =
      Real.exp (-(t - t₀) * V₀) / σ₀ * ProbabilityTheory.gaussianPDFReal 0 1
        (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀) := by
  rw [constCoeffWhiteNoiseSol]

@[simp, grind =] theorem constCoeffWhiteNoiseSol_apply (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t =
      Real.exp (-(t - t₀) * V₀) / σ₀ * ProbabilityTheory.gaussianPDFReal 0 1
        (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀) :=
  constCoeffWhiteNoiseSol_def x₀ t₀ μ₀ σ₀ V₀ x t

/-- General constant-coefficient Fourier propagator (`Eq. Fokker-Planck 9`):
$\Psi(x,t) = \frac{e^{-(t-t_0)V_0}}{\sigma_0}\int_{\mathbb{R}}
e^{ip z_x + (t-t_0)\mathcal{K}_\eta(p)}\frac{dp}{2\pi}$. -/
def constCoeffFourierSol (Kη : ℝ → ℂ) (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) : ℂ :=
  ((Real.exp (-(t - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ *
    ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ x t : ℂ) +
      ((t - t₀ : ℝ) : ℂ) * Kη p)

theorem constCoeffFourierSol_def (Kη : ℝ → ℂ) (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    constCoeffFourierSol Kη x₀ t₀ μ₀ σ₀ V₀ x t =
      ((Real.exp (-(t - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ x t : ℂ) +
          ((t - t₀ : ℝ) : ℂ) * Kη p) := by rw [constCoeffFourierSol]

@[simp, grind =] theorem constCoeffFourierSol_apply (Kη : ℝ → ℂ) (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    constCoeffFourierSol Kη x₀ t₀ μ₀ σ₀ V₀ x t =
      ((Real.exp (-(t - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ x t : ℂ) +
          ((t - t₀ : ℝ) : ℂ) * Kη p) :=
  constCoeffFourierSol_def Kη x₀ t₀ μ₀ σ₀ V₀ x t

private theorem gaussian_fourier_integral_eq (z τ : ℝ) (hτ : 0 < τ) :
    ((2 * (Real.pi : ℂ))⁻¹ * ∫ p : ℝ, Complex.exp
        (Complex.I * (p : ℂ) * (z : ℂ) + (τ : ℂ) * (-(p : ℂ) ^ 2 / 2))) =
      ((ProbabilityTheory.gaussianPDFReal 0 1 (z / Real.sqrt τ) / Real.sqrt τ : ℝ) : ℂ) := by
  let b : ℂ := ((τ / 2 : ℝ) : ℂ)
  have hfn : (fun p : ℝ ↦ Complex.exp
      (Complex.I * (p : ℂ) * (z : ℂ) + (τ : ℂ) * (-(p : ℂ) ^ 2 / 2))) =
      fun p : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * (p : ℂ)) * Complex.exp (-b * (p : ℂ) ^ 2) := by
    ext p; rw [← Complex.exp_add]; congr 1; simp only [b]; push_cast; ring
  rw [hfn, fourierIntegral_gaussian (by simpa [b] using half_pos hτ) (z : ℂ)]
  have hcpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi / τ) : ℝ) : ℂ) := by
    rw [show ((Real.pi : ℂ) / b) = ((Real.pi / (τ / 2) : ℝ) : ℂ) by simp [b], show (1 / 2 : ℂ) =
      ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 2; ring
  have hexp : Complex.exp (-(z : ℂ) ^ 2 / (4 * b)) =
      ((Real.exp (-(z / Real.sqrt τ) ^ 2 / 2) : ℝ) : ℂ) := by
    have hr : -(z ^ 2 / (4 * (τ / 2))) = -(z / Real.sqrt τ) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hτ.le]; field_simp [hτ.ne']; norm_num
    rw [Complex.ofReal_exp]; congr 1; simp only [b, ← hr]; push_cast; ring
  rw [hcpow, hexp]; norm_cast
  rw [ProbabilityTheory.gaussianPDFReal_def, Real.sqrt_div (by positivity),
    show (2 * Real.pi)⁻¹ = (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ by rw [Real.sq_sqrt (by positivity)]]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hτ).ne']

/-- Equivalence between `constCoeffWhiteNoiseSol` and `constCoeffFourierSol` with
$\mathcal{K}_\eta(p) = -p^2/2$ (`Eq. Fokker-Planck 9`). -/
theorem constCoeffWhiteNoiseSol_eq_constCoeffFourierSol
    (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) (ht : t₀ < t) :
    (constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t : ℂ) =
      constCoeffFourierSol (fun p ↦ -(p : ℂ) ^ 2 / 2) x₀ t₀ μ₀ σ₀ V₀ x t := by
  rw [constCoeffWhiteNoiseSol_def, constCoeffFourierSol_def, mul_assoc,
    gaussian_fourier_integral_eq (bmRescaledZ x₀ t₀ μ₀ σ₀ x t) (t - t₀) (sub_pos.mpr ht)]
  push_cast; ring

/-- Equivalence between `constCoeffWhiteNoiseSol` and the real Fourier cosine integral
(`Eq. Fokker-Planck 9`). -/
theorem constCoeffWhiteNoiseSol_eq_fourier_real
    (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) (ht : t₀ < t) :
    constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t =
      Real.exp (-(t - t₀) * V₀) / σ₀ * (2 * Real.pi)⁻¹ *
        ∫ p : ℝ, Real.cos (p * bmRescaledZ x₀ t₀ μ₀ σ₀ x t) *
          Real.exp (-(t - t₀) * p ^ 2 / 2) := by
  have hc := congrArg Complex.re
    (constCoeffWhiteNoiseSol_eq_constCoeffFourierSol x₀ t₀ μ₀ σ₀ V₀ x t ht)
  rw [Complex.ofReal_re, constCoeffFourierSol_def] at hc
  let z := bmRescaledZ x₀ t₀ μ₀ σ₀ x t; let τ := t - t₀
  have hint : Integrable (fun p : ℝ ↦ Complex.exp
      (Complex.I * (p : ℂ) * (z : ℂ) + (τ : ℂ) * (-(p : ℂ) ^ 2 / 2))) := by
    exact (integrable_cexp_quadratic (b := ((τ / 2 : ℝ) : ℂ))
      (by simpa [τ] using half_pos (sub_pos.mpr ht)) (Complex.I * (z : ℂ)) 0).congr
      (ae_of_all _ fun p ↦ congrArg Complex.exp (by push_cast; ring))
  have hre : RCLike.re (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) +
      (τ : ℂ) * (-(p : ℂ) ^ 2 / 2))) =
      ∫ p : ℝ, Real.cos (p * z) * Real.exp (-τ * p ^ 2 / 2) := by
    rw [← integral_re hint]; congr 1 with p
    rw [show Complex.I * (p : ℂ) * (z : ℂ) + (τ : ℂ) * (-(p : ℂ) ^ 2 / 2) =
        ((-τ * p ^ 2 / 2 : ℝ) : ℂ) + ((p * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add_mul_I]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero]; ring
  have hcoeff : ((Real.exp (-τ * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ =
      (((Real.exp (-τ * V₀) / σ₀ * (2 * Real.pi)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
  rw [hc, mul_assoc, ← mul_assoc, hcoeff, Complex.re_ofReal_mul]; exact congrArg _ hre

private theorem constCoeffWhiteNoiseSol_formula (x₀ t₀ μ₀ σ₀ V₀ y s : ℝ)
    (hs : t₀ < s) (hσ : σ₀ ≠ 0) :
    constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ y s =
      (σ₀ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s - t₀) * V₀) * (Real.sqrt (s - t₀))⁻¹ *
        Real.exp (-((y - x₀ - μ₀ * (s - t₀)) ^ 2 / (2 * σ₀ ^ 2 * (s - t₀)))) := by
  rw [constCoeffWhiteNoiseSol_def, ProbabilityTheory.gaussianPDFReal_def, bmRescaledZ_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hτ : 0 < s - t₀ := sub_pos.mpr hs
  rw [show -(((y - x₀ - μ₀ * (s - t₀)) / σ₀ / Real.sqrt (s - t₀)) ^ 2) / 2 =
      -((y - x₀ - μ₀ * (s - t₀)) ^ 2 / (2 * σ₀ ^ 2 * (s - t₀))) by
    rw [div_pow, div_pow, Real.sq_sqrt hτ.le]; field_simp [hσ, hτ.ne'], mul_inv]; ring

private theorem constCoeffWhiteNoiseSol_hasDerivAt_x (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ)
    (ht : t₀ < t) (hσ : σ₀ ≠ 0) :
    HasDerivAt (fun y ↦ constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ y t)
      (constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t *
        (-(x - x₀ - μ₀ * (t - t₀)) / (σ₀ ^ 2 * (t - t₀)))) x := by
  let τ := t - t₀
  let C : ℝ := (σ₀ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ * V₀) * (Real.sqrt τ)⁻¹
  have heq : ∀ y, constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ y t =
      C * Real.exp (-((y - x₀ - μ₀ * τ) ^ 2 / (2 * σ₀ ^ 2 * τ))) := fun y ↦
    constCoeffWhiteNoiseSol_formula x₀ t₀ μ₀ σ₀ V₀ y t ht hσ
  have harg : HasDerivAt (fun y ↦ -((y - x₀ - μ₀ * τ) ^ 2 / (2 * σ₀ ^ 2 * τ)))
      (-(x - x₀ - μ₀ * τ) / (σ₀ ^ 2 * τ)) x := by
    refine (((((hasDerivAt_id' x).sub_const x₀).sub_const (μ₀ * τ)).pow 2).div_const
      (2 * σ₀ ^ 2 * τ)).neg.congr_deriv ?_
    norm_num; field_simp [hσ, (sub_pos.mpr ht).ne']; ring
  exact ((((Real.hasDerivAt_exp _).comp x harg).const_mul C).congr_of_eventuallyEq
    (Filter.Eventually.of_forall heq)).congr_deriv (by rw [heq x]; ring)

private theorem constCoeffWhiteNoiseSol_hasDerivAt_xx (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ)
    (ht : t₀ < t) (hσ : σ₀ ≠ 0) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ z t) y)
      (constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t *
        ((x - x₀ - μ₀ * (t - t₀)) ^ 2 / (σ₀ ^ 4 * (t - t₀) ^ 2) - (σ₀ ^ 2 * (t - t₀))⁻¹)) x := by
  rw [show (fun y ↦ deriv (fun z ↦ constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ z t) y) =
      fun y ↦ constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ y t *
        (-(y - x₀ - μ₀ * (t - t₀)) / (σ₀ ^ 2 * (t - t₀))) from
    funext fun y ↦ (constCoeffWhiteNoiseSol_hasDerivAt_x x₀ t₀ μ₀ σ₀ V₀ y t ht hσ).deriv]
  have hlin : HasDerivAt (fun y ↦ -(y - x₀ - μ₀ * (t - t₀)) / (σ₀ ^ 2 * (t - t₀)))
      (-(σ₀ ^ 2 * (t - t₀))⁻¹) x := ((((hasDerivAt_id' x).sub_const x₀).sub_const
    (μ₀ * (t - t₀))).neg.div_const (σ₀ ^ 2 * (t - t₀))).congr_deriv (by ring)
  refine ((constCoeffWhiteNoiseSol_hasDerivAt_x x₀ t₀ μ₀ σ₀ V₀ x t ht hσ).mul hlin).congr_deriv ?_
  field_simp [hσ, (sub_pos.mpr ht).ne']; ring

private theorem constCoeffWhiteNoiseSol_hasDerivAt_t (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ)
    (ht : t₀ < t) (hσ : σ₀ ≠ 0) :
    HasDerivAt (fun s ↦ constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x s)
      (constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀ x t *
        (-V₀ - (2 * (t - t₀))⁻¹ + μ₀ * (x - x₀ - μ₀ * (t - t₀)) / (σ₀ ^ 2 * (t - t₀)) +
          (x - x₀ - μ₀ * (t - t₀)) ^ 2 / (2 * σ₀ ^ 2 * (t - t₀) ^ 2))) t := by
  let C : ℝ := (σ₀ * Real.sqrt (2 * Real.pi))⁻¹
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have hsub : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
  have he1 : HasDerivAt (fun s ↦ Real.exp (-(s - t₀) * V₀)) ((-V₀) * Real.exp (-(t - t₀) * V₀))
      t := ((Real.hasDerivAt_exp _).comp t (hsub.neg.mul_const V₀)).congr_deriv (by simp; ring)
  have hsq : HasDerivAt (fun s ↦ (Real.sqrt (s - t₀))⁻¹)
      (-(2 * (t - t₀) * Real.sqrt (t - t₀))⁻¹) t := by
    refine (((Real.hasDerivAt_sqrt hτ.ne').comp t hsub).inv
      (Real.sqrt_pos.mpr hτ).ne').congr_deriv ?_
    dsimp; field_simp [(Real.sqrt_pos.mpr hτ).ne']; rw [Real.sq_sqrt hτ.le]
  have hq : HasDerivAt (fun s ↦ -((x - x₀ - μ₀ * (s - t₀)) ^ 2 / (2 * σ₀ ^ 2 * (s - t₀))))
      (μ₀ * (x - x₀ - μ₀ * (t - t₀)) / (σ₀ ^ 2 * (t - t₀)) +
        (x - x₀ - μ₀ * (t - t₀)) ^ 2 / (2 * σ₀ ^ 2 * (t - t₀) ^ 2)) t := by
    refine (((((hasDerivAt_const t (x - x₀)).sub (hsub.const_mul μ₀)).pow 2).div
      (hsub.const_mul (2 * σ₀ ^ 2)) (by positivity)).neg).congr_deriv ?_
    dsimp; field_simp [hσ, hτ.ne']; ring
  refine ((((he1.const_mul C).mul hsq).mul ((Real.hasDerivAt_exp _).comp t hq))
    |>.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs ↦ ?_)).congr_deriv ?_
  · rw [constCoeffWhiteNoiseSol_formula x₀ t₀ μ₀ σ₀ V₀ x s hs hσ]; rfl
  · rw [constCoeffWhiteNoiseSol_formula x₀ t₀ μ₀ σ₀ V₀ x t ht hσ]
    dsimp only [C, Pi.mul_apply, Function.comp_def]
    field_simp [hσ, hτ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring

/-- The constant-coefficient white-noise propagator `constCoeffWhiteNoiseSol` satisfies
`fpGidpWhiteNoiseOp ... = 0` (`Eq. Fokker-Planck 9`). -/
theorem fpGidpWhiteNoiseOp_constCoeffWhiteNoiseSol
    (γ x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) (ht : t₀ < t) (hσ : 0 < σ₀) :
    fpGidpWhiteNoiseOp γ (fun _ _ ↦ μ₀) (fun _ _ ↦ σ₀) (fun _ _ ↦ V₀)
      (constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ V₀) x t = 0 := by
  rw [fpGidpWhiteNoiseOp_def,
    (constCoeffWhiteNoiseSol_hasDerivAt_t x₀ t₀ μ₀ σ₀ V₀ x t ht hσ.ne').deriv,
    (constCoeffWhiteNoiseSol_hasDerivAt_x x₀ t₀ μ₀ σ₀ V₀ x t ht hσ.ne').deriv,
    (constCoeffWhiteNoiseSol_hasDerivAt_xx x₀ t₀ μ₀ σ₀ V₀ x t ht hσ.ne').deriv, deriv_const]
  field_simp [hσ.ne', (sub_pos.mpr ht).ne']; ring

private theorem sigmaDerivIter_const_mul (σ : ℝ → ℝ → ℝ) (t : ℝ) (A : ℂ) (n : ℕ) (g : ℝ → ℂ)
    (x : ℝ) : sigmaDerivIter σ t n (fun z ↦ A * g z) x = A * sigmaDerivIter σ t n g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [sigmaDerivIter_succ]
    rw [show sigmaDerivIter σ t n (fun z ↦ A * g z) = fun z ↦ A * sigmaDerivIter σ t n g z from
      funext ih, deriv_const_mul_field]; ring

private theorem poly_exp_bound (r t₀ t δ s : ℝ) (hs : s ∈ Metric.ball t δ) :
    Real.exp ((s - t₀) * r) ≤ Real.exp ((t - δ - t₀) * r) + Real.exp ((t + δ - t₀) * r) := by
  have hdist := abs_lt.mp (Metric.mem_ball.mp hs)
  rcases le_total 0 r with hr | hr
  · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by nlinarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)

private theorem poly_pow_le {k M : ℕ} (hk : k ≤ max M 1) (p : ℝ) :
    |p| ^ k ≤ (1 + |p|) ^ (max M 1) :=
  (pow_le_pow_left₀ (abs_nonneg p) (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg p)) hk)

private theorem polyCGF_continuous (c : ℕ → ℝ) (M : ℕ) : Continuous (polyCGF c M) := by
  rw [show polyCGF c M = fun p : ℝ ↦ ∑ n ∈ Finset.Icc 1 M,
    (c n : ℂ) * (Complex.I * (p : ℂ)) ^ n / (n.factorial : ℂ) from funext (polyCGF_def c M)]
  fun_prop

private theorem polyCGF_norm_le (c : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    ‖polyCGF c M p‖ ≤ (∑ n ∈ Finset.Icc 1 M, |c n| / (n.factorial : ℝ)) *
      (1 + |p|) ^ (max M 1) := by
  rw [polyCGF_def]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, mul_div_right_comm]
  gcongr; exact poly_pow_le ((Finset.mem_Icc.mp hn).2.trans (le_max_left M 1)) p

private theorem poly_fourier_integrable {c : ℕ → ℝ} {M : ℕ} {t₀ t δ s : ℝ} {B : ℝ → ℝ}
    (hB : Integrable B) (hs : s ∈ Metric.ball t δ)
    (hB_eq : ∀ p, B p = (1 + |p|) ^ (max M 1) * (Real.exp ((t - δ - t₀) * (polyCGF c M p).re) +
      Real.exp ((t + δ - t₀) * (polyCGF c M p).re))) {g : ℝ → ℂ} (hg : Continuous g) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ p : ℝ, ‖g p‖ ≤ C * (1 + |p|) ^ (max M 1)) (E : ℝ → ℂ)
    (hE : Continuous E) (hEnorm : ∀ p, ‖E p‖ = Real.exp ((s - t₀) * (polyCGF c M p).re)) :
    Integrable (fun p ↦ g p * E p) :=
  (hB.const_mul C).mono' (hg.mul hE).aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [norm_mul, hEnorm, hB_eq p]
    exact (mul_le_mul (hbound p) (poly_exp_bound _ t₀ t δ s hs) (Real.exp_nonneg _)
      (mul_nonneg hC (by positivity))).trans_eq (by ring))

private theorem poly_fourier_sigmaDerivIter (c : ℕ → ℝ) (M : ℕ) (x₀ t₀ μ₀ σ₀ t δ : ℝ)
    (hσ : σ₀ ≠ 0) (hδ : 0 < δ) (hB_int : Integrable (fun p : ℝ ↦ (1 + |p|) ^ (max M 1) *
      (Real.exp ((t - δ - t₀) * (polyCGF c M p).re) +
        Real.exp ((t + δ - t₀) * (polyCGF c M p).re)))) :
    ∀ n ≤ max M 1, ∀ y : ℝ, sigmaDerivIter (fun _ _ ↦ σ₀) t n (fun z ↦ ∫ p : ℝ, Complex.exp
      (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ z t : ℂ) +
        ((t - t₀ : ℝ) : ℂ) * polyCGF c M p)) y =
      ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ n * Complex.exp (Complex.I * (p : ℂ) *
        (bmRescaledZ x₀ t₀ μ₀ σ₀ y t : ℂ) + ((t - t₀ : ℝ) : ℂ) * polyCGF c M p) := by
  let K := polyCGF c M; have hK_cont := polyCGF_continuous c M
  let E : ℝ → ℝ → ℂ := fun z p ↦ Complex.exp
    (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ z t : ℂ) + ((t - t₀ : ℝ) : ℂ) * K p)
  have hE_cont : ∀ z, Continuous (E z) := fun z ↦ by dsimp [E]; fun_prop
  have hE_norm : ∀ z p, ‖E z p‖ = Real.exp ((t - t₀) * (K p).re) := fun z p ↦ by
    dsimp [E]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  intro n; induction n with
  | zero => intro _ y; simp
  | succ n ih =>
    intro hn y; have hn' := Nat.le_of_succ_le hn
    have hint_n : ∀ z, Integrable (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ n * E z p) := fun z ↦
      poly_fourier_integrable hB_int (Metric.mem_ball_self hδ) (fun _ ↦ rfl) (by fun_prop) 1
        zero_le_one (fun p ↦ by simpa using poly_pow_le hn' p) (E z) (hE_cont z) (hE_norm z)
    have hderiv_E : ∀ z p : ℝ, HasDerivAt (fun w ↦ (Complex.I * (p : ℂ)) ^ n * E w p)
        ((Complex.I * (p : ℂ)) ^ (n + 1) / (σ₀ : ℂ) * E z p) z := fun z p ↦ by
      have hr : HasDerivAt (fun w ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ w t) σ₀⁻¹ z := by
        simp_rw [bmRescaledZ_def]
        exact ((((hasDerivAt_id' z).sub_const x₀).sub_const (μ₀ * (t - t₀))).div_const
          σ₀).congr_deriv (by ring)
      refine (((Complex.hasDerivAt_exp _).comp z ((hr.ofReal_comp.const_mul (Complex.I *
        (p : ℂ))).add_const (((t - t₀ : ℝ) : ℂ) * K p))).const_mul ((Complex.I * (p : ℂ)) ^
          n)).congr_deriv (by dsimp [E]; push_cast; ring)
    have hdom : HasDerivAt (fun z ↦ ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ n * E z p)
        (∫ p : ℝ, (Complex.I * (p : ℂ)) ^ (n + 1) / (σ₀ : ℂ) * E y p) y :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
        (Filter.Eventually.of_forall fun z ↦ (hint_n z).aestronglyMeasurable) (hint_n y)
        (((Continuous.div_const (by fun_prop) _).mul (hE_cont y)).aestronglyMeasurable)
        (ae_of_all _ fun p z _ ↦ by
          rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hE_norm, div_eq_mul_inv,
            mul_comm (|p| ^ _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (poly_pow_le hn p) (poly_exp_bound _ t₀ t
            δ t (Metric.mem_ball_self hδ)) (Real.exp_nonneg _) (by positivity))
            (inv_nonneg.mpr (abs_nonneg _)))
        (hB_int.const_mul |σ₀|⁻¹) (ae_of_all _ fun p z _ ↦ hderiv_E z p)).2
    rw [sigmaDerivIter_succ, show sigmaDerivIter (fun _ _ ↦ σ₀) t n (fun z ↦ ∫ p : ℝ, E z p) =
        fun z ↦ ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ n * E z p from funext (ih hn'),
      hdom.deriv, ← integral_const_mul]
    congr 1 with p; dsimp only [E, K]; field_simp [Complex.ofReal_ne_zero.mpr hσ]

/-- The Fourier integral solution `constCoeffFourierSol` with `polyCGF c M` satisfies
`fpGidpPolyOp ... = 0` (`Eq. Fokker-Planck 9`). -/
theorem fpGidpPolyOp_constCoeffFourierSol
    (c : ℕ → ℝ) (M : ℕ) (γ x₀ t₀ μ₀ σ₀ V₀ x t δ : ℝ) (hσ : σ₀ ≠ 0) (hδ : 0 < δ)
    (hint_lo : Integrable (fun p : ℝ ↦
      (1 + |p|) ^ (max M 1) * Real.exp ((t - δ - t₀) * (polyCGF c M p).re)))
    (hint_hi : Integrable (fun p : ℝ ↦
      (1 + |p|) ^ (max M 1) * Real.exp ((t + δ - t₀) * (polyCGF c M p).re))) :
    fpGidpPolyOp c M γ (fun _ _ ↦ μ₀) (fun _ _ ↦ σ₀) (fun _ _ ↦ V₀)
      (constCoeffFourierSol (polyCGF c M) x₀ t₀ μ₀ σ₀ V₀) x t = 0 := by
  let K := polyCGF c M; have hK_cont := polyCGF_continuous c M
  let E : ℝ → ℝ → ℝ → ℂ := fun y s p ↦ Complex.exp
    (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ y s : ℂ) + ((s - t₀ : ℝ) : ℂ) * K p)
  let B : ℝ → ℝ := fun p ↦ (1 + |p|) ^ (max M 1) *
    (Real.exp ((t - δ - t₀) * (K p).re) + Real.exp ((t + δ - t₀) * (K p).re))
  have hB_int : Integrable B := (hint_lo.add hint_hi).congr
    (ae_of_all _ fun p ↦ by simp only [Pi.add_apply, B, K]; ring)
  have hE_cont : ∀ y s, Continuous (E y s) := fun y s ↦ by dsimp [E]; fun_prop
  have hE_norm : ∀ y s p, ‖E y s p‖ = Real.exp ((s - t₀) * (K p).re) := fun y s p ↦ by
    dsimp [E]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  let CK : ℝ := ∑ n ∈ Finset.Icc 1 M, |c n| / (n.factorial : ℝ)
  have hCK : 0 ≤ CK := Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hKlin_le : ∀ p : ℝ, ‖K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)‖ ≤
      (CK + |μ₀ / σ₀|) * (1 + |p|) ^ (max M 1) := fun p ↦ by
    have hlin : ‖Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)‖ ≤
        |μ₀ / σ₀| * (1 + |p|) ^ max M 1 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |p|]
      exact mul_le_mul_of_nonneg_left
        (by simpa using poly_pow_le (le_max_right M 1) p) (abs_nonneg _)
    exact (norm_sub_le _ _).trans
      ((add_le_add (polyCGF_norm_le c M p) hlin).trans_eq (by dsimp [CK]; ring))
  have hE_int : ∀ s ∈ Metric.ball t δ, Integrable (E x s) := fun s hs ↦ by
    simpa only [one_mul] using poly_fourier_integrable hB_int hs (fun _ ↦ rfl)
      (g := fun _ ↦ (1 : ℂ)) continuous_const 1 zero_le_one
      (fun p ↦ by
        simpa only [norm_one, one_mul] using one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg p)))
      (E x s) (hE_cont x s) (hE_norm x s)
  have hpow_int : ∀ k ≤ max M 1, Integrable (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ k * E x t p) :=
    fun k hk ↦ poly_fourier_integrable hB_int (Metric.mem_ball_self hδ) (fun _ ↦ rfl)
      (by fun_prop) 1 zero_le_one (fun p ↦ by simpa using poly_pow_le hk p)
      (E x t) (hE_cont x t) (hE_norm x t)
  have hdt_int : HasDerivAt (fun u ↦ ∫ p : ℝ, E x u p)
      (∫ p : ℝ, (K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)) * E x t p) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s p ↦
        (K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)) * E x s p)
      (Metric.ball_mem_nhds t hδ)
      (Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun s _ ↦ (hE_cont x s).aestronglyMeasurable⟩)
      (hE_int t (Metric.mem_ball_self hδ))
      (((hK_cont.sub (by fun_prop)).mul (hE_cont x t)).aestronglyMeasurable)
      (ae_of_all _ fun p s hs ↦ by
        rw [norm_mul, hE_norm]
        exact (mul_le_mul (hKlin_le p) (poly_exp_bound _ t₀ t δ s hs) (Real.exp_nonneg _)
          (by positivity)).trans_eq (by dsimp [B]; ring))
      (hB_int.const_mul (CK + |μ₀ / σ₀|)) (ae_of_all _ fun p s _ ↦ ?_)).2
    have hr : HasDerivAt (fun u ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ x u) (-(μ₀ / σ₀)) s := by
      simp_rw [bmRescaledZ_def]; exact (((hasDerivAt_const s (x - x₀)).sub
        (((hasDerivAt_id' s).sub_const t₀).const_mul μ₀)).div_const σ₀).congr_deriv (by ring)
    refine ((Complex.hasDerivAt_exp _).comp s ((hr.ofReal_comp.const_mul (Complex.I *
      (p : ℂ))).add (((hasDerivAt_id' s).sub_const t₀).ofReal_comp.mul_const (K p)))).congr_deriv
      (by dsimp [E]; push_cast; ring)
  let A : ℂ := ((Real.exp (-(t - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹
  have hdt_full : HasDerivAt (fun u ↦ constCoeffFourierSol K x₀ t₀ μ₀ σ₀ V₀ x u)
      (A * ((-V₀ : ℂ) * (∫ p : ℝ, E x t p) +
        ∫ p : ℝ, (K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)) * E x t p)) t := by
    rw [show (fun u ↦ constCoeffFourierSol K x₀ t₀ μ₀ σ₀ V₀ x u) = fun u ↦ ((Real.exp
        (-(u - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ * ∫ p : ℝ, E x u p from
      funext fun u ↦ constCoeffFourierSol_def K x₀ t₀ μ₀ σ₀ V₀ x u]
    have hr : HasDerivAt (fun u ↦ Real.exp (-(u - t₀) * V₀) / σ₀)
        ((-V₀) * (Real.exp (-(t - t₀) * V₀) / σ₀)) t :=
      (((Real.hasDerivAt_exp _).comp t (by simpa using
        (((hasDerivAt_id' t).sub_const t₀).neg).mul_const V₀)).div_const σ₀).congr_deriv (by ring)
    exact ((hr.ofReal_comp.mul_const (2 * (Real.pi : ℂ))⁻¹).congr_deriv (show _ = (-V₀ : ℂ) * A
      by dsimp [A]; push_cast; ring) |>.mul hdt_int).congr_deriv (by dsimp only [A]; ring)
  have hsdi := poly_fourier_sigmaDerivIter c M x₀ t₀ μ₀ σ₀ t δ hσ hδ hB_int
  have hfun : (fun y ↦ constCoeffFourierSol K x₀ t₀ μ₀ σ₀ V₀ y t) =
      fun y ↦ A * ∫ p : ℝ, E y t p := funext fun y ↦ constCoeffFourierSol_def K x₀ t₀ μ₀ σ₀ V₀ y t
  have hdx_sol : deriv (fun y ↦ constCoeffFourierSol K x₀ t₀ μ₀ σ₀ V₀ y t) x =
      A * ((σ₀ : ℂ)⁻¹ * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ 1 * E x t p) := by
    have h1 := hsdi 1 (le_max_right M 1) x; rw [sigmaDerivIter_succ, sigmaDerivIter_zero] at h1
    change (σ₀ : ℂ) * deriv (fun y ↦ ∫ p : ℝ, E y t p) x =
      ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ 1 * E x t p at h1
    rw [hfun, deriv_const_mul_field, ← h1]; congr 1; field_simp [Complex.ofReal_ne_zero.mpr hσ]
  have hsum : (∑ n ∈ Finset.Icc 1 M, ((c n / (n.factorial : ℝ) : ℝ) : ℂ) *
      sigmaDerivIter (fun _ _ ↦ σ₀) t n
        (fun y ↦ constCoeffFourierSol K x₀ t₀ μ₀ σ₀ V₀ y t) x) = A * ∫ p : ℝ, K p * E x t p := by
    trans A * ∑ n ∈ Finset.Icc 1 M, ∫ p : ℝ,
        ((c n / (n.factorial : ℝ) : ℝ) : ℂ) * ((Complex.I * (p : ℂ)) ^ n * E x t p)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hfun, sigmaDerivIter_const_mul, hsdi n ((Finset.mem_Icc.mp hn).2.trans
        (le_max_left M 1)) x, mul_left_comm, ← integral_const_mul]
    · rw [← integral_finsetSum _ fun n hn ↦
        (hpow_int n ((Finset.mem_Icc.mp hn).2.trans (le_max_left M 1))).const_mul _]
      congr 2 with p; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
      dsimp [K]; rw [polyCGF_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
  have hK_split : (∫ p : ℝ, (K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)) * E x t p) =
      (∫ p : ℝ, K p * E x t p) -
        ((μ₀ / σ₀ : ℝ) : ℂ) * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ 1 * E x t p := by
    rw [show (fun p : ℝ ↦ (K p - Complex.I * (p : ℂ) * ((μ₀ / σ₀ : ℝ) : ℂ)) * E x t p) =
        fun p ↦ K p * E x t p - ((μ₀ / σ₀ : ℝ) : ℂ) * ((Complex.I * (p : ℂ)) ^ 1 * E x t p)
        from funext fun p ↦ by rw [pow_one]; ring,
      integral_sub (poly_fourier_integrable hB_int (Metric.mem_ball_self hδ) (fun _ ↦ rfl)
        hK_cont CK hCK (polyCGF_norm_le c M) (E x t) (hE_cont x t) (hE_norm x t))
        ((hpow_int 1 (le_max_right M 1)).const_mul _), integral_const_mul]
  rw [fpGidpPolyOp_def, hdt_full.deriv, hK_split, hdx_sol, hsum, congrFun hfun x]
  simp only [deriv_const, mul_zero, add_zero]; push_cast; ring

/-- Scale-invariant form of the constant-coefficient propagator (`Eq. Fokker-Planck 10` and
`Eq. STS path integral 13`–`14`). -/
theorem constCoeffFourierSol_scaleInvariant {ι : Type*}
    (Kη : (ι → ℝ) → ℝ → ℂ) (lam ν : ι → ℝ) (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ)
    (hscale : ∀ p : ℝ, ((t - t₀ : ℝ) : ℂ) * Kη lam p =
      Kη (fun l ↦ (t - t₀) ^ (ν l) * lam l) p) :
    constCoeffFourierSol (Kη lam) x₀ t₀ μ₀ σ₀ V₀ x t =
      ((Real.exp (-(t - t₀) * V₀) / σ₀ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (bmRescaledZ x₀ t₀ μ₀ σ₀ x t : ℂ) +
          Kη (fun l ↦ (t - t₀) ^ (ν l) * lam l) p) := by
  rw [constCoeffFourierSol_def]; simp_rw [hscale]

/-! ### 4. Note: Disproof and Sharp Repairs for `Eq. Fokker-Planck 11` (`apssamp.tex:431-443`) -/

/-- Literal white-noise candidate from `Eq. Fokker-Planck 11` specialized to geometric Brownian
motion $\mu(x) = \mu_0 x$, $\sigma(x) = \sigma_0 x$ on $x > 0$. -/
def eqFP11WhiteNoiseCand (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) : ℝ :=
  Real.exp (-(t - t₀) * V₀) / (σ₀ * x) * ProbabilityTheory.gaussianPDFReal 0 1
    (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀)

theorem eqFP11WhiteNoiseCand_def (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    eqFP11WhiteNoiseCand x₀ t₀ μ₀ σ₀ V₀ x t =
      Real.exp (-(t - t₀) * V₀) / (σ₀ * x) * ProbabilityTheory.gaussianPDFReal 0 1
        (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀) := by
  rw [eqFP11WhiteNoiseCand]

@[simp, grind =] theorem eqFP11WhiteNoiseCand_apply (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    eqFP11WhiteNoiseCand x₀ t₀ μ₀ σ₀ V₀ x t =
      Real.exp (-(t - t₀) * V₀) / (σ₀ * x) * ProbabilityTheory.gaussianPDFReal 0 1
        (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) / Real.sqrt (t - t₀) :=
  eqFP11WhiteNoiseCand_def x₀ t₀ μ₀ σ₀ V₀ x t

private theorem eqFP11WhiteNoiseCand_eq_inv_mul_constCoeff (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) :
    eqFP11WhiteNoiseCand x₀ t₀ μ₀ σ₀ V₀ x t =
      x⁻¹ * constCoeffWhiteNoiseSol (Real.log x₀) t₀ μ₀ σ₀ V₀ (Real.log x) t := by
  rw [eqFP11WhiteNoiseCand_def, constCoeffWhiteNoiseSol_def, gbmRescaledW_def, bmRescaledZ_def]
  ring

private theorem eqFP11WhiteNoiseCand_derivs_at_one (γ : ℝ) :
    fpGidpWhiteNoiseOp γ (fun x _ ↦ x) (fun x _ ↦ x) (fun _ _ ↦ 0)
        (eqFP11WhiteNoiseCand 1 0 1 1 0) 1 1 = -(ProbabilityTheory.gaussianPDFReal 0 1 (-1)) / 2 ∧
    fpGidpWhiteNoiseIterOp γ (fun x _ ↦ x) (fun x _ ↦ x) (fun _ _ ↦ 0)
        (eqFP11WhiteNoiseCand 1 0 1 1 0) 1 1 =
      -(ProbabilityTheory.gaussianPDFReal 0 1 (-1)) / 2 := by
  let U := constCoeffWhiteNoiseSol 0 0 1 1 0; let Ψ := eqFP11WhiteNoiseCand 1 0 1 1 0
  have hΨ_eq : ∀ y s, Ψ y s = y⁻¹ * U (Real.log y) s := fun y s ↦ by
    simpa only [Ψ, U, Real.log_one] using eqFP11WhiteNoiseCand_eq_inv_mul_constCoeff 1 0 1 1 0 y s
  have hU01 : U 0 1 = ProbabilityTheory.gaussianPDFReal 0 1 (-1) := by simp [U]
  have hΨ_t : deriv (fun s ↦ Ψ 1 s) 1 = -ProbabilityTheory.gaussianPDFReal 0 1 (-1) := by
    rw [show (fun s ↦ Ψ 1 s) = fun s ↦ U 0 s from
        funext fun s ↦ by rw [hΨ_eq, inv_one, one_mul, Real.log_one],
      (constCoeffWhiteNoiseSol_hasDerivAt_t 0 0 1 1 0 0 1 zero_lt_one one_ne_zero).deriv]
    change U 0 1 * _ = _; rw [hU01]; norm_num
  have hU_x : ∀ y, HasDerivAt (fun z ↦ U z 1) (U y 1 * (1 - y)) y := fun y ↦
    (constCoeffWhiteNoiseSol_hasDerivAt_x 0 0 1 1 0 y 1 zero_lt_one one_ne_zero).congr_deriv
      (by ring)
  have hΨ_x_nhds : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun z ↦ Ψ z 1)
      (y⁻¹ * (y⁻¹ * (U (Real.log y) 1 * (1 - Real.log y))) +
        (-(y ^ 2)⁻¹) * U (Real.log y) 1) y := fun y hy ↦ by
    have hy0 := (Set.mem_Ioi.mp hy).ne'
    exact (((hasDerivAt_inv hy0).mul ((hU_x (Real.log y)).comp y (Real.hasDerivAt_log hy0)))
      |>.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        by dsimp only [Pi.mul_apply, Function.comp_def]; exact hΨ_eq z 1)
  have hΨ_x_one : deriv (fun y ↦ Ψ y 1) 1 = 0 := by
    simpa [Real.log_one] using (hΨ_x_nhds 1 zero_lt_one).deriv
  have hΨ_xx_hd : HasDerivAt (fun y ↦ deriv (fun z ↦ Ψ z 1) y)
      (-ProbabilityTheory.gaussianPDFReal 0 1 (-1)) 1 := by
    have hlog : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hU_xx : HasDerivAt (fun y ↦ U y 1 * (1 - y)) 0 0 :=
      ((hU_x 0).mul ((hasDerivAt_const 0 1).sub (hasDerivAt_id' 0))).congr_deriv (by simp)
    have hdiff_in : HasDerivAt (fun y ↦ U (Real.log y) 1 * (1 - Real.log y) - U (Real.log y) 1)
        (-ProbabilityTheory.gaussianPDFReal 0 1 (-1)) 1 := by
      refine (((Real.log_one.symm ▸ hU_xx).comp 1 hlog).sub
        ((hU_x (Real.log 1)).comp 1 hlog)).congr_deriv ?_; simp [hU01]
    have hev : (fun y ↦ deriv (fun z ↦ Ψ z 1) y) =ᶠ[nhds 1]
        fun y ↦ (y ^ 2)⁻¹ * (U (Real.log y) 1 * (1 - Real.log y) - U (Real.log y) 1) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with y hy
      rw [(hΨ_x_nhds y hy).deriv]; field_simp [hy.ne']; ring
    have hpow2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹) (-2 : ℝ) 1 :=
      (((hasDerivAt_id' 1).pow 2).inv (by simp)).congr_deriv (by norm_num)
    exact ((hpow2.mul hdiff_in).congr_of_eventuallyEq hev).congr_deriv (by simp [hU01])
  have hgam := deriv_div_eq_zero_of_proportional (μ := fun y _ ↦ y) (σ := fun y _ ↦ y)
    (C := 1) (t := 1) (x := 1) (fun y ↦ (one_mul y).symm)
    ((eventually_gt_nhds zero_lt_one).mono fun _ h ↦ h.ne')
  have hOp : fpGidpWhiteNoiseOp γ (fun x _ ↦ x) (fun x _ ↦ x) (fun _ _ ↦ 0) Ψ 1 1 =
      -(ProbabilityTheory.gaussianPDFReal 0 1 (-1)) / 2 := by
    rw [fpGidpWhiteNoiseOp_def, hΨ_t, hΨ_x_one, hΨ_xx_hd.deriv, hgam]; ring
  have hdiff := fpGidpWhiteNoiseIterOp_sub_fpGidpWhiteNoiseOp γ (μ := fun x _ ↦ x)
    (σ := fun x _ ↦ x) (V := fun _ _ ↦ 0) (Ψ := Ψ) (x := 1) (t := 1) differentiableAt_id
    hΨ_xx_hd.differentiableAt
  rw [hΨ_x_one, mul_zero, sub_eq_zero] at hdiff; exact ⟨hOp, hdiff.trans hOp⟩

/-- Counterexample showing the literal `Eq. Fokker-Planck 11` candidate `eqFP11WhiteNoiseCand`
does not solve `fpGidpWhiteNoiseOp` (`apssamp.tex:434`). -/
theorem eqFP11_not_solution_of_fpGidpWhiteNoiseOp (γ : ℝ) :
    fpGidpWhiteNoiseOp γ (fun x _ ↦ x) (fun x _ ↦ x) (fun _ _ ↦ 0)
      (eqFP11WhiteNoiseCand 1 0 1 1 0) 1 1 ≠ 0 := by
  rw [(eqFP11WhiteNoiseCand_derivs_at_one γ).1]
  linarith [ProbabilityTheory.gaussianPDFReal_pos 0 1 (-1) one_ne_zero]

/-- Counterexample showing the literal `Eq. Fokker-Planck 11` candidate `eqFP11WhiteNoiseCand`
does not solve `fpGidpWhiteNoiseIterOp` (`Eq. Fokker-Planck 7`). -/
theorem eqFP11_not_solution_of_fpGidpWhiteNoiseIterOp (γ : ℝ) :
    fpGidpWhiteNoiseIterOp γ (fun x _ ↦ x) (fun x _ ↦ x) (fun _ _ ↦ 0)
      (eqFP11WhiteNoiseCand 1 0 1 1 0) 1 1 ≠ 0 := by
  rw [(eqFP11WhiteNoiseCand_derivs_at_one γ).2]
  linarith [ProbabilityTheory.gaussianPDFReal_pos 0 1 (-1) one_ne_zero]

private theorem constCoeffWhiteNoiseSol_pde_terms (z₀ t₀ μ₀ σ₀ V₀ w t : ℝ)
    (ht : t₀ < t) (hσ : 0 < σ₀) :
    (∀ v, HasDerivAt (fun z ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ z t)
      (deriv (fun z ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ z t) v) v) ∧
    HasDerivAt (fun z ↦ deriv (fun u ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ u t) z)
      (deriv (fun z ↦ deriv (fun u ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ u t) z) w) w ∧
    HasDerivAt (fun s ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ w s)
      (deriv (fun s ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ w s) t) t ∧
    deriv (fun s ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ w s) t +
      μ₀ * deriv (fun z ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ z t) w - (σ₀ ^ 2 / 2) *
        deriv (fun z ↦ deriv (fun u ↦ constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ u t) z) w +
      V₀ * constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ w t = 0 := by
  refine ⟨fun v ↦ (constCoeffWhiteNoiseSol_hasDerivAt_x
      z₀ t₀ μ₀ σ₀ V₀ v t ht hσ.ne').differentiableAt.hasDerivAt,
    (constCoeffWhiteNoiseSol_hasDerivAt_xx
      z₀ t₀ μ₀ σ₀ V₀ w t ht hσ.ne').differentiableAt.hasDerivAt,
    (constCoeffWhiteNoiseSol_hasDerivAt_t
      z₀ t₀ μ₀ σ₀ V₀ w t ht hσ.ne').differentiableAt.hasDerivAt, ?_⟩
  have hpde := fpGidpWhiteNoiseOp_constCoeffWhiteNoiseSol 0 z₀ t₀ μ₀ σ₀ V₀ w t ht hσ
  rwa [fpGidpWhiteNoiseOp_def, deriv_const, mul_zero, zero_mul, add_zero] at hpde

/-- Sharp repair 1 (`Eq. Fokker-Planck 11`): for $\sigma(x) = \rho_0 \mu(x)$ ($\rho_0 > 0$) and
$y'(x) = \mu(x)^{-1}$, the unscaled pullback $u(x, t) = \rho_0 \Psi_{\text{const}}(y(x), t)$
solves `fpGidpWhiteNoiseIterOp`. -/
theorem unscaledChangeOfVar_solves_fpGidp
    (γ ρ₀ V₀ t₀ x t : ℝ) {μ y : ℝ → ℝ} (hρ : 0 < ρ₀) (ht : t₀ < t)
    (hμ_cont : ContinuousAt μ x) (hμ_ne : μ x ≠ 0)
    (hy : ∀ᶠ ξ in nhds x, HasDerivAt y (μ ξ)⁻¹ ξ) :
    fpGidpWhiteNoiseIterOp γ (fun ξ _ ↦ μ ξ) (fun ξ _ ↦ ρ₀ * μ ξ) (fun _ _ ↦ V₀)
      (fun ξ s ↦ ρ₀ * constCoeffWhiteNoiseSol 0 t₀ 1 ρ₀ V₀ (y ξ) s) x t = 0 := by
  let U := constCoeffWhiteNoiseSol 0 t₀ 1 ρ₀ V₀
  let Ux : ℝ → ℝ := fun v ↦ deriv (fun z ↦ U z t) v
  obtain ⟨hUx, hUxx, hUt, hpde⟩ := constCoeffWhiteNoiseSol_pde_terms 0 t₀ 1 ρ₀ V₀ (y x) t ht hρ
  have hμ_ev : ∀ᶠ ξ in nhds x, μ ξ ≠ 0 := hμ_cont.eventually_ne hμ_ne
  have hdx_ev : ∀ᶠ ξ in nhds x,
      deriv (fun z ↦ ρ₀ * U (y z) t) ξ = ρ₀ * (Ux (y ξ) * (μ ξ)⁻¹) :=
    hy.mono fun ξ hyξ ↦ (((hUx (y ξ)).comp ξ hyξ).const_mul ρ₀).deriv
  have hd2_ev : (fun ξ ↦ (ρ₀ * μ ξ) * deriv (fun z ↦ ρ₀ * U (y z) t) ξ) =ᶠ[nhds x]
      fun ξ ↦ ρ₀ ^ 2 * Ux (y ξ) := by
    filter_upwards [hμ_ev, hdx_ev] with ξ hμξ hdxξ; rw [hdxξ]; field_simp [hμξ]
  have hd2 : deriv (fun ξ ↦ (ρ₀ * μ ξ) * deriv (fun z ↦ ρ₀ * U (y z) t) ξ) x =
      ρ₀ ^ 2 * (deriv Ux (y x) * (μ x)⁻¹) := by
    rw [hd2_ev.deriv_eq]; exact ((hUxx.comp x hy.self_of_nhds).const_mul (ρ₀ ^ 2)).deriv
  have hgam : deriv (fun ξ ↦ μ ξ / (ρ₀ * μ ξ)) x = 0 :=
    deriv_div_eq_zero_of_proportional (μ := fun ξ _ ↦ μ ξ) (σ := fun ξ _ ↦ ρ₀ * μ ξ)
      (C := ρ₀⁻¹) (t := t) (fun ξ ↦ by simp [hρ.ne']) (hμ_ev.mono fun _ h ↦ mul_ne_zero hρ.ne' h)
  have hpde' : ρ₀ * (deriv (fun s ↦ U (y x) s) t + 1 * Ux (y x) - (ρ₀ ^ 2 / 2) * deriv Ux (y x) +
      V₀ * U (y x) t) = 0 := by dsimp only [U, Ux]; rw [hpde, mul_zero]
  rw [fpGidpWhiteNoiseIterOp_def, (hUt.const_mul ρ₀).deriv, hdx_ev.self_of_nhds, hd2, hgam]
  refine Eq.trans ?_ hpde'; field_simp [hμ_ne]; ring

private theorem forwardStratonovich_pullback_zero
    (z₀ t₀ μ₀ σ₀ V₀ x t : ℝ) {μ_fn σ_fn y α : ℝ → ℝ} (ht : t₀ < t) (hσ : 0 < σ₀)
    (hev : ∀ᶠ ξ in nhds x, HasDerivAt y (α ξ) ξ ∧ μ_fn ξ * α ξ = μ₀ ∧ σ_fn ξ * α ξ = σ₀) :
    forwardStratonovichWhiteNoiseOp (fun ξ _ ↦ μ_fn ξ) (fun ξ _ ↦ σ_fn ξ) (fun _ _ ↦ V₀)
      (fun ξ s ↦ α ξ * constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀ (y ξ) s) x t = 0 := by
  let U := constCoeffWhiteNoiseSol z₀ t₀ μ₀ σ₀ V₀
  let Ux : ℝ → ℝ := fun v ↦ deriv (fun z ↦ U z t) v
  obtain ⟨hUx, hUxx, hUt, hpde⟩ := constCoeffWhiteNoiseSol_pde_terms z₀ t₀ μ₀ σ₀ V₀ (y x) t ht hσ
  have hyx := hev.self_of_nhds.1
  have hμΨ_ev : (fun ξ ↦ μ_fn ξ * (α ξ * U (y ξ) t)) =ᶠ[nhds x] fun ξ ↦ μ₀ * U (y ξ) t :=
    hev.mono fun ξ hξ ↦ by dsimp only; rw [← mul_assoc, hξ.2.1]
  have hdμ : deriv (fun ξ ↦ μ_fn ξ * (α ξ * U (y ξ) t)) x = α x * (μ₀ * Ux (y x)) := by
    rw [hμΨ_ev.deriv_eq]; exact ((((hUx (y x)).comp x hyx).const_mul μ₀).deriv).trans (by ring)
  have hσΨ_ev : (fun ξ ↦ σ_fn ξ * (α ξ * U (y ξ) t)) =ᶠ[nhds x] fun ξ ↦ σ₀ * U (y ξ) t :=
    hev.mono fun ξ hξ ↦ by dsimp only; rw [← mul_assoc, hξ.2.2]
  have hdσ_ev : (fun ξ ↦ σ_fn ξ * deriv (fun z ↦ σ_fn z * (α z * U (y z) t)) ξ) =ᶠ[nhds x]
      fun ξ ↦ σ₀ ^ 2 * Ux (y ξ) := by
    filter_upwards [eventually_eventually_nhds.mpr hσΨ_ev, hev] with ξ hξ hξ'
    rw [Filter.EventuallyEq.deriv_eq hξ,
      show deriv (fun z ↦ σ₀ * U (y z) t) ξ = σ₀ * (Ux (y ξ) * α ξ) from
        (((hUx (y ξ)).comp ξ hξ'.1).const_mul σ₀).deriv]
    linear_combination (σ₀ * Ux (y ξ)) * hξ'.2.2
  have hdσ : deriv (fun ξ ↦ σ_fn ξ * deriv (fun z ↦ σ_fn z * (α z * U (y z) t)) ξ) x =
      α x * (σ₀ ^ 2 * deriv Ux (y x)) := by
    rw [hdσ_ev.deriv_eq]; exact (((hUxx.comp x hyx).const_mul (σ₀ ^ 2)).deriv).trans (by ring)
  rw [forwardStratonovichWhiteNoiseOp_def, (hUt.const_mul (α x)).deriv, hdμ, hdσ,
    ← mul_zero (α x), ← hpde]; ring

/-- Sharp repair 2 (`Eq. Fokker-Planck 11`, general case): when $\sigma(x) = \rho_0 \mu(x)$
($\rho_0 > 0$) and $y'(x) = \mu(x)^{-1}$, the $\sigma^{-1}$-normalized `Eq. 11` solution solves
`forwardStratonovichWhiteNoiseOp`. -/
theorem generalChangeOfVar_solves_forwardStratonovichWhiteNoiseOp
    (ρ₀ V₀ t₀ x t : ℝ) {μ y : ℝ → ℝ} (hρ : 0 < ρ₀) (ht : t₀ < t)
    (hμ_cont : ContinuousAt μ x) (hμ_ne : μ x ≠ 0)
    (hy : ∀ᶠ ξ in nhds x, HasDerivAt y (μ ξ)⁻¹ ξ) :
    forwardStratonovichWhiteNoiseOp (fun ξ _ ↦ μ ξ) (fun ξ _ ↦ ρ₀ * μ ξ) (fun _ _ ↦ V₀)
      (fun ξ s ↦ (μ ξ)⁻¹ * constCoeffWhiteNoiseSol 0 t₀ 1 ρ₀ V₀ (y ξ) s) x t = 0 := by
  refine forwardStratonovich_pullback_zero 0 t₀ 1 ρ₀ V₀ x t ht hρ ?_
  filter_upwards [hy, hμ_cont.eventually_ne hμ_ne] with ξ hyξ hμξ
  exact ⟨hyξ, mul_inv_cancel₀ hμξ, by rw [mul_assoc, mul_inv_cancel₀ hμξ, mul_one]⟩

/-- Sharp repair 2 (`Eq. Fokker-Planck 11`, geometric Brownian motion): `eqFP11WhiteNoiseCand`
solves `forwardStratonovichWhiteNoiseOp` for all $x > 0$, $x_0 > 0$, $t > t_0$, $\sigma_0 > 0$. -/
theorem eqFP11_solves_forwardStratonovichWhiteNoiseOp
    (x₀ t₀ μ₀ σ₀ V₀ x t : ℝ) (_hx₀ : 0 < x₀) (hx : 0 < x) (ht : t₀ < t) (hσ : 0 < σ₀) :
    forwardStratonovichWhiteNoiseOp (fun y _ ↦ μ₀ * y) (fun y _ ↦ σ₀ * y)
      (fun _ _ ↦ V₀) (eqFP11WhiteNoiseCand x₀ t₀ μ₀ σ₀ V₀) x t = 0 := by
  rw [funext fun y ↦ funext (eqFP11WhiteNoiseCand_eq_inv_mul_constCoeff x₀ t₀ μ₀ σ₀ V₀ y)]
  refine forwardStratonovich_pullback_zero (Real.log x₀) t₀ μ₀ σ₀ V₀ x t ht hσ ?_
  filter_upwards [eventually_gt_nhds hx] with ξ hξ
  exact ⟨Real.hasDerivAt_log hξ.ne', by simp [hξ.ne'], by simp [hξ.ne']⟩

/-! ### 5. Appendix C: Feynman–Kac Expectation Generator (`Eq. Feynman-Kac 1`–`3`) -/

/-- Derivative of the plane wave $x \mapsto e^{i p x}$ (`apssamp.tex:756`). -/
theorem hasDerivAt_planeWave (p x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))
      (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (x : ℂ))) x :=
  ((Complex.hasDerivAt_exp _).comp x (((hasDerivAt_id' x).ofReal_comp).const_mul
    (Complex.I * (p : ℂ)))).congr_deriv (by simp [mul_comm, mul_assoc])

/-- Plane waves are eigenfunctions of $-i \partial_x$ with eigenvalue $p$ (`apssamp.tex:756`). -/
theorem planeWave_momentum_eigenfunction (p x : ℝ) :
    -Complex.I * deriv (fun y : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) x =
      (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)) := by
  rw [(hasDerivAt_planeWave p x).deriv, ← mul_assoc, ← mul_assoc,
    show -Complex.I * Complex.I = (1 : ℂ) by simp, one_mul]

/-- Iterated spatial derivatives of a plane wave (`apssamp.tex:756`). -/
theorem iteratedDeriv_planeWave (n : ℕ) (p x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) x =
      (Complex.I * (p : ℂ)) ^ n * Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field, (hasDerivAt_planeWave p x).deriv]
    ring

/-- Action of $(\sigma_0 \partial_x)^n$ on a plane wave (`Eq. Feynman-Kac 1`). -/
theorem sigmaDerivIter_const_planeWave (σ₀ t : ℝ) (n : ℕ) (p x : ℝ) :
    sigmaDerivIter (fun _ _ ↦ σ₀) t n
        (fun y : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) x =
      (Complex.I * ((σ₀ * p : ℝ) : ℂ)) ^ n * Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sigmaDerivIter_succ, funext ih, deriv_const_mul_field, (hasDerivAt_planeWave p x).deriv]
    push_cast; ring

/-- With $f \equiv 0$, `feynmanKacFunctional` equals $\exp(-\int_{t_0}^t V(\tau)\,d\tau)$. -/
theorem feynmanKacFunctional_zero_source (V : ℝ → ℝ) (t₀ t : ℝ) :
    feynmanKacFunctional V (fun _ ↦ 0) t₀ t = Real.exp (absorptionAction V t₀ t) := by
  simp [feynmanKacFunctional_apply, sourceResponse_apply]

/-- Linking `Eq. Fokker-Planck 6` to `Eq. Feynman-Kac 3`: `feynmanKacFunctional` times
`constCoeffWhiteNoiseSol` solves the inhomogeneous `FP-GIDP` PDE with source $f(t) P_0(x,t)$. -/
theorem fpGidpWhiteNoiseOp_feynmanKac_propagator
    (γ x₀ t₀ μ₀ σ₀ x t : ℝ) {V f : ℝ → ℝ} (hV : Continuous V) (hf : Continuous f)
    (ht : t₀ < t) (hσ : 0 < σ₀) :
    fpGidpWhiteNoiseOp γ (fun _ _ ↦ μ₀) (fun _ _ ↦ σ₀) (fun _ s ↦ V s)
        (fun y s ↦ feynmanKacFunctional V f t₀ s *
          constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ 0 y s) x t =
      f t * constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ 0 x t := by
  have hψ := hasDerivAt_feynmanKacFunctional hV hf t₀ t
  obtain ⟨_, _, hPt, hpde⟩ := constCoeffWhiteNoiseSol_pde_terms x₀ t₀ μ₀ σ₀ 0 x t ht hσ
  rw [fpGidpWhiteNoiseOp_def, (hψ.fun_mul hPt).deriv]; simp_rw [deriv_const_mul_field]
  rw [deriv_const]; linear_combination feynmanKacFunctional V f t₀ t * hpde

/-- Homogeneous case ($f \equiv 0$) of `Eq. Feynman-Kac 3`. -/
theorem fpGidpWhiteNoiseOp_feynmanKac_zero_source
    (γ x₀ t₀ μ₀ σ₀ x t : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (ht : t₀ < t) (hσ : 0 < σ₀) :
    fpGidpWhiteNoiseOp γ (fun _ _ ↦ μ₀) (fun _ _ ↦ σ₀) (fun _ s ↦ V s)
        (fun y s ↦ feynmanKacFunctional V (fun _ ↦ 0) t₀ s *
          constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ 0 y s) x t = 0 := by
  rw [fpGidpWhiteNoiseOp_feynmanKac_propagator γ x₀ t₀ μ₀ σ₀ x t hV continuous_const ht hσ,
    zero_mul]

/-- Short-time differential expansion (`Eq. Feynman-Kac 1`) at $\varepsilon = 0$. -/
theorem hasDerivAt_feynmanKac_propagator_shift
    (x₀ t₀ μ₀ σ₀ x t : ℝ) {V f : ℝ → ℝ} (hV : Continuous V) (hf : Continuous f)
    (ht : t₀ < t) (hσ : 0 < σ₀) :
    let Ψ : ℝ → ℝ → ℝ := fun y s ↦
      feynmanKacFunctional V f t₀ s * constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ 0 y s
    HasDerivAt (fun ε ↦ Ψ x (t + ε))
      (f t * constCoeffWhiteNoiseSol x₀ t₀ μ₀ σ₀ 0 x t - V t * Ψ x t -
        (μ₀ * deriv (fun y ↦ Ψ y t) x -
          (σ₀ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ Ψ z t) y) x)) 0 := by
  intro Ψ
  obtain ⟨_, _, hPt, _⟩ := constCoeffWhiteNoiseSol_pde_terms x₀ t₀ μ₀ σ₀ 0 x t ht hσ
  have hdt : HasDerivAt (fun s ↦ Ψ x s) (deriv (fun s ↦ Ψ x s) t) (t + 0) := by
    rw [add_zero]; exact ((hasDerivAt_feynmanKacFunctional hV hf t₀ t).fun_mul
      hPt).differentiableAt.hasDerivAt
  have hpde := fpGidpWhiteNoiseOp_feynmanKac_propagator 0 x₀ t₀ μ₀ σ₀ x t hV hf ht hσ
  rw [fpGidpWhiteNoiseOp_def, zero_mul, zero_mul, zero_mul, add_zero] at hpde
  refine (hdt.comp 0 ((hasDerivAt_id' 0).const_add t)).congr_deriv ?_
  dsimp only [Function.comp_def, Ψ]; linear_combination hpde

open ProbabilityTheory Filter

private theorem integral_constCoeffWhiteNoiseSol_mul (z t μ₀ σ₀ ε : ℝ) (hε : 0 < ε)
    (hσ : 0 < σ₀) (g : ℝ → ℝ) :
    (∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * g y) =
      ∫ u : ℝ, gaussianPDFReal 0 1 u * g (z - μ₀ * ε - σ₀ * Real.sqrt ε * u) := by
  have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hb : 0 < σ₀ * Real.sqrt ε := mul_pos hσ (Real.sqrt_pos.mpr hε)
  have hmul := Measure.integral_comp_mul_left (fun y ↦
    gaussianPDFReal 0 1 (y / (σ₀ * Real.sqrt ε)) * g (z - μ₀ * ε - y)) (σ₀ * Real.sqrt ε)
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hb)] at hmul
  rw [← integral_sub_left_eq_self _ volume (z - μ₀ * ε)]
  trans (σ₀ * Real.sqrt ε)⁻¹ *
      ∫ y : ℝ, gaussianPDFReal 0 1 (y / (σ₀ * Real.sqrt ε)) * g (z - μ₀ * ε - y)
  · rw [← integral_const_mul]; congr 1 with y
    simp only [constCoeffWhiteNoiseSol_apply, bmRescaledZ_apply, add_sub_cancel_left,
      mul_zero, Real.exp_zero, one_div]
    rw [show (z - (z - μ₀ * ε - y) - μ₀ * ε) / σ₀ / Real.sqrt ε = y / (σ₀ * Real.sqrt ε) by
      field_simp [hσ.ne', hsq]; ring]; field_simp [hσ.ne', hsq]
  · rw [← hmul]; congr 1 with u; rw [mul_div_cancel_left₀ u hb.ne', mul_assoc]

/-- Short-time Dirac-delta kernel identity (`Eq. Feynman-Kac 2`). -/
theorem tendsto_integral_constCoeffWhiteNoiseSol_mul
    (z t μ₀ σ₀ C : ℝ) (hσ : 0 < σ₀) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bd : ∀ y, |φ y| ≤ C) :
    Tendsto (fun ε ↦ ∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * φ y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ z)) := by
  refine Tendsto.congr' (EventuallyEq.symm (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
    integral_constCoeffWhiteNoiseSol_mul z t μ₀ σ₀ ε hε hσ φ)) ?_
  rw [show φ z = ∫ u : ℝ, gaussianPDFReal 0 1 u * φ z by
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ gaussianPDFReal 0 1 u * C)
    (Eventually.of_forall fun ε ↦ ((measurable_gaussianPDFReal 0 1).mul
      (hφ_cont.measurable.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hφ_bd _) (gaussianPDFReal_nonneg _ _ _))
    ((integrable_gaussianPDFReal 0 1).mul_const C) (Eventually.of_forall fun u ↦ ?_)
  have harg : Continuous fun ε : ℝ ↦ z - μ₀ * ε - σ₀ * Real.sqrt ε * u := by fun_prop
  exact tendsto_const_nhds.mul (hφ_cont.continuousAt.tendsto.comp
    (by simpa using (harg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))

private theorem gaussian_moments_std :
    Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u * u) ∧
    Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u * u ^ 2) ∧
    (∫ u : ℝ, gaussianPDFReal 0 1 u * u = 0) ∧
    (∫ u : ℝ, gaussianPDFReal 0 1 u * u ^ 2 = 1) := by
  have h1 := (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
  have h2 := (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1 h2
  have hi1 : ∫ u : ℝ, gaussianPDFReal 0 1 u * u = 0 := by
    simpa [integral_gaussianReal_eq_integral_smul one_ne_zero] using
      integral_id_gaussianReal (μ := 0) (v := 1)
  have hi2 : ∫ u : ℝ, gaussianPDFReal 0 1 u * u ^ 2 = 1 := by
    simpa [variance_eq_sub (memLp_id_gaussianReal 2),
      integral_gaussianReal_eq_integral_smul one_ne_zero, hi1] using
      variance_id_gaussianReal (μ := 0) (v := 1)
  exact ⟨by simpa only [toReal_gaussianPDF, id_eq, mul_comm] using h1,
    by simpa only [toReal_gaussianPDF, id_eq, mul_comm] using h2, hi1, hi2⟩

private theorem taylor_quad_bound {φ φ' φ'' : ℝ → ℝ}
    (hφ1 : ∀ y, HasDerivAt φ (φ' y) y) (hφ2 : ∀ y, HasDerivAt φ' (φ'' y) y)
    (z δ M : ℝ) (hM : ∀ s ∈ Metric.closedBall (0 : ℝ) |δ|, |φ'' (z + s) - φ'' z| ≤ M) :
    |φ (z + δ) - φ z - φ' z * δ - (1 / 2) * φ'' z * δ ^ 2| ≤ M * δ ^ 2 := by
  let g₁ : ℝ → ℝ := fun s ↦ φ' (z + s) - φ'' z * s
  have hg₁ : ∀ s, HasDerivAt g₁ (φ'' (z + s) - φ'' z) s := fun s ↦ by
    simpa only [g₁, Function.comp_def, id_eq, mul_one] using (((hφ2 (z + s)).comp s
      ((hasDerivAt_id' s).const_add z)).fun_sub ((hasDerivAt_id' s).const_mul (φ'' z))).congr_deriv
      (by simp)
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) |δ| := Metric.mem_closedBall_self (abs_nonneg δ)
  let g₂ : ℝ → ℝ := fun t ↦ φ (z + t) - φ z - φ' z * t - (1 / 2) * φ'' z * t ^ 2
  have hg₂ : ∀ t, HasDerivAt g₂ (g₁ t - g₁ 0) t := fun t ↦ by
    simpa only [g₂, Function.comp_def, id_eq] using (((((hφ1 (z + t)).comp t
      ((hasDerivAt_id' t).const_add z)).fun_sub (hasDerivAt_const t (φ z))).fun_sub
      ((hasDerivAt_id' t).const_mul (φ' z))).fun_sub ((hasDerivAt_pow 2 t).const_mul
      ((1 / 2 : ℝ) * φ'' z))).congr_deriv (by dsimp [g₁]; simp; ring)
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg₂ t).differentiableAt)
    (fun t ht ↦ by
      rw [(hg₂ t).deriv, Real.norm_eq_abs]
      have h1 : |g₁ t - g₁ 0| ≤ M * |t| := by
        simpa [Real.norm_eq_abs, (hg₁ _).deriv] using Convex.norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hg₁ s).differentiableAt) (fun s hs ↦ by
            simpa [Real.norm_eq_abs, (hg₁ s).deriv] using hM s hs) (convex_closedBall 0 |δ|) h0 ht
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht)
        ((abs_nonneg _).trans (hM 0 h0))))
    (convex_closedBall 0 |δ|) h0 (show δ ∈ Metric.closedBall (0 : ℝ) |δ| by simp)
  simpa [g₂, show g₂ 0 = 0 by simp [g₂], Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using hb

/-- Short-time spatial generator expansion (`Eq. Feynman-Kac 1`) for the constant-coefficient
transition kernel. -/
theorem tendsto_shortTime_constCoeff_generator
    (z t μ₀ σ₀ C₂ : ℝ) (hσ : 0 < σ₀) {φ φ' φ'' : ℝ → ℝ}
    (hφ1 : ∀ y, HasDerivAt φ (φ' y) y) (hφ2 : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ''_cont : Continuous φ'') (hφ''_bd : ∀ y, |φ'' y| ≤ C₂) :
    Tendsto (fun ε ↦ ((∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * φ y) - φ z) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-μ₀ * φ' z + (σ₀ ^ 2 / 2) * φ'' z)) := by
  let g := gaussianPDFReal 0 1
  let gu : ℝ → ℝ := fun u ↦ g u * u; let gu2 : ℝ → ℝ := fun u ↦ g u * u ^ 2
  let h : ℝ → ℝ → ℝ := fun ε u ↦ -μ₀ * ε - σ₀ * Real.sqrt ε * u
  let R : ℝ → ℝ := fun δ ↦ φ (z + δ) - φ z - φ' z * δ - (1 / 2) * φ'' z * δ ^ 2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hφ1 y).continuousAt
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hφ''_bd 0)
  have hg_int := integrable_gaussianPDFReal 0 1
  have hR_raw : ∀ M ε u, 0 ≤ M → 0 < ε →
      (∀ s ∈ Metric.closedBall (0 : ℝ) |h ε u|, |φ'' (z + s) - φ'' z| ≤ M) →
      |R (h ε u)| ≤ 2 * M * (μ₀ ^ 2 * ε ^ 2 + σ₀ ^ 2 * ε * u ^ 2) := fun M ε u hM0 hε hM ↦ by
    have hsq : (h ε u) ^ 2 ≤ 2 * (μ₀ ^ 2 * ε ^ 2 + σ₀ ^ 2 * ε * u ^ 2) := by
      have h0 : (h ε u) ^ 2 + (-μ₀ * ε + σ₀ * Real.sqrt ε * u) ^ 2 =
          2 * (μ₀ ^ 2 * ε ^ 2 + σ₀ ^ 2 * (Real.sqrt ε) ^ 2 * u ^ 2) := by dsimp [h]; ring
      rw [Real.sq_sqrt hε.le] at h0; linarith [sq_nonneg (-μ₀ * ε + σ₀ * Real.sqrt ε * u)]
    exact ((taylor_quad_bound hφ1 hφ2 z (h ε u) M hM).trans
      (mul_le_mul_of_nonneg_left hsq hM0)).trans_eq (by ring)
  have hR_le : ∀ M ε u, 0 ≤ M → 0 < ε → ε < 1 →
      (∀ s ∈ Metric.closedBall (0 : ℝ) |h ε u|, |φ'' (z + s) - φ'' z| ≤ M) →
      |R (h ε u)| / ε ≤ M * (2 * (μ₀ ^ 2 + σ₀ ^ 2 * u ^ 2)) := fun M ε u hM0 hε0 hε1 hM ↦ by
    rw [div_le_iff₀ hε0]
    have hεsq : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε0.le hε1.le
    exact ((hR_raw M ε u hM0 hε0 hM).trans (show 2 * M * (μ₀ ^ 2 * ε ^ 2 + σ₀ ^ 2 * ε * u ^ 2) ≤
      2 * M * (μ₀ ^ 2 * ε + σ₀ ^ 2 * ε * u ^ 2) by gcongr)).trans_eq (by ring)
  have hsplit : ∀ ε : ℝ, 0 < ε →
      ((∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * φ y) - φ z) / ε =
        (-μ₀ * φ' z + (σ₀ ^ 2 / 2) * φ'' z) + ε * (μ₀ ^ 2 / 2 * φ'' z) +
          ∫ u : ℝ, g u * (R (h ε u) / ε) := fun ε hε ↦ by
    rw [integral_constCoeffWhiteNoiseSol_mul z t μ₀ σ₀ ε hε hσ φ]
    let a₀ := φ z - μ₀ * ε * φ' z + (1 / 2) * φ'' z * μ₀ ^ 2 * ε ^ 2
    let a₁ := -(φ' z * σ₀ * Real.sqrt ε) + φ'' z * μ₀ * ε * σ₀ * Real.sqrt ε
    let a₂ := (1 / 2) * φ'' z * σ₀ ^ 2 * ε
    have hq1 : Integrable (fun u ↦ a₀ * g u + a₁ * gu u) :=
      (hg_int.const_mul a₀).add (gaussian_moments_std.1.const_mul a₁)
    have hq2 : Integrable (fun u ↦ a₀ * g u + a₁ * gu u + a₂ * gu2 u) :=
      hq1.add (gaussian_moments_std.2.1.const_mul a₂)
    have hR_int : Integrable (fun u ↦ g u * R (h ε u)) :=
      ((hg_int.const_mul (4 * C₂ * μ₀ ^ 2 * ε ^ 2)).add
        (gaussian_moments_std.2.1.const_mul (4 * C₂ * σ₀ ^ 2 * ε))).mono'
        (((measurable_gaussianPDFReal 0 1).mul
          ((by fun_prop : Continuous R).measurable.comp (by fun_prop))).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          exact (mul_le_mul_of_nonneg_left (hR_raw (2 * C₂) ε u (by positivity) hε fun s _ ↦
            (abs_sub _ _).trans (by linarith [hφ''_bd (z + s), hφ''_bd z]))
            (gaussianPDFReal_nonneg _ _ _)).trans_eq (by dsimp [g, gu2]; ring))
    have hfull : (fun u ↦ g u * φ (z - μ₀ * ε - σ₀ * Real.sqrt ε * u)) =
        fun u ↦ (a₀ * g u + a₁ * gu u + a₂ * gu2 u) + g u * R (h ε u) := by
      ext u; rw [show z - μ₀ * ε - σ₀ * Real.sqrt ε * u = z + h ε u by dsimp [h]; ring]
      dsimp [a₀, a₁, a₂, gu, gu2, h, R]; ring_nf; rw [Real.sq_sqrt hε.le]; ring
    rw [hfull, integral_add hq2 hR_int, integral_add hq1 (gaussian_moments_std.2.1.const_mul a₂),
      integral_add (hg_int.const_mul a₀) (gaussian_moments_std.1.const_mul a₁),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      gaussian_moments_std.2.2.1, gaussian_moments_std.2.2.2,
      show (∫ u : ℝ, g u * (R (h ε u) / ε)) = ε⁻¹ * ∫ u : ℝ, g u * R (h ε u) by
        rw [← integral_const_mul]; congr 1 with u; ring]
    dsimp [a₀, a₁, a₂]; field_simp [hε.ne']; ring
  refine Tendsto.congr' (EventuallyEq.symm (eventually_of_mem self_mem_nhdsWithin hsplit)) ?_
  have hlin : Tendsto (fun ε : ℝ ↦ (-μ₀ * φ' z + (σ₀ ^ 2 / 2) * φ'' z) +
      ε * (μ₀ ^ 2 / 2 * φ'' z)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-μ₀ * φ' z + (σ₀ ^ 2 / 2) * φ'' z)) := by
    simpa using ((((continuous_id' (X := ℝ)).mul_const _).const_add _).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  suffices h0 : Tendsto (fun ε ↦ ∫ u : ℝ, g u * (R (h ε u) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ : ℝ, (0 : ℝ))) by
    rw [integral_zero] at h0; simpa only [add_zero] using hlin.add h0
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ (4 * C₂ * μ₀ ^ 2) * g u + (4 * C₂ * σ₀ ^ 2) * gu2 u)
    (Eventually.of_forall fun ε ↦ ((measurable_gaussianPDFReal 0 1).mul (((by fun_prop :
      Continuous R).measurable.comp (by fun_prop)).div_const ε)).aestronglyMeasurable)
    ?_ ((hg_int.const_mul _).add (gaussian_moments_std.2.1.const_mul _))
    (Eventually.of_forall fun u ↦ ?_)
  · filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with ε ⟨hε0, hε1⟩
    refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε0,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    exact (mul_le_mul_of_nonneg_left (hR_le (2 * C₂) ε u (by positivity) hε0 hε1 fun s _ ↦
      (abs_sub _ _).trans (by linarith [hφ''_bd (z + s), hφ''_bd z]))
      (gaussianPDFReal_nonneg 0 1 u)).trans_eq (by dsimp [g, gu2]; ring)
  · rw [Metric.tendsto_nhds]; intro η₀ hη₀
    let B := g u * (2 * (μ₀ ^ 2 + σ₀ ^ 2 * u ^ 2)) + 1
    have hB : 0 < B := by have := gaussianPDFReal_nonneg 0 1 u; positivity
    let η := η₀ / (2 * B); have hη : 0 < η := div_pos hη₀ (by positivity)
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp (hφ''_cont.continuousAt (x := z)) η hη
    have hh_lim : Tendsto (fun ε ↦ h ε u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [h] using ((by fun_prop : Continuous fun ε : ℝ ↦ h ε u).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)),
      hh_lim.eventually (Metric.ball_mem_nhds 0 hr)] with ε ⟨hε0, hε1⟩ hhr
    rw [Real.dist_eq, sub_zero, abs_mul, abs_div, abs_of_pos hε0,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    have hM : ∀ s ∈ Metric.closedBall (0 : ℝ) |h ε u|, |φ'' (z + s) - φ'' z| ≤ η := fun s hs ↦ by
      have h1 : |s| ≤ |h ε u| := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hs
      have h2 : |h ε u| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hhr
      simpa [Real.dist_eq] using (hcont (by simpa [Real.dist_eq] using h1.trans_lt h2)).le
    have hbound : g u * (|R (h ε u)| / ε) ≤ η * (g u * (2 * (μ₀ ^ 2 + σ₀ ^ 2 * u ^ 2))) :=
      (mul_le_mul_of_nonneg_left (hR_le η ε u hη.le hε0 hε1 hM)
        (gaussianPDFReal_nonneg 0 1 u)).trans_eq (by ring)
    have hηB : η * (g u * (2 * (μ₀ ^ 2 + σ₀ ^ 2 * u ^ 2))) + η = η₀ / 2 := by
      simpa [η, B, mul_add] using show η * B = η₀ / 2 by dsimp [η]; field_simp [hB.ne']
    change g u * (|R (h ε u)| / ε) < η₀; linarith

/-- Full short-time Feynman–Kac expectation generator (`Eq. Feynman-Kac 1`). -/
theorem tendsto_shortTime_feynmanKac_generator
    (z t μ₀ σ₀ C₂ : ℝ) (hσ : 0 < σ₀) {V f φ φ' φ'' : ℝ → ℝ}
    (hV : Continuous V) (hf : Continuous f)
    (hφ1 : ∀ y, HasDerivAt φ (φ' y) y) (hφ2 : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ''_cont : Continuous φ'') (hφ''_bd : ∀ y, |φ'' y| ≤ C₂) :
    Tendsto (fun ε ↦ (feynmanKacFunctional V f t (t + ε) *
        (∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * φ y) - φ z) / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (f t * φ z - V t * φ z - (μ₀ * φ' z - (σ₀ ^ 2 / 2) * φ'' z))) := by
  let I : ℝ → ℝ := fun ε ↦ ∫ y : ℝ, constCoeffWhiteNoiseSol y t μ₀ σ₀ 0 z (t + ε) * φ y
  have hgen := tendsto_shortTime_constCoeff_generator z t μ₀ σ₀ C₂ hσ hφ1 hφ2 hφ''_cont hφ''_bd
  have hI_lim : Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ z)) := by
    refine Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
        dsimp only; rw [mul_div_cancel₀ _ hε.ne']; ring :
        (fun ε ↦ φ z + ε * ((I ε - φ z) / ε)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] I) ?_
    simpa [I] using tendsto_const_nhds.add
      (((continuous_id.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).mul hgen)
  have hψ_shift : HasDerivAt (fun ε ↦ feynmanKacFunctional V f t (t + ε)) (f t - V t) 0 := by
    have h0 : HasDerivAt (feynmanKacFunctional V f t) (f t - V t * 1) (t + 0) := by
      simpa only [add_zero, feynmanKacFunctional_self] using
        hasDerivAt_feynmanKacFunctional hV hf t t
    simpa only [mul_one, Function.comp_def] using h0.comp 0 ((hasDerivAt_id' 0).const_add t)
  have hψ_slope : Tendsto (fun ε ↦ (feynmanKacFunctional V f t (t + ε) - 1) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t - V t)) := by
    simpa [slope, feynmanKacFunctional_self, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
      hψ_shift.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hε ↦ ne_of_gt hε)
  rw [show (fun ε ↦ (feynmanKacFunctional V f t (t + ε) * I ε - φ z) / ε) = fun ε ↦
      ((feynmanKacFunctional V f t (t + ε) - 1) / ε) * I ε + (I ε - φ z) / ε from
    funext fun ε ↦ by ring]
  convert (hψ_slope.mul hI_lim).add hgen using 2; ring

end Papers.arxiv_2410_01387
