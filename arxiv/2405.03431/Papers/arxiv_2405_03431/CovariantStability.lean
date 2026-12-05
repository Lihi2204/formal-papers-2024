module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.GlobalStability
public import Papers.arxiv_2405_03431.NumericsAndScaling
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Covariant FLRW Global Stability and Unconditional Subcritical Witness

Connects Theorem 1 (`thm_main` in `GlobalStability`) back to the original covariant relativistic
Euler variables $(\rho, u^0, u^1)$ on $-dt^2 + t^{2\alpha} \delta_{ij} dx^i dx^j$ (`\eqref{Euler}`,
`\eqref{spacetimemetric}`) via
`isCovariantBarotropicEulerFLRW_of_isExactEulerSolution`, and provides an unconditional concrete
non-vacuity witness `thm_main_nonvacuous_witness` at $(\alpha, K) = (9/10, 1/6)$ with sinusoidal
initial data $v_0(x) = \varepsilon_0 \sin x$, $L_0(x) = 0$.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set
open scoped ContDiff

/-- Theorem 1 (`\label{thm-main}` of `arXiv:2405.03431v1`, `fluid_instabilities.tex:296-309`) in
original covariant FLRW variables $(\rho, u^0, u^1)$ on $-dt^2 + t^{2\alpha}\delta_{ij}dx^idx^j$:
for every $\delta > 0$, sufficiently small $2\pi$-periodic $H^5$ initial perturbations $(v_0, L_0)$
launch a global classical solution $(\rho, u^0, u^1)$ satisfying `IsCovariantBarotropicEulerFLRW`
(positivity $\rho > 0$, Lorentz normalization $-(u^0)^2 + t^{2\alpha}(u^1)^2 = -1$, right-hand
time derivatives at $t = 1$ and classical derivatives on $[1, \infty)$), initial data match at
$t = 1$, and the Theorem 1 decay rates
$\|(v(t), L(t))\|_{(2)} \le C_{H^2} t^{-\alpha(1 - 3K)/2 + \delta}$ and
$|\overline{v}(t)| \le C_{\mathrm{mean}} t^{-\alpha(1 - 3K) + \delta}$. -/
theorem thm_main_exact_covariant {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hgap : 2 / 3 < (1 - K) * α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε C_H2 C_mean : ℝ), 0 < ε ∧ 0 < C_H2 ∧ 0 < C_mean ∧
      ∀ {v₀ L₀ : ℝ → ℝ}, IsPeriodicSobolev 5 v₀ → IsPeriodicSobolev 5 L₀ →
        |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ < ε →
        ∃ (ρ u0 u1 : ℝ → ℝ → ℝ),
          IsCovariantBarotropicEulerFLRW α K ρ u0 u1 ∧
          (fun x ↦ expansionNormVel α 1 (u0 1 x) (u1 1 x)) = v₀ ∧
          (fun x ↦ expansionNormLogRho α K 1 (ρ 1 x)) = L₀ ∧
          (∀ t > 1, ∀ x : ℝ,
            u0 t x * deriv (fun s ↦ ρ s x) t + u1 t x * deriv (ρ t) x +
              (1 + K) * ρ t x *
                (deriv (fun s ↦ u0 s x) t + deriv (u1 t) x + (3 * α / t) * u0 t x) = 0 ∧
            (1 + K) * ρ t x * (u0 t x * deriv (fun s ↦ u1 s x) t + u1 t x * deriv (u1 t) x +
              (2 * α / t) * u0 t x * u1 t x) + K * ((t ^ (-2 * α) + u1 t x ^ 2) * deriv (ρ t) x +
              u0 t x * u1 t x * deriv (fun s ↦ ρ s x) t) = 0) ∧
          ∀ t ≥ 1,
            perturbationH2Norm (fun x ↦ expansionNormVel α t (u0 t x) (u1 t x))
              (fun x ↦ expansionNormLogRho α K t (ρ t x)) ≤
              C_H2 * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
            |periodicMean2Pi (fun x ↦ expansionNormVel α t (u0 t x) (u1 t x))| ≤
              C_mean * t ^ (-α * (1 - 3 * K) + δ) := by
  obtain ⟨ε, C_H2, C_mean, hε, hCH2, hCmean, hmain⟩ := thm_main hα₀ hα₁ hK₀ hK₁ hgap hδ
  refine ⟨ε, C_H2, C_mean, hε, hCH2, hCmean, fun {v₀ L₀} hv₀ hL₀ hsmall ↦ ?_⟩
  obtain ⟨v, L, hv1, hL1, hex, hreg, hdecay⟩ := hmain hv₀ hL₀ hsmall
  obtain ⟨hcov, hrec⟩ := isCovariantBarotropicEulerFLRW_of_isExactEulerSolution
    hK₀.le (by linarith) hex
    (fun t ht ↦ ((hreg t ht).1.of_le (by norm_num)).differentiable_one)
    (fun t ht ↦ ((hreg t ht).2.of_le (by norm_num)).differentiable_one)
  refine ⟨_, _, _, hcov, ?_, ?_,
    fun t ht x ↦ covariant_euler_deriv_of_gt_one hcov ht x, fun t ht ↦ ?_⟩
  · ext x; rw [(hrec 1 le_rfl x).1, hv1]
  · ext x; rw [(hrec 1 le_rfl x).2, hL1]
  · have hv_eq : (fun x ↦ expansionNormVel α t ((1 - v t x ^ 2) ^ (-(1 / 2 : ℝ)))
        (t ^ (-α) * v t x * (1 - v t x ^ 2) ^ (-(1 / 2 : ℝ)))) = v t :=
      funext fun x ↦ (hrec t ht x).1
    have hL_eq : (fun x ↦ expansionNormLogRho α K t
        (t ^ (-(3 * α * (1 + K))) * Real.exp (L t x))) = L t :=
      funext fun x ↦ (hrec t ht x).2
    rw [hv_eq, hL_eq]
    exact hdecay t ht

/-- Unconditional non-vacuity witness for Theorem 1 at the paper's subcritical
benchmark parameter $(\alpha, K) = (9 / 10, 1 / 6)$ with $\delta = 1 / 100$: exhibits explicit
non-zero sinusoidal initial data $v_0(x) = \varepsilon_0 \sin x$, $L_0(x) = 0$ satisfying all
hypotheses of `thm_main` and `thm_main_exact_covariant`, launching a nontrivial global classical
solution with strictly negative decay exponents `-43 / 200` and `-11 / 25`. -/
theorem thm_main_nonvacuous_witness :
    ∃ (ε₀ C_H2 C_mean : ℝ) (ρ u0 u1 : ℝ → ℝ → ℝ),
      0 < ε₀ ∧ 0 < C_H2 ∧ 0 < C_mean ∧
      IsInStableFluidRegion (9 / 10) (1 / 6) ∧
      IsCovariantBarotropicEulerFLRW (9 / 10) (1 / 6) ρ u0 u1 ∧
      (fun x ↦ expansionNormVel (9 / 10) 1 (u0 1 x) (u1 1 x)) = sinusoidalInitVel ε₀ ∧
      (fun x ↦ expansionNormLogRho (9 / 10) (1 / 6) 1 (ρ 1 x)) = sinusoidalInitLogRho ∧
      (∀ t ≥ 1,
        perturbationH2Norm (fun x ↦ expansionNormVel (9 / 10) t (u0 t x) (u1 t x))
          (fun x ↦ expansionNormLogRho (9 / 10) (1 / 6) t (ρ t x)) ≤
          C_H2 * t ^ (-(43 / 200 : ℝ)) ∧
        |periodicMean2Pi (fun x ↦ expansionNormVel (9 / 10) t (u0 t x) (u1 t x))| ≤
          C_mean * t ^ (-(11 / 25 : ℝ))) := by
  have hbench := benchmark_stable_param
  obtain ⟨ε, C_H2, C_mean, hε, hCH2, hCmean, hcov_main⟩ :=
    thm_main_exact_covariant (α := 9 / 10) (K := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (δ := 1 / 100)
      (by norm_num)
  set ε₀ : ℝ := min (1 / 4) (ε / (8 * Real.sqrt Real.pi))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hv₀_sob : IsPeriodicSobolev 5 (sinusoidalInitVel ε₀) :=
    isPeriodicSobolev_of_contDiff 5 (periodic_sinusoidalInitVel ε₀)
      ((contDiff_sinusoidalInitVel ε₀).of_le le_top)
  have hL₀_sob : IsPeriodicSobolev 5 sinusoidalInitLogRho :=
    isPeriodicSobolev_of_contDiff 5 periodic_sinusoidalInitLogRho
      (contDiff_sinusoidalInitLogRho.of_le le_top)
  have hsmall : |periodicMean2Pi (sinusoidalInitVel ε₀)| +
      perturbationH2Norm (sinusoidalInitVel ε₀) sinusoidalInitLogRho < ε := by
    rw [periodicMean2Pi_sinusoidalInitVel, abs_zero, zero_add, perturbationH2Norm_sinusoidalInit,
      abs_of_pos hε₀]
    have h1 : ε₀ ≤ ε / (8 * Real.sqrt Real.pi) := min_le_right _ _
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hmul : 2 * Real.sqrt Real.pi * ε₀ ≤ ε / 4 := by
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.sqrt Real.pi)
      refine h2.trans_eq ?_
      field_simp [hpi_pos.ne']
      ring
    linarith
  obtain ⟨ρ, u0, u1, hcov, hv1, hL1, _, hdecay⟩ :=
    hcov_main hv₀_sob hL₀_sob hsmall
  refine ⟨ε₀, C_H2, C_mean, ρ, u0, u1, hε₀, hCH2, hCmean, hbench.1, hcov, hv1, hL1, fun t ht ↦ ?_⟩
  have he1 : -(9 / 10 : ℝ) * (1 - 3 * (1 / 6)) / 2 + 1 / 100 = -(43 / 200 : ℝ) := by norm_num
  have he2 : -(9 / 10 : ℝ) * (1 - 3 * (1 / 6)) + 1 / 100 = -(11 / 25 : ℝ) := by norm_num
  simpa only [he1, he2] using hdecay t ht

end Papers.arxiv_2405_03431
