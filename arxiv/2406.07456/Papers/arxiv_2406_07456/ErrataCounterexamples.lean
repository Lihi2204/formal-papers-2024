module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Afzal Aghaei, "fKAN: Fractional
   Kolmogorov-Arnold Networks with trainable Jacobi basis functions", arXiv:2406.07456 (v1),
   https://arxiv.org/abs/2406.07456v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07456.DifferentialEquations
public import Papers.arxiv_2406_07456.JacobiProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Errata Counterexamples for `arxiv-2406.07456`

Formalizes explicit, concrete counterexamples on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms for all six compiled mathematical statement discrepancies in
Alireza Afzal Aghaei, *fKAN: Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis
functions* (`arXiv:2406.07456v1`).

## Main declarations

- `Papers.arxiv_2406_07456.counterexample_orthogonality_unsquared_norm`: counterexample showing
  that the weighted $L^2([-1, 1])$ inner product of $\mathcal{J}_0^{(0,0)}$ equals $2$ rather
  than its square root $\sqrt{2}$.
- `Papers.arxiv_2406_07456.counterexample_boundary_one_asymptotic_prefactor`,
  `Papers.arxiv_2406_07456.counterexample_boundary_one_asymptotic_not_one`: counterexample
  showing $\mathcal{J}_n^{(2,0)}(1) / n^2 \to 1/2 \neq 1$.
- `Papers.arxiv_2406_07456.counterexample_derivative_gamma_denominator`: counterexample showing
  that for $n = 2, m = 1, \alpha = \beta = 0, \zeta = 1$, the first derivative evaluates to $3$
  rather than the value $6$ produced by $\Gamma(m + 1 + \alpha + \beta)$ in the denominator.
- `Papers.arxiv_2406_07456.counterexample_lane_emden_initial_slope_ne_one`,
  `Papers.arxiv_2406_07456.counterexample_lane_emden_zero_slope`,
  `Papers.arxiv_2406_07456.counterexample_lane_emden_one_slope`: proof that any $C^2$ solution of
  the Lane–Emden ODE satisfies $\chi'(0) = 0 \neq 1$, specialized to $m = 0$ and $m = 1$.
- `Papers.arxiv_2406_07456.counterexample_burgers_second_time_deriv`: counterexample showing
  that replacing $\partial_\zeta^2 \chi$ by $\partial_\tau^2 \chi$ in the Burgers PDE gives a
  nonzero residual on the traveling-wave solution.
- `Papers.arxiv_2406_07456.counterexample_burgers_plus_sign_ansatz`: counterexample showing
  that the $+$ sign traveling-wave ansatz fails to solve the viscous Burgers PDE.

## Source correspondence

* `main.tex`:
  - Section 2.3 Theorem (`\label{thm:domain}`, line 264):
    `Papers.arxiv_2406_07456.counterexample_orthogonality_unsquared_norm`.
  - Section 2.3 Corollary (line 280):
    `Papers.arxiv_2406_07456.counterexample_boundary_one_asymptotic_prefactor`,
    `Papers.arxiv_2406_07456.counterexample_boundary_one_asymptotic_not_one`.
  - Section 2.3 Derivative Theorem (line 288):
    `Papers.arxiv_2406_07456.counterexample_derivative_gamma_denominator`.
  - Section 4.2.1 Lane–Emden initial condition (line 608):
    `Papers.arxiv_2406_07456.counterexample_lane_emden_initial_slope_ne_one`,
    `Papers.arxiv_2406_07456.counterexample_lane_emden_zero_slope`,
    `Papers.arxiv_2406_07456.counterexample_lane_emden_one_slope`.
  - Section 4.2.2 Burgers diffusion term (line 641):
    `Papers.arxiv_2406_07456.counterexample_burgers_second_time_deriv`.
  - Section 4.2.2 Burgers traveling-wave sign (lines 642, 645):
    `Papers.arxiv_2406_07456.counterexample_burgers_plus_sign_ansatz`.

## Formalization Notes

* Erratum 1 (`main.tex` line 264): prints
  $\|\mathcal{J}_n^{(\alpha,\beta)}\|_2 \delta_{m,n}$ instead of
  $\|\mathcal{J}_n^{(\alpha,\beta)}\|_2^2 \delta_{m,n}$.
* Erratum 2 (`main.tex` line 280, Corollary): prints
  $\mathcal{J}_n^{(\alpha,\beta)}(+1) \approx n^\alpha$ for $n \gg 1$, omitting the factor
  $1 / \Gamma(1 + \alpha)$.
* Erratum 3 (`main.tex` line 288, Derivative Theorem): prints $\Gamma(m + 1 + \alpha + \beta)$ in
  the denominator instead of $\Gamma(n + 1 + \alpha + \beta)$.
* Erratum 4 (`main.tex` line 608, Section 4.2.1): prints $\chi'(0) = 1$ instead of $\chi'(0) = 0$.
* Erratum 5 (`main.tex` line 641, Section 4.2.2): prints
  $-m_1 \frac{\partial^2}{\partial \tau^2}\chi(\zeta, \tau)$ instead of
  $-m_1 \frac{\partial^2}{\partial \zeta^2}\chi(\zeta, \tau)$.
* Erratum 6 (`main.tex` lines 642, 645, Section 4.2.2): prints
  $+ 2\frac{m_1}{m_0}\tanh(\zeta - m_2 \tau)$ instead of
  $- 2\frac{m_1}{m_0}\tanh(\zeta - m_2 \tau)$.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2406_07456

/-! ### Private Calculus and Gamma Helpers -/

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  have h1 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  convert h1 using 2
  norm_num

private lemma gamma_three_eq_two : Real.Gamma 3 = 2 := by
  have h2 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num), gamma_two_eq_one, mul_one]
  convert h2 using 2
  norm_num

private lemma gamma_four_eq_six : Real.Gamma 4 = 6 := by
  have h3 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    rw [Real.Gamma_add_one (by norm_num), gamma_three_eq_two]
    norm_num
  convert h3 using 2
  norm_num

private lemma hasDerivAt_tanh_local (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh
  have heq : (fun y : ℝ ↦ Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at hdiv
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  rwa [hid] at hdiv

private lemma hasDerivAt_inv_cosh_sq_local (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh y ^ 2)
      (-(2 * Real.tanh x / Real.cosh x ^ 2)) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2)
      (2 * Real.cosh x ^ (2 - 1) * Real.sinh x) x :=
    (hasDerivAt_pow 2 (Real.cosh x)).comp x (Real.hasDerivAt_cosh x)
  have hinv := hden.inv (pow_ne_zero 2 hcosh)
  convert hinv using 1
  · funext y
    exact one_div _
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    ring

/-! ### Erratum 1: Unsquared $L^2$ Norm in Jacobi Orthogonality -/

/-- Counterexample for $\alpha = \beta = 0$ and $n = 0$: the weighted $L^2([-1, 1])$ inner product
$\langle \mathcal{J}_0^{(0,0)}, \mathcal{J}_0^{(0,0)} \rangle$ equals $2$, which differs from
its square root $\sqrt{2}$. -/
theorem counterexample_orthogonality_unsquared_norm :
    (∫ ζ in (-1 : ℝ)..1,
      (Polynomial.jacobiPoly ℝ 0 0 0).eval ζ * (Polynomial.jacobiPoly ℝ 0 0 0).eval ζ *
        (1 - ζ) ^ (0 : ℝ) * (1 + ζ) ^ (0 : ℝ)) = 2 ∧
      (2 : ℝ) ≠ Real.sqrt 2 := by
  have hint :
      (∫ ζ in (-1 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ 0 0 0).eval ζ * (Polynomial.jacobiPoly ℝ 0 0 0).eval ζ *
          (1 - ζ) ^ (0 : ℝ) * (1 + ζ) ^ (0 : ℝ)) = 2 := by
    simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, Real.rpow_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  refine ⟨hint, fun h ↦ ?_⟩
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-! ### Erratum 2: Omitted $1 / \Gamma(1 + \alpha)$ Prefactor at $\zeta = 1$ -/

/-- Counterexample for $\alpha = 2$, $\beta = 0$: $\mathcal{J}_n^{(2,0)}(1) / n^2 \to 1/2$ as
$n \to \infty$, whereas omitting $1 / \Gamma(1 + \alpha)$ would predict a limit of $1$. -/
theorem counterexample_boundary_one_asymptotic_prefactor :
    Tendsto (fun n : ℕ ↦ (Polynomial.jacobiPoly ℝ 2 0 n).eval 1 / (n : ℝ) ^ (2 : ℝ))
      atTop (nhds ((1 : ℝ) / 2)) ∧ ((1 : ℝ) / 2) ≠ 1 := by
  have hlim := tendsto_jacobi_eval_one_div_rpow (by norm_num : (-1 : ℝ) < 2) (0 : ℝ)
  rw [show (1 : ℝ) + 2 = 3 by norm_num, gamma_three_eq_two] at hlim
  exact ⟨hlim, by norm_num⟩

/-- Corollary of `counterexample_boundary_one_asymptotic_prefactor`: the normalized boundary
sequence $\mathcal{J}_n^{(2,0)}(1) / n^2$ does not converge to $1$. -/
theorem counterexample_boundary_one_asymptotic_not_one :
    ¬ Tendsto (fun n : ℕ ↦ (Polynomial.jacobiPoly ℝ 2 0 n).eval 1 / (n : ℝ) ^ (2 : ℝ))
      atTop (nhds 1) := by
  intro h1
  obtain ⟨hhalf, hne⟩ := counterexample_boundary_one_asymptotic_prefactor
  exact hne (tendsto_nhds_unique hhalf h1)

/-! ### Erratum 3: Gamma Denominator Index in Higher-Order Derivative Formula -/

/-- Counterexample for $n = 2$, $m = 1$, $\alpha = \beta = 0$, $\zeta = 1$: the first derivative
evaluates to $3$, whereas replacing $\Gamma(n + 1 + \alpha + \beta)$ by
$\Gamma(m + 1 + \alpha + \beta)$ in the denominator evaluates to $6 \neq 3$. -/
theorem counterexample_derivative_gamma_denominator :
    iteratedDeriv 1 (fun t ↦ (Polynomial.jacobiPoly ℝ 0 0 2).eval t) 1 = 3 ∧
      (Real.Gamma ((2 : ℝ) + 1 + 1 + 0 + 0) /
          (2 ^ 1 * Real.Gamma ((1 : ℝ) + 1 + 0 + 0))) *
        (Polynomial.jacobiPoly ℝ (0 + 1) (0 + 1) (2 - 1)).eval 1 = 6 ∧
      (3 : ℝ) ≠ 6 := by
  have hj1 : (Polynomial.jacobiPoly ℝ (0 + 1) (0 + 1) (2 - 1)).eval 1 = 2 := by
    rw [Polynomial.eval_one_jacobiPoly]
    norm_num [Ring.choose_natCast]
  have htrue := iteratedDeriv_jacobi (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (1 : ℕ) ≤ 2) (Or.inl (by norm_num)) (1 : ℝ)
  push_cast at htrue
  rw [hj1, show (2 : ℝ) + 1 + 1 + 0 + 0 = 4 by norm_num,
    show (2 : ℝ) + 1 + 0 + 0 = 3 by norm_num, gamma_four_eq_six, gamma_three_eq_two] at htrue
  have hactual : iteratedDeriv 1 (fun t ↦ (Polynomial.jacobiPoly ℝ 0 0 2).eval t) 1 = 3 := by
    linarith
  have hprinted :
      (Real.Gamma ((2 : ℝ) + 1 + 1 + 0 + 0) /
          (2 ^ 1 * Real.Gamma ((1 : ℝ) + 1 + 0 + 0))) *
        (Polynomial.jacobiPoly ℝ (0 + 1) (0 + 1) (2 - 1)).eval 1 = 6 := by
    rw [hj1, show (2 : ℝ) + 1 + 1 + 0 + 0 = 4 by norm_num,
      show (1 : ℝ) + 1 + 0 + 0 = 2 by norm_num, gamma_four_eq_six, gamma_two_eq_one]
    norm_num
  exact ⟨hactual, hprinted, by norm_num⟩

/-! ### Erratum 4: Lane–Emden Initial Slope $\chi'(0) = 0$ Rather Than $\chi'(0) = 1$ -/

/-- Any $C^2$ function $\chi : \mathbb{R} \to \mathbb{R}$ satisfying the Lane–Emden differential
equation for polytropic index $m \in \mathbb{N}$ on $\mathbb{R} \setminus \{0\}$ must have
$\chi'(0) = 0 \neq 1$. -/
theorem counterexample_lane_emden_initial_slope_ne_one (m : ℕ) (χ : ℝ → ℝ)
    (h1 : HasDerivAt χ (deriv χ 0) 0)
    (h2 : HasDerivAt (deriv χ) (deriv (deriv χ) 0) 0)
    (hc2 : ContinuousAt (deriv (deriv χ)) 0)
    (hode : ∀ {ζ : ℝ}, ζ ≠ 0 → laneEmdenResidual m χ ζ = 0) :
    deriv χ 0 = 0 ∧ deriv χ 0 ≠ 1 := by
  have hid : Tendsto (fun ζ : ℝ ↦ ζ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun ζ : ℝ ↦ ζ * deriv (deriv χ) ζ) (𝓝[≠] 0) (𝓝 0) := by
    have h := hid.mul (hc2.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h
  have ht2 : Tendsto (fun ζ : ℝ ↦ 2 * deriv χ ζ) (𝓝[≠] 0) (𝓝 (2 * deriv χ 0)) :=
    (tendsto_const_nhds.mul (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have ht3 : Tendsto (fun ζ : ℝ ↦ ζ * (χ ζ) ^ m) (𝓝[≠] 0) (𝓝 0) := by
    have h := hid.mul ((h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow m)
    simpa using h
  have hsum : Tendsto
      (fun ζ : ℝ ↦ ζ * deriv (deriv χ) ζ + 2 * deriv χ ζ + ζ * (χ ζ) ^ m)
      (𝓝[≠] 0) (𝓝 (2 * deriv χ 0)) := by
    have h := (ht1.add ht2).add ht3
    simpa using h
  have hzero : Tendsto
      (fun ζ : ℝ ↦ ζ * deriv (deriv χ) ζ + 2 * deriv χ ζ + ζ * (χ ζ) ^ m)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hζ0 : ζ ≠ 0 := hζ
    have hr := hode hζ0
    rw [laneEmdenResidual_apply] at hr
    have hmul : ζ * (deriv (deriv χ) ζ + 2 / ζ * deriv χ ζ + (χ ζ) ^ m) = 0 := by
      rw [hr, mul_zero]
    have hdiv : ζ * (2 / ζ * deriv χ ζ) = 2 * deriv χ ζ := by
      field_simp [hζ0]
    linarith
  have h2slope : 2 * deriv χ 0 = 0 := tendsto_nhds_unique hsum hzero
  have hslope : deriv χ 0 = 0 := by linarith
  exact ⟨hslope, by linarith⟩

/-- Specialization of the Lane–Emden slope refutation to the exact $m = 0$ solution
`laneEmdenSolZero`. -/
theorem counterexample_lane_emden_zero_slope :
    laneEmdenSolZero 0 = 1 ∧
      (∀ {ζ : ℝ}, ζ ≠ 0 → laneEmdenResidual 0 laneEmdenSolZero ζ = 0) ∧
      deriv laneEmdenSolZero 0 ≠ 1 := by
  refine ⟨laneEmdenSolZero_initial.1, laneEmdenSolZero_ode, ?_⟩
  rw [laneEmdenSolZero_initial.2]
  norm_num

/-- Specialization of the Lane–Emden slope refutation to the exact $m = 1$ solution
`laneEmdenSolOne`. -/
theorem counterexample_lane_emden_one_slope :
    laneEmdenSolOne 0 = 1 ∧
      (∀ {ζ : ℝ}, ζ ≠ 0 → laneEmdenResidual 1 laneEmdenSolOne ζ = 0) ∧
      deriv laneEmdenSolOne 0 ≠ 1 := by
  refine ⟨laneEmdenSolOne_initial.1, laneEmdenSolOne_ode, ?_⟩
  rw [laneEmdenSolOne_initial.2.2]
  norm_num

/-! ### Erratum 5: Second Time Derivative in Burgers Diffusion Term -/

/-- Counterexample on the exact traveling wave `burgersTravelingWave 1 (1 / 100) (1 / 10)` at
$(\zeta, \tau) = (1, 0)$: replacing the spatial second derivative $\partial_\zeta^2 \chi$ by
the temporal second derivative $\partial_\tau^2 \chi$ produces a nonzero residual. -/
theorem counterexample_burgers_second_time_deriv :
    let u := burgersTravelingWave 1 (1 / 100) (1 / 10)
    deriv (fun t ↦ u 1 t) 0 + 1 * u 1 0 * deriv (fun x ↦ u x 0) 1 -
      (1 / 100) * deriv (fun t ↦ deriv (fun s ↦ u 1 s) t) 0 ≠ 0 := by
  dsimp only
  have ht_fn : (fun t ↦ deriv (fun s ↦ burgersTravelingWave 1 (1 / 100) (1 / 10) 1 s) t) =
      fun t ↦ (1 / 500 : ℝ) * (1 / Real.cosh (1 - (1 / 10) * t) ^ 2) := by
    funext t
    have harg : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 10) * s) (-((1 / 10 : ℝ) * 1)) t :=
      ((hasDerivAt_id t).const_mul (1 / 10)).const_sub 1
    have htanh := (hasDerivAt_tanh_local (1 - (1 / 10) * t)).comp t harg
    have hfull := (htanh.const_mul (2 * ((1 / 100 : ℝ) / 1))).const_sub ((1 / 10 : ℝ) / 1)
    dsimp only [Function.comp_apply] at hfull
    simp only [burgersTravelingWave_def]
    rw [hfull.deriv]
    ring
  have ht0 : deriv (fun t ↦ burgersTravelingWave 1 (1 / 100) (1 / 10) 1 t) 0 =
      (1 / 500 : ℝ) * (1 / Real.cosh 1 ^ 2) := by
    have h := congrFun ht_fn 0
    simpa using h
  have htt0 : deriv (fun t ↦ deriv (fun s ↦ burgersTravelingWave 1 (1 / 100) (1 / 10) 1 s) t) 0 =
      (1 / 2500 : ℝ) * (Real.tanh 1 / Real.cosh 1 ^ 2) := by
    rw [ht_fn]
    have harg : HasDerivAt (fun t : ℝ ↦ 1 - (1 / 10) * t) (-((1 / 10 : ℝ) * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 10)).const_sub 1
    have hsec := (hasDerivAt_inv_cosh_sq_local (1 - (1 / 10) * 0)).comp 0 harg
    have hfull := hsec.const_mul (1 / 500 : ℝ)
    dsimp only [Function.comp_apply] at hfull
    rw [hfull.deriv]
    norm_num
    ring
  have hx1 : deriv (fun x ↦ burgersTravelingWave 1 (1 / 100) (1 / 10) x 0) 1 =
      -(1 / 50 : ℝ) * (1 / Real.cosh 1 ^ 2) := by
    have harg : HasDerivAt (fun x : ℝ ↦ x - (1 / 10) * 0) 1 1 :=
      (hasDerivAt_id (1 : ℝ)).sub_const ((1 / 10) * 0)
    have htanh := (hasDerivAt_tanh_local (1 - (1 / 10) * 0)).comp 1 harg
    have hfull := (htanh.const_mul (2 * ((1 / 100 : ℝ) / 1))).const_sub ((1 / 10 : ℝ) / 1)
    dsimp only [Function.comp_apply] at hfull
    simp only [burgersTravelingWave_def]
    rw [hfull.deriv]
    norm_num
  rw [ht0, htt0, hx1, burgersTravelingWave_apply]
  norm_num
  have hcosh : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have htanh_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  have hval :
      (1 / 500 : ℝ) * (Real.cosh 1 ^ 2)⁻¹ +
          -((1 / 10 - (1 / 50) * Real.tanh 1) * ((1 / 50) * (Real.cosh 1 ^ 2)⁻¹)) -
        (1 / 100) * ((1 / 2500) * (Real.tanh 1 / Real.cosh 1 ^ 2)) =
      (99 / 250000 : ℝ) * (Real.tanh 1 / Real.cosh 1 ^ 2) := by
    field_simp [hcosh]
    ring
  rw [hval]
  exact (mul_pos (by norm_num) (div_pos htanh_pos (sq_pos_of_ne_zero hcosh))).ne'

/-! ### Erratum 6: $+$ Sign in Burgers Traveling-Wave Ansatz -/

/-- Counterexample for $(m_0, m_1, m_2) = (1, 1/100, 1/10)$ at $(\zeta, \tau) = (1, 0)$: the
traveling-wave profile with $+$ before $2(m_1 / m_0) \tanh(\zeta - m_2 \tau)$ has strictly
nonzero spatial Burgers residual. -/
theorem counterexample_burgers_plus_sign_ansatz :
    burgersSpatialResidual 1 (1 / 100)
      (fun x t ↦ 1 / 10 + 2 * ((1 / 100) / 1) * Real.tanh (x - (1 / 10) * t)) 1 0 ≠ 0 := by
  have hres := burgersPaperSignResidual_eq one_ne_zero (1 / 100) (1 / 10) 1 0
  simp only [div_one] at hres ⊢
  rw [hres]
  norm_num
  have htanh_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  exact ⟨htanh_pos.ne', (Real.cosh_pos 1).ne'⟩

end Papers.arxiv_2406_07456
