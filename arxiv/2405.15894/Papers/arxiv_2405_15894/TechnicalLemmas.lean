module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Technical Sequence Lemmas for Inexact Stochastic Gradient Descent

This module formalizes the deterministic scalar recursion inequalities and step-size schedule
estimates used to establish asymptotic error bounds, sublinear $O(\log(k + 8\kappa^2)^2 /
(k + 8\kappa^2))$ rates, and linear interpolation rates for inexact stochastic gradient descent
and its parameter derivatives in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2405_15894.inexactSgdBoundDelta`: asymptotic root threshold
  $(\sqrt{B^2 + 2 \mu \eta (B^2 + 2 \sigma^2)} + B) / \mu$ associated with the quadratic-linear
  inexact SGD recursion.
* `Papers.arxiv_2405_15894.inexactSgdBoundDelta_le_two_sigma_add_three_div`: linearized upper
  bound $\delta \le 2 \sigma \sqrt{\eta / \mu} + 3 B / \mu$ when $\mu \eta \le 1 / 4$.
* `Papers.arxiv_2405_15894.antitone_inexactSgdBoundDelta`,
  `Papers.arxiv_2405_15894.tendsto_inexactSgdBoundDelta`,
  `Papers.arxiv_2405_15894.tendsto_inexactSgdBoundDelta_ciInf`: antitonicity and limit formulas
  for the threshold sequence $(\delta_k)_{k \in \mathbb{N}}$.
* `Papers.arxiv_2405_15894.exists_nonneg_bound_of_inexactSgdRecursion`,
  `Papers.arxiv_2405_15894.isBoundedUnder_of_inexactSgdRecursion`: uniform boundedness and
  filter boundedness/coboundedness of sequences satisfying the inexact SGD recursion.
* `Papers.arxiv_2405_15894.eventually_le_of_inexactSgdRecursion`,
  `Papers.arxiv_2405_15894.technical_lemma_sequence_ciInf`,
  `Papers.arxiv_2405_15894.technical_lemma_sequence`,
  `Papers.arxiv_2405_15894.limsup_le_inexactSgdBoundDelta`,
  `Papers.arxiv_2405_15894.limsup_sq_le_sq_inexactSgdBoundDelta`: asymptotic $\limsup$ bounds
  for general non-increasing non-summable step-size schedules.
* `Papers.arxiv_2405_15894.exists_antitone_upper_bound_tendsto`: construction of a nonnegative
  non-increasing upper envelope $B_k \ge u_k$ converging to a prescribed upper bound on
  $\limsup_{k \to \infty} u_k$.
* `Papers.arxiv_2405_15894.harmonicStepSize`: strongly convex harmonic step-size schedule
  $\eta_k = 2 \mu / (\mu^2 k + 8 L^2)$.
* `Papers.arxiv_2405_15894.convergence_one_over_k_x`,
  `Papers.arxiv_2405_15894.convergence_one_over_k_x_all`,
  `Papers.arxiv_2405_15894.antitone_sqrt_add_mul_log_div`: sublinear $O(\log(k + 8\kappa^2) /
  (k + 8\kappa^2))$ recursion bounds for exact SGD iterates and antitonicity of the resulting
  root-mean-square error envelope.
* `Papers.arxiv_2405_15894.convergence_one_over_k_der_x`,
  `Papers.arxiv_2405_15894.convergence_one_over_k_der_x_all`,
  `Papers.arxiv_2405_15894.convergence_one_over_k_der_x_isBigO`: sublinear
  $O(\log(k + 8\kappa^2)^2 / (k + 8\kappa^2))$ recursion bounds for inexact SGD with
  logarithmically decaying perturbations.
* `Papers.arxiv_2405_15894.convergence_linear_der_x`,
  `Papers.arxiv_2405_15894.convergence_linear_der_x_isBigO`: linear $O(k (1 - \mu \eta / 2)^k)$
  recursion bounds in the noiseless interpolation regime.
* `Papers.arxiv_2405_15894.exists_remark_stepsize_smoothness_counterexample`,
  `Papers.arxiv_2405_15894.le_mul_sqrt_div_eight_of_two_mul_sq_le`,
  `Papers.arxiv_2405_15894.harmonicStepSize_two_div_mul_sqrt_div_eight`: parameter-rescaling
  counterexample for unshifted $c / (k + u)$ schedules and the repaired index-shift smoothness
  inequality.

## Source correspondence

* Appendix C in `Parts/appendices.tex`.
* Lemma C.1 and Eq. (59) in `Parts/appendices.tex` (together with the algebraic estimate in
  `Parts/cv_sgd.tex`):
  `inexactSgdBoundDelta`, `inexactSgdBoundDelta_le_two_sigma_add_three_div`,
  `antitone_inexactSgdBoundDelta`, `tendsto_inexactSgdBoundDelta`,
  `isBoundedUnder_of_inexactSgdRecursion`, `technical_lemma_sequence_ciInf`,
  `technical_lemma_sequence`, `limsup_le_inexactSgdBoundDelta`,
  `limsup_sq_le_sq_inexactSgdBoundDelta`, `exists_antitone_upper_bound_tendsto`.
* Lemma C.2 in `Parts/appendices.tex`:
  `harmonicStepSize`, `convergence_one_over_k_x`, `convergence_one_over_k_x_all`,
  `antitone_sqrt_add_mul_log_div`.
* Lemma C.3 in `Parts/appendices.tex`:
  `convergence_one_over_k_der_x`, `convergence_one_over_k_der_x_all`,
  `convergence_one_over_k_der_x_isBigO`.
* Lemma C.4 in `Parts/appendices.tex`:
  `convergence_linear_der_x`, `convergence_linear_der_x_isBigO`.
* Remark 2.3 in `Parts/setup.tex`:
  `exists_remark_stepsize_smoothness_counterexample`,
  `le_mul_sqrt_div_eight_of_two_mul_sq_le`,
  `harmonicStepSize_two_div_mul_sqrt_div_eight`.

## Formalization Notes

* In Lemma C.1, when $B_k = 0$ for all $k$ and $\sigma = 0$, the
  sequence $\delta_k$ vanishes identically; hence $\delta_k \ge 0$ in general
  (`inexactSgdBoundDelta_nonneg`) and $\delta_k > 0$ holds whenever $\eta_k > 0$ and either
  $B_k > 0$ or $\sigma \ne 0$ (`inexactSgdBoundDelta_pos`).
* In Remark 2.3, for a general step size $\eta_k = c / (k + u)$ with $c \ge 2 / \mu$
  and $u \ge 8 (L / \mu)^2$, the direct substitution $\mu' = 2 / c$ and $\kappa' = \sqrt{u / 8}$
  need not satisfy $L' := \mu' \kappa' \ge L$ when $c > 2 / \mu$ (for example $\mu = L = 1$,
  $c = 4$, $u = 8$ gives $L' = 1 / 2 < 1$; see
  `exists_remark_stepsize_smoothness_counterexample`). Shifting the iteration index to $k_0$ with
  $k_0 + u \ge 2 c^2 L^2$ restores $(2 / c) \sqrt{(k_0 + u) / 8} \ge L$
  (`le_mul_sqrt_div_eight_of_two_mul_sq_le`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2405_15894

/-! ### Asymptotic threshold `inexactSgdBoundDelta` and algebraic estimates -/

/-- Asymptotic root-mean-square error threshold
$(\sqrt{B^2 + 2 \mu \eta (B^2 + 2 \sigma^2)} + B) / \mu$ associated with the quadratic-linear
inexact SGD recursion with strong convexity parameter $\mu$, noise scale $\sigma$, step size
$\eta$, and error bound $B$. -/
noncomputable def inexactSgdBoundDelta (μ σ η B : ℝ) : ℝ :=
  (Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) + B) / μ

/-- Definitional expansion of `inexactSgdBoundDelta`. -/
lemma inexactSgdBoundDelta_def (μ σ η B : ℝ) :
    inexactSgdBoundDelta μ σ η B =
      (Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) + B) / μ := by
  rfl

/-- Unsimplified quadratic-root form of `inexactSgdBoundDelta` before cancelling $2 \eta > 0$. -/
lemma inexactSgdBoundDelta_eq_quadratic_root {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (σ B : ℝ) :
    (Real.sqrt (4 * η ^ 2 * B ^ 2 + 8 * μ * η ^ 3 * (B ^ 2 + 2 * σ ^ 2)) + 2 * B * η) /
        (2 * μ * η) =
      inexactSgdBoundDelta μ σ η B := by
  have h2η : 0 ≤ 2 * η := by linarith
  have hrad :
      4 * η ^ 2 * B ^ 2 + 8 * μ * η ^ 3 * (B ^ 2 + 2 * σ ^ 2) =
        (2 * η) ^ 2 * (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2η, inexactSgdBoundDelta_def]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hη0 : η ≠ 0 := hη.ne'
  field_simp

/-- For $\mu > 0$, $\eta \ge 0$, and $B \ge 0$, `inexactSgdBoundDelta μ σ η B` is nonnegative. -/
lemma inexactSgdBoundDelta_nonneg {μ η B : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) (hB : 0 ≤ B) (σ : ℝ) :
    0 ≤ inexactSgdBoundDelta μ σ η B := by
  rw [inexactSgdBoundDelta_def]
  have hrad : 0 ≤ B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) := by positivity
  have hsqrt : 0 ≤ Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt hrad
  exact div_nonneg (add_nonneg hsqrt hB) hμ.le

/-- Strictly positive threshold bound: when $\mu > 0$, $\eta > 0$, $B \ge 0$, and either
$B > 0$ or $\sigma \ne 0$, `inexactSgdBoundDelta μ σ η B` is strictly positive. -/
lemma inexactSgdBoundDelta_pos {μ σ η B : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hB : 0 ≤ B)
    (hBσ : 0 < B ∨ σ ≠ 0) :
    0 < inexactSgdBoundDelta μ σ η B := by
  rw [inexactSgdBoundDelta_def]
  refine div_pos ?_ hμ
  rcases hBσ with hBp | hσ
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hBp
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hrad : 0 < B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) := by
      have h2 : 0 < 2 * μ * η := by positivity
      nlinarith [sq_nonneg B]
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hrad) hB

/-- Lower bound $2 B / \mu \le \delta$ for `inexactSgdBoundDelta` when $\mu > 0$, $\eta \ge 0$,
and $B \ge 0$. -/
lemma two_mul_div_le_inexactSgdBoundDelta {μ η B : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (σ : ℝ) :
    2 * B / μ ≤ inexactSgdBoundDelta μ σ η B := by
  rw [inexactSgdBoundDelta_def]
  have hle : B ^ 2 ≤ B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) := by
    have hnonneg : 0 ≤ 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ.le) hη) (by positivity)
    linarith
  have hsqrt : B ≤ Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) :=
    (Real.sqrt_sq hB).symm.trans_le (Real.sqrt_le_sqrt hle)
  exact div_le_div_of_nonneg_right (by linarith) hμ.le

/-- Identity $\sqrt{\mu \eta} / \mu = \sqrt{\eta / \mu}$ for $\mu > 0$ and $\eta \ge 0$. -/
private lemma sqrt_mul_div_self {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) :
    Real.sqrt (μ * η) / μ = Real.sqrt (η / μ) := by
  nth_rw 2 [(Real.sqrt_sq hμ.le).symm]
  rw [← Real.sqrt_div (mul_nonneg hμ.le hη)]
  congr 1
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp

/-- When the perturbation bound $B$ is zero and $\mu > 0$, $\sigma \ge 0$, $\eta \ge 0$,
`inexactSgdBoundDelta μ σ η 0` simplifies to $2 \sigma \sqrt{\eta / \mu}$. -/
lemma inexactSgdBoundDelta_zero_error {μ σ η : ℝ} (hμ : 0 < μ) (hσ : 0 ≤ σ) (hη : 0 ≤ η) :
    inexactSgdBoundDelta μ σ η 0 = 2 * σ * Real.sqrt (η / μ) := by
  rw [inexactSgdBoundDelta_def]
  have hrad : (0 : ℝ) ^ 2 + 2 * μ * η * (0 ^ 2 + 2 * σ ^ 2) = (2 * σ) ^ 2 * (μ * η) := by ring
  rw [hrad, add_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), mul_div_assoc,
    sqrt_mul_div_self hμ hη]

/-- Monotonicity of `inexactSgdBoundDelta` in $(\eta, B)$ on $[0, \infty)^2$ when $\mu > 0$. -/
lemma inexactSgdBoundDelta_mono {μ η₁ η₂ B₁ B₂ : ℝ} (hμ : 0 < μ) (hη₁ : 0 ≤ η₁)
    (hη : η₁ ≤ η₂) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (σ : ℝ) :
    inexactSgdBoundDelta μ σ η₁ B₁ ≤ inexactSgdBoundDelta μ σ η₂ B₂ := by
  rw [inexactSgdBoundDelta_def, inexactSgdBoundDelta_def]
  have hBsq : B₁ ^ 2 ≤ B₂ ^ 2 := pow_le_pow_left₀ hB₁ hB 2
  have hterm :
      2 * μ * η₁ * (B₁ ^ 2 + 2 * σ ^ 2) ≤ 2 * μ * η₂ * (B₂ ^ 2 + 2 * σ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hη (by positivity)) (by linarith) (by positivity)
      (mul_nonneg (by positivity) (hη₁.trans hη))
  have hsqrt := Real.sqrt_le_sqrt (add_le_add hBsq hterm)
  exact div_le_div_of_nonneg_right (by linarith) hμ.le

/-- Fixed-point identity $(1 - \mu \eta) \delta_0^2 + 2 \eta^2 (B^2 + 2 \sigma^2) +
2 \eta B \delta_0 = \delta_0^2$ for $\delta_0 = \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta\ B$
when $\mu > 0$ and $\eta \ge 0$. -/
lemma inexactSgdBoundDelta_fixed_point {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) (σ B : ℝ) :
    (1 - μ * η) * (inexactSgdBoundDelta μ σ η B) ^ 2 +
        2 * η ^ 2 * (B ^ 2 + 2 * σ ^ 2) +
        2 * η * B * inexactSgdBoundDelta μ σ η B =
      (inexactSgdBoundDelta μ σ η B) ^ 2 := by
  set δ₀ := inexactSgdBoundDelta μ σ η B
  have hrad_nonneg : 0 ≤ B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) :=
    add_nonneg (sq_nonneg B)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ.le) hη) (by positivity))
  have hμδ : μ * δ₀ - B = Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) := by
    dsimp [δ₀]
    rw [inexactSgdBoundDelta_def, mul_div_cancel₀ _ hμ.ne']
    ring
  have hsq : (μ * δ₀ - B) ^ 2 = B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) := by
    rw [hμδ, Real.sq_sqrt hrad_nonneg]
  have hquad : μ * (μ * δ₀ ^ 2 - 2 * B * δ₀ - 2 * η * (B ^ 2 + 2 * σ ^ 2)) = 0 := by linarith
  have hzero : μ * δ₀ ^ 2 - 2 * B * δ₀ - 2 * η * (B ^ 2 + 2 * σ ^ 2) = 0 :=
    (mul_eq_zero.mp hquad).resolve_left hμ.ne'
  have hmul : η * (μ * δ₀ ^ 2 - 2 * B * δ₀ - 2 * η * (B ^ 2 + 2 * σ ^ 2)) = 0 := by
    rw [hzero, mul_zero]
  linarith [hmul]

/-- Sub-fixed-point inequality: for any
$\delta \ge \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta\ B$ with $\mu > 0$ and $\eta \ge 0$,
$(1 - \mu \eta) \delta^2 + 2 \eta^2 (B^2 + 2 \sigma^2) + 2 \eta B \delta \le \delta^2$. -/
lemma step_bound_of_inexactSgdBoundDelta_le {μ σ η B δ : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hδ : inexactSgdBoundDelta μ σ η B ≤ δ) :
    (1 - μ * η) * δ ^ 2 + 2 * η ^ 2 * (B ^ 2 + 2 * σ ^ 2) + 2 * η * B * δ ≤ δ ^ 2 := by
  have hrad_nonneg : 0 ≤ B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) :=
    add_nonneg (sq_nonneg B)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ.le) hη) (by positivity))
  have hsub : Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) ≤ μ * δ - B := by
    rw [inexactSgdBoundDelta_def, div_le_iff₀ hμ] at hδ
    linarith
  have hsq : B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) ≤ (μ * δ - B) ^ 2 :=
    (Real.sq_sqrt hrad_nonneg).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub 2)
  have hquad : 0 ≤ μ * (μ * δ ^ 2 - 2 * B * δ - 2 * η * (B ^ 2 + 2 * σ ^ 2)) := by linarith
  have hmul : 0 ≤ η * (μ * δ ^ 2 - 2 * B * δ - 2 * η * (B ^ 2 + 2 * σ ^ 2)) :=
    mul_nonneg hη (nonneg_of_mul_nonneg_right hquad hμ)
  linarith

/-- Linearized upper bound on `inexactSgdBoundDelta`: whenever $\mu > 0$, $\sigma \ge 0$,
$\eta \ge 0$, $\mu \eta \le 1 / 4$, and $B \ge 0$, we have
$\mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta\ B \le 2 \sigma \sqrt{\eta / \mu} + 3 B / \mu$. -/
theorem inexactSgdBoundDelta_le_two_sigma_add_three_div {μ σ η B : ℝ} (hμ : 0 < μ)
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hμη : μ * η ≤ 1 / 4) (hB : 0 ≤ B) :
    inexactSgdBoundDelta μ σ η B ≤ 2 * σ * Real.sqrt (η / μ) + 3 * B / μ := by
  rw [inexactSgdBoundDelta_def]
  have hB2 : (1 + 2 * (μ * η)) * B ^ 2 ≤ 4 * B ^ 2 := by nlinarith [sq_nonneg B]
  have hrad_le :
      B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) ≤
        (2 * B + 2 * σ * Real.sqrt (μ * η)) ^ 2 := by
    have hsq_sqrt : Real.sqrt (μ * η) ^ 2 = μ * η := Real.sq_sqrt (mul_nonneg hμ.le hη)
    have hcross : 0 ≤ 8 * B * σ * Real.sqrt (μ * η) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) hσ) (Real.sqrt_nonneg _)
    calc
      B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2) =
          (1 + 2 * (μ * η)) * B ^ 2 + 4 * σ ^ 2 * (μ * η) := by ring
      _ ≤ 4 * B ^ 2 + 4 * σ ^ 2 * Real.sqrt (μ * η) ^ 2 + 8 * B * σ * Real.sqrt (μ * η) := by
          rw [hsq_sqrt]; linarith
      _ = (2 * B + 2 * σ * Real.sqrt (μ * η)) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ 2 * B + 2 * σ * Real.sqrt (μ * η) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hsqrt :
      Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) ≤
        2 * B + 2 * σ * Real.sqrt (μ * η) :=
    (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq hrhs_nonneg)
  calc
    (Real.sqrt (B ^ 2 + 2 * μ * η * (B ^ 2 + 2 * σ ^ 2)) + B) / μ ≤
        (2 * B + 2 * σ * Real.sqrt (μ * η) + B) / μ :=
      div_le_div_of_nonneg_right (by linarith) hμ.le
    _ = 2 * σ * (Real.sqrt (μ * η) / μ) + 3 * B / μ := by ring
    _ = 2 * σ * Real.sqrt (η / μ) + 3 * B / μ := by rw [sqrt_mul_div_self hμ hη]

/-! ### Asymptotic analysis of the general recursion -/

/-- If $\eta$ and $B$ are nonnegative and non-increasing and $\mu > 0$, then the threshold
sequence $k \mapsto \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ (\eta\ k)\ (B\ k)$ is
non-increasing (`Antitone`). -/
theorem antitone_inexactSgdBoundDelta {μ : ℝ} {η B : ℕ → ℝ} (hμ : 0 < μ) (hη_anti : Antitone η)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hB_anti : Antitone B) (hB_nonneg : ∀ k, 0 ≤ B k) (σ : ℝ) :
    Antitone (fun k ↦ inexactSgdBoundDelta μ σ (η k) (B k)) :=
  fun _ _ hkl ↦ inexactSgdBoundDelta_mono hμ (hη_nonneg _) (hη_anti hkl) (hB_nonneg _)
    (hB_anti hkl) σ

/-- Continuity-based convergence of `inexactSgdBoundDelta` along converging sequences $\eta_k \to
\eta_{\mathrm{lim}}$ and $B_k \to B_{\mathrm{lim}}$. -/
theorem tendsto_inexactSgdBoundDelta {μ σ ηLim BLim : ℝ} {η B : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 ηLim)) (hB : Tendsto B atTop (𝓝 BLim)) :
    Tendsto (fun k ↦ inexactSgdBoundDelta μ σ (η k) (B k)) atTop
      (𝓝 (inexactSgdBoundDelta μ σ ηLim BLim)) := by
  have hB2 : Tendsto (fun k ↦ B k ^ 2) atTop (𝓝 (BLim ^ 2)) := hB.pow 2
  have hrad :
      Tendsto (fun k ↦ B k ^ 2 + 2 * μ * η k * (B k ^ 2 + 2 * σ ^ 2)) atTop
        (𝓝 (BLim ^ 2 + 2 * μ * ηLim * (BLim ^ 2 + 2 * σ ^ 2))) :=
    hB2.add ((tendsto_const_nhds.mul hη).mul (hB2.add tendsto_const_nhds))
  exact (((Real.continuous_sqrt.tendsto _).comp hrad).add hB).div_const μ

/-- A nonnegative non-increasing threshold sequence
$k \mapsto \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ (\eta\ k)\ (B\ k)$ converges to its
infimum. -/
theorem tendsto_inexactSgdBoundDelta_ciInf {μ : ℝ} {η B : ℕ → ℝ} (hμ : 0 < μ)
    (hη_anti : Antitone η) (hη_nonneg : ∀ k, 0 ≤ η k) (hB_anti : Antitone B)
    (hB_nonneg : ∀ k, 0 ≤ B k) (σ : ℝ) :
    Tendsto (fun k ↦ inexactSgdBoundDelta μ σ (η k) (B k)) atTop
      (𝓝 (⨅ k, inexactSgdBoundDelta μ σ (η k) (B k))) := by
  refine tendsto_atTop_ciInf (antitone_inexactSgdBoundDelta hμ hη_anti hη_nonneg hB_anti
    hB_nonneg σ) ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact inexactSgdBoundDelta_nonneg hμ (hη_nonneg k) (hB_nonneg k) σ

/-- Identification of the limit threshold with the infimum over $k \in \mathbb{N}$ for monotone
non-increasing $\eta$ and $B$. -/
private lemma inexactSgdBoundDelta_lim_eq_ciInf {μ σ ηLim BLim : ℝ} {η B : ℕ → ℝ} (hμ : 0 < μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_anti : Antitone η) (hB_nonneg : ∀ k, 0 ≤ B k)
    (hB_anti : Antitone B) (hη_lim : Tendsto η atTop (𝓝 ηLim))
    (hB_lim : Tendsto B atTop (𝓝 BLim)) :
    inexactSgdBoundDelta μ σ ηLim BLim = ⨅ k, inexactSgdBoundDelta μ σ (η k) (B k) :=
  tendsto_nhds_unique (tendsto_inexactSgdBoundDelta hη_lim hB_lim)
    (tendsto_inexactSgdBoundDelta_ciInf hμ hη_anti hη_nonneg hB_anti hB_nonneg σ)

/-- Invariance of upper bounds $\delta \ge \delta_{k_0}$: if $D_{k_0} \le \delta$ and
$\delta \ge \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ (\eta\ k)\ (B\ k)$ for all $k \ge k_0$,
then $D_k \le \delta$ for all $k \ge k_0$. -/
private lemma le_of_inexactSgdRecursion_ge {μ σ δ : ℝ} {η B D : ℕ → ℝ} {k₀ : ℕ}
    (hμ : 0 < μ) (hη_nonneg : ∀ k ≥ k₀, 0 ≤ η k) (hη_le : ∀ k ≥ k₀, η k ≤ 1 / μ)
    (hB_nonneg : ∀ k ≥ k₀, 0 ≤ B k) (hD_nonneg : ∀ k ≥ k₀, 0 ≤ D k)
    (hrec : ∀ k ≥ k₀,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hδ_ge : ∀ k ≥ k₀, inexactSgdBoundDelta μ σ (η k) (B k) ≤ δ) (hD0 : D k₀ ≤ δ) :
    ∀ k ≥ k₀, D k ≤ δ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hD0
  | succ j hj ih =>
    have hδ_nonneg : 0 ≤ δ := (hD_nonneg k₀ le_rfl).trans hD0
    have h1 : 0 ≤ 1 - μ * η j := by
      have hmul : μ * η j ≤ 1 := (le_div_iff₀' hμ).mp (hη_le j hj)
      linarith
    have hterm1 : (1 - μ * η j) * D j ^ 2 ≤ (1 - μ * η j) * δ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hD_nonneg j hj) ih 2) h1
    have hterm2 : 2 * η j * B j * D j ≤ 2 * η j * B j * δ :=
      mul_le_mul_of_nonneg_left ih
        (mul_nonneg (mul_nonneg (by norm_num) (hη_nonneg j hj)) (hB_nonneg j hj))
    have hstep := step_bound_of_inexactSgdBoundDelta_le hμ (hη_nonneg j hj) (hδ_ge j hj)
    have hnext_sq : D (j + 1) ^ 2 ≤ δ ^ 2 := by linarith [hrec j hj, hterm1, hterm2, hstep]
    have hsqrt := Real.sqrt_le_sqrt hnext_sq
    rwa [Real.sqrt_sq (hD_nonneg (j + 1) (hj.trans (Nat.le_succ j))),
      Real.sqrt_sq hδ_nonneg] at hsqrt

/-- Explicit uniform upper bound $D_k \le \max(D_0, \delta_0)$ for any nonnegative sequence $D$
satisfying the inexact SGD recursion with non-increasing step sizes $\eta_k \le 1 / \mu$ and
non-increasing error bounds $B_k \ge 0$. -/
theorem exists_nonneg_bound_of_inexactSgdRecursion {μ σ : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B) (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k) :
    ∀ k, D k ≤ max (D 0) (inexactSgdBoundDelta μ σ (η 0) (B 0)) := by
  let M := max (D 0) (inexactSgdBoundDelta μ σ (η 0) (B 0))
  have hanti := antitone_inexactSgdBoundDelta hμ hη_anti hη_nonneg hB_anti hB_nonneg σ
  have hbound := le_of_inexactSgdRecursion_ge (k₀ := 0) (δ := M) hμ
    (fun k _ ↦ hη_nonneg k) (fun k _ ↦ hη_le k) (fun k _ ↦ hB_nonneg k)
    (fun k _ ↦ hD_nonneg k) (fun k _ ↦ hrec k)
    (fun k _ ↦ (hanti (Nat.zero_le k)).trans (le_max_right _ _)) (le_max_left _ _)
  exact fun k ↦ hbound k (Nat.zero_le k)

/-- Uniform boundedness and filter boundedness/coboundedness of both $D$ and $D^2$ under the
inexact SGD recursion, ensuring `Filter.limsup` is free of unbounded-set defaults. -/
theorem isBoundedUnder_of_inexactSgdRecursion {μ σ : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B) (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k) :
    (∃ M ≥ 0, ∀ k, D k ≤ M) ∧
      IsBoundedUnder (· ≤ ·) atTop D ∧
      IsCoboundedUnder (· ≤ ·) atTop D ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ D k ^ 2) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ D k ^ 2) := by
  let M := max (D 0) (inexactSgdBoundDelta μ σ (η 0) (B 0))
  have hDM : ∀ k, D k ≤ M :=
    exists_nonneg_bound_of_inexactSgdRecursion hμ hη_nonneg hη_le hη_anti hB_nonneg hB_anti
      hD_nonneg hrec
  have hM0 : 0 ≤ M := (hD_nonneg 0).trans (hDM 0)
  have hDsqM : ∀ k, D k ^ 2 ≤ M ^ 2 := fun k ↦ pow_le_pow_left₀ (hD_nonneg k) (hDM k) 2
  exact ⟨⟨M, hM0, hDM⟩, ⟨M, eventually_map.mpr (Eventually.of_forall hDM)⟩,
    isCoboundedUnder_le_of_le atTop hD_nonneg,
    ⟨M ^ 2, eventually_map.mpr (Eventually.of_forall hDsqM)⟩,
    isCoboundedUnder_le_of_le atTop fun k ↦ sq_nonneg (D k)⟩

/-- Core dichotomy step for the general recursion: for any threshold
$\delta' > \inf_k \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ (\eta\ k)\ (B\ k)$, either $D_k \le
\delta'$ eventually or $D_k \to \delta'$. -/
private lemma eventually_le_or_tendsto_of_inexactSgdRecursion {μ σ δ' : ℝ} {η B D : ℕ → ℝ}
    (hμ : 0 < μ) (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hδ' : (⨅ k, inexactSgdBoundDelta μ σ (η k) (B k)) < δ') :
    (∀ᶠ k in atTop, D k ≤ δ') ∨ Tendsto D atTop (𝓝 δ') := by
  have htend := tendsto_inexactSgdBoundDelta_ciInf hμ hη_anti hη_nonneg hB_anti hB_nonneg σ
  have hinf_nonneg : 0 ≤ ⨅ k, inexactSgdBoundDelta μ σ (η k) (B k) :=
    Real.iInf_nonneg fun k ↦ inexactSgdBoundDelta_nonneg hμ (hη_nonneg k) (hB_nonneg k) σ
  have hδ'_pos : 0 < δ' := hinf_nonneg.trans_lt hδ'
  obtain ⟨k₀, hk₀⟩ := (htend.eventually (gt_mem_nhds hδ')).exists_forall_of_atTop
  by_cases hex : ∃ k₁ ≥ k₀, D k₁ ≤ δ'
  · rcases hex with ⟨k₁, hk₁, hDk₁⟩
    refine Or.inl (eventually_atTop.mpr ⟨k₁, le_of_inexactSgdRecursion_ge (k₀ := k₁) hμ
      (fun k _ ↦ hη_nonneg k) (fun k _ ↦ hη_le k) (fun k _ ↦ hB_nonneg k)
      (fun k _ ↦ hD_nonneg k) (fun k _ ↦ hrec k)
      (fun k hk ↦ (hk₀ k (hk₁.trans hk)).le) hDk₁⟩)
  · right
    push Not at hex
    have hstep_diff : ∀ k ≥ k₀,
        D (k + 1) ^ 2 - δ' ^ 2 ≤ (1 - μ / 2 * η k) * (D k ^ 2 - δ' ^ 2) := by
      intro k hk
      have hDk_gt : δ' < D k := hex k hk
      have hδk_le : inexactSgdBoundDelta μ σ (η k) (B k) ≤ δ' := (hk₀ k hk).le
      have hF := step_bound_of_inexactSgdBoundDelta_le hμ (hη_nonneg k) hδk_le
      have hdiff_le_sq : D k - δ' ≤ (D k ^ 2 - δ' ^ 2) / (2 * δ') := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [hDk_gt]
      have h2B_le : 2 * B k / μ ≤ δ' :=
        (two_mul_div_le_inexactSgdBoundDelta hμ (hη_nonneg k) (hB_nonneg k) σ).trans hδk_le
      have hB_div : B k / δ' ≤ μ / 2 := by
        rw [div_le_iff₀ hδ'_pos]
        linarith [(div_le_iff₀ hμ).mp h2B_le]
      have hsq_pos : 0 ≤ D k ^ 2 - δ' ^ 2 := by nlinarith [hDk_gt, hδ'_pos]
      have hcross : 2 * η k * B k * (D k - δ') ≤ μ / 2 * η k * (D k ^ 2 - δ' ^ 2) := by
        calc
          2 * η k * B k * (D k - δ') ≤
              2 * η k * B k * ((D k ^ 2 - δ' ^ 2) / (2 * δ')) :=
            mul_le_mul_of_nonneg_left hdiff_le_sq
              (mul_nonneg (mul_nonneg (by norm_num) (hη_nonneg k)) (hB_nonneg k))
          _ = η k * (B k / δ') * (D k ^ 2 - δ' ^ 2) := by
            have hδ'0 : δ' ≠ 0 := hδ'_pos.ne'
            field_simp
          _ ≤ η k * (μ / 2) * (D k ^ 2 - δ' ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_div (hη_nonneg k)) hsq_pos
          _ = μ / 2 * η k * (D k ^ 2 - δ' ^ 2) := by ring
      linarith [hrec k, hF, hcross]
    have hprod_bound : ∀ n ≥ k₀,
        D n ^ 2 - δ' ^ 2 ≤
          (∏ i ∈ Finset.Ico k₀ n, (1 - μ / 2 * η i)) * (D k₀ ^ 2 - δ' ^ 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.prod_Ico_succ_top hm]
        have h1_nonneg : 0 ≤ 1 - μ / 2 * η m := by
          linarith [(le_div_iff₀' hμ).mp (hη_le m)]
        calc
          D (m + 1) ^ 2 - δ' ^ 2 ≤ (1 - μ / 2 * η m) * (D m ^ 2 - δ' ^ 2) := hstep_diff m hm
          _ ≤ (1 - μ / 2 * η m) *
                ((∏ i ∈ Finset.Ico k₀ m, (1 - μ / 2 * η i)) * (D k₀ ^ 2 - δ' ^ 2)) :=
            mul_le_mul_of_nonneg_left ih h1_nonneg
          _ = ((∏ i ∈ Finset.Ico k₀ m, (1 - μ / 2 * η i)) * (1 - μ / 2 * η m)) *
                (D k₀ ^ 2 - δ' ^ 2) := by ring
    have hprod_zero :
        Tendsto (fun n ↦ ∏ i ∈ Finset.Ico k₀ n, (1 - μ / 2 * η i)) atTop (𝓝 0) :=
      ProbabilityTheory.tendsto_prod_one_sub_mul_zero hη_nonneg hη_ns (half_pos hμ)
        (m := k₀) fun k _ ↦ by linarith [(le_div_iff₀' hμ).mp (hη_le k)]
    have hrhs_zero :
        Tendsto (fun n ↦ (∏ i ∈ Finset.Ico k₀ n, (1 - μ / 2 * η i)) * (D k₀ ^ 2 - δ' ^ 2))
          atTop (𝓝 0) := by
      simpa only [zero_mul] using hprod_zero.mul_const (D k₀ ^ 2 - δ' ^ 2)
    have hdiff_zero : Tendsto (fun n ↦ D n ^ 2 - δ' ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop k₀] with n hn using by nlinarith [hex n hn, hδ'_pos]
      · filter_upwards [eventually_ge_atTop k₀] with n hn using hprod_bound n hn
    have hsq_tend : Tendsto (fun n ↦ D n ^ 2) atTop (𝓝 (δ' ^ 2)) := by
      have h := hdiff_zero.add_const (δ' ^ 2)
      rw [zero_add] at h
      exact h.congr fun n ↦ sub_add_cancel (D n ^ 2) (δ' ^ 2)
    have hsqrt_tend := (Real.continuous_sqrt.tendsto _).comp hsq_tend
    rw [Real.sqrt_sq hδ'_pos.le] at hsqrt_tend
    exact hsqrt_tend.congr fun n ↦ Real.sqrt_sq (hD_nonneg n)

/-- Eventual upper bound for the inexact SGD recursion: for every
$\delta > \inf_k \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ (\eta\ k)\ (B\ k)$, eventually
$D_k \le \delta$. -/
theorem eventually_le_of_inexactSgdRecursion {μ σ δ : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hδ : (⨅ k, inexactSgdBoundDelta μ σ (η k) (B k)) < δ) :
    ∀ᶠ k in atTop, D k ≤ δ := by
  let δ' := ((⨅ k, inexactSgdBoundDelta μ σ (η k) (B k)) + δ) / 2
  have hδ'1 : (⨅ k, inexactSgdBoundDelta μ σ (η k) (B k)) < δ' := by dsimp [δ']; linarith
  have hδ'2 : δ' < δ := by dsimp [δ']; linarith
  rcases eventually_le_or_tendsto_of_inexactSgdRecursion hμ hη_nonneg hη_le hη_anti hη_ns
      hB_nonneg hB_anti hD_nonneg hrec hδ'1 with hev | htend
  · filter_upwards [hev] with k hk using hk.trans hδ'2.le
  · filter_upwards [htend.eventually (gt_mem_nhds hδ'2)] with k hk using hk.le

/-- Infimum-form asymptotic bound for the inexact SGD recursion:
$\limsup_{k \to \infty} D_k \le \inf_k \delta_k$ and
$\limsup_{k \to \infty} D_k^2 \le (\inf_k \delta_k)^2$, and in particular
$\limsup_{k \to \infty} D_k \le \delta$ for every $\delta > \inf_k \delta_k$. -/
theorem technical_lemma_sequence_ciInf {μ σ : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k) :
    let δInf := ⨅ k, inexactSgdBoundDelta μ σ (η k) (B k)
    (∀ δ > δInf, Filter.limsup D atTop ≤ δ) ∧
      Filter.limsup D atTop ≤ δInf ∧
      Filter.limsup (fun k ↦ D k ^ 2) atTop ≤ δInf ^ 2 := by
  intro δInf
  have hbdd := isBoundedUnder_of_inexactSgdRecursion hμ hη_nonneg hη_le hη_anti hB_nonneg
    hB_anti hD_nonneg hrec
  have h_forall : ∀ δ > δInf, Filter.limsup D atTop ≤ δ := fun δ hδ ↦
    Filter.limsup_le_of_le hbdd.2.2.1
      (eventually_le_of_inexactSgdRecursion hμ hη_nonneg hη_le hη_anti hη_ns hB_nonneg hB_anti
        hD_nonneg hrec hδ)
  have h_sq_le : Filter.limsup (fun k ↦ D k ^ 2) atTop ≤ δInf ^ 2 := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    have hinf_nonneg : 0 ≤ δInf :=
      Real.iInf_nonneg fun k ↦ inexactSgdBoundDelta_nonneg hμ (hη_nonneg k) (hB_nonneg k) σ
    have hy_pos : 0 < y := (sq_nonneg δInf).trans_lt hy
    have hδ_gt : δInf < Real.sqrt y :=
      (Real.sqrt_sq hinf_nonneg).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg δInf) hy)
    have hev := eventually_le_of_inexactSgdRecursion hμ hη_nonneg hη_le hη_anti hη_ns
      hB_nonneg hB_anti hD_nonneg hrec hδ_gt
    refine Filter.limsup_le_of_le hbdd.2.2.2.2 ?_
    filter_upwards [hev] with k hk using
      (pow_le_pow_left₀ (hD_nonneg k) hk 2).trans_eq (Real.sq_sqrt hy_pos.le)
  exact ⟨h_forall, le_of_forall_gt_imp_ge_of_dense h_forall, h_sq_le⟩

/-- Asymptotic $\limsup$ bound for the inexact SGD recursion: if $\eta_k \in (0, 1/\mu]$ is
non-increasing and non-summable with $\eta_k \to \eta_{\mathrm{lim}}$, $B_k \ge 0$ is
non-increasing with $B_k \to B_{\mathrm{lim}}$, and $D_k \ge 0$ satisfies the inexact SGD
recursion, then $\limsup_{k \to \infty} D_k \le \delta$ for every
$\delta > \mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta_{\mathrm{lim}}\ B_{\mathrm{lim}}$. -/
theorem technical_lemma_sequence {μ σ ηLim BLim δ : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_pos : ∀ k, 0 < η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hη_lim : Tendsto η atTop (𝓝 ηLim)) (hB_lim : Tendsto B atTop (𝓝 BLim))
    (hδ : inexactSgdBoundDelta μ σ ηLim BLim < δ) :
    Filter.limsup D atTop ≤ δ := by
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ (hη_pos k).le
  rw [inexactSgdBoundDelta_lim_eq_ciInf hμ hη_nonneg hη_anti hB_nonneg hB_anti hη_lim hB_lim] at hδ
  exact (technical_lemma_sequence_ciInf hμ hη_nonneg hη_le hη_anti hη_ns hB_nonneg hB_anti
    hD_nonneg hrec).1 δ hδ

/-- Sharp limit form of `technical_lemma_sequence`:
$\limsup_{k \to \infty} D_k \le
\mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta_{\mathrm{lim}}\ B_{\mathrm{lim}}$. -/
theorem limsup_le_inexactSgdBoundDelta {μ σ ηLim BLim : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_pos : ∀ k, 0 < η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hη_lim : Tendsto η atTop (𝓝 ηLim)) (hB_lim : Tendsto B atTop (𝓝 BLim)) :
    Filter.limsup D atTop ≤ inexactSgdBoundDelta μ σ ηLim BLim := by
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ (hη_pos k).le
  rw [inexactSgdBoundDelta_lim_eq_ciInf hμ hη_nonneg hη_anti hB_nonneg hB_anti hη_lim hB_lim]
  exact (technical_lemma_sequence_ciInf hμ hη_nonneg hη_le hη_anti hη_ns hB_nonneg hB_anti
    hD_nonneg hrec).2.1

/-- Mean-square limit form of `technical_lemma_sequence`:
$\limsup_{k \to \infty} D_k^2 \le
(\mathrm{inexactSgdBoundDelta}\ \mu\ \sigma\ \eta_{\mathrm{lim}}\ B_{\mathrm{lim}})^2$. -/
theorem limsup_sq_le_sq_inexactSgdBoundDelta {μ σ ηLim BLim : ℝ} {η B D : ℕ → ℝ} (hμ : 0 < μ)
    (hη_pos : ∀ k, 0 < η k) (hη_le : ∀ k, η k ≤ 1 / μ) (hη_anti : Antitone η)
    (hη_ns : ¬ Summable η) (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hD_nonneg : ∀ k, 0 ≤ D k)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η k) * D k ^ 2 + 2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
          2 * η k * B k * D k)
    (hη_lim : Tendsto η atTop (𝓝 ηLim)) (hB_lim : Tendsto B atTop (𝓝 BLim)) :
    Filter.limsup (fun k ↦ D k ^ 2) atTop ≤ (inexactSgdBoundDelta μ σ ηLim BLim) ^ 2 := by
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ (hη_pos k).le
  rw [inexactSgdBoundDelta_lim_eq_ciInf hμ hη_nonneg hη_anti hB_nonneg hB_anti hη_lim hB_lim]
  exact (technical_lemma_sequence_ciInf hμ hη_nonneg hη_le hη_anti hη_ns hB_nonneg hB_anti
    hD_nonneg hrec).2.2

/-- Non-increasing upper-envelope construction: for any uniformly bounded-above sequence
$u : \mathbb{N} \to \mathbb{R}$ and any $B_{\mathrm{lim}} \ge 0$ with
$\limsup_{k \to \infty} u_k \le B_{\mathrm{lim}}$, there exists a nonnegative non-increasing
sequence $B : \mathbb{N} \to \mathbb{R}$ dominating $u$ pointwise and converging to
$B_{\mathrm{lim}}$. -/
theorem exists_antitone_upper_bound_tendsto {u : ℕ → ℝ} {BLim : ℝ}
    (hbdd : ∃ M, ∀ k, u k ≤ M) (hBLim : 0 ≤ BLim) (hlim : Filter.limsup u atTop ≤ BLim) :
    ∃ B : ℕ → ℝ,
      (∀ k, 0 ≤ B k) ∧ Antitone B ∧ (∀ k, u k ≤ B k) ∧ Tendsto B atTop (𝓝 BLim) := by
  rcases hbdd with ⟨M, hM⟩
  let S : ℕ → Set ℝ := fun k ↦ {x : ℝ | ∃ j ≥ k, u j = x}
  have hne : ∀ k, (S k).Nonempty := fun k ↦ ⟨u k, k, le_rfl, rfl⟩
  have hbdd_S : ∀ k, BddAbove (S k) := fun k ↦ ⟨M, by rintro _ ⟨j, _, rfl⟩; exact hM j⟩
  let B : ℕ → ℝ := fun k ↦ max BLim (sSup (S k))
  refine ⟨B, fun k ↦ hBLim.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    exact max_le_max_left BLim (csSup_le_csSup (hbdd_S k₁) (hne k₂) fun _ ⟨j, hj, hx⟩ ↦
      ⟨j, hk.trans hj, hx⟩)
  · exact fun k ↦ (le_csSup (hbdd_S k) ⟨k, le_rfl, rfl⟩).trans (le_max_right _ _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : Filter.limsup u atTop < BLim + ε / 2 := by linarith
    have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
    obtain ⟨N, hN⟩ := (Filter.eventually_lt_of_limsup_lt hlt hu_bdd).exists_forall_of_atTop
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsup_le : sSup (S k) ≤ BLim + ε / 2 := by
      refine csSup_le (hne k) ?_
      rintro _ ⟨j, hj, rfl⟩
      exact (hN j (hk.trans hj)).le
    have hBk_ge : BLim ≤ B k := le_max_left _ _
    have hBk_le : B k ≤ BLim + ε / 2 := max_le (by linarith) hsup_le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hBk_ge)]
    linarith

/-! ### Harmonic step-size schedule and sublinear iterate bound -/

/-- Harmonic step-size schedule $\eta_k = 2 \mu / (\mu^2 k + 8 L^2)$ tailored to $\mu$-strongly
convex, $L$-smooth stochastic gradient descent. -/
noncomputable def harmonicStepSize (μ L : ℝ) (k : ℕ) : ℝ :=
  2 * μ / (μ ^ 2 * (k : ℝ) + 8 * L ^ 2)

/-- Definitional expansion of `harmonicStepSize`. -/
lemma harmonicStepSize_def (μ L : ℝ) (k : ℕ) :
    harmonicStepSize μ L k = 2 * μ / (μ ^ 2 * (k : ℝ) + 8 * L ^ 2) := by
  rfl

/-- Initial value $\eta_0 = \mu / (4 L^2)$ of `harmonicStepSize`. -/
@[simp, grind =]
lemma harmonicStepSize_zero (μ L : ℝ) :
    harmonicStepSize μ L 0 = μ / (4 * L ^ 2) := by
  rw [harmonicStepSize_def]
  simp only [CharP.cast_eq_zero, mul_zero, zero_add]
  have h : 8 * L ^ 2 = 2 * (4 * L ^ 2) := by ring
  rw [h, mul_div_mul_left _ _ two_ne_zero]

/-- Condition-number representation $\eta_k = \frac{1}{\mu} \frac{2}{k + 8 (L / \mu)^2}$ of
`harmonicStepSize` when $\mu \ne 0$. -/
lemma harmonicStepSize_eq_one_div_mul {μ : ℝ} (hμ : μ ≠ 0) (L : ℝ) (k : ℕ) :
    harmonicStepSize μ L k = 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  rw [harmonicStepSize_def]; field_simp

/-- Relation between `harmonicStepSize` and `ProbabilityTheory.polyStepSize` when $\mu > 0$
and $L > 0$. -/
private lemma harmonicStepSize_eq_polyStepSize {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    harmonicStepSize μ L = ProbabilityTheory.polyStepSize (2 / μ) (8 * (L / μ) ^ 2) 1 := by
  ext k
  rw [harmonicStepSize_eq_one_div_mul hμ.ne', ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
  have hq : 0 < (L / μ) ^ 2 := sq_pos_of_pos (div_pos hL hμ)
  have hden : 0 < (k : ℝ) + 8 * (L / μ) ^ 2 := by positivity
  field_simp

/-- Every term of `harmonicStepSize μ L` is strictly positive when $\mu > 0$ and $L > 0$. -/
lemma harmonicStepSize_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (k : ℕ) :
    0 < harmonicStepSize μ L k := by
  rw [harmonicStepSize_def]; exact div_pos (by positivity) (by positivity)

/-- Every term of `harmonicStepSize μ L` is nonnegative when $\mu \ge 0$. -/
lemma harmonicStepSize_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (L : ℝ) (k : ℕ) :
    0 ≤ harmonicStepSize μ L k := by
  rw [harmonicStepSize_def]; exact div_nonneg (mul_nonneg zero_le_two hμ) (by positivity)

/-- For $\mu \ge 0$ and $L > 0$, `harmonicStepSize μ L` is non-increasing (`Antitone`). -/
theorem antitone_harmonicStepSize {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    Antitone (harmonicStepSize μ L) := fun k₁ k₂ hk ↦ by
  rw [harmonicStepSize_def, harmonicStepSize_def]
  refine div_le_div_of_nonneg_left (mul_nonneg zero_le_two hμ) (by positivity) ?_
  have hk_cast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  nlinarith [sq_nonneg μ]

/-- For $\mu > 0$ and $L > 0$, `harmonicStepSize μ L` is a Robbins–Monro step-size schedule. -/
theorem isRobbinsMonroStepSize_harmonicStepSize {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    ProbabilityTheory.IsRobbinsMonroStepSize (harmonicStepSize μ L) := by
  rw [harmonicStepSize_eq_polyStepSize hμ hL]
  exact ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one (by positivity)
    (mul_pos (by norm_num) (sq_pos_of_pos (div_pos hL hμ)))

/-- For $\mu > 0$ and $L > 0$, `harmonicStepSize μ L` is not summable in $\mathbb{R}$. -/
theorem not_summable_harmonicStepSize {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    ¬ Summable (harmonicStepSize μ L) :=
  (isRobbinsMonroStepSize_harmonicStepSize hμ hL).not_summable

/-- For $\mu > 0$ and $L > 0$, `harmonicStepSize μ L` converges to $0$. -/
theorem tendsto_harmonicStepSize_zero {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    Tendsto (harmonicStepSize μ L) atTop (𝓝 0) :=
  (isRobbinsMonroStepSize_harmonicStepSize hμ hL).tendsto_zero

/-- For $\mu > 0$ and $\mu \le L$, every step size of `harmonicStepSize μ L` satisfies
$\eta_k \le \mu / (4 L^2) \le 1 / \mu$. -/
lemma harmonicStepSize_le_inv {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    harmonicStepSize μ L k ≤ 1 / μ := by
  have hL : 0 < L := hμ.trans_le hμL
  have hk0 := antitone_harmonicStepSize hμ.le hL (Nat.zero_le k)
  rw [harmonicStepSize_zero] at hk0
  exact hk0.trans ((div_le_div_iff₀ (by positivity) hμ).mpr (by nlinarith))

/-- Telescoping bound for one-step additive inequalities $W_{i+1} \le W_i + g_i$. -/
private lemma telescope_add_le {W g : ℕ → ℝ} (hstep : ∀ i, W (i + 1) ≤ W i + g i) (k : ℕ) :
    W (k + 1) ≤ W 0 + ∑ i ∈ Finset.range (k + 1), g i := by
  induction k with
  | zero => simpa using hstep 0
  | succ m ih => rw [Finset.sum_range_succ]; linarith [hstep (m + 1)]

/-- Elementary harmonic-sum comparison: for $u > 0$ and $k \in \mathbb{N}$,
$\sum_{i=0}^k \frac{1}{i + u} \le \frac{1}{u} + \log(1 + k / u)$. -/
private lemma sum_one_div_add_le_inv_add_log {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + u) ≤ 1 / u + Real.log (1 + (k : ℝ) / u) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : 0 < (m : ℝ) + u := by positivity
    have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) + u := by positivity
    have hstep :
        1 / (((m + 1 : ℕ) : ℝ) + u) ≤
          Real.log (((m + 1 : ℕ) : ℝ) + u) - Real.log ((m : ℝ) + u) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hsub :
          ((m : ℝ) + u) / (((m + 1 : ℕ) : ℝ) + u) - 1 = -(1 / (((m + 1 : ℕ) : ℝ) + u)) := by
        push_cast
        have hne : (m : ℝ) + 1 + u ≠ 0 := by positivity
        field_simp; ring
      rw [hsub] at hlog; linarith
    have hlog_eq : ∀ n : ℕ, Real.log (1 + (n : ℝ) / u) = Real.log ((n : ℝ) + u) - Real.log u := by
      intro n
      have hn_pos : 0 < (n : ℝ) + u := by positivity
      have heq : 1 + (n : ℝ) / u = ((n : ℝ) + u) / u := by field_simp; ring
      rw [heq, Real.log_div hn_pos.ne' hu.ne']
    rw [hlog_eq m] at ih
    rw [hlog_eq (m + 1)]
    linarith

/-- Sublinear $O(\log(k + 8\kappa^2) / (k + 8\kappa^2))$ recursion bound for the harmonic
step-size schedule `harmonicStepSize μ L`: if $\mu > 0$, $L > 0$, and $D : \mathbb{N} \to
\mathbb{R}$ satisfies $D_{k+1}^2 \le (1 - \mu \eta_k) D_k^2 + 4 \eta_k^2 \sigma^2$ for all
$k \in \mathbb{N}$, then
$D_{k+1}^2 \le \frac{1}{k + 8(L/\mu)^2} \left(8(L/\mu)^2 D_0^2 + \frac{2\sigma^2}{L^2} +
\frac{16\sigma^2}{\mu^2} \log\left(1 + \frac{k}{8(L/\mu)^2}\right)\right)$. -/
theorem convergence_one_over_k_x {μ L σ : ℝ} {D : ℕ → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L k) * D k ^ 2 + 4 * harmonicStepSize μ L k ^ 2 * σ ^ 2)
    (k : ℕ) :
    D (k + 1) ^ 2 ≤
      1 / ((k : ℝ) + 8 * (L / μ) ^ 2) *
        (8 * (L / μ) ^ 2 * D 0 ^ 2 + 2 * σ ^ 2 / L ^ 2 +
          16 * σ ^ 2 / μ ^ 2 * Real.log (1 + (k : ℝ) / (8 * (L / μ) ^ 2))) := by
  let W : ℕ → ℝ := fun n ↦ (μ ^ 2 * ((n : ℝ) - 1) + 8 * L ^ 2) * D n ^ 2
  have hstep : ∀ i : ℕ, W (i + 1) ≤ W i + 16 * μ ^ 2 * σ ^ 2 / (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) := by
    intro i
    have ha_pos : 0 < μ ^ 2 * (i : ℝ) + 8 * L ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hrec i) ha_pos.le
    have hrhs :
        (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) *
            ((1 - μ * harmonicStepSize μ L i) * D i ^ 2 + 4 * harmonicStepSize μ L i ^ 2 * σ ^ 2) =
          (μ ^ 2 * (i : ℝ) + 8 * L ^ 2 - 2 * μ ^ 2) * D i ^ 2 +
            16 * μ ^ 2 * σ ^ 2 / (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) := by
      rw [harmonicStepSize_def]
      have ha_ne : μ ^ 2 * (i : ℝ) + 8 * L ^ 2 ≠ 0 := ha_pos.ne'
      field_simp; ring
    rw [hrhs] at hmul
    have hWi : W (i + 1) = (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) * D (i + 1) ^ 2 := by
      dsimp [W]; push_cast; ring
    have hle_Wi : (μ ^ 2 * (i : ℝ) + 8 * L ^ 2 - 2 * μ ^ 2) * D i ^ 2 ≤ W i := by
      dsimp [W]; nlinarith [sq_nonneg (D i), sq_nonneg μ]
    linarith
  have htel := telescope_add_le hstep k
  have hW0 : W 0 ≤ 8 * L ^ 2 * D 0 ^ 2 := by
    simp only [W, CharP.cast_eq_zero, zero_sub]; nlinarith [sq_nonneg (D 0), sq_nonneg μ]
  let u := 8 * (L / μ) ^ 2
  have hu_pos : 0 < u := mul_pos (by norm_num) (sq_pos_of_pos (div_pos hL hμ))
  have hsum_eq :
      (∑ i ∈ Finset.range (k + 1), 16 * μ ^ 2 * σ ^ 2 / (μ ^ 2 * (i : ℝ) + 8 * L ^ 2)) =
        16 * σ ^ 2 * ∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hden1 : μ ^ 2 * (i : ℝ) + 8 * L ^ 2 ≠ 0 := by positivity
    have hden2 : (i : ℝ) + 8 * (L / μ) ^ 2 ≠ 0 := by positivity
    field_simp
  have hsum_le :=
    mul_le_mul_of_nonneg_left (sum_one_div_add_le_inv_add_log hu_pos k)
      (by positivity : 0 ≤ 16 * σ ^ 2)
  have hWk1 : W (k + 1) = μ ^ 2 * ((k : ℝ) + u) * D (k + 1) ^ 2 := by
    dsimp [W, u]; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp; push_cast; ring
  have htotal :
      μ ^ 2 * ((k : ℝ) + u) * D (k + 1) ^ 2 ≤
        8 * L ^ 2 * D 0 ^ 2 + 16 * σ ^ 2 * (1 / u + Real.log (1 + (k : ℝ) / u)) := by
    linarith [htel, hW0, hsum_eq, hsum_le, hWk1]
  rw [← le_div_iff₀' (mul_pos (sq_pos_of_pos hμ) (by positivity))] at htotal
  refine htotal.trans_eq ?_
  dsimp [u]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hk_pos : (k : ℝ) + 8 * (L / μ) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Elementary numerical bound $\exp 2 < 8$ (hence $\exp 1 < 8$ and $\log 8 > 2$). -/
private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : (13 / 14 : ℝ) ≤ Real.exp (-(1 / 14 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 14 : ℝ))]
  have hpow := pow_le_pow_left₀ (by norm_num) h1 28
  rw [← Real.exp_nat_mul, (by norm_num : (28 : ℕ) * -(1 / 14 : ℝ) = -2), Real.exp_neg] at hpow
  have hinv : (1 / 8 : ℝ) < (Real.exp 2)⁻¹ :=
    (by norm_num : (1 / 8 : ℝ) < (13 / 14 : ℝ) ^ 28).trans_le hpow
  rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)] at hinv
  simpa using hinv

/-- For $u \ge 8$, $\log u > 2$. -/
private lemma two_lt_log_of_eight_le {u : ℝ} (hu : 8 ≤ u) : 2 < Real.log u := by
  have hlt := Real.log_lt_log (Real.exp_pos 2) (exp_two_lt_eight.trans_le hu)
  rwa [Real.log_exp] at hlt

/-- Shifted denominator ratio bound $1 / (m + u) \le 2 / (m + 1 + u)$ for $u \ge 1$. -/
private lemma one_div_nat_add_le_two_div_succ {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    1 / ((m : ℝ) + u) ≤ 2 / (((m + 1 : ℕ) : ℝ) + u) := by
  have hm : 0 < (m : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1 : 0 < ((m + 1 : ℕ) : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  rw [div_le_div_iff₀ hm hm1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- All-index explicit polynomial sublinear bound for exact SGD with `harmonicStepSize μ L`:
when $\mu > 0$ and $\mu \le L$, for every $k \in \mathbb{N}$,
$D_k^2 \le \frac{A_0 + B_0 \log(k + 8(L/\mu)^2)}{k + 8(L/\mu)^2}$ with explicit polynomial
constants $A_0 = 16 (L / \mu)^2 D_0^2 + 4 \sigma^2 / L^2 \ge 0$ and
$B_0 = 32 \sigma^2 / \mu^2 \ge 0$. -/
theorem convergence_one_over_k_x_all {μ L σ : ℝ} {D : ℕ → ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L k) * D k ^ 2 + 4 * harmonicStepSize μ L k ^ 2 * σ ^ 2)
    (k : ℕ) :
    D k ^ 2 ≤
      ((16 * (L / μ) ^ 2 * D 0 ^ 2 + 4 * σ ^ 2 / L ^ 2) +
          (32 * σ ^ 2 / μ ^ 2) * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2)) /
        ((k : ℝ) + 8 * (L / μ) ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  let u := 8 * (L / μ) ^ 2
  have hu8 : 8 ≤ u := by dsimp [u]; nlinarith
  cases k with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add]
    have hlog_pos : 0 < Real.log u := zero_lt_two.trans (two_lt_log_of_eight_le hu8)
    rw [le_div_iff₀ (by linarith : 0 < u)]
    have hnonneg1 : 0 ≤ 4 * σ ^ 2 / L ^ 2 := by positivity
    have hnonneg2 : 0 ≤ 32 * σ ^ 2 / μ ^ 2 * Real.log u := mul_nonneg (by positivity) hlog_pos.le
    dsimp [u] at hnonneg2 ⊢; nlinarith [sq_nonneg (D 0)]
  | succ m =>
    have hbase := convergence_one_over_k_x hμ hL hrec m
    have hratio := one_div_nat_add_le_two_div_succ (by linarith : 1 ≤ u) m
    have hlog_le : Real.log (1 + (m : ℝ) / u) ≤ Real.log (((m + 1 : ℕ) : ℝ) + u) := by
      refine Real.log_le_log (by dsimp [u]; positivity) ?_
      have hdiv_le : (m : ℝ) / u ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m) (by linarith)
      push_cast; linarith
    have hm1_8 : 8 ≤ ((m + 1 : ℕ) : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hlog_pos : 0 < Real.log (((m + 1 : ℕ) : ℝ) + u) :=
      zero_lt_two.trans (two_lt_log_of_eight_le hm1_8)
    have hnum_nonneg :
        0 ≤ 8 * (L / μ) ^ 2 * D 0 ^ 2 + 2 * σ ^ 2 / L ^ 2 +
          16 * σ ^ 2 / μ ^ 2 * Real.log (((m + 1 : ℕ) : ℝ) + u) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) hlog_pos.le)
    have hm_pos : 0 < (m : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      D (m + 1) ^ 2 ≤
          1 / ((m : ℝ) + u) *
            (8 * (L / μ) ^ 2 * D 0 ^ 2 + 2 * σ ^ 2 / L ^ 2 +
              16 * σ ^ 2 / μ ^ 2 * Real.log (((m + 1 : ℕ) : ℝ) + u)) :=
        hbase.trans (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 16 * σ ^ 2 / μ ^ 2)])
          (by positivity))
      _ ≤ 2 / (((m + 1 : ℕ) : ℝ) + u) *
            (8 * (L / μ) ^ 2 * D 0 ^ 2 + 2 * σ ^ 2 / L ^ 2 +
              16 * σ ^ 2 / μ ^ 2 * Real.log (((m + 1 : ℕ) : ℝ) + u)) :=
        mul_le_mul_of_nonneg_right hratio hnum_nonneg
      _ = ((16 * (L / μ) ^ 2 * D 0 ^ 2 + 4 * σ ^ 2 / L ^ 2) +
            (32 * σ ^ 2 / μ ^ 2) * Real.log (((m + 1 : ℕ) : ℝ) + u)) /
          (((m + 1 : ℕ) : ℝ) + u) := by ring

/-- Antitonicity of $x \mapsto \frac{\log x}{x}$ on $\{x > 0 \mid 1 \le \log x\}$. -/
private lemma log_div_le_log_div_of_le {x y : ℝ} (hx : 0 < x) (hlogx : 1 ≤ Real.log x)
    (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hy : 0 < y := hx.trans_le hxy
  have hquot_ge : 1 ≤ y / x := (one_le_div hx).mpr hxy
  have hlog_quot := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hquot_ge)
  rw [Real.log_div hy.ne' hx.ne'] at hlog_quot
  have hmul := le_mul_of_one_le_right (sub_nonneg.mpr hquot_ge) hlogx
  rw [div_le_iff₀ hy]
  calc
    Real.log y ≤ y / x * Real.log x := by linarith
    _ = Real.log x / x * y := by ring

/-- Antitonicity of the sublinear root-mean-square error envelope
$k \mapsto \sqrt{(A + B \log(k + 8\kappa^2)) / (k + 8\kappa^2)}$ when $\kappa \ge 1$, $A \ge 0$,
and $B \ge 0$. -/
theorem antitone_sqrt_add_mul_log_div {κ A B : ℝ} (hκ : 1 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Antitone (fun k : ℕ ↦
      Real.sqrt ((A + B * Real.log ((k : ℝ) + 8 * κ ^ 2)) / ((k : ℝ) + 8 * κ ^ 2))) := by
  intro k₁ k₂ hk
  refine Real.sqrt_le_sqrt ?_
  let x := (k₁ : ℝ) + 8 * κ ^ 2
  let y := (k₂ : ℝ) + 8 * κ ^ 2
  have hx8 : 8 ≤ x := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hx_pos : 0 < x := by linarith
  have hk_cast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have hxy : x ≤ y := by dsimp [x, y]; linarith
  have hlogx : 1 ≤ Real.log x := by linarith [two_lt_log_of_eight_le hx8]
  have htermA : A / y ≤ A / x := div_le_div_of_nonneg_left hA hx_pos hxy
  have htermB : B * (Real.log y / y) ≤ B * (Real.log x / x) :=
    mul_le_mul_of_nonneg_left (log_div_le_log_div_of_le hx_pos hlogx hxy) hB
  calc
    (A + B * Real.log y) / y = A / y + B * (Real.log y / y) := by ring
    _ ≤ A / x + B * (Real.log x / x) := add_le_add htermA htermB
    _ = (A + B * Real.log x) / x := by ring

/-! ### Sublinear derivative recursion bound -/

/-- Integral/mean-value step bound: for $t \ge 8$,
$\frac{\log(t + 1)}{t + 1} \le \frac{1}{2} (\log(t + 1))^2 - \frac{1}{2} (\log t)^2$. -/
private lemma log_div_succ_le_half_sq_log_sub {t : ℝ} (ht : 8 ≤ t) :
    Real.log (t + 1) / (t + 1) ≤ Real.log (t + 1) ^ 2 / 2 - Real.log t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.log x * Real.log x / 2
  have hg_deriv : ∀ x ∈ Set.Icc t (t + 1), HasDerivAt g (Real.log x / x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd := Real.hasDerivAt_log hx_pos.ne'
    convert (hd.mul hd).div_const 2 using 1
    field_simp; ring
  have hcont : ContinuousOn g (Set.Icc t (t + 1)) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.log x / x)
    (by linarith : t < t + 1) hcont fun x hx ↦ hg_deriv x ⟨hx.1.le, hx.2.le⟩
  have hslope :
      (g (t + 1) - g t) / (t + 1 - t) = Real.log (t + 1) ^ 2 / 2 - Real.log t ^ 2 / 2 := by
    dsimp [g]; ring
  rw [hslope] at hc_eq
  have hlogc : 1 ≤ Real.log c := by linarith [two_lt_log_of_eight_le (ht.trans hc_mem.1.le)]
  exact (log_div_le_log_div_of_le (by linarith [hc_mem.1]) hlogc hc_mem.2.le).trans_eq hc_eq

/-- Sharp logarithmic series bound: for $u \ge 8$ and $k \in \mathbb{N}$,
$\sum_{i=0}^k \frac{\log(i + u)}{i + u} \le \frac{1}{2} (\log(k + u))^2$. -/
private lemma sum_log_div_le_half_sq_log {u : ℝ} (hu : 8 ≤ u) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Real.log ((i : ℝ) + u) / ((i : ℝ) + u) ≤
      Real.log ((k : ℝ) + u) ^ 2 / 2 := by
  have htel :
      ∑ i ∈ Finset.range (k + 1), Real.log ((i : ℝ) + u) / ((i : ℝ) + u) ≤
        Real.log u / u + Real.log ((k : ℝ) + u) ^ 2 / 2 - Real.log u ^ 2 / 2 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm8 : 8 ≤ (m : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep := log_div_succ_le_half_sq_log_sub hm8
      have heq : ((m + 1 : ℕ) : ℝ) + u = (m : ℝ) + u + 1 := by push_cast; ring
      rw [heq]; linarith
  have hlog2 : 2 < Real.log u := two_lt_log_of_eight_le hu
  have hbase : Real.log u / u ≤ Real.log u ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  linarith

/-- Weighted Young's inequality $2 \eta B D \le 2 \eta B^2 / \mu + (\mu \eta / 2) D^2$ for
$\mu > 0$ and $\eta \ge 0$. -/
private lemma two_mul_step_error_le {μ η B D : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) :
    2 * η * B * D ≤ 2 * η * B ^ 2 / μ + μ * η / 2 * D ^ 2 := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hdiff :
      2 * η * B ^ 2 / μ + μ * η / 2 * D ^ 2 - 2 * η * B * D =
        η * (2 * B - μ * D) ^ 2 / (2 * μ) := by field_simp; ring
  have hnonneg : 0 ≤ η * (2 * B - μ * D) ^ 2 / (2 * μ) :=
    div_nonneg (mul_nonneg hη (sq_nonneg _)) (by positivity)
  linarith

/-- Sublinear $O(\log(k + 8\kappa^2)^2 / (k + 8\kappa^2))$ bound for the inexact SGD recursion
with harmonic step size `harmonicStepSize μ L` and logarithmically decaying perturbations
$B_k^2 \le (A + B \log(k + 8\kappa^2)) / (k + 8\kappa^2)$ when $\mu > 0$, $\mu \le L$, $A \ge 0$,
and $B \ge 0$. -/
theorem convergence_one_over_k_der_x {μ L σ A B : ℝ} {D B_seq : ℕ → ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L k) * D k ^ 2 +
          2 * harmonicStepSize μ L k ^ 2 * (B_seq k ^ 2 + 2 * σ ^ 2) +
          2 * harmonicStepSize μ L k * B_seq k * D k)
    (hB_seq : ∀ k,
      B_seq k ^ 2 ≤
        (A + B * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2)) / ((k : ℝ) + 8 * (L / μ) ^ 2))
    (k : ℕ) :
    D (k + 1) ^ 2 ≤
      8 * (L / μ) ^ 2 * D 0 ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2) +
        1 / μ ^ 2 *
          ((5 * (B + A) + 8 * σ ^ 2) * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 /
            ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  let u := 8 * (L / μ) ^ 2
  have hu8 : 8 ≤ u := by dsimp [u]; nlinarith
  let V : ℕ → ℝ := fun n ↦ (μ ^ 2 * ((n : ℝ) - 1) + 8 * L ^ 2) * D n ^ 2
  have hstep : ∀ i : ℕ,
      V (i + 1) ≤
        V i + (5 * (B + A) + 16 * σ ^ 2) * (Real.log ((i : ℝ) + u) / ((i : ℝ) + u)) := by
    intro i
    let ui := (i : ℝ) + u
    have hui8 : 8 ≤ ui := by dsimp [ui]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hui_pos : 0 < ui := by linarith
    have hlog_ui : 1 ≤ Real.log ui := by linarith [two_lt_log_of_eight_le hui8]
    have hyoung := two_mul_step_error_le hμ (harmonicStepSize_nonneg hμ.le L i)
      (B := B_seq i) (D := D i)
    have hred :
        D (i + 1) ^ 2 ≤
          (1 - μ * harmonicStepSize μ L i / 2) * D i ^ 2 +
            2 * harmonicStepSize μ L i ^ 2 * (B_seq i ^ 2 + 2 * σ ^ 2) +
            2 * harmonicStepSize μ L i * B_seq i ^ 2 / μ := by linarith [hrec i, hyoung]
    have ha_eq : μ ^ 2 * (i : ℝ) + 8 * L ^ 2 = μ ^ 2 * ui := by
      dsimp [ui, u]; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp
    have ha_pos : 0 < μ ^ 2 * (i : ℝ) + 8 * L ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hred ha_pos.le
    have hVi_eq : V i = μ ^ 2 * (ui - 1) * D i ^ 2 := by
      have hc : μ ^ 2 * ((i : ℝ) - 1) + 8 * L ^ 2 = μ ^ 2 * (ui - 1) := by linarith [ha_eq]
      dsimp [V]; rw [hc]
    have hrhs_eq :
        (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) *
            ((1 - μ * harmonicStepSize μ L i / 2) * D i ^ 2 +
              2 * harmonicStepSize μ L i ^ 2 * (B_seq i ^ 2 + 2 * σ ^ 2) +
              2 * harmonicStepSize μ L i * B_seq i ^ 2 / μ) =
          V i + 16 * σ ^ 2 / ui + (8 / ui + 4) * B_seq i ^ 2 := by
      rw [harmonicStepSize_def, ha_eq, hVi_eq]
      have hμ0 : μ ≠ 0 := hμ.ne'
      have hui_ne : ui ≠ 0 := hui_pos.ne'
      field_simp; ring
    have hVi1 : V (i + 1) = (μ ^ 2 * (i : ℝ) + 8 * L ^ 2) * D (i + 1) ^ 2 := by
      dsimp [V]; push_cast; ring
    rw [hrhs_eq, ← hVi1] at hmul
    have h8_le : 8 / ui + 4 ≤ 5 := by linarith [(div_le_one hui_pos).mpr hui8]
    have hnum_nonneg : 0 ≤ (A + B * Real.log ui) / ui :=
      div_nonneg (add_nonneg hA (mul_nonneg hB (zero_le_one.trans hlog_ui))) hui_pos.le
    have h5B : (8 / ui + 4) * B_seq i ^ 2 ≤ 5 * ((B + A) * Real.log ui / ui) :=
      ((mul_le_mul_of_nonneg_left (hB_seq i) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h8_le hnum_nonneg)).trans
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith [le_mul_of_one_le_right hA hlog_ui]) hui_pos.le)
          (by norm_num))
    have h16σ : 16 * σ ^ 2 / ui ≤ 16 * σ ^ 2 * Real.log ui / ui :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog_ui) hui_pos.le
    have hrew :
        5 * ((B + A) * Real.log ui / ui) + 16 * σ ^ 2 * Real.log ui / ui =
          (5 * (B + A) + 16 * σ ^ 2) * (Real.log ui / ui) := by ring
    linarith
  have htel :
      V (k + 1) ≤
        V 0 + (5 * (B + A) + 16 * σ ^ 2) *
          ∑ i ∈ Finset.range (k + 1), Real.log ((i : ℝ) + u) / ((i : ℝ) + u) := by
    simpa [Finset.mul_sum] using telescope_add_le hstep k
  have hV0 : V 0 ≤ 8 * L ^ 2 * D 0 ^ 2 := by
    simp only [V, CharP.cast_eq_zero, zero_sub]; nlinarith [sq_nonneg (D 0), sq_nonneg μ]
  have hsum_le :
      (5 * (B + A) + 16 * σ ^ 2) *
          (∑ i ∈ Finset.range (k + 1), Real.log ((i : ℝ) + u) / ((i : ℝ) + u)) ≤
        (5 * (B + A) + 8 * σ ^ 2) * Real.log ((k : ℝ) + u) ^ 2 := by
    have hhalf :=
      mul_le_mul_of_nonneg_left (sum_log_div_le_half_sq_log hu8 k)
        (by positivity : 0 ≤ 5 * (B + A) + 16 * σ ^ 2)
    linarith [mul_nonneg (add_nonneg hB hA) (sq_nonneg (Real.log ((k : ℝ) + u)))]
  have hVk1 : V (k + 1) = μ ^ 2 * ((k : ℝ) + u) * D (k + 1) ^ 2 := by
    dsimp [V, u]; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp; push_cast; ring
  have htotal :
      μ ^ 2 * ((k : ℝ) + u) * D (k + 1) ^ 2 ≤
        8 * L ^ 2 * D 0 ^ 2 + (5 * (B + A) + 8 * σ ^ 2) * Real.log ((k : ℝ) + u) ^ 2 := by
    linarith [htel, hV0, hsum_le, hVk1]
  rw [← le_div_iff₀' (mul_pos (sq_pos_of_pos hμ) (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
    at htotal
  refine htotal.trans_eq ?_
  dsimp [u]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hk_ne : (k : ℝ) + 8 * (L / μ) ^ 2 ≠ 0 := by positivity
  field_simp

/-- All-index explicit polynomial bound for `convergence_one_over_k_der_x`: for every
$k \in \mathbb{N}$,
$D_k^2 \le \left(16 (L/\mu)^2 D_0^2 + \frac{2}{\mu^2} (5(B + A) + 8\sigma^2)\right)
\frac{\log(k + 8(L/\mu)^2)^2}{k + 8(L/\mu)^2}$. -/
theorem convergence_one_over_k_der_x_all {μ L σ A B : ℝ} {D B_seq : ℕ → ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L k) * D k ^ 2 +
          2 * harmonicStepSize μ L k ^ 2 * (B_seq k ^ 2 + 2 * σ ^ 2) +
          2 * harmonicStepSize μ L k * B_seq k * D k)
    (hB_seq : ∀ k,
      B_seq k ^ 2 ≤
        (A + B * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2)) / ((k : ℝ) + 8 * (L / μ) ^ 2))
    (k : ℕ) :
    D k ^ 2 ≤
      (16 * (L / μ) ^ 2 * D 0 ^ 2 + 2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) *
        (Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  let u := 8 * (L / μ) ^ 2
  have hu8 : 8 ≤ u := by dsimp [u]; nlinarith
  cases k with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add]
    have hlog1 : 1 ≤ Real.log u := by linarith [two_lt_log_of_eight_le hu8]
    have hlog_sq : 1 ≤ Real.log u ^ 2 := by nlinarith
    have hu_pos : 0 < u := by linarith
    have h1 : D 0 ^ 2 = u * D 0 ^ 2 * (1 / u) := by
      rw [mul_comm u, mul_assoc, mul_one_div_cancel hu_pos.ne', mul_one]
    have h2 : u * D 0 ^ 2 * (1 / u) ≤ 16 * (L / μ) ^ 2 * D 0 ^ 2 * (Real.log u ^ 2 / u) := by
      refine mul_le_mul ?_ (div_le_div_of_nonneg_right hlog_sq hu_pos.le) (by positivity)
        (by positivity)
      dsimp [u]; nlinarith [sq_nonneg (L / μ), sq_nonneg (D 0)]
    have h3 : 0 ≤ 2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2) * (Real.log u ^ 2 / u) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (div_nonneg (sq_nonneg _) hu_pos.le)
    linarith
  | succ m =>
    have hbase := convergence_one_over_k_der_x hμ hμL hA hB hrec hB_seq m
    have hm8 : 8 ≤ (m : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm_pos : 0 < (m : ℝ) + u := by linarith
    have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hratio := one_div_nat_add_le_two_div_succ (by linarith : 1 ≤ u) m
    have hlogm_ge1 : 1 ≤ Real.log ((m : ℝ) + u) := by linarith [two_lt_log_of_eight_le hm8]
    have hlog_le : Real.log ((m : ℝ) + u) ≤ Real.log (((m + 1 : ℕ) : ℝ) + u) :=
      Real.log_le_log hm_pos (by push_cast; linarith)
    have hlog_sq_ge1 : 1 ≤ Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 := by
      have h1 := hlogm_ge1.trans hlog_le; nlinarith
    have hlog_sq_le : Real.log ((m : ℝ) + u) ^ 2 ≤ Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans hlogm_ge1) hlog_le 2
    have hterm1 :
        8 * (L / μ) ^ 2 * D 0 ^ 2 / ((m : ℝ) + u) ≤
          16 * (L / μ) ^ 2 * D 0 ^ 2 *
            (Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 / (((m + 1 : ℕ) : ℝ) + u)) := by
      calc
        8 * (L / μ) ^ 2 * D 0 ^ 2 / ((m : ℝ) + u) ≤
            8 * (L / μ) ^ 2 * D 0 ^ 2 * (2 / (((m + 1 : ℕ) : ℝ) + u)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 16 * (L / μ) ^ 2 * D 0 ^ 2 * (1 / (((m + 1 : ℕ) : ℝ) + u)) := by ring
        _ ≤ 16 * (L / μ) ^ 2 * D 0 ^ 2 *
              (Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 / (((m + 1 : ℕ) : ℝ) + u)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hlog_sq_ge1 hm1_pos.le) (by positivity)
    have hterm2 :
        1 / μ ^ 2 * ((5 * (B + A) + 8 * σ ^ 2) * Real.log ((m : ℝ) + u) ^ 2 / ((m : ℝ) + u)) ≤
          2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2) *
            (Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 / (((m + 1 : ℕ) : ℝ) + u)) := by
      have hc_nonneg : 0 ≤ 1 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2) := by positivity
      calc
        1 / μ ^ 2 * ((5 * (B + A) + 8 * σ ^ 2) * Real.log ((m : ℝ) + u) ^ 2 / ((m : ℝ) + u)) =
            (1 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) *
              (Real.log ((m : ℝ) + u) ^ 2 * (1 / ((m : ℝ) + u))) := by ring
        _ ≤ (1 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) *
              (Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 * (2 / (((m + 1 : ℕ) : ℝ) + u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlog_sq_le hratio (by positivity) (sq_nonneg _)) hc_nonneg
        _ = 2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2) *
              (Real.log (((m + 1 : ℕ) : ℝ) + u) ^ 2 / (((m + 1 : ℕ) : ℝ) + u)) := by ring
    linarith

/-- Asymptotic big-$O$ formulation $D_k^2 = O(\log(k + 8(L/\mu)^2)^2 / (k + 8(L/\mu)^2))$ of
`convergence_one_over_k_der_x_all`. -/
theorem convergence_one_over_k_der_x_isBigO {μ L σ A B : ℝ} {D B_seq : ℕ → ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L k) * D k ^ 2 +
          2 * harmonicStepSize μ L k ^ 2 * (B_seq k ^ 2 + 2 * σ ^ 2) +
          2 * harmonicStepSize μ L k * B_seq k * D k)
    (hB_seq : ∀ k,
      B_seq k ^ 2 ≤
        (A + B * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2)) / ((k : ℝ) + 8 * (L / μ) ^ 2)) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ D k ^ 2)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound
    (16 * (L / μ) ^ 2 * D 0 ^ 2 + 2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) ?_
  filter_upwards with k
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hden_pos : 0 < (k : ℝ) + 8 * (L / μ) ^ 2 := by
    have h8 : 8 ≤ 8 * (L / μ) ^ 2 := by nlinarith
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_of_nonneg (sq_nonneg (D k)),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)]
  exact convergence_one_over_k_der_x_all hμ hμL hA hB hrec hB_seq k

/-! ### Linear interpolation recursion bound -/

/-- Linear convergence recursion bound in the noiseless interpolation regime: if $\mu > 0$,
$0 < \eta < 1 / (2 \mu)$, $D_{k+1}^2 \le (1 - \mu \eta) D_k^2 + 2 \eta^2 B_k^2 +
2 \eta B_k D_k$, and $B_k^2 \le A (1 - \mu \eta / 2)^k$ for all $k \in \mathbb{N}$, then
$D_k^2 \le (1 - \mu \eta / 2)^k \left(D_0^2 + \frac{k A}{1 - \mu \eta / 2}
(2 \eta^2 + 2 \eta / \mu)\right)$. -/
theorem convergence_linear_der_x {μ η A : ℝ} {D B_seq : ℕ → ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hη_lt : η < 1 / (2 * μ))
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η) * D k ^ 2 + 2 * η ^ 2 * B_seq k ^ 2 + 2 * η * B_seq k * D k)
    (hB_seq : ∀ k, B_seq k ^ 2 ≤ A * (1 - μ * η / 2) ^ k) (k : ℕ) :
    D k ^ 2 ≤
      (1 - μ * η / 2) ^ k *
        (D 0 ^ 2 + (k : ℝ) * A / (1 - μ * η / 2) * (2 * η ^ 2 + 2 * (η / μ))) := by
  let ρ := 1 - μ * η / 2
  have hμη : 2 * μ * η < 1 := (lt_div_iff₀' (by positivity : 0 < 2 * μ)).mp hη_lt
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hstep : ∀ i : ℕ, D (i + 1) ^ 2 ≤ ρ * D i ^ 2 + A * ρ ^ i * (2 * η ^ 2 + 2 * (η / μ)) := by
    intro i
    have hyoung := two_mul_step_error_le hμ hη.le (B := B_seq i) (D := D i)
    have hrew : 2 * η * B_seq i ^ 2 / μ = 2 * (η / μ) * B_seq i ^ 2 := by ring
    have hB_mul :=
      mul_le_mul_of_nonneg_left (hB_seq i) (by positivity : 0 ≤ 2 * η ^ 2 + 2 * (η / μ))
    dsimp [ρ] at hB_mul ⊢
    linarith [hrec i, hyoung, hrew, hB_mul]
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_mul := mul_le_mul_of_nonneg_left ih hρ_pos.le
    calc
      D (m + 1) ^ 2 ≤ ρ * D m ^ 2 + A * ρ ^ m * (2 * η ^ 2 + 2 * (η / μ)) := hstep m
      _ ≤ ρ * (ρ ^ m * (D 0 ^ 2 + (m : ℝ) * A / ρ * (2 * η ^ 2 + 2 * (η / μ)))) +
            A * ρ ^ m * (2 * η ^ 2 + 2 * (η / μ)) := by linarith
      _ = ρ ^ (m + 1) *
            (D 0 ^ 2 + ((m + 1 : ℕ) : ℝ) * A / ρ * (2 * η ^ 2 + 2 * (η / μ))) := by
          have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
          push_cast; field_simp; ring

/-- Asymptotic big-$O$ formulation $D_k^2 = O(k (1 - \mu \eta / 2)^k)$ of
`convergence_linear_der_x`. -/
theorem convergence_linear_der_x_isBigO {μ η A : ℝ} {D B_seq : ℕ → ℝ} (hμ : 0 < μ)
    (hη : 0 < η) (hη_lt : η < 1 / (2 * μ))
    (hrec : ∀ k,
      D (k + 1) ^ 2 ≤
        (1 - μ * η) * D k ^ 2 + 2 * η ^ 2 * B_seq k ^ 2 + 2 * η * B_seq k * D k)
    (hB_seq : ∀ k, B_seq k ^ 2 ≤ A * (1 - μ * η / 2) ^ k) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ D k ^ 2)
      (fun k : ℕ ↦ (k : ℝ) * (1 - μ * η / 2) ^ k) := by
  let ρ := 1 - μ * η / 2
  have hμη : 2 * μ * η < 1 := (lt_div_iff₀' (by positivity : 0 < 2 * μ)).mp hη_lt
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  refine Asymptotics.IsBigO.of_bound
    (D 0 ^ 2 + A / ρ * (2 * η ^ 2 + 2 * (η / μ))) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpow_nonneg : 0 ≤ ρ ^ k := pow_nonneg hρ_pos.le k
  rw [Real.norm_of_nonneg (sq_nonneg (D k)),
    Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hk1) hpow_nonneg)]
  have hbase := convergence_linear_der_x hμ hη hη_lt hrec hB_seq k
  have hD0_le : D 0 ^ 2 ≤ (k : ℝ) * D 0 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hk1
  calc
    D k ^ 2 ≤ ρ ^ k * (D 0 ^ 2 + (k : ℝ) * A / ρ * (2 * η ^ 2 + 2 * (η / μ))) := hbase
    _ ≤ ρ ^ k * ((k : ℝ) * D 0 ^ 2 + (k : ℝ) * A / ρ * (2 * η ^ 2 + 2 * (η / μ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hpow_nonneg
    _ = (D 0 ^ 2 + A / ρ * (2 * η ^ 2 + 2 * (η / μ))) * ((k : ℝ) * ρ ^ k) := by ring

/-! ### Step-size rescaling note -/

/-- Counterexample to unshifted smoothness rescaling for general $c / (k + u)$ schedules: for
$\mu = 1$, $L = 1$, $c = 4$, and $u = 8$, all hypotheses $0 < \mu \le L$, $c \ge 2 / \mu$, and
$u \ge 8 (L / \mu)^2$ hold, yet $\mu' := 2 / c = 1 / 2$ and $\kappa' := \sqrt{u / 8} = 1$ give
$\mu' \kappa' = 1 / 2 < 1 = L$. -/
theorem exists_remark_stepsize_smoothness_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 1
    let c : ℝ := 4
    let u : ℝ := 8
    0 < μ ∧ μ ≤ L ∧ 2 / μ ≤ c ∧ 8 * (L / μ) ^ 2 ≤ u ∧
      (2 / c) * Real.sqrt (u / 8) < L := by
  dsimp only
  have hsqrt : Real.sqrt (8 / 8 : ℝ) = 1 := by norm_num
  rw [hsqrt]
  norm_num

/-- Repaired smoothness inequality for index-shifted harmonic schedules $c / (k + v)$: whenever
$c > 0$, $L \ge 0$, and $2 c^2 L^2 \le v$, the rescaled parameters $\mu' = 2 / c$ and
$\kappa' = \sqrt{v / 8}$ satisfy $L \le \mu' \kappa' = (2 / c) \sqrt{v / 8}$. -/
theorem le_mul_sqrt_div_eight_of_two_mul_sq_le {c L v : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hv : 2 * c ^ 2 * L ^ 2 ≤ v) :
    L ≤ 2 / c * Real.sqrt (v / 8) := by
  have hdiv : (c * L / 2) ^ 2 ≤ v / 8 := by linarith
  have hsqrt : c * L / 2 ≤ Real.sqrt (v / 8) :=
    (Real.sqrt_sq (div_nonneg (mul_nonneg hc.le hL) zero_le_two)).symm.trans_le
      (Real.sqrt_le_sqrt hdiv)
  have hc0 : c ≠ 0 := hc.ne'
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 / c)
  have hlhs : 2 / c * (c * L / 2) = L := by field_simp
  rwa [hlhs] at hmul

/-- Exact algebraic identification of a general shifted harmonic schedule $c / (k + v)$ (for
$c > 0$ and $v \ge 0$) with `harmonicStepSize (2 / c) (2 / c * Real.sqrt (v / 8))`. -/
theorem harmonicStepSize_two_div_mul_sqrt_div_eight {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (k : ℕ) :
    harmonicStepSize (2 / c) (2 / c * Real.sqrt (v / 8)) k = c / ((k : ℝ) + v) := by
  rw [harmonicStepSize_def]
  have hsq : (2 / c * Real.sqrt (v / 8)) ^ 2 = (2 / c) ^ 2 * (v / 8) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv (by norm_num))]
  rw [hsq]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

end Papers.arxiv_2405_15894
