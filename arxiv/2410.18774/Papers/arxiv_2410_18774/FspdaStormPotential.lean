module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaStormDualMomentum

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coupled Step-Size Regime and One-Step Lyapunov Descent for `FSPDA-STORM`

This module formalizes the coupled step-size and potential-weight regime for `FSPDA-STORM`, proves
a genuine-carrier Bernoulli counterexample refuting the un-repaired $1/448$ dual-momentum step-size
bound in `arXiv:2410.18774`, and proves the sharp one-step conditional expectation descent theorem
for the seven-term Lyapunov potential under standard Lean axioms.

## Main declarations
- `IsFspdaStormStepRegime`, `isFspdaStormStepRegime_def`, `isFspdaStormStepRegime_iff`,
  `IsFspdaStormLiteralStepRegime`, `isFspdaStormLiteralStepRegime_def`,
  `isFspdaStormLiteralStepRegime_iff`, `fspdaStorm_potential_literal_cx_counterexample`,
  `fspdaStorm_potential_step`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix D
(`\label{lem:potential_storm}`, lines 1902–1925 and 2094–2172).

## Formalization Notes
Line 2142 writes $\eta \le \frac{d}{g} \cdot (1/448)$, omitting the factor
$(\rho_{\max}^2 + \bar{\rho}_{\max}^2)$ from `\label{lem:mom_dual_err}`;
`fspdaStorm_potential_literal_cx_counterexample` shows on $K_{50}$ ($p = 1/2$) that all hypotheses
of `IsFspdaStormLiteralStepRegime` (with $448 g_p \eta \le d_p$) hold yet $\mathbb{E}[F_1] > F_0$.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Coupled Step-Size Regime and $K_{50}$ Counterexample -/

/-- Coupled step-size and potential-weight regime for `FSPDA-STORM`, collecting positivity bounds,
cross-term cancellation identities for `b` and `c`, dominance `d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c)`
for global-objective lower-boundedness, single-lemma prerequisites, and the coefficient bounds
establishing simultaneous dissipation of all seven Lyapunov terms. -/
def IsFspdaStormStepRegime (n : ℕ)
    (L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
  0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
  γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
  d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧ b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
  c = (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
  2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
  Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
  64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧ γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
  8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
  512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
  1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
  1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
  256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧ 1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
  1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
  640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
  640 * d_p * β ≤ a * γ * ρ_min ∧
  8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
  8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
  8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
  8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
  5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
  32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
  32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
  32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
  32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
  2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
  28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
  28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
  896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧
  28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * g_p * η ≤ d_p ∧
  448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
  3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
  3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
  2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
  384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
  256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
  256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
  256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
  24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
  96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
  12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η

/-- Definitional unfolding of `IsFspdaStormStepRegime`. -/
theorem isFspdaStormStepRegime_def (n : ℕ)
    (L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ) :
    IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x
        a_lam =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
      0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
      γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
      d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧
      b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
      c = (d_p * (γ + η * β) -
        2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
      2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
      Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
      64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧
      γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
      8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
      512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
      256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧
      1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
      1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
      640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
      640 * d_p * β ≤ a * γ * ρ_min ∧
      8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
      8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
      8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
      8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
      5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
      32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
      32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
      2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
      28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
      28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
      896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧
      28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * g_p * η ≤ d_p ∧
      448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
      3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
      384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
      256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
      256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
      256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
      24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
      96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
      12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η) := rfl

/-- Equivalence characterization of `IsFspdaStormStepRegime`. -/
@[simp, grind =] theorem isFspdaStormStepRegime_iff {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ} :
    IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x
        a_lam ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
      0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
      γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
      d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧
      b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
      c = (d_p * (γ + η * β) -
        2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
      2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
      Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
      64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧
      γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
      8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
      512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
      256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧
      1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
      1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
      640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
      640 * d_p * β ≤ a * γ * ρ_min ∧
      8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
      8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
      8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
      8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
      5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
      32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
      32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
      2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
      28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
      28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
      896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧
      28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * g_p * η ≤ d_p ∧
      448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
      3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
      384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
      256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
      256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
      256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
      24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
      96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
      12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η) := Iff.rfl

/-- Un-repaired literal step-size regime from line 2142 of `arXiv:2410.18774`, identical to
`IsFspdaStormStepRegime` except replacing
$28(8 + 32(\rho_{\max}^2 + \bar{\rho}_{\max}^2)) g_p \eta \le d_p$ with $448 g_p \eta \le d_p$. -/
def IsFspdaStormLiteralStepRegime (n : ℕ)
    (L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
  0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
  γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
  d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧ b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
  c = (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
  2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
  Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
  64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧ γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
  8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
  512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
  1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
  1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
  256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧ 1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
  1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
  640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
  640 * d_p * β ≤ a * γ * ρ_min ∧
  8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
  8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
  8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
  8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
  5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
  32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
  32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
  32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
  32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
  2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
  28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
  28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
  896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧ 448 * g_p * η ≤ d_p ∧
  448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
  3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
  3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
  2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
  384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
  256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
  256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
  256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
  24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
  96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
  12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η

/-- Definitional unfolding of `IsFspdaStormLiteralStepRegime`. -/
theorem isFspdaStormLiteralStepRegime_def (n : ℕ)
    (L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ) :
    IsFspdaStormLiteralStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ
        a_x a_lam =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
      0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
      γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
      d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧
      b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
      c = (d_p * (γ + η * β) -
        2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
      2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
      Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
      64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧
      γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
      8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
      512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
      256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧
      1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
      1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
      640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
      640 * d_p * β ≤ a * γ * ρ_min ∧
      8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
      8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
      8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
      8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
      5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
      32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
      32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
      2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
      28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
      28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
      896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧ 448 * g_p * η ≤ d_p ∧
      448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
      3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
      384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
      256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
      256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
      256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
      24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
      96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
      12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η) := rfl

/-- Equivalence characterization of `IsFspdaStormLiteralStepRegime`. -/
@[simp, grind =] theorem isFspdaStormLiteralStepRegime_iff {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ} :
    IsFspdaStormLiteralStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ
        a_x a_lam ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d_p ∧ 0 < e ∧ 0 < f_p ∧ 0 < g_p ∧
      0 < α ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
      γ * ρ_min < 1 ∧ 0 < a_x ∧ a_x ≤ 1 ∧ 0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
      d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧
      b = a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min)) ∧
      c = (d_p * (γ + η * β) -
        2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β) ∧
      2 * L * α ≤ 1 ∧ α ≤ 1 / Real.sqrt 12 ∧
      Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
      64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧
      γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
      8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
      512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
      1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α ∧
      256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧
      1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
      1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
      640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
      640 * d_p * β ≤ a * γ * ρ_min ∧
      8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
      8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
      8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
      8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
      5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
      32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
      32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
      32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
      2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min ∧
      28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
      28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
      896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧ 448 * g_p * η ≤ d_p ∧
      448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
      3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
      2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
      384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
      256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
      256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
      256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
      24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
      96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
      12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η) := Iff.rfl

/-- Genuine-carrier counterexample on $K_{50}$ ($n = 50, d = 1$) with Bernoulli edge activation
$p = 1/2$ ($\rho_{\min} = \rho_{\max} = 25$, $\bar{\rho}_{\min} = \bar{\rho}_{\max} = 50$,
$\sigma_A = 25$): when the repaired dual-momentum condition
$28(8 + 32(\rho_{\max}^2 + \bar{\rho}_{\max}^2)) g_p \eta \le d_p$ is replaced by the literal
condition $448 g_p \eta \le d_p$, every inequality of `IsFspdaStormLiteralStepRegime` holds at
the exact parameters evaluated in `fspdaStormPointPotential`, yet the Lyapunov potential strictly
increases in expectation ($\mathbb{E}[F_1] > F_0$). -/
theorem fspdaStorm_potential_literal_cx_counterexample :
    ∃ (P_i : Fin 50 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (P_i i))
      (P_a : Measure Bool) (_ : IsProbabilityMeasure P_a)
      (f : Fin 50 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : Fin 50 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (stocGrad : Fin 50 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (σ : Fin 50 → ℝ) (A : Matrix ((Fin 50 × Fin 50) × Fin 1) (Fin 50 × Fin 1) ℝ)
      (L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam :
        ℝ)
      (s : FspdaStormState (Fin 50 × Fin 50) 50 1),
      let R := expectedMask P_a uniformBoolMask
      IsSmoothLowerBounded L f_star f gradf ∧
      HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      HasBoundedGraphVar P_a uniformBoolMask A σ_A ∧
      HasSampleSmoothness P_i L_s stocGrad ∧
      IsFspdaStormLiteralStepRegime 50 L L_s ρ_min ρ_max bar_ρ_max σ_A
        a b c d_p e f_p g_p α β η γ a_x a_lam ∧
      ∫ ω : (Fin 50 → Bool) × Bool,
          fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
            (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (uniformBoolMask ω.2))
          ∂((Measure.pi P_i).prod P_a) >
        fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s := by
  let half : ℝ≥0 := 1 / 2; have hhalf_pos : 0 < half := by norm_num [half]
  have hhalf_le : half ≤ 1 := by norm_num [half]
  have hhalf_coe : (half : ℝ) = 1 / 2 := by push_cast [half]; norm_num
  let P_a : Measure Bool := bernoulliBoolMeasure half hhalf_le
  let D := completeOrientation 50; let A := graphIncidence D 1
  let u₀ := pairDiffVec 50 (by omega)
  obtain ⟨hu₀_avg, hu₀_K, _, hu₀_Ksq⟩ := pairDiffVec_props (n := 50) (by omega)
  obtain ⟨hspec0, hgvar0⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
    (n := 50) (d := 1) (by omega) D (isOrientationOf_completeOrientation 50) hhalf_pos hhalf_le
  have hspec : HasSpectralGap 25 25 50 50 A (expectedMask P_a uniformBoolMask) := by
    convert hspec0 using 1 <;> norm_num [hhalf_coe]
  have hgvar : HasBoundedGraphVar P_a uniformBoolMask A 25 := by
    convert hgvar0 using 1
    rw [hhalf_coe, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  let a : ℝ := 1; let η : ℝ := (10 : ℝ) ^ (-9 : ℤ); let γ : ℝ := (10 : ℝ) ^ (-60 : ℤ)
  let g_p : ℝ := (10 : ℝ) ^ (50 : ℤ); let a_lam : ℝ := (10 : ℝ) ^ (-58 : ℤ)
  let d_p : ℝ := 500 * g_p * η; let e : ℝ := 1; let β : ℝ := (10 : ℝ) ^ (-120 : ℤ)
  let a_x : ℝ := (10 : ℝ) ^ (-90 : ℤ); let α : ℝ := (10 : ℝ) ^ (-150 : ℤ)
  let f_p : ℝ := (10 : ℝ) ^ (-140 : ℤ); let b : ℝ := a * η * (1 - γ * 25 / 4) / (β * (1 - γ * 25))
  let c_lit := (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * 25 / 4) / (1 - γ * 25)) / (2 * β)
  let s : FspdaStormState (Fin 50 × Fin 50) 50 1 :=
    ⟨0, (50 : ℝ)⁻¹ • A.toEuclideanLin u₀, (η / α) • u₀, 0⟩
  let zG : Fin 50 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let zS : Fin 50 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  have hvar0 : HasBoundedGradVar (fun _ : Fin 50 ↦ P_a) zG zS (fun _ ↦ 0) :=
    ⟨fun _ ↦ measurable_const, fun _ _ ↦ integrable_const 0, fun _ _ ↦ by simp [zG, zS],
      fun _ _ ↦ by simp [zG, zS], fun _ ↦ le_rfl, fun _ _ ↦ by simp [zG, zS]⟩
  have hsamp0 : HasSampleSmoothness (fun _ : Fin 50 ↦ P_a) 0 zS :=
    ⟨le_rfl, fun _ _ _ ↦ by simp [zS], fun _ _ _ ↦ by simp [zS]⟩
  refine ⟨fun _ ↦ P_a, fun _ ↦ inferInstance, P_a, inferInstance,
    fun _ _ ↦ 0, zG, zS, fun _ ↦ 0, A, 1, 0, 0, 25, 25, 50, 50, 25,
    a, b, c_lit, d_p, e, f_p, g_p, α, β, η, γ, a_x, a_lam, s,
    ⟨fun _ ↦ ⟨zero_le_one, fun (x : EuclideanSpace ℝ (Fin 1)) ↦
      (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp [zG]),
      fun _ _ ↦ by simp [zG]⟩, fun _ _ ↦ le_rfl⟩,
    hspec, hvar0, hgvar, hsamp0, ?_, ?_⟩
  · rw [isFspdaStormLiteralStepRegime_iff]
    have hsqrt12 : (10 : ℝ) ^ (-150 : ℤ) ≤ 1 / Real.sqrt 12 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨by norm_num, ((by norm_num : (12 : ℝ) ≤ 4 ^ 2))⟩)
        (by norm_num)).trans (by norm_num)
    have hsqrt32 : Real.sqrt 32 * 1 * α ≤ γ * 25 * Real.sqrt (1 - γ * 25) := by
      have h1 : Real.sqrt 32 * 1 * α ≤ 6 * α := mul_le_mul_of_nonneg_right
        (by rw [mul_one]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
        (by dsimp only [α]; positivity)
      have h2 : γ * 25 * (1 / 2) ≤ γ * 25 * Real.sqrt (1 - γ * 25) := mul_le_mul_of_nonneg_left
        (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_le_sqrt (by dsimp only [γ]; norm_num)) (by dsimp only [γ]; positivity)
      exact h1.trans ((by dsimp only [α, γ]; norm_num : 6 * α ≤ γ * 25 * (1 / 2)).trans h2)
    have hγ_sqrt : γ ≤ Real.sqrt (a_x / (64 * ((25 : ℝ) ^ 2 + (50 : ℝ) ^ 2))) := by
      rw [← Real.sqrt_sq (by dsimp only [γ]; positivity : 0 ≤ γ)]
      exact Real.sqrt_le_sqrt (by dsimp only [γ, a_x]; norm_num)
    have h8_sqrt : 8 * Real.sqrt a_x * (25 : ℝ) ^ 2 * γ ≤ 1 := by
      rw [show a_x = ((10 : ℝ) ^ (-45 : ℤ)) ^ 2 by dsimp only [a_x]; norm_num,
        Real.sqrt_sq (by norm_num)]; dsimp only [γ]; norm_num
    dsimp only [a, b, c_lit, d_p, e, f_p, g_p, α, β, η, γ, a_x, a_lam] at hsqrt32 hγ_sqrt
    dsimp only [a, b, c_lit, d_p, e, f_p, g_p, α, β, η, γ, a_x, a_lam] at h8_sqrt ⊢
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, rfl, rfl, by norm_num, hsqrt12, hsqrt32, by norm_num, hγ_sqrt,
      h8_sqrt, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  · let R := expectedMask P_a (uniformBoolMask (ι := (Fin 50 × Fin 50) × Fin 1))
    let μ := (Measure.pi fun _ : Fin 50 ↦ P_a).prod P_a
    have hAt_lam : Aᵀ.toEuclideanLin s.lam = u₀ := by
      dsimp only [s, A, D, u₀]; rw [map_smul, ← toEuclideanLin_mul,
        top_graphIncidence_transpose_mul_self, map_smul, LinearMap.smul_apply, hu₀_K]
      ext j; simp
    have hx_next : s.x - α • s.mx = -(η • u₀) := by
      dsimp only [s]; rw [smul_smul, mul_div_cancel₀ _ (by dsimp only [α]; positivity)]; simp
    have hlam_next : s.lam + β • s.mlam = s.lam := by dsimp only [s]; simp
    have hv_s : dualTrackVec α η zG A s.x s.lam = u₀ := by
      rw [dualTrackVec_def, hAt_lam, stackedGrad_def]; ext j; simp [zG]
    have hv_next : dualTrackVec α η zG A (s.x - α • s.mx) (s.lam + β • s.mlam) = u₀ := by
      rw [dualTrackVec_def, hlam_next, hAt_lam, stackedGrad_def]; ext j; simp [zG]
    have hF0 : fspdaStormPointPotential a b c_lit d_p e f_p g_p α η γ (fun _ _ ↦ 0) zG A R s =
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (b • lapPinv A R + c_lit • consensusMat 50 1)).weightedNormSq u₀ := by
      have hz : (ofAgentBlocks fun _ : Fin 50 ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by ext; simp
      rw [fspdaStormPointPotential_def, hv_s, globalObj_def, lagPrimalGrad_def, hAt_lam,
        netAvgMom_def]; dsimp only [s, zG, u₀]
      simp [stackedGrad_def, hz, Matrix.weightedInner_def, netAvg_smul, hu₀_avg]
    obtain ⟨_, _, h3_int, hpot_int⟩ := integrable_fspdaStormPointPotential_step
      (a := a) (b := b) (c := c_lit) (d_p := d_p) (e := e) (f_p := f_p) (g_p := g_p)
      (α := α) (β := β) (η := η) (γ := γ) (a_x := a_x) (a_lam := a_lam) (f := fun _ _ ↦ 0)
      hspec hvar0 isRandomMask_uniformBoolMask (by omega) s
    let F0 := (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (b • lapPinv A R + c_lit • consensusMat 50 1)).weightedNormSq u₀
    let g3 : (Fin 50 → Bool) × Bool → ℝ := fun ω ↦
      ‖Aᵀ.toEuclideanLin
          (fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)).mlam -
        (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2
    have hpw : ∀ ω : (Fin 50 → Bool) × Bool, F0 - 2 * d_p * η + g_p * g3 ω ≤
        fspdaStormPointPotential a b c_lit d_p e f_p g_p α η γ (fun _ _ ↦ 0) zG A R
          (fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)) := fun ω ↦ by
      rw [fspdaStormPointPotential_def, fspdaStormStep_x, fspdaStormStep_lam, hv_next, hx_next,
        globalObj_def]
      have h_inn : (consensusMat 50 1).weightedInner (-(η • u₀)) u₀ = -2 * η := by
        rw [Matrix.weightedInner_def, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
          ← matWeightedNormSq_eq_inner]; dsimp only [u₀] at *; rw [hu₀_Ksq]; ring
      have ha_nn := mul_nonneg (by dsimp only [a]; positivity : 0 ≤ a)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat 50 1) (-(η • u₀)))
      have he_nn := mul_nonneg (by dsimp only [e]; positivity : 0 ≤ e) (sq_nonneg
        ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)).mx -
          netAvg (stackedGrad zG (-(η • u₀)))‖)
      have hf_nn := mul_nonneg (by dsimp only [f_p]; positivity : 0 ≤ f_p) (sq_nonneg
        ‖(fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)).mx -
          lagPrimalGrad α η γ zG A R (-(η • u₀)) s.lam‖)
      dsimp only [F0, g3]; rw [h_inn, hlam_next, hx_next]
      simp only [Finset.sum_const_zero, mul_zero, zero_add]; linarith
    have hg_int : Integrable (fun ω ↦ g_p * g3 ω) μ := by
      simpa only [fspdaStormStep_x] using h3_int.const_mul g_p
    have hsum_int : Integrable (fun ω ↦ (F0 - 2 * d_p * η) + g_p * g3 ω) μ :=
      (integrable_const _).add hg_int
    have hint_ge := integral_mono hsum_int hpot_int hpw
    dsimp only [R, μ] at hg_int hsum_int hint_ge
    rw [integral_add (integrable_const _) hg_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul] at hint_ge; dsimp only [g3] at hint_ge
    have hdual_eq : ∫ ω : (Fin 50 → Bool) × Bool,
        ‖Aᵀ.toEuclideanLin
            (fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)).mlam -
          (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2 ∂μ = 1250 * η ^ 2 := by
      have hbase := bernoulli_half_dual_step_var (n := 50) (by omega) η a_lam
      have hcongr : (fun ω : (Fin 50 → Bool) × Bool ↦
          ‖Aᵀ.toEuclideanLin
              (fspdaStormStep α β η γ a_x a_lam zS A s ω.1 (uniformBoolMask ω.2)).mlam -
            (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2) =
          fun ω ↦ ‖Aᵀ.toEuclideanLin
              (fspdaStormStep (1 / 2) 0 η (1 / (50 : ℝ)) 1 a_lam (fun _ _ _ ↦ 0) A
                ⟨0, (50 : ℝ)⁻¹ • A.toEuclideanLin u₀, 2 • (η • u₀), 0⟩ ω.1
                (uniformBoolMask ω.2)).mlam -
            (Aᵀ * R * A).toEuclideanLin
              ((0 : EuclideanSpace ℝ (Fin 50 × Fin 1)) - (1 / 2 : ℝ) • (2 • (η • u₀)))‖ ^ 2 := by
        ext ω; rw [fspdaStormStep_mlam, fspdaStormStep_mlam, hx_next]
        have hx2 : (0 : EuclideanSpace ℝ (Fin 50 × Fin 1)) - (1 / 2 : ℝ) • (2 • (η • u₀)) =
            -(η • u₀) := by ext j; simp
        rw [hx2]
      rw [hcongr]; dsimp only [μ, P_a, half, A, D, R, u₀] at hbase ⊢
      rw [Nat.cast_ofNat] at hbase; rw [hbase]; norm_num
    rw [hdual_eq] at hint_ge
    have hpos : 0 < -2 * d_p * η + g_p * (1250 * η ^ 2) := by dsimp only [d_p, g_p, η]; norm_num
    dsimp only [R, c_lit, μ, zG, zS] at hF0 hint_ge ⊢
    rw [hF0]; dsimp only [F0] at hint_ge; linarith

/-! ### 2. Modular Coefficient Bounds and One-Step Lyapunov Potential Descent -/

private theorem coeff_bound_gradF_mbar {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max b c d_p e f_p g_p α η γ : ℝ}
    (hρ_min : 0 < ρ_min) (hα : 0 < α) (hη : 0 < η)
    (hF1 : 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1)
    (hF2 : 512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1)
    (hF3 : 1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1)
    (hF4 : 1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α)
    (hm1 : 96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min)
    (hm2 : 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η) (hm3 : 12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η) :
    let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
    (-α / 2 + e * (32 * (L_s ^ 2 + L ^ 2) * α ^ 2) + f_p * (64 * α ^ 2 * (n : ℝ) * G) +
        g_p * (32 * α ^ 2 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2)) ≤ -α / 4) ∧
    (-α / 4 + (4 * (n : ℝ) * α ^ 3 * L ^ 2 / η) * (b * ρ_min⁻¹ + c) +
        d_p * (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) ≤ -α / 8) := by
  dsimp only; refine ⟨?_, ?_⟩
  · have hG_exp : α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max =
        (L_s ^ 2 + L ^ 2) * α ^ 2 + (bar_ρ_max ^ 2 + ρ_max ^ 2) * γ ^ 2 := by
      rw [fspdaStormGradFactor_def]; field_simp [hα.ne']; ring
    rw [show 64 * α ^ 2 * (n : ℝ) * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max =
      64 * (n : ℝ) * (α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max) by ring, hG_exp]
    linarith [mul_le_mul_of_nonneg_right hF1 hα.le, mul_le_mul_of_nonneg_right hF2 hα.le,
      mul_le_mul_of_nonneg_right hF3 hα.le]
  · have q1 : 96 * (n : ℝ) * L ^ 2 * (b * ρ_min⁻¹) * α ^ 2 ≤ η :=
      (by ring : 96 * (n : ℝ) * L ^ 2 * (b * ρ_min⁻¹) * α ^ 2 =
        (96 * (n : ℝ) * L ^ 2 * b * α ^ 2) / ρ_min) ▸ (div_le_iff₀ hρ_min).mpr hm1
    have hgoal : (4 * (n : ℝ) * α ^ 3 * L ^ 2 / η) * (b * ρ_min⁻¹ + c) +
        d_p * (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) ≤ α / 8 := by
      rw [show (4 * (n : ℝ) * α ^ 3 * L ^ 2 / η) * (b * ρ_min⁻¹ + c) +
          d_p * (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) =
        (4 * (n : ℝ) * α ^ 3 * L ^ 2 * (b * ρ_min⁻¹) + 4 * (n : ℝ) * α ^ 3 * L ^ 2 * c +
          d_p * α ^ 2 * L ^ 2 * (n : ℝ) / 2) / η by field_simp [hη.ne'], div_le_iff₀ hη]
      linarith [mul_le_mul_of_nonneg_right q1 hα.le, mul_le_mul_of_nonneg_right hm2 hα.le,
        mul_le_mul_of_nonneg_right hm3 hα.le]
    linarith

private theorem coeff_bound_x {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    (hn : 0 < n) (hρ_min : 0 < ρ_min) (ha : 0 < a) (hd_p : 0 < d_p)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ)
    (hx1 : 256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ))
    (hx2 : 1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2)
    (hx3 : 1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min)
    (hx4 : 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min)
    (hx5 : 640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min)
    (hx6 : 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min) (hx7 : 640 * d_p * β ≤ a * γ * ρ_min)
    (hx8 : 8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ))
    (hx9 : 8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min)
    (hx10 : 8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ))
    (hx11 : 8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min)
    (hx12 : 5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min)
    (hx13 : 32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min)
    (hx14 : 32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min)
    (hx15 : 32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min)
    (hx16 : 32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min)
    (hx17 : 2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min) :
    let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
    (a * (1 - 3 * γ * ρ_min / 16) + α * L ^ 2 / (n : ℝ) +
        3 * β ^ 2 * ρ_max ^ 2 * (b * ρ_min⁻¹ + c) +
      d_p * (3 * α ^ 2 * L ^ 2 / η + 2 * β * ρ_max ^ 2 - γ * β * ρ_min ^ 2 +
        5 * β / 2 + 5 * α ^ 2 / (2 * η)) +
      e * (32 * (L_s ^ 2 + L ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) / (n : ℝ)) +
      f_p * (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 +
        64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) * G) +
      g_p * (10 * a_lam ^ 2 * σ_A ^ 2 +
        32 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2)) ≤
    a - a * (γ * ρ_min / 8)) := by
  dsimp only; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have haγρ : 0 ≤ a * γ * ρ_min := by positivity
  have hG_exp : α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max =
      (L_s ^ 2 + L ^ 2) * α ^ 2 + (bar_ρ_max ^ 2 + ρ_max ^ 2) * γ ^ 2 := by
    rw [fspdaStormGradFactor_def]; field_simp [hα.ne']; ring
  have u1 : α * L ^ 2 / (n : ℝ) ≤ a * γ * ρ_min / 256 := by rw [div_le_iff₀ hn_pos]; linarith
  have u2 : 3 * β ^ 2 * ρ_max ^ 2 * (b * ρ_min⁻¹) ≤ a * γ * ρ_min / 512 := by
    have hm : 1536 * ρ_max ^ 2 * b * β ^ 2 / ρ_min ≤ a * γ * ρ_min := (div_le_iff₀ hρ_min).mpr
      (by linarith [show a * γ * ρ_min ^ 2 = (a * γ * ρ_min) * ρ_min by ring])
    linarith [show 3 * β ^ 2 * ρ_max ^ 2 * (b * ρ_min⁻¹) =
      (3 / 1536) * (1536 * ρ_max ^ 2 * b * β ^ 2 / ρ_min) by field_simp [hρ_min.ne']]
  have u4 : d_p * (3 * α ^ 2 * L ^ 2 / η) ≤ a * γ * ρ_min / 256 := by
    rw [mul_div_assoc', div_le_iff₀ hη]; linarith
  have u5 : d_p * (5 * α ^ 2 / (2 * η)) ≤ a * γ * ρ_min / 256 := by
    rw [show d_p * (5 * α ^ 2 / (2 * η)) = (5 * d_p * α ^ 2 / 2) / η by ring, div_le_iff₀ hη]
    linarith
  have u8 : 0 ≤ d_p * (γ * β * ρ_min ^ 2) := by positivity
  have u9 : e * (32 * (L_s ^ 2 + L ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) / (n : ℝ)) ≤
      2 * (a * γ * ρ_min / 256) := by
    rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith [mul_le_mul_of_nonneg_right hx10 hγ.le]
  have u10 : f_p * (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) ≤ a * γ * ρ_min / 256 := by
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hα)]
    linarith [mul_le_mul_of_nonneg_right hx12 hγ.le]
  have u11 : f_p * (64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) *
      fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max) ≤ 2 * (a * γ * ρ_min / 256) := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hα)
    have hsplit : α ^ 2 * (f_p * (64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) *
        fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max)) =
        64 * f_p * (L ^ 2 * (L_s ^ 2 + L ^ 2) * α ^ 4 +
          L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * α ^ 2 * γ ^ 2 +
          ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * α ^ 2 * γ ^ 2 +
          ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * γ ^ 4) := by
      rw [show α ^ 2 * (f_p * (64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) *
          fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max)) =
        64 * f_p * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) *
          (α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max) by ring, hG_exp]; ring
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_right hx13 (sq_nonneg α),
      mul_le_mul_of_nonneg_right hx14 (mul_nonneg (sq_nonneg α) hγ.le),
      mul_le_mul_of_nonneg_right hx15 (mul_nonneg (sq_nonneg α) hγ.le),
      mul_le_mul_of_nonneg_right hx16 hγ.le]
  have u12 : g_p * (10 * a_lam ^ 2 * σ_A ^ 2 +
      32 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2)) ≤
      3 * (a * γ * ρ_min / 256) := by linarith [mul_le_mul_of_nonneg_right hx11 hγ.le]
  linarith

private theorem coeff_bound_v {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x : ℝ}
    (hn : 0 < n) (hρ_min : 0 < ρ_min) (hα : 0 < α) (hη : 0 < η) (hγ_lt : γ * ρ_min < 1)
    (hv1 : 28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2))
    (hv2 : 28 * b * (β + α / η) ≤ d_p * η * ρ_min) (hv3 : 28 * c * (β + α / η) ≤ d_p * η)
    (hv4 : 896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ))
    (hv5 : 28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * g_p * η ≤ d_p)
    (hv6 : 448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2)
    (hv7 : 3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p)
    (hv8 : 3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2) :
    let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
    (-d_p * (η / 2) + a * (η ^ 2 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2))) +
      (β + α / η) * (b * ρ_min⁻¹ + c) + e * (32 * (L_s ^ 2 + L ^ 2) * η ^ 2 / (n : ℝ)) +
      f_p * (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 + 64 * η ^ 2 * G) +
      g_p * ((8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * η ^ 2) ≤ -d_p * (η / 4)) := by
  dsimp only; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1r : 0 < 1 - γ * ρ_min := sub_pos.mpr hγ_lt
  have h1r2 : 0 < 1 - γ * ρ_min / 2 := by linarith
  have hG_exp : α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max =
      (L_s ^ 2 + L ^ 2) * α ^ 2 + (bar_ρ_max ^ 2 + ρ_max ^ 2) * γ ^ 2 := by
    rw [fspdaStormGradFactor_def]; field_simp [hα.ne']; ring
  have w1 : a * (η ^ 2 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2))) ≤ d_p * η / 28 := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos h1r h1r2)]
    linarith [mul_le_mul_of_nonneg_right hv1 hη.le]
  have w2 : (β + α / η) * (b * ρ_min⁻¹) ≤ d_p * η / 28 := by
    have hm := (div_le_iff₀ hρ_min).mpr hv2
    linarith [show (β + α / η) * (b * ρ_min⁻¹) =
      (1 / 28) * (28 * b * (β + α / η) / ρ_min) by field_simp [hρ_min.ne']]
  have w4 : e * (32 * (L_s ^ 2 + L ^ 2) * η ^ 2 / (n : ℝ)) ≤ d_p * η / 28 := by
    rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith [mul_le_mul_of_nonneg_right hv4 hη.le]
  have w6 : f_p * (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) ≤ d_p * η / 28 := by
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hα)]
    linarith [mul_le_mul_of_nonneg_right hv6 hη.le]
  have w7 : f_p * (64 * η ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max) ≤ d_p * η / 28 := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hα)
    have hsplit : α ^ 2 * (f_p * (64 * η ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max)) =
        64 * f_p * η ^ 2 * ((L_s ^ 2 + L ^ 2) * α ^ 2 + (bar_ρ_max ^ 2 + ρ_max ^ 2) * γ ^ 2) := by
      rw [show α ^ 2 * (f_p * (64 * η ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max)) =
        64 * f_p * η ^ 2 * (α ^ 2 * fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max) by ring, hG_exp]
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_right hv7 (mul_nonneg (sq_nonneg α) hη.le),
      mul_le_mul_of_nonneg_right hv8 hη.le]
  linarith [mul_le_mul_of_nonneg_right hv5 hη.le]

private theorem coeff_bound_mom {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    (hn : 0 < n) (hρ_min : 0 < ρ_min) (he : 0 < e) (hf_p : 0 < f_p) (hg_p : 0 < g_p)
    (hη : 0 < η) (hγ : 0 < γ) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (halam0 : 0 < a_lam) (halam1 : a_lam ≤ 1) (hdmbar : 2 * α ≤ e * a_x)
    (hdmx1 : 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min) (hdmx2 : 384 * d_p * α ^ 2 ≤ f_p * a_x * η)
    (hdmx3 : 64 * d_p * α ^ 2 ≤ f_p * a_x) (hdmx4 : 256 * d_p * α ^ 2 * β ≤ f_p * a_x)
    (hdmx5 : 256 * d_p * α ^ 4 ≤ f_p * a_x * η)
    (hdmx6 : 256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ))
    (hdmx7 : 256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x)
    (hdml1 : 24 * b * β ≤ g_p * a_lam * ρ_min) (hdml2 : 24 * c * β ≤ g_p * a_lam)
    (hdml3 : 3 * d_p * β ≤ g_p * a_lam) :
    (e * (1 - a_x) ^ 2 + α ≤ e - e * (a_x / 2)) ∧
    (f_p * (1 - 3 * a_x / 4) + a * (4 * α ^ 2 / (γ * ρ_min)) +
        d_p * ((3 / η + 1 / 2) * α ^ 2 + 2 * α ^ 2 * β + 2 * α ^ 4 / η) +
        e * (8 * (L_s ^ 2 + L ^ 2) * α ^ 2 / (n : ℝ)) +
        g_p * (8 * α ^ 2 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2)) ≤ f_p - f_p * (a_x / 8)) ∧
    (g_p * (1 - a_lam) ^ 2 + 4 * β * (b * ρ_min⁻¹ + c) + d_p * (β / 2) ≤
      g_p - g_p * (a_lam / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; refine ⟨?_, ?_, ?_⟩
  · have hsq : (1 - a_x) ^ 2 ≤ 1 - a_x := by nlinarith [mul_nonneg hax0.le (sub_nonneg.mpr hax1)]
    linarith [mul_le_mul_of_nonneg_left hsq he.le]
  · have hfa : 0 < f_p * a_x := mul_pos hf_p hax0
    have z1 : a * (4 * α ^ 2 / (γ * ρ_min)) ≤ 4 * (f_p * a_x / 64) := by
      rw [mul_div_assoc', div_le_iff₀ (mul_pos hγ hρ_min)]; linarith
    have z2 : d_p * (3 / η * α ^ 2) ≤ (f_p * a_x / 64) / 2 := by
      rw [show d_p * (3 / η * α ^ 2) = (3 * d_p * α ^ 2) / η by ring, div_le_iff₀ hη]; linarith
    have z3 : d_p * (2 * α ^ 4 / η) ≤ (f_p * a_x / 64) / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hη]; linarith
    have z4 : e * (8 * (L_s ^ 2 + L ^ 2) * α ^ 2 / (n : ℝ)) ≤ 2 * (f_p * a_x / 64) := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith
    linarith
  · have hsq : (1 - a_lam) ^ 2 ≤ 1 - a_lam := by
      nlinarith [mul_nonneg halam0.le (sub_nonneg.mpr halam1)]
    have k1 : 4 * β * (b * ρ_min⁻¹) ≤ g_p * a_lam / 6 := by
      have hm := (div_le_iff₀ hρ_min).mpr hdml1
      linarith [show 4 * β * (b * ρ_min⁻¹) = (1 / 6) * (24 * b * β / ρ_min) by
        field_simp [hρ_min.ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hsq hg_p.le]

/-- Sharp one-step conditional expectation descent theorem for the `FSPDA-STORM` Lyapunov
potential under `IsFspdaStormStepRegime`. -/
theorem fspdaStorm_potential_step {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad) (hn : 0 < n)
    (hreg : IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A
      a b c d_p e f_p g_p α β η γ a_x a_lam) (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask; let K := consensusMat n d; let μ := (Measure.pi P_i).prod P_a
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
          (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)) ∂μ ≤
      fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s -
        (α / 4) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 - (α / 8) * ‖netAvgMom s.mx‖ ^ 2 +
        (e * (2 * a_x ^ 2) + f_p * (4 * a_x ^ 2 * (n : ℝ))) * avgVar σ -
        a * (γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x -
        d_p * (η / 4) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (dualTrackVec α η gradf A s.x s.lam) -
        e * (a_x / 2) * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 -
        f_p * (a_x / 8) * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 -
        g_p * (a_lam / 2) *
          ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 := by
  dsimp only
  let R := expectedMask P_a mask; let K := consensusMat n d; let μ := (Measure.pi P_i).prod P_a
  rw [isFspdaStormStepRegime_iff] at hreg
  rcases hreg with ⟨ha, hb, hc, hd_p, he, hf_p, hg_p, hα, hβ, hβ1, hη, hαη, hηβ,
    hγ, hγ_max, hγ_lt, hax0, hax1, halam0, halam1, halam_sig, _, hb_eq, hc_eq,
    h2Lα, hα12, hα_step, hα_ax, hγ_ax, _, hF1, hF2, hF3, hF4,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
    hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8,
    hdmbar, hdmx1, hdmx2, hdmx3, hdmx4, hdmx5, hdmx6, hdmx7,
    hdml1, hdml2, hdml3, hmbar1, hmbar2, hmbar3⟩
  obtain ⟨hcF, hcmbar⟩ := coeff_bound_gradF_mbar hspec.1 hα hη hF1 hF2 hF3 hF4 hmbar1 hmbar2 hmbar3
  have hcx := coeff_bound_x hn hspec.1 ha hd_p hα hβ hη hγ hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10
    hx11 hx12 hx13 hx14 hx15 hx16 hx17
  have hcv := coeff_bound_v hn hspec.1 hα hη hγ_lt hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8
  obtain ⟨hcdmbar, hcdmx, hcdml⟩ := coeff_bound_mom hn hspec.1 he hf_p hg_p hη hγ hax0 hax1 halam0
    halam1 hdmbar hdmx1 hdmx2 hdmx3 hdmx4 hdmx5 hdmx6 hdmx7 hdml1 hdml2 hdml3
  have hmask : IsRandomMask mask := (hasBoundedGraphVar_iff.mp hgvar).1
  obtain ⟨h1_int, h2_int, h3_int, _⟩ := integrable_fspdaStormPointPotential_step
    (a := a) (b := b) (c := c) (d_p := d_p) (e := e) (f_p := f_p) (g_p := g_p)
    (α := α) (β := β) (η := η) (γ := γ) (a_x := a_x) (a_lam := a_lam) (f := f) hspec hvar hmask hn s
  simp only [fspdaStormStep_x, fspdaStormStep_lam] at h1_int h2_int h3_int
  let det_next := globalObj f (netAvg (s.x - α • s.mx)) +
    a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s.x - α • s.mx) +
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • K)).weightedNormSq
      (dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam)) +
    d_p * K.weightedInner (s.x - α • s.mx)
      (dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam))
  let g1 : (∀ i, Ξ_i i) × Ξ_a → ℝ := fun ω ↦
    ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
      netAvg (stackedGrad gradf (s.x - α • s.mx))‖ ^ 2
  let g2 : (∀ i, Ξ_i i) × Ξ_a → ℝ := fun ω ↦
    ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
      lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)‖ ^ 2
  let g3 : (∀ i, Ξ_i i) × Ξ_a → ℝ := fun ω ↦
    ‖Aᵀ.toEuclideanLin (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mlam -
      (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2
  have hpot_int_eq : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, fspdaStormPointPotential a b c d_p e f_p g_p α η γ f
      gradf A R (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)) ∂μ =
      det_next + e * ∫ ω, g1 ω ∂μ + f_p * ∫ ω, g2 ω ∂μ + g_p * ∫ ω, g3 ω ∂μ := by
    have h1 : Integrable (fun ω ↦ e * g1 ω) μ := h1_int.const_mul e
    have h2 : Integrable (fun ω ↦ f_p * g2 ω) μ := h2_int.const_mul f_p
    have h3 : Integrable (fun ω ↦ g_p * g3 ω) μ := h3_int.const_mul g_p
    have h01 : Integrable (fun ω ↦ det_next + e * g1 ω) μ := (integrable_const det_next).add h1
    have h012 : Integrable (fun ω ↦ (det_next + e * g1 ω) + f_p * g2 ω) μ := h01.add h2
    have hfn : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f
        gradf A R (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2))) =
        fun ω ↦ ((det_next + e * g1 ω) + f_p * g2 ω) + g_p * g3 ω := by
      ext ω; rw [fspdaStormPointPotential_def]; dsimp only [det_next, K, R, g1, g2, g3]
      simp only [fspdaStormStep_x, fspdaStormStep_lam]
    dsimp only [R, μ] at h1 h2 h3 h01 h012 hfn ⊢
    rw [hfn, integral_add h012 h3, integral_add h01 h2, integral_add (integrable_const det_next) h1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  dsimp only [g1, g2, g3] at hpot_int_eq; rw [hpot_int_eq, fspdaStormPointPotential_def]
  let v := dualTrackVec α η gradf A s.x s.lam
  have hW_le : (1 + β + α / η) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • K)).weightedNormSq v ≤
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • K)).weightedNormSq v +
        (β + α / η) * (b * ρ_min⁻¹ + c) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    have hloew : b • lapPinv A R + c • K ≤ (b * ρ_min⁻¹ + c) • K := by
      have h1 := matrix_smul_le_smul_of_nonneg hb.le hspec.lapPinv_le_inv_rho_min
      rw [smul_smul] at h1
      simpa only [add_smul] using add_le_add h1 (le_rfl (a := c • K))
    have hle : (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • K)).weightedNormSq v ≤
        (b * ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
      simpa only [matWeightedNormSq_smul_mat] using matWeightedNormSq_le_of_le hloew v
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ β + α / η)
    rw [← mul_assoc] at hmul; linarith
  have b_desc := fspdaStorm_descent hsmooth hn hα.le h2Lα s
  have b_cons := mul_le_mul_of_nonneg_left
    (fspdaStorm_consensus_tight hsmooth hspec hn hα hη.ne' hγ hγ_max hγ_lt hα_step s) ha.le
  dsimp only [K, R, v] at hW_le
  have b_verr := (fspdaStorm_v_err hsmooth hspec hn hα.le hη hαη hβ.le hβ1 hb hc s).trans
    (add_le_add (add_le_add (add_le_add (add_le_add hW_le le_rfl) le_rfl) le_rfl) le_rfl)
  have b_xv := mul_le_mul_of_nonneg_left
    (fspdaStorm_xv_inner hsmooth hspec hn hα hα12 h2Lα hη hβ.le hβ1 hηβ hγ.le hγ_max s) hd_p.le
  rw [matWeightedInner_comm (isSymm_consensusMat n d)] at b_xv
  have b_nmom := mul_le_mul_of_nonneg_left
    (fspdaStorm_net_mom_err (β := β) (γ := γ) (a_lam := a_lam) hsmooth hspec hvar hsamp hn
      hα.ne' hη.ne' hax0 hax1 s) he.le
  have b_mom := mul_le_mul_of_nonneg_left
    (fspdaStorm_mom_err_tight (β := β) (a_lam := a_lam) hsmooth hspec hvar hgvar hsamp hn hα hη.ne'
      hγ.le hax0 hax1 hα_ax hγ_ax s) hf_p.le
  have b_dmom := mul_le_mul_of_nonneg_left
    (fspdaStorm_mom_dual_err (β := β) (a_x := a_x) (P_i := P_i) (stocGrad := stocGrad)
      hsmooth hspec hgvar hn hα h2Lα hη.ne' hγ.le hγ_max halam0.le halam1 halam_sig s) hg_p.le
  have hcross_cancel : -a * ((2 * η * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) *
        (K - γ • (Aᵀ * R * A)).weightedInner s.x v) +
      2 * β * (b • K + c • (Aᵀ * R * A)).weightedInner v s.x +
      d_p * (K - (γ + η * β) • (Aᵀ * R * A)).weightedInner v s.x = d_p * K.weightedInner s.x v := by
    have h1r : 1 - γ * ρ_min ≠ 0 := (sub_pos.mpr hγ_lt).ne'
    rw [matWeightedInner_sub_mat, matWeightedInner_smul_mat, matWeightedInner_add_mat,
      matWeightedInner_smul_mat, matWeightedInner_smul_mat, matWeightedInner_sub_mat,
      matWeightedInner_smul_mat, matWeightedInner_comm (isSymm_consensusMat n d) v s.x,
      matWeightedInner_comm hspec.isSymm_lap v s.x, hb_eq, hc_eq]
    field_simp [hβ.ne', h1r]; ring
  have mx := mul_le_mul_of_nonneg_right hcx
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x)
  have mv := mul_le_mul_of_nonneg_right hcv
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v)
  have hsum_m := add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hcF (sq_nonneg ‖globalGrad gradf (netAvg s.x)‖))
        (mul_le_mul_of_nonneg_right hcmbar (sq_nonneg ‖netAvgMom s.mx‖)))
      (add_le_add mx mv))
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcdmbar
          (sq_nonneg ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖))
        (mul_le_mul_of_nonneg_right hcdmx
          (sq_nonneg ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖)))
      (mul_le_mul_of_nonneg_right hcdml
        (sq_nonneg ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖)))
  dsimp only [det_next, K, R, μ, v] at b_cons b_verr b_xv b_nmom b_mom b_dmom hcross_cancel hsum_m ⊢
  have hsum7 := add_le_add
    (add_le_add (add_le_add (add_le_add b_desc b_cons) (add_le_add b_verr b_xv)) b_nmom)
    (add_le_add b_mom b_dmom)
  have hcomb : ∀ {G L U R M₁ M₂ C₁ C₂ : ℝ}, L ≤ U → M₁ ≤ M₂ → C₁ = C₂ → G = L →
      U - R = (M₁ - M₂) + (C₁ - C₂) → G ≤ R := fun h1 h2 h3 h0 heq ↦ by linarith
  exact hcomb hsum7 hsum_m hcross_cancel (by ring) (by ring)

end Papers.arxiv_2410_18774

end
