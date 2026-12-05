module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márcia Lemos-Silva, Sandra Vaz, Delfim F.
   M. Torres, "Exact solution for a discrete-time SIR model", arXiv:2409.09157v1,
   https://arxiv.org/abs/2409.09157v1, DOI: https://doi.org/10.1016/j.apnum.2024.09.014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_09157.Scheme

import Mathlib.Tactic.Positivity

/-!
# Long-Term Behavior and Equilibrium Stability of the NSFD SIR Model

This module formalizes Subsection 3.4 (`\label{subsec4}`, "Long-term behavior", lines 492–680,
together with the equilibrium stability assertions on lines 521–525 and 759) of
Márcia Lemos-Silva, Sandra Vaz, and Delfim F. M. Torres, *Exact solution for a discrete-time SIR
model* (`arXiv:2409.09157v1`, `Lemos-Silva_Vaz_Torres-final.tex`).

We define the basic reproduction number $\mathcal{R}_0 = b / c$ and the one-step multiplicative
factors $a_i$ and $\tilde{a}_i$, establish the `Finset.Icc 1 n` reciprocal-sum product formulas for
$x_n$ and $y_n$ along with factor bounds, monotonicity/antitonicity, and decay thresholds, prove
convergence of all positive trajectories to the extinction equilibrium $(0, 0, N)$ when
$\mathcal{R}_0 \ge 1$ and to a disease-free equilibrium $(\alpha, 0, N - \alpha)$ with
$\alpha \in (0, N]$ when $\mathcal{R}_0 < 1$ via a quantitative exponential lower bound, and prove
Lyapunov stability and instability of the equilibria under iterates of `DiscreteSIR.nsfdStep`.

## Main declarations

- `DiscreteSIR.reproductionNumber`, `DiscreteSIR.one_lt_reproductionNumber_iff`,
  `DiscreteSIR.one_le_reproductionNumber_iff`, `DiscreteSIR.reproductionNumber_lt_one_iff`,
  `DiscreteSIR.stepRateRatio_lt_one_iff_one_lt_reproductionNumber`,
  `DiscreteSIR.one_lt_stepRateRatio_iff_reproductionNumber_lt_one`: basic reproduction number
  $\mathcal{R}_0 = b / c$ and threshold bridges to $\xi = (1 + c h) / (1 + b h)$.
- `DiscreteSIR.susceptibleFactor`, `DiscreteSIR.infectedFactor`,
  `DiscreteSIR.exactSusceptible_eq_prod_susceptibleFactor`,
  `DiscreteSIR.exactInfected_eq_prod_infectedFactor`,
  `DiscreteSIR.exactInfected_eq_prod_inv_add_Icc`,
  `DiscreteSIR.infectedFactor_one_lt_one_iff`, `DiscreteSIR.infectedFactor_lt_one_iff`,
  `DiscreteSIR.infectedFactor_lt_one_iff_log_lt`, `DiscreteSIR.exists_infectedFactor_lt_one`:
  one-step factors, product representations, monotonicity, and decay thresholds.
- `DiscreteSIR.tendsto_exactSusceptible_zero_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_exactInfected_zero_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_exactRemoved_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_equilibrium_of_isExplicitNSFDSIRSol_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_equilibrium_of_isImplicitNSFDSIRSol_of_one_le_reproductionNumber`:
  extinction convergence when $\mathcal{R}_0 \ge 1$.
- `DiscreteSIR.limitingSusceptible`, `DiscreteSIR.bddBelow_range_exactSusceptible`,
  `DiscreteSIR.tendsto_exactSusceptible_limitingSusceptible`,
  `DiscreteSIR.tendsto_exactInfected_zero`,
  `DiscreteSIR.exp_bound_le_exactSusceptible_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exp_bound_le_limitingSusceptible_of_reproductionNumber_lt_one`,
  `DiscreteSIR.limitingSusceptible_pos_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_exactSolution_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_of_isExplicitNSFDSIRSol_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_of_isImplicitNSFDSIRSol_of_reproductionNumber_lt_one`:
  limiting susceptible count, exponential lower bound, and disease-free convergence for
  $\mathcal{R}_0 < 1$.
- `DiscreteSIR.lyapunovStable_extinction_equilibrium`,
  `DiscreteSIR.lyapunovStable_diseaseFree_of_reproductionNumber_lt_one`,
  `DiscreteSIR.not_lyapunovStable_diseaseFree_of_one_le_reproductionNumber`: Lyapunov stability and
  instability of equilibria under `(nsfdStep b c h)^[n]`.

## Source correspondence

- Subsection 3.4 product rewritings and $\mathcal{R}_0$ (`\label{subsec4}`, `\label{xn:proof}`,
  `\label{yn:proof}`, lines 495–525): `DiscreteSIR.reproductionNumber`,
  `DiscreteSIR.susceptibleFactor`, `DiscreteSIR.infectedFactor`,
  `DiscreteSIR.exactSusceptible_eq_prod_susceptibleFactor`,
  `DiscreteSIR.exactInfected_eq_prod_infectedFactor`,
  `DiscreteSIR.exactInfected_eq_prod_inv_mul_div_Icc`,
  `DiscreteSIR.exactInfected_eq_prod_inv_add_Icc`.
- Subsection 3.4 extinction convergence (`\label{convergence:zero}`, `\label{a:xn}`, `\label{a:yn}`,
  lines 527–623): `DiscreteSIR.susceptibleFactor_succ_lt`, `DiscreteSIR.infectedFactor_succ_lt`,
  `DiscreteSIR.infectedFactor_one_lt_one_iff`, `DiscreteSIR.infectedFactor_lt_one_iff`,
  `DiscreteSIR.infectedFactor_lt_one_iff_log_lt`, `DiscreteSIR.exists_infectedFactor_lt_one`,
  `DiscreteSIR.tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_equilibrium_of_isExplicitNSFDSIRSol_of_one_le_reproductionNumber`,
  `DiscreteSIR.tendsto_equilibrium_of_isImplicitNSFDSIRSol_of_one_le_reproductionNumber`.
- Subsection 3.4 disease-free convergence (`\label{thm:04}`, lines 625–679):
  `DiscreteSIR.susceptibleFactor_lt_succ`, `DiscreteSIR.infectedFactor_lt_succ`,
  `DiscreteSIR.infectedFactor_lt_one`, `DiscreteSIR.limitingSusceptible`,
  `DiscreteSIR.exp_bound_le_limitingSusceptible_of_reproductionNumber_lt_one`,
  `DiscreteSIR.limitingSusceptible_pos_of_reproductionNumber_lt_one`,
  `DiscreteSIR.tendsto_exactSolution_limitingSusceptible_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_exactSolution_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_of_isExplicitNSFDSIRSol_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exists_equilibrium_tendsto_of_isImplicitNSFDSIRSol_of_reproductionNumber_lt_one`.
- Equilibrium stability (lines 521–525, 759): `DiscreteSIR.lyapunovStable_extinction_equilibrium`,
  `DiscreteSIR.lyapunovStable_diseaseFree_of_reproductionNumber_lt_one`,
  `DiscreteSIR.not_lyapunovStable_diseaseFree_of_one_le_reproductionNumber`.

-/

@[expose] public section

namespace Papers.arxiv_2409_09157.DiscreteSIR

/-! ### 1. Basic Reproduction Number and Step-Rate Thresholds -/

/-- Basic reproduction number `R₀ = b / c` of the SIR system. -/
noncomputable def reproductionNumber (b c : ℝ) : ℝ := b / c

/-- Definitional unfolding of `reproductionNumber`. -/
theorem reproductionNumber_def (b c : ℝ) : reproductionNumber b c = b / c := rfl

/-- Strict positivity of `reproductionNumber b c` for positive rates `b > 0` and `c > 0`. -/
theorem reproductionNumber_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    0 < reproductionNumber b c := div_pos hb hc

/-- At equal nonzero rates (`b = c ≠ 0`), `reproductionNumber c c = 1`. -/
theorem reproductionNumber_self {c : ℝ} (hc : c ≠ 0) : reproductionNumber c c = 1 := div_self hc

/-- For `c > 0`, `reproductionNumber b c = 1` holds if and only if `b = c`. -/
theorem reproductionNumber_eq_one_iff {b c : ℝ} (hc : 0 < c) :
    reproductionNumber b c = 1 ↔ b = c := div_eq_one_iff_eq hc.ne'

/-- For `c > 0`, `1 < reproductionNumber b c` holds if and only if `c < b`. -/
theorem one_lt_reproductionNumber_iff {b c : ℝ} (hc : 0 < c) :
    1 < reproductionNumber b c ↔ c < b := one_lt_div hc

/-- For `c > 0`, `1 ≤ reproductionNumber b c` holds if and only if `c ≤ b`. -/
theorem one_le_reproductionNumber_iff {b c : ℝ} (hc : 0 < c) :
    1 ≤ reproductionNumber b c ↔ c ≤ b := one_le_div hc

/-- For `c > 0`, `reproductionNumber b c < 1` holds if and only if `b < c`. -/
theorem reproductionNumber_lt_one_iff {b c : ℝ} (hc : 0 < c) :
    reproductionNumber b c < 1 ↔ b < c := div_lt_one hc

/-- For `b, c, h > 0`, `stepRateRatio b c h = 1 ↔ reproductionNumber b c = 1`. -/
theorem stepRateRatio_eq_one_iff_reproductionNumber_eq_one {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    stepRateRatio b c h = 1 ↔ reproductionNumber b c = 1 := by
  rw [stepRateRatio_eq_one_iff hb hh, reproductionNumber_eq_one_iff hc, eq_comm]

/-- For `b, c, h > 0`, `stepRateRatio b c h < 1 ↔ 1 < reproductionNumber b c`. -/
theorem stepRateRatio_lt_one_iff_one_lt_reproductionNumber {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    stepRateRatio b c h < 1 ↔ 1 < reproductionNumber b c := by
  rw [stepRateRatio_lt_one_iff hb hh, one_lt_reproductionNumber_iff hc]

/-- For `b, c, h > 0`, `stepRateRatio b c h ≤ 1 ↔ 1 ≤ reproductionNumber b c`. -/
theorem stepRateRatio_le_one_iff_one_le_reproductionNumber {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    stepRateRatio b c h ≤ 1 ↔ 1 ≤ reproductionNumber b c := by
  rw [stepRateRatio_le_one_iff hb hh, one_le_reproductionNumber_iff hc]

/-- For `b, c, h > 0`, `1 < stepRateRatio b c h ↔ reproductionNumber b c < 1`. -/
theorem one_lt_stepRateRatio_iff_reproductionNumber_lt_one {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    1 < stepRateRatio b c h ↔ reproductionNumber b c < 1 := by
  rw [one_lt_stepRateRatio_iff hb hh, reproductionNumber_lt_one_iff hc]

/-! ### 2. One-Step Multiplicative Factors and Product Representations -/

/-- One-step susceptible multiplicative factor `1 / (1 + b * h / (1 + κ̄ * ξ^(i - 1)))`. -/
noncomputable def susceptibleFactor (b c h x₀ y₀ : ℝ) (i : ℕ) : ℝ :=
  1 / (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)))

/-- Definitional unfolding of `susceptibleFactor`. -/
theorem susceptibleFactor_def (b c h x₀ y₀ : ℝ) (i : ℕ) :
    susceptibleFactor b c h x₀ y₀ i =
      1 / (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))) := rfl

/-- One-step infected multiplicative factor `1 / (ξ * (1 + b * h / (1 + κ̄ * ξ^(i - 1))))`. -/
noncomputable def infectedFactor (b c h x₀ y₀ : ℝ) (i : ℕ) : ℝ :=
  1 / (stepRateRatio b c h *
    (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))))

/-- Definitional unfolding of `infectedFactor`. -/
theorem infectedFactor_def (b c h x₀ y₀ : ℝ) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i =
      1 / (stepRateRatio b c h *
        (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)))) := rfl

/-- Expresses `infectedFactor` as `susceptibleFactor` divided by `stepRateRatio b c h`. -/
theorem infectedFactor_eq_susceptibleFactor_div (b c h x₀ y₀ : ℝ) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i = susceptibleFactor b c h x₀ y₀ i / stepRateRatio b c h := by
  rw [infectedFactor_def, susceptibleFactor_def, div_div, mul_comm]

/-- Rewrites `infectedFactor` with expanded denominator `ξ + b * h * ξ / (1 + κ̄ * ξ^(i - 1))`. -/
theorem infectedFactor_eq_inv_add (b c h x₀ y₀ : ℝ) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i =
      1 / (stepRateRatio b c h +
        b * h * stepRateRatio b c h /
          (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))) := by
  rw [infectedFactor_def]; congr 1; simp only [div_eq_mul_inv]; ring

private lemma susceptibleFactor_eq_div {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    susceptibleFactor b c h x₀ y₀ i =
      (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
        (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) := by
  rw [susceptibleFactor_def]
  have := susceptibleRatio_pos hx₀ hy₀
  have := stepRateRatio_pos hb hc hh
  have hnum : 0 < 1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1) := by positivity
  have hden : 0 < 1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1) := by
    positivity
  field_simp [hnum.ne', hden.ne']; ring

private lemma infectedFactor_eq_inv_mul_div {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i =
      1 / stepRateRatio b c h *
        ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))) := by
  rw [infectedFactor_eq_susceptibleFactor_div, susceptibleFactor_eq_div hb hc hh hx₀ hy₀,
    one_div_mul_eq_div, div_right_comm]

private lemma prod_Icc_sub_one_eq_range (g : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, g (i - 1)) = ∏ k ∈ Finset.range n, g k := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Nat.add_comm n 1, Finset.prod_Ico_eq_prod_range]
  simp

/-- Product representation of `exactSusceptible` over `Finset.Icc 1 n` in terms of
`susceptibleFactor` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactSusceptible_eq_prod_susceptibleFactor {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n =
      x₀ * ∏ i ∈ Finset.Icc 1 n, susceptibleFactor b c h x₀ y₀ i := by
  rw [exactSusceptible_eq_prod_inv_one_add hb hc hh hx₀ hy₀ n,
    ← prod_Icc_sub_one_eq_range
      (fun k ↦ 1 / (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k))) n]
  rfl

/-- Product representation of `exactInfected` over `Finset.Icc 1 n` in terms of `infectedFactor`
for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactInfected_eq_prod_infectedFactor {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ * ∏ i ∈ Finset.Icc 1 n, infectedFactor b c h x₀ y₀ i := by
  rw [exactInfected_eq_prod_inv_add hb hc hh hx₀ hy₀ n,
    ← prod_Icc_sub_one_eq_range (fun k ↦ 1 / (stepRateRatio b c h +
      b * h * stepRateRatio b c h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k))) n]
  exact congrArg (y₀ * ·) (Finset.prod_congr rfl fun i _ ↦ (infectedFactor_eq_inv_add ..).symm)

/-- Factored `Finset.Icc 1 n` product representation of `exactInfected` with `(1 / ξ)` pulled
inside each factor for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactInfected_eq_prod_inv_mul_div_Icc {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ * ∏ i ∈ Finset.Icc 1 n,
        (1 / stepRateRatio b c h *
          ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
            (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)))) := by
  rw [exactInfected_eq_prod_infectedFactor hb hc hh hx₀ hy₀ n]
  exact congrArg (y₀ * ·)
    (Finset.prod_congr rfl fun i _ ↦ infectedFactor_eq_inv_mul_div hb hc hh hx₀ hy₀ i)

/-- Expanded-denominator `Finset.Icc 1 n` product representation of `exactInfected` for
`b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactInfected_eq_prod_inv_add_Icc {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ * ∏ i ∈ Finset.Icc 1 n,
        1 / (stepRateRatio b c h +
          b * h * stepRateRatio b c h /
            (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))) := by
  rw [exactInfected_eq_prod_infectedFactor hb hc hh hx₀ hy₀ n]
  exact congrArg (y₀ * ·) (Finset.prod_congr rfl fun i _ ↦ infectedFactor_eq_inv_add b c h x₀ y₀ i)

private lemma exactSusceptible_succ_eq_mul_susceptibleFactor {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ (n + 1) =
      exactSusceptible b c h x₀ y₀ n * susceptibleFactor b c h x₀ y₀ (n + 1) := by
  rw [exactSusceptible_succ, susceptibleFactor_eq_div hb hc hh hx₀ hy₀ (n + 1), Nat.add_sub_cancel]

private lemma exactInfected_succ_eq_mul_infectedFactor {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ (n + 1) =
      exactInfected b c h x₀ y₀ n * infectedFactor b c h x₀ y₀ (n + 1) := by
  rw [exactInfected_succ, infectedFactor_eq_inv_mul_div hb hc hh hx₀ hy₀ (n + 1),
    Nat.add_sub_cancel]
  ring

/-- Strict positivity of `susceptibleFactor b c h x₀ y₀ i` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem susceptibleFactor_pos {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    0 < susceptibleFactor b c h x₀ y₀ i := by
  rw [susceptibleFactor_def]
  have := susceptibleRatio_pos hx₀ hy₀
  have := stepRateRatio_pos hb hc hh
  positivity

/-- Strict upper bound `susceptibleFactor b c h x₀ y₀ i < 1` for `b, c, h > 0` and
`x₀, y₀ > 0`. -/
theorem susceptibleFactor_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    susceptibleFactor b c h x₀ y₀ i < 1 := by
  rw [susceptibleFactor_def]
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hq : 0 < b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) := by
    positivity
  exact (div_lt_one (by linarith)).2 (by linarith)

/-- Strict positivity of `infectedFactor b c h x₀ y₀ i` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem infectedFactor_pos {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    0 < infectedFactor b c h x₀ y₀ i := by
  rw [infectedFactor_eq_susceptibleFactor_div]
  exact div_pos (susceptibleFactor_pos hb hc hh hx₀ hy₀ i) (stepRateRatio_pos hb hc hh)

/-- Strict upper bound `infectedFactor b c h x₀ y₀ i < 1 / stepRateRatio b c h` for `b, c, h > 0`
and `x₀, y₀ > 0`. -/
theorem infectedFactor_lt_inv_stepRateRatio {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i < 1 / stepRateRatio b c h := by
  rw [infectedFactor_eq_susceptibleFactor_div]
  exact div_lt_div_of_pos_right (susceptibleFactor_lt_one hb hc hh hx₀ hy₀ i)
    (stepRateRatio_pos hb hc hh)

private lemma inv_one_add_div_lt_of_lt {a u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (huv : u < v) :
    1 / (1 + a / (1 + u)) < 1 / (1 + a / (1 + v)) := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hdiv : a / (1 + v) < a / (1 + u) := div_lt_div_of_pos_left ha hu1 (by linarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- When `c < b`, `susceptibleFactor b c h x₀ y₀` strictly decreases from `i` to `i + 1` for every
`i ≥ 1`. -/
theorem susceptibleFactor_succ_lt {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hcb : c < b) {i : ℕ} (hi : 1 ≤ i) :
    susceptibleFactor b c h x₀ y₀ (i + 1) < susceptibleFactor b c h x₀ y₀ i := by
  rw [susceptibleFactor_def, susceptibleFactor_def, Nat.add_sub_cancel]
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ_pos : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hξ_lt : stepRateRatio b c h < 1 := (stepRateRatio_lt_one_iff hb hh).2 hcb
  have hpow : stepRateRatio b c h ^ i < stepRateRatio b c h ^ (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hξ_pos (i - 1)) hξ_lt
  exact inv_one_add_div_lt_of_lt (mul_pos hb hh) (by positivity) (mul_lt_mul_of_pos_left hpow hκ)

/-- When `c < b`, `infectedFactor b c h x₀ y₀` strictly decreases from `i` to `i + 1` for every
`i ≥ 1`. -/
theorem infectedFactor_succ_lt {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hcb : c < b) {i : ℕ} (hi : 1 ≤ i) :
    infectedFactor b c h x₀ y₀ (i + 1) < infectedFactor b c h x₀ y₀ i := by
  rw [infectedFactor_eq_susceptibleFactor_div, infectedFactor_eq_susceptibleFactor_div]
  exact div_lt_div_of_pos_right (susceptibleFactor_succ_lt hb hc hh hx₀ hy₀ hcb hi)
    (stepRateRatio_pos hb hc hh)

/-- Exact initial-decay threshold: for `b, c, h > 0` and `x₀, y₀ > 0`, `infectedFactor b c h x₀ y₀
1 < 1` holds if and only if `b * susceptibleRatio x₀ y₀ / (1 + b * h + susceptibleRatio x₀ y₀) <
c`. -/
theorem infectedFactor_one_lt_one_iff {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    infectedFactor b c h x₀ y₀ 1 < 1 ↔
      b * susceptibleRatio x₀ y₀ / (1 + b * h + susceptibleRatio x₀ y₀) < c := by
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hch : 0 < 1 + c * h := by positivity
  have hden : 0 < 1 + b * h + susceptibleRatio x₀ y₀ := by positivity
  rw [infectedFactor_eq_inv_mul_div hb hc hh hx₀ hy₀ 1, stepRateRatio_def]
  simp only [Nat.sub_self, pow_zero, mul_one, one_div_div]
  rw [div_mul_div_comm, div_lt_one (mul_pos hch hden), div_lt_iff₀ hden]
  exact ⟨fun hlt ↦ (mul_lt_mul_iff_left₀ hh).1 (by nlinarith),
    fun hlt ↦ by nlinarith [mul_lt_mul_of_pos_right hlt hh]⟩

/-- Step-index threshold characterization: for `b, c, h > 0`, `x₀, y₀ > 0`, and `c < b`,
`infectedFactor b c h x₀ y₀ p < 1` holds if and only if
`stepRateRatio b c h ^ (p - 1) < c * h / (susceptibleRatio x₀ y₀ * (1 - stepRateRatio b c h))`. -/
theorem infectedFactor_lt_one_iff {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hcb : c < b) (p : ℕ) :
    infectedFactor b c h x₀ y₀ p < 1 ↔
      stepRateRatio b c h ^ (p - 1) <
        c * h / (susceptibleRatio x₀ y₀ * (1 - stepRateRatio b c h)) := by
  set κ := susceptibleRatio x₀ y₀
  set ξ := stepRateRatio b c h
  have hκ : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hξ_pos : 0 < ξ := stepRateRatio_pos hb hc hh
  have hξ_lt : ξ < 1 := (stepRateRatio_lt_one_iff hb hh).2 hcb
  have hbh : 0 < 1 + b * h := by positivity
  have hξ_mul : ξ * (1 + b * h) = 1 + c * h := stepRateRatio_mul_one_add hbh.ne'
  have hden : 0 < 1 + b * h + κ * ξ ^ (p - 1) := by positivity
  have hsub : 0 < κ * (1 - ξ) := mul_pos hκ (sub_pos.2 hξ_lt)
  rw [infectedFactor_eq_susceptibleFactor_div, div_lt_one hξ_pos,
    susceptibleFactor_eq_div hb hc hh hx₀ hy₀ p, div_lt_iff₀ hden, lt_div_iff₀ hsub]
  exact ⟨fun hlt ↦ by nlinarith [hξ_mul], fun hlt ↦ by nlinarith [hξ_mul]⟩

/-- Logarithmic step-index threshold: for `b, c, h > 0`, `x₀, y₀ > 0`, `c < b`, and `p ≥ 1`,
`infectedFactor b c h x₀ y₀ p < 1` holds if and only if
`1 + Real.log (c * h / ((1 - stepRateRatio b c h) * susceptibleRatio x₀ y₀)) /
  Real.log (stepRateRatio b c h) < p`. -/
theorem infectedFactor_lt_one_iff_log_lt {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hcb : c < b) {p : ℕ} (hp : 1 ≤ p) :
    infectedFactor b c h x₀ y₀ p < 1 ↔
      1 + Real.log (c * h / ((1 - stepRateRatio b c h) * susceptibleRatio x₀ y₀)) /
          Real.log (stepRateRatio b c h) < (p : ℝ) := by
  rw [infectedFactor_lt_one_iff hb hc hh hx₀ hy₀ hcb p]
  set κ := susceptibleRatio x₀ y₀
  set ξ := stepRateRatio b c h
  have hκ : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hξ_pos : 0 < ξ := stepRateRatio_pos hb hc hh
  have hξ_lt : ξ < 1 := (stepRateRatio_lt_one_iff hb hh).2 hcb
  have h1ξ : 0 < 1 - ξ := sub_pos.2 hξ_lt
  have hrhs_pos : 0 < c * h / (κ * (1 - ξ)) := by positivity
  rw [← Real.log_lt_log_iff (pow_pos hξ_pos (p - 1)) hrhs_pos, Real.log_pow, Nat.cast_sub hp,
    Nat.cast_one, mul_comm κ (1 - ξ), ← div_lt_iff_of_neg (Real.log_neg hξ_pos hξ_lt)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Existence of a contraction threshold step: when `c < b` and `b, c, h, x₀, y₀ > 0`, there exists
`p ≥ 1` such that `infectedFactor b c h x₀ y₀ p < 1`. -/
theorem exists_infectedFactor_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hcb : c < b) :
    ∃ p ≥ 1, infectedFactor b c h x₀ y₀ p < 1 := by
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ_pos : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hξ_lt : stepRateRatio b c h < 1 := (stepRateRatio_lt_one_iff hb hh).2 hcb
  have hrhs_pos : 0 < c * h / (susceptibleRatio x₀ y₀ * (1 - stepRateRatio b c h)) :=
    div_pos (mul_pos hc hh) (mul_pos hκ (sub_pos.2 hξ_lt))
  rcases ((tendsto_pow_atTop_nhds_zero_of_lt_one hξ_pos.le hξ_lt).eventually
    (gt_mem_nhds hrhs_pos)).exists with ⟨k, hk⟩
  refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
  rwa [infectedFactor_lt_one_iff hb hc hh hx₀ hy₀ hcb (k + 1), Nat.add_sub_cancel]

/-- When `b < c`, `susceptibleFactor b c h x₀ y₀` strictly increases from `i` to `i + 1` for every
`i ≥ 1`. -/
theorem susceptibleFactor_lt_succ {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hbc : b < c) {i : ℕ} (hi : 1 ≤ i) :
    susceptibleFactor b c h x₀ y₀ i < susceptibleFactor b c h x₀ y₀ (i + 1) := by
  rw [susceptibleFactor_def, susceptibleFactor_def, Nat.add_sub_cancel]
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ_pos : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hξ_gt : 1 < stepRateRatio b c h := (one_lt_stepRateRatio_iff hb hh).2 hbc
  have hpow : stepRateRatio b c h ^ (i - 1) < stepRateRatio b c h ^ i := by
    conv_rhs => rw [← Nat.sub_add_cancel hi, pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hξ_pos (i - 1)) hξ_gt
  exact inv_one_add_div_lt_of_lt (mul_pos hb hh) (by positivity) (mul_lt_mul_of_pos_left hpow hκ)

/-- When `b < c`, `infectedFactor b c h x₀ y₀` strictly increases from `i` to `i + 1` for every
`i ≥ 1`. -/
theorem infectedFactor_lt_succ {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hbc : b < c) {i : ℕ} (hi : 1 ≤ i) :
    infectedFactor b c h x₀ y₀ i < infectedFactor b c h x₀ y₀ (i + 1) := by
  rw [infectedFactor_eq_susceptibleFactor_div, infectedFactor_eq_susceptibleFactor_div]
  exact div_lt_div_of_pos_right (susceptibleFactor_lt_succ hb hc hh hx₀ hy₀ hbc hi)
    (stepRateRatio_pos hb hc hh)

/-- When `b < c`, every factor `infectedFactor b c h x₀ y₀ i` is strictly less than `1`. -/
theorem infectedFactor_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hbc : b < c) (i : ℕ) :
    infectedFactor b c h x₀ y₀ i < 1 := by
  have hξ_gt : 1 < stepRateRatio b c h := (one_lt_stepRateRatio_iff hb hh).2 hbc
  exact (infectedFactor_lt_inv_stepRateRatio hb hc hh hx₀ hy₀ i).trans
    ((div_lt_one (zero_lt_one.trans hξ_gt)).2 hξ_gt)

/-! ### 3. Convergence to the Extinction Equilibrium for `1 ≤ reproductionNumber b c` -/

private lemma infectedFactor_antitoneOn_Ici {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hcb : c < b) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    infectedFactor b c h x₀ y₀ q ≤ infectedFactor b c h x₀ y₀ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction k with
  | zero => simp
  | succ k ih =>
    exact (infectedFactor_succ_lt hb hc hh hx₀ hy₀ hcb (hp.trans (Nat.le_add_right p k))).le.trans
      (ih (Nat.le_add_right p k))

private lemma exactSusceptible_le_mul_susceptibleFactor_one_pow {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n ≤ x₀ * susceptibleFactor b c h x₀ y₀ 1 ^ n := by
  have hξ_pos : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hξ_le : stepRateRatio b c h ≤ 1 :=
    (stepRateRatio_le_one_iff_one_le_reproductionNumber hb hc hh).2 hR₀
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  induction n with
  | zero => simp
  | succ n ih =>
    rw [exactSusceptible_succ_eq_mul_susceptibleFactor hb hc hh hx₀ hy₀ n, pow_succ, ← mul_assoc]
    have hfac_le : susceptibleFactor b c h x₀ y₀ (n + 1) ≤ susceptibleFactor b c h x₀ y₀ 1 := by
      rw [susceptibleFactor_def, susceptibleFactor_def, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        mul_one]
      have hpow_le : stepRateRatio b c h ^ n ≤ 1 := pow_le_one₀ hξ_pos.le hξ_le
      have hdiv_ge : b * h / (1 + susceptibleRatio x₀ y₀) ≤
          b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) :=
        div_le_div_of_nonneg_left (mul_pos hb hh).le (by positivity) (by nlinarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mul_le_mul ih hfac_le (susceptibleFactor_pos hb hc hh hx₀ hy₀ (n + 1)).le
      (mul_nonneg hx₀.le (pow_nonneg (susceptibleFactor_pos hb hc hh hx₀ hy₀ 1).le n))

/-- When `1 ≤ reproductionNumber b c`, the exact susceptible sequence `exactSusceptible b c h x₀ y₀`
converges to `0` as `n → ∞`. -/
theorem tendsto_exactSusceptible_zero_of_one_le_reproductionNumber {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) :
    Filter.Tendsto (exactSusceptible b c h x₀ y₀) Filter.atTop (nhds 0) := by
  have ha_pos : 0 < susceptibleFactor b c h x₀ y₀ 1 := susceptibleFactor_pos hb hc hh hx₀ hy₀ 1
  have ha_lt : susceptibleFactor b c h x₀ y₀ 1 < 1 := susceptibleFactor_lt_one hb hc hh hx₀ hy₀ 1
  have hupper : Filter.Tendsto (fun n ↦ x₀ * susceptibleFactor b c h x₀ y₀ 1 ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha_pos.le ha_lt).const_mul x₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦ (exactSusceptible_pos hb hc hh hx₀ hy₀ n).le)
    (Filter.Eventually.of_forall
      (exactSusceptible_le_mul_susceptibleFactor_one_pow hb hc hh hx₀ hy₀ hR₀))

/-- When `1 ≤ reproductionNumber b c`, the exact infected sequence `exactInfected b c h x₀ y₀`
converges to `0` as `n → ∞`. -/
theorem tendsto_exactInfected_zero_of_one_le_reproductionNumber {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) :
    Filter.Tendsto (exactInfected b c h x₀ y₀) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le ((one_le_reproductionNumber_iff hc).1 hR₀) with rfl | hlt
  · have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
    set r := (1 + susceptibleRatio x₀ y₀) / (1 + c * h + susceptibleRatio x₀ y₀)
    have hr_lt : r < 1 := (div_lt_one (by positivity)).2 (by linarith [mul_pos hc hh])
    have hgeom : Filter.Tendsto (fun n ↦ y₀ * r ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul y₀
    exact hgeom.congr fun n ↦ (exactInfected_of_eq hc hh n).symm
  · obtain ⟨p, hp, hfac_lt⟩ := exists_infectedFactor_lt_one hb hc hh hx₀ hy₀ hlt
    have hfac_pos : 0 < infectedFactor b c h x₀ y₀ p := infectedFactor_pos hb hc hh hx₀ hy₀ p
    rw [← Filter.tendsto_add_atTop_iff_nat p]
    have hbound : ∀ m : ℕ, exactInfected b c h x₀ y₀ (m + p) ≤
        exactInfected b c h x₀ y₀ p * infectedFactor b c h x₀ y₀ p ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_add, exactInfected_succ_eq_mul_infectedFactor hb hc hh hx₀ hy₀ (m + p),
          pow_succ, ← mul_assoc]
        exact mul_le_mul ih (infectedFactor_antitoneOn_Ici hb hc hh hx₀ hy₀ hlt hp (by omega))
          (infectedFactor_pos hb hc hh hx₀ hy₀ (m + p + 1)).le
          (mul_nonneg (exactInfected_pos hb hc hh hx₀ hy₀ p).le (pow_nonneg hfac_pos.le m))
    have hupper : Filter.Tendsto
        (fun m ↦ exactInfected b c h x₀ y₀ p * infectedFactor b c h x₀ y₀ p ^ m)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hfac_pos.le hfac_lt).const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun m ↦ (exactInfected_pos hb hc hh hx₀ hy₀ (m + p)).le)
      (Filter.Eventually.of_forall hbound)

/-- When `1 ≤ reproductionNumber b c`, the exact removed sequence `exactRemoved b c h x₀ y₀ z₀`
converges to the total population `x₀ + y₀ + z₀` as `n → ∞`. -/
theorem tendsto_exactRemoved_of_one_le_reproductionNumber {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) (z₀ : ℝ) :
    Filter.Tendsto (exactRemoved b c h x₀ y₀ z₀) Filter.atTop (nhds (x₀ + y₀ + z₀)) := by
  have hsub := (tendsto_const_nhds (x := x₀ + y₀ + z₀).sub
    (tendsto_exactSusceptible_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀)).sub
    (tendsto_exactInfected_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀)
  simp only [sub_zero] at hsub
  exact hsub.congr fun n ↦ (exactRemoved_eq_sub b c h x₀ y₀ z₀ n).symm

/-- When `1 ≤ reproductionNumber b c`, the closed-form solution triple `(exactSusceptible,
exactInfected, exactRemoved)` converges to the extinction equilibrium `(0, 0, x₀ + y₀ + z₀)`. -/
theorem tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) (z₀ : ℝ) :
    Filter.Tendsto
      (fun n ↦ (exactSusceptible b c h x₀ y₀ n, exactInfected b c h x₀ y₀ n,
                exactRemoved b c h x₀ y₀ z₀ n))
      Filter.atTop (nhds (0, 0, x₀ + y₀ + z₀)) :=
  (tendsto_exactSusceptible_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀).prodMk_nhds
    ((tendsto_exactInfected_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀).prodMk_nhds
      (tendsto_exactRemoved_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀ z₀))

/-- Every trajectory `(x, y, z)` of `IsExplicitNSFDSIRSol b c h x y z` with positive parameters,
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀`, and `1 ≤ reproductionNumber b c` converges to the
extinction equilibrium `(0, 0, x₀ + y₀ + z₀)`. -/
theorem tendsto_equilibrium_of_isExplicitNSFDSIRSol_of_one_le_reproductionNumber
    {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    Filter.Tendsto (fun n ↦ (x n, y n, z n)) Filter.atTop (nhds (0, 0, x₀ + y₀ + z₀)) := by
  have heq := (isExplicitNSFDSIRSol_iff_eq_exactSolution hb hc hh hx₀ hy₀ hx0 hy0 hz0).1 hsol
  refine (tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber
    hb hc hh hx₀ hy₀ hR₀ z₀).congr fun n ↦ ?_
  rcases heq n with ⟨hxn, hyn, hzn⟩; rw [hxn, hyn, hzn]

/-- Every trajectory `(x, y, z)` of `IsImplicitNSFDSIRSol b c h x y z` with positive parameters,
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀`, and `1 ≤ reproductionNumber b c` converges to the
extinction equilibrium `(0, 0, x₀ + y₀ + z₀)`. -/
theorem tendsto_equilibrium_of_isImplicitNSFDSIRSol_of_one_le_reproductionNumber
    {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    Filter.Tendsto (fun n ↦ (x n, y n, z n)) Filter.atTop (nhds (0, 0, x₀ + y₀ + z₀)) :=
  tendsto_equilibrium_of_isExplicitNSFDSIRSol_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh
      (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀)).1 hsol) hx0 hy0 hz0

/-! ### 4. Limiting Susceptible Population and Disease-Free Convergence for `R₀ < 1` -/

/-- Asymptotic limiting susceptible population `α = inf_n exactSusceptible b c h x₀ y₀ n`. -/
noncomputable def limitingSusceptible (b c h x₀ y₀ : ℝ) : ℝ :=
  sInf (Set.range (exactSusceptible b c h x₀ y₀))

/-- Definitional unfolding of `limitingSusceptible`. -/
theorem limitingSusceptible_def (b c h x₀ y₀ : ℝ) :
    limitingSusceptible b c h x₀ y₀ = sInf (Set.range (exactSusceptible b c h x₀ y₀)) := rfl

/-- The range of `exactSusceptible b c h x₀ y₀` is bounded below by `0` for `b, c, h > 0` and
`x₀, y₀ > 0`. -/
theorem bddBelow_range_exactSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    BddBelow (Set.range (exactSusceptible b c h x₀ y₀)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (exactSusceptible_pos hb hc hh hx₀ hy₀ n).le⟩

/-- `limitingSusceptible b c h x₀ y₀` is a lower bound for `exactSusceptible b c h x₀ y₀ n` at
every step `n` when `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem limitingSusceptible_le_exactSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    limitingSusceptible b c h x₀ y₀ ≤ exactSusceptible b c h x₀ y₀ n :=
  csInf_le (bddBelow_range_exactSusceptible hb hc hh hx₀ hy₀) ⟨n, rfl⟩

/-- Non-negativity of `limitingSusceptible b c h x₀ y₀` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem limitingSusceptible_nonneg {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    0 ≤ limitingSusceptible b c h x₀ y₀ :=
  le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨n, rfl⟩; exact (exactSusceptible_pos hb hc hh hx₀ hy₀ n).le)

/-- Strict upper bound `limitingSusceptible b c h x₀ y₀ < x₀` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem limitingSusceptible_lt_init {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    limitingSusceptible b c h x₀ y₀ < x₀ :=
  (limitingSusceptible_le_exactSusceptible hb hc hh hx₀ hy₀ 1).trans_lt
    ((exactSusceptible_succ_lt hb hc hh hx₀ hy₀ 0).trans_eq (exactSusceptible_zero b c h x₀ y₀))

/-- Unconditional convergence of `exactSusceptible b c h x₀ y₀` to `limitingSusceptible b c h x₀
y₀` for all `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem tendsto_exactSusceptible_limitingSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    Filter.Tendsto (exactSusceptible b c h x₀ y₀) Filter.atTop
      (nhds (limitingSusceptible b c h x₀ y₀)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
    ha.trans_le (limitingSusceptible_le_exactSusceptible hb hc hh hx₀ hy₀ n), fun u hu ↦ ?_⟩
  rcases exists_lt_of_csInf_lt (Set.range_nonempty _) hu with ⟨_, ⟨N, rfl⟩, hN⟩
  exact Filter.eventually_atTop.2
    ⟨N, fun n hn ↦ ((strictAnti_exactSusceptible hb hc hh hx₀ hy₀).antitone hn).trans_lt hN⟩

/-- When `1 ≤ reproductionNumber b c`, `limitingSusceptible b c h x₀ y₀ = 0`. -/
theorem limitingSusceptible_eq_zero_of_one_le_reproductionNumber {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : 1 ≤ reproductionNumber b c) :
    limitingSusceptible b c h x₀ y₀ = 0 :=
  tendsto_nhds_unique (tendsto_exactSusceptible_limitingSusceptible hb hc hh hx₀ hy₀)
    (tendsto_exactSusceptible_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀)

/-- Quantitative uniform exponential lower bound on `exactSusceptible b c h x₀ y₀ n` when
`reproductionNumber b c < 1`: for every `n : ℕ`,
`x₀ * exp (-(b * h / (κ̄ * (1 - ξ⁻¹)))) ≤ exactSusceptible b c h x₀ y₀ n`. -/
theorem exp_bound_le_exactSusceptible_of_reproductionNumber_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) (n : ℕ) :
    x₀ * Real.exp (-(b * h / (susceptibleRatio x₀ y₀ * (1 - (stepRateRatio b c h)⁻¹)))) ≤
      exactSusceptible b c h x₀ y₀ n := by
  set κ := susceptibleRatio x₀ y₀
  set ξ := stepRateRatio b c h
  set r := ξ⁻¹
  have hκ : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hξ_gt : 1 < ξ := (one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ_gt
  have hr_pos : 0 < r := inv_pos.2 hξ_pos
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hξ_gt
  have h1r : 0 < 1 - r := sub_pos.2 hr_lt
  rw [exactSusceptible_eq_prod_inv_one_add hb hc hh hx₀ hy₀ n]
  refine mul_le_mul_of_nonneg_left ?_ hx₀.le
  have hterm : ∀ k ∈ Finset.range n,
      Real.exp (-(b * h / κ * r ^ k)) ≤ 1 / (1 + b * h / (1 + κ * ξ ^ k)) := by
    intro k _
    set u := b * h / (1 + κ * ξ ^ k)
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ b * h / κ * r ^ k := by
      have hdiv : u ≤ b * h / (κ * ξ ^ k) :=
        div_le_div_of_nonneg_left (mul_pos hb hh).le (mul_pos hκ (pow_pos hξ_pos k)) (by linarith)
      refine hdiv.trans_eq ?_
      rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv (b * h / κ), div_eq_mul_inv (b * h),
        mul_assoc]
    have hexp_u : Real.exp (-u) ≤ 1 / (1 + u) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp u])
    exact (Real.exp_le_exp.2 (neg_le_neg hu_le)).trans hexp_u
  have hprod := Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) hterm
  rw [← Real.exp_sum] at hprod
  have hsum_le : -(b * h / (κ * (1 - r))) ≤ ∑ k ∈ Finset.range n, -(b * h / κ * r ^ k) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff, geom_sum_eq hr_lt.ne n]
    have hgeom : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith [pow_pos hr_pos n]) h1r.le
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by rw [mul_one_div, div_div])
  exact (Real.exp_le_exp.2 hsum_le).trans hprod

/-- Quantitative exponential lower bound on `limitingSusceptible b c h x₀ y₀` when
`reproductionNumber b c < 1`. -/
theorem exp_bound_le_limitingSusceptible_of_reproductionNumber_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) :
    x₀ * Real.exp (-(b * h / (susceptibleRatio x₀ y₀ * (1 - (stepRateRatio b c h)⁻¹)))) ≤
      limitingSusceptible b c h x₀ y₀ :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact
    exp_bound_le_exactSusceptible_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀ hR₀ n)

/-- Strict positivity of `limitingSusceptible b c h x₀ y₀` when `reproductionNumber b c < 1`. -/
theorem limitingSusceptible_pos_of_reproductionNumber_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) :
    0 < limitingSusceptible b c h x₀ y₀ :=
  (mul_pos hx₀ (Real.exp_pos _)).trans_le
    (exp_bound_le_limitingSusceptible_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀ hR₀)

/-- When `reproductionNumber b c < 1` and `z₀ ≥ 0`, `limitingSusceptible b c h x₀ y₀` lies strictly
inside the open interval `(0, x₀ + y₀ + z₀)`. -/
theorem limitingSusceptible_mem_Ioo {b c h x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hR₀ : reproductionNumber b c < 1) :
    limitingSusceptible b c h x₀ y₀ ∈ Set.Ioo 0 (x₀ + y₀ + z₀) :=
  ⟨limitingSusceptible_pos_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀ hR₀,
    (limitingSusceptible_lt_init hb hc hh hx₀ hy₀).trans (by linarith)⟩

/-- When `reproductionNumber b c < 1` and `z₀ ≥ 0`, `limitingSusceptible b c h x₀ y₀` belongs to
`Set.Ioc 0 (x₀ + y₀ + z₀)`. -/
theorem limitingSusceptible_mem_Ioc {b c h x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hR₀ : reproductionNumber b c < 1) :
    limitingSusceptible b c h x₀ y₀ ∈ Set.Ioc 0 (x₀ + y₀ + z₀) :=
  Set.Ioo_subset_Ioc_self (limitingSusceptible_mem_Ioo hb hc hh hx₀ hy₀ hz₀ hR₀)

private lemma exactInfected_le_mul_inv_stepRateRatio_pow {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ n ≤ y₀ * (1 / stepRateRatio b c h) ^ n := by
  have hξ_pos : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  induction n with
  | zero => simp
  | succ n ih =>
    rw [exactInfected_succ_eq_mul_infectedFactor hb hc hh hx₀ hy₀ n, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (infectedFactor_lt_inv_stepRateRatio hb hc hh hx₀ hy₀ (n + 1)).le
      (infectedFactor_pos hb hc hh hx₀ hy₀ (n + 1)).le
      (mul_nonneg hy₀.le (pow_nonneg (by positivity) n))

/-- When `reproductionNumber b c < 1`, the exact infected sequence `exactInfected b c h x₀ y₀`
converges to `0` as `n → ∞`. -/
theorem tendsto_exactInfected_zero_of_reproductionNumber_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) :
    Filter.Tendsto (exactInfected b c h x₀ y₀) Filter.atTop (nhds 0) := by
  have hξ_gt : 1 < stepRateRatio b c h :=
    (one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀
  have hinv_lt : 1 / stepRateRatio b c h < 1 :=
    (div_lt_one (zero_lt_one.trans hξ_gt)).2 hξ_gt
  have hupper : Filter.Tendsto (fun n ↦ y₀ * (1 / stepRateRatio b c h) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).const_mul y₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦ (exactInfected_pos hb hc hh hx₀ hy₀ n).le)
    (Filter.Eventually.of_forall (exactInfected_le_mul_inv_stepRateRatio_pow hb hc hh hx₀ hy₀))

/-- Unconditional convergence of `exactInfected b c h x₀ y₀` to `0` for all positive parameters
`b, c, h > 0` and positive initial values `x₀, y₀ > 0`. -/
theorem tendsto_exactInfected_zero {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    Filter.Tendsto (exactInfected b c h x₀ y₀) Filter.atTop (nhds 0) :=
  (le_or_gt 1 (reproductionNumber b c)).elim
    (tendsto_exactInfected_zero_of_one_le_reproductionNumber hb hc hh hx₀ hy₀)
    (tendsto_exactInfected_zero_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀)

/-- When `reproductionNumber b c < 1`, the closed-form solution triple converges to the
disease-free equilibrium `(limitingSusceptible b c h x₀ y₀, 0, (x₀ + y₀ + z₀) - limitingSusceptible
b c h x₀ y₀)`. -/
theorem tendsto_exactSolution_limitingSusceptible_of_reproductionNumber_lt_one {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) (z₀ : ℝ) :
    Filter.Tendsto
      (fun n ↦ (exactSusceptible b c h x₀ y₀ n, exactInfected b c h x₀ y₀ n,
                exactRemoved b c h x₀ y₀ z₀ n))
      Filter.atTop
      (nhds (limitingSusceptible b c h x₀ y₀, 0,
             (x₀ + y₀ + z₀) - limitingSusceptible b c h x₀ y₀)) := by
  have hx := tendsto_exactSusceptible_limitingSusceptible hb hc hh hx₀ hy₀
  have hy := tendsto_exactInfected_zero_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀ hR₀
  have hsub := (tendsto_const_nhds (x := x₀ + y₀ + z₀).sub hx).sub hy
  simp only [sub_zero] at hsub
  exact hx.prodMk_nhds (hy.prodMk_nhds
    (hsub.congr fun n ↦ (exactRemoved_eq_sub b c h x₀ y₀ z₀ n).symm))

/-- When `reproductionNumber b c < 1` and `b, c, h > 0`, `x₀, y₀ > 0`, `z₀ ≥ 0`, there exists a
disease-free equilibrium `(α, 0, (x₀ + y₀ + z₀) - α)` with `α ∈ Set.Ioc 0 (x₀ + y₀ + z₀)` to which
the closed-form solution `(exactSusceptible, exactInfected, exactRemoved)` converges as `n → ∞`. -/
theorem exists_equilibrium_tendsto_exactSolution_of_reproductionNumber_lt_one
    {b c h x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) (hR₀ : reproductionNumber b c < 1) :
    ∃ α ∈ Set.Ioc 0 (x₀ + y₀ + z₀),
      nsfdStep b c h (α, 0, (x₀ + y₀ + z₀) - α) = (α, 0, (x₀ + y₀ + z₀) - α) ∧
      Filter.Tendsto
        (fun n ↦ (exactSusceptible b c h x₀ y₀ n, exactInfected b c h x₀ y₀ n,
                  exactRemoved b c h x₀ y₀ z₀ n))
        Filter.atTop (nhds (α, 0, (x₀ + y₀ + z₀) - α)) :=
  ⟨limitingSusceptible b c h x₀ y₀, limitingSusceptible_mem_Ioc hb hc hh hx₀ hy₀ hz₀ hR₀,
    nsfdStep_equilibrium ..,
    tendsto_exactSolution_limitingSusceptible_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀ hR₀ z₀⟩

/-- Every trajectory `(x, y, z)` of `IsExplicitNSFDSIRSol b c h x y z` with `b, c, h > 0`,
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀ ≥ 0`, and `reproductionNumber b c < 1` converges to a
disease-free fixed point `(α, 0, (x₀ + y₀ + z₀) - α)` with `α ∈ Set.Ioc 0 (x₀ + y₀ + z₀)`. -/
theorem exists_equilibrium_tendsto_of_isExplicitNSFDSIRSol_of_reproductionNumber_lt_one
    {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) (hR₀ : reproductionNumber b c < 1)
    (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    ∃ α ∈ Set.Ioc 0 (x₀ + y₀ + z₀),
      nsfdStep b c h (α, 0, (x₀ + y₀ + z₀) - α) = (α, 0, (x₀ + y₀ + z₀) - α) ∧
      Filter.Tendsto (fun n ↦ (x n, y n, z n)) Filter.atTop (nhds (α, 0, (x₀ + y₀ + z₀) - α)) := by
  have heq := (isExplicitNSFDSIRSol_iff_eq_exactSolution hb hc hh hx₀ hy₀ hx0 hy0 hz0).1 hsol
  obtain ⟨α, hα_mem, hα_eq, htend⟩ :=
    exists_equilibrium_tendsto_exactSolution_of_reproductionNumber_lt_one
      hb hc hh hx₀ hy₀ hz₀ hR₀
  refine ⟨α, hα_mem, hα_eq, htend.congr fun n ↦ ?_⟩
  rcases heq n with ⟨hxn, hyn, hzn⟩; rw [hxn, hyn, hzn]

/-- Every trajectory `(x, y, z)` of `IsImplicitNSFDSIRSol b c h x y z` with `b, c, h > 0`,
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀ ≥ 0`, and `reproductionNumber b c < 1` converges to a
disease-free fixed point `(α, 0, (x₀ + y₀ + z₀) - α)` with `α ∈ Set.Ioc 0 (x₀ + y₀ + z₀)`. -/
theorem exists_equilibrium_tendsto_of_isImplicitNSFDSIRSol_of_reproductionNumber_lt_one
    {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) (hR₀ : reproductionNumber b c < 1)
    (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    ∃ α ∈ Set.Ioc 0 (x₀ + y₀ + z₀),
      nsfdStep b c h (α, 0, (x₀ + y₀ + z₀) - α) = (α, 0, (x₀ + y₀ + z₀) - α) ∧
      Filter.Tendsto (fun n ↦ (x n, y n, z n)) Filter.atTop (nhds (α, 0, (x₀ + y₀ + z₀) - α)) :=
  exists_equilibrium_tendsto_of_isExplicitNSFDSIRSol_of_reproductionNumber_lt_one
    hb hc hh hx₀ hy₀ hz₀ hR₀
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh
      (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀)).1 hsol) hx0 hy0 hz0

/-! ### 5. Lyapunov Stability and Instability of Equilibria -/

private lemma coords_abs_sub_lt_of_dist_lt {p q : ℝ × ℝ × ℝ} {δ : ℝ} (h : dist p q < δ) :
    |p.1 - q.1| < δ ∧ |p.2.1 - q.2.1| < δ ∧ |p.2.2 - q.2.2| < δ := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h
  simp only [Real.dist_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private lemma dist_lt_of_coords_abs_sub_lt {p q : ℝ × ℝ × ℝ} {ε : ℝ}
    (h1 : |p.1 - q.1| < ε) (h2 : |p.2.1 - q.2.1| < ε) (h3 : |p.2.2 - q.2.2| < ε) :
    dist p q < ε := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq]
  exact ⟨h1, h2, h3⟩

private lemma iterate_nsfdStep_eq_exactSolution {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) {p : ℝ × ℝ × ℝ}
    (hx : 0 < p.1) (hy : 0 < p.2.1) (n : ℕ) :
    (nsfdStep b c h)^[n] p =
      (exactSusceptible b c h p.1 p.2.1 n, exactInfected b c h p.1 p.2.1 n,
        exactRemoved b c h p.1 p.2.1 p.2.2 n) := by
  have h := orbit_eq_iterate_nsfdStep_of_isExplicitNSFDSIRSol
    (exactSolution_isExplicitNSFDSIRSol hb hc hh hx hy p.2.2) n
  rwa [exactSusceptible_zero, exactInfected_zero, exactRemoved_zero, eq_comm] at h

private lemma iterate_nsfdStep_invariants {b c h : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℝ × ℝ × ℝ}
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (n : ℕ) :
    0 ≤ ((nsfdStep b c h)^[n] p).1 ∧ 0 ≤ ((nsfdStep b c h)^[n] p).2.1 ∧
      p.2.2 ≤ ((nsfdStep b c h)^[n] p).2.2 ∧
      ((nsfdStep b c h)^[n] p).1 + ((nsfdStep b c h)^[n] p).2.1 +
        ((nsfdStep b c h)^[n] p).2.2 = p.1 + p.2.1 + p.2.2 := by
  induction n with
  | zero => exact ⟨hx, hy, le_rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hxn, hyn, hzn, hsum⟩
    rw [Function.iterate_succ_apply']
    set q := (nsfdStep b c h)^[n] p
    have hq1 : 0 ≤ (nsfdStep b c h q).1 := by rw [nsfdStep_fst]; positivity
    have hq2 : 0 ≤ (nsfdStep b c h q).2.1 := by rw [nsfdStep_snd_fst]; positivity
    have hq3 : p.2.2 ≤ (nsfdStep b c h q).2.2 := by
      rw [nsfdStep_snd_snd_eq_add]
      linarith [show 0 ≤ c * h * (nsfdStep b c h q).2.1 by positivity]
    exact ⟨hq1, hq2, hq3, (nsfdStep_sum_eq hb hc hh hxn hyn).trans hsum⟩

/-- Lyapunov stability of the extinction equilibrium `(0, 0, N)` on `{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}`
under iterates of `nsfdStep b c h` for all positive parameters `b, c, h > 0` and any `N : ℝ`. -/
theorem lyapunovStable_extinction_equilibrium {b c h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (N : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2.1 →
      dist p (0, 0, N) < δ → ∀ n : ℕ, dist ((nsfdStep b c h)^[n] p) (0, 0, N) < ε := by
  intro ε hε
  refine ⟨ε / 3, by positivity, fun p hpx hpy hdist n ↦ ?_⟩
  rcases coords_abs_sub_lt_of_dist_lt hdist with ⟨hdx, hdy, hdz⟩
  rw [sub_zero, abs_of_nonneg hpx] at hdx
  rw [sub_zero, abs_of_nonneg hpy] at hdy
  rcases iterate_nsfdStep_invariants hb.le hc.le hh.le hpx hpy n with ⟨hxn, hyn, hzn, hsum⟩
  rcases abs_lt.1 hdz with ⟨hdz_lo, hdz_hi⟩
  refine dist_lt_of_coords_abs_sub_lt ?_ ?_ (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [sub_zero, abs_of_nonneg hxn]; linarith
  · rw [sub_zero, abs_of_nonneg hyn]; linarith

/-- Lyapunov stability of every positive disease-free equilibrium `(α, 0, z)` (`α > 0`) on
`{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}` under iterates of `nsfdStep b c h` whenever
`reproductionNumber b c < 1`. -/
theorem lyapunovStable_diseaseFree_of_reproductionNumber_lt_one {b c h α : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hR₀ : reproductionNumber b c < 1)
    (hα : 0 < α) (z : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2.1 →
      dist p (α, 0, z) < δ → ∀ n : ℕ, dist ((nsfdStep b c h)^[n] p) (α, 0, z) < ε := by
  intro ε hε
  have hξ_gt : 1 < stepRateRatio b c h :=
    (one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀
  have h1r : 0 < 1 - (stepRateRatio b c h)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hξ_gt)
  set C := b * h / (1 - (stepRateRatio b c h)⁻¹)
  have hC : 0 < C := div_pos (mul_pos hb hh) h1r
  refine ⟨min α (ε / (C + 2)), lt_min hα (by positivity), fun p hpx hpy hdist n ↦ ?_⟩
  have hδ_α : min α (ε / (C + 2)) ≤ α := min_le_left _ _
  have hδ_ε : min α (ε / (C + 2)) ≤ ε / (C + 2) := min_le_right _ _
  have hC2 : (C + 2) * (ε / (C + 2)) = ε := mul_div_cancel₀ ε (by positivity)
  rcases coords_abs_sub_lt_of_dist_lt hdist with ⟨hdx, hdy, hdz⟩
  rw [sub_zero, abs_of_nonneg hpy] at hdy
  rcases eq_or_lt_of_le hpx with hx0 | hxpos
  · rw [← hx0, zero_sub, abs_neg, abs_of_pos hα] at hdx; linarith
  · rcases eq_or_lt_of_le hpy with hy0 | hypos
    · have hp_eq : p = (p.1, 0, p.2.2) := by rcases p with ⟨_, _, _⟩; simp only at hy0; rw [← hy0]
      have hiter : (nsfdStep b c h)^[n] p = p := by
        rw [hp_eq]; exact Function.iterate_fixed (nsfdStep_equilibrium b c h p.1 p.2.2) n
      rw [hiter]
      exact hdist.trans_le (hδ_ε.trans (by nlinarith))
    · rw [iterate_nsfdStep_eq_exactSolution hb hc hh hxpos hypos n]
      set xn := exactSusceptible b c h p.1 p.2.1 n
      set yn := exactInfected b c h p.1 p.2.1 n
      set zn := exactRemoved b c h p.1 p.2.1 p.2.2 n
      have hxn_le : xn ≤ p.1 := by
        simpa using (strictAnti_exactSusceptible hb hc hh hxpos hypos).antitone (Nat.zero_le n)
      have hxn_ge : p.1 - C * p.2.1 ≤ xn := by
        set w := b * h / (susceptibleRatio p.1 p.2.1 * (1 - (stepRateRatio b c h)⁻¹))
        have hw_mul : p.1 * w = C * p.2.1 := by
          simp only [w, C, susceptibleRatio_def]; field_simp [hxpos.ne', hypos.ne', h1r.ne']
        have hexp_ge : p.1 - C * p.2.1 ≤ p.1 * Real.exp (-w) :=
          (show p.1 - C * p.2.1 = p.1 * (1 - w) by linarith [hw_mul]).trans_le
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-w)]) hxpos.le)
        exact hexp_ge.trans
          (exp_bound_le_exactSusceptible_of_reproductionNumber_lt_one hb hc hh hxpos hypos hR₀ n)
      have hyn_pos : 0 < yn := exactInfected_pos hb hc hh hxpos hypos n
      have hyn_le : yn ≤ p.2.1 := by
        have hpow : (1 / stepRateRatio b c h) ^ n ≤ 1 :=
          pow_le_one₀ (by positivity) ((div_le_one (zero_lt_one.trans hξ_gt)).2 hξ_gt.le)
        exact (exactInfected_le_mul_inv_stepRateRatio_pow hb hc hh hxpos hypos n).trans
          (mul_le_of_le_one_right hypos.le hpow)
      have hzn_eq : zn = (p.1 + p.2.1 + p.2.2) - xn - yn :=
        exactRemoved_eq_sub b c h p.1 p.2.1 p.2.2 n
      rcases abs_lt.1 hdx with ⟨hdx_lo, hdx_hi⟩
      rcases abs_lt.1 hdz with ⟨hdz_lo, hdz_hi⟩
      refine dist_lt_of_coords_abs_sub_lt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) ?_
        (abs_lt.2 ⟨by nlinarith [hzn_eq], by nlinarith [hzn_eq]⟩)
      rw [sub_zero, abs_of_pos hyn_pos]; nlinarith

/-- Lyapunov instability of every positive disease-free equilibrium `(α, 0, z)` (`α > 0`) when
`1 ≤ reproductionNumber b c`: arbitrarily small positive infected perturbations conserving total
population `α + z` eventually move at distance at least `α / 2` from `(α, 0, z)`. -/
theorem not_lyapunovStable_diseaseFree_of_one_le_reproductionNumber {b c h α : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hR₀ : 1 ≤ reproductionNumber b c)
    (hα : 0 < α) (z : ℝ) :
    ∃ ε > 0, ∀ δ > 0, ∃ p : ℝ × ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1 + p.2.1 + p.2.2 = α + z ∧
      dist p (α, 0, z) < δ ∧ ∃ n : ℕ, ε ≤ dist ((nsfdStep b c h)^[n] p) (α, 0, z) := by
  refine ⟨α / 2, by positivity, fun δ hδ ↦ ?_⟩
  set η := min (α / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_α : η ≤ α / 2 := min_le_left _ _
  have hη_δ : η ≤ δ / 2 := min_le_right _ _
  set p : ℝ × ℝ × ℝ := (α - η, η, z)
  have hp1 : 0 < p.1 := by change 0 < α - η; linarith
  have hp2 : 0 < p.2.1 := hη_pos
  have hpsum : p.1 + p.2.1 + p.2.2 = α + z := by change (α - η) + η + z = α + z; ring
  have hpdist : dist p (α, 0, z) < δ := by
    refine dist_lt_of_coords_abs_sub_lt ?_ ?_ (by change |z - z| < δ; simp [hδ])
    · change |(α - η) - α| < δ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]; linarith
    · change |η - 0| < δ; rw [sub_zero, abs_of_pos hη_pos]; linarith
  rcases ((tendsto_exactSusceptible_zero_of_one_le_reproductionNumber
    hb hc hh hp1 hp2 hR₀).eventually (gt_mem_nhds (half_pos hα))).exists with ⟨n, hn⟩
  refine ⟨p, hp1, hp2, hpsum, hpdist, n, ?_⟩
  have hfst : ((nsfdStep b c h)^[n] p).1 = exactSusceptible b c h p.1 p.2.1 n :=
    congrArg Prod.fst (iterate_nsfdStep_eq_exactSolution hb hc hh hp1 hp2 n)
  have hle_dist : |((nsfdStep b c h)^[n] p).1 - α| ≤ dist ((nsfdStep b c h)^[n] p) (α, 0, z) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hge_half : α / 2 ≤ |((nsfdStep b c h)^[n] p).1 - α| := by
    rw [hfst]
    exact (show α / 2 ≤ α - exactSusceptible b c h p.1 p.2.1 n by linarith).trans
      (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  exact hge_half.trans hle_dist

end Papers.arxiv_2409_09157.DiscreteSIR
