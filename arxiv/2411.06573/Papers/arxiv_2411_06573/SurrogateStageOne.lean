module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_06573.EnergyDissipation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surrogate Adaptive Multiplier and Stage I Trajectory Bounds for SG-SAV

Formalization of the surrogate adaptive learning-rate factor `ρ_{t-1}`, the pathwise Stage I
telescoping bounds for `C` and `E`, the single-step surrogate discrepancy decomposition, and the
independence-based unbiasedness decoupling identity (`\eqref{eq:A}`) from Zhang, Moya, and Lin
(`arXiv:2411.06573v1`, Section 4 and Appendix A.2).

## Main declarations

* `Papers.«arxiv-2411.06573».sgSavSurrogateRho`: surrogate adaptive learning-rate multiplier
  `ρ_{t-1}` (`1` at `t = 0`, and `r_{t+1} / √(f_t(x_t) + c)` at `t + 1`).
* `Papers.«arxiv-2411.06573».sgSav_sum_r_mul_grad_norm_sq_le`,
  `Papers.«arxiv-2411.06573».sgSav_sum_rho_sq_mul_grad_norm_sq_le`,
  `Papers.«arxiv-2411.06573».sgSav_sum_r_sq_mul_grad_norm_sq_le`:
  pathwise Stage I telescoping bounds on `C`, `E`, and weighted squared stochastic gradients.
* `Papers.«arxiv-2411.06573».sgSav_surrogate_error_step_le`,
  `Papers.«arxiv-2411.06573».sgSav_surrogate_error_step_le_of_bounded_stochGrad`:
  pathwise single-step surrogate discrepancy bounds.
* `Papers.«arxiv-2411.06573».sgSav_expected_surrogate_inner_eq`:
  unbiasedness identity `\eqref{eq:A}` decoupling `ρ_{t-1}` from `G_t`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2411.06573v1`):

* `\eqref{eq:A}`, `\eqref{eq:descent-lemma-2}` (lines 491–498): `sgSavSurrogateRho`,
  `sgSav_expected_surrogate_inner_eq`.
* Stage I bounds on `C`, `D`, `E` (lines 500–537): `sgSav_sum_r_mul_grad_norm_sq_le`,
  `sgSav_sum_rho_sq_mul_grad_norm_sq_le`, `sgSav_sum_r_sq_mul_grad_norm_sq_le`,
  `sgSav_surrogate_error_step_le`, `sgSav_surrogate_error_step_le_of_bounded_stochGrad`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06573

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Surrogate adaptive multiplier and pathwise Stage I bounds -/

section PathwiseStageI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Surrogate adaptive learning-rate factor `ρ_{t-1}` used to decouple the step size in
`\eqref{eq:A}`: `1` at `t = 0`, and `r_{t+1} / √(f_t(x_t) + c)` at `t + 1`. -/
noncomputable def sgSavSurrogateRho (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      sgSavTrajR η c x₀ fSample gSample (t + 1) /
        Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c)

@[simp]
theorem sgSavSurrogateRho_zero (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) :
    sgSavSurrogateRho η c x₀ fSample gSample 0 = 1 :=
  rfl

@[simp]
theorem sgSavSurrogateRho_succ (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (t : ℕ) :
    sgSavSurrogateRho η c x₀ fSample gSample (t + 1) =
      sgSavTrajR η c x₀ fSample gSample (t + 1) /
        Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) :=
  rfl

/-- Nonnegativity of `sgSavSurrogateRho` along `sgSavTraj`. -/
theorem sgSavSurrogateRho_nonneg {η c : ℝ} (hη : 0 ≤ η) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (hf : ∀ t x, 0 ≤ fSample t x + c) (t : ℕ) :
    0 ≤ sgSavSurrogateRho η c x₀ fSample gSample t := by
  cases t with
  | zero => exact zero_le_one
  | succ t =>
      exact div_nonneg (sgSavTrajR_nonneg hη x₀ fSample gSample hf (t + 1)) (Real.sqrt_nonneg _)

/-- Uniform upper bound `sgSavSurrogateRho ... t ≤ √B / √a` when `0 < a ≤ fSample t x + c ≤ B`. -/
theorem sgSavSurrogateRho_le {η c a B : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (hfB : ∀ t x, fSample t x + c ≤ B) (t : ℕ) :
    sgSavSurrogateRho η c x₀ fSample gSample t ≤ Real.sqrt B / Real.sqrt a := by
  have hfpos : ∀ s x, 0 < fSample s x + c := fun s x ↦ ha.trans_le (hfa s x)
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  cases t with
  | zero =>
      rw [sgSavSurrogateRho_zero, one_le_div hsqa]
      exact Real.sqrt_le_sqrt ((hfa 0 x₀).trans (hfB 0 x₀))
  | succ t =>
      rw [sgSavSurrogateRho_succ]
      have hrle : sgSavTrajR η c x₀ fSample gSample (t + 1) ≤ Real.sqrt B :=
        (sgSavTrajR_le_of_le hη x₀ fSample gSample (fun s x ↦ (hfpos s x).le)
          (Nat.zero_le (t + 1))).trans (Real.sqrt_le_sqrt (hfB 0 x₀))
      have hden : Real.sqrt a ≤ Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) :=
        Real.sqrt_le_sqrt (hfa t _)
      exact div_le_div₀ (Real.sqrt_nonneg B) hrle hsqa hden

/-- Lower bound `r_t / √B ≤ sgSavSurrogateRho ... t` used in
`\eqref{eq:SG-SAV-recursive-bound-2}`. -/
theorem sgSavTrajR_div_sqrt_le_surrogateRho {η c a B : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (hfB : ∀ t x, fSample t x + c ≤ B) (t : ℕ) :
    sgSavTrajR η c x₀ fSample gSample t / Real.sqrt B ≤
      sgSavSurrogateRho η c x₀ fSample gSample t := by
  have hfpos : ∀ s x, 0 < fSample s x + c := fun s x ↦ ha.trans_le (hfa s x)
  have hBpos : 0 < B := ha.trans_le ((hfa 0 x₀).trans (hfB 0 x₀))
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  cases t with
  | zero =>
      rw [sgSavSurrogateRho_zero, sgSavTrajR_zero, div_le_one hsqB]
      exact Real.sqrt_le_sqrt (hfB 0 x₀)
  | succ t =>
      rw [sgSavSurrogateRho_succ]
      exact div_le_div_of_nonneg_left
        (sgSavTrajR_nonneg hη x₀ fSample gSample (fun s x ↦ (hfpos s x).le) (t + 1))
        (Real.sqrt_pos.2 (hfpos t _)) (Real.sqrt_le_sqrt (hfB t _))

/-- Parameter update written in terms of `sgSavSurrogateRho η c x₀ fSample gSample (t + 1)`. -/
theorem sgSavTrajX_succ_eq_sub_surrogateRho (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) (t : ℕ) :
    sgSavTrajX η c x₀ fSample gSample (t + 1) =
      sgSavTrajX η c x₀ fSample gSample t -
        (η * sgSavSurrogateRho η c x₀ fSample gSample (t + 1)) •
          gSample t (sgSavTrajX η c x₀ fSample gSample t) := by
  rw [sgSavTrajX_succ, sgSavNextX_def, sgSavSurrogateRho_succ, sgSavTrajR_succ, mul_div_assoc]

/-- **Pathwise Stage I bound on `C`** (line 526):
`∑ t ∈ Finset.range T, r_{t+1} * ‖g_t(x_t)‖ ^ 2 ≤ (2 * B / η) * r_0`. -/
theorem sgSav_sum_r_mul_grad_norm_sq_le {η c B : ℝ} (hη : 0 < η) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfpos : ∀ t x, 0 < fSample t x + c) (hfB : ∀ t x, fSample t x + c ≤ B) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      (2 * B / η) * sgSavTrajR η c x₀ fSample gSample 0 := by
  have hBpos : 0 < B := (hfpos 0 x₀).trans_le (hfB 0 x₀)
  have hstep : ∀ t : ℕ,
      (η / (2 * B)) * (sgSavTrajR η c x₀ fSample gSample (t + 1) *
        ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1) := by
    intro t
    have hft := hfpos t (sgSavTrajX η c x₀ fSample gSample t)
    have hsq_eq : Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) ^ 2 =
        fSample t (sgSavTrajX η c x₀ fSample gSample t) + c :=
      Real.sq_sqrt hft.le
    have hsqrt_ne : Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) ≠ 0 :=
      (Real.sqrt_pos.2 hft).ne'
    have hdiff := sub_sgSavNextR_eq hη.le hft
      (r := sgSavTrajR η c x₀ fSample gSample t)
      (gSample t (sgSavTrajX η c x₀ fSample gSample t))
    rw [← sgSavTrajR_succ] at hdiff
    have hrw : η * (sgSavTrajR η c x₀ fSample gSample (t + 1) /
          Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c)) /
          (2 * Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c)) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 =
        (η / (2 * (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c))) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by
      field_simp [hsqrt_ne, hft.ne']
      rw [hsq_eq]
    rw [hdiff, hrw]
    have hrnonneg : 0 ≤ sgSavTrajR η c x₀ fSample gSample (t + 1) *
        ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 :=
      mul_nonneg (sgSavTrajR_nonneg hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) (t + 1))
        (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hη.le (by positivity)
        (mul_le_mul_of_nonneg_left (hfB t _) zero_le_two))
      hrnonneg
  have hsum : (η / (2 * B)) * (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      sgSavTrajR η c x₀ fSample gSample 0 - sgSavTrajR η c x₀ fSample gSample T := by
    rw [Finset.mul_sum]
    have htele : (∑ t ∈ Finset.range T,
        (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1))) =
        sgSavTrajR η c x₀ fSample gSample 0 - sgSavTrajR η c x₀ fSample gSample T := by
      induction T with
      | zero => simp
      | succ T ih => rw [Finset.sum_range_succ, ih]; ring
    exact (Finset.sum_le_sum fun t _ ↦ hstep t).trans htele.le
  have hrT : 0 ≤ sgSavTrajR η c x₀ fSample gSample T :=
    sgSavTrajR_nonneg hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) T
  have hle : (η / (2 * B)) * (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      sgSavTrajR η c x₀ fSample gSample 0 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * B / η)
  have hcancel : (2 * B / η) * ((η / (2 * B)) * (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2)) =
      ∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 := by
    field_simp [hη.ne', hBpos.ne']
  linarith

/-- **Pathwise Stage I bound on `E`** (line 532):
`∑ t ∈ Finset.range T, ρ_{t+1} ^ 2 * ‖g_t(x_t)‖ ^ 2 ≤ (2 * B / (a * η)) * r_0 ^ 2`. -/
theorem sgSav_sum_rho_sq_mul_grad_norm_sq_le {η c a B : ℝ} (hη : 0 < η) (ha : 0 < a) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (hfB : ∀ t x, fSample t x + c ≤ B) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      (2 * B / (a * η)) * sgSavTrajR η c x₀ fSample gSample 0 ^ 2 := by
  have hfpos : ∀ s x, 0 < fSample s x + c := fun s x ↦ ha.trans_le (hfa s x)
  have hr0 : 0 ≤ sgSavTrajR η c x₀ fSample gSample 0 :=
    sgSavTrajR_nonneg hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) 0
  have hterm : ∀ t : ℕ,
      sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
        ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 ≤
      (sgSavTrajR η c x₀ fSample gSample 0 / a) *
        (sgSavTrajR η c x₀ fSample gSample (t + 1) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by
    intro t
    have hft := hfpos t (sgSavTrajX η c x₀ fSample gSample t)
    have hsq_eq : Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) ^ 2 =
        fSample t (sgSavTrajX η c x₀ fSample gSample t) + c :=
      Real.sq_sqrt hft.le
    rw [sgSavSurrogateRho_succ, div_pow, hsq_eq]
    have hrle : sgSavTrajR η c x₀ fSample gSample (t + 1) ≤
        sgSavTrajR η c x₀ fSample gSample 0 :=
      sgSavTrajR_le_of_le hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) (Nat.zero_le _)
    have hrnonneg : 0 ≤ sgSavTrajR η c x₀ fSample gSample (t + 1) :=
      sgSavTrajR_nonneg hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) (t + 1)
    have hdiv : sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 /
          (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) ≤
        (sgSavTrajR η c x₀ fSample gSample 0 / a) *
          sgSavTrajR η c x₀ fSample gSample (t + 1) := by
      rw [sq, mul_div_assoc, mul_comm (sgSavTrajR η c x₀ fSample gSample (t + 1))]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ hr0 hrle ha (hfa t _)) hrnonneg
    calc sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 /
          (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2
      _ ≤ (sgSavTrajR η c x₀ fSample gSample 0 / a *
            sgSavTrajR η c x₀ fSample gSample (t + 1)) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      _ = (sgSavTrajR η c x₀ fSample gSample 0 / a) *
            (sgSavTrajR η c x₀ fSample gSample (t + 1) *
              ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by ring
  calc (∑ t ∈ Finset.range T,
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2)
    _ ≤ ∑ t ∈ Finset.range T,
          (sgSavTrajR η c x₀ fSample gSample 0 / a) *
            (sgSavTrajR η c x₀ fSample gSample (t + 1) *
              ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (sgSavTrajR η c x₀ fSample gSample 0 / a) *
          (∑ t ∈ Finset.range T,
            sgSavTrajR η c x₀ fSample gSample (t + 1) *
              ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (sgSavTrajR η c x₀ fSample gSample 0 / a) *
          ((2 * B / η) * sgSavTrajR η c x₀ fSample gSample 0) :=
        mul_le_mul_of_nonneg_left
          (sgSav_sum_r_mul_grad_norm_sq_le hη x₀ fSample gSample hfpos hfB T)
          (div_nonneg hr0 ha.le)
    _ = (2 * B / (a * η)) * sgSavTrajR η c x₀ fSample gSample 0 ^ 2 := by ring

/-- **Pathwise Stage I bound on `∑ r_{t+1}^2 ‖g_t(x_t)‖^2`** (repaired line 535):
`∑ t ∈ Finset.range T, r_{t+1} ^ 2 * ‖g_t(x_t)‖ ^ 2 ≤ (2 * B ^ 2 / (a * η)) * r_0 ^ 2`. -/
theorem sgSav_sum_r_sq_mul_grad_norm_sq_le {η c a B : ℝ} (hη : 0 < η) (ha : 0 < a) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (hfB : ∀ t x, fSample t x + c ≤ B) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) ≤
      (2 * B ^ 2 / (a * η)) * sgSavTrajR η c x₀ fSample gSample 0 ^ 2 := by
  have hfpos : ∀ s x, 0 < fSample s x + c := fun s x ↦ ha.trans_le (hfa s x)
  have hBnonneg : 0 ≤ B := (hfpos 0 x₀).le.trans (hfB 0 x₀)
  have hterm : ∀ t : ℕ,
      sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 *
        ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2 ≤
      B * (sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
        ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by
    intro t
    have hft := hfpos t (sgSavTrajX η c x₀ fSample gSample t)
    have hsq_eq : Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) ^ 2 =
        fSample t (sgSavTrajX η c x₀ fSample gSample t) + c :=
      Real.sq_sqrt hft.le
    rw [sgSavSurrogateRho_succ, div_pow, hsq_eq]
    have hmul_eq : B * (sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 /
          (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) =
        (B / (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c)) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by ring
    rw [hmul_eq]
    have hone : 1 ≤ B / (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c) :=
      (one_le_div hft).2 (hfB t _)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hone (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (∑ t ∈ Finset.range T,
        sgSavTrajR η c x₀ fSample gSample (t + 1) ^ 2 *
          ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2)
    _ ≤ ∑ t ∈ Finset.range T,
          B * (sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = B * (∑ t ∈ Finset.range T,
          sgSavSurrogateRho η c x₀ fSample gSample (t + 1) ^ 2 *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ B * ((2 * B / (a * η)) * sgSavTrajR η c x₀ fSample gSample 0 ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sgSav_sum_rho_sq_mul_grad_norm_sq_le hη ha x₀ fSample gSample hfa hfB T) hBnonneg
    _ = (2 * B ^ 2 / (a * η)) * sgSavTrajR η c x₀ fSample gSample 0 ^ 2 := by ring

end PathwiseStageI

section PathwiseSurrogateError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def prevFSqrtWithEta (η c : ℝ) (x₀ : E) (fSample : ℕ → E → ℝ)
    (gSample : ℕ → E → E) : ℕ → ℝ
  | 0 => Real.sqrt (fSample 0 x₀ + c)
  | t + 1 => Real.sqrt (fSample t (sgSavTrajX η c x₀ fSample gSample t) + c)

private theorem surrogateRho_eq_div_prevFSqrtWithEta {η c : ℝ} (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (hfpos : ∀ t x, 0 < fSample t x + c) (t : ℕ) :
    sgSavSurrogateRho η c x₀ fSample gSample t =
      sgSavTrajR η c x₀ fSample gSample t / prevFSqrtWithEta η c x₀ fSample gSample t := by
  cases t with
  | zero =>
      simp only [sgSavSurrogateRho_zero, sgSavTrajR_zero, prevFSqrtWithEta]
      exact (div_self (Real.sqrt_pos.2 (hfpos 0 x₀)).ne').symm
  | succ t => simp only [sgSavSurrogateRho_succ, prevFSqrtWithEta]

private theorem surrogate_error_step_common {η c a : ℝ} (hη : 0 < η) (ha : 0 < a) (x₀ : E)
    (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E) (gradF : E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (t : ℕ) {M : ℝ}
    (hinner : ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
      gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫ ≤ M) (hM : 0 ≤ M) :
    η * (sgSavSurrogateRho η c x₀ fSample gSample t -
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1)) *
        ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
          gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫ ≤
      (η * M / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            |⟪gradF (sgSavTrajX η c x₀ fSample gSample t) -
              gSample t (sgSavTrajX η c x₀ fSample gSample t),
              gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫|) := by
  have hfpos : ∀ s x, 0 < fSample s x + c := fun s x ↦ ha.trans_le (hfa s x)
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  set xt := sgSavTrajX η c x₀ fSample gSample t
  set rt := sgSavTrajR η c x₀ fSample gSample t
  set rt1 := sgSavTrajR η c x₀ fSample gSample (t + 1)
  set Gt := gSample t xt
  set Fprev := prevFSqrtWithEta η c x₀ fSample gSample t
  set Ft := Real.sqrt (fSample t xt + c)
  have hFprev_ge : Real.sqrt a ≤ Fprev := by
    cases t with
    | zero => exact Real.sqrt_le_sqrt (hfa 0 x₀)
    | succ s => exact Real.sqrt_le_sqrt (hfa s _)
  have hFt_ge : Real.sqrt a ≤ Ft := Real.sqrt_le_sqrt (hfa t xt)
  have hFprev_pos : 0 < Fprev := hsqa.trans_le hFprev_ge
  have hFt_pos : 0 < Ft := hsqa.trans_le hFt_ge
  have hrt_sub : 0 ≤ rt - rt1 :=
    sub_nonneg.2 (sgSavTrajR_succ_le hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) t)
  have hrt1 : 0 ≤ rt1 :=
    sgSavTrajR_nonneg hη.le x₀ fSample gSample (fun s x ↦ (hfpos s x).le) (t + 1)
  have hrho_diff :
      sgSavSurrogateRho η c x₀ fSample gSample t -
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1) =
      (rt - rt1) / Fprev + (1 / Fprev - 1 / Ft) * rt1 := by
    rw [surrogateRho_eq_div_prevFSqrtWithEta x₀ fSample gSample hfpos t, sgSavSurrogateRho_succ]
    change rt / Fprev - rt1 / Ft = (rt - rt1) / Fprev + (1 / Fprev - 1 / Ft) * rt1
    ring
  have hinner_split : ⟪gradF xt, Gt⟫ = ‖Gt‖ ^ 2 + ⟪gradF xt - Gt, Gt⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have hdecomp :
      η * (sgSavSurrogateRho η c x₀ fSample gSample t -
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1)) * ⟪gradF xt, Gt⟫ =
      (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫ +
        η * (1 / Fprev - 1 / Ft) * rt1 * ‖Gt‖ ^ 2 +
        η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt - Gt, Gt⟫ := by
    rw [hrho_diff]
    calc η * ((rt - rt1) / Fprev + (1 / Fprev - 1 / Ft) * rt1) * ⟪gradF xt, Gt⟫
      _ = (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫ +
            η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt, Gt⟫ := by ring
      _ = (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫ +
            η * (1 / Fprev - 1 / Ft) * rt1 * (‖Gt‖ ^ 2 + ⟪gradF xt - Gt, Gt⟫) := by
          rw [hinner_split]
      _ = (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫ +
            η * (1 / Fprev - 1 / Ft) * rt1 * ‖Gt‖ ^ 2 +
            η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt - Gt, Gt⟫ := by ring
  have hinv_diff : |1 / Fprev - 1 / Ft| ≤ 2 / Real.sqrt a := by
    calc |1 / Fprev - 1 / Ft| ≤ |1 / Fprev| + |1 / Ft| := abs_sub _ _
      _ = 1 / Fprev + 1 / Ft := by
          rw [abs_of_pos (one_div_pos.2 hFprev_pos), abs_of_pos (one_div_pos.2 hFt_pos)]
      _ ≤ 1 / Real.sqrt a + 1 / Real.sqrt a :=
          add_le_add (one_div_le_one_div_of_le hsqa hFprev_ge)
            (one_div_le_one_div_of_le hsqa hFt_ge)
      _ = 2 / Real.sqrt a := by ring
  have ht1 : (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫ ≤
      (η * M / Real.sqrt a) * (rt - rt1) := by
    have hdiv : η / Fprev ≤ η / Real.sqrt a :=
      div_le_div_of_nonneg_left hη.le hsqa hFprev_ge
    calc (η / Fprev) * (rt - rt1) * ⟪gradF xt, Gt⟫
      _ ≤ (η / Fprev) * (rt - rt1) * M :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg (div_nonneg hη.le hFprev_pos.le) hrt_sub)
      _ ≤ (η / Real.sqrt a) * (rt - rt1) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hrt_sub) hM
      _ = (η * M / Real.sqrt a) * (rt - rt1) := by ring
  have ht2 : η * (1 / Fprev - 1 / Ft) * rt1 * ‖Gt‖ ^ 2 ≤
      (2 * η / Real.sqrt a) * (rt1 * ‖Gt‖ ^ 2) := by
    calc η * (1 / Fprev - 1 / Ft) * rt1 * ‖Gt‖ ^ 2
      _ ≤ η * |1 / Fprev - 1 / Ft| * rt1 * ‖Gt‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_abs_self _) hη.le) hrt1) (sq_nonneg _)
      _ ≤ η * (2 / Real.sqrt a) * rt1 * ‖Gt‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_diff hη.le) hrt1) (sq_nonneg _)
      _ = (2 * η / Real.sqrt a) * (rt1 * ‖Gt‖ ^ 2) := by ring
  have ht3 : η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt - Gt, Gt⟫ ≤
      (2 * η / Real.sqrt a) * (rt1 * |⟪gradF xt - Gt, Gt⟫|) := by
    have hle_abs := le_abs_self (η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt - Gt, Gt⟫)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη.le, abs_of_nonneg hrt1] at hle_abs
    calc η * (1 / Fprev - 1 / Ft) * rt1 * ⟪gradF xt - Gt, Gt⟫
      _ ≤ η * |1 / Fprev - 1 / Ft| * rt1 * |⟪gradF xt - Gt, Gt⟫| := hle_abs
      _ ≤ η * (2 / Real.sqrt a) * rt1 * |⟪gradF xt - Gt, Gt⟫| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_diff hη.le) hrt1) (abs_nonneg _)
      _ = (2 * η / Real.sqrt a) * (rt1 * |⟪gradF xt - Gt, Gt⟫|) := by ring
  linarith

/-- Pathwise single-step surrogate discrepancy decomposition (line 503 of `arXiv:2411.06573v1`)
under bounded stochastic gradients `‖g_t(x_t)‖ ≤ γ`. -/
theorem sgSav_surrogate_error_step_le_of_bounded_stochGrad {η c a γ : ℝ} (hη : 0 < η)
    (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E)
    (gradF : E → E) (hfa : ∀ t x, a ≤ fSample t x + c)
    (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) (hg : ∀ t x, ‖gSample t x‖ ≤ γ) (t : ℕ) :
    η * (sgSavSurrogateRho η c x₀ fSample gSample t -
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1)) *
        ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
          gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫ ≤
      (η * γ ^ 2 / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            |⟪gradF (sgSavTrajX η c x₀ fSample gSample t) -
              gSample t (sgSavTrajX η c x₀ fSample gSample t),
              gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫|) := by
  have hgrad_norm : ‖gradF (sgSavTrajX η c x₀ fSample gSample t)‖ ≤ γ := by
    have hsq := hgrad (sgSavTrajX η c x₀ fSample gSample t)
    nlinarith [norm_nonneg (gradF (sgSavTrajX η c x₀ fSample gSample t))]
  have hcs : ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
      gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫ ≤ γ ^ 2 := by
    calc ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
        gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫
      _ ≤ ‖gradF (sgSavTrajX η c x₀ fSample gSample t)‖ *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ := real_inner_le_norm _ _
      _ ≤ γ * γ := mul_le_mul hgrad_norm (hg t (sgSavTrajX η c x₀ fSample gSample t))
            (norm_nonneg _) hγ
      _ = γ ^ 2 := (sq γ).symm
  exact surrogate_error_step_common hη ha x₀ fSample gSample gradF hfa t hcs (sq_nonneg γ)

/-- Pathwise single-step surrogate discrepancy decomposition (repaired line 503) assuming only
`‖gradF x‖ ^ 2 ≤ γ ^ 2`, which contributes the variance cross-term
`(η * γ / √a) * (r_t - r_{t+1}) * ‖G_t - ∇f(x_t)‖`. -/
theorem sgSav_surrogate_error_step_le {η c a γ : ℝ} (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ)
    (x₀ : E) (fSample : ℕ → E → ℝ) (gSample : ℕ → E → E) (gradF : E → E)
    (hfa : ∀ t x, a ≤ fSample t x + c) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) (t : ℕ) :
    η * (sgSavSurrogateRho η c x₀ fSample gSample t -
        sgSavSurrogateRho η c x₀ fSample gSample (t + 1)) *
        ⟪gradF (sgSavTrajX η c x₀ fSample gSample t),
          gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫ ≤
      (η * γ ^ 2 / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) +
        (η * γ / Real.sqrt a) *
          ((sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t) -
              gradF (sgSavTrajX η c x₀ fSample gSample t)‖) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            ‖gSample t (sgSavTrajX η c x₀ fSample gSample t)‖ ^ 2) +
        (2 * η / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample (t + 1) *
            |⟪gradF (sgSavTrajX η c x₀ fSample gSample t) -
              gSample t (sgSavTrajX η c x₀ fSample gSample t),
              gSample t (sgSavTrajX η c x₀ fSample gSample t)⟫|) := by
  set xt := sgSavTrajX η c x₀ fSample gSample t
  set Gt := gSample t xt
  have hgrad_norm : ‖gradF xt‖ ≤ γ := by
    have hsq := hgrad xt; nlinarith [norm_nonneg (gradF xt)]
  have hGt_norm : ‖Gt‖ ≤ γ + ‖Gt - gradF xt‖ := by
    calc ‖Gt‖ = ‖gradF xt + (Gt - gradF xt)‖ := by rw [add_sub_cancel]
      _ ≤ ‖gradF xt‖ + ‖Gt - gradF xt‖ := norm_add_le _ _
      _ ≤ γ + ‖Gt - gradF xt‖ := add_le_add_left hgrad_norm _
  have hcs : ⟪gradF xt, Gt⟫ ≤ γ ^ 2 + γ * ‖Gt - gradF xt‖ := by
    calc ⟪gradF xt, Gt⟫ ≤ ‖gradF xt‖ * ‖Gt‖ := real_inner_le_norm _ _
      _ ≤ γ * (γ + ‖Gt - gradF xt‖) := mul_le_mul hgrad_norm hGt_norm (norm_nonneg _) hγ
      _ = γ ^ 2 + γ * ‖Gt - gradF xt‖ := by ring
  have h := surrogate_error_step_common hη ha x₀ fSample gSample gradF hfa t hcs (by positivity)
  have hsplit : (η * (γ ^ 2 + γ * ‖Gt - gradF xt‖) / Real.sqrt a) *
      (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) =
      (η * γ ^ 2 / Real.sqrt a) *
          (sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) +
        (η * γ / Real.sqrt a) *
          ((sgSavTrajR η c x₀ fSample gSample t - sgSavTrajR η c x₀ fSample gSample (t + 1)) *
            ‖Gt - gradF xt‖) := by ring
  linarith

end PathwiseSurrogateError

/-! ### Stochastic unbiasedness (`\eqref{eq:A}`) via `iIndepFun` -/

section StochasticUnbiasedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private theorem measurable_sgSavNextR (η c : ℝ) :
    Measurable (fun q : ℝ × ℝ × E ↦ sgSavNextR η c q.1 q.2.1 q.2.2) := by
  simp only [sgSavNextR_def]
  fun_prop

omit [CompleteSpace E] in
private theorem measurable_sgSavNextX (η c : ℝ) :
    Measurable (fun q : E × ℝ × ℝ × E ↦ sgSavNextX η c q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  simp only [sgSavNextX_def, sgSavNextR_def]
  fun_prop

omit [CompleteSpace E] [MeasurableSpace Ω] in
private theorem exists_measurable_traj_of_hist_le (η c : ℝ) (x₀ : E) (fEval : E → Ξ → ℝ)
    (gEval : E → Ξ → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (t : ℕ) :
    ∃ ψ : (Finset.range (t + 1) → Ξ) → E × ℝ,
      Measurable ψ ∧
      ∀ (ξ : ℕ → Ω → Ξ) (ω : Ω),
        sgSavTraj η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t =
          ψ (fun i : Finset.range (t + 1) ↦ ξ i.1 ω) := by
  induction t with
  | zero =>
      let i0 : Finset.range 1 := ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ 0)⟩
      refine ⟨fun z ↦ (x₀, Real.sqrt (fEval x₀ (z i0) + c)), ?_, ?_⟩
      · have h1 : Measurable (fun z : Finset.range 1 → Ξ ↦ fEval x₀ (z i0) + c) :=
          (hfEval.comp (measurable_const.prodMk (measurable_pi_apply i0))).add measurable_const
        exact measurable_const.prodMk h1.sqrt
      · intro ξ ω
        rfl
  | succ t ih =>
      rcases ih with ⟨ψ, hψ_meas, hψ_eq⟩
      let restrict : (Finset.range (t + 2) → Ξ) → (Finset.range (t + 1) → Ξ) :=
        fun z i ↦ z ⟨i.1, Finset.mem_range.2
          (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩
      let it : Finset.range (t + 2) :=
        ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_lt (Nat.lt_succ_self t))⟩
      have hrestrict_meas : Measurable restrict :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
      have hprev_meas : Measurable (fun z : Finset.range (t + 2) → Ξ ↦ ψ (restrict z)) :=
        hψ_meas.comp hrestrict_meas
      have hzt_meas : Measurable (fun z : Finset.range (t + 2) → Ξ ↦ z it) :=
        measurable_pi_apply it
      have hf_meas : Measurable (fun z : Finset.range (t + 2) → Ξ ↦
          fEval (ψ (restrict z)).1 (z it)) :=
        hfEval.comp (hprev_meas.fst.prodMk hzt_meas)
      have hg_meas : Measurable (fun z : Finset.range (t + 2) → Ξ ↦
          gEval (ψ (restrict z)).1 (z it)) :=
        hgEval.comp (hprev_meas.fst.prodMk hzt_meas)
      refine ⟨fun z ↦
          (sgSavNextX η c (ψ (restrict z)).1 (ψ (restrict z)).2
              (fEval (ψ (restrict z)).1 (z it)) (gEval (ψ (restrict z)).1 (z it)),
            sgSavNextR η c (ψ (restrict z)).2
              (fEval (ψ (restrict z)).1 (z it)) (gEval (ψ (restrict z)).1 (z it))), ?_, ?_⟩
      · exact ((measurable_sgSavNextX η c).comp
          (hprev_meas.fst.prodMk (hprev_meas.snd.prodMk (hf_meas.prodMk hg_meas)))).prodMk
          ((measurable_sgSavNextR η c).comp (hprev_meas.snd.prodMk (hf_meas.prodMk hg_meas)))
      · intro ξ ω
        have hprev := hψ_eq ξ ω
        rw [sgSavTraj_succ, hprev]

omit [CompleteSpace E] [MeasurableSpace Ω] in
private theorem exists_measurable_x_rho_of_hist_lt (η c : ℝ) (x₀ : E) (fEval : E → Ξ → ℝ)
    (gEval : E → Ξ → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (t : ℕ) :
    ∃ φ : (Finset.range t → Ξ) → E × ℝ,
      Measurable φ ∧
      ∀ (ξ : ℕ → Ω → Ξ) (ω : Ω),
        (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
          sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) =
          φ (fun i : Finset.range t ↦ ξ i.1 ω) := by
  cases t with
  | zero =>
      refine ⟨fun _ ↦ (x₀, 1), measurable_const, fun _ _ ↦ rfl⟩
  | succ t =>
      obtain ⟨ψ, hψ_meas, hψ_eq⟩ :=
        exists_measurable_traj_of_hist_le η c x₀ fEval gEval hfEval hgEval t
      let it : Finset.range (t + 1) := ⟨t, Finset.mem_range.2 (Nat.lt_succ_self t)⟩
      have hzt_meas : Measurable (fun z : Finset.range (t + 1) → Ξ ↦ z it) :=
        measurable_pi_apply it
      have hf_meas : Measurable (fun z : Finset.range (t + 1) → Ξ ↦
          fEval (ψ z).1 (z it)) :=
        hfEval.comp (hψ_meas.fst.prodMk hzt_meas)
      have hg_meas : Measurable (fun z : Finset.range (t + 1) → Ξ ↦
          gEval (ψ z).1 (z it)) :=
        hgEval.comp (hψ_meas.fst.prodMk hzt_meas)
      have hfc_meas : Measurable (fun z : Finset.range (t + 1) → Ξ ↦
          fEval (ψ z).1 (z it) + c) :=
        hf_meas.add measurable_const
      refine ⟨fun z : Finset.range (t + 1) → Ξ ↦
          (sgSavNextX η c (ψ z).1 (ψ z).2 (fEval (ψ z).1 (z it)) (gEval (ψ z).1 (z it)),
            sgSavNextR η c (ψ z).2 (fEval (ψ z).1 (z it)) (gEval (ψ z).1 (z it)) /
              Real.sqrt (fEval (ψ z).1 (z it) + c)),
        ?_, ?_⟩
      · exact ((measurable_sgSavNextX η c).comp
          (hψ_meas.fst.prodMk (hψ_meas.snd.prodMk (hf_meas.prodMk hg_meas)))).prodMk
          (((measurable_sgSavNextR η c).comp
            (hψ_meas.snd.prodMk (hf_meas.prodMk hg_meas))).div hfc_meas.sqrt)
      · intro ξ ω
        have h0 := hψ_eq ξ ω
        rw [sgSavSurrogateRho_succ, sgSavTrajX_succ, sgSavTrajR_succ]
        have h1 : sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t =
            (ψ (fun i : Finset.range (t + 1) ↦ ξ i.1 ω)).1 := congrArg Prod.fst h0
        have h2 : sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t =
            (ψ (fun i : Finset.range (t + 1) ↦ ξ i.1 ω)).2 := congrArg Prod.snd h0
        rw [h1, h2]

omit [CompleteSpace E] in
/-- Joint measurability of the `t`-th SG-SAV iterate `x_t` and surrogate step size `ρ_{t-1}`
along a measurable stochastic noise sequence `ξ`. -/
theorem measurable_sgSavTrajX_and_surrogateRho (η c : ℝ) (x₀ : E) (fEval : E → Ξ → ℝ)
    (gEval : E → Ξ → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (fun ω ↦ sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) ∧
    Measurable (fun ω ↦ sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
    exists_measurable_x_rho_of_hist_lt η c x₀ fEval gEval hfEval hgEval t
  have hhist : Measurable (fun ω (i : Finset.range t) ↦ ξ i.1 ω) :=
    measurable_pi_iff.2 fun i ↦ hξ i.1
  have hpair : Measurable (fun ω ↦
      (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t)) := by
    have hfun : (fun ω ↦
        (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
          sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t)) =
        φ ∘ (fun ω (i : Finset.range t) ↦ ξ i.1 ω) := by
      ext ω <;> exact congrArg _ (hφ_eq ξ ω)
    rw [hfun]
    exact hφ_meas.comp hhist
  exact ⟨hpair.fst, hpair.snd⟩

omit [CompleteSpace E] in
/-- Measurability of the `t`-th SG-SAV auxiliary variable `r_t` along a measurable stochastic
noise sequence `ξ`. -/
theorem measurable_sgSavTrajR (η c : ℝ) (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (fun ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) := by
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ :=
    exists_measurable_traj_of_hist_le η c x₀ fEval gEval hfEval hgEval t
  have hhist : Measurable (fun ω (i : Finset.range (t + 1)) ↦ ξ i.1 ω) :=
    measurable_pi_iff.2 fun i ↦ hξ i.1
  have hfun : (fun ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) =
      (fun p : E × ℝ ↦ p.2) ∘ ψ ∘ (fun ω (i : Finset.range (t + 1)) ↦ ξ i.1 ω) := by
    ext ω
    exact congrArg Prod.snd (hψ_eq ξ ω)
  rw [hfun]
  exact measurable_snd.comp (hψ_meas.comp hhist)

omit [CompleteSpace E] in
/-- Independence of `(x_t, ρ_{t-1})` from the fresh mini-batch `ξ_t` (Assumption A.1). -/
private theorem indepFun_x_rho_xi {μ : Measure Ω} (η c : ℝ) (x₀ : E) (fEval : E → Ξ → ℝ)
    (gEval : E → Ξ → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) {ξ : ℕ → Ω → Ξ}
    (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    (fun ω ↦ (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t)) ⟂ᵢ[μ] ξ t := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
    exists_measurable_x_rho_of_hist_lt η c x₀ fEval gEval hfEval hgEval t
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) :=
    Finset.disjoint_singleton_right.2 Finset.notMem_range_self
  have hfin := hIndep.indepFun_finset (Finset.range t) {t} hdisj hξ
  let it : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
  have hcomp := hfin.comp hφ_meas (measurable_pi_apply it)
  have hfun : (φ ∘ fun ω (i : Finset.range t) ↦ ξ i.1 ω) =
      fun ω ↦ (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) := by
    ext ω <;> exact (congrArg _ (hφ_eq ξ ω)).symm
  rwa [hfun] at hcomp

omit [CompleteSpace E] in
/-- Trajectory variance bound `𝔼[‖G_t - ∇f(x_t)‖^2] ≤ σ₀^2` and integrability deduced from
Assumptions (A.1) and (A.3). -/
private theorem traj_grad_diff_norm_sq_integrable_and_le {μ : Measure Ω} (η c σ₀ : ℝ)
    (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E) (gradF : E → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (hgradMeas : Measurable gradF)
    {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t))
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (t : ℕ) :
    Integrable (fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
      gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2) μ ∧
    ∫ ω, ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
      gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 ∂μ ≤ σ₀ ^ 2 := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  set xTraj : Ω → E := fun ω ↦
    sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  have hx_meas : Measurable xTraj :=
    (measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t).1
  have hx_indep : xTraj ⟂ᵢ[μ] ξ t :=
    (indepFun_x_rho_xi η c x₀ fEval gEval hfEval hgEval hIndep hξ t).comp
      measurable_fst measurable_id
  let Ψ : E × Ξ → ℝ := fun p ↦ ‖gEval p.1 p.2 - gradF p.1‖ ^ 2
  have hΨ_meas : Measurable Ψ := by
    have hsub : Measurable (fun p : E × Ξ ↦ gEval p.1 p.2 - gradF p.1) :=
      hgEval.sub (hgradMeas.comp measurable_fst)
    exact hsub.norm.pow_const 2
  have hΨ_nn : ∀ p, 0 ≤ Ψ p := fun p ↦ sq_nonneg _
  have hinner_le : ∀ x : E,
      ∫⁻ z, ENNReal.ofReal (Ψ (x, z)) ∂(μ.map (ξ t)) ≤ ENNReal.ofReal (σ₀ ^ 2) := by
    intro x
    have h1 := lintegral_map (μ := μ) (f := fun z : Ξ ↦ ENNReal.ofReal (Ψ (x, z)))
      (hΨ_meas.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)) (hξ t)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hgVarInt t x)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hgVar t x)
  have hprod_lint :
      ∫⁻ p, ENNReal.ofReal (Ψ p) ∂((μ.map xTraj).prod (μ.map (ξ t))) ≤
        ENNReal.ofReal (σ₀ ^ 2) := by
    rw [lintegral_prod _ hΨ_meas.ennreal_ofReal.aemeasurable]
    calc ∫⁻ x, (∫⁻ z, ENNReal.ofReal (Ψ (x, z)) ∂(μ.map (ξ t))) ∂(μ.map xTraj)
      _ ≤ ∫⁻ _, ENNReal.ofReal (σ₀ ^ 2) ∂(μ.map xTraj) := lintegral_mono hinner_le
      _ = ENNReal.ofReal (σ₀ ^ 2) * (μ.map xTraj) Set.univ := lintegral_const _
      _ = ENNReal.ofReal (σ₀ ^ 2) := by
          rw [Measure.map_apply hx_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
            mul_one]
  have hprod_int : Integrable Ψ ((μ.map xTraj).prod (μ.map (ξ t))) := by
    refine ⟨hΨ_meas.aestronglyMeasurable, ?_⟩
    have hnorm_eq : (fun p ↦ ‖Ψ p‖ₑ) = fun p ↦ ENNReal.ofReal (Ψ p) := by
      ext p
      exact Real.eNorm_of_nonneg (hΨ_nn p)
    rw [hasFiniteIntegral_iff_eNorm, hnorm_eq]
    exact hprod_lint.trans_lt ENNReal.ofReal_lt_top
  have hmap_eq := hx_indep.map_prod_eq_prod_map_map hx_meas.aemeasurable (hξ t).aemeasurable
  have htraj_int : Integrable (fun ω ↦ Ψ (xTraj ω, ξ t ω)) μ := by
    have hcomp := (integrable_map_measure hΨ_meas.aestronglyMeasurable
      (hx_meas.prodMk (hξ t)).aemeasurable).1 (hmap_eq ▸ hprod_int)
    exact hcomp
  refine ⟨htraj_int, ?_⟩
  have hint_eq : ∫ ω, Ψ (xTraj ω, ξ t ω) ∂μ =
      ∫ p, Ψ p ∂((μ.map xTraj).prod (μ.map (ξ t))) := by
    rw [← hmap_eq, integral_map (hx_meas.prodMk (hξ t)).aemeasurable hΨ_meas.aestronglyMeasurable]
  rw [hint_eq]
  have hofReal : ENNReal.ofReal (∫ p, Ψ p ∂((μ.map xTraj).prod (μ.map (ξ t)))) ≤
      ENNReal.ofReal (σ₀ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (Filter.Eventually.of_forall hΨ_nn)]
    exact hprod_lint
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg σ₀)).1 hofReal

omit [CompleteSpace E] in
/-- Combined trajectory integrability and `σ₀^2` variance bound along SG-SAV iterates. -/
theorem sgSav_traj_grad_bounds {μ : Measure Ω} {η c a B γ σ₀ : ℝ} (hη : 0 < η)
    (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (gradF : E → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (hgradMeas : Measurable gradF)
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ)
    (hξ : ∀ t, Measurable (ξ t))
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (t : ℕ) :
    Integrable (fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
      gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2) μ ∧
    ∫ ω, ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
      gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 ∂μ ≤ σ₀ ^ 2 ∧
    Integrable (fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
      gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t)‖) μ ∧
    Integrable (fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖) μ ∧
    Integrable (fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ ∧
    Integrable (fun ω ↦
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t *
        ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  obtain ⟨hdiff_sq_int, hdiff_sq_le⟩ :=
    traj_grad_diff_norm_sq_integrable_and_le η c σ₀ x₀ fEval gEval gradF hfEval hgEval
      hgradMeas hIndep hξ hgVarInt hgVar t
  obtain ⟨hx_meas, hρ_meas⟩ :=
    measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t
  set xTraj : Ω → E := fun ω ↦
    sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set ρPrev : Ω → ℝ := fun ω ↦
    sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set Gt : Ω → E := fun ω ↦ gEval (xTraj ω) (ξ t ω)
  have hGt_meas : Measurable Gt := hgEval.comp (hx_meas.prodMk (hξ t))
  have hdiff_meas : Measurable (fun ω ↦ ‖Gt ω - gradF (xTraj ω)‖) :=
    (hGt_meas.sub (hgradMeas.comp hx_meas)).norm
  have hdiff_int : Integrable (fun ω ↦ ‖Gt ω - gradF (xTraj ω)‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hdiff_sq_int).mono'
      hdiff_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    change ‖Gt ω - gradF (xTraj ω)‖ ≤ 1 + ‖Gt ω - gradF (xTraj ω)‖ ^ 2
    nlinarith [norm_nonneg (Gt ω - gradF (xTraj ω))]
  have hgrad_norm : ∀ x, ‖gradF x‖ ≤ γ := fun x ↦ by
    have hsq := hgrad x
    nlinarith [norm_nonneg (gradF x)]
  have hGt_norm_int : Integrable (fun ω ↦ ‖Gt ω‖) μ := by
    refine ((integrable_const γ).add hdiff_int).mono'
      hGt_meas.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    calc ‖Gt ω‖ = ‖gradF (xTraj ω) + (Gt ω - gradF (xTraj ω))‖ := by rw [add_sub_cancel]
      _ ≤ ‖gradF (xTraj ω)‖ + ‖Gt ω - gradF (xTraj ω)‖ := norm_add_le _ _
      _ ≤ γ + ‖Gt ω - gradF (xTraj ω)‖ := add_le_add_left (hgrad_norm _) _
  have hGt_sq_int : Integrable (fun ω ↦ ‖Gt ω‖ ^ 2) μ := by
    refine ((integrable_const (2 * γ ^ 2)).add (hdiff_sq_int.const_mul 2)).mono'
      (hGt_meas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    change ‖Gt ω‖ ^ 2 ≤ 2 * γ ^ 2 + 2 * ‖Gt ω - gradF (xTraj ω)‖ ^ 2
    have htri : ‖Gt ω‖ ≤ γ + ‖Gt ω - gradF (xTraj ω)‖ := by
      calc ‖Gt ω‖ = ‖gradF (xTraj ω) + (Gt ω - gradF (xTraj ω))‖ := by rw [add_sub_cancel]
        _ ≤ ‖gradF (xTraj ω)‖ + ‖Gt ω - gradF (xTraj ω)‖ := norm_add_le _ _
        _ ≤ γ + ‖Gt ω - gradF (xTraj ω)‖ := add_le_add_left (hgrad_norm _) _
    nlinarith [hγ, norm_nonneg (Gt ω), norm_nonneg (Gt ω - gradF (xTraj ω)),
      sq_nonneg (γ - ‖Gt ω - gradF (xTraj ω)‖)]
  have hρ_bound : ∀ ω, 0 ≤ ρPrev ω ∧ ρPrev ω ≤ Real.sqrt B / Real.sqrt a := fun ω ↦
    ⟨sgSavSurrogateRho_nonneg hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t,
      sgSavSurrogateRho_le hη.le ha x₀ _ _ (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) t⟩
  have hprod_meas : Measurable (fun ω ↦ ρPrev ω * ⟪gradF (xTraj ω), Gt ω⟫) :=
    hρ_meas.mul (continuous_inner.measurable.comp ((hgradMeas.comp hx_meas).prodMk hGt_meas))
  have hprod_int : Integrable (fun ω ↦ ρPrev ω * ⟪gradF (xTraj ω), Gt ω⟫) μ := by
    refine (hGt_norm_int.const_mul ((Real.sqrt B / Real.sqrt a) * γ)).mono'
      hprod_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_bound ω).1]
    have hcs : |⟪gradF (xTraj ω), Gt ω⟫| ≤ γ * ‖Gt ω‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad_norm _) (norm_nonneg _))
    calc ρPrev ω * |⟪gradF (xTraj ω), Gt ω⟫|
      _ ≤ (Real.sqrt B / Real.sqrt a) * (γ * ‖Gt ω‖) :=
          mul_le_mul (hρ_bound ω).2 hcs (abs_nonneg _) (by positivity)
      _ = (Real.sqrt B / Real.sqrt a) * γ * ‖Gt ω‖ := by ring
  exact ⟨hdiff_sq_int, hdiff_sq_le, hdiff_int, hGt_norm_int, hGt_sq_int, hprod_int⟩

/-- **Unbiasedness decoupling identity (`\eqref{eq:A}`, line 492)**:
since `(x_t, ρ_{t-1})` is independent of `ξ_t` (Assumption A.1) and `𝔼_{\xi_t}[G(x, ξ_t)] = ∇f(x)`
(Assumption A.2), `𝔼[ρ_{t-1} ⟪∇f(x_t), G_t⟫] = 𝔼[ρ_{t-1} ‖∇f(x_t)‖^2]`. -/
theorem sgSav_expected_surrogate_inner_eq {μ : Measure Ω} {η c a B γ σ₀ : ℝ} (hη : 0 < η)
    (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (gradF : E → E) (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (hgradMeas : Measurable gradF)
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ)
    (hξ : ∀ t, Measurable (ξ t))
    (hgUnbiased : ∀ t x, ∫ ω, gEval x (ξ t ω) ∂μ = gradF x)
    (hgInt : ∀ t x, Integrable (fun ω ↦ gEval x (ξ t ω)) μ)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (t : ℕ) :
    ∫ ω, sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t *
        ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)
            (ξ t ω)⟫ ∂μ =
      ∫ ω, sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t *
        ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  obtain ⟨hx_meas, hρ_meas⟩ :=
    measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t
  have hpair_meas : Measurable (fun ω ↦
      (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t)) :=
    hx_meas.prodMk hρ_meas
  have hindep := indepFun_x_rho_xi η c x₀ fEval gEval hfEval hgEval hIndep hξ t
  obtain ⟨_, _, _, _, _, hprod_int⟩ :=
    sgSav_traj_grad_bounds hη ha hγ x₀ fEval gEval gradF hfEval hgEval hgradMeas
      hfa hfB hgrad hIndep hξ hgVarInt hgVar t
  let Y : Ω → E × ℝ := fun ω ↦
    (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t,
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)
  let Φ : (E × ℝ) × Ξ → ℝ := fun q ↦ q.1.2 * ⟪gradF q.1.1, gEval q.1.1 q.2⟫
  have hΦ_meas : Measurable Φ :=
    measurable_snd.comp measurable_fst |>.mul
      (continuous_inner.measurable.comp
        ((hgradMeas.comp (measurable_fst.comp measurable_fst)).prodMk
          (hgEval.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hmap_eq := hindep.map_prod_eq_prod_map_map hpair_meas.aemeasurable (hξ t).aemeasurable
  have hΦ_int : Integrable Φ ((μ.map Y).prod (μ.map (ξ t))) := by
    rw [← hmap_eq]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hpair_meas.prodMk (hξ t)).aemeasurable).2 hprod_int
  have hstep1 : ∫ ω, Φ (Y ω, ξ t ω) ∂μ =
      ∫ y, (∫ z, Φ (y, z) ∂(μ.map (ξ t))) ∂(μ.map Y) := by
    rw [← integral_map (hpair_meas.prodMk (hξ t)).aemeasurable hΦ_meas.aestronglyMeasurable,
      hmap_eq, integral_prod Φ hΦ_int]
  have hinner : ∀ y : E × ℝ,
      ∫ z, Φ (y, z) ∂(μ.map (ξ t)) = y.2 * ‖gradF y.1‖ ^ 2 := by
    intro y
    have hinner_meas : Measurable (fun z : Ξ ↦ Φ (y, z)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map (hξ t).aemeasurable hinner_meas.aestronglyMeasurable]
    change ∫ ω, y.2 * ⟪gradF y.1, gEval y.1 (ξ t ω)⟫ ∂μ = y.2 * ‖gradF y.1‖ ^ 2
    rw [integral_const_mul]
    congr 1
    have hclm := (innerSL ℝ (gradF y.1)).integral_comp_comm (hgInt t y.1)
    simp only [innerSL_apply_apply] at hclm
    rw [hclm, hgUnbiased t y.1, real_inner_self_eq_norm_sq]
  have houter_meas : Measurable (fun y : E × ℝ ↦ y.2 * ‖gradF y.1‖ ^ 2) :=
    measurable_snd.mul ((hgradMeas.comp measurable_fst).norm.pow_const 2)
  rw [show (∫ ω, sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t *
        ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)
            (ξ t ω)⟫ ∂μ) = ∫ ω, Φ (Y ω, ξ t ω) ∂μ from rfl,
    hstep1]
  simp_rw [hinner]
  rw [integral_map hpair_meas.aemeasurable houter_meas.aestronglyMeasurable]

end StochasticUnbiasedness

end Papers.arxiv_2411_06573

end
