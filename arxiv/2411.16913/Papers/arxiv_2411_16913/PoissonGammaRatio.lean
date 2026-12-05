module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous Stirling–Robbins Gamma-Ratio Bounds and Uniform `gammaStar` (`γ_*`) Estimates

This module provides the continuous Stirling–Robbins Gamma-ratio inequalities, the threshold
constant `gammaStar` (`γ_*`), the auxiliary prefactors `estD`, `estC1`, `estC2`, and the uniform
inequalities `1 ≤ estC1 α γ` (`α ∈ (0, 1)`) and `estC2 α γ ≤ 1` (`α > 1`) for `γ ∈ [gammaStar, 1)`
used in `arXiv:2411.16913v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_16913.gammaStar`, `Papers.arxiv_2411_16913.gammaStar_bounds`: critical
  threshold `γ_* = exp (-(π / e) * (exp (1 / 6) - 1))` and its enclosure `0.81 < γ_* < 0.812`.
* `Papers.arxiv_2411_16913.estD`, `Papers.arxiv_2411_16913.estC1`,
  `Papers.arxiv_2411_16913.estC2`: auxiliary prefactors for the Mittag-Leffler comparison bounds.
* `Papers.arxiv_2411_16913.Gamma_add_one_gt_of_pos`,
  `Papers.arxiv_2411_16913.Gamma_add_one_gt_of_one_le`,
  `Papers.arxiv_2411_16913.Gamma_add_one_lt_of_pos`: continuous Stirling–Robbins bounds for
  `Gamma (t + 1)`.
* `Papers.arxiv_2411_16913.Gamma_alpha_mul_add_one_div_Gamma_rpow_gt`,
  `Papers.arxiv_2411_16913.Gamma_alpha_mul_add_one_div_Gamma_rpow_lt`: two-sided Robbins
  estimates for `Gamma (α * x + 1) / (Gamma (x + 1)) ^ α`.
* `Papers.arxiv_2411_16913.rpow_abs_sub_one_div_two_mul_rpow_le`,
  `Papers.arxiv_2411_16913.Gamma_alpha_mul_add_one_div_Gamma_rpow_lt_estC1`,
  `Papers.arxiv_2411_16913.estC2_mul_rpow_lt_Gamma_alpha_mul_add_one_div_Gamma_rpow`,
  `Papers.arxiv_2411_16913.one_le_estC1_of_gammaStar_le`,
  `Papers.arxiv_2411_16913.estC2_le_one_of_gammaStar_le`: polynomial-exponential maximization and
  uniform prefactor bounds.

## Source correspondence

* Appendix (`entropies.tex`), `eq:ggest` and `le:estforpsi`: all definitions and bounds above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2411_16913

/-- Critical exponential threshold `γ_* = exp (-(π / e) * (exp (1 / 6) - 1))`. -/
def gammaStar : ℝ :=
  Real.exp (-(Real.pi / Real.exp 1) * (Real.exp (1 / 6) - 1))

/-- Definitional unfolding of `gammaStar`. -/
lemma gammaStar_def :
    gammaStar = Real.exp (-(Real.pi / Real.exp 1) * (Real.exp (1 / 6) - 1)) := rfl

/-- Strict positivity of `gammaStar`. -/
@[simp]
lemma gammaStar_pos : 0 < gammaStar := Real.exp_pos _

/-- Strict upper bound `gammaStar < 1`. -/
lemma gammaStar_lt_one : gammaStar < 1 := by
  rw [gammaStar_def, Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi / Real.exp 1 := div_pos Real.pi_pos (Real.exp_pos 1)
  have hexp : 0 < Real.exp (1 / 6) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  nlinarith

/-- Membership `gammaStar ∈ Set.Ioo 0 1`. -/
lemma gammaStar_mem_Ioo : gammaStar ∈ Set.Ioo 0 1 := ⟨gammaStar_pos, gammaStar_lt_one⟩

/-- Concrete numerical enclosure `0.81 < gammaStar < 0.812`. -/
theorem gammaStar_bounds : (0.81 : ℝ) < gammaStar ∧ gammaStar < 0.812 := by
  have h16 := Real.exp_bound (x := (1 / 6 : ℝ)) (by norm_num) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h16
  have he16_lo : (1.18135 : ℝ) < Real.exp (1 / 6) := by linarith [(abs_sub_le_iff.mp h16).2]
  have he16_hi : Real.exp (1 / 6) < (1.1814 : ℝ) := by linarith [(abs_sub_le_iff.mp h16).1]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have he_lo : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpe_lo : (1.1556 : ℝ) < Real.pi / Real.exp 1 :=
    (lt_div_iff₀ (Real.exp_pos 1)).mpr (by nlinarith)
  have hpe_hi : Real.pi / Real.exp 1 < (1.1558 : ℝ) :=
    (div_lt_iff₀ (Real.exp_pos 1)).mpr (by nlinarith)
  have hexp_lo := Real.exp_bound (x := (-0.20975 : ℝ)) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp_lo
  have hexp_hi := Real.exp_bound (x := (-0.2095 : ℝ)) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp_hi
  rw [gammaStar_def]
  exact ⟨(by linarith [(abs_sub_le_iff.mp hexp_lo).2] : (0.81 : ℝ) < Real.exp (-0.20975)).trans
    (Real.exp_lt_exp.mpr (by nlinarith)),
    (Real.exp_lt_exp.mpr (by nlinarith)).trans
      (by linarith [(abs_sub_le_iff.mp hexp_hi).1] : Real.exp (-0.2095) < 0.812)⟩

/-- Auxiliary constant `D(α, γ) = (π * |α - 1| / (-e * α * log γ)) ^ (|α - 1| / 2)`. -/
def estD (α γ : ℝ) : ℝ :=
  (Real.pi * |α - 1| / (-Real.exp 1 * α * Real.log γ)) ^ (|α - 1| / 2)

/-- Definitional unfolding of `estD`. -/
lemma estD_def (α γ : ℝ) :
    estD α γ = (Real.pi * |α - 1| / (-Real.exp 1 * α * Real.log γ)) ^ (|α - 1| / 2) := rfl

/-- Positivity of `estD α γ` for `α > 0`, `α ≠ 1`, `γ ∈ (0, 1)`. -/
lemma estD_pos {α γ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hγ : γ ∈ Set.Ioo 0 1) :
    0 < estD α γ := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ.1 hγ.2
  have hden : 0 < -Real.exp 1 * α * Real.log γ := by have := mul_pos (Real.exp_pos 1) hα; nlinarith
  rw [estD_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos Real.pi_pos (abs_pos.mpr (sub_ne_zero.mpr hα1)))
    hden) _

/-- Upper prefactor `C_1(α, γ) = √α * exp (1 / (12 * α)) * D(α, γ)` for `α ∈ (0, 1)`. -/
def estC1 (α γ : ℝ) : ℝ :=
  Real.sqrt α * Real.exp (1 / (12 * α)) * estD α γ

/-- Definitional unfolding of `estC1`. -/
lemma estC1_def (α γ : ℝ) :
    estC1 α γ = Real.sqrt α * Real.exp (1 / (12 * α)) * estD α γ := rfl

/-- Positivity of `estC1 α γ` for `α > 0`, `α ≠ 1`, `γ ∈ (0, 1)`. -/
lemma estC1_pos {α γ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hγ : γ ∈ Set.Ioo 0 1) :
    0 < estC1 α γ := by
  rw [estC1_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr hα) (Real.exp_pos _)) (estD_pos hα hα1 hγ)

/-- Lower prefactor `C_2(α, γ) = √α * exp (-α / 12) / D(α, γ)` for `α > 1`. -/
def estC2 (α γ : ℝ) : ℝ :=
  Real.sqrt α * Real.exp (-α / 12) / estD α γ

/-- Definitional unfolding of `estC2`. -/
lemma estC2_def (α γ : ℝ) :
    estC2 α γ = Real.sqrt α * Real.exp (-α / 12) / estD α γ := rfl

/-- Positivity of `estC2 α γ` for `α > 0`, `α ≠ 1`, `γ ∈ (0, 1)`. -/
lemma estC2_pos {α γ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hγ : γ ∈ Set.Ioo 0 1) :
    0 < estC2 α γ := by
  rw [estC2_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hα) (Real.exp_pos _)) (estD_pos hα hα1 hγ)

private lemma mul_stirling_eq_add_one {t : ℝ} (ht : 0 < t) :
    t * (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)) =
      Real.sqrt (2 * Real.pi * t) * (t / Real.exp 1) ^ t := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t,
    Real.div_rpow ht.le (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_neg, Real.sqrt_eq_rpow t]
  have hp1 : t * t ^ (t - 1 / 2) = t ^ (1 / 2 : ℝ) * t ^ t := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  calc
    t * (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * (Real.exp t)⁻¹)
        = Real.sqrt (2 * Real.pi) * (t * t ^ (t - 1 / 2)) * (Real.exp t)⁻¹ := by ring
    _ = Real.sqrt (2 * Real.pi) * (t ^ (1 / 2 : ℝ) * t ^ t) * (Real.exp t)⁻¹ := by rw [hp1]
    _ = _ := by ring

/-- Continuous Stirling lower bound for `Gamma (t + 1)` on `(0, ∞)`. -/
theorem Gamma_add_one_gt_of_pos {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.pi * t) * (t / Real.exp 1) ^ t < Real.Gamma (t + 1) := by
  have h := mul_lt_mul_of_pos_left (Real.sqrt_two_pi_mul_rpow_lt_Gamma ht) ht
  rwa [mul_stirling_eq_add_one ht, ← Real.Gamma_add_one ht.ne'] at h

/-- Continuous Robbins lower bound for `Gamma (t + 1)` on `[1, ∞)`. -/
theorem Gamma_add_one_gt_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt (2 * Real.pi * t) * (t / Real.exp 1) ^ t * Real.exp (1 / (12 * t + 1)) <
      Real.Gamma (t + 1) := by
  have ht_pos : 0 < t := by linarith
  have h := mul_lt_mul_of_pos_left (Real.sqrt_two_pi_mul_rpow_exp_lt_Gamma ht) ht_pos
  rw [← Real.Gamma_add_one ht_pos.ne'] at h
  exact h.trans_eq' (by rw [← mul_assoc, mul_stirling_eq_add_one ht_pos])

/-- Continuous Stirling upper bound for `Gamma (t + 1)` on `(0, ∞)`. -/
theorem Gamma_add_one_lt_of_pos {t : ℝ} (ht : 0 < t) :
    Real.Gamma (t + 1) <
      Real.sqrt (2 * Real.pi * t) * (t / Real.exp 1) ^ t * Real.exp (1 / (12 * t)) := by
  have h := mul_lt_mul_of_pos_left (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht) ht
  rw [← Real.Gamma_add_one ht.ne'] at h
  exact h.trans_eq (by rw [← mul_assoc, mul_stirling_eq_add_one ht])

private lemma stirling_ratio_main_eq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (Real.sqrt (2 * Real.pi * (α * x)) * (α * x / Real.exp 1) ^ (α * x)) /
        (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) ^ α =
      Real.sqrt α * (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) * (α ^ α) ^ x := by
  have hs_pos : 0 < Real.sqrt (2 * Real.pi * x) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (2 * Real.pi * (α * x)) = Real.sqrt α * Real.sqrt (2 * Real.pi * x) := by
    rw [← Real.sqrt_mul hα.le]; congr 1; ring
  have hr1 : (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) ^ α =
      (Real.sqrt (2 * Real.pi * x)) ^ α * ((x / Real.exp 1) ^ x) ^ α :=
    Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
  have hr2 : (α * x / Real.exp 1) ^ (α * x) = α ^ (α * x) * (x / Real.exp 1) ^ (α * x) := by
    rw [mul_div_assoc, Real.mul_rpow hα.le (by positivity)]
  have hr3 : ((x / Real.exp 1) ^ x) ^ α = (x / Real.exp 1) ^ (α * x) := by
    rw [← Real.rpow_mul (by positivity), mul_comm x α]
  have hr4 : α ^ (α * x) = (α ^ α) ^ x := by rw [← Real.rpow_mul hα.le]
  have hr_sqrt : Real.sqrt (2 * Real.pi * x) / (Real.sqrt (2 * Real.pi * x)) ^ α =
      (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) := by
    conv_lhs => lhs; rw [← Real.rpow_one (Real.sqrt (2 * Real.pi * x))]
    rw [← Real.rpow_sub hs_pos]
  have hcancel : (x / Real.exp 1) ^ (α * x) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [hsqrt, hr1, hr2, hr3, hr4]
  calc
    (Real.sqrt α * Real.sqrt (2 * Real.pi * x) * ((α ^ α) ^ x * (x / Real.exp 1) ^ (α * x))) /
        ((Real.sqrt (2 * Real.pi * x)) ^ α * (x / Real.exp 1) ^ (α * x))
        = Real.sqrt α * (Real.sqrt (2 * Real.pi * x) / (Real.sqrt (2 * Real.pi * x)) ^ α) *
            (α ^ α) ^ x := by field_simp [hcancel]
    _ = _ := by rw [hr_sqrt]

/-- Continuous Robbins lower bound for `Gamma (α * x + 1) / (Gamma (x + 1)) ^ α` (`α > 0`,
`x > 0`, `1 ≤ α * x`). -/
theorem Gamma_alpha_mul_add_one_div_Gamma_rpow_gt {α x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hαx : 1 ≤ α * x) :
    Real.sqrt α * (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) * (α ^ α) ^ x *
        Real.exp (1 / (12 * α * x + 1) - α / (12 * x)) <
      Real.Gamma (α * x + 1) / (Real.Gamma (x + 1)) ^ α := by
  have hden_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hden := Real.rpow_lt_rpow hden_pos.le (Gamma_add_one_lt_of_pos hx) hα
  refine (div_lt_div₀ (Gamma_add_one_gt_of_one_le hαx) hden.le (by positivity)
    (Real.rpow_pos_of_pos hden_pos α)).trans_eq' ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  have hexp : Real.exp (1 / (12 * (α * x) + 1)) / Real.exp (1 / (12 * x) * α) =
      Real.exp (1 / (12 * α * x + 1) - α / (12 * x)) := by rw [← Real.exp_sub]; congr 1; ring
  rw [← stirling_ratio_main_eq hα hx, ← hexp]; ring

/-- Continuous Robbins upper bound for `Gamma (α * x + 1) / (Gamma (x + 1)) ^ α` (`α > 0`,
`1 ≤ x`). -/
theorem Gamma_alpha_mul_add_one_div_Gamma_rpow_lt {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    Real.Gamma (α * x + 1) / (Real.Gamma (x + 1)) ^ α <
      Real.sqrt α * (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) * (α ^ α) ^ x *
        Real.exp (1 / (12 * α * x) - α / (12 * x + 1)) := by
  have hx_pos : 0 < x := by linarith
  have hden := Real.rpow_lt_rpow (by positivity) (Gamma_add_one_gt_of_one_le hx) hα
  refine (div_lt_div₀ (Gamma_add_one_lt_of_pos (mul_pos hα hx_pos)) hden.le (by positivity)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  have hexp : Real.exp (1 / (12 * (α * x))) / Real.exp (1 / (12 * x + 1) * α) =
      Real.exp (1 / (12 * α * x) - α / (12 * x + 1)) := by rw [← Real.exp_sub]; congr 1; ring
  rw [← stirling_ratio_main_eq hα hx_pos, ← hexp]; ring

/-- Maximization inequality for `x ^ (|α - 1| / 2) * γ ^ (α * x)` (`α > 0`, `α ≠ 1`,
`γ ∈ (0, 1)`, `x > 0`). -/
theorem rpow_abs_sub_one_div_two_mul_rpow_le {α γ x : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hγ : γ ∈ Set.Ioo 0 1) (hx : 0 < x) :
    x ^ (|α - 1| / 2) * γ ^ (α * x) ≤
      (|α - 1| / (-2 * Real.exp 1 * α * Real.log γ)) ^ (|α - 1| / 2) := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ.1 hγ.2
  have ha : 0 < -α * Real.log γ := by nlinarith
  have hβ : 0 < |α - 1| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hα1)) two_pos
  have hmax := Real.rpow_mul_exp_neg_mul_rpow_le ha zero_lt_one hβ hx.le
  have hγ_eq : γ ^ (α * x) = Real.exp (-(-α * Real.log γ) * x ^ (1 : ℝ)) := by
    rw [Real.rpow_def_of_pos hγ.1, Real.rpow_one]; congr 1; ring
  have hrhs_eq : (|α - 1| / 2 / (-α * Real.log γ * 1 * Real.exp 1)) ^ (|α - 1| / 2 / 1) =
      (|α - 1| / (-2 * Real.exp 1 * α * Real.log γ)) ^ (|α - 1| / 2) := by congr 1 <;> ring
  rw [← hγ_eq, hrhs_eq] at hmax
  exact hmax

private lemma sqrt_two_pi_rpow_mul_c0_eq_estD {α γ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hγ : γ ∈ Set.Ioo 0 1) :
    (Real.sqrt (2 * Real.pi)) ^ |α - 1| *
        (|α - 1| / (-2 * Real.exp 1 * α * Real.log γ)) ^ (|α - 1| / 2) = estD α γ := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ.1 hγ.2
  have hden : 0 < -2 * Real.exp 1 * α * Real.log γ := by
    have := mul_pos (Real.exp_pos 1) hα; nlinarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
    ← Real.mul_rpow (by positivity) (by positivity), estD_def]
  congr 1; ring

/-- Pointwise Gamma-ratio upper bound with `estC1 α γ` for `α ∈ (0, 1)`, `γ ∈ (0, 1)`, `x ≥ 1`. -/
theorem Gamma_alpha_mul_add_one_div_Gamma_rpow_lt_estC1 {α γ x : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hγ : γ ∈ Set.Ioo 0 1) (hx : 1 ≤ x) :
    Real.Gamma (α * x + 1) / (Real.Gamma (x + 1)) ^ α < estC1 α γ * (α / γ) ^ (α * x) := by
  have hx_pos : 0 < x := by linarith
  have habs : |α - 1| = 1 - α := by rw [abs_of_neg (sub_neg.mpr hα.2)]; ring
  have hexp_le : Real.exp (1 / (12 * α * x) - α / (12 * x + 1)) ≤ Real.exp (1 / (12 * α)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 / (12 * α * x) ≤ 1 / (12 * α) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hα.1) (by nlinarith [hα.1])
    have h2 : 0 ≤ α / (12 * x + 1) := div_nonneg hα.1.le (by linarith)
    linarith
  have hsqrt_split : (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) =
      (Real.sqrt (2 * Real.pi)) ^ (1 - α) * x ^ ((1 - α) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
  have hpow_split : (α ^ α) ^ x = γ ^ (α * x) * (α / γ) ^ (α * x) := by
    rw [← Real.rpow_mul hα.1.le, ← Real.mul_rpow hγ.1.le (div_pos hα.1 hγ.1).le]
    congr 1; field_simp [hγ.1.ne']
  have hmax := rpow_abs_sub_one_div_two_mul_rpow_le hα.1 hα.2.ne hγ hx_pos
  have hD := sqrt_two_pi_rpow_mul_c0_eq_estD hα.1 hα.2.ne hγ
  rw [habs] at hmax hD
  refine (Gamma_alpha_mul_add_one_div_Gamma_rpow_lt hα.1 hx).trans_le ?_
  rw [hsqrt_split, hpow_split, estC1_def]
  have hnn : 0 ≤ Real.sqrt α * ((Real.sqrt (2 * Real.pi)) ^ (1 - α) * x ^ ((1 - α) / 2)) *
      (γ ^ (α * x) * (α / γ) ^ (α * x)) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg
      (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hx_pos.le _)))
      (mul_nonneg (Real.rpow_nonneg hγ.1.le _) (Real.rpow_nonneg (div_pos hα.1 hγ.1).le _))
  have h1 := (mul_le_mul_of_nonneg_left hexp_le hnn).trans_eq (by ring :
    Real.sqrt α * ((Real.sqrt (2 * Real.pi)) ^ (1 - α) * x ^ ((1 - α) / 2)) *
        (γ ^ (α * x) * (α / γ) ^ (α * x)) * Real.exp (1 / (12 * α)) =
      Real.sqrt α * Real.exp (1 / (12 * α)) *
        ((Real.sqrt (2 * Real.pi)) ^ (1 - α) * (x ^ ((1 - α) / 2) * γ ^ (α * x))) *
        (α / γ) ^ (α * x))
  have h2 := mul_le_mul_of_nonneg_left hmax
    (Real.rpow_nonneg (Real.sqrt_nonneg (2 * Real.pi)) (1 - α))
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Real.sqrt_nonneg α) (Real.exp_nonneg (1 / (12 * α))))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (div_pos hα.1 hγ.1).le (α * x))
  rw [hD] at h4
  exact h1.trans h4

/-- Pointwise Gamma-ratio lower bound with `estC2 α γ` for `1 < α`, `γ ∈ (0, 1)`, `x ≥ 1`. -/
theorem estC2_mul_rpow_lt_Gamma_alpha_mul_add_one_div_Gamma_rpow {α γ x : ℝ} (hα : 1 < α)
    (hγ : γ ∈ Set.Ioo 0 1) (hx : 1 ≤ x) :
    estC2 α γ * (α * γ) ^ (α * x) < Real.Gamma (α * x + 1) / (Real.Gamma (x + 1)) ^ α := by
  have hα_pos : 0 < α := by linarith
  have hx_pos : 0 < x := by linarith
  have hgg := Gamma_alpha_mul_add_one_div_Gamma_rpow_gt hα_pos hx_pos
    (one_le_mul_of_one_le_of_one_le hα.le hx)
  have habs : |α - 1| = α - 1 := abs_of_pos (sub_pos.mpr hα)
  have hexp_ge : Real.exp (-α / 12) ≤ Real.exp (1 / (12 * α * x + 1) - α / (12 * x)) :=
    Real.exp_le_exp.mpr (by
      linarith [div_le_div_of_nonneg_left hα_pos.le (by norm_num : (0 : ℝ) < 12)
        (by linarith : (12 : ℝ) ≤ 12 * x), show 0 ≤ 1 / (12 * α * x + 1) by positivity])
  have hsqrt_split : (Real.sqrt (2 * Real.pi * x)) ^ (1 - α) =
      ((Real.sqrt (2 * Real.pi)) ^ (α - 1) * x ^ ((α - 1) / 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      show (1 - α) = -(α - 1) by ring, Real.rpow_neg (by positivity),
      Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div, mul_inv,
      show -(α - 1) / 2 = -((α - 1) / 2) by ring, Real.rpow_neg hx_pos.le, ← mul_inv]
  have hpow_split : (α ^ α) ^ x = (γ ^ (α * x))⁻¹ * (α * γ) ^ (α * x) := by
    rw [← Real.rpow_mul hα_pos.le, Real.mul_rpow hα_pos.le hγ.1.le, mul_comm (α ^ (α * x)) _,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hγ.1 _).ne']
  have hmax := rpow_abs_sub_one_div_two_mul_rpow_le hα_pos hα.ne' hγ hx_pos
  have hD := sqrt_two_pi_rpow_mul_c0_eq_estD hα_pos hα.ne' hγ
  rw [habs] at hmax hD
  have hinv_ge :
      (estD α γ)⁻¹ ≤ ((Real.sqrt (2 * Real.pi)) ^ (α - 1) *
        (x ^ ((α - 1) / 2) * γ ^ (α * x)))⁻¹ := by
    rw [← hD]
    exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _)
      (mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hγ.1 _)))
      (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  refine lt_of_le_of_lt ?_ hgg
  rw [hsqrt_split, hpow_split, estC2_def, div_eq_mul_inv]
  have h1a := mul_le_mul_of_nonneg_left hinv_ge
    (mul_nonneg (Real.sqrt_nonneg α) (Real.exp_nonneg (-α / 12)))
  have h1 := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg (mul_pos hα_pos hγ.1).le (α * x))
  have h1' : Real.sqrt α * Real.exp (-α / 12) *
      ((Real.sqrt (2 * Real.pi)) ^ (α - 1) * (x ^ ((α - 1) / 2) * γ ^ (α * x)))⁻¹ *
        (α * γ) ^ (α * x) =
      Real.sqrt α * ((Real.sqrt (2 * Real.pi)) ^ (α - 1) * x ^ ((α - 1) / 2))⁻¹ *
        ((γ ^ (α * x))⁻¹ * (α * γ) ^ (α * x)) * Real.exp (-α / 12) := by
    rw [mul_inv, mul_inv (x ^ ((α - 1) / 2)), mul_inv (Real.sqrt (2 * Real.pi) ^ (α - 1))]
    ring
  have hnn : 0 ≤ Real.sqrt α * ((Real.sqrt (2 * Real.pi)) ^ (α - 1) * x ^ ((α - 1) / 2))⁻¹ *
      ((γ ^ (α * x))⁻¹ * (α * γ) ^ (α * x)) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (mul_nonneg
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hx_pos.le _))))
      (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hγ.1.le _))
        (Real.rpow_nonneg (mul_pos hα_pos hγ.1).le _))
  exact (h1.trans_eq h1').trans (mul_le_mul_of_nonneg_left hexp_ge hnn)

private def r2Fn (x : ℝ) : ℝ :=
  x / (1 - x) * Real.log x + 1 / (6 * (1 - x)) + Real.log (1 - x) + Real.log (Real.pi / Real.exp 1)

private lemma hasDerivAt_r2Fn {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt r2Fn ((Real.log x + 1 / 6) / (1 - x) ^ 2) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / (1 - y)) (1 / (1 - x) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) h1mx).congr_deriv ?_
    simp only [id]; field_simp [h1mx]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / (6 * (1 - y))) (1 / (6 * (1 - x) ^ 2)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).div (((hasDerivAt_id x).const_sub 1).const_mul 6)
      (mul_ne_zero (by norm_num) h1mx)).congr_deriv ?_
    simp only [id]; field_simp [h1mx]; ring
  have hd3 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
    (((hasDerivAt_id x).const_sub 1).log h1mx).congr_deriv (by simp only [id])
  refine ((((hdiv.mul (Real.hasDerivAt_log hx0)).add hd2).add hd3).add
    (hasDerivAt_const x _)).congr_deriv ?_
  field_simp [hx0, h1mx]; ring

private lemma r2Fn_exp_neg_one_sixth_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    r2Fn (Real.exp (-1 / 6)) ≤ r2Fn x := by
  let x0 := Real.exp (-1 / 6)
  have hx0_pos : 0 < x0 := Real.exp_pos _
  have hx0_lt1 : x0 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hx0_log : Real.log x0 = -1 / 6 := Real.log_exp _
  rcases le_total x x0 with hle | hge
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y ↦ (Real.log y + 1 / 6) / (1 - y) ^ 2)
      (convex_Ioc 0 x0)
      (fun y hy ↦ (hasDerivAt_r2Fn ⟨hy.1, lt_of_le_of_lt hy.2
        hx0_lt1⟩).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hasDerivAt_r2Fn ⟨(interior_subset hy).1,
        lt_of_le_of_lt (interior_subset hy).2 hx0_lt1⟩).hasDerivWithinAt)
      (fun y hy ↦ div_nonpos_of_nonpos_of_nonneg (by
        linarith [Real.log_le_log (interior_subset hy).1 (interior_subset hy).2, hx0_log])
        (sq_nonneg _))
      ⟨hx.1, hle⟩ ⟨hx0_pos, le_rfl⟩ hle
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y ↦ (Real.log y + 1 / 6) / (1 - y) ^ 2)
      (convex_Ico x0 1)
      (fun y hy ↦ (hasDerivAt_r2Fn ⟨lt_of_lt_of_le hx0_pos hy.1,
        hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hasDerivAt_r2Fn ⟨lt_of_lt_of_le hx0_pos (interior_subset hy).1,
        (interior_subset hy).2⟩).hasDerivWithinAt)
      (fun y hy ↦ div_nonneg (by
        linarith [Real.log_le_log hx0_pos (interior_subset hy).1, hx0_log]) (sq_nonneg _))
      ⟨le_rfl, hx0_lt1⟩ ⟨hge, hx.2⟩ hge

private lemma log_neg_log_le_r2Fn_min {γ : ℝ} (hγ : γ ∈ Set.Ico gammaStar 1) :
    Real.log (-Real.log γ) ≤ r2Fn (Real.exp (-1 / 6)) := by
  let x0 := Real.exp (-1 / 6)
  have hx0_lt1 : x0 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1mx : 1 - x0 ≠ 0 := sub_ne_zero.mpr hx0_lt1.ne'
  have hcomb : x0 / (1 - x0) * Real.log x0 + 1 / (6 * (1 - x0)) = 1 / 6 := by
    rw [Real.log_exp]; field_simp [h1mx]; ring
  have hprod : Real.exp (1 / 6) * (1 - x0) = Real.exp (1 / 6) - 1 := by
    dsimp [x0]; rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
  have hgamma : -Real.log gammaStar = Real.pi / Real.exp 1 * (Real.exp (1 / 6) - 1) := by
    rw [gammaStar_def, Real.log_exp]; ring
  have he16_pos : 0 < Real.exp (1 / 6) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have h16 : (1 / 6 : ℝ) + Real.log (1 - x0) = Real.log (Real.exp (1 / 6) - 1) := by
    conv_lhs => rw [← Real.log_exp (1 / 6)]
    rw [← Real.log_mul (Real.exp_pos _).ne' (sub_pos.mpr hx0_lt1).ne', hprod]
  have heq : r2Fn (Real.exp (-1 / 6)) = Real.log (-Real.log gammaStar) := by
    rw [r2Fn, hcomb, hgamma, Real.log_mul (div_pos Real.pi_pos (Real.exp_pos 1)).ne' he16_pos.ne']
    dsimp [x0] at h16; linarith
  rw [heq]
  have hγ_pos : 0 < γ := lt_of_lt_of_le gammaStar_pos hγ.1
  exact Real.log_le_log (neg_pos.mpr (Real.log_neg hγ_pos hγ.2))
    (neg_le_neg (Real.log_le_log gammaStar_pos hγ.1))

/-- Uniform lower bound `1 ≤ estC1 α γ` for all `α ∈ (0, 1)` and `γ ∈ [gammaStar, 1)`. -/
theorem one_le_estC1_of_gammaStar_le {α γ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hγ : γ ∈ Set.Ico gammaStar 1) :
    1 ≤ estC1 α γ := by
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le gammaStar_pos hγ.1, hγ.2⟩
  rw [← Real.log_nonneg_iff (estC1_pos hα.1 hα.2.ne hγ_Ioo)]
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hneg_logγ_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ_Ioo.1 hγ_Ioo.2)
  have habs : |α - 1| = 1 - α := by rw [abs_of_neg (sub_neg.mpr hα.2)]; ring
  have hD_log : Real.log (estD α γ) =
      ((1 - α) / 2) * (Real.log (Real.pi / Real.exp 1) + Real.log (1 - α) - Real.log α -
        Real.log (-Real.log γ)) := by
    rw [estD_def, habs]
    have hbase : Real.pi * (1 - α) / (-Real.exp 1 * α * Real.log γ) =
        (Real.pi / Real.exp 1) * (1 - α) / (α * (-Real.log γ)) := by ring
    have hbase_pos : 0 < Real.pi * (1 - α) / (-Real.exp 1 * α * Real.log γ) := by
      have : 0 < -Real.exp 1 * α * Real.log γ := by have := mul_pos (Real.exp_pos 1) hα.1; nlinarith
      exact div_pos (mul_pos Real.pi_pos h1mα) this
    rw [Real.log_rpow hbase_pos, hbase,
      Real.log_div (mul_pos (div_pos Real.pi_pos (Real.exp_pos 1)) h1mα).ne'
        (mul_pos hα.1 hneg_logγ_pos).ne',
      Real.log_mul (div_pos Real.pi_pos (Real.exp_pos 1)).ne' h1mα.ne',
      Real.log_mul hα.1.ne' hneg_logγ_pos.ne']
    ring
  have hC1_log : Real.log (estC1 α γ) =
      ((1 - α) / 2) * ((r2Fn α + 1 / (6 * α)) - Real.log (-Real.log γ)) := by
    rw [estC1_def, Real.log_mul (mul_pos (Real.sqrt_pos.mpr hα.1) (Real.exp_pos _)).ne'
      (estD_pos hα.1 hα.2.ne hγ_Ioo).ne',
      Real.log_mul (Real.sqrt_pos.mpr hα.1).ne' (Real.exp_pos _).ne',
      Real.sqrt_eq_rpow, Real.log_rpow hα.1, Real.log_exp, hD_log, r2Fn]
    field_simp [h1mα.ne', hα.1.ne']; ring
  rw [hC1_log]
  have hr2_ge := (log_neg_log_le_r2Fn_min hγ).trans (r2Fn_exp_neg_one_sixth_le hα)
  have hgap : 0 < 1 / (6 * α) := div_pos zero_lt_one (mul_pos (by norm_num) hα.1)
  exact mul_nonneg (div_nonneg h1mα.le zero_le_two) (by linarith)

/-- Uniform upper bound `estC2 α γ ≤ 1` for all `α > 1` and `γ ∈ [gammaStar, 1)`. -/
theorem estC2_le_one_of_gammaStar_le {α γ : ℝ} (hα : 1 < α) (hγ : γ ∈ Set.Ico gammaStar 1) :
    estC2 α γ ≤ 1 := by
  have hα_pos : 0 < α := by linarith
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le gammaStar_pos hγ.1, hγ.2⟩
  rw [← Real.log_nonpos_iff (estC2_pos hα_pos hα.ne' hγ_Ioo).le]
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα
  have hneg_logγ_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ_Ioo.1 hγ_Ioo.2)
  let β := α⁻¹
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hα_pos, inv_lt_one_of_one_lt₀ hα⟩
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  have hD_log : Real.log (estD α γ) =
      ((1 - β) / (2 * β)) * (Real.log (Real.pi / Real.exp 1) + Real.log (1 - β) -
        Real.log (-Real.log γ)) := by
    rw [estD_def, abs_of_pos hαm1]
    have hbase : Real.pi * (α - 1) / (-Real.exp 1 * α * Real.log γ) =
        (Real.pi / Real.exp 1) * (1 - β) / (-Real.log γ) := by
      dsimp [β]; field_simp [hα_pos.ne', (Real.exp_pos 1).ne', hneg_logγ_pos.ne']
    have hbase_pos : 0 < Real.pi * (α - 1) / (-Real.exp 1 * α * Real.log γ) := by
      have : 0 < -Real.exp 1 * α * Real.log γ := by
        have := mul_pos (Real.exp_pos 1) hα_pos; nlinarith
      exact div_pos (mul_pos Real.pi_pos hαm1) this
    have hexp_eq : (α - 1) / 2 = (1 - β) / (2 * β) := by dsimp [β]; field_simp [hα_pos.ne']
    rw [Real.log_rpow hbase_pos, hbase, hexp_eq,
      Real.log_div (mul_pos (div_pos Real.pi_pos (Real.exp_pos 1)) h1mβ).ne' hneg_logγ_pos.ne',
      Real.log_mul (div_pos Real.pi_pos (Real.exp_pos 1)).ne' h1mβ.ne']
  have hC2_log : Real.log (estC2 α γ) =
      -((1 - β) / (2 * β)) * (r2Fn β - Real.log (-Real.log γ)) := by
    rw [estC2_def, Real.log_div (mul_pos (Real.sqrt_pos.mpr hα_pos) (Real.exp_pos _)).ne'
      (estD_pos hα_pos hα.ne' hγ_Ioo).ne',
      Real.log_mul (Real.sqrt_pos.mpr hα_pos).ne' (Real.exp_pos _).ne',
      Real.sqrt_eq_rpow, Real.log_rpow hα_pos, Real.log_exp, hD_log, r2Fn]
    have hα_eq : α = β⁻¹ := (inv_inv α).symm
    rw [show Real.log α = -Real.log β by rw [hα_eq, Real.log_inv]]
    conv_lhs => rw [hα_eq]
    field_simp [hβ.1.ne', h1mβ.ne']; ring
  rw [hC2_log]
  have hr2_ge := (log_neg_log_le_r2Fn_min hγ).trans (r2Fn_exp_neg_one_sixth_le hβ)
  linarith [mul_nonneg (div_nonneg h1mβ.le (mul_nonneg two_pos.le hβ.1.le)) (sub_nonneg.mpr hr2_ge)]

end Papers.arxiv_2411_16913
