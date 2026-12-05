module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.MajorityPoly

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Asymmetric Cubic Majority Update Policy ($m = 3$, $p_B = 1$)

Explicit evaluation of the $m = 3$, $p_B = 1$ majority kernel $f_3(k)$ and cubic update polynomial
$g_3(x)$, factorization $g_3(x) - x = (1 - x) r(x)$ with residual quadratic $r(x)$, discriminant
and quadratic-root analysis across $p_R \in [0, 1]$, strict monotonicity on $[0, 1]$, the sharp
phase-transition trichotomy at $p_R = \sqrt{3} - 1$, counterexample at the unstable fixed point
$\alpha_2(p_R)$, and orbit convergence across all three regimes (`arXiv:2405.12418v1`).

## Main declarations

- Explicit kernel, cubic, derivative, and monotonicity formulas for $m = 3$, $p_B = 1$:
  `majorityKernel_three_one_zero`, `majorityKernel_three_one_one`, `majorityKernel_three_one_two`,
  `majorityKernel_three_one_three`, `majorityPoly_three_one_eq`, `deriv_majorityPoly_three_one`,
  `strictMonoOn_majorityPoly_three_one`.
- Residual quadratic $r(x)$, discriminant, and explicit roots $\alpha_1(p_R), \alpha_2(p_R)$:
  `asymmetricCubicResidual`, `asymmetricCubicResidual_def`, `asymmetricCubicResidual_zero`,
  `asymmetricCubicResidual_one`, `majorityPoly_three_one_sub_id`,
  `asymmetricCubicResidual_discriminant`, `asymmetricCubicRoot₁`, `asymmetricCubicRoot₁_def`,
  `asymmetricCubicRoot₂`, `asymmetricCubicRoot₂_def`, `asymmetricCubicRoot₁_one`,
  `asymmetricCubicRoot₂_one`, `asymmetricCubicRoot₁_of_eq`, `asymmetricCubicRoot₂_of_eq`,
  `asymmetricCubicResidual_eq_mul_roots`, `asymmetricCubicRoot₁_nonneg`,
  `asymmetricCubicRoot₁_pos`, `asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂`,
  `asymmetricCubicRoot₂_lt_one`.
- Fixed-point trichotomy on $[0, 1]$ at threshold $p_R = \sqrt{3} - 1$:
  `asymmetricCubicResidual_pos_of_lt`, `lt_majorityPoly_three_one_of_lt`,
  `fixedPts_majorityPoly_three_one_of_lt`, `le_majorityPoly_three_one_of_eq`,
  `lt_majorityPoly_three_one_of_eq_of_ne`, `fixedPts_majorityPoly_three_one_of_eq`,
  `critical_alpha_mem_Ioo_majorityPoly_three_one`, `majorityPoly_three_one_lt_of_mem_Ioo`,
  `lt_majorityPoly_three_one_of_mem_Ioo`, `fixedPts_majorityPoly_three_one_of_gt`,
  `exists_mem_Icc_asymmetricCubicResidual_eq_zero_iff`,
  `exists_mem_Ioo_asymmetricCubicResidual_eq_zero_iff`.
- Fixed-point limit counterexample and orbit convergence:
  `exists_supercritical_orbit_at_alpha2_not_tendsto_one`,
  `tendsto_orbit_majorityPoly_three_one_of_lt`,
  `tendsto_orbit_majorityPoly_three_one_of_eq`,
  `tendsto_orbit_majorityPoly_three_one_of_gt`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\label{sec:p_{B}=1}`: `majorityKernel_three_one_zero`, `majorityKernel_three_one_one`,
    `majorityKernel_three_one_two`, `majorityKernel_three_one_three`,
    `deriv_majorityPoly_three_one`, `strictMonoOn_majorityPoly_three_one`.
  - `\label{g_{3}(x)_p_{B}=1}`: `majorityPoly_three_one_eq`.
  - `\label{g_{3}(x)-x_factorized}`: `asymmetricCubicResidual`, `asymmetricCubicResidual_zero`,
    `asymmetricCubicResidual_one`, `majorityPoly_three_one_sub_id`.
  - `\label{quadratic_roots}`: `asymmetricCubicResidual_discriminant`, `asymmetricCubicRoot₁`,
    `asymmetricCubicRoot₂`, `asymmetricCubicResidual_eq_mul_roots`,
    `exists_mem_Icc_asymmetricCubicResidual_eq_zero_iff`,
    `exists_mem_Ioo_asymmetricCubicResidual_eq_zero_iff`.
  - `\label{thm:unequal}`: `fixedPts_majorityPoly_three_one_of_lt`,
    `fixedPts_majorityPoly_three_one_of_eq`, `critical_alpha_mem_Ioo_majorityPoly_three_one`,
    `fixedPts_majorityPoly_three_one_of_gt`, `asymmetricCubicRoot₁_nonneg`,
    `asymmetricCubicRoot₁_pos`, `asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂`,
    `asymmetricCubicRoot₂_lt_one`, `exists_supercritical_orbit_at_alpha2_not_tendsto_one`,
    `tendsto_orbit_majorityPoly_three_one_of_lt`, `tendsto_orbit_majorityPoly_three_one_of_eq`,
    `tendsto_orbit_majorityPoly_three_one_of_gt`.

## Formalization Notes

- `Fourth_draft.tex`, `\label{thm:unequal}` (`arXiv:2405.12418v1`, line 191):
  In the supercritical regime $p_R \in (\sqrt{3} - 1, 1)$ with interior fixed points
  $0 < \alpha_1(p_R) < \alpha_2(p_R) < 1$, the final clause states that $\pi = 1$ when
  $\pi_0 = \alpha_2$. Because $\alpha_2(p_R)$ is itself a fixed point of $g_3$ strictly smaller
  than $1$, the iterate sequence starting at $\pi_0 = \alpha_2(p_R)$ is constant at
  $\alpha_2(p_R)$ and therefore converges to $\alpha_2(p_R)$ rather than $1$
  (`exists_supercritical_orbit_at_alpha2_not_tendsto_one`). The repaired supercritical
  convergence theorem is `tendsto_orbit_majorityPoly_three_one_of_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### 1. Kernel Evaluations, Cubic Formula, Residual Quadratic, and Strict Monotonicity -/

/-- For $m = 3$ and $p_B = 1$, the majority kernel at $k = 0$ equals $\frac{1}{2}(1 - p_R)^3$. -/
theorem majorityKernel_three_one_zero (pR : unitInterval) :
    majorityKernel 3 1 pR 0 = (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 :=
  majorityKernel_zero 3 1 pR

/-- For $m = 3$ and $p_B = 1$, the majority kernel at $k = 1$ equals $1 - p_R$. -/
theorem majorityKernel_three_one_one (pR : unitInterval) :
    majorityKernel 3 1 pR 1 = 1 - (pR : ℝ) := by
  rw [majorityKernel_one_left]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one]
  rw [majorityTieWeight_of_lt (by decide), majorityTieWeight_self,
    majorityTieWeight_of_gt (by decide)]
  ring

/-- For $m = 3$ and $p_B = 1$, the majority kernel at $k = 2$ equals $1$. -/
theorem majorityKernel_three_one_two (pR : unitInterval) :
    majorityKernel 3 1 pR 2 = 1 := by
  rw [majorityKernel_one_left]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero,
    pow_one, one_mul, mul_one]
  rw [majorityTieWeight_of_lt (by decide), majorityTieWeight_of_lt (by decide)]
  ring

/-- For $m = 3$ and $p_B = 1$, the majority kernel at $k = 3$ equals $1$. -/
theorem majorityKernel_three_one_three (pR : unitInterval) :
    majorityKernel 3 1 pR 3 = 1 := by
  rw [majorityKernel_self]
  norm_num [Set.Icc.coe_one]

/-- Explicit cubic Bernstein expansion of $g_3(x)$ when $p_B = 1$:
$g_3(x) = \frac{1}{2}(1 - p_R)^3 (1 - x)^3 + 3(1 - p_R) x (1 - x)^2 + 3 x^2 (1 - x) + x^3$. -/
theorem majorityPoly_three_one_eq (pR : unitInterval) (x : ℝ) :
    majorityPoly 3 1 pR x =
      (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 * (1 - x) ^ 3 +
        3 * (1 - (pR : ℝ)) * x * (1 - x) ^ 2 +
        3 * x ^ 2 * (1 - x) + x ^ 3 := by
  rw [majorityPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : ((3 : ℕ).choose 0 : ℝ) = 1 := by norm_num
  have hc1 : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
  have hc2 : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  have hc3 : ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
  have hs0 : (3 - 0 : ℕ) = 3 := rfl
  have hs1 : (3 - 1 : ℕ) = 2 := rfl
  have hs2 : (3 - 2 : ℕ) = 1 := rfl
  have hs3 : (3 - 3 : ℕ) = 0 := rfl
  rw [hc0, hc1, hc2, hc3, hs0, hs1, hs2, hs3, majorityKernel_three_one_zero,
    majorityKernel_three_one_one, majorityKernel_three_one_two, majorityKernel_three_one_three]
  ring

/-- Residual quadratic polynomial $r(x)$ in the factorization $g_3(x) - x = (1 - x) r(x)$ when
$m = 3$ and $p_B = 1$:
$r(x) = \left(\frac{1}{2}(1 - p_R)^3 - 3(1 - p_R) + 2\right)x^2
+ \left(-(1 - p_R)^3 + 3(1 - p_R) - 1\right)x + \frac{1}{2}(1 - p_R)^3$. -/
noncomputable def asymmetricCubicResidual (pR : unitInterval) (x : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) * x ^ 2 +
    (-(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1) * x +
    (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3

/-- Definitional unfolding of `asymmetricCubicResidual`. -/
lemma asymmetricCubicResidual_def (pR : unitInterval) (x : ℝ) :
    asymmetricCubicResidual pR x =
      ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) * x ^ 2 +
        (-(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1) * x +
        (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 := rfl

/-- Evaluation of `asymmetricCubicResidual` at $x = 0$: $r(0) = \frac{1}{2}(1 - p_R)^3$. -/
@[simp, grind =]
theorem asymmetricCubicResidual_zero (pR : unitInterval) :
    asymmetricCubicResidual pR 0 = (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 := by
  rw [asymmetricCubicResidual_def]
  ring

/-- Evaluation of `asymmetricCubicResidual` at $x = 1$: $r(1) = 1$. -/
@[simp, grind =]
theorem asymmetricCubicResidual_one (pR : unitInterval) :
    asymmetricCubicResidual pR 1 = 1 := by
  rw [asymmetricCubicResidual_def]
  ring

/-- Factorization of $g_3(x) - x$ when $p_B = 1$:
$g_3(x) - x = (1 - x) r(x)$, where $r = \mathrm{asymmetricCubicResidual}\ p_R$. -/
theorem majorityPoly_three_one_sub_id (pR : unitInterval) (x : ℝ) :
    majorityPoly 3 1 pR x - x = (1 - x) * asymmetricCubicResidual pR x := by
  rw [majorityPoly_three_one_eq, asymmetricCubicResidual_def]
  ring

/-- Factored discriminant identity for `asymmetricCubicResidual`:
$(-(1 - p_R)^3 + 3(1 - p_R) - 1)^2 - ((1 - p_R)^3 - 6(1 - p_R) + 4)(1 - p_R)^3
= (2 p_R - 1)(p_R + 1 + \sqrt{3})(p_R - (\sqrt{3} - 1))$. -/
theorem asymmetricCubicResidual_discriminant (pR : unitInterval) :
    (-(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1) ^ 2 -
        ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) * (1 - (pR : ℝ)) ^ 3 =
      (2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
        ((pR : ℝ) - (Real.sqrt 3 - 1)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (-(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1) ^ 2 -
        ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) * (1 - (pR : ℝ)) ^ 3
      = (2 * (pR : ℝ) - 1) * (((pR : ℝ) + 1) ^ 2 - 3) := by ring
    _ = (2 * (pR : ℝ) - 1) * (((pR : ℝ) + 1) ^ 2 - Real.sqrt 3 ^ 2) := by rw [hsq]
    _ = (2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
          ((pR : ℝ) - (Real.sqrt 3 - 1)) := by ring

/-- First derivative of $g_3$ when $p_B = 1$:
$g'_3(x) = \frac{3}{2}(1 - p_R)(1 + 2 p_R - p_R^2)(1 - x)^2 + 6 p_R x (1 - x)$. -/
theorem deriv_majorityPoly_three_one (pR : unitInterval) (x : ℝ) :
    deriv (majorityPoly 3 1 pR) x =
      (3 / 2 : ℝ) * (1 - (pR : ℝ)) * (1 + 2 * (pR : ℝ) - (pR : ℝ) ^ 2) * (1 - x) ^ 2 +
        6 * (pR : ℝ) * x * (1 - x) := by
  rw [deriv_majorityPoly]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, majorityKernel_three_one_zero, majorityKernel_three_one_one,
    majorityKernel_three_one_two, majorityKernel_three_one_three]
  ring

/-- For all $p_R \in [0, 1]$, the cubic update polynomial $g_3$ with $p_B = 1$ is strictly
increasing on $[0, 1]$. -/
theorem strictMonoOn_majorityPoly_three_one (pR : unitInterval) :
    StrictMonoOn (majorityPoly 3 1 pR) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_majorityPoly 3 1 pR).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_majorityPoly_three_one]
  have hp0 : 0 ≤ (pR : ℝ) := pR.2.1
  have hp1 : (pR : ℝ) ≤ 1 := pR.2.2
  have h1p : 0 ≤ 1 - (pR : ℝ) := sub_nonneg.mpr hp1
  have hquad : 0 < 1 + 2 * (pR : ℝ) - (pR : ℝ) ^ 2 := by nlinarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · rw [← hp_zero]
    have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_pos h1x
    linarith
  · have ht1 : 0 ≤ (3 / 2 : ℝ) * (1 - (pR : ℝ)) * (1 + 2 * (pR : ℝ) - (pR : ℝ) ^ 2) *
        (1 - x) ^ 2 := by positivity
    have ht2 : 0 < 6 * (pR : ℝ) * x * (1 - x) := by positivity [hx.1]
    linarith

/-! ### 2. Explicit Quadratic Roots and Residual Factorization -/

private lemma five_thirds_lt_sqrt_three : (5 / 3 : ℝ) < Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma critical_alpha_mem_Ioo : (2 / 3 - 1 / Real.sqrt 3 : ℝ) ∈ Set.Ioo 0 1 := by
  have h53 := five_thirds_lt_sqrt_three
  have hpos : 0 < Real.sqrt 3 := by linarith
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one hpos
  have hlt : 1 / Real.sqrt 3 < 2 / 3 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma denom_factor_eq (pR : unitInterval) :
    (1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4 =
      (1 + (pR : ℝ)) * (Real.sqrt 3 + 2 - (pR : ℝ)) * ((pR : ℝ) - (2 - Real.sqrt 3)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4
      = (1 + (pR : ℝ)) * (3 - (2 - (pR : ℝ)) ^ 2) := by ring
    _ = (1 + (pR : ℝ)) * (Real.sqrt 3 ^ 2 - (2 - (pR : ℝ)) ^ 2) := by rw [hsq]
    _ = (1 + (pR : ℝ)) * (Real.sqrt 3 + 2 - (pR : ℝ)) *
          ((pR : ℝ) - (2 - Real.sqrt 3)) := by ring

private lemma denom_pos_of_gt {pR : unitInterval} (h : 2 - Real.sqrt 3 < (pR : ℝ)) :
    0 < (1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4 := by
  rw [denom_factor_eq]
  have h1 : 0 < 1 + (pR : ℝ) := by linarith [pR.2.1]
  have h2 : 0 < Real.sqrt 3 + 2 - (pR : ℝ) := by linarith [pR.2.2, five_thirds_lt_sqrt_three]
  have h3 : 0 < (pR : ℝ) - (2 - Real.sqrt 3) := sub_pos.mpr h
  positivity

private lemma denom_pos_of_ge {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    0 < (1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4 :=
  denom_pos_of_gt (by linarith [five_thirds_lt_sqrt_three])

private lemma radicand_nonneg_of_ge {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    0 ≤ (2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
      ((pR : ℝ) - (Real.sqrt 3 - 1)) := by
  have h1 : 0 < 2 * (pR : ℝ) - 1 := by linarith [five_thirds_lt_sqrt_three]
  have h2 : 0 < (pR : ℝ) + 1 + Real.sqrt 3 := by linarith [pR.2.1, five_thirds_lt_sqrt_three]
  have h3 : 0 ≤ (pR : ℝ) - (Real.sqrt 3 - 1) := sub_nonneg.mpr h
  positivity

private lemma radicand_pos_of_gt {pR : unitInterval} (h : Real.sqrt 3 - 1 < (pR : ℝ)) :
    0 < (2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
      ((pR : ℝ) - (Real.sqrt 3 - 1)) := by
  have h1 : 0 < 2 * (pR : ℝ) - 1 := by linarith [five_thirds_lt_sqrt_three]
  have h2 : 0 < (pR : ℝ) + 1 + Real.sqrt 3 := by linarith [pR.2.1, five_thirds_lt_sqrt_three]
  have h3 : 0 < (pR : ℝ) - (Real.sqrt 3 - 1) := sub_pos.mpr h
  positivity

/-- Smaller quadratic root $\alpha_1(p_R)$ of `asymmetricCubicResidual pR` for
$p_R \in [\sqrt{3} - 1, 1]$:
$$\alpha_1(p_R) = \frac{(1 - p_R)^3 - 3(1 - p_R) + 1
  - \sqrt{(2p_R - 1)(p_R + 1 + \sqrt{3})(p_R - (\sqrt{3} - 1))}}{(1 - p_R)^3 - 6(1 - p_R) + 4}.$$ -/
noncomputable def asymmetricCubicRoot₁ (pR : unitInterval) : ℝ :=
  ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 -
    Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
      ((pR : ℝ) - (Real.sqrt 3 - 1)))) /
    ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4)

/-- Definitional unfolding of `asymmetricCubicRoot₁`. -/
lemma asymmetricCubicRoot₁_def (pR : unitInterval) :
    asymmetricCubicRoot₁ pR =
      ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 -
        Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
          ((pR : ℝ) - (Real.sqrt 3 - 1)))) /
        ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := rfl

/-- Larger quadratic root $\alpha_2(p_R)$ of `asymmetricCubicResidual pR` for
$p_R \in [\sqrt{3} - 1, 1]$:
$$\alpha_2(p_R) = \frac{(1 - p_R)^3 - 3(1 - p_R) + 1
  + \sqrt{(2p_R - 1)(p_R + 1 + \sqrt{3})(p_R - (\sqrt{3} - 1))}}{(1 - p_R)^3 - 6(1 - p_R) + 4}.$$ -/
noncomputable def asymmetricCubicRoot₂ (pR : unitInterval) : ℝ :=
  ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 +
    Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
      ((pR : ℝ) - (Real.sqrt 3 - 1)))) /
    ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4)

/-- Definitional unfolding of `asymmetricCubicRoot₂`. -/
lemma asymmetricCubicRoot₂_def (pR : unitInterval) :
    asymmetricCubicRoot₂ pR =
      ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 +
        Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
          ((pR : ℝ) - (Real.sqrt 3 - 1)))) /
        ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := rfl

private lemma one_radicand_eq_one :
    (2 * (1 : ℝ) - 1) * ((1 : ℝ) + 1 + Real.sqrt 3) * ((1 : ℝ) - (Real.sqrt 3 - 1)) = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (2 * (1 : ℝ) - 1) * ((1 : ℝ) + 1 + Real.sqrt 3) * ((1 : ℝ) - (Real.sqrt 3 - 1))
      = 4 - Real.sqrt 3 ^ 2 := by ring
    _ = 1 := by rw [hsq]; norm_num

/-- At $p_R = 1$, the smaller root $\alpha_1(1)$ equals $0$. -/
@[simp, grind =]
theorem asymmetricCubicRoot₁_one : asymmetricCubicRoot₁ 1 = 0 := by
  rw [asymmetricCubicRoot₁_def]
  simp only [Set.Icc.coe_one, one_radicand_eq_one, Real.sqrt_one]
  norm_num

/-- At $p_R = 1$, the larger root $\alpha_2(1)$ equals $1 / 2$. -/
@[simp, grind =]
theorem asymmetricCubicRoot₂_one : asymmetricCubicRoot₂ 1 = 1 / 2 := by
  rw [asymmetricCubicRoot₂_def]
  simp only [Set.Icc.coe_one, one_radicand_eq_one, Real.sqrt_one]
  norm_num

private lemma critical_ratio_eq :
    ((1 - (Real.sqrt 3 - 1)) ^ 3 - 3 * (1 - (Real.sqrt 3 - 1)) + 1) /
      ((1 - (Real.sqrt 3 - 1)) ^ 3 - 6 * (1 - (Real.sqrt 3 - 1)) + 4) =
      2 / 3 - 1 / Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h53 := five_thirds_lt_sqrt_three
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hnum : (1 - (Real.sqrt 3 - 1)) ^ 3 - 3 * (1 - (Real.sqrt 3 - 1)) + 1 =
      21 - 12 * Real.sqrt 3 := by
    calc
      (1 - (Real.sqrt 3 - 1)) ^ 3 - 3 * (1 - (Real.sqrt 3 - 1)) + 1
        = (3 + 6 * Real.sqrt 3 ^ 2) - (9 + Real.sqrt 3 ^ 2) * Real.sqrt 3 := by ring
      _ = 21 - 12 * Real.sqrt 3 := by rw [hsq]; ring
  have hden : (1 - (Real.sqrt 3 - 1)) ^ 3 - 6 * (1 - (Real.sqrt 3 - 1)) + 4 =
      18 - 9 * Real.sqrt 3 := by
    calc
      (1 - (Real.sqrt 3 - 1)) ^ 3 - 6 * (1 - (Real.sqrt 3 - 1)) + 4
        = 6 * Real.sqrt 3 ^ 2 - (Real.sqrt 3 ^ 2 + 6) * Real.sqrt 3 := by ring
      _ = 18 - 9 * Real.sqrt 3 := by rw [hsq]; ring
  have hden_ne : (18 - 9 * Real.sqrt 3 : ℝ) ≠ 0 := by
    linarith [sqrt_three_lt_two]
  rw [hnum, hden, div_eq_iff hden_ne]
  field_simp [hs3_pos.ne']
  nlinarith [hsq]

/-- At the critical threshold $p_R = \sqrt{3} - 1$, $\alpha_1(p_R) = 2 / 3 - 1 / \sqrt{3}$. -/
theorem asymmetricCubicRoot₁_of_eq {pR : unitInterval} (h : (pR : ℝ) = Real.sqrt 3 - 1) :
    asymmetricCubicRoot₁ pR = 2 / 3 - 1 / Real.sqrt 3 := by
  rw [asymmetricCubicRoot₁_def, h, sub_self, mul_zero, Real.sqrt_zero, sub_zero]
  exact critical_ratio_eq

/-- At the critical threshold $p_R = \sqrt{3} - 1$, $\alpha_2(p_R) = 2 / 3 - 1 / \sqrt{3}$. -/
theorem asymmetricCubicRoot₂_of_eq {pR : unitInterval} (h : (pR : ℝ) = Real.sqrt 3 - 1) :
    asymmetricCubicRoot₂ pR = 2 / 3 - 1 / Real.sqrt 3 := by
  rw [asymmetricCubicRoot₂_def, h, sub_self, mul_zero, Real.sqrt_zero, add_zero]
  exact critical_ratio_eq

/-- For $p_R \ge \sqrt{3} - 1$, the residual quadratic factors over $\mathbb{R}$ as
$r(x) = \left(\frac{1}{2}(1 - p_R)^3 - 3(1 - p_R) + 2\right)
  (x - \alpha_1(p_R))(x - \alpha_2(p_R))$. -/
theorem asymmetricCubicResidual_eq_mul_roots {pR : unitInterval}
    (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) (x : ℝ) :
    asymmetricCubicResidual pR x =
      ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        (x - asymmetricCubicRoot₁ pR) * (x - asymmetricCubicRoot₂ pR) := by
  let d : ℝ := (1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4
  let b : ℝ := -(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1
  let s : ℝ := Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
    ((pR : ℝ) - (Real.sqrt 3 - 1)))
  have hden_ne : d ≠ 0 := (denom_pos_of_ge h).ne'
  have hr1 : d * asymmetricCubicRoot₁ pR = -b - s := by
    rw [asymmetricCubicRoot₁_def]
    dsimp [d, b, s]
    have hnum : (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 = -(-(1 - (pR : ℝ)) ^ 3 +
        3 * (1 - (pR : ℝ)) - 1) := by ring
    rw [hnum]
    exact mul_div_cancel₀ _ hden_ne
  have hr2 : d * asymmetricCubicRoot₂ pR = -b + s := by
    rw [asymmetricCubicRoot₂_def]
    dsimp [d, b, s]
    have hnum : (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1 = -(-(1 - (pR : ℝ)) ^ 3 +
        3 * (1 - (pR : ℝ)) - 1) := by ring
    rw [hnum]
    exact mul_div_cancel₀ _ hden_ne
  have hsq_rad : s ^ 2 = b ^ 2 - d * (1 - (pR : ℝ)) ^ 3 := by
    dsimp [s, b, d]
    rw [Real.sq_sqrt (radicand_nonneg_of_ge h), asymmetricCubicResidual_discriminant]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hden_ne) ?_
  rw [asymmetricCubicResidual_def]
  have hd_eq : 2 * ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) = d := by
    dsimp [d]; ring
  calc
    2 * d * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) * x ^ 2 +
        (-(1 - (pR : ℝ)) ^ 3 + 3 * (1 - (pR : ℝ)) - 1) * x + (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3)
      = (d * x + b) ^ 2 - (b ^ 2 - d * (1 - (pR : ℝ)) ^ 3) := by dsimp [d, b]; ring
    _ = (d * x + b) ^ 2 - s ^ 2 := by rw [hsq_rad]
    _ = (d * x - (-b - s)) * (d * x - (-b + s)) := by ring
    _ = (d * x - d * asymmetricCubicRoot₁ pR) * (d * x - d * asymmetricCubicRoot₂ pR) := by
          rw [hr1, hr2]
    _ = 2 * ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) * d *
          (x - asymmetricCubicRoot₁ pR) * (x - asymmetricCubicRoot₂ pR) := by
          rw [hd_eq]; ring
    _ = 2 * d * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
          (x - asymmetricCubicRoot₁ pR) * (x - asymmetricCubicRoot₂ pR)) := by ring

/-- For $p_R \ge \sqrt{3} - 1$, $\alpha_1(p_R)$ is a root of `asymmetricCubicResidual pR`. -/
theorem asymmetricCubicResidual_apply_root₁ {pR : unitInterval}
    (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicResidual pR (asymmetricCubicRoot₁ pR) = 0 := by
  rw [asymmetricCubicResidual_eq_mul_roots h]
  ring

/-- For $p_R \ge \sqrt{3} - 1$, $\alpha_2(p_R)$ is a root of `asymmetricCubicResidual pR`. -/
theorem asymmetricCubicResidual_apply_root₂ {pR : unitInterval}
    (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicResidual pR (asymmetricCubicRoot₂ pR) = 0 := by
  rw [asymmetricCubicResidual_eq_mul_roots h]
  ring

/-- For $p_R \ge \sqrt{3} - 1$, the two quadratic roots satisfy
$\alpha_1(p_R) \le \alpha_2(p_R)$. -/
theorem asymmetricCubicRoot₁_le_asymmetricCubicRoot₂ {pR : unitInterval}
    (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₁ pR ≤ asymmetricCubicRoot₂ pR := by
  rw [asymmetricCubicRoot₁_def, asymmetricCubicRoot₂_def]
  refine div_le_div_of_nonneg_right ?_ (denom_pos_of_ge h).le
  linarith [Real.sqrt_nonneg ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
    ((pR : ℝ) - (Real.sqrt 3 - 1)))]

/-- For $p_R > \sqrt{3} - 1$, the two quadratic roots satisfy the strict inequality
$\alpha_1(p_R) < \alpha_2(p_R)$. -/
theorem asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ {pR : unitInterval}
    (h : Real.sqrt 3 - 1 < (pR : ℝ)) :
    asymmetricCubicRoot₁ pR < asymmetricCubicRoot₂ pR := by
  rw [asymmetricCubicRoot₁_def, asymmetricCubicRoot₂_def]
  refine div_lt_div_of_pos_right ?_ (denom_pos_of_ge h.le)
  have hs : 0 < Real.sqrt ((2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
      ((pR : ℝ) - (Real.sqrt 3 - 1))) :=
    Real.sqrt_pos.mpr (radicand_pos_of_gt h)
  linarith

private lemma vieta_sum_roots {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₁ pR + asymmetricCubicRoot₂ pR =
      (2 * ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1)) /
        ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := by
  have hden_ne := (denom_pos_of_ge h).ne'
  rw [asymmetricCubicRoot₁_def, asymmetricCubicRoot₂_def]
  field_simp [hden_ne]
  ring

private lemma vieta_prod_roots {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₁ pR * asymmetricCubicRoot₂ pR =
      (1 - (pR : ℝ)) ^ 3 / ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := by
  have h0 := asymmetricCubicResidual_eq_mul_roots h 0
  rw [asymmetricCubicResidual_zero] at h0
  have hden_pos := denom_pos_of_ge h
  rw [eq_div_iff hden_pos.ne']
  linear_combination -2 * h0

/-- For $p_R \ge \sqrt{3} - 1$, the larger root $\alpha_2(p_R)$ is strictly positive. -/
theorem asymmetricCubicRoot₂_pos {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    0 < asymmetricCubicRoot₂ pR := by
  have hsum_pos : 0 < asymmetricCubicRoot₁ pR + asymmetricCubicRoot₂ pR := by
    rw [vieta_sum_roots h]
    refine div_pos ?_ (denom_pos_of_ge h)
    have hq_lt : 1 - (pR : ℝ) < 1 / 3 := by linarith [five_thirds_lt_sqrt_three]
    have hq_nonneg : 0 ≤ 1 - (pR : ℝ) := sub_nonneg.mpr pR.2.2
    have hq3 : 0 ≤ (1 - (pR : ℝ)) ^ 3 := pow_nonneg hq_nonneg 3
    linarith
  linarith [asymmetricCubicRoot₁_le_asymmetricCubicRoot₂ h]

/-- For $p_R \ge \sqrt{3} - 1$, the smaller root $\alpha_1(p_R)$ is nonnegative. -/
theorem asymmetricCubicRoot₁_nonneg {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    0 ≤ asymmetricCubicRoot₁ pR := by
  have hprod : 0 ≤ asymmetricCubicRoot₁ pR * asymmetricCubicRoot₂ pR := by
    rw [vieta_prod_roots h]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr pR.2.2) 3) (denom_pos_of_ge h).le
  exact nonneg_of_mul_nonneg_left hprod (asymmetricCubicRoot₂_pos h)

/-- For $p_R \in [\sqrt{3} - 1, 1)$, the smaller root $\alpha_1(p_R)$ is strictly positive. -/
theorem asymmetricCubicRoot₁_pos {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ))
    (hlt : (pR : ℝ) < 1) :
    0 < asymmetricCubicRoot₁ pR := by
  have hprod : 0 < asymmetricCubicRoot₁ pR * asymmetricCubicRoot₂ pR := by
    rw [vieta_prod_roots h]
    exact div_pos (pow_pos (sub_pos.mpr hlt) 3) (denom_pos_of_ge h)
  exact pos_of_mul_pos_left hprod (asymmetricCubicRoot₂_pos h).le

/-- For $p_R \ge \sqrt{3} - 1$, the larger root $\alpha_2(p_R)$ is strictly less than $1$. -/
theorem asymmetricCubicRoot₂_lt_one {pR : unitInterval} (h : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₂ pR < 1 := by
  have hden_pos := denom_pos_of_ge h
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 := by linarith
  have hr1 := asymmetricCubicResidual_eq_mul_roots h 1
  rw [asymmetricCubicResidual_one] at hr1
  have hprod_pos : 0 < (1 - asymmetricCubicRoot₁ pR) * (1 - asymmetricCubicRoot₂ pR) := by
    have hmul : ((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        ((1 - asymmetricCubicRoot₁ pR) * (1 - asymmetricCubicRoot₂ pR)) = 1 := by
      linarith [hr1]
    nlinarith
  have hsum_one_sub :
      (1 - asymmetricCubicRoot₁ pR) + (1 - asymmetricCubicRoot₂ pR) =
        (6 * (pR : ℝ)) / ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := by
    have hvs := vieta_sum_roots h
    have hlin : 2 - (asymmetricCubicRoot₁ pR + asymmetricCubicRoot₂ pR) =
        2 - (2 * ((1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 1)) /
          ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := by rw [hvs]
    calc
      (1 - asymmetricCubicRoot₁ pR) + (1 - asymmetricCubicRoot₂ pR)
        = 2 - (asymmetricCubicRoot₁ pR + asymmetricCubicRoot₂ pR) := by ring
      _ = (6 * (pR : ℝ)) / ((1 - (pR : ℝ)) ^ 3 - 6 * (1 - (pR : ℝ)) + 4) := by
          rw [hlin, eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
          ring
  have hsum_pos : 0 < (1 - asymmetricCubicRoot₁ pR) + (1 - asymmetricCubicRoot₂ pR) := by
    rw [hsum_one_sub]
    refine div_pos ?_ hden_pos
    linarith [five_thirds_lt_sqrt_three]
  by_contra hnot
  push Not at hnot
  have hu2_nonpos : 1 - asymmetricCubicRoot₂ pR ≤ 0 := by linarith
  have hu1_pos : 0 < 1 - asymmetricCubicRoot₁ pR := by linarith
  nlinarith

/-- At the critical threshold $p_R = \sqrt{3} - 1$, the double root $\alpha_1(p_R)$ lies strictly
inside $(0, 1)$. -/
theorem asymmetricCubicRoot₁_mem_Ioo_of_eq {pR : unitInterval}
    (h : (pR : ℝ) = Real.sqrt 3 - 1) :
    asymmetricCubicRoot₁ pR ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [asymmetricCubicRoot₁_of_eq h]
  exact critical_alpha_mem_Ioo

/-! ### 3. Sharp Fixed-Point Trichotomy on $[0, 1]$ -/

/-- In the subcritical regime $p_R < \sqrt{3} - 1$, the residual quadratic $r(x)$ is strictly
positive on $[0, 1]$. -/
theorem asymmetricCubicResidual_pos_of_lt {pR : unitInterval} (h : (pR : ℝ) < Real.sqrt 3 - 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < asymmetricCubicResidual pR x := by
  let q : ℝ := 1 - (pR : ℝ)
  let a : ℝ := (1 / 2 : ℝ) * q ^ 3 - 3 * q + 2
  let b : ℝ := -q ^ 3 + 3 * q - 1
  let c : ℝ := (1 / 2 : ℝ) * q ^ 3
  have hq_pos : 0 < q := by dsimp [q]; linarith [sqrt_three_lt_two]
  have hq_le : q ≤ 1 := by dsimp [q]; linarith [pR.2.1]
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hr_eq : asymmetricCubicResidual pR x = a * x ^ 2 + b * x + c := by
    rw [asymmetricCubicResidual_def]
  rcases le_or_gt a 0 with ha_nonpos | ha_pos
  · have hconc : asymmetricCubicResidual pR x = (1 - x) * c + x * 1 - a * x * (1 - x) := by
      rw [hr_eq]
      dsimp [a, b, c]
      ring
    rw [hconc]
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hprod_nonneg : 0 ≤ -a * x * (1 - x) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr ha_nonpos) hx.1) hx1
    have hconv_pos : 0 < (1 - x) * c + x * 1 := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · linarith
      · have hxc : 0 ≤ (1 - x) * c := mul_nonneg hx1 hc_pos.le
        linarith
    linarith
  · rcases le_or_gt (pR : ℝ) (1 / 2) with hp_half | hp_half
    · have hq_half : 1 / 2 ≤ q := by dsimp [q]; linarith
      have hb_id : b = 3 / 8 + (q - 1 / 2) * (11 / 4 - (1 / 2 : ℝ) * q - q ^ 2) := by
        dsimp [b]; ring
      have hb_pos : 0 < b := by
        rw [hb_id]
        have hfac : 0 ≤ (q - 1 / 2) * (11 / 4 - (1 / 2 : ℝ) * q - q ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      rw [hr_eq]
      have hax : 0 ≤ a * x ^ 2 := mul_nonneg ha_pos.le (sq_nonneg x)
      have hbx : 0 ≤ b * x := mul_nonneg hb_pos.le hx.1
      linarith
    · have hdisc : b ^ 2 - 4 * a * c =
          (2 * (pR : ℝ) - 1) * ((pR : ℝ) + 1 + Real.sqrt 3) *
            ((pR : ℝ) - (Real.sqrt 3 - 1)) := by
        have hd := asymmetricCubicResidual_discriminant pR
        dsimp [a, b, c, q]
        linear_combination hd
      have hdisc_neg : b ^ 2 - 4 * a * c < 0 := by
        rw [hdisc]
        have hf1 : 0 < 2 * (pR : ℝ) - 1 := by linarith
        have hf2 : 0 < (pR : ℝ) + 1 + Real.sqrt 3 := by
          linarith [pR.2.1, five_thirds_lt_sqrt_three]
        have hf3 : (pR : ℝ) - (Real.sqrt 3 - 1) < 0 := sub_neg.mpr h
        exact mul_neg_of_pos_of_neg (mul_pos hf1 hf2) hf3
      have hsq_id : 4 * a * asymmetricCubicResidual pR x =
          (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
        rw [hr_eq]
        ring
      have h4ar_pos : 0 < 4 * a * asymmetricCubicResidual pR x := by
        rw [hsq_id]
        nlinarith [sq_nonneg (2 * a * x + b)]
      nlinarith

/-- In the subcritical regime $p_R < \sqrt{3} - 1$, $x < g_3(x)$ for every $x \in [0, 1)$. -/
theorem lt_majorityPoly_three_one_of_lt {pR : unitInterval} (h : (pR : ℝ) < Real.sqrt 3 - 1)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x < majorityPoly 3 1 pR x := by
  have hsub := majorityPoly_three_one_sub_id pR x
  have hr := asymmetricCubicResidual_pos_of_lt h ⟨hx.1, hx.2.le⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hpos : 0 < (1 - x) * asymmetricCubicResidual pR x := mul_pos h1x hr
  linarith

/-- Subcritical fixed-point characterization ($p_R < \sqrt{3} - 1$): the unique fixed point of
$g_3$ in $[0, 1]$ when $p_B = 1$ is $1$. -/
theorem fixedPts_majorityPoly_three_one_of_lt {pR : unitInterval}
    (h : (pR : ℝ) < Real.sqrt 3 - 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} = {1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hfix⟩
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · rfl
    · exact absurd hfix (lt_majorityPoly_three_one_of_lt h ⟨hx0, hlt⟩).ne'
  · rintro rfl
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [majorityPoly_eval_one]
    norm_num [Set.Icc.coe_one]

/-- At the critical threshold $p_R = \sqrt{3} - 1$, the curve $y = g_3(x)$ lies weakly above
$y = x$ throughout $[0, 1]$. -/
theorem le_majorityPoly_three_one_of_eq {pR : unitInterval} (h : (pR : ℝ) = Real.sqrt 3 - 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ majorityPoly 3 1 pR x := by
  have hsub := majorityPoly_three_one_sub_id pR x
  rw [asymmetricCubicResidual_eq_mul_roots h.ge, asymmetricCubicRoot₁_of_eq h,
    asymmetricCubicRoot₂_of_eq h] at hsub
  have hden_pos := denom_pos_of_ge h.ge
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 := by linarith
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hsub' : majorityPoly 3 1 pR x - x =
      (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        ((x - (2 / 3 - 1 / Real.sqrt 3)) * (x - (2 / 3 - 1 / Real.sqrt 3)))) := by
    linarith [hsub]
  have hprod :
      0 ≤ (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        ((x - (2 / 3 - 1 / Real.sqrt 3)) * (x - (2 / 3 - 1 / Real.sqrt 3)))) :=
    mul_nonneg h1x (mul_nonneg ha_pos.le (mul_self_nonneg _))
  linarith

/-- At the critical threshold $p_R = \sqrt{3} - 1$, $x < g_3(x)$ for every
$x \in [0, 1) \setminus \{2 / 3 - 1 / \sqrt{3}\}$. -/
theorem lt_majorityPoly_three_one_of_eq_of_ne {pR : unitInterval}
    (h : (pR : ℝ) = Real.sqrt 3 - 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hne : x ≠ 2 / 3 - 1 / Real.sqrt 3) :
    x < majorityPoly 3 1 pR x := by
  have hsub := majorityPoly_three_one_sub_id pR x
  rw [asymmetricCubicResidual_eq_mul_roots h.ge, asymmetricCubicRoot₁_of_eq h,
    asymmetricCubicRoot₂_of_eq h] at hsub
  have hden_pos := denom_pos_of_ge h.ge
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hsq_pos : 0 < (x - (2 / 3 - 1 / Real.sqrt 3)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod : 0 < (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
      (x - (2 / 3 - 1 / Real.sqrt 3)) ^ 2) :=
    mul_pos h1x (mul_pos ha_pos hsq_pos)
  have hsub' : majorityPoly 3 1 pR x - x =
      (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        (x - (2 / 3 - 1 / Real.sqrt 3)) ^ 2) := by
    rw [hsub]
    ring
  linarith

/-- Critical fixed-point characterization ($p_R = \sqrt{3} - 1$): the set of fixed points of $g_3$
in $[0, 1]$ when $p_B = 1$ is $\{2 / 3 - 1 / \sqrt{3}, 1\}$. -/
theorem fixedPts_majorityPoly_three_one_of_eq {pR : unitInterval}
    (h : (pR : ℝ) = Real.sqrt 3 - 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} =
      {2 / 3 - 1 / Real.sqrt 3, 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hfix⟩
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact .inr rfl
    · by_contra hnot
      push Not at hnot
      exact (lt_majorityPoly_three_one_of_eq_of_ne h ⟨hx0, hlt⟩ hnot.1).ne' hfix
  · rintro (rfl | rfl)
    · have hmem := critical_alpha_mem_Ioo
      refine ⟨⟨hmem.1.le, hmem.2.le⟩, ?_⟩
      have hsub := majorityPoly_three_one_sub_id pR (asymmetricCubicRoot₁ pR)
      rw [asymmetricCubicResidual_apply_root₁ h.ge, mul_zero] at hsub
      have hfix1 : majorityPoly 3 1 pR (asymmetricCubicRoot₁ pR) = asymmetricCubicRoot₁ pR :=
        sub_eq_zero.mp hsub
      rwa [asymmetricCubicRoot₁_of_eq h] at hfix1
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [majorityPoly_eval_one]
      norm_num [Set.Icc.coe_one]

/-- At the critical threshold $p_R = \sqrt{3} - 1$, the non-unit fixed point
$\alpha = 2 / 3 - 1 / \sqrt{3}$ of $g_3$ lies strictly inside $(0, 1)$ (and in particular is
distinct from $1$). -/
theorem critical_alpha_mem_Ioo_majorityPoly_three_one {pR : unitInterval}
    (h : (pR : ℝ) = Real.sqrt 3 - 1) :
    (2 / 3 - 1 / Real.sqrt 3 : ℝ) ∈ Set.Ioo 0 1 ∧
      majorityPoly 3 1 pR (2 / 3 - 1 / Real.sqrt 3) = 2 / 3 - 1 / Real.sqrt 3 := by
  have hmem := critical_alpha_mem_Ioo
  have hfix : (2 / 3 - 1 / Real.sqrt 3 : ℝ) ∈
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} := by
    rw [fixedPts_majorityPoly_three_one_of_eq h]
    exact .inl rfl
  exact ⟨hmem, hfix.2⟩

/-- In the supercritical regime $p_R > \sqrt{3} - 1$, $g_3(x) < x$ for every
$x \in (\alpha_1(p_R), \alpha_2(p_R))$. -/
theorem majorityPoly_three_one_lt_of_mem_Ioo {pR : unitInterval}
    (h : Real.sqrt 3 - 1 < (pR : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Ioo (asymmetricCubicRoot₁ pR) (asymmetricCubicRoot₂ pR)) :
    majorityPoly 3 1 pR x < x := by
  have hsub := majorityPoly_three_one_sub_id pR x
  rw [asymmetricCubicResidual_eq_mul_roots h.le] at hsub
  have hden_pos := denom_pos_of_ge h.le
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 := by linarith
  have hα2_lt1 := asymmetricCubicRoot₂_lt_one h.le
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hx1 : 0 < x - asymmetricCubicRoot₁ pR := sub_pos.mpr hx.1
  have hx2 : x - asymmetricCubicRoot₂ pR < 0 := sub_neg.mpr hx.2
  have hpos_left : 0 < (1 - x) *
      (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        (x - asymmetricCubicRoot₁ pR)) :=
    mul_pos h1x (mul_pos ha_pos hx1)
  have hneg : (1 - x) *
      (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        (x - asymmetricCubicRoot₁ pR)) * (x - asymmetricCubicRoot₂ pR) < 0 :=
    mul_neg_of_pos_of_neg hpos_left hx2
  have hassoc : (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
      (x - asymmetricCubicRoot₁ pR) * (x - asymmetricCubicRoot₂ pR)) =
      (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
        (x - asymmetricCubicRoot₁ pR)) * (x - asymmetricCubicRoot₂ pR) := by ring
  linarith

/-- In the supercritical regime $p_R > \sqrt{3} - 1$, $x < g_3(x)$ for every
$x \in (\alpha_2(p_R), 1)$. -/
theorem lt_majorityPoly_three_one_of_mem_Ioo {pR : unitInterval}
    (h : Real.sqrt 3 - 1 < (pR : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Ioo (asymmetricCubicRoot₂ pR) 1) :
    x < majorityPoly 3 1 pR x := by
  have hsub := majorityPoly_three_one_sub_id pR x
  rw [asymmetricCubicResidual_eq_mul_roots h.le] at hsub
  have hden_pos := denom_pos_of_ge h.le
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 := by linarith
  have hα12 := asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ h
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < x - asymmetricCubicRoot₁ pR := by linarith [hx.1]
  have hx2 : 0 < x - asymmetricCubicRoot₂ pR := sub_pos.mpr hx.1
  have hpos : 0 < (1 - x) * (((1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2) *
      (x - asymmetricCubicRoot₁ pR) * (x - asymmetricCubicRoot₂ pR)) :=
    mul_pos h1x (mul_pos (mul_pos ha_pos hx1) hx2)
  linarith

/-- Supercritical fixed-point characterization ($p_R > \sqrt{3} - 1$): the set of fixed points of
$g_3$ in $[0, 1]$ when $p_B = 1$ is $\{\alpha_1(p_R), \alpha_2(p_R), 1\}$. -/
theorem fixedPts_majorityPoly_three_one_of_gt {pR : unitInterval}
    (h : Real.sqrt 3 - 1 < (pR : ℝ)) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} =
      {asymmetricCubicRoot₁ pR, asymmetricCubicRoot₂ pR, 1} := by
  have hden_pos := denom_pos_of_ge h.le
  have ha_ne : (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 3 - 3 * (1 - (pR : ℝ)) + 2 ≠ 0 := by linarith
  have hα1_nonneg := asymmetricCubicRoot₁_nonneg h.le
  have hα12 := asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ h
  have hα2_lt1 := asymmetricCubicRoot₂_lt_one h.le
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hfix⟩
    have hsub := majorityPoly_three_one_sub_id pR x
    rw [hfix, sub_self, asymmetricCubicResidual_eq_mul_roots h.le] at hsub
    rcases mul_eq_zero.mp hsub.symm with h1x | hr
    · exact .inr (.inr (by linarith))
    · rcases mul_eq_zero.mp hr with hr1 | hx2
      · rcases mul_eq_zero.mp hr1 with ha0 | hx1
        · exact absurd ha0 ha_ne
        · exact .inl (sub_eq_zero.mp hx1)
      · exact .inr (.inl (sub_eq_zero.mp hx2))
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨hα1_nonneg, (hα12.trans hα2_lt1).le⟩, ?_⟩
      have hsub := majorityPoly_three_one_sub_id pR (asymmetricCubicRoot₁ pR)
      rw [asymmetricCubicResidual_apply_root₁ h.le, mul_zero] at hsub
      linarith
    · refine ⟨⟨(asymmetricCubicRoot₂_pos h.le).le, hα2_lt1.le⟩, ?_⟩
      have hsub := majorityPoly_three_one_sub_id pR (asymmetricCubicRoot₂ pR)
      rw [asymmetricCubicResidual_apply_root₂ h.le, mul_zero] at hsub
      linarith
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [majorityPoly_eval_one]
      norm_num [Set.Icc.coe_one]

/-- Necessary and sufficient condition on $p_R \in [0, 1]$ for `asymmetricCubicResidual pR` to have
a root in $[0, 1]$: a root exists in $[0, 1]$ if and only if $p_R \ge \sqrt{3} - 1$. -/
theorem exists_mem_Icc_asymmetricCubicResidual_eq_zero_iff (pR : unitInterval) :
    (∃ x ∈ Set.Icc (0 : ℝ) 1, asymmetricCubicResidual pR x = 0) ↔
      Real.sqrt 3 - 1 ≤ (pR : ℝ) := by
  constructor
  · rintro ⟨x, hx, h0⟩
    by_contra hlt
    push Not at hlt
    exact (asymmetricCubicResidual_pos_of_lt hlt hx).ne' h0
  · intro hge
    exact ⟨asymmetricCubicRoot₂ pR,
      ⟨(asymmetricCubicRoot₂_pos hge).le, (asymmetricCubicRoot₂_lt_one hge).le⟩,
      asymmetricCubicResidual_apply_root₂ hge⟩

/-- Necessary and sufficient condition on $p_R \in [0, 1]$ for `asymmetricCubicResidual pR` to have
a root in the open interval $(0, 1)$: a root exists in $(0, 1)$ if and only if
$p_R \ge \sqrt{3} - 1$. -/
theorem exists_mem_Ioo_asymmetricCubicResidual_eq_zero_iff (pR : unitInterval) :
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, asymmetricCubicResidual pR x = 0) ↔
      Real.sqrt 3 - 1 ≤ (pR : ℝ) := by
  constructor
  · rintro ⟨x, hx, h0⟩
    exact (exists_mem_Icc_asymmetricCubicResidual_eq_zero_iff pR).mp
      ⟨x, ⟨hx.1.le, hx.2.le⟩, h0⟩
  · intro hge
    exact ⟨asymmetricCubicRoot₂ pR,
      ⟨asymmetricCubicRoot₂_pos hge, asymmetricCubicRoot₂_lt_one hge⟩,
      asymmetricCubicResidual_apply_root₂ hge⟩

/-! ### 4. Boundary Fixed-Point Counterexample and Repaired Orbit Convergence -/

/-- Supercritical orbit convergence ($p_R > \sqrt{3} - 1$) when $m = 3$ and $p_B = 1$: every orbit
$\gamma_{n+1} = g_3(\gamma_n)$ converges to $\alpha_1(p_R)$ when $\gamma_0 \in [0, \alpha_2(p_R))$,
to $1$ when $\gamma_0 \in (\alpha_2(p_R), 1]$, and to $\alpha_2(p_R)$ when
$\gamma_0 = \alpha_2(p_R)$. -/
theorem tendsto_orbit_majorityPoly_three_one_of_gt {pR : unitInterval}
    (h : Real.sqrt 3 - 1 < (pR : ℝ)) {γ : ℕ → ℝ}
    (hγ : ∀ n, γ (n + 1) = majorityPoly 3 1 pR (γ n)) :
    (γ 0 ∈ Set.Ico 0 (asymmetricCubicRoot₂ pR) →
      Filter.Tendsto γ Filter.atTop (nhds (asymmetricCubicRoot₁ pR))) ∧
    (γ 0 ∈ Set.Ioc (asymmetricCubicRoot₂ pR) 1 →
      Filter.Tendsto γ Filter.atTop (nhds 1)) ∧
    (γ 0 = asymmetricCubicRoot₂ pR →
      Filter.Tendsto γ Filter.atTop (nhds (asymmetricCubicRoot₂ pR))) :=
  tendsto_orbit_of_strictMonoOn_three_fixedPts
    (continuous_majorityPoly 3 1 pR).continuousOn
    (strictMonoOn_majorityPoly_three_one pR)
    (majorityPoly_nonneg 3 1 pR ⟨le_rfl, zero_le_one⟩)
    (majorityPoly_le_one 3 1 pR ⟨zero_le_one, le_rfl⟩)
    (fixedPts_majorityPoly_three_one_of_gt h)
    (asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ h)
    (asymmetricCubicRoot₂_lt_one h.le)
    (fun _ hx ↦ majorityPoly_three_one_lt_of_mem_Ioo h hx)
    (fun _ hx ↦ lt_majorityPoly_three_one_of_mem_Ioo h hx)
    hγ

/-- Subcritical orbit convergence ($p_R < \sqrt{3} - 1$) when $m = 3$ and $p_B = 1$: every orbit
$\gamma_{n+1} = g_3(\gamma_n)$ starting in $[0, 1]$ converges to $1$. -/
theorem tendsto_orbit_majorityPoly_three_one_of_lt {pR : unitInterval}
    (h : (pR : ℝ) < Real.sqrt 3 - 1) {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ n, γ (n + 1) = majorityPoly 3 1 pR (γ n)) :
    Filter.Tendsto γ Filter.atTop (nhds 1) :=
  tendsto_orbit_majorityPoly_of_unique_fixedPt 3 1 pR
    (fixedPts_majorityPoly_three_one_of_lt h) hγ0 hγ

/-- Critical orbit convergence ($p_R = \sqrt{3} - 1$) when $m = 3$ and $p_B = 1$, with tangent
interior fixed point $\alpha = 2 / 3 - 1 / \sqrt{3}$: every orbit $\gamma_{n+1} = g_3(\gamma_n)$
converges to $\alpha$ when $\gamma_0 \in [0, \alpha)$, to $1$ when $\gamma_0 \in (\alpha, 1)$, and
to $\gamma_0$ when $\gamma_0 \in \{\alpha, 1\}$. -/
theorem tendsto_orbit_majorityPoly_three_one_of_eq {pR : unitInterval}
    (h : (pR : ℝ) = Real.sqrt 3 - 1) {γ : ℕ → ℝ}
    (hγ : ∀ n, γ (n + 1) = majorityPoly 3 1 pR (γ n)) :
    (γ 0 ∈ Set.Ico 0 (2 / 3 - 1 / Real.sqrt 3) →
      Filter.Tendsto γ Filter.atTop (nhds (2 / 3 - 1 / Real.sqrt 3))) ∧
    (γ 0 ∈ Set.Ioo (2 / 3 - 1 / Real.sqrt 3) 1 →
      Filter.Tendsto γ Filter.atTop (nhds 1)) ∧
    (γ 0 ∈ ({2 / 3 - 1 / Real.sqrt 3, 1} : Set ℝ) →
      Filter.Tendsto γ Filter.atTop (nhds (γ 0))) :=
  tendsto_orbit_of_monotoneOn_two_fixedPts
    (continuous_majorityPoly 3 1 pR).continuousOn
    (monotoneOn_majorityPoly 3 1 pR)
    (fixedPts_majorityPoly_three_one_of_eq h)
    (fun _ hx ↦ le_majorityPoly_three_one_of_eq h hx)
    hγ

/-- Concrete supercritical counterexample ($p_R = 4 / 5 \in (\sqrt{3} - 1, 1)$) showing that when
$\gamma_0 = \alpha_2(p_R) \in (0, 1)$, the update orbit $\gamma_{n+1} = g_3(\gamma_n)$ converges to
$\alpha_2(p_R)$ and does not converge to $1$. -/
theorem exists_supercritical_orbit_at_alpha2_not_tendsto_one :
    ∃ (pR : unitInterval) (γ : ℕ → ℝ),
      (pR : ℝ) ∈ Set.Ioo (Real.sqrt 3 - 1) 1 ∧
      asymmetricCubicRoot₂ pR ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ 0 = asymmetricCubicRoot₂ pR ∧
      (∀ n, γ (n + 1) = majorityPoly 3 1 pR (γ n)) ∧
      Filter.Tendsto γ Filter.atTop (nhds (asymmetricCubicRoot₂ pR)) ∧
      ¬ Filter.Tendsto γ Filter.atTop (nhds 1) := by
  let pR : unitInterval := ⟨4 / 5, by norm_num⟩
  have hpR_gt : Real.sqrt 3 - 1 < (pR : ℝ) := by
    change Real.sqrt 3 - 1 < 4 / 5
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hpR_lt : (pR : ℝ) < 1 := by
    change (4 / 5 : ℝ) < 1
    norm_num
  let γ : ℕ → ℝ := fun n ↦ (majorityPoly 3 1 pR)^[n] (asymmetricCubicRoot₂ pR)
  have hγ_rec : ∀ n, γ (n + 1) = majorityPoly 3 1 pR (γ n) :=
    fun n ↦ Function.iterate_succ_apply' (majorityPoly 3 1 pR) n (asymmetricCubicRoot₂ pR)
  have hα2_mem : asymmetricCubicRoot₂ pR ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨asymmetricCubicRoot₂_pos hpR_gt.le, asymmetricCubicRoot₂_lt_one hpR_gt.le⟩
  have htend : Filter.Tendsto γ Filter.atTop (nhds (asymmetricCubicRoot₂ pR)) :=
    (tendsto_orbit_majorityPoly_three_one_of_gt hpR_gt hγ_rec).2.2 rfl
  have hnot_one : ¬ Filter.Tendsto γ Filter.atTop (nhds 1) := fun h1 ↦
    hα2_mem.2.ne (tendsto_nhds_unique htend h1)
  exact ⟨pR, γ, ⟨hpR_gt, hpR_lt⟩, hα2_mem, rfl, hγ_rec, htend, hnot_one⟩

end Papers.arxiv_2405_12418

end
