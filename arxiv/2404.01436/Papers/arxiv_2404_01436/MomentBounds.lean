module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v1), https://arxiv.org/abs/2404.01436v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Adaptive Moment Ratio Bounds, Telescoping Sums, and Quadratic Root Estimates

This module formalizes the deterministic and expectation-level analytic estimates underlying the
convergence guarantees for RMSProp and Adam under coordinate-wise generalized `(L₀, L₁)`-smoothness
and affine noise variance from Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for
RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*,
arXiv:2404.01436 (v1).

## Main declarations

* `Papers.arxiv_2404_01436.inv_sqrt_sub_inv_sqrt_eq`: Exact algebraic identity for the difference
  of reciprocal square roots `-(1 / √(v + ζ)) + 1 / √(β₂ vPrev + ζ)` under the second-moment update
  `v = β₂ vPrev + (1 - β₂) g²` (Equation `\label{eq:lemma1eq1}`).
* `Papers.arxiv_2404_01436.inv_sqrt_beta2_mul_sub_inv_sqrt_eq`: Exact algebraic identity for
  `1 / √(β₂ vPrev + β₂ ζ) - 1 / √(β₂ vPrev + ζ)` used in the `error 2` estimate of Lemma 9
  (Equation `\label{eq:6eq10}`).
* `Papers.arxiv_2404_01436.abs_div_sqrt_secondMoment_le` and
  `Papers.arxiv_2404_01436.sq_div_secondMoment_le`:
  Single-step adaptive step-size ratio bounds `|g| / √(v + ζ) ≤ 1 / √(1 - β₂)` and
  `g² / (v + ζ) ≤ 1 / (1 - β₂)`.
* `Papers.arxiv_2404_01436.IsMomentRecurrence`: Predicate characterizing coupled first- and
  second-order exponential moving average sequences `a_t = β₂ a_{t-1} + (1 - β₂) c_t²` and
  `b_t = β₁ b_{t-1} + (1 - β₁) c_t` with `b_0 = 0`.
* `Papers.arxiv_2404_01436.moment_ratio_abs_le`, `Papers.arxiv_2404_01436.moment_ratio_le`, and
  `Papers.arxiv_2404_01436.moment_sq_div_le`: Uniform pointwise bounds on `|b_t| / √(a_t + ζ)`,
  `b_t / √(a_t + ζ)`, and `b_t² / (a_t + ζ)` (Appendix E, Lemma 6).
* `Papers.arxiv_2404_01436.sum_sq_moment_div_le_log` and
  `Papers.arxiv_2404_01436.sum_sq_moment_div_add_le_log`:
  Logarithmic telescoping sum bounds on `∑_{t=1}^T b_t² / a_t` and `∑_{t=1}^T b_t² / (a_t + ζ)`
  (Appendix E, Lemma 7).
* `Papers.arxiv_2404_01436.sqrt_sqrt_eq_rpow_quarter`,
  `Papers.arxiv_2404_01436.sum_sq_moment_div_sqrt_le`, and
  `Papers.arxiv_2404_01436.sum_sq_moment_div_sqrt_add_le`: Square-root telescoping sum bounds on
  `∑_{t=1}^T b_t² / √a_t` and `∑_{t=1}^T b_t² / √(a_t + ζ)` (Appendix E, Lemma 8).
* `Papers.arxiv_2404_01436.inv_sqrt_beta2_sub_inv_sqrt_le`,
  `Papers.arxiv_2404_01436.sum_inv_sqrt_beta2_sub_le`, and
  `Papers.arxiv_2404_01436.sum_expect_inv_sqrt_beta2_sub_le`: Pointwise and telescoping sum
  bounds for `1 / √(β₂ v_{t-1} + ζ) - 1 / √(v_t + ζ)` (Equations `\label{proof:coeq1}` and
  `\label{eq:7eq5}`).
* `Papers.arxiv_2404_01436.grad_sq_div_sqrt_beta2_sub_le` and
  `Papers.arxiv_2404_01436.sum_expect_grad_sq_div_sqrt_beta2_sub_le`: Pointwise and telescoping
  sum bounds for weighted inverse-square-root differences (Equations `\label{proof:coeq2}` and
  `\label{eq:7eq6}`).
* `Papers.arxiv_2404_01436.log_le_two_mul_sqrt` and
  `Papers.arxiv_2404_01436.neg_log_le_two_mul_one_sub`: Logarithmic upper bounds used in Stage I
  of the Adam analysis (Equations `\label{eq:7eq8}` and `\label{eq:7eq9}`).
* `Papers.arxiv_2404_01436.sum_Icc_sqrt_beta2_pow_le` and
  `Papers.arxiv_2404_01436.sum_Icc_convolution_sqrt_beta2_le`: Geometric and convolution sum
  bounds for `∑_{j=1}^K √(β₂^j) ≤ 2 / (1 - β₂)` used in Lemma 3 (Equations `\label{eq:3recursive}`
  and `\label{eq:3recursive2}`).
* `Papers.arxiv_2404_01436.sq_avg_le_mul_avg`: Discrete Cauchy–Schwarz inequality for time
  averages used in Stage II (Equation `\label{eq:stage2}`).
* `Papers.arxiv_2404_01436.rmsprop_quadratic_root_le` and
  `Papers.arxiv_2404_01436.adam_quadratic_root_div_eps_le`: Stage III quadratic root bounds for
  the average expected gradient norm in RMSProp and Adam (Appendices D and H,
  `\label{proof:theorem1}` and `\label{proof:theorem2}`).

## Source correspondence

* Equation (12) ↔ `Papers.arxiv_2404_01436.inv_sqrt_sub_inv_sqrt_eq`
* Equation (34) ↔
  `Papers.arxiv_2404_01436.inv_sqrt_beta2_mul_sub_inv_sqrt_eq`
* Lemma 6 (`\label{lemma:4}`, Appendix E) ↔ `Papers.arxiv_2404_01436.moment_ratio_abs_le`,
  `Papers.arxiv_2404_01436.moment_ratio_le`, `Papers.arxiv_2404_01436.moment_sq_div_le`
* Lemma 7 (`\label{lemma:5}`, Appendix E) ↔ `Papers.arxiv_2404_01436.sum_sq_moment_div_le_log`,
  `Papers.arxiv_2404_01436.sum_sq_moment_div_add_le_log`
* Lemma 8 (`\label{lemma:6}`, Appendix E) ↔ `Papers.arxiv_2404_01436.sum_sq_moment_div_sqrt_le`,
  `Papers.arxiv_2404_01436.sum_sq_moment_div_sqrt_add_le`
* Equations (22), (43) ↔
  `Papers.arxiv_2404_01436.inv_sqrt_beta2_sub_inv_sqrt_le`,
  `Papers.arxiv_2404_01436.sum_inv_sqrt_beta2_sub_le`,
  `Papers.arxiv_2404_01436.sum_expect_inv_sqrt_beta2_sub_le`
* Equations (23), (44) ↔
  `Papers.arxiv_2404_01436.grad_sq_div_sqrt_beta2_sub_le`,
  `Papers.arxiv_2404_01436.sum_expect_grad_sq_div_sqrt_beta2_sub_le`
* Equations (25), (26) ↔
  `Papers.arxiv_2404_01436.sum_Icc_sqrt_beta2_pow_le`,
  `Papers.arxiv_2404_01436.sum_Icc_convolution_sqrt_beta2_le`
* Equations (46), (47) ↔
  `Papers.arxiv_2404_01436.log_le_two_mul_sqrt`,
  `Papers.arxiv_2404_01436.neg_log_le_two_mul_one_sub`
* Equation (6) ↔ `Papers.arxiv_2404_01436.sq_avg_le_mul_avg`
* Appendices D and H ↔
  `Papers.arxiv_2404_01436.rmsprop_quadratic_root_le`,
  `Papers.arxiv_2404_01436.adam_quadratic_root_div_eps_le`,
  `Papers.arxiv_2404_01436.adam_quadratic_root_linear_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_01436

/-! ### Helper telescoping lemmas on `Finset.Icc 1 T` -/

private lemma sum_Icc_sub_prev (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (f t - f (t - 1)) = f T - f 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel]
    ring

private lemma card_Icc_one (T : ℕ) : (Finset.Icc 1 T).card = T := by
  rw [Nat.card_Icc]
  omega

/-! ### 1. Reciprocal square-root identities and single-step ratios -/

/-- Exact algebraic identity for the difference of reciprocal square roots under the second-moment
update `v = β₂ * vPrev + (1 - β₂) * g ^ 2`. -/
theorem inv_sqrt_sub_inv_sqrt_eq {v vPrev β₂ g ζ : ℝ}
    (hv : v = β₂ * vPrev + (1 - β₂) * g ^ 2) (hpos1 : 0 < v + ζ) (hpos2 : 0 < β₂ * vPrev + ζ) :
    -(1 / Real.sqrt (v + ζ)) + 1 / Real.sqrt (β₂ * vPrev + ζ) =
      (1 - β₂) * g ^ 2 / (Real.sqrt (v + ζ) * Real.sqrt (β₂ * vPrev + ζ) *
        (Real.sqrt (v + ζ) + Real.sqrt (β₂ * vPrev + ζ))) := by
  have hs1 : 0 < Real.sqrt (v + ζ) := Real.sqrt_pos.mpr hpos1
  have hs2 : 0 < Real.sqrt (β₂ * vPrev + ζ) := Real.sqrt_pos.mpr hpos2
  have hsq1 : Real.sqrt (v + ζ) ^ 2 = v + ζ := Real.sq_sqrt hpos1.le
  have hsq2 : Real.sqrt (β₂ * vPrev + ζ) ^ 2 = β₂ * vPrev + ζ := Real.sq_sqrt hpos2.le
  have hsum : 0 < Real.sqrt (v + ζ) + Real.sqrt (β₂ * vPrev + ζ) := add_pos hs1 hs2
  have hdiff :
      (Real.sqrt (v + ζ) - Real.sqrt (β₂ * vPrev + ζ)) *
        (Real.sqrt (v + ζ) + Real.sqrt (β₂ * vPrev + ζ)) = (1 - β₂) * g ^ 2 := by
    nlinarith [hsq1, hsq2, hv]
  rw [neg_add_eq_sub, div_sub_div, div_eq_div_iff]
  · linear_combination
      (Real.sqrt (β₂ * vPrev + ζ) * Real.sqrt (v + ζ)) * hdiff
  · positivity
  · positivity
  · positivity
  · positivity

/-- Exact algebraic identity for the difference of reciprocal square roots
`1 / √(β₂ vPrev + β₂ ζ) - 1 / √(β₂ vPrev + ζ)`. -/
theorem inv_sqrt_beta2_mul_sub_inv_sqrt_eq {vPrev β₂ ζ : ℝ}
    (hpos1 : 0 < β₂ * vPrev + ζ) (hpos2 : 0 < β₂ * vPrev + β₂ * ζ) :
    1 / Real.sqrt (β₂ * vPrev + β₂ * ζ) - 1 / Real.sqrt (β₂ * vPrev + ζ) =
      (1 - β₂) * ζ / (Real.sqrt (β₂ * vPrev + ζ) * Real.sqrt (β₂ * vPrev + β₂ * ζ) *
        (Real.sqrt (β₂ * vPrev + ζ) + Real.sqrt (β₂ * vPrev + β₂ * ζ))) := by
  have hs1 : 0 < Real.sqrt (β₂ * vPrev + ζ) := Real.sqrt_pos.mpr hpos1
  have hs2 : 0 < Real.sqrt (β₂ * vPrev + β₂ * ζ) := Real.sqrt_pos.mpr hpos2
  have hsq1 : Real.sqrt (β₂ * vPrev + ζ) ^ 2 = β₂ * vPrev + ζ := Real.sq_sqrt hpos1.le
  have hsq2 : Real.sqrt (β₂ * vPrev + β₂ * ζ) ^ 2 = β₂ * vPrev + β₂ * ζ := Real.sq_sqrt hpos2.le
  have hsum : 0 < Real.sqrt (β₂ * vPrev + ζ) + Real.sqrt (β₂ * vPrev + β₂ * ζ) := add_pos hs1 hs2
  have hdiff :
      (Real.sqrt (β₂ * vPrev + ζ) - Real.sqrt (β₂ * vPrev + β₂ * ζ)) *
        (Real.sqrt (β₂ * vPrev + ζ) + Real.sqrt (β₂ * vPrev + β₂ * ζ)) = (1 - β₂) * ζ := by
    nlinarith [hsq1, hsq2]
  rw [div_sub_div, div_eq_div_iff]
  · linear_combination
      (Real.sqrt (β₂ * vPrev + β₂ * ζ) * Real.sqrt (β₂ * vPrev + ζ)) * hdiff
  · positivity
  · positivity
  · positivity
  · positivity

/-- Single-step squared gradient to second-moment ratio bound `g² / (v + ζ) ≤ 1 / (1 - β₂)`
under the second-moment update `v = β₂ * vPrev + (1 - β₂) * g ^ 2`. -/
theorem sq_div_secondMoment_le {v vPrev β₂ g ζ : ℝ}
    (hv : v = β₂ * vPrev + (1 - β₂) * g ^ 2) (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hvPrev : 0 ≤ vPrev) (hζ : 0 < ζ) :
    g ^ 2 / (v + ζ) ≤ 1 / (1 - β₂) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hprod : 0 ≤ β₂ * vPrev := mul_nonneg hβ₂ hvPrev
  have hvpos : 0 < v + ζ := by
    rw [hv]
    positivity
  rw [div_le_div_iff₀ hvpos h1β₂]
  nlinarith [hv, hprod, hζ]

/-- Single-step gradient magnitude to square-root second-moment ratio bound
`|g| / √(v + ζ) ≤ 1 / √(1 - β₂)` under `v = β₂ * vPrev + (1 - β₂) * g ^ 2`. -/
theorem abs_div_sqrt_secondMoment_le {v vPrev β₂ g ζ : ℝ}
    (hv : v = β₂ * vPrev + (1 - β₂) * g ^ 2) (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hvPrev : 0 ≤ vPrev) (hζ : 0 < ζ) :
    |g| / Real.sqrt (v + ζ) ≤ 1 / Real.sqrt (1 - β₂) := by
  have hsq := sq_div_secondMoment_le hv hβ₂ hβ₂1 hvPrev hζ
  have hsqrt_le := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_div (sq_nonneg g), Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one,
    Real.sqrt_one] at hsqrt_le

/-! ### 2. Coupled moment recurrences and Lemma 6 -/

/-- Predicate asserting that sequences `a b c : ℕ → ℝ` satisfy the coupled first- and second-order
moment recurrences `a_t = β₂ a_{t-1} + (1 - β₂) c_t²` and `b_t = β₁ b_{t-1} + (1 - β₁) c_t` for
all `t ≥ 1`, initialized with `b_0 = 0`. -/
def IsMomentRecurrence (β₁ β₂ : ℝ) (a b c : ℕ → ℝ) : Prop :=
  b 0 = 0 ∧ (∀ t ≥ 1, a t = β₂ * a (t - 1) + (1 - β₂) * (c t) ^ 2) ∧
    (∀ t ≥ 1, b t = β₁ * b (t - 1) + (1 - β₁) * c t)

theorem IsMomentRecurrence_def (β₁ β₂ : ℝ) (a b c : ℕ → ℝ) :
    IsMomentRecurrence β₁ β₂ a b c =
      (b 0 = 0 ∧ (∀ t ≥ 1, a t = β₂ * a (t - 1) + (1 - β₂) * (c t) ^ 2) ∧
        (∀ t ≥ 1, b t = β₁ * b (t - 1) + (1 - β₁) * c t)) :=
  rfl

@[simp, grind =]
theorem IsMomentRecurrence_iff {β₁ β₂ : ℝ} {a b c : ℕ → ℝ} :
    IsMomentRecurrence β₁ β₂ a b c ↔
      b 0 = 0 ∧ (∀ t ≥ 1, a t = β₂ * a (t - 1) + (1 - β₂) * (c t) ^ 2) ∧
        (∀ t ≥ 1, b t = β₁ * b (t - 1) + (1 - β₁) * c t) :=
  Iff.rfl

/-- Under `IsMomentRecurrence`, if `0 ≤ a 0` and `0 ≤ β₂ ≤ 1`, then `0 ≤ a t` for all `t`. -/
theorem IsMomentRecurrence.nonneg_a {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 ≤ a 0) (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (t : ℕ) : 0 ≤ a t := by
  induction t with
  | zero => exact ha₀
  | succ n ih =>
    have ha := hrec.2.1 (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ha
    rw [ha]
    have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
    positivity

/-- Under `IsMomentRecurrence`, if `0 < a 0` and `0 < β₂ ≤ 1`, then `0 < a t` for all `t`. -/
theorem IsMomentRecurrence.pos_a {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 < a 0) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (t : ℕ) : 0 < a t := by
  induction t with
  | zero => exact ha₀
  | succ n ih =>
    have ha := hrec.2.1 (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ha
    rw [ha]
    have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
    have h2 : 0 < β₂ * a n := mul_pos hβ₂ ih
    have h3 : 0 ≤ (1 - β₂) * c (n + 1) ^ 2 := mul_nonneg h1 (sq_nonneg _)
    linarith

/-- Under `IsMomentRecurrence`, if `β₂ ≤ 1`, then `β₂ * a (t - 1) ≤ a t` for all `t ≥ 1`. -/
theorem IsMomentRecurrence.mul_prev_le_a {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (hβ₂1 : β₂ ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    β₂ * a (t - 1) ≤ a t := by
  rw [hrec.2.1 t ht]
  have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
  have h2 : 0 ≤ (1 - β₂) * c t ^ 2 := mul_nonneg h1 (sq_nonneg _)
  linarith

private lemma moment_sq_le_mul_a {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 ≤ a 0)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    (1 - β₂) * (β₂ - β₁ ^ 2) * (b t) ^ 2 ≤ β₂ * (1 - β₁) ^ 2 * a t := by
  induction t with
  | zero =>
    rw [hrec.1]
    have : 0 ≤ β₂ * (1 - β₁) ^ 2 * a 0 := by positivity
    linarith
  | succ n ih =>
    have ha := hrec.2.1 (n + 1) (by omega)
    have hb := hrec.2.2 (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ha hb
    rw [ha, hb]
    have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
    have hsq : 0 ≤ ((β₂ - β₁ ^ 2) * b n - β₁ * (1 - β₁) * c (n + 1)) ^ 2 := sq_nonneg _
    nlinarith [ih, h1β₂, hβ₂, hsq]

/-- Pointwise squared first-to-second moment ratio bound
`b_t² / (a_t + ζ) ≤ (1 - β₁)² / ((1 - β₂)(1 - β₁² / β₂))`. -/
theorem moment_sq_div_le {β₁ β₂ ζ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 ≤ a 0) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    (b t) ^ 2 / (a t + ζ) ≤ (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hratio : 0 < 1 - β₁ ^ 2 / β₂ := by
    rw [sub_pos, div_lt_one hβ₂]
    exact hβ
  have hβ₁1 : β₁ < 1 := by
    nlinarith [hβ₁, hβ, hβ₂1]
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hat : 0 ≤ a t := hrec.nonneg_a ha₀ hβ₂.le hβ₂1.le t
  have hatζ : 0 ≤ a t + ζ := add_nonneg hat hζ
  rcases eq_or_lt_of_le hatζ with hzero | hpos
  · rw [← hzero, div_zero]
    positivity
  · rw [div_le_div_iff₀ hpos (mul_pos h1β₂ hratio)]
    have hcore := moment_sq_le_mul_a hrec ha₀ hβ₂ hβ₂1 t
    have hident : (1 - β₂) * (1 - β₁ ^ 2 / β₂) = (1 - β₂) * (β₂ - β₁ ^ 2) / β₂ := by
      field_simp [hβ₂.ne']
    rw [hident, mul_div_assoc', div_le_iff₀ hβ₂]
    have hnonneg : 0 ≤ (1 - β₁) ^ 2 * ζ * β₂ := by positivity
    linarith

/-- Pointwise absolute first-to-second moment ratio bound
`|b_t| / √(a_t + ζ) ≤ (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))`. -/
theorem moment_ratio_abs_le {β₁ β₂ ζ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 ≤ a 0) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    |b t| / Real.sqrt (a t + ζ) ≤
      (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) := by
  have hsq := moment_sq_div_le hrec ha₀ hζ hβ₁ hβ₂ hβ hβ₂1 t
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hβ₁1 : β₁ < 1 := by nlinarith [hβ₁, hβ, hβ₂1]
  have h1β₁ : 0 ≤ 1 - β₁ := (sub_pos.mpr hβ₁1).le
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_div (sq_nonneg (b t)), Real.sqrt_sq_eq_abs,
    Real.sqrt_div (sq_nonneg (1 - β₁)), Real.sqrt_sq h1β₁,
    Real.sqrt_mul h1β₂.le] at hsqrt
  exact hsqrt

/-- Pointwise signed first-to-second moment ratio bound
`b_t / √(a_t + ζ) ≤ (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))`. -/
theorem moment_ratio_le {β₁ β₂ ζ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 ≤ a 0) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    b t / Real.sqrt (a t + ζ) ≤
      (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) := by
  refine le_trans ?_ (moment_ratio_abs_le hrec ha₀ hζ hβ₁ hβ₂ hβ hβ₂1 t)
  exact div_le_div_of_nonneg_right (le_abs_self (b t)) (Real.sqrt_nonneg _)

/-! ### 3. Lemma 7: Logarithmic sum bound for `∑ b_t² / a_t` -/

private lemma sq_moment_weighted_step {β₁ q bPrev cCur : ℝ} (hβ₁ : 0 ≤ β₁) :
    (q - β₁) * (β₁ * bPrev + (1 - β₁) * cCur) ^ 2 ≤
      (q - β₁) * β₁ * q * bPrev ^ 2 + q * (1 - β₁) ^ 2 * cCur ^ 2 := by
  have hsq : 0 ≤ ((q - β₁) * bPrev - (1 - β₁) * cCur) ^ 2 := sq_nonneg _
  nlinarith [hβ₁, hsq]

private lemma sum_weighted_moment_le_sum_c {β₁ q : ℝ} {b c D : ℕ → ℝ}
    (hb₀ : b 0 = 0)
    (hb : ∀ t ≥ 1, b t = β₁ * b (t - 1) + (1 - β₁) * c t)
    (hD_pos : ∀ t, 0 < D t)
    (hD_mono : ∀ t ≥ 1, q ^ 2 * D (t - 1) ≤ D t)
    (hβ₁ : 0 ≤ β₁) (hq : β₁ < q) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / D t ≤
      (1 - β₁) ^ 2 / (1 - β₁ / q) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / D t := by
  have hq_pos : 0 < q := lt_of_le_of_lt hβ₁ hq
  have hsub : 0 < q - β₁ := sub_pos.mpr hq
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      (q - β₁) ^ 2 * ((b t) ^ 2 / D t) +
        (q - β₁) * β₁ * ((b t) ^ 2 / D t - (b (t - 1)) ^ 2 / D (t - 1)) ≤
        q ^ 2 * (1 - β₁) ^ 2 * ((c t) ^ 2 / D t) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hbt := hb t ht1
    have hDt : 0 < D t := hD_pos t
    have hDt1 : 0 < D (t - 1) := hD_pos (t - 1)
    have hDm : q ^ 2 * D (t - 1) ≤ D t := hD_mono t ht1
    have hpoly := sq_moment_weighted_step (bPrev := b (t - 1)) (cCur := c t) (q := q) hβ₁
    rw [← hbt] at hpoly
    have hdiv1 : (q - β₁) * (b t) ^ 2 / D t ≤
        (q - β₁) * β₁ * q * (b (t - 1)) ^ 2 / D t + q * (1 - β₁) ^ 2 * (c t) ^ 2 / D t := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hpoly hDt.le
    have hdiv2 : (q - β₁) * β₁ * q * (b (t - 1)) ^ 2 / D t ≤
        (q - β₁) * β₁ * q * (b (t - 1)) ^ 2 / (q ^ 2 * D (t - 1)) := by
      apply div_le_div_of_nonneg_left
      · positivity
      · positivity
      · exact hDm
    have hsimp2 : (q - β₁) * β₁ * q * (b (t - 1)) ^ 2 / (q ^ 2 * D (t - 1)) =
        (q - β₁) * (β₁ / q) * ((b (t - 1)) ^ 2 / D (t - 1)) := by
      field_simp [hq_pos.ne']
    have hcomb : (q - β₁) * ((b t) ^ 2 / D t) -
        (q - β₁) * (β₁ / q) * ((b (t - 1)) ^ 2 / D (t - 1)) ≤
        q * (1 - β₁) ^ 2 * ((c t) ^ 2 / D t) := by
      have h1 : (q - β₁) * ((b t) ^ 2 / D t) = (q - β₁) * (b t) ^ 2 / D t := by ring
      have h2 : q * (1 - β₁) ^ 2 * ((c t) ^ 2 / D t) = q * (1 - β₁) ^ 2 * (c t) ^ 2 / D t := by
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hq_pos.le
    have hlhs : q * ((q - β₁) * ((b t) ^ 2 / D t) -
        (q - β₁) * (β₁ / q) * ((b (t - 1)) ^ 2 / D (t - 1))) =
        (q - β₁) ^ 2 * ((b t) ^ 2 / D t) +
          (q - β₁) * β₁ * ((b t) ^ 2 / D t - (b (t - 1)) ^ 2 / D (t - 1)) := by
      field_simp [hq_pos.ne']
      ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_sub_prev (fun t => (b t) ^ 2 / D t) T] at hsum
  have hb0_term : (b 0) ^ 2 / D 0 = 0 := by rw [hb₀]; ring
  have hbT_nonneg : 0 ≤ (b T) ^ 2 / D T := div_nonneg (sq_nonneg _) (hD_pos T).le
  have htele_nonneg : 0 ≤ (q - β₁) * β₁ * ((b T) ^ 2 / D T - (b 0) ^ 2 / D 0) := by
    rw [hb0_term, sub_zero]
    positivity
  have hsum_le : (q - β₁) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / D t ≤
      q ^ 2 * (1 - β₁) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / D t := by
    linarith
  have hratio_eq : (1 - β₁) ^ 2 / (1 - β₁ / q) ^ 2 = q ^ 2 * (1 - β₁) ^ 2 / (q - β₁) ^ 2 := by
    field_simp [hq_pos.ne', hsub.ne']
  rw [hratio_eq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hsub)]
  linarith

/-- Logarithmic telescoping sum bound for the ratio of squared first-order moment to second-order
moment:
`∑_{t=1}^T b_t² / a_t ≤ (1 - β₁)² / ((1 - β₁ / √β₂)² (1 - β₂)) * (log (a_T / a_0) - T log β₂)`. -/
theorem sum_sq_moment_div_le_log {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 < a 0)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / a t ≤
      (1 - β₁) ^ 2 / ((1 - β₁ / Real.sqrt β₂) ^ 2 * (1 - β₂)) *
        (Real.log (a T / a 0) - (T : ℝ) * Real.log β₂) := by
  have ha_pos : ∀ t, 0 < a t := hrec.pos_a ha₀ hβ₂ hβ₂1.le
  have hq : β₁ < Real.sqrt β₂ := by
    rw [← Real.sqrt_sq hβ₁]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hβ
  have ha_mono : ∀ t ≥ 1, (Real.sqrt β₂) ^ 2 * a (t - 1) ≤ a t := by
    intro t ht
    rw [Real.sq_sqrt hβ₂.le]
    exact hrec.mul_prev_le_a hβ₂1.le ht
  have h1 : ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / a t ≤
      (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt β₂) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / a t :=
    sum_weighted_moment_le_sum_c hrec.1 hrec.2.2 ha_pos ha_mono hβ₁ hq T
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hc_step : ∀ t ∈ Finset.Icc 1 T,
      (1 - β₂) * ((c t) ^ 2 / a t) ≤ (Real.log (a t) - Real.log (a (t - 1))) - Real.log β₂ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hat : 0 < a t := ha_pos t
    have hat1 : 0 < a (t - 1) := ha_pos (t - 1)
    have ha_eq := hrec.2.1 t ht1
    have hquot_pos : 0 < β₂ * a (t - 1) / a t := div_pos (mul_pos hβ₂ hat1) hat
    have hlog := Real.log_le_sub_one_of_pos hquot_pos
    have hlog_eq : Real.log (β₂ * a (t - 1) / a t) =
        Real.log β₂ + Real.log (a (t - 1)) - Real.log (a t) := by
      rw [Real.log_div (mul_pos hβ₂ hat1).ne' hat.ne', Real.log_mul hβ₂.ne' hat1.ne']
    have hsub_eq : β₂ * a (t - 1) / a t - 1 = -((1 - β₂) * ((c t) ^ 2 / a t)) := by
      have : β₂ * a (t - 1) - a t = -((1 - β₂) * (c t) ^ 2) := by linarith [ha_eq]
      field_simp [hat.ne']
      linarith
    linarith
  have hc_sum := Finset.sum_le_sum hc_step
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_Icc_sub_prev (fun t => Real.log (a t)) T,
    Finset.sum_const, card_Icc_one, nsmul_eq_mul,
    ← Real.log_div (ha_pos T).ne' ha₀.ne'] at hc_sum
  have hc_bound : ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / a t ≤
      (Real.log (a T / a 0) - (T : ℝ) * Real.log β₂) / (1 - β₂) := by
    rw [le_div_iff₀ h1β₂]
    linarith
  have hcoeff_nonneg : 0 ≤ (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt β₂) ^ 2 := by positivity
  calc ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / a t
      ≤ (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt β₂) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / a t := h1
    _ ≤ (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt β₂) ^ 2 *
          ((Real.log (a T / a 0) - (T : ℝ) * Real.log β₂) / (1 - β₂)) :=
        mul_le_mul_of_nonneg_left hc_bound hcoeff_nonneg
    _ = (1 - β₁) ^ 2 / ((1 - β₁ / Real.sqrt β₂) ^ 2 * (1 - β₂)) *
          (Real.log (a T / a 0) - (T : ℝ) * Real.log β₂) := by
        rw [div_mul_div_comm, mul_div_right_comm]

/-- Logarithmic telescoping sum bound for `∑_{t=1}^T b_t² / (a_t + ζ)` with `0 ≤ ζ`. -/
theorem sum_sq_moment_div_add_le_log {β₁ β₂ ζ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 < a 0) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / (a t + ζ) ≤
      (1 - β₁) ^ 2 / ((1 - β₁ / Real.sqrt β₂) ^ 2 * (1 - β₂)) *
        (Real.log (a T / a 0) - (T : ℝ) * Real.log β₂) := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_sq_moment_div_le_log hrec ha₀ hβ₁ hβ₂ hβ hβ₂1 T)
  intro t _
  have hat : 0 < a t := hrec.pos_a ha₀ hβ₂ hβ₂1.le t
  exact div_le_div_of_nonneg_left (sq_nonneg _) hat (le_add_of_nonneg_right hζ)

/-! ### 4. Lemma 8: Square-root sum bound for `∑ b_t² / √a_t` -/

/-- Nested square root identity `√(√x) = x ^ (1 / 4 : ℝ)` for `0 ≤ x`. -/
theorem sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- Square-root telescoping sum bound for the ratio of squared first-order moment to square-root
second-order moment:
`∑_{t=1}^T b_t² / √a_t ≤ (1 - β₁)² / (1 - β₁ / √(√β₂))² *`
`(2 / (1 - β₂) * (√a_T - √a_0) + ∑_{t=1}^T 2 √a_{t-1})`. -/
theorem sum_sq_moment_div_sqrt_le {β₁ β₂ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 < a 0)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 4 < β₂) (hβ₂1 : β₂ < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / Real.sqrt (a t) ≤
      (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 *
        (2 / (1 - β₂) * (Real.sqrt (a T) - Real.sqrt (a 0)) +
          ∑ t ∈ Finset.Icc 1 T, 2 * Real.sqrt (a (t - 1))) := by
  have ha_pos : ∀ t, 0 < a t := hrec.pos_a ha₀ hβ₂ hβ₂1.le
  have hD_pos : ∀ t, 0 < Real.sqrt (a t) := fun t => Real.sqrt_pos.mpr (ha_pos t)
  have hq : β₁ < Real.sqrt (Real.sqrt β₂) := by
    have h1 : β₁ ^ 2 = Real.sqrt (β₁ ^ 4) := by
      have : β₁ ^ 4 = (β₁ ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg _)]
    have h2 : β₁ ^ 2 < Real.sqrt β₂ := by
      rw [h1]
      exact Real.sqrt_lt_sqrt (by positivity) hβ
    rw [← Real.sqrt_sq hβ₁]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
  have hD_mono : ∀ t ≥ 1, (Real.sqrt (Real.sqrt β₂)) ^ 2 * Real.sqrt (a (t - 1)) ≤
      Real.sqrt (a t) := by
    intro t ht
    rw [Real.sq_sqrt (Real.sqrt_nonneg β₂), ← Real.sqrt_mul hβ₂.le]
    exact Real.sqrt_le_sqrt (hrec.mul_prev_le_a hβ₂1.le ht)
  have h1 : ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / Real.sqrt (a t) ≤
      (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 *
        ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / Real.sqrt (a t) :=
    sum_weighted_moment_le_sum_c hrec.1 hrec.2.2 hD_pos hD_mono hβ₁ hq T
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hsqrt_β₂_le : β₂ ≤ Real.sqrt β₂ := by
    have hsqrt_le_one : Real.sqrt β₂ ≤ 1 := Real.sqrt_le_one.mpr hβ₂1.le
    have hsq := Real.sq_sqrt hβ₂.le
    nlinarith [Real.sqrt_nonneg β₂, hsqrt_le_one, hsq]
  have hc_step : ∀ t ∈ Finset.Icc 1 T,
      (1 - β₂) * ((c t) ^ 2 / Real.sqrt (a t)) ≤
        (2 * Real.sqrt (a t) - 2 * Real.sqrt (a (t - 1))) +
          (1 - β₂) * (2 * Real.sqrt (a (t - 1))) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hat : 0 < a t := ha_pos t
    have hat1 : 0 < a (t - 1) := ha_pos (t - 1)
    have hsat : 0 < Real.sqrt (a t) := hD_pos t
    have hsat1 : 0 < Real.sqrt (a (t - 1)) := hD_pos (t - 1)
    have ha_eq := hrec.2.1 t ht1
    have hmono : Real.sqrt β₂ * Real.sqrt (a (t - 1)) ≤ Real.sqrt (a t) := by
      rw [← Real.sqrt_mul hβ₂.le]
      exact Real.sqrt_le_sqrt (hrec.mul_prev_le_a hβ₂1.le ht1)
    have hdiff : (1 - β₂) * (c t) ^ 2 =
        (Real.sqrt (a t) - Real.sqrt β₂ * Real.sqrt (a (t - 1))) *
          (Real.sqrt (a t) + Real.sqrt β₂ * Real.sqrt (a (t - 1))) := by
      have hsq_at : Real.sqrt (a t) ^ 2 = a t := Real.sq_sqrt hat.le
      have hsq_β₂ : Real.sqrt β₂ ^ 2 = β₂ := Real.sq_sqrt hβ₂.le
      have hsq_at1 : Real.sqrt (a (t - 1)) ^ 2 = a (t - 1) := Real.sq_sqrt hat1.le
      nlinarith [ha_eq, hsq_at, hsq_β₂, hsq_at1]
    have hprod_le : (1 - β₂) * (c t) ^ 2 ≤
        (2 * Real.sqrt (a t) - 2 * Real.sqrt β₂ * Real.sqrt (a (t - 1))) * Real.sqrt (a t) := by
      nlinarith [hdiff, hmono, hsat]
    have hdiv_le : (1 - β₂) * ((c t) ^ 2 / Real.sqrt (a t)) ≤
        2 * Real.sqrt (a t) - 2 * Real.sqrt β₂ * Real.sqrt (a (t - 1)) := by
      rw [← mul_div_assoc, div_le_iff₀ hsat]
      exact hprod_le
    nlinarith [hdiv_le, hsqrt_β₂_le, hsat1]
  have hc_sum := Finset.sum_le_sum hc_step
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Icc_sub_prev (fun t => 2 * Real.sqrt (a t)) T, ← Finset.mul_sum] at hc_sum
  have hc_bound : ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2 / Real.sqrt (a t) ≤
      2 / (1 - β₂) * (Real.sqrt (a T) - Real.sqrt (a 0)) +
        ∑ t ∈ Finset.Icc 1 T, 2 * Real.sqrt (a (t - 1)) := by
    have hmul_div : 2 / (1 - β₂) * (Real.sqrt (a T) - Real.sqrt (a 0)) +
        ∑ t ∈ Finset.Icc 1 T, 2 * Real.sqrt (a (t - 1)) =
        ((2 * Real.sqrt (a T) - 2 * Real.sqrt (a 0)) +
          (1 - β₂) * ∑ t ∈ Finset.Icc 1 T, 2 * Real.sqrt (a (t - 1))) / (1 - β₂) := by
      field_simp [h1β₂.ne']
    rw [hmul_div, le_div_iff₀ h1β₂]
    linarith
  have hcoeff_nonneg : 0 ≤ (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left hc_bound hcoeff_nonneg)

/-- Square-root telescoping sum bound for `∑_{t=1}^T b_t² / √(a_t + ζ)` with `0 ≤ ζ`. -/
theorem sum_sq_moment_div_sqrt_add_le {β₁ β₂ ζ : ℝ} {a b c : ℕ → ℝ}
    (hrec : IsMomentRecurrence β₁ β₂ a b c) (ha₀ : 0 < a 0) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 4 < β₂) (hβ₂1 : β₂ < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (b t) ^ 2 / Real.sqrt (a t + ζ) ≤
      (1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 *
        (2 / (1 - β₂) * (Real.sqrt (a T) - Real.sqrt (a 0)) +
          ∑ t ∈ Finset.Icc 1 T, 2 * Real.sqrt (a (t - 1))) := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_sq_moment_div_sqrt_le hrec ha₀ hβ₁ hβ₂ hβ hβ₂1 T)
  intro t _
  have hat : 0 < a t := hrec.pos_a ha₀ hβ₂ hβ₂1.le t
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hat)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hζ))

/-! ### 5. Telescoping inverse-sqrt sums, logarithmic bounds, Cauchy–Schwarz, and Stage III roots -/

/-- Pointwise bound `1 / √(β₂ v + ζ) - 1 / √(v + ζ) ≤ (1 - √β₂) / √ζ` for `0 ≤ v`,
`0 ≤ β₂ ≤ 1`, and `0 < ζ`. -/
theorem inv_sqrt_beta2_sub_inv_sqrt_le {v β₂ ζ : ℝ}
    (hv : 0 ≤ v) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hζ : 0 < ζ) :
    1 / Real.sqrt (β₂ * v + ζ) - 1 / Real.sqrt (v + ζ) ≤ (1 - Real.sqrt β₂) / Real.sqrt ζ := by
  have h1 : 0 < β₂ * v + ζ := by positivity
  have h2 : 0 < v + ζ := by positivity
  have hs1 : 0 < Real.sqrt (β₂ * v + ζ) := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt (v + ζ) := Real.sqrt_pos.mpr h2
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hsqrt_le : Real.sqrt β₂ * Real.sqrt (v + ζ) ≤ Real.sqrt (β₂ * v + ζ) := by
    rw [← Real.sqrt_mul hβ₂0]
    apply Real.sqrt_le_sqrt
    nlinarith [hβ₂1, hζ]
  have hdiv_le : Real.sqrt β₂ / Real.sqrt (β₂ * v + ζ) ≤ 1 / Real.sqrt (v + ζ) := by
    rw [div_le_div_iff₀ hs1 hs2, one_mul]
    exact hsqrt_le
  have hsub_le : 1 / Real.sqrt (β₂ * v + ζ) - 1 / Real.sqrt (v + ζ) ≤
      (1 - Real.sqrt β₂) / Real.sqrt (β₂ * v + ζ) := by
    rw [sub_div]
    linarith
  have h1β₂_nonneg : 0 ≤ 1 - Real.sqrt β₂ := sub_nonneg.mpr (Real.sqrt_le_one.mpr hβ₂1)
  have hζ_le : Real.sqrt ζ ≤ Real.sqrt (β₂ * v + ζ) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0 hv))
  exact le_trans hsub_le (div_le_div_of_nonneg_left h1β₂_nonneg hsζ hζ_le)

private lemma sum_Icc_sub_reindex (B A : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (B t - A t) =
      B 1 + (∑ t ∈ Finset.Icc 1 (T - 1), (B (t + 1) - A t)) - A T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc1 : Finset.Icc 1 (n + 1 + 1) = insert (n + 1 + 1) (Finset.Icc 1 (n + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : n + 1 + 1 ∉ Finset.Icc 1 (n + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc1, Finset.sum_insert hnot1, ih (by omega), hIcc2, Finset.sum_insert hnot2]
    ring

/-- Expectation-sequence telescoping sum bound for `∑_{t=1}^T (B_t - A_t)` where
`B_t = 𝔼[1 / √(β₂ v_{t-1} + ζ)]` and `A_t = 𝔼[1 / √(v_t + ζ)]`. -/
theorem sum_expect_inv_sqrt_beta2_sub_le {β₂ ζ : ℝ} (A B : ℕ → ℝ) (T : ℕ)
    (hβ₂1 : β₂ ≤ 1) (hB1 : B 1 ≤ 1 / Real.sqrt ζ) (hAT : 0 ≤ A T)
    (hstep : ∀ t ∈ Finset.Icc 1 (T - 1), B (t + 1) - A t ≤ (1 - Real.sqrt β₂) / Real.sqrt ζ) :
    ∑ t ∈ Finset.Icc 1 T, (B t - A t) ≤
      1 / Real.sqrt ζ + (T : ℝ) * ((1 - Real.sqrt β₂) / Real.sqrt ζ) := by
  have hterm_nonneg : 0 ≤ (1 - Real.sqrt β₂) / Real.sqrt ζ :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hβ₂1)) (Real.sqrt_nonneg ζ)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      CharP.cast_eq_zero, zero_mul, add_zero]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg ζ)
  · rw [sum_Icc_sub_reindex B A hT]
    have hsum_le := Finset.sum_le_sum hstep
    rw [Finset.sum_const, card_Icc_one, nsmul_eq_mul] at hsum_le
    have hcast_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
    have hmul_le : ((T - 1 : ℕ) : ℝ) * ((1 - Real.sqrt β₂) / Real.sqrt ζ) ≤
        (T : ℝ) * ((1 - Real.sqrt β₂) / Real.sqrt ζ) :=
      mul_le_mul_of_nonneg_right hcast_le hterm_nonneg
    linarith

/-- Telescoping sum bound for `∑_{t=1}^T (1 / √(β₂ v_{t-1} + ζ) - 1 / √(v_t + ζ))`. -/
theorem sum_inv_sqrt_beta2_sub_le {β₂ ζ : ℝ} (v : ℕ → ℝ)
    (hv : ∀ t, 0 ≤ v t) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hζ : 0 < ζ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (β₂ * v (t - 1) + ζ) - 1 / Real.sqrt (v t + ζ)) ≤
      1 / Real.sqrt ζ + (T : ℝ) * ((1 - Real.sqrt β₂) / Real.sqrt ζ) := by
  apply sum_expect_inv_sqrt_beta2_sub_le (fun t => 1 / Real.sqrt (v t + ζ))
    (fun t => 1 / Real.sqrt (β₂ * v (t - 1) + ζ)) T hβ₂1
  · simp only [Nat.sub_self]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hζ)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0 (hv 0))))
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · intro t _
    simp only [Nat.add_sub_cancel]
    exact inv_sqrt_beta2_sub_inv_sqrt_le (hv t) hβ₂0 hβ₂1 hζ

/-- Pointwise weighted inverse-square-root difference bound
`gsq / √(β₂ v + ζ) - gsq / √(v + ζ) ≤ (1 - β₂) * (gsq / √(β₂ vPrev + ζ))` for `0 ≤ vPrev`,
`β₂ vPrev ≤ v`, `0 ≤ gsq`, `1 / 2 ≤ β₂ ≤ 1`, and `0 < ζ`. -/
theorem grad_sq_div_sqrt_beta2_sub_le {v vPrev gsq β₂ ζ : ℝ}
    (hvPrev : 0 ≤ vPrev) (hmono : β₂ * vPrev ≤ v) (hgsq : 0 ≤ gsq)
    (hβ₂ : 1 / 2 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hζ : 0 < ζ) :
    gsq / Real.sqrt (β₂ * v + ζ) - gsq / Real.sqrt (v + ζ) ≤
      (1 - β₂) * (gsq / Real.sqrt (β₂ * vPrev + ζ)) := by
  have hβ₂0 : 0 < β₂ := by linarith
  have hv : 0 ≤ v := le_trans (mul_nonneg hβ₂0.le hvPrev) hmono
  have hpos_v : 0 < β₂ * v + ζ := by positivity
  have hpos_v2 : 0 < v + ζ := by positivity
  have hpos_prev : 0 < β₂ * vPrev + ζ := by positivity
  have hs_v : 0 < Real.sqrt (β₂ * v + ζ) := Real.sqrt_pos.mpr hpos_v
  have hs_v2 : 0 < Real.sqrt (v + ζ) := Real.sqrt_pos.mpr hpos_v2
  have hs_prev : 0 < Real.sqrt (β₂ * vPrev + ζ) := Real.sqrt_pos.mpr hpos_prev
  have hs_β₂ : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have h1 : Real.sqrt β₂ * Real.sqrt (v + ζ) ≤ Real.sqrt (β₂ * v + ζ) := by
    rw [← Real.sqrt_mul hβ₂0.le]
    apply Real.sqrt_le_sqrt
    nlinarith [hβ₂1, hζ]
  have hdiv1 : 1 / Real.sqrt (β₂ * v + ζ) - 1 / Real.sqrt (v + ζ) ≤
      (1 - Real.sqrt β₂) / Real.sqrt (β₂ * v + ζ) := by
    have : Real.sqrt β₂ / Real.sqrt (β₂ * v + ζ) ≤ 1 / Real.sqrt (v + ζ) := by
      rw [div_le_div_iff₀ hs_v hs_v2, one_mul]
      exact h1
    rw [sub_div]
    linarith
  have h2 : Real.sqrt β₂ * Real.sqrt (β₂ * vPrev + ζ) ≤ Real.sqrt (β₂ * v + ζ) := by
    rw [← Real.sqrt_mul hβ₂0.le]
    apply Real.sqrt_le_sqrt
    nlinarith [hmono, hβ₂0, hβ₂1, hζ]
  have h1β₂_sqrt : 0 ≤ 1 - Real.sqrt β₂ := sub_nonneg.mpr (Real.sqrt_le_one.mpr hβ₂1)
  have hdiv2 : (1 - Real.sqrt β₂) / Real.sqrt (β₂ * v + ζ) ≤
      (1 - Real.sqrt β₂) / (Real.sqrt β₂ * Real.sqrt (β₂ * vPrev + ζ)) :=
    div_le_div_of_nonneg_left h1β₂_sqrt (mul_pos hs_β₂ hs_prev) h2
  have hsqrt_ge_half : 1 / 2 ≤ Real.sqrt β₂ := by
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
    rw [this]
    apply Real.sqrt_le_sqrt
    linarith
  have hfactor : (1 - Real.sqrt β₂) / Real.sqrt β₂ ≤ 1 - β₂ := by
    rw [div_le_iff₀ hs_β₂]
    have hsq : Real.sqrt β₂ ^ 2 = β₂ := Real.sq_sqrt hβ₂0.le
    nlinarith [hsq, hsqrt_ge_half, hβ₂, h1β₂_sqrt]
  have hdiv3 : (1 - Real.sqrt β₂) / (Real.sqrt β₂ * Real.sqrt (β₂ * vPrev + ζ)) ≤
      (1 - β₂) / Real.sqrt (β₂ * vPrev + ζ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hfactor hs_prev.le
  have hcomb : 1 / Real.sqrt (β₂ * v + ζ) - 1 / Real.sqrt (v + ζ) ≤
      (1 - β₂) / Real.sqrt (β₂ * vPrev + ζ) :=
    le_trans hdiv1 (le_trans hdiv2 hdiv3)
  have hmul := mul_le_mul_of_nonneg_left hcomb hgsq
  have hlhs : gsq * (1 / Real.sqrt (β₂ * v + ζ) - 1 / Real.sqrt (v + ζ)) =
      gsq / Real.sqrt (β₂ * v + ζ) - gsq / Real.sqrt (v + ζ) := by ring
  have hrhs : gsq * ((1 - β₂) / Real.sqrt (β₂ * vPrev + ζ)) =
      (1 - β₂) * (gsq / Real.sqrt (β₂ * vPrev + ζ)) := by ring
  linarith

/-- Expectation-sequence telescoping sum bound for weighted inverse-square-root differences:
for sequences `U V W : ℕ → ℝ` satisfying `U 1 ≤ g1sq / √ζ`, `0 ≤ V T`, `0 ≤ W T`, `0 ≤ 1 - β₂`,
`0 ≤ g1sq`, and `U (t + 1) - V t ≤ (1 - β₂) * W t` for `1 ≤ t ≤ T - 1`,
`∑_{t=1}^T (U t - V t) ≤ g1sq / √ζ + (1 - β₂) * ∑_{t=1}^T W t`. -/
theorem sum_expect_grad_sq_div_sqrt_beta2_sub_le {g1sq β₂ ζ : ℝ} (U V W : ℕ → ℝ) (T : ℕ)
    (hgsq : 0 ≤ g1sq) (hU1 : U 1 ≤ g1sq / Real.sqrt ζ) (hVT : 0 ≤ V T)
    (hstep : ∀ t ∈ Finset.Icc 1 (T - 1), U (t + 1) - V t ≤ (1 - β₂) * W t)
    (hWT : 0 ≤ W T) (hβ₂1 : 0 ≤ 1 - β₂) :
    ∑ t ∈ Finset.Icc 1 T, (U t - V t) ≤
      g1sq / Real.sqrt ζ + (1 - β₂) * ∑ t ∈ Finset.Icc 1 T, W t := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      mul_zero, add_zero]
    exact div_nonneg hgsq (Real.sqrt_nonneg ζ)
  · rw [sum_Icc_sub_reindex U V hT]
    have hsum_le := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum] at hsum_le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
    simp only [Nat.add_sub_cancel] at hsum_le hWT ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hWT_mul : 0 ≤ (1 - β₂) * W (k + 1) := mul_nonneg hβ₂1 hWT
    linarith

/-- Logarithmic upper bound `log a ≤ 2 * √a` for `0 < a`. -/
theorem log_le_two_mul_sqrt {a : ℝ} (ha : 0 < a) : Real.log a ≤ 2 * Real.sqrt a := by
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : Real.log a = 2 * Real.log (Real.sqrt a) := by
    rw [Real.log_sqrt ha.le]
    ring
  have h2 : Real.log (Real.sqrt a) ≤ Real.sqrt a - 1 := Real.log_le_sub_one_of_pos hsqrt
  linarith

/-- Logarithmic upper bound `-log β₂ ≤ 2 * (1 - β₂)` for `1 / 2 ≤ β₂ ≤ 1`. -/
theorem neg_log_le_two_mul_one_sub {β₂ : ℝ} (hβ₂ : 1 / 2 ≤ β₂) (hβ₂1 : β₂ ≤ 1) :
    -Real.log β₂ ≤ 2 * (1 - β₂) := by
  have hβ₂_pos : 0 < β₂ := by linarith
  have hinv_pos : 0 < β₂⁻¹ := inv_pos.mpr hβ₂_pos
  have hlog : -Real.log β₂ ≤ β₂⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos hinv_pos
  have hinv_le : β₂⁻¹ - 1 ≤ 2 * (1 - β₂) := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hβ₂_pos]
    nlinarith
  linarith

/-- Discrete Cauchy–Schwarz inequality for time averages over `Finset.Icc 1 T`. -/
theorem sq_avg_le_mul_avg {T : ℕ} (hT : 0 < T) (e u w : ℕ → ℝ)
    (he : ∀ t ∈ Finset.Icc 1 T, 0 ≤ e t)
    (hu : ∀ t ∈ Finset.Icc 1 T, 0 ≤ u t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hcs : ∀ t ∈ Finset.Icc 1 T, (e t) ^ 2 ≤ u t * w t) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, e t) ^ 2 ≤
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, u t) *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, w t) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpt : ∀ t ∈ Finset.Icc 1 T, e t ≤ Real.sqrt (u t) * Real.sqrt (w t) := by
    intro t ht
    rw [← Real.sqrt_mul (hu t ht), ← Real.sqrt_sq (he t ht)]
    exact Real.sqrt_le_sqrt (hcs t ht)
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, e t ≤
      ∑ t ∈ Finset.Icc 1 T, Real.sqrt (u t) * Real.sqrt (w t) :=
    Finset.sum_le_sum hpt
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T, e t := Finset.sum_nonneg he
  have hsq_le : (∑ t ∈ Finset.Icc 1 T, e t) ^ 2 ≤
      (∑ t ∈ Finset.Icc 1 T, Real.sqrt (u t) * Real.sqrt (w t)) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hcs_finset : (∑ t ∈ Finset.Icc 1 T, Real.sqrt (u t) * Real.sqrt (w t)) ^ 2 ≤
      (∑ t ∈ Finset.Icc 1 T, (Real.sqrt (u t)) ^ 2) *
        (∑ t ∈ Finset.Icc 1 T, (Real.sqrt (w t)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) (fun t => Real.sqrt (u t))
      (fun t => Real.sqrt (w t))
  have hsq_u : ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (u t)) ^ 2 = ∑ t ∈ Finset.Icc 1 T, u t :=
    Finset.sum_congr rfl (fun t ht => Real.sq_sqrt (hu t ht))
  have hsq_w : ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (w t)) ^ 2 = ∑ t ∈ Finset.Icc 1 T, w t :=
    Finset.sum_congr rfl (fun t ht => Real.sq_sqrt (hw t ht))
  rw [hsq_u, hsq_w] at hcs_finset
  have hcomb : (∑ t ∈ Finset.Icc 1 T, e t) ^ 2 ≤
      (∑ t ∈ Finset.Icc 1 T, u t) * (∑ t ∈ Finset.Icc 1 T, w t) :=
    le_trans hsq_le hcs_finset
  have hfactor : 0 < (1 / (T : ℝ)) ^ 2 := sq_pos_of_pos (one_div_pos.mpr hT_pos)
  have hmul := mul_le_mul_of_nonneg_left hcomb hfactor.le
  linarith

/-- Quadratic root bound for RMSProp: if `0 ≤ e`, `0 ≤ c`, `0 ≤ ε`, `0 ≤ B`, and
`e² ≤ ε² * (c + B * e)`, then `e ≤ B * ε² + √c * ε`. -/
theorem rmsprop_quadratic_root_le {e c ε B : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hquad : e ^ 2 ≤ ε ^ 2 * (c + B * e)) :
    e ≤ B * ε ^ 2 + Real.sqrt c * ε := by
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  rcases eq_or_lt_of_le he with rfl | he_pos
  · positivity
  · have hpos : 0 < e + Real.sqrt c * ε := by positivity
    have hprod : (e + Real.sqrt c * ε) * (e - (B * ε ^ 2 + Real.sqrt c * ε)) ≤ 0 := by
      have h1 : (e + Real.sqrt c * ε) * (e - (B * ε ^ 2 + Real.sqrt c * ε)) =
          (e ^ 2 - ε ^ 2 * (c + B * e)) - B * ε ^ 2 * (Real.sqrt c * ε) := by
        nlinarith [hsqc]
      have h2 : 0 ≤ B * ε ^ 2 * (Real.sqrt c * ε) := by positivity
      linarith
    have hle : e - (B * ε ^ 2 + Real.sqrt c * ε) ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod hpos
    linarith

/-- Quadratic root bound for Adam keeping the explicit `ε²` power on the `K` term:
if `0 ≤ e`, `0 ≤ c`, `0 ≤ ε`, `0 ≤ K`, and
`e² ≤ c * ε² + c * e * ε + K * e * ε² + e² / 2`, then
`e ≤ (2 * c + √(2 * c)) * ε + 2 * K * ε²`. -/
theorem adam_quadratic_root_eps_sq_le {e c ε K : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hquad : e ^ 2 ≤ c * ε ^ 2 + c * e * ε + K * e * ε ^ 2 + e ^ 2 / 2) :
    e ≤ (2 * c + Real.sqrt (2 * c)) * ε + 2 * K * ε ^ 2 := by
  have h2c : 0 ≤ 2 * c := by positivity
  have hs2c : 0 ≤ Real.sqrt (2 * c) := Real.sqrt_nonneg (2 * c)
  have hsq2c : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt h2c
  rcases eq_or_lt_of_le he with rfl | he_pos
  · positivity
  · have hpos : 0 < e + Real.sqrt (2 * c) * ε := by positivity
    have hprod : (e + Real.sqrt (2 * c) * ε) *
        (e - ((2 * c + Real.sqrt (2 * c)) * ε + 2 * K * ε ^ 2)) ≤ 0 := by
      have h1 : (e + Real.sqrt (2 * c) * ε) *
          (e - ((2 * c + Real.sqrt (2 * c)) * ε + 2 * K * ε ^ 2)) =
          2 * (e ^ 2 - (c * ε ^ 2 + c * e * ε + K * e * ε ^ 2 + e ^ 2 / 2)) -
            (2 * c * ε + 2 * K * ε ^ 2) * (Real.sqrt (2 * c) * ε) := by
        nlinarith [hsq2c]
      have h2 : 0 ≤ (2 * c * ε + 2 * K * ε ^ 2) * (Real.sqrt (2 * c) * ε) := by positivity
      linarith
    have hle : e - ((2 * c + Real.sqrt (2 * c)) * ε + 2 * K * ε ^ 2) ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod hpos
    linarith

/-- Quadratic root bound for Adam in linear `K * e * ε` form:
if `0 ≤ e`, `0 ≤ c`, `0 ≤ ε`, `0 ≤ K`, and
`e² ≤ c * ε² + c * e * ε + K * e * ε + e² / 2`, then
`e ≤ (2 * c + √(2 * c) + 2 * K) * ε`. -/
theorem adam_quadratic_root_linear_le {e c ε K : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hquad : e ^ 2 ≤ c * ε ^ 2 + c * e * ε + K * e * ε + e ^ 2 / 2) :
    e ≤ (2 * c + Real.sqrt (2 * c) + 2 * K) * ε := by
  have h2c : 0 ≤ 2 * c := by positivity
  have hs2c : 0 ≤ Real.sqrt (2 * c) := Real.sqrt_nonneg (2 * c)
  have hsq2c : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt h2c
  rcases eq_or_lt_of_le he with rfl | he_pos
  · positivity
  · have hpos : 0 < e + Real.sqrt (2 * c) * ε := by positivity
    have hprod : (e + Real.sqrt (2 * c) * ε) *
        (e - (2 * c + Real.sqrt (2 * c) + 2 * K) * ε) ≤ 0 := by
      have h1 : (e + Real.sqrt (2 * c) * ε) *
          (e - (2 * c + Real.sqrt (2 * c) + 2 * K) * ε) =
          2 * (e ^ 2 - (c * ε ^ 2 + c * e * ε + K * e * ε + e ^ 2 / 2)) -
            (2 * c + 2 * K) * ε * (Real.sqrt (2 * c) * ε) := by
        nlinarith [hsq2c]
      have h2 : 0 ≤ (2 * c + 2 * K) * ε * (Real.sqrt (2 * c) * ε) := by positivity
      linarith
    have hle : e - (2 * c + Real.sqrt (2 * c) + 2 * K) * ε ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod hpos
    linarith

/-- Quadratic root bound for Adam in the unsimplified `(K / ε) * e * ε²` form:
if `0 ≤ e`, `0 ≤ c`, `0 ≤ ε`, `0 ≤ K`, and
`e² ≤ c * ε² + c * e * ε + (K / ε) * e * ε² + e² / 2`, then
`e ≤ (2 * c + √(2 * c) + 2 * K) * ε`. -/
theorem adam_quadratic_root_div_eps_le {e c ε K : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hquad : e ^ 2 ≤ c * ε ^ 2 + c * e * ε + K / ε * e * ε ^ 2 + e ^ 2 / 2) :
    e ≤ (2 * c + Real.sqrt (2 * c) + 2 * K) * ε := by
  apply adam_quadratic_root_linear_le he hc hε hK
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simpa using hquad
  · have hcancel : K / ε * e * ε ^ 2 = K * e * ε := by
      field_simp [hε_pos.ne']
    linarith

/-- Quadratic root bound for Adam under `ε ≤ 1`: if `0 ≤ e`, `0 ≤ c`, `0 ≤ ε`, `ε ≤ 1`,
`0 ≤ K`, and `e² ≤ c * ε² + c * e * ε + K * e * ε² + e² / 2`, then
`e ≤ (2 * c + √(2 * c) + 2 * K) * ε`. -/
theorem adam_quadratic_root_le {e c ε K : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (hquad : e ^ 2 ≤ c * ε ^ 2 + c * e * ε + K * e * ε ^ 2 + e ^ 2 / 2) :
    e ≤ (2 * c + Real.sqrt (2 * c) + 2 * K) * ε := by
  have h1 := adam_quadratic_root_eps_sq_le he hc hε hK hquad
  have h2 : 2 * K * ε ^ 2 ≤ 2 * K * ε := by
    nlinarith [mul_nonneg hK hε, hε1]
  linarith

/-! ### 6. Additional telescoping and geometric convolution sum bounds -/

/-- Forward-difference telescoping sum over `Finset.Icc 1 T`:
`∑_{t=1}^T (f t - f (t + 1)) = f 1 - f (T + 1)` for `1 ≤ T`. -/
theorem sum_Icc_sub_succ (f : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (f t - f (t + 1)) = f 1 - f (T + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1 + 1) = insert (n + 1 + 1) (Finset.Icc 1 (n + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 + 1 ∉ Finset.Icc 1 (n + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
    ring

/-- Shifted index sum bound over `Finset.Icc 1 T` for a nonnegative sequence with `f 0 = 0`:
`∑_{t=1}^T f (t - 1) ≤ ∑_{t=1}^T f t`. -/
theorem sum_Icc_prev_le_sum_Icc (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfn : ∀ t, 0 ≤ f t) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f (t - 1) ≤ ∑ t ∈ Finset.Icc 1 T, f t := by
  have hdiff : ∑ t ∈ Finset.Icc 1 T, f t - ∑ t ∈ Finset.Icc 1 T, f (t - 1) = f T := by
    rw [← Finset.sum_sub_distrib, sum_Icc_sub_prev f T, hf0, sub_zero]
  have hfT : 0 ≤ f T := hfn T
  linarith

/-- Geometric sum bound for square-root powers `∑_{j=1}^K √(β₂^j) ≤ 2 / (1 - β₂)` when
`0 ≤ β₂ < 1`. -/
theorem sum_Icc_sqrt_beta2_pow_le {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j) ≤ 2 / (1 - β₂) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set r := Real.sqrt β₂
  have hr0 : 0 ≤ r := Real.sqrt_nonneg β₂
  have hr1 : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hβ₂0 hβ₂1
  have hr_sq : r ^ 2 = β₂ := Real.sq_sqrt hβ₂0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (1 - r) * ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j) ≤ 1 := by
    have htele : (1 - r) * ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j) = r - r ^ (K + 1) := by
      induction K with
      | zero =>
        simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
        have hrpow : Real.sqrt (β₂ ^ (n + 1)) = r ^ (n + 1) := by
          have h1 : β₂ ^ (n + 1) = (r ^ (n + 1)) ^ 2 := by
            rw [← hr_sq, ← pow_mul, mul_comm 2, pow_mul]
          rw [h1, Real.sqrt_sq (pow_nonneg hr0 _)]
        rw [hrpow, pow_succ]
        ring
    have hrK : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 (K + 1)
    linarith
  have hmul : (1 + r) * ((1 - r) * ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j)) ≤ (1 + r) * 1 :=
    mul_le_mul_of_nonneg_left hgeom (by linarith)
  have hprod : (1 + r) * ((1 - r) * ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j)) =
      (1 - β₂) * ∑ j ∈ Finset.Icc 1 K, Real.sqrt (β₂ ^ j) := by
    nlinarith [hr_sq]
  rw [le_div_iff₀ h1β₂, mul_comm]
  linarith

private lemma sum_Icc_convolution_le_mul_sum (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ha : ∀ t, 0 ≤ a t)
    (K T : ℕ) (hTK : T ≤ K) :
    ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 (t - 1), w j * a (t - j) ≤
      (∑ j ∈ Finset.Icc 1 K, w j) * (∑ s ∈ Finset.Icc 1 T, a s) := by
  induction T with
  | zero =>
    simp
  | succ n ih =>
    have hnK : n ≤ K := Nat.le_of_succ_le hTK
    have hIcc_n : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_n : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    -- Instead of direct induction on the inequality, use the exact triangular reindexing:
    clear ih
    have hexact : ∀ m : ℕ,
        ∑ t ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (t - 1), w j * a (t - j) =
          ∑ s ∈ Finset.Icc 1 m, a s * (∑ j ∈ Finset.Icc 1 (m - s), w j) := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        have hIcc_k : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot_k : k + 1 ∉ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc_k, Finset.sum_insert hnot_k, ihk, Finset.sum_insert hnot_k]
        simp only [Nat.add_sub_cancel, Nat.sub_self,
          Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero, zero_add]
        have hsplit : ∑ s ∈ Finset.Icc 1 k, a s * ∑ j ∈ Finset.Icc 1 (k + 1 - s), w j =
            ∑ s ∈ Finset.Icc 1 k, a s * w (k + 1 - s) +
              ∑ s ∈ Finset.Icc 1 k, a s * ∑ j ∈ Finset.Icc 1 (k - s), w j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
          have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
          have hsub_eq : k + 1 - s = (k - s) + 1 := by omega
          have hIcc_sub : Finset.Icc 1 (k + 1 - s) = insert (k + 1 - s) (Finset.Icc 1 (k - s)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot_sub : k + 1 - s ∉ Finset.Icc 1 (k - s) := by
            simp only [Finset.mem_Icc]
            omega
          rw [hIcc_sub, Finset.sum_insert hnot_sub, mul_add]
        rw [hsplit]
        congr 1
        refine Finset.sum_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hjk := (Finset.mem_Icc.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_Icc.mp hj₁).2
          have h2 := (Finset.mem_Icc.mp hj₂).2
          omega
        · intro s hs
          have hs1 := (Finset.mem_Icc.mp hs).1
          have hsk := (Finset.mem_Icc.mp hs).2
          exact ⟨k + 1 - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hjk := (Finset.mem_Icc.mp hj).2
          have hsub : k + 1 - (k + 1 - j) = j := by omega
          rw [hsub, mul_comm]
    rw [hexact (n + 1), Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [mul_comm (∑ j ∈ Finset.Icc 1 K, w j) (a s)]
    refine mul_le_mul_of_nonneg_left ?_ (ha s)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw j)
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩

/-- Weighted geometric convolution sum bound for nonnegative sequences:
`∑_{t=1}^T ∑_{j=1}^{t-1} √(β₂^j (1 - β₂) D₁) a_{t-j} ≤ (2 √D₁ / √(1 - β₂)) ∑_{t=1}^T a_t`. -/
theorem sum_Icc_convolution_sqrt_beta2_le {β₂ D₁ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hD₁ : 0 ≤ D₁) (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        ∑ j ∈ Finset.Icc 1 (t - 1), Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) * a (t - j) ≤
      (2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * ∑ t ∈ Finset.Icc 1 T, a t := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hw : ∀ j, 0 ≤ Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) := fun _ => Real.sqrt_nonneg _
  have hconv := sum_Icc_convolution_le_mul_sum
    (fun j => Real.sqrt (β₂ ^ j * (1 - β₂) * D₁)) a hw ha T T le_rfl
  refine le_trans hconv (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ => ha t))
  have hfactor : ∑ j ∈ Finset.Icc 1 T, Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) =
      Real.sqrt ((1 - β₂) * D₁) * ∑ j ∈ Finset.Icc 1 T, Real.sqrt (β₂ ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg h1β₂.le hD₁),
      show β₂ ^ j * (1 - β₂) * D₁ = (1 - β₂) * D₁ * β₂ ^ j by ring]
  rw [hfactor]
  have hgeom := sum_Icc_sqrt_beta2_pow_le hβ₂0 hβ₂1 T
  have hmul := mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg ((1 - β₂) * D₁))
  have hrhs : Real.sqrt ((1 - β₂) * D₁) * (2 / (1 - β₂)) =
      2 * Real.sqrt D₁ / Real.sqrt (1 - β₂) := by
    rw [Real.sqrt_mul h1β₂.le]
    have hsq : Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂) = 1 - β₂ :=
      Real.mul_self_sqrt h1β₂.le
    have hs_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β₂
    rw [eq_div_iff hs_pos.ne']
    calc Real.sqrt (1 - β₂) * Real.sqrt D₁ * (2 / (1 - β₂)) * Real.sqrt (1 - β₂)
        = 2 * Real.sqrt D₁ * ((Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂)) / (1 - β₂)) := by ring
      _ = 2 * Real.sqrt D₁ := by rw [hsq, div_self h1β₂.ne', mul_one]
  rwa [hrhs] at hmul

end Papers.arxiv_2404_01436
