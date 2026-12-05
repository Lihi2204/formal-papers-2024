module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr

/-!
# Quadratic-Plus-Absolute-Value Optimization (Lemma 4.1)

This module formalizes Lemma 4.1 (`lmm: opt`) of Almani, Shokrollahi, and Sottinen, *Hedging in
Jump Diffusion Model with Transaction Costs* (`arXiv:2408.10785v1`), together with the sharp
correction of its optimal value in the case `b < 0`, proved under standard Lean axioms on
canonical `Mathlib` carriers:

* `Papers.«arxiv-2408.10785».quadAbsObj`: the scalar objective
  `f(x) = a * (x - x₀) ^ 2 + b * |x - x₀| + c` for `a, b, x₀, c, x : ℝ`.
* `Papers.«arxiv-2408.10785».isMinOn_quadAbsObj_of_nonneg` and
  `Papers.«arxiv-2408.10785».eq_of_quadAbsObj_le_of_nonneg`: Lemma 4.1(i), showing that when
  `a > 0` and `b ≥ 0`, `x* = x₀` is the unique global minimizer on `ℝ` with minimum value `c`.
* `Papers.«arxiv-2408.10785».quadAbsObj_ge_of_neg`,
  `Papers.«arxiv-2408.10785».isMinOn_quadAbsObj_of_neg_right`,
  `Papers.«arxiv-2408.10785».isMinOn_quadAbsObj_of_neg_left`, and
  `Papers.«arxiv-2408.10785».isMinOn_quadAbsObj_of_neg_iff`: Lemma 4.1(ii), showing that when
  `a > 0` and `b < 0`, the global minimizers on `ℝ` are precisely the two distinct points
  `x* = x₀ ± b / (2 * a)` with sharp minimum value `c - b ^ 2 / (4 * a)`.
* `Papers.«arxiv-2408.10785».erratum_lmm_opt_counterexample`: concrete counterexample demonstrating
  that the optimal value is `c - b ^ 2 / (4 * a)` rather than `0` when `c ≠ b ^ 2 / (4 * a)`.
-/

public section

namespace Papers.arxiv_2408_10785

/-- The quadratic-plus-absolute-value objective function
`f(x) = a * (x - x₀) ^ 2 + b * |x - x₀| + c` from Lemma 4.1 of `arXiv:2408.10785v1`. -/
def quadAbsObj (a b x₀ c x : ℝ) : ℝ :=
  a * (x - x₀) ^ 2 + b * |x - x₀| + c

/-- Function-level unfolding of `quadAbsObj`. -/
theorem quadAbsObj_def :
    quadAbsObj = fun a b x₀ c x ↦ a * (x - x₀) ^ 2 + b * |x - x₀| + c := by
  unfold quadAbsObj
  rfl

/-- Pointwise evaluation of `quadAbsObj`. -/
@[simp]
theorem quadAbsObj_apply (a b x₀ c x : ℝ) :
    quadAbsObj a b x₀ c x = a * (x - x₀) ^ 2 + b * |x - x₀| + c := by
  unfold quadAbsObj
  rfl

/-! ### Lemma 4.1(i): Case `b ≥ 0` -/

/-- At `x = x₀`, the objective `quadAbsObj a b x₀ c` takes the value `c`. -/
theorem quadAbsObj_self (a b x₀ c : ℝ) : quadAbsObj a b x₀ c x₀ = c := by
  simp

/-- When `a ≥ 0` and `b ≥ 0`, `quadAbsObj a b x₀ c x` is bounded below by `c` for every `x`. -/
theorem quadAbsObj_ge_of_nonneg {a b x₀ c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    c ≤ quadAbsObj a b x₀ c x := by
  have h1 : 0 ≤ a * (x - x₀) ^ 2 := mul_nonneg ha (sq_nonneg _)
  have h2 : 0 ≤ b * |x - x₀| := mul_nonneg hb (abs_nonneg _)
  simp only [quadAbsObj_apply]
  linarith

/-- **Lemma 4.1(i), existence**: For `a > 0` and `b ≥ 0`, `x₀` is a global minimizer of
`quadAbsObj a b x₀ c` on `ℝ`. -/
theorem isMinOn_quadAbsObj_of_nonneg {a b x₀ c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsMinOn (quadAbsObj a b x₀ c) Set.univ x₀ := by
  rw [isMinOn_univ_iff]
  intro x
  rw [quadAbsObj_self]
  exact quadAbsObj_ge_of_nonneg ha.le hb x

/-- **Lemma 4.1(i), uniqueness**: For `a > 0` and `b ≥ 0`, any `x` with objective value at most
the value at `x₀` must equal `x₀`. -/
theorem eq_of_quadAbsObj_le_of_nonneg {a b x₀ c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : quadAbsObj a b x₀ c x ≤ quadAbsObj a b x₀ c x₀) : x = x₀ := by
  rw [quadAbsObj_self, quadAbsObj_apply] at hx
  have h2 : 0 ≤ b * |x - x₀| := mul_nonneg hb (abs_nonneg _)
  have h1 : a * (x - x₀) ^ 2 ≤ 0 := by linarith
  have hsq : (x - x₀) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 ha
  have hsq0 : (x - x₀) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Characterization of global minimizers of `quadAbsObj a b x₀ c` when `a > 0` and `b ≥ 0`. -/
theorem isMinOn_quadAbsObj_of_nonneg_iff {a b x₀ c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsMinOn (quadAbsObj a b x₀ c) Set.univ x ↔ x = x₀ := by
  constructor
  · intro h
    exact eq_of_quadAbsObj_le_of_nonneg ha hb (isMinOn_univ_iff.mp h x₀)
  · rintro rfl
    exact isMinOn_quadAbsObj_of_nonneg ha hb

/-! ### Lemma 4.1(ii): Case `b < 0` (Sharp Minimum Value) -/

/-- Completing the square on the right branch `x₀ ≤ x` (when `a ≠ 0`). -/
theorem quadAbsObj_eq_add_sq_of_nonneg {a b x₀ c x : ℝ} (ha : a ≠ 0) (hx : x₀ ≤ x) :
    quadAbsObj a b x₀ c x = a * ((x - x₀) + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
  rw [quadAbsObj_apply, abs_of_nonneg (sub_nonneg.mpr hx)]
  field_simp [ha]
  ring

/-- Completing the square on the left branch `x ≤ x₀` (when `a ≠ 0`). -/
theorem quadAbsObj_eq_sub_sq_of_le {a b x₀ c x : ℝ} (ha : a ≠ 0) (hx : x ≤ x₀) :
    quadAbsObj a b x₀ c x = a * ((x - x₀) - b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
  rw [quadAbsObj_apply, abs_of_nonpos (sub_nonpos.mpr hx)]
  field_simp [ha]
  ring

/-- Value of `quadAbsObj a b x₀ c` at `x₀ - b / (2 * a)` for `a > 0`, `b < 0`. -/
theorem quadAbsObj_min_val_right {a b x₀ c : ℝ} (ha : 0 < a) (hb : b < 0) :
    quadAbsObj a b x₀ c (x₀ - b / (2 * a)) = c - b ^ 2 / (4 * a) := by
  have hdiv : b / (2 * a) < 0 := div_neg_of_neg_of_pos hb (by positivity)
  have hx : x₀ ≤ x₀ - b / (2 * a) := by linarith
  rw [quadAbsObj_eq_add_sq_of_nonneg ha.ne' hx]
  ring

/-- Value of `quadAbsObj a b x₀ c` at `x₀ + b / (2 * a)` for `a > 0`, `b < 0`. -/
theorem quadAbsObj_min_val_left {a b x₀ c : ℝ} (ha : 0 < a) (hb : b < 0) :
    quadAbsObj a b x₀ c (x₀ + b / (2 * a)) = c - b ^ 2 / (4 * a) := by
  have hdiv : b / (2 * a) < 0 := div_neg_of_neg_of_pos hb (by positivity)
  have hx : x₀ + b / (2 * a) ≤ x₀ := by linarith
  rw [quadAbsObj_eq_sub_sq_of_le ha.ne' hx]
  ring

/-- Sharp global lower bound `c - b ^ 2 / (4 * a) ≤ quadAbsObj a b x₀ c x` for `a > 0`. -/
theorem quadAbsObj_ge_of_neg {a b x₀ c : ℝ} (ha : 0 < a) (x : ℝ) :
    c - b ^ 2 / (4 * a) ≤ quadAbsObj a b x₀ c x := by
  rcases le_total x₀ x with hx | hx
  · rw [quadAbsObj_eq_add_sq_of_nonneg ha.ne' hx]
    have hsq : 0 ≤ a * ((x - x₀) + b / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith
  · rw [quadAbsObj_eq_sub_sq_of_le ha.ne' hx]
    have hsq : 0 ≤ a * ((x - x₀) - b / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith

/-- **Lemma 4.1(ii), right minimizer**: For `a > 0` and `b < 0`, `x₀ - b / (2 * a)` is a global
minimizer of `quadAbsObj a b x₀ c` on `ℝ`. -/
theorem isMinOn_quadAbsObj_of_neg_right {a b x₀ c : ℝ} (ha : 0 < a) (hb : b < 0) :
    IsMinOn (quadAbsObj a b x₀ c) Set.univ (x₀ - b / (2 * a)) := by
  rw [isMinOn_univ_iff]
  intro x
  rw [quadAbsObj_min_val_right ha hb]
  exact quadAbsObj_ge_of_neg ha x

/-- **Lemma 4.1(ii), left minimizer**: For `a > 0` and `b < 0`, `x₀ + b / (2 * a)` is a global
minimizer of `quadAbsObj a b x₀ c` on `ℝ`. -/
theorem isMinOn_quadAbsObj_of_neg_left {a b x₀ c : ℝ} (ha : 0 < a) (hb : b < 0) :
    IsMinOn (quadAbsObj a b x₀ c) Set.univ (x₀ + b / (2 * a)) := by
  rw [isMinOn_univ_iff]
  intro x
  rw [quadAbsObj_min_val_left ha hb]
  exact quadAbsObj_ge_of_neg ha x

/-- **Lemma 4.1(ii), full characterization**: For `a > 0` and `b < 0`, `x` is a global minimizer
of `quadAbsObj a b x₀ c` on `ℝ` if and only if `x = x₀ + b / (2 * a)` or `x = x₀ - b / (2 * a)`. -/
theorem isMinOn_quadAbsObj_of_neg_iff {a b x₀ c x : ℝ} (ha : 0 < a) (hb : b < 0) :
    IsMinOn (quadAbsObj a b x₀ c) Set.univ x ↔
      x = x₀ + b / (2 * a) ∨ x = x₀ - b / (2 * a) := by
  constructor
  · intro h
    have hle : quadAbsObj a b x₀ c x ≤ c - b ^ 2 / (4 * a) := by
      simpa only [quadAbsObj_min_val_right ha hb] using isMinOn_univ_iff.mp h (x₀ - b / (2 * a))
    rcases le_total x₀ x with hx | hx
    · right
      rw [quadAbsObj_eq_add_sq_of_nonneg ha.ne' hx] at hle
      have hsq : ((x - x₀) + b / (2 * a)) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ha
      have h0 : (x - x₀) + b / (2 * a) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
    · left
      rw [quadAbsObj_eq_sub_sq_of_le ha.ne' hx] at hle
      have hsq : ((x - x₀) - b / (2 * a)) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ha
      have h0 : (x - x₀) - b / (2 * a) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
  · rintro (rfl | rfl)
    · exact isMinOn_quadAbsObj_of_neg_left ha hb
    · exact isMinOn_quadAbsObj_of_neg_right ha hb

/-- Distinctness of the two minimizers `x₀ ± b / (2 * a)` when `a > 0` and `b < 0`. -/
theorem minimizers_ne_of_neg {a b x₀ : ℝ} (ha : 0 < a) (hb : b < 0) :
    x₀ + b / (2 * a) ≠ x₀ - b / (2 * a) := by
  have hdiv : b / (2 * a) < 0 := div_neg_of_neg_of_pos hb (by positivity)
  linarith

/-! ### Concrete Counterexample to the Minimum Value `0` in Lemma 4.1(ii) -/

/-- Concrete counterexample (`a = 1`, `b = -2`, `x₀ = 0`, `c = 2`) satisfying all standing
hypotheses (`a > 0`, `b < 0`, `c ≥ 0`) of Lemma 4.1(ii): the global minimizers on `ℝ` are
`x* = ±1`, where `f(±1) = c - b ^ 2 / (4 * a) = 2 - 4 / 4 = 1 ≠ 0`, refuting the paper's stated
optimal value `f(x*) = 0`. -/
theorem erratum_lmm_opt_counterexample :
    (0 : ℝ) < 1 ∧ (-2 : ℝ) < 0 ∧ (0 : ℝ) ≤ 2 ∧
    IsMinOn (quadAbsObj 1 (-2) 0 2) Set.univ 1 ∧
    IsMinOn (quadAbsObj 1 (-2) 0 2) Set.univ (-1) ∧
    quadAbsObj 1 (-2) 0 2 1 ≠ 0 ∧
    quadAbsObj 1 (-2) 0 2 (-1) ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · convert isMinOn_quadAbsObj_of_neg_right (a := 1) (b := -2) (x₀ := 0) (c := 2)
      (by norm_num) (by norm_num) using 1
    norm_num
  · convert isMinOn_quadAbsObj_of_neg_left (a := 1) (b := -2) (x₀ := 0) (c := 2)
      (by norm_num) (by norm_num) using 1
    norm_num
  · simp
  · simp

end Papers.arxiv_2408_10785

end
