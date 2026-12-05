module

/- Source paper attribution (adapted work):
   Adapted from: Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek,
   "Explicit inverse of symmetric, tridiagonal near Toeplitz matrices with
   strictly diagonally dominant Toeplitz part", arXiv:2406.01035 (v1),
   https://arxiv.org/abs/2406.01035. Copyright (c) 2024 Bakytzhan Kurmanbek,
   Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Characteristic Roots and Gamma Sequences for Tridiagonal Toeplitz Matrices

For a real diagonal parameter `b` with `|b| > 2`, the symmetric tridiagonal Toeplitz matrix
`tridiag(-1, b, -1)` has characteristic polynomial `p(r) = -r^2 + b r - 1` with distinct nonzero
real roots `r₁ = (b + √(b^2 - 4)) / 2` and `r₂ = (b - √(b^2 - 4)) / 2`. The entries, trace, row
sums, and `∞`-norm bounds of the inverse of `tridiag(-1, b, -1)` and its corner perturbations are
governed by the root-difference sequence `γ_k = r₁^k - r₂^k` and its real-exponent interpolation
`γ_x = r₁^x - r₂^x`.

This module defines `Matrix.tridiagRootOne`, `Matrix.tridiagRootTwo`, `Matrix.tridiagGamma`, and
`Matrix.tridiagGammaReal`, and develops their algebraic recurrences, Catalan-type product
identities, ratio bounds, finite telescoping sums, sum-of-squares formula, negation symmetries, and
symmetric midpoint/endpoint extremal inequalities.

## Main declarations

* `Matrix.tridiagRootOne`, `Matrix.tridiagRootTwo`: characteristic roots
  `(b ± √(b^2 - 4)) / 2` of `-r^2 + b r - 1 = 0`.
* `Matrix.tridiagGamma`, `Matrix.tridiagGammaReal`: integer-indexed sequence
  `r₁^k - r₂^k` and real-indexed function `r₁^x - r₂^x`.
* `Matrix.tridiagRootOne_add_tridiagRootTwo`, `Matrix.tridiagRootOne_mul_tridiagRootTwo`,
  `Matrix.neg_tridiagRootOne_sq_add_mul_sub_one`, `Matrix.neg_tridiagRootTwo_sq_add_mul_sub_one`:
  Vieta relations and quadratic root equations.
* `Matrix.tridiagRootOne_eq_neg_tridiagRootTwo_neg`,
  `Matrix.tridiagRootTwo_eq_neg_tridiagRootOne_neg`,
  `Matrix.tridiagGamma_eq_neg_one_pow_mul_neg`: reflection symmetries under `b ↦ -b`.
* `Matrix.tridiagGamma_add_two`, `Matrix.tridiagGamma_add_sub_two`,
  `Matrix.tridiagGamma_ratio_bounds`, `Matrix.tridiagGamma_mul_sub_mul`: three-term recurrence,
  consecutive ratio bounds, and product-difference identity.
* `Matrix.tridiagGamma_mul_sub_one_mul`, `Matrix.tridiagGamma_mul_sub_one_mul_rev`,
  `Matrix.tridiagGamma_sq_sub_one_sq`: shifted product and Cassini-type identities.
* `Matrix.sum_Icc_tridiagGamma`, `Matrix.sum_Icc_mul_tridiagGamma`,
  `Matrix.sub_two_mul_sum_tridiagGamma_split`: closed forms for `∑ γ_k`, `∑ k γ_k`, and the split
  convolution sum appearing in `∞`-norm estimates.
* `Matrix.tridiagGamma_succ_div_add_bounds`, `Matrix.tridiagGamma_four_div_add_eq`,
  `Matrix.sub_two_div_lt_tridiagGamma_succ_div_add`,
  `Matrix.tridiagRootOne_lt_tridiagGamma_succ_div_sub`: sharp two-sided bounds on
  `γ_{n+1} / (γ_n ± γ_1)`.
* `Matrix.sum_Icc_tridiagGamma_sq_add_rev_sq_of_abs`,
  `Matrix.sum_Icc_tridiagGamma_sq_add_rev_sq`: closed form for `∑ (γ_i^2 + γ_{n+1-i}^2)`.
* `Matrix.tridiagGammaReal_add_sub_eq`, `Matrix.tridiagGammaReal_add_sub_lt_iff`,
  `Matrix.two_mul_tridiagGammaReal_half_le_add`, `Matrix.tridiagGammaReal_add_le_endpoints`,
  `Matrix.tridiagGamma_add_rev_le_endpoints`, `Matrix.tridiagGamma_half_add_le`,
  `Matrix.tridiagGamma_sub_add_sub_one_le`: symmetric sum factorization and midpoint/endpoint
  extrema.

## Source correspondence

* `arXiv:2406.01035v1`:
  - Section 2 (`Preliminary results`): definitions of `r₁`, `r₂`, `γ_k`, Lemma `\label{lem:gamm1}`,
    Lemma `\label{lem:gamm2}`, and Lemma `\label{lem:gamm3}`
  - Section 3.1: Lemma `\label{lem:sum_squared_gammas}`
  - Section 3.2–3.3: symmetric `γ`-sum identities and extrema used in Lemma `\label{lem:rowsum1}`,
    Theorem `\label{lem:rowsum2}`, and Theorem `\label{theor_upper_bound_2}`
  - Section 4 (`\label{sec:b<-2}`): negation relations for `b < -2`
  - Appendix A (`\label{E}`), Appendix B (`\label{F}`, `\label{id_1}`), and Appendix C (`\label{G}`)
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

/-! ### Characteristic roots and `γ`-sequences -/

/-- The larger characteristic root `r₁ = (b + √(b^2 - 4)) / 2` of `-r^2 + b r - 1 = 0`. -/
noncomputable def tridiagRootOne (b : ℝ) : ℝ := (b + √(b ^ 2 - 4)) / 2

/-- Definitional expansion of `Matrix.tridiagRootOne`. -/
theorem tridiagRootOne_def (b : ℝ) : tridiagRootOne b = (b + √(b ^ 2 - 4)) / 2 := rfl

/-- The smaller characteristic root `r₂ = (b - √(b^2 - 4)) / 2` of `-r^2 + b r - 1 = 0`. -/
noncomputable def tridiagRootTwo (b : ℝ) : ℝ := (b - √(b ^ 2 - 4)) / 2

/-- Definitional expansion of `Matrix.tridiagRootTwo`. -/
theorem tridiagRootTwo_def (b : ℝ) : tridiagRootTwo b = (b - √(b ^ 2 - 4)) / 2 := rfl

/-- The characteristic root-difference sequence `γ_k = r₁^k - r₂^k` for natural exponents `k`. -/
noncomputable def tridiagGamma (b : ℝ) (k : ℕ) : ℝ :=
  tridiagRootOne b ^ k - tridiagRootTwo b ^ k

/-- Definitional expansion of `Matrix.tridiagGamma`. -/
theorem tridiagGamma_def (b : ℝ) (k : ℕ) :
    tridiagGamma b k = tridiagRootOne b ^ k - tridiagRootTwo b ^ k := rfl

/-- Real-exponent interpolation `γ_x = r₁^x - r₂^x` of `Matrix.tridiagGamma`. -/
noncomputable def tridiagGammaReal (b x : ℝ) : ℝ :=
  tridiagRootOne b ^ x - tridiagRootTwo b ^ x

/-- Definitional expansion of `Matrix.tridiagGammaReal`. -/
theorem tridiagGammaReal_def (b x : ℝ) :
    tridiagGammaReal b x = tridiagRootOne b ^ x - tridiagRootTwo b ^ x := rfl

private lemma sq_sub_four_nonneg {b : ℝ} (hb : 2 ≤ |b|) : 0 ≤ b ^ 2 - 4 := by
  have hsq : 4 ≤ |b| ^ 2 := by nlinarith [abs_nonneg b]
  rw [sq_abs] at hsq
  linarith

private lemma sq_sub_four_pos {b : ℝ} (hb : 2 < |b|) : 0 < b ^ 2 - 4 := by
  have hsq : 4 < |b| ^ 2 := by nlinarith [abs_nonneg b]
  rw [sq_abs] at hsq
  linarith

private lemma sqrt_sq_sub_four_pos_of_abs {b : ℝ} (hb : 2 < |b|) : 0 < √(b ^ 2 - 4) :=
  Real.sqrt_pos.2 (sq_sub_four_pos hb)

private lemma sqrt_sq_sub_four_pos {b : ℝ} (hb : 2 < b) : 0 < √(b ^ 2 - 4) :=
  sqrt_sq_sub_four_pos_of_abs (by linarith [le_abs_self b])

private lemma two_le_abs_of_two_lt {b : ℝ} (hb : 2 < b) : 2 ≤ |b| := by
  linarith [le_abs_self b]

private lemma b_sub_two_ne_zero {b : ℝ} (hb : 2 < |b|) : b - 2 ≠ 0 := by
  intro h
  have hb2 : b = 2 := sub_eq_zero.1 h
  subst hb2
  norm_num at hb

/-- Vieta sum identity `r₁ + r₂ = b`. -/
@[simp, grind =]
theorem tridiagRootOne_add_tridiagRootTwo (b : ℝ) :
    tridiagRootOne b + tridiagRootTwo b = b := by
  rw [tridiagRootOne_def, tridiagRootTwo_def]
  ring

/-- Difference of the characteristic roots `r₁ - r₂ = √(b^2 - 4)`. -/
@[simp, grind =]
theorem tridiagRootOne_sub_tridiagRootTwo (b : ℝ) :
    tridiagRootOne b - tridiagRootTwo b = √(b ^ 2 - 4) := by
  rw [tridiagRootOne_def, tridiagRootTwo_def]
  ring

/-- Vieta product identity `r₁ * r₂ = 1` when `2 ≤ |b|`. -/
theorem tridiagRootOne_mul_tridiagRootTwo {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagRootOne b * tridiagRootTwo b = 1 := by
  rw [tridiagRootOne_def, tridiagRootTwo_def]
  have hsq : √(b ^ 2 - 4) ^ 2 = b ^ 2 - 4 := Real.sq_sqrt (sq_sub_four_nonneg hb)
  linarith

/-- Commuted Vieta product identity `r₂ * r₁ = 1` when `2 ≤ |b|`. -/
theorem tridiagRootTwo_mul_tridiagRootOne {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagRootTwo b * tridiagRootOne b = 1 := by
  rw [mul_comm, tridiagRootOne_mul_tridiagRootTwo hb]

/-- `tridiagRootOne b` satisfies the characteristic equation `-r₁^2 + b r₁ - 1 = 0`
for `2 ≤ |b|`. -/
theorem neg_tridiagRootOne_sq_add_mul_sub_one {b : ℝ} (hb : 2 ≤ |b|) :
    -tridiagRootOne b ^ 2 + b * tridiagRootOne b - 1 = 0 := by
  calc
    -tridiagRootOne b ^ 2 + b * tridiagRootOne b - 1 =
        -tridiagRootOne b ^ 2 +
          (tridiagRootOne b + tridiagRootTwo b) * tridiagRootOne b -
          tridiagRootOne b * tridiagRootTwo b := by
      rw [tridiagRootOne_add_tridiagRootTwo, tridiagRootOne_mul_tridiagRootTwo hb]
    _ = 0 := by ring

/-- `tridiagRootTwo b` satisfies the characteristic equation `-r₂^2 + b r₂ - 1 = 0`
for `2 ≤ |b|`. -/
theorem neg_tridiagRootTwo_sq_add_mul_sub_one {b : ℝ} (hb : 2 ≤ |b|) :
    -tridiagRootTwo b ^ 2 + b * tridiagRootTwo b - 1 = 0 := by
  calc
    -tridiagRootTwo b ^ 2 + b * tridiagRootTwo b - 1 =
        -tridiagRootTwo b ^ 2 +
          (tridiagRootOne b + tridiagRootTwo b) * tridiagRootTwo b -
          tridiagRootOne b * tridiagRootTwo b := by
      rw [tridiagRootOne_add_tridiagRootTwo, tridiagRootOne_mul_tridiagRootTwo hb]
    _ = 0 := by ring

/-- Quadratic reduction `r₁^2 = b r₁ - 1` when `2 ≤ |b|`. -/
theorem tridiagRootOne_sq_eq {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagRootOne b ^ 2 = b * tridiagRootOne b - 1 := by
  linarith [neg_tridiagRootOne_sq_add_mul_sub_one hb]

/-- Quadratic reduction `r₂^2 = b r₂ - 1` when `2 ≤ |b|`. -/
theorem tridiagRootTwo_sq_eq {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagRootTwo b ^ 2 = b * tridiagRootTwo b - 1 := by
  linarith [neg_tridiagRootTwo_sq_add_mul_sub_one hb]

/-- `tridiagRootOne b` is nonzero whenever `2 ≤ |b|`. -/
theorem tridiagRootOne_ne_zero {b : ℝ} (hb : 2 ≤ |b|) : tridiagRootOne b ≠ 0 :=
  left_ne_zero_of_mul_eq_one (tridiagRootOne_mul_tridiagRootTwo hb)

/-- `tridiagRootTwo b` is nonzero whenever `2 ≤ |b|`. -/
theorem tridiagRootTwo_ne_zero {b : ℝ} (hb : 2 ≤ |b|) : tridiagRootTwo b ≠ 0 :=
  right_ne_zero_of_mul_eq_one (tridiagRootOne_mul_tridiagRootTwo hb)

/-- Reciprocal relation `r₂ = r₁⁻¹` for `2 ≤ |b|`. -/
theorem tridiagRootTwo_eq_inv_tridiagRootOne_of_abs {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagRootTwo b = (tridiagRootOne b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (tridiagRootOne_mul_tridiagRootTwo hb)

/-! ### Sign and order bounds for `2 < b` -/

/-- For `2 < b`, `b / 2 < r₁`. -/
theorem div_two_lt_tridiagRootOne {b : ℝ} (hb : 2 < b) : b / 2 < tridiagRootOne b := by
  rw [tridiagRootOne_def]
  linarith [sqrt_sq_sub_four_pos hb]

/-- For `2 < b`, `1 < r₁`. -/
theorem one_lt_tridiagRootOne {b : ℝ} (hb : 2 < b) : 1 < tridiagRootOne b := by
  linarith [div_two_lt_tridiagRootOne hb]

/-- For `2 < b`, `0 < r₁`. -/
theorem tridiagRootOne_pos {b : ℝ} (hb : 2 < b) : 0 < tridiagRootOne b := by
  linarith [one_lt_tridiagRootOne hb]

/-- For `2 < b`, `r₁ < b`. -/
theorem tridiagRootOne_lt {b : ℝ} (hb : 2 < b) : tridiagRootOne b < b := by
  rw [tridiagRootOne_def]
  have hlt : √(b ^ 2 - 4) < b := (Real.sqrt_lt' (by linarith)).2 (by linarith)
  linarith

/-- For `2 < b`, `r₂ = r₁⁻¹`. -/
theorem tridiagRootTwo_eq_inv_tridiagRootOne {b : ℝ} (hb : 2 < b) :
    tridiagRootTwo b = (tridiagRootOne b)⁻¹ :=
  tridiagRootTwo_eq_inv_tridiagRootOne_of_abs (two_le_abs_of_two_lt hb)

/-- For `2 < b`, `r₁ = r₂⁻¹`. -/
theorem tridiagRootOne_eq_inv_tridiagRootTwo {b : ℝ} (hb : 2 < b) :
    tridiagRootOne b = (tridiagRootTwo b)⁻¹ := by
  rw [tridiagRootTwo_eq_inv_tridiagRootOne hb, inv_inv]

/-- For `2 < b`, `0 < r₂`. -/
theorem tridiagRootTwo_pos {b : ℝ} (hb : 2 < b) : 0 < tridiagRootTwo b := by
  rw [tridiagRootTwo_eq_inv_tridiagRootOne hb]
  exact inv_pos.2 (tridiagRootOne_pos hb)

/-- For `2 < b`, `r₂ < 1`. -/
theorem tridiagRootTwo_lt_one {b : ℝ} (hb : 2 < b) : tridiagRootTwo b < 1 := by
  rw [tridiagRootTwo_eq_inv_tridiagRootOne hb]
  exact inv_lt_one_of_one_lt₀ (one_lt_tridiagRootOne hb)

/-- For `2 < b`, `r₂ < r₁`. -/
theorem tridiagRootTwo_lt_tridiagRootOne {b : ℝ} (hb : 2 < b) :
    tridiagRootTwo b < tridiagRootOne b := by
  linarith [tridiagRootTwo_lt_one hb, one_lt_tridiagRootOne hb]

/-! ### Negation symmetries (`b ↦ -b`) -/

/-- Reflection symmetry `r₁(b) = -r₂(-b)`. -/
theorem tridiagRootOne_eq_neg_tridiagRootTwo_neg (b : ℝ) :
    tridiagRootOne b = -tridiagRootTwo (-b) := by
  rw [tridiagRootOne_def, tridiagRootTwo_def, neg_sq]
  ring

/-- Reflection symmetry `r₂(b) = -r₁(-b)`. -/
theorem tridiagRootTwo_eq_neg_tridiagRootOne_neg (b : ℝ) :
    tridiagRootTwo b = -tridiagRootOne (-b) := by
  rw [tridiagRootTwo_def, tridiagRootOne_def, neg_sq]
  ring

/-- Value of `tridiagRootOne` at `-b`. -/
theorem tridiagRootOne_neg (b : ℝ) : tridiagRootOne (-b) = -tridiagRootTwo b := by
  rw [tridiagRootTwo_eq_neg_tridiagRootOne_neg, neg_neg]

/-- Value of `tridiagRootTwo` at `-b`. -/
theorem tridiagRootTwo_neg (b : ℝ) : tridiagRootTwo (-b) = -tridiagRootOne b := by
  rw [tridiagRootOne_eq_neg_tridiagRootTwo_neg, neg_neg]

/-- Parity relation `γ_k(b) = (-1)^(k + 1) γ_k(-b)` under sign reversal of `b`. -/
theorem tridiagGamma_eq_neg_one_pow_mul_neg (b : ℝ) (k : ℕ) :
    tridiagGamma b k = (-1 : ℝ) ^ (k + 1) * tridiagGamma (-b) k := by
  rw [tridiagGamma_def, tridiagGamma_def, tridiagRootOne_eq_neg_tridiagRootTwo_neg b,
    tridiagRootTwo_eq_neg_tridiagRootOne_neg b, neg_pow, neg_pow, pow_succ]
  ring

/-- Parity relation `γ_k(-b) = (-1)^(k + 1) γ_k(b)` with `-b` on the left-hand side. -/
theorem tridiagGamma_neg (b : ℝ) (k : ℕ) :
    tridiagGamma (-b) k = (-1 : ℝ) ^ (k + 1) * tridiagGamma b k := by
  simpa only [neg_neg] using tridiagGamma_eq_neg_one_pow_mul_neg (-b) k

/-- Parity relation `r₁(b)^k + r₂(b)^k = (-1)^k (r₁(-b)^k + r₂(-b)^k)` for root power sums. -/
theorem tridiagRootOne_pow_add_tridiagRootTwo_pow_eq_neg (b : ℝ) (k : ℕ) :
    tridiagRootOne b ^ k + tridiagRootTwo b ^ k =
      (-1 : ℝ) ^ k * (tridiagRootOne (-b) ^ k + tridiagRootTwo (-b) ^ k) := by
  rw [tridiagRootOne_eq_neg_tridiagRootTwo_neg b, tridiagRootTwo_eq_neg_tridiagRootOne_neg b,
    neg_pow, neg_pow]
  ring

/-! ### Base values, positivity, monotonicity, and half-power square identities -/

/-- Base value `γ_0 = 0`. -/
@[simp, grind =]
theorem tridiagGamma_zero (b : ℝ) : tridiagGamma b 0 = 0 := by
  simp [tridiagGamma_def]

/-- Base value `γ_1 = √(b^2 - 4)`. -/
theorem tridiagGamma_one (b : ℝ) : tridiagGamma b 1 = √(b ^ 2 - 4) := by
  rw [tridiagGamma_def, pow_one, pow_one, tridiagRootOne_sub_tridiagRootTwo]

/-- Base value `γ_2 = b √(b^2 - 4)`. -/
theorem tridiagGamma_two (b : ℝ) : tridiagGamma b 2 = b * √(b ^ 2 - 4) := by
  calc
    tridiagGamma b 2 =
        (tridiagRootOne b + tridiagRootTwo b) * (tridiagRootOne b - tridiagRootTwo b) := by
      rw [tridiagGamma_def]
      ring
    _ = b * √(b ^ 2 - 4) := by
      rw [tridiagRootOne_add_tridiagRootTwo, tridiagRootOne_sub_tridiagRootTwo]

/-- Relation `γ_2 = b γ_1`. -/
theorem tridiagGamma_two_eq_mul_one (b : ℝ) : tridiagGamma b 2 = b * tridiagGamma b 1 := by
  rw [tridiagGamma_two, tridiagGamma_one]

/-- Base value `γ_0 = 0` for the real-indexed interpolation. -/
@[simp, grind =]
theorem tridiagGammaReal_zero (b : ℝ) : tridiagGammaReal b 0 = 0 := by
  simp [tridiagGammaReal_def]

/-- Compatibility `tridiagGammaReal b (k : ℝ) = tridiagGamma b k` at natural arguments. -/
@[simp, grind =]
theorem tridiagGammaReal_natCast (b : ℝ) (k : ℕ) :
    tridiagGammaReal b (k : ℝ) = tridiagGamma b k := by
  simp [tridiagGammaReal_def, tridiagGamma_def]

/-- Strict monotonicity of `k ↦ γ_k` on `ℕ` when `2 < b`. -/
theorem strictMono_tridiagGamma {b : ℝ} (hb : 2 < b) : StrictMono (tridiagGamma b) := by
  intro j k hjk
  rw [tridiagGamma_def, tridiagGamma_def]
  have hr1 : tridiagRootOne b ^ j < tridiagRootOne b ^ k :=
    pow_lt_pow_right₀ (one_lt_tridiagRootOne hb) hjk
  have hr2 : tridiagRootTwo b ^ k < tridiagRootTwo b ^ j :=
    pow_lt_pow_right_of_lt_one₀ (tridiagRootTwo_pos hb) (tridiagRootTwo_lt_one hb) hjk
  linarith

/-- Positivity `0 < γ_k` for `2 < b` and `1 ≤ k`. -/
theorem tridiagGamma_pos {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 1 ≤ k) : 0 < tridiagGamma b k := by
  simpa only [tridiagGamma_zero] using strictMono_tridiagGamma hb (Nat.pos_of_ne_zero (by omega))

/-- Nonnegativity `0 ≤ γ_k` for `2 < b` and all `k : ℕ`. -/
theorem tridiagGamma_nonneg {b : ℝ} (hb : 2 < b) (k : ℕ) : 0 ≤ tridiagGamma b k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (tridiagGamma_pos hb (Nat.one_le_iff_ne_zero.2 hk)).le

/-- Nonvanishing `γ_k ≠ 0` whenever `2 < |b|` and `1 ≤ k`. -/
theorem tridiagGamma_ne_zero {b : ℝ} (hb : 2 < |b|) {k : ℕ} (hk : 1 ≤ k) :
    tridiagGamma b k ≠ 0 := by
  rcases lt_abs.1 hb with hb_pos | hb_neg
  · exact (tridiagGamma_pos hb_pos hk).ne'
  · rw [tridiagGamma_eq_neg_one_pow_mul_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (tridiagGamma_pos hb_neg hk).ne'

/-- Strict monotonicity of `x ↦ tridiagGammaReal b x` on `ℝ` when `2 < b`. -/
theorem strictMono_tridiagGammaReal {b : ℝ} (hb : 2 < b) : StrictMono (tridiagGammaReal b) := by
  intro x y hxy
  rw [tridiagGammaReal_def, tridiagGammaReal_def]
  have hr1 : tridiagRootOne b ^ x < tridiagRootOne b ^ y :=
    Real.rpow_lt_rpow_of_exponent_lt (one_lt_tridiagRootOne hb) hxy
  have hr2 : tridiagRootTwo b ^ y < tridiagRootTwo b ^ x :=
    Real.rpow_lt_rpow_of_exponent_gt (tridiagRootTwo_pos hb) (tridiagRootTwo_lt_one hb) hxy
  linarith

/-- Positivity `0 < tridiagGammaReal b x` for `2 < b` and `0 < x`. -/
theorem tridiagGammaReal_pos {b : ℝ} (hb : 2 < b) {x : ℝ} (hx : 0 < x) :
    0 < tridiagGammaReal b x := by
  simpa only [tridiagGammaReal_zero] using strictMono_tridiagGammaReal hb hx

/-- Square identity `γ_k^2 + 2 = r₁^(2k) + r₂^(2k)` when `2 ≤ |b|`. -/
theorem tridiagGamma_sq_add_two {b : ℝ} (hb : 2 ≤ |b|) (k : ℕ) :
    tridiagGamma b k ^ 2 + 2 = tridiagRootOne b ^ (2 * k) + tridiagRootTwo b ^ (2 * k) := by
  rw [tridiagGamma_def]
  have hmul : tridiagRootOne b ^ k * tridiagRootTwo b ^ k = 1 := by
    rw [← mul_pow, tridiagRootOne_mul_tridiagRootTwo hb, one_pow]
  have hp1 : tridiagRootOne b ^ (2 * k) = (tridiagRootOne b ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have hp2 : tridiagRootTwo b ^ (2 * k) = (tridiagRootTwo b ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hp1, hp2]
  linear_combination -2 * hmul

/-- Half-index square identity `γ_{(n+1)/2}^2 + 2 = r₁^(n+1) + r₂^(n+1)` for `2 < b`. -/
theorem tridiagGammaReal_half_sq_add_two {b : ℝ} (hb : 2 < b) (n : ℕ) :
    tridiagGammaReal b (((n : ℝ) + 1) / 2) ^ 2 + 2 =
      tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1) := by
  set y : ℝ := ((n : ℝ) + 1) / 2
  have hr1 : 0 ≤ tridiagRootOne b := (tridiagRootOne_pos hb).le
  have hr2 : 0 ≤ tridiagRootTwo b := (tridiagRootTwo_pos hb).le
  have hy2 : y * 2 = ((n + 1 : ℕ) : ℝ) := by
    simp only [y, Nat.cast_add, Nat.cast_one]
    ring
  have hmul : tridiagRootOne b ^ y * tridiagRootTwo b ^ y = 1 := by
    rw [← Real.mul_rpow hr1 hr2, tridiagRootOne_mul_tridiagRootTwo (two_le_abs_of_two_lt hb),
      Real.one_rpow]
  have hp1 : (tridiagRootOne b ^ y) ^ 2 = tridiagRootOne b ^ (n + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr1, Nat.cast_ofNat, hy2, Real.rpow_natCast]
  have hp2 : (tridiagRootTwo b ^ y) ^ 2 = tridiagRootTwo b ^ (n + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr2, Nat.cast_ofNat, hy2, Real.rpow_natCast]
  rw [tridiagGammaReal_def]
  linear_combination hp1 + hp2 - 2 * hmul

/-- Integer half-index square identity `γ_{(n+1)/2}^2 + 2 = r₁^(n+1) + r₂^(n+1)` for odd `n`
and `2 ≤ |b|`. -/
theorem tridiagGamma_half_sq_add_two_of_odd {b : ℝ} (hb : 2 ≤ |b|) {n : ℕ} (hn : Odd n) :
    tridiagGamma b ((n + 1) / 2) ^ 2 + 2 =
      tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1) := by
  obtain ⟨m, rfl⟩ := hn
  have hm1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hm2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [hm1, hm2, tridiagGamma_sq_add_two hb]

/-! ### Three-term recurrence, consecutive ratios, and Catalan-type product identities -/

/-- Three-term recurrence `γ_{k+2} + γ_k = b γ_{k+1}` for `2 ≤ |b|`. -/
theorem tridiagGamma_add_two {b : ℝ} (hb : 2 ≤ |b|) (k : ℕ) :
    tridiagGamma b (k + 2) + tridiagGamma b k = b * tridiagGamma b (k + 1) := by
  rw [tridiagGamma_def, tridiagGamma_def, tridiagGamma_def]
  have h1 := tridiagRootOne_sq_eq hb
  have h2 := tridiagRootTwo_sq_eq hb
  calc
    tridiagRootOne b ^ (k + 2) - tridiagRootTwo b ^ (k + 2) +
        (tridiagRootOne b ^ k - tridiagRootTwo b ^ k) =
        tridiagRootOne b ^ k * (tridiagRootOne b ^ 2 + 1) -
          tridiagRootTwo b ^ k * (tridiagRootTwo b ^ 2 + 1) := by ring
    _ = tridiagRootOne b ^ k * (b * tridiagRootOne b) -
          tridiagRootTwo b ^ k * (b * tridiagRootTwo b) := by rw [h1, h2]; ring
    _ = b * (tridiagRootOne b ^ (k + 1) - tridiagRootTwo b ^ (k + 1)) := by ring

/-- Shifted three-term recurrence `γ_k + γ_{k-2} = b γ_{k-1}` for `2 ≤ |b|` and `2 ≤ k`. -/
theorem tridiagGamma_add_sub_two_of_abs {b : ℝ} (hb : 2 ≤ |b|) {k : ℕ} (hk : 2 ≤ k) :
    tridiagGamma b k + tridiagGamma b (k - 2) = b * tridiagGamma b (k - 1) := by
  have hk2 : k = k - 2 + 2 := by omega
  have hk1 : k - 1 = k - 2 + 1 := by omega
  conv_lhs => rw [hk2]
  rw [hk1]
  exact tridiagGamma_add_two hb (k - 2)

/-- Three-term recurrence `γ_k + γ_{k-2} = b γ_{k-1}` for `2 < b` and `2 ≤ k`. -/
theorem tridiagGamma_add_sub_two {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 2 ≤ k) :
    tridiagGamma b k + tridiagGamma b (k - 2) = b * tridiagGamma b (k - 1) :=
  tridiagGamma_add_sub_two_of_abs (two_le_abs_of_two_lt hb) hk

private lemma tridiagGamma_succ_sub_rootOne_mul (b : ℝ) (k : ℕ) :
    tridiagGamma b (k + 1) - tridiagRootOne b * tridiagGamma b k =
      tridiagRootTwo b ^ k * tridiagGamma b 1 := by
  rw [tridiagGamma_def, tridiagGamma_def, tridiagGamma_def]
  ring

/-- Strict lower ratio bound `r₁ < γ_{k+1} / γ_k` for `2 < b` and `1 ≤ k`. -/
theorem tridiagRootOne_lt_tridiagGamma_div {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 1 ≤ k) :
    tridiagRootOne b < tridiagGamma b (k + 1) / tridiagGamma b k := by
  rw [lt_div_iff₀ (tridiagGamma_pos hb hk)]
  have hdiff := tridiagGamma_succ_sub_rootOne_mul b k
  have hpos : 0 < tridiagRootTwo b ^ k * tridiagGamma b 1 :=
    mul_pos (pow_pos (tridiagRootTwo_pos hb) k) (tridiagGamma_pos hb le_rfl)
  linarith

/-- Upper ratio bound `γ_{k+1} / γ_k ≤ b` for `2 < b` and `1 ≤ k`. -/
theorem tridiagGamma_div_le {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 1 ≤ k) :
    tridiagGamma b (k + 1) / tridiagGamma b k ≤ b := by
  rw [div_le_iff₀ (tridiagGamma_pos hb hk), mul_comm]
  have hrec := tridiagGamma_add_two (two_le_abs_of_two_lt hb) (k - 1)
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hk0 : k - 1 + 1 = k := by omega
  rw [hk1, hk0] at hrec
  linarith [tridiagGamma_nonneg hb (k - 1)]

/-- Strict upper ratio bound `γ_{k+1} / γ_k < b` for `2 < b` and `2 ≤ k`. -/
theorem tridiagGamma_div_lt {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 2 ≤ k) :
    tridiagGamma b (k + 1) / tridiagGamma b k < b := by
  rw [div_lt_iff₀ (tridiagGamma_pos hb (by omega)), mul_comm]
  have hrec := tridiagGamma_add_two (two_le_abs_of_two_lt hb) (k - 1)
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hk0 : k - 1 + 1 = k := by omega
  rw [hk1, hk0] at hrec
  linarith [tridiagGamma_pos hb (by omega : 1 ≤ k - 1)]

/-- Two-sided ratio bounds `b / 2 < r₁ ≤ γ_{k+1} / γ_k ≤ b` for `2 < b` and `2 ≤ k`. -/
theorem tridiagGamma_ratio_bounds {b : ℝ} (hb : 2 < b) {k : ℕ} (hk : 2 ≤ k) :
    b / 2 < tridiagRootOne b ∧
      tridiagRootOne b ≤ tridiagGamma b (k + 1) / tridiagGamma b k ∧
      tridiagGamma b (k + 1) / tridiagGamma b k ≤ b :=
  ⟨div_two_lt_tridiagRootOne hb, (tridiagRootOne_lt_tridiagGamma_div hb (by omega)).le,
    (tridiagGamma_div_lt hb hk).le⟩

private noncomputable def rootPowSum (b : ℝ) (k : ℕ) : ℝ :=
  tridiagRootOne b ^ k + tridiagRootTwo b ^ k

private lemma tridiagGamma_mul_eq_rootPowSum_of_le {b : ℝ} (hb : 2 ≤ |b|) {p q : ℕ} (hpq : q ≤ p) :
    tridiagGamma b p * tridiagGamma b q = rootPowSum b (p + q) - rootPowSum b (p - q) := by
  have hp : p = p - q + q := (Nat.sub_add_cancel hpq).symm
  have hmul : tridiagRootOne b ^ q * tridiagRootTwo b ^ q = 1 := by
    rw [← mul_pow, tridiagRootOne_mul_tridiagRootTwo hb, one_pow]
  have hr1 : tridiagRootOne b ^ p * tridiagRootTwo b ^ q = tridiagRootOne b ^ (p - q) := by
    conv_lhs => rw [hp, pow_add, mul_assoc, hmul, mul_one]
  have hr2 : tridiagRootTwo b ^ p * tridiagRootOne b ^ q = tridiagRootTwo b ^ (p - q) := by
    conv_lhs => rw [hp, pow_add, mul_assoc, mul_comm (tridiagRootTwo b ^ q), hmul, mul_one]
  rw [tridiagGamma_def, tridiagGamma_def, rootPowSum, rootPowSum, pow_add, pow_add]
  linear_combination -hr1 - hr2

private lemma tridiagGamma_mul_eq_rootPowSum {b : ℝ} (hb : 2 ≤ |b|) (p q : ℕ) :
    tridiagGamma b p * tridiagGamma b q =
      rootPowSum b (p + q) - rootPowSum b ((p - q) + (q - p)) := by
  rcases le_total q p with hpq | hqp
  · have hsub : q - p = 0 := Nat.sub_eq_zero_of_le hpq
    rw [hsub, add_zero, tridiagGamma_mul_eq_rootPowSum_of_le hb hpq]
  · have hsub : p - q = 0 := Nat.sub_eq_zero_of_le hqp
    rw [hsub, zero_add, mul_comm, add_comm p q, tridiagGamma_mul_eq_rootPowSum_of_le hb hqp]

/-- Catalan-type identity `γ_{n+1-i} γ_{i+1} - γ_i γ_{n-i} = γ_{n+1} γ_1` for `2 ≤ |b|` and
`i ≤ n`. -/
theorem tridiagGamma_mul_sub_mul_of_abs {b : ℝ} (hb : 2 ≤ |b|) {n i : ℕ} (hi : i ≤ n) :
    tridiagGamma b (n + 1 - i) * tridiagGamma b (i + 1) -
        tridiagGamma b i * tridiagGamma b (n - i) =
      tridiagGamma b (n + 1) * tridiagGamma b 1 := by
  have h1 : n + 1 - i + (i + 1) = n + 2 := by omega
  have h2 : i + (n - i) = n := by omega
  have h3 : (n + 1 - i - (i + 1)) + (i + 1 - (n + 1 - i)) =
      (i - (n - i)) + (n - i - i) := by omega
  rw [tridiagGamma_mul_eq_rootPowSum hb (n + 1 - i) (i + 1),
    tridiagGamma_mul_eq_rootPowSum hb i (n - i),
    tridiagGamma_mul_eq_rootPowSum_of_le hb (Nat.le_add_left 1 n), h1, h2, h3]
  simp only [Nat.add_sub_cancel]
  ring

/-- Catalan-type identity `γ_{n+1-i} γ_{i+1} - γ_i γ_{n-i} = γ_{n+1} γ_1` for `2 < b` and
`i ≤ n`. -/
theorem tridiagGamma_mul_sub_mul {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi : i ≤ n) :
    tridiagGamma b (n + 1 - i) * tridiagGamma b (i + 1) -
        tridiagGamma b i * tridiagGamma b (n - i) =
      tridiagGamma b (n + 1) * tridiagGamma b 1 :=
  tridiagGamma_mul_sub_mul_of_abs (two_le_abs_of_two_lt hb) hi

/-- Shifted product identity `γ_n γ_{n+1-j} - γ_1 γ_j = γ_{n+1} γ_{n-j}` for `2 ≤ |b|` and
`1 ≤ j ≤ n`. -/
theorem tridiagGamma_mul_sub_one_mul {b : ℝ} (hb : 2 ≤ |b|) {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    tridiagGamma b n * tridiagGamma b (n + 1 - j) - tridiagGamma b 1 * tridiagGamma b j =
      tridiagGamma b (n + 1) * tridiagGamma b (n - j) := by
  have h1 : n + 1 - j ≤ n := by omega
  have h2 : n - j ≤ n + 1 := by omega
  have ha : n + (n + 1 - j) = n + 1 + (n - j) := by omega
  have hb1 : n - (n + 1 - j) = j - 1 := by omega
  have hd : n + 1 - (n - j) = j + 1 := by omega
  rw [tridiagGamma_mul_eq_rootPowSum_of_le hb h1, mul_comm (tridiagGamma b 1),
    tridiagGamma_mul_eq_rootPowSum_of_le hb hj1,
    tridiagGamma_mul_eq_rootPowSum_of_le hb h2, ha, hb1, hd]
  ring

/-- Reversed shifted product identity `γ_j γ_n - γ_1 γ_{n+1-j} = γ_{n+1} γ_{j-1}` for `2 ≤ |b|`
and `1 ≤ j ≤ n`. -/
theorem tridiagGamma_mul_sub_one_mul_rev {b : ℝ} (hb : 2 ≤ |b|) {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    tridiagGamma b j * tridiagGamma b n - tridiagGamma b 1 * tridiagGamma b (n + 1 - j) =
      tridiagGamma b (n + 1) * tridiagGamma b (j - 1) := by
  have h := tridiagGamma_mul_sub_one_mul hb (by omega : 1 ≤ n + 1 - j) (by omega : n + 1 - j ≤ n)
  have h1 : n + 1 - (n + 1 - j) = j := by omega
  have h2 : n - (n + 1 - j) = j - 1 := by omega
  rw [h1, h2, mul_comm (tridiagGamma b n)] at h
  exact h

/-- Cassini-type identity `γ_n^2 - γ_1^2 = γ_{n+1} γ_{n-1}` for `2 ≤ |b|` and `1 ≤ n`. -/
theorem tridiagGamma_sq_sub_one_sq {b : ℝ} (hb : 2 ≤ |b|) {n : ℕ} (hn : 1 ≤ n) :
    tridiagGamma b n ^ 2 - tridiagGamma b 1 ^ 2 =
      tridiagGamma b (n + 1) * tridiagGamma b (n - 1) := by
  simpa only [sq, Nat.add_sub_cancel] using tridiagGamma_mul_sub_one_mul hb le_rfl hn

/-! ### Finite telescoping sums of `γ_k` and `k γ_k` -/

/-- Closed form `∑_{k=1}^p γ_k = (b - 2)⁻¹ (γ_{p+1} - γ_p - γ_1)` for `2 < |b|`. -/
theorem sum_Icc_tridiagGamma {b : ℝ} (hb : 2 < |b|) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 p, tridiagGamma b k =
      1 / (b - 2) * (tridiagGamma b (p + 1) - tridiagGamma b p - tridiagGamma b 1) := by
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero hb
  have habs : 2 ≤ |b| := hb.le
  induction p with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 q), ih]
    have hrec := tridiagGamma_add_two habs q
    field_simp [hb2]
    linarith

/-- Closed form `∑_{k=1}^p k γ_k = (b - 2)⁻¹ (p γ_{p+1} - (p + 1) γ_p)` for `2 < |b|`. -/
theorem sum_Icc_mul_tridiagGamma {b : ℝ} (hb : 2 < |b|) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 p, (k : ℝ) * tridiagGamma b k =
      1 / (b - 2) * ((p : ℝ) * tridiagGamma b (p + 1) - ((p : ℝ) + 1) * tridiagGamma b p) := by
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero hb
  have habs : 2 ≤ |b| := hb.le
  induction p with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 q), ih, Nat.cast_add, Nat.cast_one]
    have hrec := tridiagGamma_add_two habs q
    field_simp [hb2]
    linear_combination ((q : ℝ) + 1) * hrec.symm

private lemma sub_two_mul_sum_Icc_tridiagGamma {b : ℝ} (hb : 2 < |b|) (p : ℕ) :
    (b - 2) * ∑ k ∈ Finset.Icc 1 p, tridiagGamma b k =
      tridiagGamma b (p + 1) - tridiagGamma b p - tridiagGamma b 1 := by
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero hb
  rw [sum_Icc_tridiagGamma hb p]
  field_simp [hb2]

private lemma sum_Icc_split {f : ℕ → ℝ} {i n : ℕ} (hin : i ≤ n) :
    (∑ j ∈ Finset.Icc 1 i, f j) + (∑ j ∈ Finset.Icc (i + 1) n, f j) =
      ∑ j ∈ Finset.Icc 1 n, f j := by
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    rw [Finset.sum_Icc_succ_top (by omega : i + 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ih]

private lemma sum_Icc_tridiagGamma_pred (b : ℝ) {i : ℕ} (hi1 : 1 ≤ i) :
    ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (j - 1) =
      ∑ k ∈ Finset.Icc 1 (i - 1), tridiagGamma b k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  clear hi1
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]

private lemma sum_Icc_rev_shift (f : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ Finset.Icc (i + 1) n, f (n + 1 - j) = ∑ k ∈ Finset.Icc 1 (n - i), f k := by
  refine Finset.sum_bij (fun j _ ↦ n + 1 - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    refine ⟨n + 1 - k, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hk ⊢ <;> omega

private lemma sum_Icc_rev (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f (n + 1 - j) = ∑ j ∈ Finset.Icc 1 n, f j := by
  simpa only [zero_add, Nat.sub_zero] using sum_Icc_rev_shift f 0 n

/-- Exact telescoping evaluation of the split `γ`-convolution sum occurring in `∞`-norm bounds:
for `2 < |b|` and `1 ≤ i ≤ n`, multiplying the two-part sum by `b - 2` yields
`γ_{n+1} (γ_{n-i} + γ_{i-1}) - γ_{n-1} (γ_{n+1-i} + γ_i)`. -/
theorem sub_two_mul_sum_tridiagGamma_split {b : ℝ} (hb : 2 < |b|) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    (b - 2) * ((∑ j ∈ Finset.Icc 1 i,
          (tridiagGamma b (n + 1 - i) * tridiagGamma b (n - j) +
            tridiagGamma b i * tridiagGamma b (j - 1))) +
        (∑ j ∈ Finset.Icc (i + 1) n,
          (tridiagGamma b (n + 1 - j) * tridiagGamma b (n - i) +
            tridiagGamma b j * tridiagGamma b (i - 1)))) =
      tridiagGamma b (n + 1) * (tridiagGamma b (n - i) + tridiagGamma b (i - 1)) -
        tridiagGamma b (n - 1) * (tridiagGamma b (n + 1 - i) + tridiagGamma b i) := by
  have habs : 2 ≤ |b| := hb.le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hs2 : (b - 2) * ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (j - 1) =
      tridiagGamma b i - tridiagGamma b (i - 1) - tridiagGamma b 1 := by
    rw [sum_Icc_tridiagGamma_pred b hi1, sub_two_mul_sum_Icc_tridiagGamma hb (i - 1),
      Nat.sub_add_cancel hi1]
  have hs3 : (b - 2) * ∑ j ∈ Finset.Icc (i + 1) n, tridiagGamma b (n + 1 - j) =
      tridiagGamma b (n + 1 - i) - tridiagGamma b (n - i) - tridiagGamma b 1 := by
    rw [sum_Icc_rev_shift (tridiagGamma b) i n, sub_two_mul_sum_Icc_tridiagGamma hb (n - i)]
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [hsub]
  have hs4 : (b - 2) * ∑ j ∈ Finset.Icc (i + 1) n, tridiagGamma b j =
      tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b (i + 1) + tridiagGamma b i := by
    have hsp := congrArg ((b - 2) * ·) (sum_Icc_split (f := tridiagGamma b) hin)
    rw [mul_add, sub_two_mul_sum_Icc_tridiagGamma hb i,
      sub_two_mul_sum_Icc_tridiagGamma hb n] at hsp
    linarith
  rcases eq_or_lt_of_le hin with rfl | hlt
  · have hs1 : (b - 2) * ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (i - j) =
        tridiagGamma b i - tridiagGamma b (i - 1) - tridiagGamma b 1 := by
      have hrev : ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (i - j) =
          ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (j - 1) := by
        rw [← sum_Icc_rev (fun j ↦ tridiagGamma b (j - 1)) i]
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        simp only [Finset.mem_Icc] at hj
        exact congrArg (tridiagGamma b) (by omega)
      rw [hrev, hs2]
    have hcas := tridiagGamma_sq_sub_one_sq habs hi1
    have hsub0 : i + 1 - i = 1 := by omega
    simp only [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self i), Finset.sum_empty, zero_mul, add_zero,
      hsub0, Nat.sub_self, tridiagGamma_zero, zero_add]
    linear_combination tridiagGamma b 1 * hs1 + tridiagGamma b i * hs2 + hcas
  · have hs1 : (b - 2) * ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (n - j) =
        tridiagGamma b n - tridiagGamma b (n - 1) - tridiagGamma b (n - i) +
          tridiagGamma b (n - 1 - i) := by
      have hbij : ∑ j ∈ Finset.Icc 1 i, tridiagGamma b (n - j) =
          ∑ k ∈ Finset.Icc (n - i) (n - 1), tridiagGamma b k := by
        refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; refine ⟨n - k, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hk ⊢ <;> omega
      have h1 : n - 1 - i + 1 = n - i := by omega
      have hsp := congrArg ((b - 2) * ·)
        (sum_Icc_split (f := tridiagGamma b) (by omega : n - 1 - i ≤ n - 1))
      rw [h1, mul_add, sub_two_mul_sum_Icc_tridiagGamma hb (n - 1 - i),
        sub_two_mul_sum_Icc_tridiagGamma hb (n - 1), h1,
        Nat.sub_add_cancel (by omega : 1 ≤ n)] at hsp
      rw [hbij]
      linarith
    have hc1 := tridiagGamma_sq_sub_one_sq habs hi1
    have hc2 := tridiagGamma_sq_sub_one_sq habs (by omega : 1 ≤ n - i)
    have hsub1 : n - i + 1 = n + 1 - i := by omega
    have hsub2 : n - i - 1 = n - 1 - i := by omega
    rw [hsub1, hsub2] at hc2
    have hm1 := tridiagGamma_mul_sub_one_mul habs hi1 hin
    have hm2 := tridiagGamma_mul_sub_one_mul_rev habs hi1 (by omega : i ≤ n - 1)
    have hsub3 : n - 1 + 1 = n := by omega
    rw [hsub3] at hm2
    linear_combination tridiagGamma b (n + 1 - i) * hs1 + tridiagGamma b i * hs2 +
      tridiagGamma b (n - i) * hs3 + tridiagGamma b (i - 1) * hs4 +
      hc1 - hc2 + hm1 + hm2

/-! ### Sharp two-sided bounds on `γ_{n+1} / (γ_n ± γ_1)` -/

private lemma rootPowSum_strictMono {b : ℝ} (hb : 2 < b) : StrictMono (rootPowSum b) := by
  refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
  have hr1 : 1 < tridiagRootOne b := one_lt_tridiagRootOne hb
  have hr2_pos : 0 < tridiagRootTwo b := tridiagRootTwo_pos hb
  have hr2_lt : tridiagRootTwo b < 1 := tridiagRootTwo_lt_one hb
  have hmul : tridiagRootOne b * tridiagRootTwo b = 1 :=
    tridiagRootOne_mul_tridiagRootTwo (two_le_abs_of_two_lt hb)
  have hdiff : rootPowSum b (k + 1) - rootPowSum b k =
      (tridiagRootOne b - 1) * (tridiagRootOne b ^ k - tridiagRootTwo b ^ (k + 1)) := by
    rw [rootPowSum, rootPowSum, pow_succ, pow_succ]
    linear_combination tridiagRootTwo b ^ k * hmul
  have hk1 : 1 ≤ tridiagRootOne b ^ k := one_le_pow₀ hr1.le
  have hk2 : tridiagRootTwo b ^ (k + 1) < 1 :=
    pow_lt_one₀ hr2_pos.le hr2_lt (Nat.succ_ne_zero k)
  have hpos : 0 < (tridiagRootOne b - 1) * (tridiagRootOne b ^ k - tridiagRootTwo b ^ (k + 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

private lemma tridiagGamma_add_two_sub {b : ℝ} (hb : 2 ≤ |b|) (k : ℕ) :
    tridiagGamma b (k + 2) - tridiagGamma b k = rootPowSum b (k + 1) * tridiagGamma b 1 := by
  have hmul : tridiagRootOne b * tridiagRootTwo b = 1 := tridiagRootOne_mul_tridiagRootTwo hb
  rw [tridiagGamma_def, tridiagGamma_def, tridiagGamma_def, rootPowSum, pow_one, pow_one]
  linear_combination (tridiagRootOne b ^ k - tridiagRootTwo b ^ k) * hmul

private lemma mul_tridiagGamma_succ_sub_sq_sub_two_mul {b : ℝ} (hb : 2 ≤ |b|) {n : ℕ}
    (hn : 2 ≤ n) :
    b * tridiagGamma b (n + 1) - (b ^ 2 - 2) * (tridiagGamma b n + tridiagGamma b 1) =
      (tridiagGamma b n - tridiagGamma b (n - 2)) -
        (tridiagGamma b 3 - tridiagGamma b 1) := by
  have h1 := tridiagGamma_add_two hb (n - 1)
  have h2 := tridiagGamma_add_two hb (n - 2)
  have h3 := tridiagGamma_add_two hb 1
  have h4 := tridiagGamma_two_eq_mul_one b
  have hn1 : n - 1 + 2 = n + 1 := by omega
  have hn2 : n - 1 + 1 = n := by omega
  have hn3 : n - 2 + 2 = n := by omega
  have hn4 : n - 2 + 1 = n - 1 := by omega
  rw [hn1, hn2] at h1
  rw [hn3, hn4] at h2
  linear_combination b * h1 + h2 + h3 + b * h4

/-- Exact identity `γ_4 / (γ_3 + γ_1) = b - 2 / b` for `2 < b`. -/
theorem tridiagGamma_four_div_add_eq {b : ℝ} (hb : 2 < b) :
    tridiagGamma b 4 / (tridiagGamma b 3 + tridiagGamma b 1) = b - 2 / b := by
  have hb0 : b ≠ 0 := by linarith
  have hden : 0 < tridiagGamma b 3 + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb (by omega)) (tridiagGamma_pos hb le_rfl)
  have hid := mul_tridiagGamma_succ_sub_sq_sub_two_mul (two_le_abs_of_two_lt hb) (n := 3) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, sub_self] at hid
  rw [div_eq_iff hden.ne']
  field_simp [hb0]
  linarith

/-- Strict lower bound `b - 2 / b < γ_{n+1} / (γ_n + γ_1)` for `2 < b` and `4 ≤ n`. -/
theorem sub_two_div_lt_tridiagGamma_succ_div_add {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 4 ≤ n) :
    b - 2 / b < tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) := by
  have hb_pos : 0 < b := by linarith
  have habs : 2 ≤ |b| := two_le_abs_of_two_lt hb
  have hden : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb (by omega)) (tridiagGamma_pos hb le_rfl)
  rw [lt_div_iff₀ hden]
  have hid := mul_tridiagGamma_succ_sub_sq_sub_two_mul habs (by omega : 2 ≤ n)
  have hn2 : n - 2 + 2 = n := by omega
  have hd1 : tridiagGamma b n - tridiagGamma b (n - 2) =
      rootPowSum b (n - 2 + 1) * tridiagGamma b 1 := by
    conv_lhs => rw [← hn2]
    exact tridiagGamma_add_two_sub habs (n - 2)
  have hd2 : tridiagGamma b 3 - tridiagGamma b 1 = rootPowSum b 2 * tridiagGamma b 1 :=
    tridiagGamma_add_two_sub habs 1
  have hlt_pow : rootPowSum b 2 < rootPowSum b (n - 2 + 1) :=
    rootPowSum_strictMono hb (by omega)
  have hpos_diff : 0 < (tridiagGamma b n - tridiagGamma b (n - 2)) -
      (tridiagGamma b 3 - tridiagGamma b 1) := by
    rw [hd1, hd2, ← sub_mul]
    exact mul_pos (sub_pos.2 hlt_pow) (tridiagGamma_pos hb le_rfl)
  have hmul_lt : (b ^ 2 - 2) * (tridiagGamma b n + tridiagGamma b 1) <
      b * tridiagGamma b (n + 1) := by linarith
  have hrew : (b - 2 / b) * (tridiagGamma b n + tridiagGamma b 1) * b =
      (b ^ 2 - 2) * (tridiagGamma b n + tridiagGamma b 1) := by
    field_simp [hb_pos.ne']
  nlinarith

/-- Strict upper bound `γ_{n+1} / (γ_n + γ_1) < r₁` for `2 < b` and all `n : ℕ`. -/
theorem tridiagGamma_succ_div_add_lt_tridiagRootOne {b : ℝ} (hb : 2 < b) (n : ℕ) :
    tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) < tridiagRootOne b := by
  have hden : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos_of_nonneg_of_pos (tridiagGamma_nonneg hb n) (tridiagGamma_pos hb le_rfl)
  rw [div_lt_iff₀ hden, mul_comm]
  have hdiff := tridiagGamma_succ_sub_rootOne_mul b n
  have hr2_le : tridiagRootTwo b ^ n ≤ 1 :=
    pow_le_one₀ (tridiagRootTwo_pos hb).le (tridiagRootTwo_lt_one hb).le
  have hr1_gt : 1 < tridiagRootOne b := one_lt_tridiagRootOne hb
  have hg1_pos : 0 < tridiagGamma b 1 := tridiagGamma_pos hb le_rfl
  nlinarith

/-- Two-sided chain `b - 1 < b - 2 / b ≤ γ_{n+1} / (γ_n + γ_1) < r₁ < b` for `2 < b` and `3 ≤ n`. -/
theorem tridiagGamma_succ_div_add_bounds {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 3 ≤ n) :
    b - 1 < b - 2 / b ∧
      b - 2 / b ≤ tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) ∧
      tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) < tridiagRootOne b ∧
      tridiagRootOne b < b := by
  have h1 : b - 1 < b - 2 / b := by
    have hdiv : 2 / b < 1 := (div_lt_one (by linarith)).2 hb
    linarith
  have h2 : b - 2 / b ≤ tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact (tridiagGamma_four_div_add_eq hb).symm.le
    · exact (sub_two_div_lt_tridiagGamma_succ_div_add hb hlt).le
  exact ⟨h1, h2, tridiagGamma_succ_div_add_lt_tridiagRootOne hb n, tridiagRootOne_lt hb⟩

/-- Strict lower bound `r₁ < γ_{n+1} / (γ_n - γ_1)` for `2 < b` and `2 ≤ n`. -/
theorem tridiagRootOne_lt_tridiagGamma_succ_div_sub {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 2 ≤ n) :
    tridiagRootOne b < tridiagGamma b (n + 1) / (tridiagGamma b n - tridiagGamma b 1) := by
  have hden : 0 < tridiagGamma b n - tridiagGamma b 1 :=
    sub_pos.2 (strictMono_tridiagGamma hb (by omega : 1 < n))
  rw [lt_div_iff₀ hden]
  have hdiff := tridiagGamma_succ_sub_rootOne_mul b n
  have hr1_pos : 0 < tridiagRootOne b := tridiagRootOne_pos hb
  have hr2_pos : 0 < tridiagRootTwo b ^ n := pow_pos (tridiagRootTwo_pos hb) n
  have hg1_pos : 0 < tridiagGamma b 1 := tridiagGamma_pos hb le_rfl
  nlinarith

/-! ### Closed form for the sum of squared `γ`-terms -/

private lemma tridiagGamma_mul_rootPowSum (b : ℝ) (k : ℕ) :
    tridiagGamma b k * rootPowSum b k = tridiagGamma b (2 * k) := by
  rw [tridiagGamma_def, tridiagGamma_def, rootPowSum]
  have hp1 : tridiagRootOne b ^ (2 * k) = (tridiagRootOne b ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have hp2 : tridiagRootTwo b ^ (2 * k) = (tridiagRootTwo b ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hp1, hp2]
  ring

private lemma mul_rootPowSum_odd {b : ℝ} (hb : 2 ≤ |b|) (n : ℕ) :
    b * rootPowSum b (2 * n + 3) =
      rootPowSum b (2 * (n + 2)) + rootPowSum b (2 * (n + 1)) := by
  have hmul : tridiagRootOne b * tridiagRootTwo b = 1 := tridiagRootOne_mul_tridiagRootTwo hb
  have he1 : 2 * (n + 2) = (2 * n + 3) + 1 := by omega
  have he2 : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
  conv_lhs =>
    arg 1
    rw [← tridiagRootOne_add_tridiagRootTwo b]
  rw [rootPowSum, rootPowSum, rootPowSum, he1, he2, pow_succ, pow_succ, pow_succ, pow_succ]
  linear_combination
    (tridiagRootOne b ^ (2 * (n + 1)) + tridiagRootTwo b ^ (2 * (n + 1))) * hmul

/-- Root-sum form of `∑_{i=1}^n (γ_i^2 + γ_{n+1-i}^2)` valid for all `2 < |b|` and `n : ℕ`. -/
theorem sum_Icc_tridiagGamma_sq_add_rev_sq_of_abs {b : ℝ} (hb : 2 < |b|) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (tridiagGamma b i ^ 2 + tridiagGamma b (n + 1 - i) ^ 2) =
      b * tridiagGamma b (n + 1) / √(b ^ 2 - 4) *
          (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) -
        tridiagGamma b (n + 1) ^ 2 - 4 * ((n : ℝ) + 1) := by
  have habs : 2 ≤ |b| := hb.le
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := (sqrt_sq_sub_four_pos_of_abs hb).ne'
  have hrev_sum : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, (tridiagGamma b i ^ 2 + tridiagGamma b (m + 1 - i) ^ 2) =
        2 * ∑ i ∈ Finset.Icc 1 m, tridiagGamma b i ^ 2 := by
    intro m
    rw [Finset.sum_add_distrib, sum_Icc_rev (fun i ↦ tridiagGamma b i ^ 2) m, two_mul]
  rw [hrev_sum]
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero, pow_one,
      tridiagRootOne_add_tridiagRootTwo, tridiagGamma_one, Nat.cast_zero, zero_add]
    have hsq : √(b ^ 2 - 4) ^ 2 = b ^ 2 - 4 := Real.sq_sqrt (sq_sub_four_nonneg habs)
    field_simp [hs_ne]
    linarith
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    have hm2 : m + 1 + 1 = m + 2 := rfl
    rw [hm2]
    have hd1 : tridiagGamma b (m + 1) *
        (tridiagRootOne b ^ (m + 1) + tridiagRootTwo b ^ (m + 1)) =
        tridiagGamma b (2 * (m + 1)) := tridiagGamma_mul_rootPowSum b (m + 1)
    have hd2 : tridiagGamma b (m + 2) *
        (tridiagRootOne b ^ (m + 2) + tridiagRootTwo b ^ (m + 2)) =
        tridiagGamma b (2 * (m + 2)) := tridiagGamma_mul_rootPowSum b (m + 2)
    have hstep_idx : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
    have hdiff_g : tridiagGamma b (2 * (m + 2)) - tridiagGamma b (2 * (m + 1)) =
        rootPowSum b (2 * m + 3) * √(b ^ 2 - 4) := by
      have hidx2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [hstep_idx, tridiagGamma_add_two_sub habs (2 * (m + 1)), hidx2, tridiagGamma_one]
    have hmul_odd := mul_rootPowSum_odd habs m
    have hsq1 := tridiagGamma_sq_add_two habs (m + 1)
    have hsq2 := tridiagGamma_sq_add_two habs (m + 2)
    have hcomb : b * tridiagGamma b (m + 2) / √(b ^ 2 - 4) *
          (tridiagRootOne b ^ (m + 2) + tridiagRootTwo b ^ (m + 2)) -
        b * tridiagGamma b (m + 1) / √(b ^ 2 - 4) *
          (tridiagRootOne b ^ (m + 1) + tridiagRootTwo b ^ (m + 1)) =
        b * rootPowSum b (2 * m + 3) := by
      have hcalc : b * (tridiagGamma b (2 * (m + 2)) - tridiagGamma b (2 * (m + 1))) /
          √(b ^ 2 - 4) = b * rootPowSum b (2 * m + 3) := by
        rw [hdiff_g]
        field_simp [hs_ne]
      calc
        b * tridiagGamma b (m + 2) / √(b ^ 2 - 4) *
            (tridiagRootOne b ^ (m + 2) + tridiagRootTwo b ^ (m + 2)) -
          b * tridiagGamma b (m + 1) / √(b ^ 2 - 4) *
            (tridiagRootOne b ^ (m + 1) + tridiagRootTwo b ^ (m + 1)) =
          b * (tridiagGamma b (m + 2) *
              (tridiagRootOne b ^ (m + 2) + tridiagRootTwo b ^ (m + 2)) -
            tridiagGamma b (m + 1) *
              (tridiagRootOne b ^ (m + 1) + tridiagRootTwo b ^ (m + 1))) / √(b ^ 2 - 4) := by ring
        _ = b * (tridiagGamma b (2 * (m + 2)) - tridiagGamma b (2 * (m + 1))) / √(b ^ 2 - 4) := by
          rw [hd1, hd2]
        _ = b * rootPowSum b (2 * m + 3) := hcalc
    rw [Nat.cast_add, Nat.cast_one]
    simp only [rootPowSum] at hmul_odd hcomb
    linear_combination -hcomb - hmul_odd + hsq1 + hsq2

/-- Closed form `∑_{i=1}^n (γ_i^2 + γ_{n+1-i}^2) = b γ_{n+1} / √(b^2 - 4) * (γ_{(n+1)/2}^2 + 2)
- γ_{n+1}^2 - 4 (n + 1)` for `2 < b`. -/
theorem sum_Icc_tridiagGamma_sq_add_rev_sq {b : ℝ} (hb : 2 < b) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (tridiagGamma b i ^ 2 + tridiagGamma b (n + 1 - i) ^ 2) =
      b * tridiagGamma b (n + 1) / √(b ^ 2 - 4) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) ^ 2 + 2) -
        tridiagGamma b (n + 1) ^ 2 - 4 * ((n : ℝ) + 1) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  rw [sum_Icc_tridiagGamma_sq_add_rev_sq_of_abs habs n, tridiagGammaReal_half_sq_add_two hb n]

/-! ### Symmetric sum factorization and midpoint/endpoint extrema -/

private lemma tridiagRootTwo_rpow_eq_rootOne_rpow_neg {b : ℝ} (hb : 2 < b) (y : ℝ) :
    tridiagRootTwo b ^ y = tridiagRootOne b ^ (-y) := by
  have hr : 0 ≤ tridiagRootOne b := (tridiagRootOne_pos hb).le
  rw [tridiagRootTwo_eq_inv_tridiagRootOne hb, Real.inv_rpow hr, ← Real.rpow_neg hr]

/-- Symmetric sum factorization `γ_x + γ_{s - x} = γ_{s / 2} (r₁^(x - s / 2) + r₁^(s / 2 - x))`
for `2 < b` and all `s, x : ℝ`. -/
theorem tridiagGammaReal_add_sub_eq {b : ℝ} (hb : 2 < b) (s x : ℝ) :
    tridiagGammaReal b x + tridiagGammaReal b (s - x) =
      tridiagGammaReal b (s / 2) *
        (tridiagRootOne b ^ (x - s / 2) + tridiagRootOne b ^ (s / 2 - x)) := by
  have hr : 0 < tridiagRootOne b := tridiagRootOne_pos hb
  rw [tridiagGammaReal_def, tridiagGammaReal_def, tridiagGammaReal_def,
    tridiagRootTwo_rpow_eq_rootOne_rpow_neg hb x,
    tridiagRootTwo_rpow_eq_rootOne_rpow_neg hb (s - x),
    tridiagRootTwo_rpow_eq_rootOne_rpow_neg hb (s / 2)]
  have h1 : tridiagRootOne b ^ (s / 2) * tridiagRootOne b ^ (x - s / 2) =
      tridiagRootOne b ^ x := by
    rw [← Real.rpow_add hr]; exact congrArg (tridiagRootOne b ^ ·) (by ring)
  have h2 : tridiagRootOne b ^ (s / 2) * tridiagRootOne b ^ (s / 2 - x) =
      tridiagRootOne b ^ (s - x) := by
    rw [← Real.rpow_add hr]; exact congrArg (tridiagRootOne b ^ ·) (by ring)
  have h3 : tridiagRootOne b ^ (-(s / 2)) * tridiagRootOne b ^ (x - s / 2) =
      tridiagRootOne b ^ (-(s - x)) := by
    rw [← Real.rpow_add hr]; exact congrArg (tridiagRootOne b ^ ·) (by ring)
  have h4 : tridiagRootOne b ^ (-(s / 2)) * tridiagRootOne b ^ (s / 2 - x) =
      tridiagRootOne b ^ (-x) := by
    rw [← Real.rpow_add hr]; exact congrArg (tridiagRootOne b ^ ·) (by ring)
  linear_combination -h1 - h2 + h3 + h4

private lemma add_inv_lt_add_inv_iff {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u + u⁻¹ < v + v⁻¹ ↔ u < v := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hdiff : v + v⁻¹ - (u + u⁻¹) = (v - u) * (u * v - 1) / (u * v) := by
    field_simp [hu_pos.ne', hv_pos.ne']
    ring
  constructor
  · intro hlt
    by_contra hge
    have hvu : v ≤ u := le_of_not_gt hge
    have huv1 : 0 ≤ u * v - 1 := by nlinarith
    have hnonpos : (v - u) * (u * v - 1) / (u * v) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) huv1) huv_pos.le
    linarith
  · intro hlt
    have huv1 : 0 < u * v - 1 := by nlinarith
    have hpos : 0 < (v - u) * (u * v - 1) / (u * v) :=
      div_pos (mul_pos (by linarith) huv1) huv_pos
    linarith

private lemma rpow_add_rpow_neg_eq_abs {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    r ^ t + r ^ (-t) = r ^ |t| + (r ^ |t|)⁻¹ := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, Real.rpow_neg hr]
  · rw [abs_of_nonpos ht, ← Real.rpow_neg hr (-t), neg_neg, add_comm]

private lemma rpow_sub_add_rpow_sub_lt_iff {b : ℝ} (hb : 2 < b) (t₁ t₂ : ℝ) :
    tridiagRootOne b ^ t₁ + tridiagRootOne b ^ (-t₁) <
      tridiagRootOne b ^ t₂ + tridiagRootOne b ^ (-t₂) ↔ |t₁| < |t₂| := by
  have hr1 : 1 < tridiagRootOne b := one_lt_tridiagRootOne hb
  have hr0 : 0 ≤ tridiagRootOne b := (tridiagRootOne_pos hb).le
  rw [rpow_add_rpow_neg_eq_abs hr0 t₁, rpow_add_rpow_neg_eq_abs hr0 t₂,
    add_inv_lt_add_inv_iff (Real.one_le_rpow hr1.le (abs_nonneg t₁))
      (Real.one_le_rpow hr1.le (abs_nonneg t₂)),
    Real.rpow_lt_rpow_left_iff hr1]

/-- For `2 < b` and `0 < s`, `γ_{x₁} + γ_{s - x₁} < γ_{x₂} + γ_{s - x₂}` holds if and only if
`|x₁ - s / 2| < |x₂ - s / 2|`. -/
theorem tridiagGammaReal_add_sub_lt_iff {b : ℝ} (hb : 2 < b) {s : ℝ} (hs : 0 < s) (x₁ x₂ : ℝ) :
    tridiagGammaReal b x₁ + tridiagGammaReal b (s - x₁) <
        tridiagGammaReal b x₂ + tridiagGammaReal b (s - x₂) ↔
      |x₁ - s / 2| < |x₂ - s / 2| := by
  have hgs : 0 < tridiagGammaReal b (s / 2) := tridiagGammaReal_pos hb (half_pos hs)
  have hn1 : s / 2 - x₁ = -(x₁ - s / 2) := by ring
  have hn2 : s / 2 - x₂ = -(x₂ - s / 2) := by ring
  rw [tridiagGammaReal_add_sub_eq hb s x₁, tridiagGammaReal_add_sub_eq hb s x₂, hn1, hn2,
    mul_lt_mul_iff_right₀ hgs, rpow_sub_add_rpow_sub_lt_iff hb]

/-- For `2 < b` and `0 < s`, `γ_{x₁} + γ_{s - x₁} ≤ γ_{x₂} + γ_{s - x₂}` holds if and only if
`|x₁ - s / 2| ≤ |x₂ - s / 2|`. -/
theorem tridiagGammaReal_add_sub_le_iff {b : ℝ} (hb : 2 < b) {s : ℝ} (hs : 0 < s) (x₁ x₂ : ℝ) :
    tridiagGammaReal b x₁ + tridiagGammaReal b (s - x₁) ≤
        tridiagGammaReal b x₂ + tridiagGammaReal b (s - x₂) ↔
      |x₁ - s / 2| ≤ |x₂ - s / 2| := by
  rw [← not_lt, tridiagGammaReal_add_sub_lt_iff hb hs, not_lt]

/-- For `2 < b` and `0 < s`, `γ_{x₁} + γ_{s - x₁} = γ_{x₂} + γ_{s - x₂}` holds if and only if
`|x₁ - s / 2| = |x₂ - s / 2|`. -/
theorem tridiagGammaReal_add_sub_eq_iff {b : ℝ} (hb : 2 < b) {s : ℝ} (hs : 0 < s) (x₁ x₂ : ℝ) :
    tridiagGammaReal b x₁ + tridiagGammaReal b (s - x₁) =
        tridiagGammaReal b x₂ + tridiagGammaReal b (s - x₂) ↔
      |x₁ - s / 2| = |x₂ - s / 2| := by
  rw [le_antisymm_iff, tridiagGammaReal_add_sub_le_iff hb hs,
    tridiagGammaReal_add_sub_le_iff hb hs, ← le_antisymm_iff]

/-- Midpoint lower bound `2 γ_{(n+1)/2} ≤ γ_x + γ_{n + 1 - x}` for `2 < b`. -/
theorem two_mul_tridiagGammaReal_half_le_add {b : ℝ} (hb : 2 < b) (n : ℕ) (x : ℝ) :
    2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) ≤
      tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x) := by
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hmid : 2 * tridiagGammaReal b (s / 2) =
      tridiagGammaReal b (s / 2) + tridiagGammaReal b (s - s / 2) := by
    have hsub : s - s / 2 = s / 2 := by ring
    rw [hsub, two_mul]
  rw [hmid, tridiagGammaReal_add_sub_le_iff hb hs, sub_self, abs_zero]
  exact abs_nonneg _

/-- Equality in `2 γ_{(n+1)/2} ≤ γ_x + γ_{n + 1 - x}` holds if and only if `x = (n + 1) / 2`. -/
theorem two_mul_tridiagGammaReal_half_eq_add_iff {b : ℝ} (hb : 2 < b) (n : ℕ) (x : ℝ) :
    2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) =
        tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x) ↔
      x = ((n : ℝ) + 1) / 2 := by
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hmid : 2 * tridiagGammaReal b (s / 2) =
      tridiagGammaReal b (s / 2) + tridiagGammaReal b (s - s / 2) := by
    have hsub : s - s / 2 = s / 2 := by ring
    rw [hsub, two_mul]
  rw [hmid, tridiagGammaReal_add_sub_eq_iff hb hs, sub_self, abs_zero, eq_comm, abs_eq_zero,
    sub_eq_zero]

/-- Endpoint upper bound `γ_x + γ_{n + 1 - x} ≤ γ_1 + γ_n` for `2 < b` and `1 ≤ x ≤ n`. -/
theorem tridiagGammaReal_add_le_endpoints {b : ℝ} (hb : 2 < b) {n : ℕ} {x : ℝ} (hx1 : 1 ≤ x)
    (hxn : x ≤ n) :
    tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x) ≤
      tridiagGamma b 1 + tridiagGamma b n := by
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hend : tridiagGamma b 1 + tridiagGamma b n =
      tridiagGammaReal b 1 + tridiagGammaReal b (s - 1) := by
    have hs1 : s - 1 = (n : ℝ) := by simp only [s]; ring
    have h1 : tridiagGammaReal b 1 = tridiagGamma b 1 := by simpa using tridiagGammaReal_natCast b 1
    rw [hs1, tridiagGammaReal_natCast, h1]
  rw [hend, tridiagGammaReal_add_sub_le_iff hb hs]
  have hn1 : 1 ≤ (n : ℝ) := le_trans hx1 hxn
  have habs_end : |1 - s / 2| = ((n : ℝ) - 1) / 2 := by
    have hle : 1 - s / 2 ≤ 0 := by simp only [s]; linarith
    rw [abs_of_nonpos hle]
    simp only [s]
    ring
  rw [habs_end, abs_le]
  constructor <;> simp only [s] <;> linarith

/-- Equality `γ_x + γ_{n + 1 - x} = γ_1 + γ_n` holds if and only if `x = 1` or `x = n`. -/
theorem tridiagGammaReal_add_eq_endpoints_iff {b : ℝ} (hb : 2 < b) (n : ℕ) (x : ℝ) :
    tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x) =
        tridiagGamma b 1 + tridiagGamma b n ↔
      x = 1 ∨ x = (n : ℝ) := by
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hend : tridiagGamma b 1 + tridiagGamma b n =
      tridiagGammaReal b 1 + tridiagGammaReal b (s - 1) := by
    have hs1 : s - 1 = (n : ℝ) := by simp only [s]; ring
    have h1 : tridiagGammaReal b 1 = tridiagGamma b 1 := by simpa using tridiagGammaReal_natCast b 1
    rw [hs1, tridiagGammaReal_natCast, h1]
  rw [hend, tridiagGammaReal_add_sub_eq_iff hb hs, abs_eq_abs]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; simp only [s] at h; linarith
  · rintro (rfl | rfl)
    · left; rfl
    · right; simp only [s]; ring

private lemma tridiagGamma_add_rev_eq_real {n i : ℕ} (hi : i ≤ n + 1) (b : ℝ) :
    tridiagGamma b i + tridiagGamma b (n + 1 - i) =
      tridiagGammaReal b (i : ℝ) + tridiagGammaReal b ((n : ℝ) + 1 - (i : ℝ)) := by
  rw [← tridiagGammaReal_natCast b i, ← tridiagGammaReal_natCast b (n + 1 - i),
    Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]

/-- Discrete midpoint lower bound `2 γ_{(n+1)/2} ≤ γ_i + γ_{n + 1 - i}` for `2 < b` and
`i ≤ n + 1`. -/
theorem two_mul_tridiagGammaReal_half_le_nat_add {b : ℝ} (hb : 2 < b) {n i : ℕ}
    (hi : i ≤ n + 1) :
    2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) ≤
      tridiagGamma b i + tridiagGamma b (n + 1 - i) := by
  rw [tridiagGamma_add_rev_eq_real hi b]
  exact two_mul_tridiagGammaReal_half_le_add hb n (i : ℝ)

/-- Discrete endpoint upper bound `γ_i + γ_{n + 1 - i} ≤ γ_1 + γ_n` for `2 < b` and
`1 ≤ i ≤ n`. -/
theorem tridiagGamma_add_rev_le_endpoints {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    tridiagGamma b i + tridiagGamma b (n + 1 - i) ≤ tridiagGamma b 1 + tridiagGamma b n := by
  rw [tridiagGamma_add_rev_eq_real (Nat.le_succ_of_le hin) b]
  exact tridiagGammaReal_add_le_endpoints hb (by exact_mod_cast hi1) (by exact_mod_cast hin)

/-- Equality `γ_i + γ_{n + 1 - i} = γ_1 + γ_n` holds for `i ≤ n + 1` if and only if `i = 1` or
`i = n`. -/
theorem tridiagGamma_add_rev_eq_endpoints_iff {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi : i ≤ n + 1) :
    tridiagGamma b i + tridiagGamma b (n + 1 - i) = tridiagGamma b 1 + tridiagGamma b n ↔
      i = 1 ∨ i = n := by
  rw [tridiagGamma_add_rev_eq_real hi b, tridiagGammaReal_add_eq_endpoints_iff hb n (i : ℝ),
    ← Nat.cast_one, Nat.cast_inj, Nat.cast_inj]

/-- Discrete integer minimum `γ_{(n+1)/2} + γ_{n + 1 - (n+1)/2} ≤ γ_i + γ_{n + 1 - i}` for `2 < b`
and `i ≤ n + 1`. -/
theorem tridiagGamma_half_add_le {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi : i ≤ n + 1) :
    tridiagGamma b ((n + 1) / 2) + tridiagGamma b (n + 1 - (n + 1) / 2) ≤
      tridiagGamma b i + tridiagGamma b (n + 1 - i) := by
  have hm : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self (n + 1) 2
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  rw [tridiagGamma_add_rev_eq_real hm b, tridiagGamma_add_rev_eq_real hi b,
    tridiagGammaReal_add_sub_le_iff hb hs]
  rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : (n + 1) / 2 = k := by omega
    have hs_eq : s / 2 = (k : ℝ) := by
      have hcast : (n : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast (by omega : n + 1 = 2 * k)
      simp only [s, hcast]
      ring
    rw [hm_eq, hs_eq, sub_self, abs_zero]
    exact abs_nonneg _
  · have hm_eq : (n + 1) / 2 = k := by omega
    have hs_eq : s / 2 = (k : ℝ) + 1 / 2 := by
      have hcast : (n : ℝ) + 1 = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      simp only [s, hcast]
      ring
    rw [hm_eq, hs_eq]
    have hlhs : |(k : ℝ) - ((k : ℝ) + 1 / 2)| = 1 / 2 := by
      have hsub : (k : ℝ) - ((k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) := by ring
      rw [hsub, abs_neg, abs_of_pos (by norm_num)]
    rw [hlhs]
    rcases le_or_gt i k with hik | hik
    · have hic : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hic : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ i)
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Equality in the discrete integer minimum holds for `i ≤ n + 1` if and only if
`i = (n + 1) / 2` or `i = n + 1 - (n + 1) / 2`. -/
theorem tridiagGamma_half_add_eq_iff {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi : i ≤ n + 1) :
    tridiagGamma b ((n + 1) / 2) + tridiagGamma b (n + 1 - (n + 1) / 2) =
        tridiagGamma b i + tridiagGamma b (n + 1 - i) ↔
      i = (n + 1) / 2 ∨ i = n + 1 - (n + 1) / 2 := by
  have hm : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self (n + 1) 2
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  rw [tridiagGamma_add_rev_eq_real hm b, tridiagGamma_add_rev_eq_real hi b,
    tridiagGammaReal_add_sub_eq_iff hb hs, abs_eq_abs]
  have hs_cast : s = ((n + 1 : ℕ) : ℝ) := by simp only [s, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro (h | h)
    · left
      exact_mod_cast (by linarith : (((n + 1) / 2 : ℕ) : ℝ) = (i : ℝ)).symm
    · right
      have hsum : (((n + 1) / 2 : ℕ) : ℝ) + (i : ℝ) = ((n + 1 : ℕ) : ℝ) := by linarith
      have hnat : (n + 1) / 2 + i = n + 1 := by exact_mod_cast hsum
      omega
  · rintro (rfl | rfl)
    · left; rfl
    · right
      rw [Nat.cast_sub hm, hs_cast]
      ring

/-- Shifted symmetric sum bound `γ_{n - i} + γ_{i - 1} ≤ γ_{n - 1}` for `2 < b` and `1 ≤ i ≤ n`. -/
theorem tridiagGamma_sub_add_sub_one_le {b : ℝ} (hb : 2 < b) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    tridiagGamma b (n - i) + tridiagGamma b (i - 1) ≤ tridiagGamma b (n - 1) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    have hi_eq : i = 1 := by omega
    subst hn1 hi_eq
    simp
  · have hs : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hrew_lhs : tridiagGamma b (n - i) + tridiagGamma b (i - 1) =
        tridiagGammaReal b ((i - 1 : ℕ) : ℝ) +
          tridiagGammaReal b (((n - 1 : ℕ) : ℝ) - ((i - 1 : ℕ) : ℝ)) := by
      have hsub : n - 1 - (i - 1) = n - i := by omega
      rw [add_comm, ← tridiagGammaReal_natCast b (i - 1), ← tridiagGammaReal_natCast b (n - i),
        ← hsub, Nat.cast_sub (by omega : i - 1 ≤ n - 1)]
    have hrew_rhs : tridiagGamma b (n - 1) =
        tridiagGammaReal b 0 + tridiagGammaReal b (((n - 1 : ℕ) : ℝ) - 0) := by
      rw [tridiagGammaReal_zero, zero_add, sub_zero, tridiagGammaReal_natCast]
    rw [hrew_lhs, hrew_rhs, tridiagGammaReal_add_sub_le_iff hb hs, zero_sub, abs_neg,
      abs_of_pos (half_pos hs), abs_le]
    have hi_le : ((i - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 (by omega : i - 1 ≤ n - 1)
    have hi_nn : 0 ≤ ((i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

end Papers.arxiv_2406_01035
