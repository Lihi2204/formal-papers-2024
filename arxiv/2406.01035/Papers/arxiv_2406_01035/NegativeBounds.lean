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

public import Papers.arxiv_2406_01035.PositiveBounds
public import Papers.arxiv_2406_01035.Trace

/-!
# Diagonal Sign Alternation, `ℓ^∞` Norm Bounds for `b < -2`, and Fisher Benchmarks

For the symmetric tridiagonal near-Toeplitz matrix `T̃_n = Matrix.nearToeplitzTridiag n b bt` in the
strictly diagonally dominant negative regime `b < -2` (`n ≥ 3`), together with numerical-benchmark
instantiations of the discretized Fisher nonlinear boundary value problem across both regimes
`b > 2` and `b < -2`, this module establishes:

1. Diagonal-parity sign relations between `(T̃_n(b, bt)⁻¹)_{i, j}` and `(T̃_n(-b, -bt)⁻¹)_{i, j}` on
   the lower triangle `j ≤ i`, yielding strict negativity on even subdiagonals and strict
   positivity on odd subdiagonals when `bt ≤ -1`.
2. Induced `ℓ^∞` operator-norm upper bounds for `T̃_n⁻¹` when `b < -2` and `bt ≤ -1` (both the
   all-`n` formula via `b_+ = -b` and the verbatim integer half-index formula for odd `n`).
3. Induced `ℓ^∞` operator-norm upper bounds for `T̃_n⁻¹` when `b < -2`, `-1 < bt`, and `T̃_n` is
   invertible (both the all-`n` formula and the verbatim odd-`n` formula), together with even-`n`
   complex non-reality witnesses for both upper-bound expressions.
4. Concrete Fisher fixed-point contraction benchmarks (`n = 20, b = bt = 4, h = 1 / 10` and
   `n = 50, b = bt = -4, h = 1 / 50`) and non-corner-dominant (`|bt| < 1`) witnesses (`n = 5`,
   `b = ±3`, `bt = ±1 / 2`).

## Main declarations

* **Diagonal sign alternation (`b < -2`)**:
  `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le_of_even`,
  `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le_of_odd`,
  `Matrix.nearToeplitzTridiag_inv_apply_lt_zero_of_even`,
  `Matrix.nearToeplitzTridiag_inv_apply_pos_of_odd`.
* **`ℓ^∞` norm upper bounds for `b < -2`, `bt ≤ -1`**:
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_add_one_repaired`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq_add_one`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_add_one_lt`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_repaired`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_odd`.
* **`ℓ^∞` norm upper bounds for `b < -2`, `-1 < bt`, and even-`n` complex witnesses**:
  `Matrix.nearToeplitzNegNormK`, `Matrix.nearToeplitzNegNormK_eq_normK_neg`,
  `Matrix.abs_nearToeplitzNegNormK_eq`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd`,
  `Matrix.upper_bound_three_four_neg_three_neg_four_im_ne_zero`,
  `Matrix.upper_bound_four_four_neg_three_zero_im_ne_zero`.
* **Fisher fixed-point contraction and `|bt| < 1` benchmarks**:
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_twenty_four_lt_half`,
  `Matrix.existsUnique_fisher_fixedPoint_table_one`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_fifty_neg_four_lt_half`,
  `Matrix.existsUnique_fisher_fixedPoint_table_two`,
  `Matrix.non_corner_dominant_benchmark_pos_five_three_half`,
  `Matrix.non_corner_dominant_benchmark_neg_five_neg_three_neg_half`.

## Source correspondence

* `arXiv:2406.01035v1`:
  - Section 4 (`\label{sec:b<-2}`), diagonal-index sign alternation of `T̃_n⁻¹`:
    `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le_of_even`,
    `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le_of_odd`,
    `Matrix.nearToeplitzTridiag_inv_apply_lt_zero_of_even`,
    `Matrix.nearToeplitzTridiag_inv_apply_pos_of_odd`
  - Section 4, Theorem `\label{theor_upper_bound_3}` (`Upper Bound 1`):
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_repaired`,
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_odd`,
    `Matrix.upper_bound_three_four_neg_three_neg_four_im_ne_zero`
  - Section 4, Theorem `\label{theor_upper_bound_4}` (`Upper Bound 2`):
    `Matrix.nearToeplitzNegNormK`,
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired`,
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd`,
    `Matrix.upper_bound_four_four_neg_three_zero_im_ne_zero`
  - Section 1 (`\label{eq:nonlinear}`) and Section 5 (`\label{sec:numexp}`), Tables `\label{table5}`
    and `\label{table6}`: `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_twenty_four_lt_half`,
    `Matrix.existsUnique_fisher_fixedPoint_table_one`,
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_fifty_neg_four_lt_half`,
    `Matrix.existsUnique_fisher_fixedPoint_table_two`
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

open Matrix
open scoped Matrix Matrix.Norms.Operator NNReal

/-! ### 1. Diagonal-Index Sign Alternation of `T̃_n⁻¹` (`b < -2`) -/

/-- On even lower-triangular subdiagonals (`j ≤ i`, `Even (i.1 - j.1)`),
`(nearToeplitzTridiag n b bt)⁻¹ i j = -(nearToeplitzTridiag n (-b) (-bt))⁻¹ i j`. -/
theorem nearToeplitzTridiag_inv_apply_neg_of_le_of_even (n : ℕ) (b bt : ℝ) {i j : Fin n}
    (hji : j ≤ i) (heven : Even (i.1 - j.1)) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      -(nearToeplitzTridiag n (-b) (-bt))⁻¹ i j := by
  rw [nearToeplitzTridiag_inv_apply_neg_of_le n b bt hji, (heven.add_one).neg_one_pow,
    neg_one_mul]

/-- On odd lower-triangular subdiagonals (`j ≤ i`, `Odd (i.1 - j.1)`),
`(nearToeplitzTridiag n b bt)⁻¹ i j = (nearToeplitzTridiag n (-b) (-bt))⁻¹ i j`. -/
theorem nearToeplitzTridiag_inv_apply_neg_of_le_of_odd (n : ℕ) (b bt : ℝ) {i j : Fin n}
    (hji : j ≤ i) (hodd : Odd (i.1 - j.1)) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      (nearToeplitzTridiag n (-b) (-bt))⁻¹ i j := by
  rw [nearToeplitzTridiag_inv_apply_neg_of_le n b bt hji,
    (hodd.add_odd odd_one).neg_one_pow, one_mul]

/-- Strict negativity `(nearToeplitzTridiag n b bt)⁻¹ i j < 0` on even lower-triangular
subdiagonals (`j ≤ i`, `Even (i.1 - j.1)`) when `3 ≤ n`, `b < -2`, and `bt ≤ -1`. -/
theorem nearToeplitzTridiag_inv_apply_lt_zero_of_even {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : b < -2) (hbt : bt ≤ -1) {i j : Fin n} (hji : j ≤ i) (heven : Even (i.1 - j.1)) :
    (nearToeplitzTridiag n b bt)⁻¹ i j < 0 := by
  rw [nearToeplitzTridiag_inv_apply_neg_of_le_of_even n b bt hji heven]
  linarith [nearToeplitzTridiag_inv_apply_pos hn (by linarith : 2 < -b) (by linarith : 1 ≤ -bt) i j]

/-- Strict positivity `0 < (nearToeplitzTridiag n b bt)⁻¹ i j` on odd lower-triangular
subdiagonals (`j ≤ i`, `Odd (i.1 - j.1)`) when `3 ≤ n`, `b < -2`, and `bt ≤ -1`. -/
theorem nearToeplitzTridiag_inv_apply_pos_of_odd {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : b < -2) (hbt : bt ≤ -1) {i j : Fin n} (hji : j ≤ i) (hodd : Odd (i.1 - j.1)) :
    0 < (nearToeplitzTridiag n b bt)⁻¹ i j := by
  rw [nearToeplitzTridiag_inv_apply_neg_of_le_of_odd n b bt hji hodd]
  exact nearToeplitzTridiag_inv_apply_pos hn (by linarith : 2 < -b) (by linarith : 1 ≤ -bt) i j

/-! ### 2. Induced `ℓ^∞` Operator-Norm Upper Bounds for `b < -2`, `bt ≤ -1` -/

/-- Repaired all-`n` induced `ℓ^∞` operator-norm upper bound for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `b < -2`, and `bt < b + 1`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_add_one_repaired {n : ℕ} (hn : 3 ≤ n)
    {b bt : ℝ} (hb : b < -2) (hbt : bt < b + 1) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      1 / (b + 2) *
        (2 * (1 - bt + b) * (b + 1) / bt *
            (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)) -
          1) := by
  have hnb : 2 < -b := by linarith
  have hnbt : -b - 1 < -bt := by linarith
  have hb2_ne : b + 2 ≠ 0 := by linarith
  have hnb2_ne : -b - 2 ≠ 0 := by linarith
  have hbt_ne : bt ≠ 0 := by linarith
  rw [linfty_opNorm_nearToeplitzTridiag_inv_neg]
  refine le_trans (linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt hn hnb hnbt) (le_of_eq ?_)
  set R : ℝ := tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)
  field_simp [hb2_ne, hnb2_ne, hbt_ne]
  ring

/-- Induced `ℓ^∞` operator-norm upper bound `-1 / (b + 2)` for
`(Matrix.nearToeplitzTridiag n b (b + 1))⁻¹` when `3 ≤ n` and `b < -2`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq_add_one {n : ℕ} (hn : 3 ≤ n) {b : ℝ}
    (hb : b < -2) :
    ‖(nearToeplitzTridiag n b (b + 1))⁻¹‖ ≤ -1 / (b + 2) := by
  have hnb : 2 < -b := by linarith
  have hb2_ne : b + 2 ≠ 0 := by linarith
  have hnb2_ne : -b - 2 ≠ 0 := by linarith
  have hneg_eq : -(b + 1) = -b - 1 := by ring
  rw [linfty_opNorm_nearToeplitzTridiag_inv_neg, hneg_eq]
  refine le_trans (linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq hn hnb) (le_of_eq ?_)
  field_simp [hb2_ne, hnb2_ne]
  ring

/-- Induced `ℓ^∞` operator-norm upper bound `(1 - b) / (bt * b - 2)` for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `b < -2`, and `b + 1 < bt ≤ -1`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_add_one_lt {n : ℕ} (hn : 3 ≤ n)
    {b bt : ℝ} (hb : b < -2) (hbt1 : b + 1 < bt) (hbt2 : bt ≤ -1) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤ (1 - b) / (bt * b - 2) := by
  have hnb : 2 < -b := by linarith
  rw [linfty_opNorm_nearToeplitzTridiag_inv_neg]
  refine le_trans
    (linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le_lt hn hnb (by linarith) (by linarith))
    (le_of_eq ?_)
  congr 1 <;> ring

/-- Repaired all-`n` three-branch induced `ℓ^∞` operator-norm upper bound for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `b < -2`, and `bt ≤ -1`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_repaired {n : ℕ} (hn : 3 ≤ n)
    {b bt : ℝ} (hb : b < -2) (hbt : bt ≤ -1) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      if bt < b + 1 then
        1 / (b + 2) *
          (2 * (1 - bt + b) * (b + 1) / bt *
              (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)) -
            1)
      else if bt = b + 1 then
        -1 / (b + 2)
      else
        (1 - b) / (bt * b - 2) := by
  split_ifs with hlt heq
  · exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_add_one_repaired hn hb hlt
  · subst heq
    exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq_add_one hn hb
  · exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_add_one_lt hn hb
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)) hbt

private lemma neg_one_pow_le_one (k : ℕ) : (-1 : ℝ) ^ k ≤ 1 := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow]
  · rw [ho.neg_one_pow]; norm_num

private lemma odd_gamma_half_div_eq {n : ℕ} (hodd : Odd n) (b : ℝ) :
    ∃ m : ℕ,
      tridiagGamma b ((n + 1) / 2) / tridiagGamma b (n + 1) =
        (-1 : ℝ) ^ (m + 1) *
          (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)) := by
  obtain ⟨m, rfl⟩ := hodd
  refine ⟨m, ?_⟩
  have hm_div : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hm_cast : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = ((m + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hp1 : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
  have hp2 : (-1 : ℝ) ^ (2 * m + 1 + 1 + 1) = -1 := by
    have ho : Odd (2 * m + 1 + 1 + 1) := ⟨m + 1, by omega⟩
    exact ho.neg_one_pow
  rw [hm_div, hm_cast, tridiagGammaReal_natCast,
    tridiagGamma_eq_neg_one_pow_mul_neg b (m + 1),
    tridiagGamma_eq_neg_one_pow_mul_neg b (2 * m + 1 + 1), hp1, hp2,
    neg_one_mul, div_neg, pow_succ (-1 : ℝ) m]
  ring

/-- Three-branch induced `ℓ^∞` operator-norm upper bound for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms of `tridiagGamma b ((n + 1) / 2)` when `3 ≤ n`,
`Odd n`, `b < -2`, and `bt ≤ -1`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) {b bt : ℝ} (hb : b < -2) (hbt : bt ≤ -1) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      if bt < b + 1 then
        1 / (b + 2) *
          (2 * (1 - bt + b) * (b + 1) / bt *
              (tridiagGamma b ((n + 1) / 2) / tridiagGamma b (n + 1)) -
            1)
      else if bt = b + 1 then
        -1 / (b + 2)
      else
        (1 - b) / (bt * b - 2) := by
  refine le_trans (linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_repaired hn hb hbt) ?_
  split_ifs with hlt heq
  · obtain ⟨m, hrat⟩ := odd_gamma_half_div_eq hodd b
    rw [hrat]
    have hnb : 2 < -b := by linarith
    have hR_pos : 0 < tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1) :=
      div_pos (tridiagGammaReal_pos hnb (by positivity)) (tridiagGamma_pos hnb (by omega))
    have hpow_le : (-1 : ℝ) ^ (m + 1) ≤ 1 := neg_one_pow_le_one (m + 1)
    have hfrac_pos : 0 < 2 * (1 - bt + b) * (b + 1) / bt :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    have hcoef_neg : 1 / (b + 2) * (2 * (1 - bt + b) * (b + 1) / bt) < 0 :=
      mul_neg_of_neg_of_pos (one_div_neg.mpr (by linarith)) hfrac_pos
    set R : ℝ := tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)
    have hmul_le : (-1 : ℝ) ^ (m + 1) * R ≤ R := by nlinarith
    have h1 : 1 / (b + 2) * (2 * (1 - bt + b) * (b + 1) / bt * R - 1) =
        (1 / (b + 2) * (2 * (1 - bt + b) * (b + 1) / bt)) * R - 1 / (b + 2) := by ring
    have h2 : 1 / (b + 2) *
          (2 * (1 - bt + b) * (b + 1) / bt * ((-1 : ℝ) ^ (m + 1) * R) - 1) =
        (1 / (b + 2) * (2 * (1 - bt + b) * (b + 1) / bt)) * ((-1 : ℝ) ^ (m + 1) * R) -
          1 / (b + 2) := by ring
    rw [h1, h2]
    nlinarith
  · exact le_rfl
  · exact le_rfl

/-! ### 3. Induced `ℓ^∞` Norm Bounds for `b < -2`, `-1 < bt`, and Even-`n` `ℂ` Witnesses -/

/-- Perturbation multiplier
`K = -(bt - b) / ((γ_{n+1} + (bt - b) γ_n)^2 - ((bt - b) γ_1)^2)` appearing in the negative-`b`
`ℓ^∞` operator-norm bound when `-1 < bt`. -/
noncomputable def nearToeplitzNegNormK (n : ℕ) (b bt : ℝ) : ℝ :=
  -(bt - b) /
    ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2)

/-- Definitional equation for `Matrix.nearToeplitzNegNormK`. -/
theorem nearToeplitzNegNormK_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzNegNormK n b bt =
      -(bt - b) /
        ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          ((bt - b) * tridiagGamma b 1) ^ 2) := rfl

/-- Exact equality `nearToeplitzNegNormK n b bt = nearToeplitzNormK n (-b) (-bt)`. -/
theorem nearToeplitzNegNormK_eq_normK_neg (n : ℕ) (b bt : ℝ) :
    nearToeplitzNegNormK n b bt = nearToeplitzNormK n (-b) (-bt) := by
  rw [nearToeplitzNormK_neg, nearToeplitzNormK_def, nearToeplitzNegNormK_def, neg_div]

/-- Equality of absolute values
`|nearToeplitzNegNormK n b bt| = |nearToeplitzNormK n (-b) (-bt)|`. -/
theorem abs_nearToeplitzNegNormK_eq (n : ℕ) (b bt : ℝ) :
    |nearToeplitzNegNormK n b bt| = |nearToeplitzNormK n (-b) (-bt)| := by
  rw [nearToeplitzNegNormK_eq_normK_neg]

/-- Repaired all-`n` induced `ℓ^∞` operator-norm upper bound for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `b < -2`, `-1 < bt`, and
`nearToeplitzTridiag n b bt` is invertible. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired {n : ℕ} (hn : 3 ≤ n)
    {b bt : ℝ} (hb : b < -2) (hbt : -1 < bt) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      -(tridiagGamma (-b) (n + 1) - 2 * tridiagGammaReal (-b) (((n : ℝ) + 1) / 2)) /
          ((b + 2) * tridiagGamma (-b) (n + 1)) -
        |nearToeplitzNegNormK n b bt| / (b + 2) *
          ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n + tridiagGamma b 1) *
          ((-1 : ℝ) ^ n * (tridiagGamma b (n + 1) + tridiagGamma b n) - tridiagGamma b 1) -
        |nearToeplitzNegNormK n b bt * (bt - b)| / (b + 2) *
          tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
  have hnb : 2 < -b := by linarith
  have hnbt : -bt < 1 := by linarith
  have hb2_ne : b + 2 ≠ 0 := by linarith
  have hnb2_ne : -b - 2 ≠ 0 := by linarith
  have hgn1_ne : tridiagGamma (-b) (n + 1) ≠ 0 := (tridiagGamma_pos hnb (by omega)).ne'
  have hTt_pos : IsUnit (nearToeplitzTridiag n (-b) (-bt)) :=
    (isUnit_nearToeplitzTridiag_neg_iff n b bt).mp hTt
  rw [linfty_opNorm_nearToeplitzTridiag_inv_neg]
  refine le_trans (linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one hn hnb hnbt hTt_pos)
    (le_of_eq ?_)
  have ht1 :
      (tridiagGamma (-b) (n + 1) - 2 * tridiagGammaReal (-b) (((n : ℝ) + 1) / 2)) /
        ((-b - 2) * tridiagGamma (-b) (n + 1)) =
      -(tridiagGamma (-b) (n + 1) - 2 * tridiagGammaReal (-b) (((n : ℝ) + 1) / 2)) /
        ((b + 2) * tridiagGamma (-b) (n + 1)) := by
    field_simp [hb2_ne, hnb2_ne, hgn1_ne]
    ring
  have hg1_neg : tridiagGamma (-b) 1 = tridiagGamma b 1 := by
    rw [tridiagGamma_neg b 1]; norm_num
  have hgn_diff :
      tridiagGamma (-b) (n + 1) - tridiagGamma (-b) n - tridiagGamma (-b) 1 =
        (-1 : ℝ) ^ n * (tridiagGamma b (n + 1) + tridiagGamma b n) - tridiagGamma b 1 := by
    rw [tridiagGamma_neg b (n + 1), tridiagGamma_neg b n, hg1_neg,
      pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have hgn_prod :
      tridiagGamma (-b) (n - 1) * tridiagGamma (-b) (n + 1) =
        tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
    rw [tridiagGamma_neg b (n - 1), tridiagGamma_neg b (n + 1)]
    have hidx : n - 1 + 1 = n := by omega
    rw [hidx]
    calc (-1 : ℝ) ^ n * tridiagGamma b (n - 1) *
          ((-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma b (n + 1))
        = (-1 : ℝ) ^ (2 * (n + 1)) *
            (tridiagGamma b (n - 1) * tridiagGamma b (n + 1)) := by
          have hexp : n + (n + 1 + 1) = 2 * (n + 1) := by omega
          rw [← hexp, pow_add]
          ring
      _ = tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by rw [pow_mul]; norm_num
  have habs_prod :
      |nearToeplitzNormK n (-b) (-bt) * (-bt - -b)| =
        |nearToeplitzNegNormK n b bt * (bt - b)| := by
    rw [← nearToeplitzNegNormK_eq_normK_neg]
    have hneg_prod : nearToeplitzNegNormK n b bt * (-bt - -b) =
        -(nearToeplitzNegNormK n b bt * (bt - b)) := by ring
    rw [hneg_prod, abs_neg]
  rw [ht1, ← abs_nearToeplitzNegNormK_eq, habs_prod, hgn_diff,
    mul_assoc (|nearToeplitzNegNormK n b bt * (bt - b)| / (-b - 2)), hgn_prod,
    tridiagGamma_neg b n, hg1_neg]
  field_simp [hb2_ne, hnb2_ne]
  ring

/-- Induced `ℓ^∞` operator-norm upper bound for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms
of `tridiagGamma b ((n + 1) / 2)` when `3 ≤ n`, `Odd n`, `b < -2`, `-1 < bt`, and
`nearToeplitzTridiag n b bt` is invertible. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) {b bt : ℝ} (hb : b < -2) (hbt : -1 < bt)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      -(tridiagGamma b (n + 1) - 2 * tridiagGamma b ((n + 1) / 2)) /
          ((b + 2) * tridiagGamma b (n + 1)) -
        |nearToeplitzNegNormK n b bt| / (b + 2) *
          ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n + tridiagGamma b 1) *
          ((-1 : ℝ) ^ n * (tridiagGamma b (n + 1) + tridiagGamma b n) - tridiagGamma b 1) -
        |nearToeplitzNegNormK n b bt * (bt - b)| / (b + 2) *
          tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
  refine le_trans
    (linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired hn hb hbt hTt) ?_
  have hnb : 2 < -b := by linarith
  have habs : 2 < |b| := lt_abs.2 (Or.inr hnb)
  have hb2_ne : b + 2 ≠ 0 := by linarith
  have hgn1_pos_ne : tridiagGamma (-b) (n + 1) ≠ 0 := (tridiagGamma_pos hnb (by omega)).ne'
  have hgn1_ne : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero habs (by omega)
  suffices hlead :
      -(tridiagGamma (-b) (n + 1) - 2 * tridiagGammaReal (-b) (((n : ℝ) + 1) / 2)) /
          ((b + 2) * tridiagGamma (-b) (n + 1)) ≤
        -(tridiagGamma b (n + 1) - 2 * tridiagGamma b ((n + 1) / 2)) /
          ((b + 2) * tridiagGamma b (n + 1)) by linarith
  obtain ⟨m, hrat⟩ := odd_gamma_half_div_eq hodd b
  have hl1 :
      -(tridiagGamma (-b) (n + 1) - 2 * tridiagGammaReal (-b) (((n : ℝ) + 1) / 2)) /
        ((b + 2) * tridiagGamma (-b) (n + 1)) =
      -1 / (b + 2) +
        (2 / (b + 2)) *
          (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)) := by
    field_simp [hb2_ne, hgn1_pos_ne]
    ring
  have hl2 :
      -(tridiagGamma b (n + 1) - 2 * tridiagGamma b ((n + 1) / 2)) /
        ((b + 2) * tridiagGamma b (n + 1)) =
      -1 / (b + 2) +
        (2 / (b + 2)) * (tridiagGamma b ((n + 1) / 2) / tridiagGamma b (n + 1)) := by
    field_simp [hb2_ne, hgn1_ne]
    ring
  rw [hl1, hl2, hrat]
  have hR_pos : 0 < tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1) :=
    div_pos (tridiagGammaReal_pos hnb (by positivity)) (tridiagGamma_pos hnb (by omega))
  have hpow_le : (-1 : ℝ) ^ (m + 1) ≤ 1 := neg_one_pow_le_one (m + 1)
  have hcoef_neg : 2 / (b + 2) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
  set R : ℝ := tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) / tridiagGamma (-b) (n + 1)
  have hmul_le : (-1 : ℝ) ^ (m + 1) * R ≤ R := by nlinarith
  nlinarith

/-- Even-`n` complex non-reality witness for the `bt ≤ -1` upper-bound expression at `n = 4`,
`b = -3`, `bt = -4` (`3 ≤ 4`, `-3 < -2`, `-4 ≤ -1`, `-4 < -3 + 1`):
`nearToeplitzTridiag 4 (-3) (-4)` is invertible, and for every choice of complex square roots
`w₁^2 = r₁(-3)^5` and `w₂^2 = r₂(-3)^5`, substituting `w₁ - w₂` for `γ_{5/2}` yields a complex
number with nonzero imaginary part. -/
theorem upper_bound_three_four_neg_three_neg_four_im_ne_zero {w₁ w₂ : ℂ}
    (hw₁ : w₁ ^ 2 = ((tridiagRootOne (-3) ^ 5 : ℝ) : ℂ))
    (hw₂ : w₂ ^ 2 = ((tridiagRootTwo (-3) ^ 5 : ℝ) : ℂ)) :
    IsUnit (nearToeplitzTridiag 4 (-3) (-4)) ∧
      ((1 : ℂ) / ((-3 : ℂ) + 2) *
          (2 * (1 - (-4 : ℂ) + (-3 : ℂ)) * ((-3 : ℂ) + 1) / (-4 : ℂ) *
              ((w₁ - w₂) / (tridiagGamma (-3) 5 : ℂ)) -
            1)).im ≠ 0 := by
  refine ⟨isUnit_nearToeplitzTridiag_of_le_neg_one (by omega) (by norm_num) (by norm_num), ?_⟩
  have him_ne : (w₁ - w₂).im ≠ 0 :=
    complex_half_power_diff_im_ne_zero_of_even (n := 4) ⟨2, rfl⟩ (by norm_num) hw₁ hw₂
  have hg5_ne : tridiagGamma (-3) 5 ≠ 0 :=
    tridiagGamma_ne_zero (by norm_num : (2 : ℝ) < |-3|) (by omega)
  have hg5_c_ne : (tridiagGamma (-3) 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg5_ne
  have hlin :
      (1 : ℂ) / ((-3 : ℂ) + 2) *
          (2 * (1 - (-4 : ℂ) + (-3 : ℂ)) * ((-3 : ℂ) + 1) / (-4 : ℂ) *
              ((w₁ - w₂) / (tridiagGamma (-3) 5 : ℂ)) -
            1) =
        (1 : ℂ) + ((-2 / tridiagGamma (-3) 5 : ℝ) : ℂ) * (w₁ - w₂) := by
    push_cast
    field_simp [hg5_c_ne]
    ring
  rw [hlin]
  simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  exact mul_ne_zero (div_ne_zero (by norm_num) hg5_ne) him_ne

/-- Even-`n` complex non-reality witness for the `-1 < bt` upper-bound expression at `n = 4`,
`b = -3`, `bt = 0` (`3 ≤ 4`, `-3 < -2`, `-1 < 0`): `nearToeplitzTridiag 4 (-3) 0` is invertible,
and for every choice of complex square roots `w₁^2 = r₁(-3)^5` and `w₂^2 = r₂(-3)^5`,
substituting `w₁ - w₂` for `γ_{5/2}` yields a complex number with nonzero imaginary part. -/
theorem upper_bound_four_four_neg_three_zero_im_ne_zero {w₁ w₂ : ℂ}
    (hw₁ : w₁ ^ 2 = ((tridiagRootOne (-3) ^ 5 : ℝ) : ℂ))
    (hw₂ : w₂ ^ 2 = ((tridiagRootTwo (-3) ^ 5 : ℝ) : ℂ)) :
    IsUnit (nearToeplitzTridiag 4 (-3) 0) ∧
      (-(((tridiagGamma (-3) 5 : ℂ) - 2 * (w₁ - w₂)) /
            (((-3 : ℂ) + 2) * (tridiagGamma (-3) 5 : ℂ))) -
          ((|nearToeplitzNegNormK 4 (-3) 0| / (-3 + 2) *
              ((-1 : ℝ) ^ (4 + 1) * tridiagGamma (-3) 4 + tridiagGamma (-3) 1) *
              ((-1 : ℝ) ^ 4 * (tridiagGamma (-3) 5 + tridiagGamma (-3) 4) -
                tridiagGamma (-3) 1) : ℝ) : ℂ) -
          ((|nearToeplitzNegNormK 4 (-3) 0 * (0 - -3)| / (-3 + 2) *
              tridiagGamma (-3) 3 * tridiagGamma (-3) 5 : ℝ) : ℂ)).im ≠ 0 := by
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hunit : IsUnit (nearToeplitzTridiag 4 (-3) 0) := by
    rw [isUnit_nearToeplitzTridiag_iff_ne_crit_neg (by omega) (by norm_num : (-3 : ℝ) < -2) 0]
    have he4 : Even 4 := ⟨2, rfl⟩
    rw [nearToeplitzCritOne_of_even he4 (-3), nearToeplitzCritTwo_of_even he4 (-3), neg_neg]
    have hc2_pos : 0 < nearToeplitzCritTwo 4 3 := by
      have hden : 0 < tridiagGamma 3 4 - tridiagGamma 3 1 :=
        sub_pos.2 (strictMono_tridiagGamma hb3 (by omega))
      have hrec := tridiagGamma_add_two (by norm_num : (2 : ℝ) ≤ |3|) 3
      have hg2 := tridiagGamma_two_eq_mul_one 3
      have hlt23 : tridiagGamma 3 2 < tridiagGamma 3 3 :=
        strictMono_tridiagGamma hb3 (by omega)
      have hrew : nearToeplitzCritTwo 4 3 =
          (tridiagGamma 3 3 - tridiagGamma 3 2) / (tridiagGamma 3 4 - tridiagGamma 3 1) := by
        rw [nearToeplitzCritTwo_def]
        field_simp [hden.ne']
        linarith
      rw [hrew]
      exact div_pos (by linarith) hden
    have hc1_gt : nearToeplitzCritTwo 4 3 < nearToeplitzCritOne 4 3 :=
      (nearToeplitzCrit_lt_one_bounds (by omega) hb3).2.1
    exact ⟨by linarith, by linarith⟩
  refine ⟨hunit, ?_⟩
  have him_ne : (w₁ - w₂).im ≠ 0 :=
    complex_half_power_diff_im_ne_zero_of_even (n := 4) ⟨2, rfl⟩ (by norm_num) hw₁ hw₂
  have hg5_ne : tridiagGamma (-3) 5 ≠ 0 :=
    tridiagGamma_ne_zero (by norm_num : (2 : ℝ) < |-3|) (by omega)
  have hg5_c_ne : (tridiagGamma (-3) 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg5_ne
  have hlead :
      -(((tridiagGamma (-3) 5 : ℂ) - 2 * (w₁ - w₂)) /
          (((-3 : ℂ) + 2) * (tridiagGamma (-3) 5 : ℂ))) =
        (1 : ℂ) + ((-2 / tridiagGamma (-3) 5 : ℝ) : ℂ) * (w₁ - w₂) := by
    push_cast
    field_simp [hg5_c_ne]
    ring
  rw [hlead]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.add_im, Complex.one_im,
    zero_add, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
  exact mul_ne_zero (div_ne_zero (by norm_num) hg5_ne) him_ne

/-! ### 4. Fisher Nonlinear Fixed-Point Contraction and `|bt| < 1` Benchmarks -/

/-- Strict upper bound `‖(nearToeplitzTridiag 20 4 4)⁻¹‖ < 1 / 2` for the `n = 20`, `b = bt = 4`
Fisher discretization matrix. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_twenty_four_lt_half :
    ‖(nearToeplitzTridiag 20 4 4)⁻¹‖ < 1 / 2 := by
  have hb4 : (2 : ℝ) < 4 := by norm_num
  have hle := linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt (n := 20) (by omega) hb4
    (by norm_num : (4 : ℝ) - 1 < 4)
  have hrat_pos : 0 < tridiagGammaReal 4 (((20 : ℝ) + 1) / 2) / tridiagGamma 4 (20 + 1) :=
    div_pos (tridiagGammaReal_pos hb4 (by positivity)) (tridiagGamma_pos hb4 (by omega))
  refine lt_of_le_of_lt hle ?_
  nlinarith

/-- Positive-regime Fisher fixed-point contraction benchmark (`n = 20`, `b = bt = 4`,
`h = 2 / 20 = 1 / 10`): for any `Lc`-Lipschitz nonlinearity `f` with `Lc ≤ 32`, the contraction
factor `(1 / 10)^2 * ‖T̃_{20}⁻¹‖ * Lc` is strictly below `4 / 25 = 0.16`, and the discrete
nonlinear boundary value system admits a unique solution. -/
theorem existsUnique_fisher_fixedPoint_table_one {f : (Fin 20 → ℝ) → (Fin 20 → ℝ)} {Lc : ℝ≥0}
    (hf : LipschitzWith Lc f) (hLc : (Lc : ℝ) ≤ 32) :
    (1 / 10 : ℝ) ^ 2 * ‖(nearToeplitzTridiag 20 4 4)⁻¹‖ * (Lc : ℝ) < 4 / 25 ∧
      ∃! uStar : Fin 20 → ℝ,
        nearToeplitzTridiag 20 4 4 *ᵥ uStar = (1 / 10 : ℝ) ^ 2 • f uStar := by
  have hnorm_lt := linfty_opNorm_nearToeplitzTridiag_inv_twenty_four_lt_half
  have hrate : (1 / 10 : ℝ) ^ 2 * ‖(nearToeplitzTridiag 20 4 4)⁻¹‖ * (Lc : ℝ) < 4 / 25 := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg Lc) with h0 | hpos
    · rw [← h0]; norm_num
    · have hmul : ‖(nearToeplitzTridiag 20 4 4)⁻¹‖ * (Lc : ℝ) < (1 / 2) * (Lc : ℝ) :=
        mul_lt_mul_of_pos_right hnorm_lt hpos
      linarith
  have hunit : IsUnit (nearToeplitzTridiag 20 4 4) :=
    isUnit_nearToeplitzTridiag_of_one_le (by omega) (by norm_num) (by norm_num)
  exact ⟨hrate,
    existsUnique_mulVec_eq_smul_of_norm_inv_lt hunit (1 / 10) hf (by linarith)⟩

/-- Strict upper bound `‖(nearToeplitzTridiag 50 (-4) (-4))⁻¹‖ < 1 / 2` for the even-dimension
`n = 50`, `b = bt = -4` Fisher discretization matrix. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_fifty_neg_four_lt_half :
    ‖(nearToeplitzTridiag 50 (-4) (-4))⁻¹‖ < 1 / 2 := by
  have hle := linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_add_one_repaired (n := 50)
    (by omega) (by norm_num : (-4 : ℝ) < -2) (by norm_num : (-4 : ℝ) < -4 + 1)
  have hb4 : (2 : ℝ) < -(-4 : ℝ) := by norm_num
  have hrat_pos :
      0 < tridiagGammaReal (-(-4 : ℝ)) (((50 : ℝ) + 1) / 2) /
        tridiagGamma (-(-4 : ℝ)) (50 + 1) :=
    div_pos (tridiagGammaReal_pos hb4 (by positivity)) (tridiagGamma_pos hb4 (by omega))
  refine lt_of_le_of_lt hle ?_
  nlinarith

/-- Negative-regime Fisher fixed-point contraction benchmark (`n = 50`, `b = bt = -4`,
`h = 1 / 50`): for any `Lc`-Lipschitz nonlinearity `f` with `Lc ≤ 729`, the contraction factor
`(1 / 50)^2 * ‖T̃_{50}⁻¹‖ * Lc` is strictly below `729 / 5000 = 0.1458`, and the discrete
nonlinear boundary value system admits a unique solution. -/
theorem existsUnique_fisher_fixedPoint_table_two {f : (Fin 50 → ℝ) → (Fin 50 → ℝ)} {Lc : ℝ≥0}
    (hf : LipschitzWith Lc f) (hLc : (Lc : ℝ) ≤ 729) :
    (1 / 50 : ℝ) ^ 2 * ‖(nearToeplitzTridiag 50 (-4) (-4))⁻¹‖ * (Lc : ℝ) < 729 / 5000 ∧
      ∃! uStar : Fin 50 → ℝ,
        nearToeplitzTridiag 50 (-4) (-4) *ᵥ uStar = (1 / 50 : ℝ) ^ 2 • f uStar := by
  have hnorm_lt := linfty_opNorm_nearToeplitzTridiag_inv_fifty_neg_four_lt_half
  have hrate :
      (1 / 50 : ℝ) ^ 2 * ‖(nearToeplitzTridiag 50 (-4) (-4))⁻¹‖ * (Lc : ℝ) < 729 / 5000 := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg Lc) with h0 | hpos
    · rw [← h0]; norm_num
    · have hmul : ‖(nearToeplitzTridiag 50 (-4) (-4))⁻¹‖ * (Lc : ℝ) < (1 / 2) * (Lc : ℝ) :=
        mul_lt_mul_of_pos_right hnorm_lt hpos
      linarith
  have hunit : IsUnit (nearToeplitzTridiag 50 (-4) (-4)) :=
    isUnit_nearToeplitzTridiag_of_le_neg_one (by omega) (by norm_num) (by norm_num)
  exact ⟨hrate,
    existsUnique_mulVec_eq_smul_of_norm_inv_lt hunit (1 / 50) hf (by linarith)⟩

private lemma crit_values_five_three :
    nearToeplitzCritOne 5 3 = 3 / 7 ∧ nearToeplitzCritTwo 5 3 = 1 / 3 := by
  have habs : (2 : ℝ) ≤ |3| := by norm_num
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hg1_ne : tridiagGamma 3 1 ≠ 0 := (tridiagGamma_pos hb3 le_rfl).ne'
  have hg2 := tridiagGamma_two_eq_mul_one 3
  have hr1 := tridiagGamma_add_two habs 1
  have hr2 := tridiagGamma_add_two habs 2
  have hr3 := tridiagGamma_add_two habs 3
  have hr4 := tridiagGamma_add_two habs 4
  have hg5 : tridiagGamma 3 5 = 55 * tridiagGamma 3 1 := by linarith
  have hg6 : tridiagGamma 3 6 = 144 * tridiagGamma 3 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [nearToeplitzCritOne_def, hg5, hg6]
    field_simp [hg1_ne]
    ring
  · rw [nearToeplitzCritTwo_def, hg5, hg6]
    field_simp [hg1_ne]
    ring

/-- Concrete non-corner-dominant (`bt < 1`) positive-regime benchmark at `n = 5`, `b = 3`,
`bt = 1 / 2`: `nearToeplitzTridiag 5 3 (1 / 2)` is invertible and satisfies the `bt < 1`
`ℓ^∞` operator-norm upper bound. -/
theorem non_corner_dominant_benchmark_pos_five_three_half :
    IsUnit (nearToeplitzTridiag 5 3 (1 / 2)) ∧
      ‖(nearToeplitzTridiag 5 3 (1 / 2))⁻¹‖ ≤
        (tridiagGamma 3 6 - 2 * tridiagGammaReal 3 (((5 : ℝ) + 1) / 2)) /
            ((3 - 2) * tridiagGamma 3 6) +
          |nearToeplitzNormK 5 3 (1 / 2)| / (3 - 2) *
            (tridiagGamma 3 5 + tridiagGamma 3 1) *
            (tridiagGamma 3 6 - tridiagGamma 3 5 - tridiagGamma 3 1) +
          |nearToeplitzNormK 5 3 (1 / 2) * (1 / 2 - 3)| / (3 - 2) *
            tridiagGamma 3 4 * tridiagGamma 3 6 := by
  obtain ⟨hc1, hc2⟩ := crit_values_five_three
  have hunit : IsUnit (nearToeplitzTridiag 5 3 (1 / 2)) :=
    isUnit_nearToeplitzTridiag_of_ne_crit_pos (by omega) (by norm_num)
      (by rw [hc1]; norm_num) (by rw [hc2]; norm_num)
  exact ⟨hunit,
    linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one (n := 5) (by omega) (by norm_num)
      (by norm_num) hunit⟩

/-- Concrete non-corner-dominant (`-1 < bt`) negative-regime benchmark at `n = 5`, `b = -3`,
`bt = -1 / 2`: `nearToeplitzTridiag 5 (-3) (-1 / 2)` is invertible and satisfies both the
all-`n` and odd-`n` `ℓ^∞` operator-norm upper bounds. -/
theorem non_corner_dominant_benchmark_neg_five_neg_three_neg_half :
    IsUnit (nearToeplitzTridiag 5 (-3) (-1 / 2)) ∧
      ‖(nearToeplitzTridiag 5 (-3) (-1 / 2))⁻¹‖ ≤
        -(tridiagGamma 3 6 - 2 * tridiagGammaReal 3 (((5 : ℝ) + 1) / 2)) /
            ((-3 + 2) * tridiagGamma 3 6) -
          |nearToeplitzNegNormK 5 (-3) (-1 / 2)| / (-3 + 2) *
            ((-1 : ℝ) ^ 6 * tridiagGamma (-3) 5 + tridiagGamma (-3) 1) *
            ((-1 : ℝ) ^ 5 * (tridiagGamma (-3) 6 + tridiagGamma (-3) 5) -
              tridiagGamma (-3) 1) -
          |nearToeplitzNegNormK 5 (-3) (-1 / 2) * (-1 / 2 - -3)| / (-3 + 2) *
            tridiagGamma (-3) 4 * tridiagGamma (-3) 6 ∧
      ‖(nearToeplitzTridiag 5 (-3) (-1 / 2))⁻¹‖ ≤
        -(tridiagGamma (-3) 6 - 2 * tridiagGamma (-3) 3) /
            ((-3 + 2) * tridiagGamma (-3) 6) -
          |nearToeplitzNegNormK 5 (-3) (-1 / 2)| / (-3 + 2) *
            ((-1 : ℝ) ^ 6 * tridiagGamma (-3) 5 + tridiagGamma (-3) 1) *
            ((-1 : ℝ) ^ 5 * (tridiagGamma (-3) 6 + tridiagGamma (-3) 5) -
              tridiagGamma (-3) 1) -
          |nearToeplitzNegNormK 5 (-3) (-1 / 2) * (-1 / 2 - -3)| / (-3 + 2) *
            tridiagGamma (-3) 4 * tridiagGamma (-3) 6 := by
  have hunit_pos := non_corner_dominant_benchmark_pos_five_three_half.1
  have hunit : IsUnit (nearToeplitzTridiag 5 (-3) (-1 / 2)) := by
    rw [isUnit_nearToeplitzTridiag_neg_iff]
    simpa only [neg_neg, neg_div] using hunit_pos
  have hb : (-3 : ℝ) < -2 := by norm_num
  have hbt : (-1 : ℝ) < -1 / 2 := by norm_num
  have hrep :=
    linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired (n := 5) (by omega) hb hbt
      hunit
  have hodd :=
    linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd (n := 5) (by omega) ⟨2, rfl⟩ hb
      hbt hunit
  simp only [neg_neg, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv] at hrep hodd
  exact ⟨hunit, hrep, hodd⟩

end Papers.arxiv_2406_01035
