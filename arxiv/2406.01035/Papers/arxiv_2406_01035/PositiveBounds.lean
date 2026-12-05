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

public import Papers.arxiv_2406_01035.CompactInverse

/-!
# Entrywise Positivity, Row-Sum Extrema, and `ℓ^∞` Norm Bounds for `b > 2`

For the symmetric tridiagonal near-Toeplitz matrix `T̃_n = Matrix.nearToeplitzTridiag n b bt` in the
strictly diagonally dominant positive regime `b > 2` (`n ≥ 3`), this module establishes:

1. Strict entrywise positivity `0 < (T̃_n⁻¹)_{i, j}` whenever `bt ≥ 1`.
2. Monotonicity and endpoint/midpoint extremal properties of both the continuous row-sum profile
   `Matrix.nearToeplitzRowSumProfile` on `[1, n]` and the discrete row sums on `Fin n` across the
   four parameter regimes `bt > b - 1`, `bt = b - 1`, `bt₁ < bt < b - 1`, and `bt < bt₁`.
3. Explicit two-sided bounds on every row sum of `T̃_n⁻¹` in the regimes `bt > b - 1`,
   `bt = b - 1`, `2 / b < bt < b - 1`, and `bt < r₂`.
4. Induced `ℓ^∞` operator-norm upper bounds for `T̃_n⁻¹` both when `bt ≥ 1` (via entrywise
   positivity and the row-sum upper bounds) and when `bt < 1` (via triangle-inequality summation of
   the Sherman–Morrison expansion), together with the boundary-factored absolute row-sum identity.

## Main declarations

* **Entrywise positivity**: `Matrix.nearToeplitzTridiag_inv_apply_pos`.
* **Row-sum profile and extrema**: `Matrix.nearToeplitzRowSumProfile`,
  `Matrix.nearToeplitzRowSumProfile_nat_eq`,
  `Matrix.nearToeplitzRowSumProfile_bounds_gt`,
  `Matrix.nearToeplitzRowSumProfile_eq_const`,
  `Matrix.nearToeplitzRowSumProfile_bounds_mid`,
  `Matrix.nearToeplitzRowSumProfile_bounds_lt_critOne`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_gt`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_eq_const`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_mid`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_lt_critOne`.
* **Explicit row-sum bounds**:
  `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_gt`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_mid`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_lt_of_four_le`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_lt_rootTwo`.
* **Induced `ℓ^∞` operator-norm bounds and absolute row-sum decomposition**:
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le_lt`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_general`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one`,
  `Matrix.sum_abs_nearToeplitzTridiag_inv_row_eq`.
* **Discrepancy witnesses**:
  `Matrix.not_exists_one_le_and_lt_nearToeplitzCritOne`,
  `Matrix.not_exists_one_le_and_lt_tridiagRootTwo`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_lt_profile_mid_of_even`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_three_three_one_eq`.

## Source correspondence

* `arXiv:2406.01035v1`:
  - Section 3.2, Positivity lemma: `Matrix.nearToeplitzTridiag_inv_apply_pos`
  - Section 3.2, Lemma `\label{lem:rowsum1}`: `Matrix.nearToeplitzRowSumProfile_bounds_gt`,
    `Matrix.nearToeplitzRowSumProfile_eq_const`, `Matrix.nearToeplitzRowSumProfile_bounds_mid`,
    `Matrix.nearToeplitzRowSumProfile_bounds_lt_critOne`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_gt`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_mid`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_extrema_lt_critOne`
  - Section 3.2, Theorem `\label{lem:rowsum2}`:
    `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_gt`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_eq_const`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_mid`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_lt_of_four_le`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_bounds_lt_rootTwo`
  - Section 3.3, `∞`-norm upper bound for `bt ≥ 1` (`\label{upper_bound_1}`):
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le`
  - Section 3.3, Theorem `\label{theor_upper_bound_2}` and Eq. `\label{eq2_wsum}`:
    `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one`,
    `Matrix.sum_abs_nearToeplitzTridiag_inv_row_eq`
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

open Matrix
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Strict Entrywise Positivity of `T̃_n⁻¹` for `b > 2`, `bt ≥ 1`, `n ≥ 3` -/

private lemma tridiagGamma_succ_add_sub_mul_pos {b bt : ℝ} (hb : 2 < b) (hbt : 1 ≤ bt)
    (m : ℕ) :
    0 < tridiagGamma b (m + 1) + (bt - b) * tridiagGamma b m := by
  have habs : 2 ≤ |b| := by linarith [le_abs_self b]
  rcases m with _ | k
  · simp only [tridiagGamma_zero, mul_zero, add_zero]
    exact tridiagGamma_pos hb le_rfl
  · have hrec := tridiagGamma_add_two habs k
    have hgk1_pos : 0 < tridiagGamma b (k + 1) := tridiagGamma_pos hb (by omega)
    have hlt : tridiagGamma b k < tridiagGamma b (k + 1) :=
      strictMono_tridiagGamma hb (Nat.lt_succ_self k)
    have hge : tridiagGamma b (k + 1) ≤ bt * tridiagGamma b (k + 1) := by nlinarith
    linarith

private lemma nearToeplitzCompactConst_pos {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : 1 ≤ bt) :
    0 < nearToeplitzCompactConst n b bt := by
  obtain ⟨_, hlt12, hlt1⟩ := nearToeplitzCrit_lt_one_bounds hn hb
  have hg1 : 0 < tridiagGamma b 1 := tridiagGamma_pos hb le_rfl
  have hgn : 0 < tridiagGamma b n := tridiagGamma_pos hb (by omega)
  have hgn1 : 0 < tridiagGamma b (n + 1) := tridiagGamma_pos hb (by omega)
  have hadd_pos : 0 < tridiagGamma b n + tridiagGamma b 1 := add_pos hgn hg1
  have hsub_pos : 0 < tridiagGamma b n - tridiagGamma b 1 :=
    sub_pos.2 (strictMono_tridiagGamma hb (by omega))
  have hf1 : 0 < tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) := by
    have heq : tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) =
        (tridiagGamma b n + tridiagGamma b 1) * (bt - nearToeplitzCritOne n b) := by
      rw [nearToeplitzCritOne_def]
      field_simp [hadd_pos.ne']
      ring
    rw [heq]
    exact mul_pos hadd_pos (by linarith)
  have hf2 : 0 < tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n - tridiagGamma b 1) := by
    have heq : tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n - tridiagGamma b 1) =
        (tridiagGamma b n - tridiagGamma b 1) * (bt - nearToeplitzCritTwo n b) := by
      rw [nearToeplitzCritTwo_def]
      field_simp [hsub_pos.ne']
      ring
    rw [heq]
    exact mul_pos hsub_pos (by linarith)
  have hD_pos : 0 < (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2 := by
    have hfac : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          ((bt - b) * tridiagGamma b 1) ^ 2 =
        (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) *
          (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n - tridiagGamma b 1)) := by ring
    rw [hfac]
    exact mul_pos hf1 hf2
  rw [nearToeplitzCompactConst_def]
  exact div_pos hgn1 (mul_pos hg1 hD_pos)

/-- For `3 ≤ n`, `2 < b`, and `1 ≤ bt`, every entry of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` is
strictly positive. -/
theorem nearToeplitzTridiag_inv_apply_pos {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : 1 ≤ bt) (i j : Fin n) :
    0 < (nearToeplitzTridiag n b bt)⁻¹ i j := by
  have hTt : IsUnit (nearToeplitzTridiag n b bt) :=
    isUnit_nearToeplitzTridiag_of_one_le hn hb hbt
  have hlow : ∀ r s : Fin n, s ≤ r → 0 < (nearToeplitzTridiag n b bt)⁻¹ r s := by
    intro r s hrs
    rw [nearToeplitzTridiag_inv_apply_compact (by omega) hb hTt hrs]
    have hr_idx : n - r.1 = (n - 1 - r.1) + 1 := by have := r.isLt; omega
    rw [hr_idx]
    exact mul_pos
      (mul_pos (nearToeplitzCompactConst_pos hn hb hbt)
        (tridiagGamma_succ_add_sub_mul_pos hb hbt (n - 1 - r.1)))
      (tridiagGamma_succ_add_sub_mul_pos hb hbt s.1)
  rcases le_total j i with hji | hij
  · exact hlow i j hji
  · rw [IsSymm.inv_apply (isSymm_nearToeplitzTridiag n b bt) i j]
    exact hlow j i hij

/-! ### 2. Continuous Row-Sum Profile, Discrete Row-Sum Extrema, and Witnesses -/

/-- Continuous row-sum profile `R(x)` interpolating the row sums of
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` at `x = i.1 + 1`. -/
noncomputable def nearToeplitzRowSumProfile (n : ℕ) (b bt x : ℝ) : ℝ :=
  1 / (b - 2) +
    (b - bt - 1) / (b - 2) *
      ((tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x)) /
        (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)))

/-- Definitional expansion of `Matrix.nearToeplitzRowSumProfile`. -/
theorem nearToeplitzRowSumProfile_def (n : ℕ) (b bt x : ℝ) :
    nearToeplitzRowSumProfile n b bt x =
      1 / (b - 2) +
        (b - bt - 1) / (b - 2) *
          ((tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x)) /
            (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1))) := rfl

private lemma gammaReal_add_nat_eq (b : ℝ) {n k : ℕ} (hk : k ≤ n) :
    tridiagGammaReal b ((k : ℝ) + 1) +
      tridiagGammaReal b ((n : ℝ) + 1 - ((k : ℝ) + 1)) =
      tridiagGamma b (k + 1) + tridiagGamma b (n - k) := by
  have hx2 : (n : ℝ) + 1 - ((k : ℝ) + 1) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; ring
  have hx1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by simp [Nat.cast_add]
  rw [hx2, hx1, tridiagGammaReal_natCast, tridiagGammaReal_natCast]

/-- Evaluation of `Matrix.nearToeplitzRowSumProfile` at `x = i.1 + 1` agrees with the `i`-th row
sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` (`2 ≤ n`, `2 < b`). -/
theorem nearToeplitzRowSumProfile_nat_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    nearToeplitzRowSumProfile n b bt (i.1 + 1 : ℝ) =
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j := by
  rw [nearToeplitzRowSumProfile_def, sum_nearToeplitzTridiag_inv_row_pos hn hb hTt i,
    gammaReal_add_nat_eq b i.isLt.le]

private lemma rowSum_denom_eq_mul_sub_critOne {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 2 < b)
    (bt : ℝ) :
    tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) =
      (tridiagGamma b n + tridiagGamma b 1) * (bt - nearToeplitzCritOne n b) := by
  have hadd_pos : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb hn) (tridiagGamma_pos hb le_rfl)
  rw [nearToeplitzCritOne_def]
  field_simp [hadd_pos.ne']
  ring

private lemma nearToeplitzRowSumProfile_symm (n : ℕ) (b bt x : ℝ) :
    nearToeplitzRowSumProfile n b bt ((n : ℝ) + 1 - x) = nearToeplitzRowSumProfile n b bt x := by
  rw [nearToeplitzRowSumProfile_def, nearToeplitzRowSumProfile_def]
  have hsub : (n : ℝ) + 1 - ((n : ℝ) + 1 - x) = x := by ring
  rw [hsub, add_comm (tridiagGammaReal b x)]

private lemma nearToeplitzRowSumProfile_endpoints_eq (n : ℕ) (b bt : ℝ) :
    nearToeplitzRowSumProfile n b bt (n : ℝ) = nearToeplitzRowSumProfile n b bt 1 := by
  simpa only [add_sub_cancel_right] using nearToeplitzRowSumProfile_symm n b bt 1

private lemma profile_coeff_neg_of_gt {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : b - 1 < bt) :
    (b - bt - 1) / (b - 2) /
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) < 0 := by
  have hcrit : nearToeplitzCritOne n b < 1 := (nearToeplitzCrit_lt_one_bounds hn hb).2.2
  have hadd_pos : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb (by omega)) (tridiagGamma_pos hb le_rfl)
  have hden_pos :
      0 < tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) := by
    rw [rowSum_denom_eq_mul_sub_critOne (by omega) hb bt]
    exact mul_pos hadd_pos (by linarith)
  have hnum_neg : (b - bt - 1) / (b - 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

private lemma profile_coeff_pos_of_mid {n : ℕ} (hn : 1 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt1 : nearToeplitzCritOne n b < bt) (hbt2 : bt < b - 1) :
    0 < (b - bt - 1) / (b - 2) /
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) := by
  have hadd_pos : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb hn) (tridiagGamma_pos hb le_rfl)
  have hden_pos :
      0 < tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) := by
    rw [rowSum_denom_eq_mul_sub_critOne hn hb bt]
    exact mul_pos hadd_pos (by linarith)
  exact div_pos (div_pos (by linarith) (by linarith)) hden_pos

private lemma profile_coeff_neg_of_lt_critOne {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : bt < nearToeplitzCritOne n b) :
    (b - bt - 1) / (b - 2) /
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) < 0 := by
  have hcrit : nearToeplitzCritOne n b < 1 := (nearToeplitzCrit_lt_one_bounds hn hb).2.2
  have hadd_pos : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb (by omega)) (tridiagGamma_pos hb le_rfl)
  have hden_neg :
      tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) < 0 := by
    rw [rowSum_denom_eq_mul_sub_critOne (by omega) hb bt]
    exact mul_neg_of_pos_of_neg hadd_pos (by linarith)
  have hnum_pos : 0 < (b - bt - 1) / (b - 2) := div_pos (by linarith) (by linarith)
  exact div_neg_of_pos_of_neg hnum_pos hden_neg

private lemma profile_eq_linear (n : ℕ) (b bt x : ℝ) :
    nearToeplitzRowSumProfile n b bt x =
      1 / (b - 2) +
        ((b - bt - 1) / (b - 2) /
          (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1))) *
          (tridiagGammaReal b x + tridiagGammaReal b ((n : ℝ) + 1 - x)) := by
  rw [nearToeplitzRowSumProfile_def]
  ring

private lemma gammaReal_add_one_eq (n : ℕ) (b : ℝ) :
    tridiagGammaReal b 1 + tridiagGammaReal b ((n : ℝ) + 1 - 1) =
      tridiagGamma b 1 + tridiagGamma b n := by
  simpa only [Nat.cast_zero, zero_add, Nat.sub_zero] using gammaReal_add_nat_eq b (Nat.zero_le n)

private lemma gammaReal_add_mid_eq (n : ℕ) (b : ℝ) :
    tridiagGammaReal b (((n : ℝ) + 1) / 2) +
      tridiagGammaReal b ((n : ℝ) + 1 - ((n : ℝ) + 1) / 2) =
      2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) := by
  have hsub : (n : ℝ) + 1 - ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [hsub, two_mul]

private lemma profile_bounds_of_coeff_neg {n : ℕ} {b bt x : ℝ} (hb : 2 < b)
    (hx : x ∈ Set.Icc (1 : ℝ) n)
    (hc : (b - bt - 1) / (b - 2) /
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) < 0) :
    nearToeplitzRowSumProfile n b bt 1 ≤ nearToeplitzRowSumProfile n b bt x ∧
      nearToeplitzRowSumProfile n b bt (n : ℝ) = nearToeplitzRowSumProfile n b bt 1 ∧
      nearToeplitzRowSumProfile n b bt x ≤
        nearToeplitzRowSumProfile n b bt (((n : ℝ) + 1) / 2) := by
  have hlow_g := two_mul_tridiagGammaReal_half_le_add hb n x
  have hhigh_g := tridiagGammaReal_add_le_endpoints hb hx.1 hx.2
  refine ⟨?_, nearToeplitzRowSumProfile_endpoints_eq n b bt, ?_⟩
  · rw [profile_eq_linear n b bt 1, profile_eq_linear n b bt x, gammaReal_add_one_eq]
    nlinarith
  · rw [profile_eq_linear n b bt x, profile_eq_linear n b bt (((n : ℝ) + 1) / 2),
      gammaReal_add_mid_eq]
    nlinarith

/-- Continuous-profile row-sum extrema for `3 ≤ n`, `2 < b`, `b - 1 < bt`, and `x ∈ [1, n]`:
the minimum is attained at `x = 1` and `x = n`, and the maximum at `x = (n + 1) / 2`. -/
theorem nearToeplitzRowSumProfile_bounds_gt {n : ℕ} (hn : 3 ≤ n) {b bt x : ℝ} (hb : 2 < b)
    (hbt : b - 1 < bt) (hx : x ∈ Set.Icc (1 : ℝ) n) :
    nearToeplitzRowSumProfile n b bt 1 ≤ nearToeplitzRowSumProfile n b bt x ∧
      nearToeplitzRowSumProfile n b bt (n : ℝ) = nearToeplitzRowSumProfile n b bt 1 ∧
      nearToeplitzRowSumProfile n b bt x ≤
        nearToeplitzRowSumProfile n b bt (((n : ℝ) + 1) / 2) :=
  profile_bounds_of_coeff_neg hb hx (profile_coeff_neg_of_gt hn hb hbt)

/-- At `bt = b - 1`, `Matrix.nearToeplitzRowSumProfile n b (b - 1) x` equals `1 / (b - 2)` for
every `x : ℝ`. -/
theorem nearToeplitzRowSumProfile_eq_const (n : ℕ) (b x : ℝ) :
    nearToeplitzRowSumProfile n b (b - 1) x = 1 / (b - 2) := by
  rw [nearToeplitzRowSumProfile_def]
  have hzero : b - (b - 1) - 1 = 0 := by ring
  rw [hzero, zero_div, zero_mul, add_zero]

/-- Continuous-profile row-sum extrema for `3 ≤ n`, `2 < b`, `bt₁ < bt < b - 1`, and `x ∈ [1, n]`:
the minimum is attained at `x = (n + 1) / 2`, and the maximum at `x = 1` and `x = n`. -/
theorem nearToeplitzRowSumProfile_bounds_mid {n : ℕ} (hn : 3 ≤ n) {b bt x : ℝ} (hb : 2 < b)
    (hbt1 : nearToeplitzCritOne n b < bt) (hbt2 : bt < b - 1) (hx : x ∈ Set.Icc (1 : ℝ) n) :
    nearToeplitzRowSumProfile n b bt (((n : ℝ) + 1) / 2) ≤ nearToeplitzRowSumProfile n b bt x ∧
      nearToeplitzRowSumProfile n b bt x ≤ nearToeplitzRowSumProfile n b bt 1 ∧
      nearToeplitzRowSumProfile n b bt (n : ℝ) = nearToeplitzRowSumProfile n b bt 1 := by
  have hc := profile_coeff_pos_of_mid (by omega) hb hbt1 hbt2
  have hlow_g := two_mul_tridiagGammaReal_half_le_add hb n x
  have hhigh_g := tridiagGammaReal_add_le_endpoints hb hx.1 hx.2
  refine ⟨?_, ?_, nearToeplitzRowSumProfile_endpoints_eq n b bt⟩
  · rw [profile_eq_linear n b bt (((n : ℝ) + 1) / 2), profile_eq_linear n b bt x,
      gammaReal_add_mid_eq]
    nlinarith
  · rw [profile_eq_linear n b bt x, profile_eq_linear n b bt 1, gammaReal_add_one_eq]
    nlinarith

/-- Continuous-profile row-sum extrema for `3 ≤ n`, `2 < b`, `bt < bt₁`, and `x ∈ [1, n]`:
the minimum is attained at `x = 1` and `x = n`, and the maximum at `x = (n + 1) / 2`. -/
theorem nearToeplitzRowSumProfile_bounds_lt_critOne {n : ℕ} (hn : 3 ≤ n) {b bt x : ℝ}
    (hb : 2 < b) (hbt : bt < nearToeplitzCritOne n b) (hx : x ∈ Set.Icc (1 : ℝ) n) :
    nearToeplitzRowSumProfile n b bt 1 ≤ nearToeplitzRowSumProfile n b bt x ∧
      nearToeplitzRowSumProfile n b bt (n : ℝ) = nearToeplitzRowSumProfile n b bt 1 ∧
      nearToeplitzRowSumProfile n b bt x ≤
        nearToeplitzRowSumProfile n b bt (((n : ℝ) + 1) / 2) :=
  profile_bounds_of_coeff_neg hb hx (profile_coeff_neg_of_lt_critOne hn hb hbt)

private lemma discrete_rowSum_bounds_of_coeff_neg {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt))
    (hc : (b - bt - 1) / (b - 2) /
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) < 0)
    (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j =
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨(n - 1) / 2, by omega⟩ j := by
  have hmid_idx : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
  have hmid_sub : n - (n - 1) / 2 = n + 1 - (n + 1) / 2 := by omega
  have hi_sub : n - i.1 = n + 1 - (i.1 + 1) := by omega
  have hlow_g := tridiagGamma_half_add_le hb (i := i.1 + 1) (n := n) (by omega)
  have hhigh_g := tridiagGamma_add_rev_le_endpoints hb (n := n) (by omega : 1 ≤ i.1 + 1)
    (Nat.succ_le_of_lt i.isLt)
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨0, by omega⟩,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨n - 1, by omega⟩,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨(n - 1) / 2, by omega⟩]
  dsimp only
  have hc0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have hcn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  rw [hc0, hcn]
  refine ⟨(nearToeplitzRowSumProfile_endpoints_eq n b bt).symm, ?_, ?_⟩
  · rw [profile_eq_linear n b bt 1, profile_eq_linear n b bt ((i.1 : ℝ) + 1),
      gammaReal_add_one_eq, gammaReal_add_nat_eq b i.isLt.le, hi_sub]
    nlinarith
  · rw [profile_eq_linear n b bt ((i.1 : ℝ) + 1),
      profile_eq_linear n b bt ((((n - 1) / 2 : ℕ) : ℝ) + 1),
      gammaReal_add_nat_eq b i.isLt.le, gammaReal_add_nat_eq b (by omega : (n - 1) / 2 ≤ n),
      hi_sub, hmid_idx, hmid_sub]
    nlinarith

/-- Discrete row-sum extrema on `Fin n` when `3 ≤ n`, `2 < b`, and `b - 1 < bt`:
rows `0` and `n - 1` have equal minimal row sums, and central row `(n - 1) / 2` attains the
maximal discrete row sum. -/
theorem sum_nearToeplitzTridiag_inv_row_extrema_gt {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : b - 1 < bt) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j =
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨(n - 1) / 2, by omega⟩ j :=
  discrete_rowSum_bounds_of_coeff_neg hn hb
    (isUnit_nearToeplitzTridiag_of_one_le hn hb (by linarith))
    (profile_coeff_neg_of_gt hn hb hbt) i

/-- Constant row sum `1 / (b - 2)` of `(Matrix.nearToeplitzTridiag n b (b - 1))⁻¹` when `3 ≤ n`
and `2 < b`. -/
theorem sum_nearToeplitzTridiag_inv_row_eq_const {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < b)
    (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b (b - 1))⁻¹ i j = 1 / (b - 2) := by
  have hTt : IsUnit (nearToeplitzTridiag n b (b - 1)) :=
    isUnit_nearToeplitzTridiag_of_one_le hn hb (by linarith)
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i, nearToeplitzRowSumProfile_eq_const]

/-- Discrete row-sum extrema on `Fin n` when `3 ≤ n`, `2 < b`, and `bt₁ < bt < b - 1`:
central row `(n - 1) / 2` attains the minimal discrete row sum, and rows `0` and `n - 1` have
equal maximal row sums. -/
theorem sum_nearToeplitzTridiag_inv_row_extrema_mid {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt1 : nearToeplitzCritOne n b < bt) (hbt2 : bt < b - 1) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨(n - 1) / 2, by omega⟩ j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j =
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ j := by
  obtain ⟨_, hcrit21, _⟩ := nearToeplitzCrit_lt_one_bounds hn hb
  have hTt : IsUnit (nearToeplitzTridiag n b bt) :=
    isUnit_nearToeplitzTridiag_of_ne_crit_pos hn hb (by linarith) (by linarith)
  have hc := profile_coeff_pos_of_mid (by omega) hb hbt1 hbt2
  have hmid_idx : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
  have hmid_sub : n - (n - 1) / 2 = n + 1 - (n + 1) / 2 := by omega
  have hi_sub : n - i.1 = n + 1 - (i.1 + 1) := by omega
  have hlow_g := tridiagGamma_half_add_le hb (i := i.1 + 1) (n := n) (by omega)
  have hhigh_g := tridiagGamma_add_rev_le_endpoints hb (n := n) (by omega : 1 ≤ i.1 + 1)
    (Nat.succ_le_of_lt i.isLt)
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨0, by omega⟩,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨n - 1, by omega⟩,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i,
    ← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt ⟨(n - 1) / 2, by omega⟩]
  dsimp only
  have hc0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have hcn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  rw [hc0, hcn]
  refine ⟨?_, ?_, (nearToeplitzRowSumProfile_endpoints_eq n b bt).symm⟩
  · rw [profile_eq_linear n b bt ((((n - 1) / 2 : ℕ) : ℝ) + 1),
      profile_eq_linear n b bt ((i.1 : ℝ) + 1),
      gammaReal_add_nat_eq b (by omega : (n - 1) / 2 ≤ n),
      gammaReal_add_nat_eq b i.isLt.le, hmid_idx, hmid_sub, hi_sub]
    nlinarith
  · rw [profile_eq_linear n b bt ((i.1 : ℝ) + 1), profile_eq_linear n b bt 1,
      gammaReal_add_nat_eq b i.isLt.le, hi_sub, gammaReal_add_one_eq]
    nlinarith

/-- Discrete row-sum extrema on `Fin n` when `3 ≤ n`, `2 < b`, `bt < bt₁`, and `T̃_n` is
invertible: rows `0` and `n - 1` have equal minimal row sums, and central row `(n - 1) / 2`
attains the maximal discrete row sum. -/
theorem sum_nearToeplitzTridiag_inv_row_extrema_lt_critOne {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt : bt < nearToeplitzCritOne n b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j =
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨(n - 1) / 2, by omega⟩ j :=
  discrete_rowSum_bounds_of_coeff_neg hn hb hTt (profile_coeff_neg_of_lt_critOne hn hb hbt) i

/-- Inconsistency of the preamble restriction `1 ≤ bt` with subcase `bt < bt₁` whenever `3 ≤ n`
and `2 < b`. -/
theorem not_exists_one_le_and_lt_nearToeplitzCritOne {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < b) :
    ¬∃ bt : ℝ, 1 ≤ bt ∧ bt < nearToeplitzCritOne n b := by
  rintro ⟨bt, h1, h2⟩
  linarith [(nearToeplitzCrit_lt_one_bounds hn hb).2.2]

/-- Inconsistency of the preamble restriction `1 ≤ bt` with subcase `bt < r₂` whenever `2 < b`. -/
theorem not_exists_one_le_and_lt_tridiagRootTwo {b : ℝ} (hb : 2 < b) :
    ¬∃ bt : ℝ, 1 ≤ bt ∧ bt < tridiagRootTwo b := by
  rintro ⟨bt, h1, h2⟩
  linarith [tridiagRootTwo_lt_one hb]

/-- Even-dimension gap witness (`n = 4`, `b = 3`, `bt = 3`): every discrete row sum is strictly
smaller than the continuous midpoint value `nearToeplitzRowSumProfile 4 3 3 ((4 + 1) / 2)`. -/
theorem sum_nearToeplitzTridiag_inv_row_lt_profile_mid_of_even :
    ∀ i : Fin 4,
      ∑ j : Fin 4, (nearToeplitzTridiag 4 3 3)⁻¹ i j <
        nearToeplitzRowSumProfile 4 3 3 ((4 + 1 : ℝ) / 2) := by
  intro i
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hbt : (3 : ℝ) - 1 < 3 := by norm_num
  have hTt : IsUnit (nearToeplitzTridiag 4 3 3) :=
    isUnit_nearToeplitzTridiag_of_one_le (by omega) hb3 (by norm_num)
  have hc := profile_coeff_neg_of_gt (n := 4) (by omega) hb3 hbt
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb3 hTt i,
    profile_eq_linear 4 3 3 ((i.1 : ℝ) + 1), profile_eq_linear 4 3 3 ((4 + 1 : ℝ) / 2)]
  have hmid2 : tridiagGammaReal 3 ((4 + 1 : ℝ) / 2) +
      tridiagGammaReal 3 (((4 : ℕ) : ℝ) + 1 - (4 + 1 : ℝ) / 2) =
      2 * tridiagGammaReal 3 ((((4 : ℕ) : ℝ) + 1) / 2) := by
    have hsub : ((4 : ℕ) : ℝ) + 1 - (4 + 1 : ℝ) / 2 = (((4 : ℕ) : ℝ) + 1) / 2 := by norm_num
    have hcast : (4 + 1 : ℝ) / 2 = (((4 : ℕ) : ℝ) + 1) / 2 := by norm_num
    rw [hsub, hcast, two_mul]
  have hcast_n : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have hne : ((i.1 : ℝ) + 1) ≠ (((4 : ℕ) : ℝ) + 1) / 2 := by
    intro heq
    have hmul : 2 * (i.1 + 1 : ℕ) = 5 := by
      have hr : 2 * ((i.1 : ℝ) + 1) = 5 := by rw [hcast_n] at heq; linarith
      exact_mod_cast hr
    omega
  have hle := two_mul_tridiagGammaReal_half_le_add hb3 4 ((i.1 : ℝ) + 1)
  have hneq_val : 2 * tridiagGammaReal 3 ((((4 : ℕ) : ℝ) + 1) / 2) ≠
      tridiagGammaReal 3 ((i.1 : ℝ) + 1) +
        tridiagGammaReal 3 (((4 : ℕ) : ℝ) + 1 - ((i.1 : ℝ) + 1)) := by
    rw [Ne, two_mul_tridiagGammaReal_half_eq_add_iff hb3 4 ((i.1 : ℝ) + 1)]
    exact hne
  have hlt_g : 2 * tridiagGammaReal 3 ((((4 : ℕ) : ℝ) + 1) / 2) <
      tridiagGammaReal 3 ((i.1 : ℝ) + 1) +
        tridiagGammaReal 3 (((4 : ℕ) : ℝ) + 1 - ((i.1 : ℝ) + 1)) :=
    lt_of_le_of_ne hle hneq_val
  rw [hmid2]
  nlinarith

/-! ### 3. Explicit Two-Sided Row-Sum Bounds -/

private lemma profile_one_eq_ratio {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 2 < b) (bt : ℝ)
    (hden : tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) + bt - b ≠ 0) :
    nearToeplitzRowSumProfile n b bt 1 =
      (tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) - 1) /
        ((b - 2) * (tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) + bt - b)) := by
  have hb2 : b - 2 ≠ 0 := by linarith
  have hS1 : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb hn) (tridiagGamma_pos hb le_rfl)
  set S1 : ℝ := tridiagGamma b n + tridiagGamma b 1
  set G : ℝ := tridiagGamma b (n + 1)
  set R : ℝ := G / S1 + bt - b
  have heq : G + (bt - b) * S1 = S1 * R := by
    simp only [R]
    field_simp [hS1.ne']
    ring
  have h1 : tridiagGammaReal b 1 + tridiagGammaReal b ((n : ℝ) + 1 - 1) = S1 := by
    have h1' : tridiagGammaReal b 1 = tridiagGamma b 1 := by
      simpa using tridiagGammaReal_natCast b 1
    rw [add_sub_cancel_right, h1', tridiagGammaReal_natCast]
    simp only [S1, add_comm]
  rw [nearToeplitzRowSumProfile_def, h1]
  change 1 / (b - 2) + (b - bt - 1) / (b - 2) * (S1 / (G + (bt - b) * S1)) =
    (G / S1 - 1) / ((b - 2) * R)
  rw [heq]
  field_simp [hb2, hS1.ne', hden]
  simp only [R]
  field_simp [hS1.ne']
  ring

private lemma profile_mid_eq_ratio {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 2 < b) (bt : ℝ)
    (hden : tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) + bt - b ≠ 0) :
    nearToeplitzRowSumProfile n b bt (((n : ℝ) + 1) / 2) =
      1 / (b - 2) +
        2 * (b - bt - 1) / (b - 2) *
          (tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) /
            (tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) + bt - b)) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) := by
  have hb2 : b - 2 ≠ 0 := by linarith
  have hS1 : 0 < tridiagGamma b n + tridiagGamma b 1 :=
    add_pos (tridiagGamma_pos hb hn) (tridiagGamma_pos hb le_rfl)
  have hG : 0 < tridiagGamma b (n + 1) := tridiagGamma_pos hb (by omega)
  set S1 : ℝ := tridiagGamma b n + tridiagGamma b 1
  set G : ℝ := tridiagGamma b (n + 1)
  set R : ℝ := G / S1 + bt - b
  have heq : G + (bt - b) * S1 = S1 * R := by
    simp only [R]
    field_simp [hS1.ne']
    ring
  have hmid : tridiagGammaReal b (((n : ℝ) + 1) / 2) +
      tridiagGammaReal b ((n : ℝ) + 1 - ((n : ℝ) + 1) / 2) =
      2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) := by
    have hsub : (n : ℝ) + 1 - ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 := by ring
    rw [hsub, two_mul]
  rw [nearToeplitzRowSumProfile_def, hmid]
  change 1 / (b - 2) + (b - bt - 1) / (b - 2) *
      (2 * tridiagGammaReal b (((n : ℝ) + 1) / 2) / (G + (bt - b) * S1)) =
    1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) * ((G / S1) / R) *
      (tridiagGammaReal b (((n : ℝ) + 1) / 2) / G)
  rw [heq]
  field_simp [hb2, hS1.ne', hG.ne', hden]

/-- Two-sided row-sum bounds when `3 ≤ n`, `2 < b`, and `b - 1 < bt`:
every row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` lies strictly between `1 / (bt - 1)` and
`1 / (b - 2) * (1 - 2 * (1 + bt - b) * (b - 1) / bt * (γ_{(n+1)/2} / γ_{n+1}))`. -/
theorem sum_nearToeplitzTridiag_inv_row_bounds_gt {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : b - 1 < bt) (i : Fin n) :
    1 / (bt - 1) < ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j <
        1 / (b - 2) *
          (1 - 2 * (1 + bt - b) * (b - 1) / bt *
            (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) := by
  have hTt : IsUnit (nearToeplitzTridiag n b bt) :=
    isUnit_nearToeplitzTridiag_of_one_le hn hb (by linarith)
  have hx : ((i.1 : ℝ) + 1) ∈ Set.Icc (1 : ℝ) n :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
  obtain ⟨hlow_p, _, hhigh_p⟩ := nearToeplitzRowSumProfile_bounds_gt hn hb hbt hx
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i]
  obtain ⟨hb1_lt, h2b_le, hQ_lt_r1, hr1_lt_b⟩ := tridiagGamma_succ_div_add_bounds hb hn
  set Q : ℝ := tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1)
  have hQ_gt : b - 1 < Q := hb1_lt.trans_le h2b_le
  have hQ_lt_b : Q < b := hQ_lt_r1.trans hr1_lt_b
  have hden_pos : 0 < Q + bt - b := by linarith
  have hbt1_pos : 0 < bt - 1 := by linarith
  have hbt_pos : 0 < bt := by linarith
  have hb2_pos : 0 < b - 2 := by linarith
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hlow_p
    rw [profile_one_eq_ratio (by omega) hb bt hden_pos.ne',
      div_lt_div_iff₀ hbt1_pos (mul_pos hb2_pos hden_pos)]
    have hid : (bt - 1) * (Q - 1) - 1 * ((b - 2) * (Q + bt - b)) =
        (1 + bt - b) * (Q - (b - 1)) := by ring
    have hpos : 0 < (1 + bt - b) * (Q - (b - 1)) := mul_pos (by linarith) (by linarith)
    linarith
  · refine lt_of_le_of_lt hhigh_p ?_
    rw [profile_mid_eq_ratio (by omega) hb bt hden_pos.ne']
    have hgm_pos : 0 < tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1) :=
      div_pos (tridiagGammaReal_pos hb (by positivity)) (tridiagGamma_pos hb (by omega))
    have hrat_lt : (b - 1) / bt < Q / (Q + bt - b) := by
      rw [div_lt_div_iff₀ hbt_pos hden_pos]
      have hid : bt * Q - (b - 1) * (Q + bt - b) =
          bt * (Q - (b - 1)) + (b - 1) * (b - Q) := by ring
      have hpos : 0 < bt * (Q - (b - 1)) + (b - 1) * (b - Q) :=
        add_pos (mul_pos hbt_pos (by linarith)) (mul_pos (by linarith) (by linarith))
      linarith
    have hcoef_pos : 0 < 2 * (1 + bt - b) / (b - 2) *
        (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) :=
      mul_pos (div_pos (by linarith) hb2_pos) hgm_pos
    have hmul_lt := mul_lt_mul_of_pos_left hrat_lt hcoef_pos
    have hrew1 : 1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) * (Q / (Q + bt - b)) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) =
        1 / (b - 2) - 2 * (1 + bt - b) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          (Q / (Q + bt - b)) := by ring
    have hrew2 : 1 / (b - 2) * (1 - 2 * (1 + bt - b) * (b - 1) / bt *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) =
        1 / (b - 2) - 2 * (1 + bt - b) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          ((b - 1) / bt) := by ring
    rw [hrew1, hrew2]
    linarith

/-- Sharp two-sided row-sum bounds when `3 ≤ n`, `2 < b`, and `2 / b < bt < b - 1`:
every row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` satisfies the strict lower bound and
the sharp non-strict upper bound `(b + 1) / (bt * b - 2)`. -/
theorem sum_nearToeplitzTridiag_inv_row_bounds_mid {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt1 : 2 / b < bt) (hbt2 : bt < b - 1) (i : Fin n) :
    1 / (b - 2) *
          (1 + 2 * (b - bt - 1) * (b - 1) / bt *
            (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) <
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤ (b + 1) / (bt * b - 2) := by
  obtain ⟨_, hcrit21, hcrit12, hcrit1_le, _⟩ := nearToeplitzCrit_bounds hn hb
  have hcrit1_lt : nearToeplitzCritOne n b < bt := hcrit1_le.trans_lt hbt1
  have hTt : IsUnit (nearToeplitzTridiag n b bt) :=
    isUnit_nearToeplitzTridiag_of_ne_crit_pos hn hb (by linarith) (by linarith)
  have hx : ((i.1 : ℝ) + 1) ∈ Set.Icc (1 : ℝ) n :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
  obtain ⟨hlow_p, hhigh_p, _⟩ := nearToeplitzRowSumProfile_bounds_mid hn hb hcrit1_lt hbt2 hx
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i]
  obtain ⟨hb1_lt, h2b_le, hQ_lt_r1, hr1_lt_b⟩ := tridiagGamma_succ_div_add_bounds hb hn
  set Q : ℝ := tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1)
  have hQ_gt : b - 1 < Q := hb1_lt.trans_le h2b_le
  have hQ_lt_b : Q < b := hQ_lt_r1.trans hr1_lt_b
  have hden_pos : 0 < Q + bt - b := by linarith
  have hb_pos : 0 < b := by linarith
  have hbt_pos : 0 < bt := lt_trans (div_pos (by norm_num) hb_pos) hbt1
  have hb2_pos : 0 < b - 2 := by linarith
  have hbtb_pos : 0 < bt * b - 2 := by
    have hmul : 2 < bt * b := (div_lt_iff₀ hb_pos).mp hbt1
    linarith
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hlow_p
    rw [profile_mid_eq_ratio (by omega) hb bt hden_pos.ne']
    have hgm_pos : 0 < tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1) :=
      div_pos (tridiagGammaReal_pos hb (by positivity)) (tridiagGamma_pos hb (by omega))
    have hrat_lt : (b - 1) / bt < Q / (Q + bt - b) := by
      rw [div_lt_div_iff₀ hbt_pos hden_pos]
      have hid : bt * Q - (b - 1) * (Q + bt - b) =
          bt * (Q - (b - 1)) + (b - 1) * (b - Q) := by ring
      have hpos : 0 < bt * (Q - (b - 1)) + (b - 1) * (b - Q) :=
        add_pos (mul_pos hbt_pos (by linarith)) (mul_pos (by linarith) (by linarith))
      linarith
    have hcoef_pos : 0 < 2 * (b - bt - 1) / (b - 2) *
        (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) :=
      mul_pos (div_pos (by linarith) hb2_pos) hgm_pos
    have hmul_lt := mul_lt_mul_of_pos_left hrat_lt hcoef_pos
    have hrew1 : 1 / (b - 2) * (1 + 2 * (b - bt - 1) * (b - 1) / bt *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) =
        1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          ((b - 1) / bt) := by ring
    have hrew2 : 1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) * (Q / (Q + bt - b)) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) =
        1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          (Q / (Q + bt - b)) := by ring
    rw [hrew1, hrew2]
    linarith
  · refine le_trans hhigh_p ?_
    rw [profile_one_eq_ratio (by omega) hb bt hden_pos.ne',
      div_le_div_iff₀ (mul_pos hb2_pos hden_pos) hbtb_pos]
    have hbQ : b ^ 2 - 2 ≤ b * Q := by
      have hm := mul_le_mul_of_nonneg_left h2b_le hb_pos.le
      have hl : b * (b - 2 / b) = b ^ 2 - 2 := by field_simp [hb_pos.ne']
      linarith
    have hid : (b + 1) * ((b - 2) * (Q + bt - b)) - (Q - 1) * (bt * b - 2) =
        (b - 1 - bt) * (b * Q - (b ^ 2 - 2)) := by ring
    have hnn : 0 ≤ (b - 1 - bt) * (b * Q - (b ^ 2 - 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Strict row-sum upper bound `< (b + 1) / (bt * b - 2)` when `4 ≤ n`, `2 < b`, and
`2 / b < bt < b - 1`. -/
theorem sum_nearToeplitzTridiag_inv_row_lt_of_four_le {n : ℕ} (hn : 4 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt1 : 2 / b < bt) (hbt2 : bt < b - 1) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j < (b + 1) / (bt * b - 2) := by
  obtain ⟨_, hcrit21, hcrit12, hcrit1_le, _⟩ := nearToeplitzCrit_bounds (by omega : 3 ≤ n) hb
  have hcrit1_lt : nearToeplitzCritOne n b < bt := hcrit1_le.trans_lt hbt1
  have hTt : IsUnit (nearToeplitzTridiag n b bt) :=
    isUnit_nearToeplitzTridiag_of_ne_crit_pos (by omega : 3 ≤ n) hb (by linarith) (by linarith)
  have hx : ((i.1 : ℝ) + 1) ∈ Set.Icc (1 : ℝ) n :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
  obtain ⟨_, hhigh_p, _⟩ :=
    nearToeplitzRowSumProfile_bounds_mid (by omega : 3 ≤ n) hb hcrit1_lt hbt2 hx
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i]
  refine lt_of_le_of_lt hhigh_p ?_
  have h2b_lt : b - 2 / b < tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) :=
    sub_two_div_lt_tridiagGamma_succ_div_add hb hn
  set Q : ℝ := tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1)
  have hden_pos : 0 < Q + bt - b := by linarith
  have hb_pos : 0 < b := by linarith
  have hb2_pos : 0 < b - 2 := by linarith
  have hbtb_pos : 0 < bt * b - 2 := by
    have hmul : 2 < bt * b := (div_lt_iff₀ hb_pos).mp hbt1
    linarith
  rw [profile_one_eq_ratio (by omega : 1 ≤ n) hb bt hden_pos.ne',
    div_lt_div_iff₀ (mul_pos hb2_pos hden_pos) hbtb_pos]
  have hbQ : b ^ 2 - 2 < b * Q := by
    have hm := mul_lt_mul_of_pos_left h2b_lt hb_pos
    have hl : b * (b - 2 / b) = b ^ 2 - 2 := by field_simp [hb_pos.ne']
    linarith
  have hid : (b + 1) * ((b - 2) * (Q + bt - b)) - (Q - 1) * (bt * b - 2) =
      (b - 1 - bt) * (b * Q - (b ^ 2 - 2)) := by ring
  have hpos : 0 < (b - 1 - bt) * (b * Q - (b ^ 2 - 2)) := mul_pos (by linarith) (by linarith)
  linarith

/-- Boundary equality witness at `n = 3`, `b = 3`, `bt = 1`, `i = 0` (`3 ≤ 3`, `2 < 3`, `1 ≤ 1`,
`2 / 3 < 1 < 3 - 1`): the first row sum equals `(3 + 1) / (1 * 3 - 2) = 4`, refuting strict `<`
at `n = 3`. -/
theorem sum_nearToeplitzTridiag_inv_row_three_three_one_eq :
    ∑ j : Fin 3, (nearToeplitzTridiag 3 3 1)⁻¹ 0 j = ((3 : ℝ) + 1) / (1 * 3 - 2) := by
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hTt : IsUnit (nearToeplitzTridiag 3 3 1) :=
    isUnit_nearToeplitzTridiag_of_one_le (le_refl 3) hb3 le_rfl
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb3 hTt 0]
  have hc0 : (((0 : Fin 3).1 : ℝ) + 1) = 1 := by norm_num
  rw [hc0]
  have hQ4 := tridiagGamma_four_div_add_eq hb3
  have hden : tridiagGamma 3 4 / (tridiagGamma 3 3 + tridiagGamma 3 1) + 1 - 3 ≠ 0 := by
    rw [hQ4]; norm_num
  rw [profile_one_eq_ratio (by omega : 1 ≤ 3) hb3 1 hden, hQ4]
  norm_num

/-- Two-sided row-sum bounds when `3 ≤ n`, `2 < b`, `bt < r₂`, and `T̃_n` is invertible:
every row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` lies strictly between
`(r₁ - 1) / ((b - 2) * (bt - r₂))` and
`1 / (b - 2) * (1 + 2 * (b - bt - 1) * (b - 1) / (bt - 1) * (γ_{(n+1)/2} / γ_{n+1}))`. -/
theorem sum_nearToeplitzTridiag_inv_row_bounds_lt_rootTwo {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt : bt < tridiagRootTwo b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    (tridiagRootOne b - 1) / ((b - 2) * (bt - tridiagRootTwo b)) <
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ∧
      ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j <
        1 / (b - 2) *
          (1 + 2 * (b - bt - 1) * (b - 1) / (bt - 1) *
            (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) := by
  obtain ⟨_, _, hr2_lt_crit1, _, _⟩ := nearToeplitzCrit_bounds hn hb
  have hbt_crit1 : bt < nearToeplitzCritOne n b := hbt.trans hr2_lt_crit1
  have hx : ((i.1 : ℝ) + 1) ∈ Set.Icc (1 : ℝ) n :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
  obtain ⟨hlow_p, _, hhigh_p⟩ :=
    nearToeplitzRowSumProfile_bounds_lt_critOne hn hb hbt_crit1 hx
  rw [← nearToeplitzRowSumProfile_nat_eq (by omega) hb hTt i]
  obtain ⟨hb1_lt, h2b_le, hQ_lt_r1, _⟩ := tridiagGamma_succ_div_add_bounds hb hn
  set Q : ℝ := tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1)
  have hQ_gt : b - 1 < Q := hb1_lt.trans_le h2b_le
  have hsum_roots := tridiagRootOne_add_tridiagRootTwo b
  have hr2_lt_one : tridiagRootTwo b < 1 := tridiagRootTwo_lt_one hb
  have hden_neg : Q + bt - b < 0 := by linarith
  have hbtr2_neg : bt - tridiagRootTwo b < 0 := by linarith
  have hbt1_neg : bt - 1 < 0 := by linarith
  have hb2_pos : 0 < b - 2 := by linarith
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hlow_p
    rw [profile_one_eq_ratio (by omega : 1 ≤ n) hb bt hden_neg.ne]
    have hd1_pos : 0 < (b - 2) * (tridiagRootTwo b - bt) := mul_pos hb2_pos (by linarith)
    have hd2_pos : 0 < (b - 2) * (b - bt - Q) := mul_pos hb2_pos (by linarith)
    have hneg1 : (tridiagRootOne b - 1) / ((b - 2) * (bt - tridiagRootTwo b)) =
        -((tridiagRootOne b - 1) / ((b - 2) * (tridiagRootTwo b - bt))) := by
      have heq : (b - 2) * (bt - tridiagRootTwo b) = -((b - 2) * (tridiagRootTwo b - bt)) := by ring
      rw [heq, div_neg]
    have hneg2 : (Q - 1) / ((b - 2) * (Q + bt - b)) = -((Q - 1) / ((b - 2) * (b - bt - Q))) := by
      have heq : (b - 2) * (Q + bt - b) = -((b - 2) * (b - bt - Q)) := by ring
      rw [heq, div_neg]
    rw [hneg1, hneg2, neg_lt_neg_iff, div_lt_div_iff₀ hd2_pos hd1_pos]
    have hid : (tridiagRootOne b - 1) * ((b - 2) * (b - bt - Q)) -
        (Q - 1) * ((b - 2) * (tridiagRootTwo b - bt)) =
        (b - 2) * ((tridiagRootOne b - Q) * (b - bt - 1) +
          (Q - 1) * (b - (tridiagRootOne b + tridiagRootTwo b))) := by ring
    rw [hsum_roots, sub_self, mul_zero, add_zero] at hid
    have hpos : 0 < (b - 2) * ((tridiagRootOne b - Q) * (b - bt - 1)) :=
      mul_pos hb2_pos (mul_pos (by linarith) (by linarith))
    linarith
  · refine lt_of_le_of_lt hhigh_p ?_
    rw [profile_mid_eq_ratio (by omega : 1 ≤ n) hb bt hden_neg.ne]
    have hgm_pos : 0 < tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1) :=
      div_pos (tridiagGammaReal_pos hb (by positivity)) (tridiagGamma_pos hb (by omega))
    have hrat_lt : Q / (Q + bt - b) < (b - 1) / (bt - 1) := by
      have h1 : Q / (Q + bt - b) = (-Q) / (b - bt - Q) := by
        have heq : Q + bt - b = -(b - bt - Q) := by ring
        rw [heq, div_neg, neg_div]
      have h2 : (b - 1) / (bt - 1) = (-(b - 1)) / (1 - bt) := by
        have heq : bt - 1 = -(1 - bt) := by ring
        rw [heq, div_neg, neg_div]
      rw [h1, h2, div_lt_div_iff₀ (by linarith) (by linarith)]
      have hid : -(b - 1) * (b - bt - Q) - -Q * (1 - bt) =
          (b - bt) * (Q - (b - 1)) := by ring
      have hpos : 0 < (b - bt) * (Q - (b - 1)) := mul_pos (by linarith) (by linarith)
      linarith
    have hcoef_pos : 0 < 2 * (b - bt - 1) / (b - 2) *
        (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) :=
      mul_pos (div_pos (by linarith) hb2_pos) hgm_pos
    have hmul_lt := mul_lt_mul_of_pos_left hrat_lt hcoef_pos
    have hrew1 : 1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) * (Q / (Q + bt - b)) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) =
        1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          (Q / (Q + bt - b)) := by ring
    have hrew2 : 1 / (b - 2) * (1 + 2 * (b - bt - 1) * (b - 1) / (bt - 1) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) =
        1 / (b - 2) + 2 * (b - bt - 1) / (b - 2) *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)) *
          ((b - 1) / (bt - 1)) := by ring
    rw [hrew1, hrew2]
    linarith

/-! ### 4. Induced `ℓ^∞` Operator-Norm Upper Bounds for `bt ≥ 1` -/

private lemma linfty_opNorm_le_of_rowSum_le {n : ℕ} (hn : 3 ≤ n) {b bt C : ℝ} (hb : 2 < b)
    (hbt : 1 ≤ bt) (hrow : ∀ i : Fin n, ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j ≤ C) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤ C := by
  have hpos_entry : ∀ i j : Fin n, 0 < (nearToeplitzTridiag n b bt)⁻¹ i j :=
    nearToeplitzTridiag_inv_apply_pos hn hb hbt
  have habs_row : ∀ i : Fin n,
      ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| =
        ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hpos_entry i j)
  have h0_pos : 0 < ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j :=
    Finset.sum_pos (fun j _ ↦ hpos_entry _ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hC : 0 ≤ C := le_trans h0_pos.le (hrow ⟨0, by omega⟩)
  rw [linfty_opNorm_le_iff_of_nonneg _ hC]
  intro i
  rw [habs_row i]
  exact hrow i

/-- Induced `ℓ^∞` operator-norm upper bound for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` when
`3 ≤ n`, `2 < b`, and `b - 1 < bt`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt : b - 1 < bt) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      1 / (b - 2) *
        (1 - 2 * (1 + bt - b) * (b - 1) / bt *
          (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1))) :=
  linfty_opNorm_le_of_rowSum_le hn hb (by linarith) fun i ↦
    (sum_nearToeplitzTridiag_inv_row_bounds_gt hn hb hbt i).2.le

/-- Induced `ℓ^∞` operator-norm upper bound `1 / (b - 2)` for
`(Matrix.nearToeplitzTridiag n b (b - 1))⁻¹` when `3 ≤ n` and `2 < b`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq {n : ℕ} (hn : 3 ≤ n) {b : ℝ}
    (hb : 2 < b) :
    ‖(nearToeplitzTridiag n b (b - 1))⁻¹‖ ≤ 1 / (b - 2) :=
  linfty_opNorm_le_of_rowSum_le hn hb (by linarith) fun i ↦
    (sum_nearToeplitzTridiag_inv_row_eq_const hn hb i).le

/-- Induced `ℓ^∞` operator-norm upper bound `(b + 1) / (bt * b - 2)` for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `2 < b`, and `1 ≤ bt < b - 1`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le_lt {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt1 : 1 ≤ bt) (hbt2 : bt < b - 1) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤ (b + 1) / (bt * b - 2) := by
  have h2b : 2 / b < bt := lt_of_lt_of_le ((div_lt_one (by linarith)).2 hb) hbt1
  exact linfty_opNorm_le_of_rowSum_le hn hb hbt1 fun i ↦
    (sum_nearToeplitzTridiag_inv_row_bounds_mid hn hb h2b hbt2 i).2

/-- Three-regime induced `ℓ^∞` operator-norm upper bound for
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` when `3 ≤ n`, `2 < b`, and `1 ≤ bt`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt : 1 ≤ bt) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      if b - 1 < bt then
        1 / (b - 2) *
          (1 - 2 * (1 + bt - b) * (b - 1) / bt *
            (tridiagGammaReal b (((n : ℝ) + 1) / 2) / tridiagGamma b (n + 1)))
      else if bt = b - 1 then
        1 / (b - 2)
      else
        (b + 1) / (bt * b - 2) := by
  split_ifs with hgt heq
  · exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt hn hb hgt
  · subst heq
    exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_eq hn hb
  · exact linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le_lt hn hb hbt
      (lt_of_le_of_ne (le_of_not_gt hgt) heq)

/-! ### 5. Induced `ℓ^∞` Norm Upper Bound for `bt < 1` and Boundary-Factored Row Sums -/

private lemma sum_fin_eq_Icc_one {n : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin n, f (j.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _; simp only [Finset.mem_Icc]; exact ⟨by omega, Nat.succ_le_of_lt j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma sum_Icc_split_le {f : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc 1 m, f k) + (∑ k ∈ Finset.Icc (m + 1) n, f k) =
      ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ p hmp ih =>
    rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ p + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), ← add_assoc, ih]

private lemma sum_Icc_rev_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (n + 1 - k) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro r hr; refine ⟨n + 1 - r, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hr ⊢ <;> omega

private lemma tridiagGamma_succ_sub_sub_one_pos {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 2 < b) :
    0 < tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1 := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  have hb2 : 0 < b - 2 := by linarith
  have hsum := sum_Icc_tridiagGamma habs n
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n, tridiagGamma b k :=
    Finset.sum_pos (fun k hk ↦ tridiagGamma_pos hb (Finset.mem_Icc.mp hk).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hmul : 0 < (b - 2) * ∑ k ∈ Finset.Icc 1 n, tridiagGamma b k := mul_pos hb2 hsum_pos
  rw [hsum] at hmul
  have hcancel : (b - 2) * (1 / (b - 2) *
      (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1)) =
      tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1 := by
    field_simp [hb2.ne']
  linarith

private noncomputable def thirdSplitTerm (n : ℕ) (b : ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  if k ≤ i.1 + 1 then
    tridiagGamma b (n + 1 - (i.1 + 1)) * tridiagGamma b (n - k) +
      tridiagGamma b (i.1 + 1) * tridiagGamma b (k - 1)
  else
    tridiagGamma b (n + 1 - k) * tridiagGamma b (n - (i.1 + 1)) +
      tridiagGamma b k * tridiagGamma b (i.1 + 1 - 1)

private lemma abs_nearToeplitzTridiag_inv_apply_le {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i j : Fin n) :
    |(nearToeplitzTridiag n b bt)⁻¹ i j| ≤
      (toeplitzTridiag n b)⁻¹ i j +
        |nearToeplitzNormK n b bt| *
          (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)) +
        |nearToeplitzNormK n b bt * (bt - b)| * thirdSplitTerm n b i (j.1 + 1) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  have hg1_pos : 0 < tridiagGamma b 1 := tridiagGamma_pos hb le_rfl
  have hgn1_pos : 0 < tridiagGamma b (n + 1) := tridiagGamma_pos hb (by omega)
  set K : ℝ := nearToeplitzNormK n b bt
  set β : ℝ := bt - b
  have ht_nn : 0 ≤ (toeplitzTridiag n b)⁻¹ i j := by
    rw [toeplitzTridiag_inv_apply habs i j]
    have hden : 0 < √(b ^ 2 - 4) * tridiagGamma b (n + 1) := by
      rw [← tridiagGamma_one]
      exact mul_pos hg1_pos hgn1_pos
    split_ifs <;>
      exact div_nonneg (mul_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _)) hden.le
  have hmid_nn : 0 ≤ tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
      tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1) :=
    add_nonneg (mul_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _))
      (mul_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _))
  have hthird_nn : 0 ≤ thirdSplitTerm n b i (j.1 + 1) := by
    simp only [thirdSplitTerm]
    split_ifs <;>
      exact add_nonneg (mul_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _))
        (mul_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _))
  have hrew : (nearToeplitzTridiag n b bt)⁻¹ i j =
      (toeplitzTridiag n b)⁻¹ i j -
        K * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
          tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)) -
        (K * β) * thirdSplitTerm n b i (j.1 + 1) := by
    by_cases hji : j ≤ i
    · have hk_le : j.1 + 1 ≤ i.1 + 1 := Nat.add_le_add_right hji 1
      rw [nearToeplitzTridiag_inv_apply_eq_sub_sum hn habs hTt hji,
        toeplitzTridiag_inv_apply_of_le habs hji, ← tridiagGamma_one]
      simp only [thirdSplitTerm, ite_eq_left hk_le, K, β]
      have hs1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
      have hs2 : n - (j.1 + 1) = n - 1 - j.1 := by omega
      rw [hs1, hs2, Nat.add_sub_cancel]
      ring
    · have hij : i ≤ j := (lt_of_not_ge hji).le
      have hk_not : ¬(j.1 + 1 ≤ i.1 + 1) := fun h ↦ hji (Nat.le_of_lt_succ h)
      rw [IsSymm.inv_apply (isSymm_nearToeplitzTridiag n b bt) i j,
        IsSymm.inv_apply (isSymm_toeplitzTridiag n b) i j,
        nearToeplitzTridiag_inv_apply_eq_sub_sum hn habs hTt hij,
        toeplitzTridiag_inv_apply_of_le habs hij, ← tridiagGamma_one]
      simp only [thirdSplitTerm, ite_eq_right hk_not, K, β]
      have hs1 : n + 1 - (j.1 + 1) = n - j.1 := by omega
      have hs2 : n - (i.1 + 1) = n - 1 - i.1 := by omega
      rw [hs1, hs2, Nat.add_sub_cancel]
      ring
  rw [hrew]
  calc
    |(toeplitzTridiag n b)⁻¹ i j -
        K * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
          tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)) -
        (K * β) * thirdSplitTerm n b i (j.1 + 1)| ≤
        |(toeplitzTridiag n b)⁻¹ i j -
          K * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1))| +
          |(K * β) * thirdSplitTerm n b i (j.1 + 1)| := abs_sub _ _
    _ ≤ |(toeplitzTridiag n b)⁻¹ i j| +
          |K * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1))| +
          |(K * β) * thirdSplitTerm n b i (j.1 + 1)| := by
        linarith [abs_sub ((toeplitzTridiag n b)⁻¹ i j)
          (K * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)))]
    _ = (toeplitzTridiag n b)⁻¹ i j +
          |K| * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)) +
          |K * β| * thirdSplitTerm n b i (j.1 + 1) := by
        rw [abs_of_nonneg ht_nn, abs_mul, abs_of_nonneg hmid_nn, abs_mul,
          abs_of_nonneg hthird_nn]

private lemma sum_abs_nearToeplitzTridiag_inv_row_le {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| ≤
      (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
          ((b - 2) * tridiagGamma b (n + 1)) +
        |nearToeplitzNormK n b bt| / (b - 2) *
          (tridiagGamma b n + tridiagGamma b 1) *
          (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) +
        |nearToeplitzNormK n b bt * (bt - b)| / (b - 2) *
          tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  have hb2_pos : 0 < b - 2 := by linarith
  have hgn1_pos : 0 < tridiagGamma b (n + 1) := tridiagGamma_pos hb (by omega)
  set K : ℝ := nearToeplitzNormK n b bt
  set β : ℝ := bt - b
  have hsum_le : ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| ≤
      (∑ j : Fin n, (toeplitzTridiag n b)⁻¹ i j) +
        |K| * (∑ j : Fin n, (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
          tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1))) +
        |K * β| * (∑ j : Fin n, thirdSplitTerm n b i (j.1 + 1)) := by
    calc
      ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| ≤
        ∑ j : Fin n, ((toeplitzTridiag n b)⁻¹ i j +
          |K| * (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1)) +
          |K * β| * thirdSplitTerm n b i (j.1 + 1)) :=
        Finset.sum_le_sum fun j _ ↦ abs_nearToeplitzTridiag_inv_apply_le hn hb hTt i j
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbnd1 : ∑ j : Fin n, (toeplitzTridiag n b)⁻¹ i j ≤
      (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
        ((b - 2) * tridiagGamma b (n + 1)) := by
    rw [sum_toeplitzTridiag_inv_row habs i]
    have hmid := two_mul_tridiagGammaReal_half_le_nat_add hb (n := n) (i := i.1 + 1) (by omega)
    have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
    rw [hsub] at hmid
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hb2_pos hgn1_pos).le
  have hbnd2 : |K| * (∑ j : Fin n, (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
        tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1))) ≤
      |K| / (b - 2) * (tridiagGamma b n + tridiagGamma b 1) *
        (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) := by
    have hsum_mid : (∑ j : Fin n, (tridiagGamma b (n - i.1) * tridiagGamma b (n - j.1) +
          tridiagGamma b (i.1 + 1) * tridiagGamma b (j.1 + 1))) =
        1 / (b - 2) * (tridiagGamma b (i.1 + 1) + tridiagGamma b (n - i.1)) *
          (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs_rev : (∑ j : Fin n, tridiagGamma b (n - j.1)) =
          ∑ k ∈ Finset.Icc 1 n, tridiagGamma b k := by
        have h1 : (∑ j : Fin n, tridiagGamma b (n - j.1)) =
            ∑ j : Fin n, (fun k ↦ tridiagGamma b (n + 1 - k)) (j.1 + 1) :=
          Finset.sum_congr rfl fun j _ ↦ congrArg (tridiagGamma b) (by omega)
        rw [h1, sum_fin_eq_Icc_one (fun k ↦ tridiagGamma b (n + 1 - k)),
          sum_Icc_rev_one (tridiagGamma b) n]
      rw [hs_rev, sum_fin_eq_Icc_one (tridiagGamma b), sum_Icc_tridiagGamma habs n]
      ring
    rw [hsum_mid]
    have hend := tridiagGamma_add_rev_le_endpoints hb (n := n) (by omega : 1 ≤ i.1 + 1)
      (Nat.succ_le_of_lt i.isLt)
    have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
    rw [hsub, add_comm (tridiagGamma b 1)] at hend
    have hpos_diff := tridiagGamma_succ_sub_sub_one_pos (by omega : 1 ≤ n) hb
    have hfac_nn : 0 ≤ |K| / (b - 2) *
        (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) :=
      mul_nonneg (div_nonneg (abs_nonneg K) hb2_pos.le) hpos_diff.le
    have hm := mul_le_mul_of_nonneg_left hend hfac_nn
    have hrl : |K| * (1 / (b - 2) * (tridiagGamma b (i.1 + 1) + tridiagGamma b (n - i.1)) *
        (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1)) =
        (|K| / (b - 2) * (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1)) *
          (tridiagGamma b (i.1 + 1) + tridiagGamma b (n - i.1)) := by ring
    have hrr : |K| / (b - 2) * (tridiagGamma b n + tridiagGamma b 1) *
        (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) =
        (|K| / (b - 2) * (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1)) *
          (tridiagGamma b n + tridiagGamma b 1) := by ring
    linarith
  have hbnd3 : |K * β| * (∑ j : Fin n, thirdSplitTerm n b i (j.1 + 1)) ≤
      |K * β| / (b - 2) * tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
    rw [sum_fin_eq_Icc_one, ← sum_Icc_split_le (Nat.succ_le_of_lt i.isLt)]
    have hs_left : ∑ k ∈ Finset.Icc 1 (i.1 + 1), thirdSplitTerm n b i k =
        ∑ k ∈ Finset.Icc 1 (i.1 + 1),
          (tridiagGamma b (n + 1 - (i.1 + 1)) * tridiagGamma b (n - k) +
            tridiagGamma b (i.1 + 1) * tridiagGamma b (k - 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      simp only [thirdSplitTerm, ite_eq_left hk.2]
    have hs_right : ∑ k ∈ Finset.Icc (i.1 + 1 + 1) n, thirdSplitTerm n b i k =
        ∑ k ∈ Finset.Icc (i.1 + 1 + 1) n,
          (tridiagGamma b (n + 1 - k) * tridiagGamma b (n - (i.1 + 1)) +
            tridiagGamma b k * tridiagGamma b (i.1 + 1 - 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hnot : ¬(k ≤ i.1 + 1) := by omega
      simp only [thirdSplitTerm, ite_eq_right hnot]
    rw [hs_left, hs_right]
    have hsplit := sub_two_mul_sum_tridiagGamma_split habs (n := n) (i := i.1 + 1)
      (by omega) (Nat.succ_le_of_lt i.isLt)
    have hsub_nn : 0 ≤ tridiagGamma b (n - 1) *
        (tridiagGamma b (n + 1 - (i.1 + 1)) + tridiagGamma b (i.1 + 1)) :=
      mul_nonneg (tridiagGamma_nonneg hb _)
        (add_nonneg (tridiagGamma_nonneg hb _) (tridiagGamma_nonneg hb _))
    have hsh := tridiagGamma_sub_add_sub_one_le hb (n := n) (i := i.1 + 1)
      (by omega) (Nat.succ_le_of_lt i.isLt)
    have hsum_ub : (∑ k ∈ Finset.Icc 1 (i.1 + 1),
            (tridiagGamma b (n + 1 - (i.1 + 1)) * tridiagGamma b (n - k) +
              tridiagGamma b (i.1 + 1) * tridiagGamma b (k - 1))) +
          (∑ k ∈ Finset.Icc (i.1 + 1 + 1) n,
            (tridiagGamma b (n + 1 - k) * tridiagGamma b (n - (i.1 + 1)) +
              tridiagGamma b k * tridiagGamma b (i.1 + 1 - 1))) ≤
        tridiagGamma b (n - 1) * tridiagGamma b (n + 1) / (b - 2) := by
      rw [le_div_iff₀ hb2_pos, mul_comm _ (b - 2), hsplit]
      have hm := mul_le_mul_of_nonneg_left hsh hgn1_pos.le
      linarith
    have hm2 := mul_le_mul_of_nonneg_left hsum_ub (abs_nonneg (K * β))
    have hrew : |K * β| * (tridiagGamma b (n - 1) * tridiagGamma b (n + 1) / (b - 2)) =
        |K * β| / (b - 2) * tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by ring
    linarith
  linarith

/-- General triangle-inequality upper bound on the induced `ℓ^∞` operator norm of
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` valid for any `2 ≤ n`, `2 < b`, and invertible
`nearToeplitzTridiag n b bt`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_general {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
          ((b - 2) * tridiagGamma b (n + 1)) +
        |nearToeplitzNormK n b bt| / (b - 2) *
          (tridiagGamma b n + tridiagGamma b 1) *
          (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) +
        |nearToeplitzNormK n b bt * (bt - b)| / (b - 2) *
          tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
  have h0_nn : 0 ≤ ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ ⟨0, by omega⟩ j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hU_nn := le_trans h0_nn (sum_abs_nearToeplitzTridiag_inv_row_le hn hb hTt ⟨0, by omega⟩)
  rw [linfty_opNorm_le_iff_of_nonneg _ hU_nn]
  exact sum_abs_nearToeplitzTridiag_inv_row_le hn hb hTt

/-- Induced `ℓ^∞` operator-norm upper bound for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` when
`3 ≤ n`, `2 < b`, `bt < 1`, and `nearToeplitzTridiag n b bt` is invertible. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : 2 < b) (hbt : bt < 1) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ ≤
      (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
          ((b - 2) * tridiagGamma b (n + 1)) +
        |nearToeplitzNormK n b bt| / (b - 2) *
          (tridiagGamma b n + tridiagGamma b 1) *
          (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) +
        |nearToeplitzNormK n b bt * (bt - b)| / (b - 2) *
          tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  have hb2_pos : 0 < b - 2 := by linarith
  have hbeta_neg : bt - b < 0 := by linarith
  have hD_ne := nearToeplitz_denom_sq_sub_sq_ne_zero (by omega : 2 ≤ n) habs hTt
  have hK_ne : nearToeplitzNormK n b bt ≠ 0 := by
    rw [nearToeplitzNormK_def]
    exact div_ne_zero hbeta_neg.ne hD_ne
  have ht1_nn : 0 ≤ (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
      ((b - 2) * tridiagGamma b (n + 1)) := by
    have hmid := two_mul_tridiagGammaReal_half_le_nat_add hb (n := n) (i := 0) (Nat.zero_le _)
    rw [tridiagGamma_zero, zero_add, Nat.sub_zero] at hmid
    exact div_nonneg (by linarith) (mul_pos hb2_pos (tridiagGamma_pos hb (by omega))).le
  have ht2_pos : 0 < |nearToeplitzNormK n b bt| / (b - 2) *
      (tridiagGamma b n + tridiagGamma b 1) *
      (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) :=
    mul_pos
      (mul_pos (div_pos (abs_pos.mpr hK_ne) hb2_pos)
        (add_pos (tridiagGamma_pos hb (by omega)) (tridiagGamma_pos hb le_rfl)))
      (tridiagGamma_succ_sub_sub_one_pos (by omega) hb)
  have ht3_pos : 0 < |nearToeplitzNormK n b bt * (bt - b)| / (b - 2) *
      tridiagGamma b (n - 1) * tridiagGamma b (n + 1) :=
    mul_pos
      (mul_pos (div_pos (abs_pos.mpr (mul_ne_zero hK_ne hbeta_neg.ne)) hb2_pos)
        (tridiagGamma_pos hb (by omega : 1 ≤ n - 1)))
      (tridiagGamma_pos hb (by omega))
  have hU_pos : 0 < (tridiagGamma b (n + 1) - 2 * tridiagGammaReal b (((n : ℝ) + 1) / 2)) /
        ((b - 2) * tridiagGamma b (n + 1)) +
      |nearToeplitzNormK n b bt| / (b - 2) *
        (tridiagGamma b n + tridiagGamma b 1) *
        (tridiagGamma b (n + 1) - tridiagGamma b n - tridiagGamma b 1) +
      |nearToeplitzNormK n b bt * (bt - b)| / (b - 2) *
        tridiagGamma b (n - 1) * tridiagGamma b (n + 1) := by linarith
  rw [linfty_opNorm_le_iff_of_nonneg _ hU_pos.le]
  exact sum_abs_nearToeplitzTridiag_inv_row_le (by omega) hb hTt

/-- Boundary-factored decomposition of the `i`-th absolute row sum of
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `2 ≤ n`, `2 < b`, and invertible
`nearToeplitzTridiag n b bt`. -/
theorem sum_abs_nearToeplitzTridiag_inv_row_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| =
      |(nearToeplitzTridiag n b bt)⁻¹ i ⟨0, by omega⟩| / tridiagGamma b 1 *
          (∑ j ∈ Finset.Icc 1 (i.1 + 1),
            |tridiagGamma b j + (bt - b) * tridiagGamma b (j - 1)|) +
        |(nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ i| / tridiagGamma b 1 *
          (∑ j ∈ Finset.Icc (i.1 + 2) n,
            |tridiagGamma b (n + 1 - j) + (bt - b) * tridiagGamma b (n - j)|) := by
  have hg1_pos : 0 < tridiagGamma b 1 := tridiagGamma_pos hb le_rfl
  have hi0_eq : (nearToeplitzTridiag n b bt)⁻¹ i ⟨0, by omega⟩ =
      nearToeplitzCompactConst n b bt *
        (tridiagGamma b (n - i.1) + (bt - b) * tridiagGamma b (n - 1 - i.1)) *
        tridiagGamma b 1 := by
    rw [nearToeplitzTridiag_inv_apply_compact hn hb hTt (Nat.zero_le i.1)]
    dsimp only
    rw [zero_add, tridiagGamma_zero, mul_zero, add_zero]
  have hni_eq : (nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ i =
      nearToeplitzCompactConst n b bt * tridiagGamma b 1 *
        (tridiagGamma b (i.1 + 1) + (bt - b) * tridiagGamma b i.1) := by
    have hle : i ≤ (⟨n - 1, by omega⟩ : Fin n) := Nat.le_sub_one_of_lt i.isLt
    rw [nearToeplitzTridiag_inv_apply_compact hn hb hTt hle]
    dsimp only
    have hs1 : n - (n - 1) = 1 := by omega
    have hs2 : n - 1 - (n - 1) = 0 := by omega
    rw [hs1, hs2, tridiagGamma_zero, mul_zero, add_zero]
  let rowTerm : ℕ → ℝ := fun k ↦
    if k ≤ i.1 + 1 then
      |(nearToeplitzTridiag n b bt)⁻¹ i ⟨0, by omega⟩| / tridiagGamma b 1 *
        |tridiagGamma b k + (bt - b) * tridiagGamma b (k - 1)|
    else
      |(nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ i| / tridiagGamma b 1 *
        |tridiagGamma b (n + 1 - k) + (bt - b) * tridiagGamma b (n - k)|
  have hterm : ∀ j : Fin n, |(nearToeplitzTridiag n b bt)⁻¹ i j| = rowTerm (j.1 + 1) := by
    intro j
    simp only [rowTerm]
    by_cases hji : j ≤ i
    · have hk : j.1 + 1 ≤ i.1 + 1 := Nat.add_le_add_right hji 1
      rw [ite_eq_left hk, nearToeplitzTridiag_inv_apply_compact hn hb hTt hji, hi0_eq,
        Nat.add_sub_cancel]
      simp only [abs_mul, abs_of_pos hg1_pos, mul_div_cancel_right₀ _ hg1_pos.ne']
    · have hij : i ≤ j := (lt_of_not_ge hji).le
      have hk : ¬(j.1 + 1 ≤ i.1 + 1) := fun h ↦ hji (Nat.le_of_lt_succ h)
      have hs1 : n + 1 - (j.1 + 1) = n - j.1 := by omega
      have hs2 : n - (j.1 + 1) = n - 1 - j.1 := by omega
      rw [ite_eq_right hk, IsSymm.inv_apply (isSymm_nearToeplitzTridiag n b bt) i j,
        nearToeplitzTridiag_inv_apply_compact hn hb hTt hij, hni_eq, hs1, hs2]
      have hcomm : nearToeplitzCompactConst n b bt *
            (tridiagGamma b (n - j.1) + (bt - b) * tridiagGamma b (n - 1 - j.1)) *
            (tridiagGamma b (i.1 + 1) + (bt - b) * tridiagGamma b i.1) =
          (nearToeplitzCompactConst n b bt * tridiagGamma b 1 *
              (tridiagGamma b (i.1 + 1) + (bt - b) * tridiagGamma b i.1)) / tridiagGamma b 1 *
            (tridiagGamma b (n - j.1) + (bt - b) * tridiagGamma b (n - 1 - j.1)) := by
        field_simp [hg1_pos.ne']
      rw [hcomm, abs_mul, abs_div, abs_of_pos hg1_pos]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_fin_eq_Icc_one rowTerm,
    ← sum_Icc_split_le (Nat.succ_le_of_lt i.isLt)]
  have hs1 : ∑ k ∈ Finset.Icc 1 (i.1 + 1), rowTerm k =
      |(nearToeplitzTridiag n b bt)⁻¹ i ⟨0, by omega⟩| / tridiagGamma b 1 *
        ∑ k ∈ Finset.Icc 1 (i.1 + 1),
          |tridiagGamma b k + (bt - b) * tridiagGamma b (k - 1)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    simp only [rowTerm, ite_eq_left hk.2]
  have hs2 : ∑ k ∈ Finset.Icc (i.1 + 1 + 1) n, rowTerm k =
      |(nearToeplitzTridiag n b bt)⁻¹ ⟨n - 1, by omega⟩ i| / tridiagGamma b 1 *
        ∑ k ∈ Finset.Icc (i.1 + 2) n,
          |tridiagGamma b (n + 1 - k) + (bt - b) * tridiagGamma b (n - k)| := by
    change ∑ k ∈ Finset.Icc (i.1 + 2) n, rowTerm k = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hnot : ¬(k ≤ i.1 + 1) := by omega
    simp only [rowTerm, ite_eq_right hnot]
  rw [hs1, hs2]

end Papers.arxiv_2406_01035
