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
# Trace Formulas for Near-Toeplitz Tridiagonal Matrix Inverses

Closed-form trace formulas for the inverses of strictly diagonally dominant symmetric tridiagonal
Toeplitz matrices `T_n = tridiag(-1, b, -1)` (`|b| > 2`) and their corner-perturbed near-Toeplitz
counterparts `T̃_n` across both regimes `b > 2` and `b < -2`.

## Main declarations

* **Trace coefficients and diagonal decomposition**: `Matrix.nearToeplitzTraceKOne`,
  `Matrix.nearToeplitzTraceKTwo`, `Matrix.nearToeplitzTraceKOne_neg`,
  `Matrix.nearToeplitzTraceKTwo_neg`, `Matrix.nearToeplitzTraceKOne_eq_one_add`,
  `Matrix.nearToeplitzTraceKTwo_div_eq`, `Matrix.nearToeplitzTridiag_inv_diag_eq`,
  `Matrix.trace_nearToeplitzTridiag_inv_eq_kOne_sub_kTwo`.
* **Toeplitz inverse trace**: `Matrix.trace_toeplitzTridiag_inv_of_abs`,
  `Matrix.trace_toeplitzTridiag_inv_pos`.
* **Near-Toeplitz inverse trace (`b > 2`, `|b| > 2`, and `b < -2`)**:
  `Matrix.trace_nearToeplitzTridiag_inv_of_abs`,
  `Matrix.trace_nearToeplitzTridiag_inv_pos`,
  `Matrix.trace_nearToeplitzTridiag_inv_neg_repaired`,
  `Matrix.trace_nearToeplitzTridiag_inv_neg_eq_pos_gamma`,
  `Matrix.trace_nearToeplitzTridiag_inv_neg_of_odd`.
* **Even-`n` complex half-power analysis for `b < -2`**:
  `Matrix.complex_half_power_diff_im_ne_zero_of_even`,
  `Matrix.trace_nearToeplitzTridiag_four_neg_three`,
  `Matrix.trace_nearToeplitzTridiag_four_neg_three_cpow_ne`.

## Source correspondence

* `arXiv:2406.01035v1`:
  - Section 3.1, diagonal and trace decomposition: `Matrix.nearToeplitzTraceKOne`,
    `Matrix.nearToeplitzTraceKTwo`, `Matrix.nearToeplitzTridiag_inv_diag_eq`,
    `Matrix.trace_nearToeplitzTridiag_inv_eq_kOne_sub_kTwo`
  - Section 3.1, Lemma `\label{lem:traceTn}`: `Matrix.trace_toeplitzTridiag_inv_of_abs`,
    `Matrix.trace_toeplitzTridiag_inv_pos`
  - Section 3.1, Trace theorem for `b > 2`: `Matrix.trace_nearToeplitzTridiag_inv_pos`
  - Section 4 (`\label{sec:b<-2}`), Trace theorem for `b < -2`:
    `Matrix.nearToeplitzTraceKOne_neg`, `Matrix.nearToeplitzTraceKTwo_neg`,
    `Matrix.trace_nearToeplitzTridiag_inv_neg_of_odd`,
    `Matrix.trace_nearToeplitzTridiag_inv_neg_repaired`,
    `Matrix.trace_nearToeplitzTridiag_inv_neg_eq_pos_gamma`,
    `Matrix.complex_half_power_diff_im_ne_zero_of_even`,
    `Matrix.trace_nearToeplitzTridiag_four_neg_three`,
    `Matrix.trace_nearToeplitzTridiag_four_neg_three_cpow_ne`
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

open Matrix
open scoped Matrix

/-! ### 1. Trace Coefficients `K₁`, `K₂` and Diagonal / Trace Decomposition -/

/-- First rational trace coefficient
`K₁ = ((γ_{n+1} + (bt - b) γ_n)^2 + (bt - b)^2 (b^2 - 4)) /
((γ_{n+1} + (bt - b) γ_n)^2 - (bt - b)^2 (b^2 - 4))` in the closed-form trace of
`(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
noncomputable def nearToeplitzTraceKOne (n : ℕ) (b bt : ℝ) : ℝ :=
  ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 +
      (bt - b) ^ 2 * (b ^ 2 - 4)) /
    ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      (bt - b) ^ 2 * (b ^ 2 - 4))

/-- Definitional equation for `Matrix.nearToeplitzTraceKOne`. -/
theorem nearToeplitzTraceKOne_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzTraceKOne n b bt =
      ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 +
          (bt - b) ^ 2 * (b ^ 2 - 4)) /
        ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          (bt - b) ^ 2 * (b ^ 2 - 4)) := rfl

/-- Second rational trace coefficient
`K₂ = (bt - b) (γ_{n+1} + (bt - b) γ_n) / ((γ_{n+1} + (bt - b) γ_n)^2 - (bt - b)^2 (b^2 - 4))`
in the closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
noncomputable def nearToeplitzTraceKTwo (n : ℕ) (b bt : ℝ) : ℝ :=
  (bt - b) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) /
    ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      (bt - b) ^ 2 * (b ^ 2 - 4))

/-- Definitional equation for `Matrix.nearToeplitzTraceKTwo`. -/
theorem nearToeplitzTraceKTwo_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzTraceKTwo n b bt =
      (bt - b) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) /
        ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          (bt - b) ^ 2 * (b ^ 2 - 4)) := rfl

private lemma gamma_lin_comb_neg (n : ℕ) (b bt : ℝ) :
    tridiagGamma (-b) (n + 1) + (-bt - -b) * tridiagGamma (-b) n =
      (-1 : ℝ) ^ (n + 2) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) := by
  rw [tridiagGamma_neg b (n + 1), tridiagGamma_neg b n]
  have hp : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ (n + 2) := rfl
  have hp' : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
  rw [hp, hp']
  ring

private lemma gamma_lin_comb_neg_sq (n : ℕ) (b bt : ℝ) :
    (tridiagGamma (-b) (n + 1) + (-bt - -b) * tridiagGamma (-b) n) ^ 2 =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 := by
  rw [gamma_lin_comb_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

/-- Invariance of `Matrix.nearToeplitzTraceKOne` under `(b, bt) ↦ (-b, -bt)`. -/
theorem nearToeplitzTraceKOne_neg (n : ℕ) (b bt : ℝ) :
    nearToeplitzTraceKOne n (-b) (-bt) = nearToeplitzTraceKOne n b bt := by
  rw [nearToeplitzTraceKOne_def, nearToeplitzTraceKOne_def, gamma_lin_comb_neg_sq]
  ring

/-- Parity relation `K₂(-b, -bt) = (-1)^(n + 3) K₂(b, bt)` under `(b, bt) ↦ (-b, -bt)`. -/
theorem nearToeplitzTraceKTwo_neg (n : ℕ) (b bt : ℝ) :
    nearToeplitzTraceKTwo n (-b) (-bt) = (-1 : ℝ) ^ (n + 3) * nearToeplitzTraceKTwo n b bt := by
  rw [nearToeplitzTraceKTwo_def, nearToeplitzTraceKTwo_def, gamma_lin_comb_neg_sq,
    gamma_lin_comb_neg]
  have hp : (-1 : ℝ) ^ (n + 3) = -((-1 : ℝ) ^ (n + 2)) := by
    change (-1 : ℝ) ^ ((n + 2) + 1) = _
    rw [pow_succ]
    ring
  rw [hp]
  ring

private lemma sq_sub_four_nonneg_of_abs {b : ℝ} (hb : 2 ≤ |b|) : 0 ≤ b ^ 2 - 4 := by
  have hsq : 4 ≤ |b| ^ 2 := by nlinarith [abs_nonneg b]
  rw [sq_abs] at hsq
  linarith

private lemma sq_sub_four_pos_of_abs {b : ℝ} (hb : 2 < |b|) : 0 < b ^ 2 - 4 := by
  have hsq : 4 < |b| ^ 2 := by nlinarith [abs_nonneg b]
  rw [sq_abs] at hsq
  linarith

private lemma tridiagGamma_one_sq {b : ℝ} (hb : 2 ≤ |b|) :
    tridiagGamma b 1 ^ 2 = b ^ 2 - 4 := by
  rw [tridiagGamma_one, Real.sq_sqrt (sq_sub_four_nonneg_of_abs hb)]

private lemma trace_denom_eq_gamma_sq {n : ℕ} {b bt : ℝ} (hb : 2 ≤ |b|) :
    (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        (bt - b) ^ 2 * (b ^ 2 - 4) =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        ((bt - b) * tridiagGamma b 1) ^ 2 := by
  rw [mul_pow, tridiagGamma_one_sq hb]

/-- Representation of `Matrix.nearToeplitzTraceKOne` as
`1 + 2 (bt - b)^2 (b^2 - 4) / (Δ γ_{n+1}^2)` when `2 ≤ n`, `2 < |b|`, and `T̃_n` is invertible. -/
theorem nearToeplitzTraceKOne_eq_one_add {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    nearToeplitzTraceKOne n b bt =
      1 + 2 * (bt - b) ^ 2 * (b ^ 2 - 4) /
        (nearToeplitzDelta n b bt * tridiagGamma b (n + 1) ^ 2) := by
  have hgn1 : tridiagGamma b (n + 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (tridiagGamma_ne_zero hb (by omega))
  have hD_ne : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      (bt - b) ^ 2 * (b ^ 2 - 4) ≠ 0 := by
    rw [trace_denom_eq_gamma_sq hb.le]
    exact nearToeplitz_denom_sq_sub_sq_ne_zero hn hb hTt
  have hD_eq : nearToeplitzDelta n b bt * tridiagGamma b (n + 1) ^ 2 =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        (bt - b) ^ 2 * (b ^ 2 - 4) := by
    rw [nearToeplitzDelta_eq_gamma_div hn hb bt, div_mul_cancel₀ _ hgn1,
      ← trace_denom_eq_gamma_sq hb.le]
  rw [nearToeplitzTraceKOne_def, hD_eq]
  field_simp [hD_ne]
  ring

/-- Representation of `Matrix.nearToeplitzTraceKTwo n b bt / γ_{n+1}` as
`(bt - b) (γ_{n+1} + (bt - b) γ_n) / (Δ γ_{n+1}^3)` when `2 ≤ n` and `2 < |b|`. -/
theorem nearToeplitzTraceKTwo_div_eq {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|) (bt : ℝ) :
    nearToeplitzTraceKTwo n b bt / tridiagGamma b (n + 1) =
      (bt - b) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) /
        (nearToeplitzDelta n b bt * tridiagGamma b (n + 1) ^ 3) := by
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  have hD_eq : nearToeplitzDelta n b bt * tridiagGamma b (n + 1) ^ 3 =
      ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        (bt - b) ^ 2 * (b ^ 2 - 4)) * tridiagGamma b (n + 1) := by
    rw [nearToeplitzDelta_eq_gamma_div hn hb bt, ← trace_denom_eq_gamma_sq hb.le]
    field_simp [hgn1]
  rw [nearToeplitzTraceKTwo_def, hD_eq, div_div]

/-- Diagonal `(i, i)`-entry decomposition of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms of
`(Matrix.toeplitzTridiag n b)⁻¹ i i`, `Matrix.nearToeplitzTraceKOne`, and
`Matrix.nearToeplitzTraceKTwo` (`2 ≤ n`, `2 < |b|`). -/
theorem nearToeplitzTridiag_inv_diag_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    (nearToeplitzTridiag n b bt)⁻¹ i i =
      nearToeplitzTraceKOne n b bt * (toeplitzTridiag n b)⁻¹ i i -
        nearToeplitzTraceKTwo n b bt / tridiagGamma b (n + 1) *
          (tridiagGamma b (i.1 + 1) ^ 2 + tridiagGamma b (n - i.1) ^ 2) := by
  have hT : IsUnit (toeplitzTridiag n b) := isUnit_toeplitzTridiag_of_abs n hb
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.2 (sq_sub_four_pos_of_abs hb)).ne'
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  set D : ℝ := (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
    (bt - b) ^ 2 * (b ^ 2 - 4)
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    rw [trace_denom_eq_gamma_sq hb.le]
    exact nearToeplitz_denom_sq_sub_sq_ne_zero hn hb hTt
  have hDelta_eq : nearToeplitzDelta n b bt = D / tridiagGamma b (n + 1) ^ 2 := by
    rw [nearToeplitzDelta_eq_gamma_div hn hb bt, ← trace_denom_eq_gamma_sq hb.le]
  have hk1 : nearToeplitzTraceKOne n b bt =
      ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 +
        (bt - b) ^ 2 * (b ^ 2 - 4)) / D := rfl
  have hk2 : nearToeplitzTraceKTwo n b bt =
      (bt - b) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) / D := rfl
  have hsq : √(b ^ 2 - 4) ^ 2 = b ^ 2 - 4 := Real.sq_sqrt (sq_sub_four_nonneg_of_abs hb.le)
  rw [nearToeplitzTridiag_inv_apply_eq hn hT hTt i i,
    toeplitzTridiag_inv_apply_of_le hb (le_refl i),
    toeplitzTridiag_inv_first_col hb i, toeplitzTridiag_inv_first_row hb i,
    toeplitzTridiag_inv_last_col hb i, toeplitzTridiag_inv_last_row hb i,
    nearToeplitzCapacitance_zero_zero_eq_gamma hn hb bt,
    nearToeplitzCapacitance_zero_one_eq_gamma hn hb bt,
    tridiagGamma_one, hDelta_eq, hk1, hk2]
  field_simp [hs_ne, hgn1, hD_ne]
  simp only [D]
  linear_combination
    2 * (bt - b) ^ 2 * tridiagGamma b (i.1 + 1) * tridiagGamma b (n - i.1) * hsq

private lemma sum_fin_succ_eq_sum_Icc {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, f (i.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _; simp only [Finset.mem_Icc]; exact ⟨by omega, Nat.succ_le_of_lt i.isLt⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Linear-combination decomposition of `((Matrix.nearToeplitzTridiag n b bt)⁻¹).trace` into
`K₁ * Tr(T_n⁻¹)` minus `(K₂ / γ_{n+1}) * ∑_{i=1}^n (γ_i^2 + γ_{n+1-i}^2)` (`2 ≤ n`, `2 < |b|`). -/
theorem trace_nearToeplitzTridiag_inv_eq_kOne_sub_kTwo {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hb : 2 < |b|) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt * ((toeplitzTridiag n b)⁻¹).trace -
        nearToeplitzTraceKTwo n b bt / tridiagGamma b (n + 1) *
          ∑ i ∈ Finset.Icc 1 n, (tridiagGamma b i ^ 2 + tridiagGamma b (n + 1 - i) ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, nearToeplitzTridiag_inv_diag_eq hn hb hTt,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  have hrew : ∀ i : Fin n,
      tridiagGamma b (i.1 + 1) ^ 2 + tridiagGamma b (n - i.1) ^ 2 =
        (fun k ↦ tridiagGamma b k ^ 2 + tridiagGamma b (n + 1 - k) ^ 2) (i.1 + 1) := by
    intro i
    have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
    dsimp only
    rw [hsub]
  simp_rw [hrew]
  exact sum_fin_succ_eq_sum_Icc (n := n) (fun k ↦ tridiagGamma b k ^ 2 +
    tridiagGamma b (n + 1 - k) ^ 2)

/-! ### 2. Closed-Form Trace of the Toeplitz Inverse `T_n⁻¹` -/

private lemma geom_telescoping_pair {r₁ r₂ : ℝ} (hmul : r₁ * r₂ = 1) (n : ℕ) :
    (r₁ ^ 2 - 1) * (∑ k ∈ Finset.range (n + 1), r₁ ^ k * r₂ ^ (n + 1 - k)) =
      r₁ ^ (n + 1) - r₂ ^ (n + 1) := by
  let F : ℕ → ℝ := fun k ↦ r₁ ^ k * r₂ ^ (n + 1 - k)
  have hstep : ∀ k ∈ Finset.range (n + 1), (r₁ ^ 2 - 1) * F k = F (k + 1) - F k := by
    intro k hk
    have hlt : k < n + 1 := Finset.mem_range.mp hk
    have hsub : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
    dsimp only [F]
    rw [hsub, pow_succ r₂, pow_succ r₁ k]
    linear_combination r₁ ^ (k + 1) * r₂ ^ (n + 1 - (k + 1)) * hmul
  rw [Finset.mul_sum, Finset.sum_congr rfl hstep, Finset.sum_range_sub (f := F)]
  simp only [F, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, one_mul]

/-- Closed-form trace of `(Matrix.toeplitzTridiag n b)⁻¹` valid for all `n : ℕ` and `2 < |b|`. -/
theorem trace_toeplitzTridiag_inv_of_abs (n : ℕ) {b : ℝ} (hb : 2 < |b|) :
    ((toeplitzTridiag n b)⁻¹).trace =
      ((n : ℝ) + 1) / √(b ^ 2 - 4) *
          ((tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) /
            tridiagGamma b (n + 1)) -
        b / (b ^ 2 - 4) := by
  have habs : 2 ≤ |b| := hb.le
  have hb4_pos : 0 < b ^ 2 - 4 := sq_sub_four_pos_of_abs hb
  have hb4_ne : b ^ 2 - 4 ≠ 0 := hb4_pos.ne'
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.2 hb4_pos).ne'
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (Nat.le_add_left 1 n)
  have hmul : tridiagRootOne b * tridiagRootTwo b = 1 := tridiagRootOne_mul_tridiagRootTwo habs
  have hprod_den : (tridiagRootOne b ^ 2 - 1) * (tridiagRootTwo b ^ 2 - 1) = 4 - b ^ 2 := by
    have hsum := tridiagRootOne_add_tridiagRootTwo b
    calc (tridiagRootOne b ^ 2 - 1) * (tridiagRootTwo b ^ 2 - 1)
        = (tridiagRootOne b * tridiagRootTwo b) ^ 2 -
            ((tridiagRootOne b + tridiagRootTwo b) ^ 2 -
              2 * (tridiagRootOne b * tridiagRootTwo b)) + 1 := by ring
      _ = 4 - b ^ 2 := by rw [hmul, hsum]; ring
  have hprod_ne : (tridiagRootOne b ^ 2 - 1) * (tridiagRootTwo b ^ 2 - 1) ≠ 0 := by
    rw [hprod_den]; linarith
  have hr1_ne : tridiagRootOne b ^ 2 - 1 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hr2_ne : tridiagRootTwo b ^ 2 - 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have ht1 := geom_telescoping_pair hmul n
  have ht2 := geom_telescoping_pair (tridiagRootTwo_mul_tridiagRootOne habs) n
  rw [← tridiagGamma_def] at ht1
  have ht2' : (tridiagRootTwo b ^ 2 - 1) *
      (∑ k ∈ Finset.range (n + 1), tridiagRootTwo b ^ k * tridiagRootOne b ^ (n + 1 - k)) =
      -tridiagGamma b (n + 1) := by
    rw [ht2, tridiagGamma_def]; ring
  have hsum_diag :
      ((toeplitzTridiag n b)⁻¹).trace =
        (∑ k ∈ Finset.Icc 1 n, tridiagGamma b k * tridiagGamma b (n + 1 - k)) /
          (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) := by
    simp only [Matrix.trace, Matrix.diag_apply, toeplitzTridiag_inv_apply_of_le hb (le_refl _),
      ← Finset.sum_div]
    congr 1
    have hrew : ∀ i : Fin n,
        tridiagGamma b (i.1 + 1) * tridiagGamma b (n - i.1) =
          (fun k ↦ tridiagGamma b k * tridiagGamma b (n + 1 - k)) (i.1 + 1) := by
      intro i
      have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
      dsimp only; rw [hsub]
    simp_rw [hrew]
    exact sum_fin_succ_eq_sum_Icc (n := n) (fun k ↦ tridiagGamma b k *
      tridiagGamma b (n + 1 - k))
  have hIcc_eq_range :
      ∑ k ∈ Finset.Icc 1 n, tridiagGamma b k * tridiagGamma b (n + 1 - k) =
        ((n : ℝ) + 1) * (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) -
          (∑ k ∈ Finset.range (n + 1), tridiagRootOne b ^ k * tridiagRootTwo b ^ (n + 1 - k)) -
          (∑ k ∈ Finset.range (n + 1), tridiagRootTwo b ^ k * tridiagRootOne b ^ (n + 1 - k)) := by
    let g : ℕ → ℝ := fun k ↦
      (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) -
        tridiagRootOne b ^ k * tridiagRootTwo b ^ (n + 1 - k) -
        tridiagRootTwo b ^ k * tridiagRootOne b ^ (n + 1 - k)
    have hg_eq : ∀ k ∈ Finset.Icc 1 n,
        tridiagGamma b k * tridiagGamma b (n + 1 - k) = g k := by
      intro k hk
      have hkn : k ≤ n + 1 := by simp only [Finset.mem_Icc] at hk; omega
      have hadd : k + (n + 1 - k) = n + 1 := Nat.add_sub_of_le hkn
      rw [tridiagGamma_def, tridiagGamma_def]
      dsimp only [g]
      have hp1 : tridiagRootOne b ^ k * tridiagRootOne b ^ (n + 1 - k) =
          tridiagRootOne b ^ (n + 1) := by rw [← pow_add, hadd]
      have hp2 : tridiagRootTwo b ^ k * tridiagRootTwo b ^ (n + 1 - k) =
          tridiagRootTwo b ^ (n + 1) := by rw [← pow_add, hadd]
      linear_combination hp1 + hp2
    have hg0 : g 0 = 0 := by simp [g]
    have hrange : ∀ m : ℕ, (hm : m ≤ n) →
        ∑ k ∈ Finset.range (m + 1), g k = ∑ k ∈ Finset.Icc 1 m, g k := by
      intro m
      induction m with
      | zero => intro _; simp [hg0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    rw [Finset.sum_congr rfl hg_eq, ← hrange n le_rfl]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hs1 : ∑ k ∈ Finset.range (n + 1), tridiagRootOne b ^ k * tridiagRootTwo b ^ (n + 1 - k) =
      tridiagGamma b (n + 1) / (tridiagRootOne b ^ 2 - 1) :=
    eq_div_of_mul_eq hr1_ne (by linarith [ht1])
  have hs2 : ∑ k ∈ Finset.range (n + 1), tridiagRootTwo b ^ k * tridiagRootOne b ^ (n + 1 - k) =
      -tridiagGamma b (n + 1) / (tridiagRootTwo b ^ 2 - 1) :=
    eq_div_of_mul_eq hr2_ne (by linarith [ht2'])
  have hfrac :
      tridiagGamma b (n + 1) / (tridiagRootOne b ^ 2 - 1) +
        (-tridiagGamma b (n + 1) / (tridiagRootTwo b ^ 2 - 1)) =
      tridiagGamma b (n + 1) * (b * √(b ^ 2 - 4)) / (b ^ 2 - 4) := by
    have hdiff_sq : tridiagRootTwo b ^ 2 - tridiagRootOne b ^ 2 = -(b * √(b ^ 2 - 4)) := by
      calc tridiagRootTwo b ^ 2 - tridiagRootOne b ^ 2
          = -((tridiagRootOne b + tridiagRootTwo b) *
              (tridiagRootOne b - tridiagRootTwo b)) := by ring
        _ = -(b * √(b ^ 2 - 4)) := by
            rw [tridiagRootOne_add_tridiagRootTwo, tridiagRootOne_sub_tridiagRootTwo]
    rw [div_add_div _ _ hr1_ne hr2_ne, hprod_den]
    have hnum : tridiagGamma b (n + 1) * (tridiagRootTwo b ^ 2 - 1) +
        (tridiagRootOne b ^ 2 - 1) * -tridiagGamma b (n + 1) =
        -(tridiagGamma b (n + 1) * (b * √(b ^ 2 - 4))) := by
      linear_combination tridiagGamma b (n + 1) * hdiff_sq
    rw [hnum]
    field_simp [hb4_ne, (by linarith : (4 : ℝ) - b ^ 2 ≠ 0)]
    ring
  rw [hsum_diag, hIcc_eq_range, hs1, hs2, sub_sub, hfrac]
  field_simp [hs_ne, hgn1, hb4_ne]

/-- Closed-form trace of `(Matrix.toeplitzTridiag n b)⁻¹` for `2 < b` in the
`1 + 2 r₂^{n+1} / γ_{n+1}` form. -/
theorem trace_toeplitzTridiag_inv_pos (n : ℕ) {b : ℝ} (hb : 2 < b) :
    ((toeplitzTridiag n b)⁻¹).trace =
      ((n : ℝ) + 1) / √(b ^ 2 - 4) *
          (1 + 2 * tridiagRootTwo b ^ (n + 1) / tridiagGamma b (n + 1)) -
        b / (b ^ 2 - 4) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero habs (Nat.le_add_left 1 n)
  have hrat : (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) / tridiagGamma b (n + 1) =
      1 + 2 * tridiagRootTwo b ^ (n + 1) / tridiagGamma b (n + 1) := by
    rw [one_add_div hgn1, tridiagGamma_def]
    congr 1
    ring
  rw [trace_toeplitzTridiag_inv_of_abs n habs, hrat]

/-! ### 3. Closed-Form Trace of `T̃_n⁻¹` (`|b| > 2`, `b > 2`, and `b < -2`) -/

/-- Unified closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` valid for all `2 ≤ n`,
`2 < |b|`, and invertible `Matrix.nearToeplitzTridiag n b bt`. -/
theorem trace_nearToeplitzTridiag_inv_of_abs {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt *
          (((n : ℝ) + 1) / √(b ^ 2 - 4) *
              ((tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) /
                tridiagGamma b (n + 1)) -
            b / (b ^ 2 - 4)) -
        nearToeplitzTraceKTwo n b bt *
          (b / √(b ^ 2 - 4) * (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) -
            tridiagGamma b (n + 1) - 4 * ((n : ℝ) + 1) / tridiagGamma b (n + 1)) := by
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.2 (sq_sub_four_pos_of_abs hb)).ne'
  rw [trace_nearToeplitzTridiag_inv_eq_kOne_sub_kTwo hn hb hTt,
    trace_toeplitzTridiag_inv_of_abs n hb, sum_Icc_tridiagGamma_sq_add_rev_sq_of_abs hb n]
  congr 1
  field_simp [hgn1, hs_ne]

/-- Closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `2 ≤ n`, `2 < b`, and
invertible `Matrix.nearToeplitzTridiag n b bt` in terms of `Matrix.tridiagGammaReal`. -/
theorem trace_nearToeplitzTridiag_inv_pos {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt *
          (((n : ℝ) + 1) / √(b ^ 2 - 4) *
              ((tridiagGammaReal b (((n : ℝ) + 1) / 2) ^ 2 + 2) /
                tridiagGamma b (n + 1)) -
            b / (b ^ 2 - 4)) -
        nearToeplitzTraceKTwo n b bt *
          (b / √(b ^ 2 - 4) * (tridiagGammaReal b (((n : ℝ) + 1) / 2) ^ 2 + 2) -
            tridiagGamma b (n + 1) - 4 * ((n : ℝ) + 1) / tridiagGamma b (n + 1)) := by
  have habs : 2 < |b| := by linarith [le_abs_self b]
  rw [trace_nearToeplitzTridiag_inv_of_abs hn habs hTt, tridiagGammaReal_half_sq_add_two hb n]

/-- Repaired all-`n` closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `3 ≤ n`,
`b < -2`, and invertible `Matrix.nearToeplitzTridiag n b bt`, written in terms of the root-power
sum `r₁^{n+1} + r₂^{n+1}`. -/
theorem trace_nearToeplitzTridiag_inv_neg_repaired {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : b < -2)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt *
          (((n : ℝ) + 1) / √(b ^ 2 - 4) *
              ((tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) /
                tridiagGamma b (n + 1)) -
            b / (b ^ 2 - 4)) -
        nearToeplitzTraceKTwo n b bt *
          (b / √(b ^ 2 - 4) * (tridiagRootOne b ^ (n + 1) + tridiagRootTwo b ^ (n + 1)) -
            tridiagGamma b (n + 1) - 4 * ((n : ℝ) + 1) / tridiagGamma b (n + 1)) :=
  trace_nearToeplitzTridiag_inv_of_abs (by omega) (lt_abs.2 (Or.inr (by linarith))) hTt

/-- Repaired all-`n` closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `3 ≤ n`,
`b < -2`, and invertible `Matrix.nearToeplitzTridiag n b bt`, expressed via the positive-branch
quantity `(-1)^{n+1} (tridiagGammaReal (-b) ((n + 1) / 2)^2 + 2)`. -/
theorem trace_nearToeplitzTridiag_inv_neg_eq_pos_gamma {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : b < -2) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt *
          (((n : ℝ) + 1) / √(b ^ 2 - 4) *
              (((-1 : ℝ) ^ (n + 1) *
                  (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) ^ 2 + 2)) /
                tridiagGamma b (n + 1)) -
            b / (b ^ 2 - 4)) -
        nearToeplitzTraceKTwo n b bt *
          (b / √(b ^ 2 - 4) *
              ((-1 : ℝ) ^ (n + 1) *
                (tridiagGammaReal (-b) (((n : ℝ) + 1) / 2) ^ 2 + 2)) -
            tridiagGamma b (n + 1) - 4 * ((n : ℝ) + 1) / tridiagGamma b (n + 1)) := by
  have hnb : 2 < -b := by linarith
  rw [trace_nearToeplitzTridiag_inv_neg_repaired hn hb hTt,
    tridiagRootOne_pow_add_tridiagRootTwo_pow_eq_neg b (n + 1),
    tridiagGammaReal_half_sq_add_two hnb n]

/-- Closed-form trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `3 ≤ n`, `Odd n`, `b < -2`,
and invertible `Matrix.nearToeplitzTridiag n b bt` in terms of the integer-indexed value
`tridiagGamma b ((n + 1) / 2)`. -/
theorem trace_nearToeplitzTridiag_inv_neg_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {b bt : ℝ}
    (hb : b < -2) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      nearToeplitzTraceKOne n b bt *
          (((n : ℝ) + 1) / √(b ^ 2 - 4) *
              ((tridiagGamma b ((n + 1) / 2) ^ 2 + 2) / tridiagGamma b (n + 1)) -
            b / (b ^ 2 - 4)) -
        nearToeplitzTraceKTwo n b bt *
          (b / √(b ^ 2 - 4) * (tridiagGamma b ((n + 1) / 2) ^ 2 + 2) -
            tridiagGamma b (n + 1) - 4 * ((n : ℝ) + 1) / tridiagGamma b (n + 1)) := by
  have habs : 2 ≤ |b| := (lt_abs.2 (Or.inr (by linarith : 2 < -b))).le
  rw [trace_nearToeplitzTridiag_inv_neg_repaired hn hb hTt,
    tridiagGamma_half_sq_add_two_of_odd habs hodd]

/-! ### 4. Even-`n` Complex Half-Power Counterexamples (`b < -2`) -/

private lemma re_eq_zero_and_im_sq_of_sq_eq_ofReal_neg {w : ℂ} {x : ℝ} (hx : x < 0)
    (hw : w ^ 2 = (x : ℂ)) :
    w.re = 0 ∧ w.im ^ 2 = -x := by
  have hre : (w * w).re = x := by simpa only [sq, Complex.ofReal_re] using congrArg Complex.re hw
  have him : (w * w).im = 0 := by simpa only [sq, Complex.ofReal_im] using congrArg Complex.im hw
  simp only [Complex.mul_re, Complex.mul_im] at hre him
  have hor : w.re = 0 ∨ w.im = 0 := by
    have h2 : 2 * w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h2r | him0
    · exact Or.inl ((mul_eq_zero.mp h2r).resolve_left two_ne_zero)
    · exact Or.inr him0
  rcases hor with hre0 | him0
  · refine ⟨hre0, ?_⟩
    rw [hre0] at hre
    linarith
  · exfalso
    rw [him0] at hre
    nlinarith [sq_nonneg w.re]

/-- For even `n` and `b < -2`, both `r₁^{n+1}` and `r₂^{n+1}` are distinct negative real numbers,
so for every choice of complex square roots `w₁^2 = r₁^{n+1}` and `w₂^2 = r₂^{n+1}`, the complex
half-power difference `w₁ - w₂` has nonzero imaginary part. -/
theorem complex_half_power_diff_im_ne_zero_of_even {n : ℕ} (hn : Even n) {b : ℝ} (hb : b < -2)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ^ 2 = ((tridiagRootOne b ^ (n + 1) : ℝ) : ℂ))
    (hw₂ : w₂ ^ 2 = ((tridiagRootTwo b ^ (n + 1) : ℝ) : ℂ)) :
    (w₁ - w₂).im ≠ 0 := by
  have hnb : 2 < -b := by linarith
  have hodd : Odd (n + 1) := hn.add_one
  have hu1_pos : 0 < tridiagRootTwo (-b) := tridiagRootTwo_pos hnb
  have hu1_lt : tridiagRootTwo (-b) < 1 := tridiagRootTwo_lt_one hnb
  have hu2_gt : 1 < tridiagRootOne (-b) := one_lt_tridiagRootOne hnb
  have hp1 : tridiagRootOne b ^ (n + 1) = -(tridiagRootTwo (-b) ^ (n + 1)) := by
    rw [tridiagRootOne_eq_neg_tridiagRootTwo_neg b, hodd.neg_pow]
  have hp2 : tridiagRootTwo b ^ (n + 1) = -(tridiagRootOne (-b) ^ (n + 1)) := by
    rw [tridiagRootTwo_eq_neg_tridiagRootOne_neg b, hodd.neg_pow]
  have hx1_lt : tridiagRootOne b ^ (n + 1) < 0 := by
    rw [hp1]; linarith [pow_pos hu1_pos (n + 1)]
  have hx2_lt_x1 : tridiagRootTwo b ^ (n + 1) < tridiagRootOne b ^ (n + 1) := by
    have hle1 : tridiagRootTwo (-b) ^ (n + 1) ≤ 1 := pow_le_one₀ hu1_pos.le hu1_lt.le
    have hgt1 : 1 < tridiagRootOne (-b) ^ (n + 1) := one_lt_pow₀ hu2_gt (Nat.succ_ne_zero n)
    rw [hp1, hp2]; linarith
  have hx2_lt : tridiagRootTwo b ^ (n + 1) < 0 := hx2_lt_x1.trans hx1_lt
  obtain ⟨_, him1⟩ := re_eq_zero_and_im_sq_of_sq_eq_ofReal_neg hx1_lt hw₁
  obtain ⟨_, him2⟩ := re_eq_zero_and_im_sq_of_sq_eq_ofReal_neg hx2_lt hw₂
  rw [Complex.sub_im, sub_ne_zero]
  intro heq
  have hsq_eq : w₁.im ^ 2 = w₂.im ^ 2 := by rw [heq]
  linarith

private lemma tridiag_powers_five_neg_three :
    tridiagRootOne (-3) ^ 5 + tridiagRootTwo (-3) ^ 5 = -123 ∧
      tridiagGamma (-3) 5 = 55 * √5 := by
  have habs : (2 : ℝ) ≤ |-3| := by norm_num
  have h1 := tridiagRootOne_sq_eq habs
  have h2 := tridiagRootTwo_sq_eq habs
  have hs := tridiagRootOne_add_tridiagRootTwo (-3)
  have hd := tridiagRootOne_sub_tridiagRootTwo (-3)
  have hp1 : tridiagRootOne (-3) ^ 5 = 55 * tridiagRootOne (-3) + 21 := by
    linear_combination
      (tridiagRootOne (-3) ^ 3 - 3 * tridiagRootOne (-3) ^ 2 +
        8 * tridiagRootOne (-3) - 21) * h1
  have hp2 : tridiagRootTwo (-3) ^ 5 = 55 * tridiagRootTwo (-3) + 21 := by
    linear_combination
      (tridiagRootTwo (-3) ^ 3 - 3 * tridiagRootTwo (-3) ^ 2 +
        8 * tridiagRootTwo (-3) - 21) * h2
  have hs5 : ((-3 : ℝ) ^ 2 - 4) = 5 := by norm_num
  refine ⟨by linarith, ?_⟩
  rw [tridiagGamma_def, hp1, hp2]
  calc 55 * tridiagRootOne (-3) + 21 - (55 * tridiagRootTwo (-3) + 21)
      = 55 * (tridiagRootOne (-3) - tridiagRootTwo (-3)) := by ring
    _ = 55 * √5 := by rw [hd, hs5]

/-- At `n = 4, b = -3, bt = -3`, `nearToeplitzTridiag 4 (-3) (-3)` is invertible and the exact
trace of its inverse equals `-18 / 11`. -/
theorem trace_nearToeplitzTridiag_four_neg_three :
    IsUnit (nearToeplitzTridiag 4 (-3) (-3)) ∧
      ((nearToeplitzTridiag 4 (-3) (-3))⁻¹).trace = -18 / 11 := by
  refine ⟨isUnit_nearToeplitzTridiag_of_le_neg_one (by omega) (by norm_num) (by norm_num), ?_⟩
  have habs : (2 : ℝ) < |-3| := by norm_num
  obtain ⟨hsum5, hg5⟩ := tridiag_powers_five_neg_three
  have hs5 : ((-3 : ℝ) ^ 2 - 4) = 5 := by norm_num
  have hsqrt_pos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_ne : √(5 : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [nearToeplitzTridiag_self, trace_toeplitzTridiag_inv_of_abs 4 habs, hsum5, hg5, hs5]
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]
  norm_num

/-- Concrete `n = 4, b = -3, bt = -3` evaluation on the principal complex power branch: for
`gHalf = (r₁(-3) : ℂ)^(5/2) - (r₂(-3) : ℂ)^(5/2)`, one has `gHalf^2 + 2 = -119`, and substituting
`gHalf^2 + 2` into the unadjusted trace expression gives `-86 / 55 ≠ -18 / 11`. -/
theorem trace_nearToeplitzTridiag_four_neg_three_cpow_ne :
    let gHalf : ℂ :=
      (tridiagRootOne (-3) : ℂ) ^ ((5 : ℂ) / 2) -
        (tridiagRootTwo (-3) : ℂ) ^ ((5 : ℂ) / 2)
    let rhs : ℂ :=
      (nearToeplitzTraceKOne 4 (-3) (-3) : ℂ) *
          (((4 : ℂ) + 1) / (√((-3 : ℝ) ^ 2 - 4) : ℂ) *
              ((gHalf ^ 2 + 2) / (tridiagGamma (-3) 5 : ℂ)) -
            (-3 : ℂ) / ((-3 : ℂ) ^ 2 - 4)) -
        (nearToeplitzTraceKTwo 4 (-3) (-3) : ℂ) *
          ((-3 : ℂ) / (√((-3 : ℝ) ^ 2 - 4) : ℂ) * (gHalf ^ 2 + 2) -
            (tridiagGamma (-3) 5 : ℂ) -
            4 * ((4 : ℂ) + 1) / (tridiagGamma (-3) 5 : ℂ))
    gHalf ^ 2 + 2 = (-119 : ℂ) ∧
      rhs = (-86 / 55 : ℂ) ∧
      rhs ≠ ((((nearToeplitzTridiag 4 (-3) (-3))⁻¹).trace : ℝ) : ℂ) := by
  intro gHalf rhs
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hr1_neg : tridiagRootOne (-3) ≤ 0 := by
    rw [tridiagRootOne_eq_neg_tridiagRootTwo_neg (-3), neg_neg]
    linarith [tridiagRootTwo_pos hb3]
  have hr2_neg : tridiagRootTwo (-3) ≤ 0 := by
    rw [tridiagRootTwo_eq_neg_tridiagRootOne_neg (-3), neg_neg]
    linarith [tridiagRootOne_pos hb3]
  have hmul : tridiagRootOne (-3) * tridiagRootTwo (-3) = 1 :=
    tridiagRootOne_mul_tridiagRootTwo (by norm_num)
  obtain ⟨hsum5, hg5⟩ := tridiag_powers_five_neg_three
  let z₁ : ℂ := (tridiagRootOne (-3) : ℂ) ^ ((5 : ℂ) / 2)
  let z₂ : ℂ := (tridiagRootTwo (-3) : ℂ) ^ ((5 : ℂ) / 2)
  have hz1_sq : z₁ ^ 2 = ((tridiagRootOne (-3) ^ 5 : ℝ) : ℂ) := by
    dsimp only [z₁]
    rw [← Complex.cpow_mul_nat, (by norm_num : ((5 : ℂ) / 2) * (2 : ℕ) = (5 : ℂ)),
      Complex.cpow_ofNat, Complex.ofReal_pow]
  have hz2_sq : z₂ ^ 2 = ((tridiagRootTwo (-3) ^ 5 : ℝ) : ℂ) := by
    dsimp only [z₂]
    rw [← Complex.cpow_mul_nat, (by norm_num : ((5 : ℂ) / 2) * (2 : ℕ) = (5 : ℂ)),
      Complex.cpow_ofNat, Complex.ofReal_pow]
  have hz_mul : z₁ * z₂ = -1 := by
    dsimp only [z₁, z₂]
    rw [Complex.ofReal_cpow_of_nonpos hr1_neg, Complex.ofReal_cpow_of_nonpos hr2_neg]
    have hpos_mul :
        (-(tridiagRootOne (-3) : ℂ)) ^ ((5 : ℂ) / 2) *
          (-(tridiagRootTwo (-3) : ℂ)) ^ ((5 : ℂ) / 2) = 1 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_neg,
        ← Complex.mul_cpow_ofReal_nonneg (by linarith) (by linarith),
        ← Complex.ofReal_mul, neg_mul_neg, hmul, Complex.ofReal_one, Complex.one_cpow]
    have hexp_mul :
        Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2)) *
          Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2)) = -1 := by
      rw [← Complex.exp_add]
      have hexp_arg :
          Real.pi * Complex.I * ((5 : ℂ) / 2) + Real.pi * Complex.I * ((5 : ℂ) / 2) =
            (5 : ℕ) * (Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp_arg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    calc (-(tridiagRootOne (-3) : ℂ)) ^ ((5 : ℂ) / 2) *
          Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2)) *
          ((-(tridiagRootTwo (-3) : ℂ)) ^ ((5 : ℂ) / 2) *
            Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2)))
        = ((-(tridiagRootOne (-3) : ℂ)) ^ ((5 : ℂ) / 2) *
            (-(tridiagRootTwo (-3) : ℂ)) ^ ((5 : ℂ) / 2)) *
          (Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2)) *
            Complex.exp (Real.pi * Complex.I * ((5 : ℂ) / 2))) := by ring
      _ = -1 := by rw [hpos_mul, hexp_mul]; ring
  have hgHalf_eq : gHalf ^ 2 + 2 = (-119 : ℂ) := by
    have hexp : gHalf ^ 2 + 2 = z₁ ^ 2 + z₂ ^ 2 - 2 * (z₁ * z₂) + 2 := by
      dsimp only [gHalf, z₁, z₂]; ring
    rw [hexp, hz1_sq, hz2_sq, hz_mul, ← Complex.ofReal_add, hsum5]
    norm_num
  have hgn5_ne : tridiagGamma (-3) 5 ≠ 0 :=
    tridiagGamma_ne_zero (by norm_num : (2 : ℝ) < |-3|) (by omega)
  have hk1 : nearToeplitzTraceKOne 4 (-3) (-3) = 1 := by
    rw [nearToeplitzTraceKOne_def]
    simp only [sub_self, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
    exact div_self (pow_ne_zero 2 hgn5_ne)
  have hk2 : nearToeplitzTraceKTwo 4 (-3) (-3) = 0 := by
    rw [nearToeplitzTraceKTwo_def]
    simp
  have hrhs_eq : rhs = (-86 / 55 : ℂ) := by
    dsimp only [rhs]
    rw [hgHalf_eq, hk1, hk2, hg5, (by norm_num : ((-3 : ℝ) ^ 2 - 4) = 5)]
    have hsqrt_pos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_c_ne : (√(5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hsqrt_c_sq : (√(5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    push_cast
    field_simp [hsqrt_c_ne]
    rw [hsqrt_c_sq]
    norm_num
  refine ⟨hgHalf_eq, hrhs_eq, ?_⟩
  rw [hrhs_eq, trace_nearToeplitzTridiag_four_neg_three.2]
  norm_num

end Papers.arxiv_2406_01035
