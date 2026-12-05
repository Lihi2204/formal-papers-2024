module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.BetaAcceleration

import Mathlib.Analysis.PSeries

/-!
# Pairwise Acceleration of Higher-Order Hypergeometric Series

This module formalizes the first part of Section 5 of `main.tex`
(equations (5.3)–(5.7)): accelerating ${}_{q+1} F_q(1, x_1, \dots, x_q; y_1, \dots, y_q; z)$ by
grouping consecutive pairs of terms, together with a formal counterexample and repaired statement
for equation (5.7).

## Main declarations

- `beta_accel_inner_integral_5_3`: inner integral acceleration identity (5.3).
- `hypergeometric3F2_one_even_odd_accel`: pairwise acceleration of
  ${}_3 F_2(1, x_1, x_2; y_1, y_2; z)$ in equation (5.6).
- `eq_5_7_counterexample` and `generalizedHypergeometric_one_even_odd_accel_repaired`: source
  erratum in equation (5.7) and its repaired ${}_{q+1} F_q$ identity.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): Section 5,
  equations (5.3)–(5.7).

## Formalization Notes

- Equation (5.7) omits the factor $z^{2n}$ and starts summation at $n = 1$ instead of $n = 0$.
-/

public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Polynomial Set
open scoped Topology Nat

/-! ### Series Grouping Helpers -/

private lemma sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma hasSum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ ↦ f (2 * n) + f (2 * n + 1)) (∑' m : ℕ, f m) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hlim := hf.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hcomp := hlim.comp h2
    change Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), f m) atTop (𝓝 (∑' m, f m)) at hcomp
    simpa only [sum_range_two_mul] using hcomp
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_add_le (f (2 * n)) (f (2 * n + 1))) ?_
    have hnorm := hf.norm
    have h0 : Summable (fun n : ℕ ↦ ‖f (2 * n)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    have h1 : Summable (fun n : ℕ ↦ ‖f (2 * n + 1)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    exact h0.add h1

private lemma tsum_eq_tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) :=
  (hasSum_even_add_odd hf).tsum_eq.symm


private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-! ### Pairwise Acceleration of ${}_3 F_2$ and ${}_{q+1} F_q$ (Equations 5.3–5.7) -/

/-- Inner Beta-polynomial acceleration identity (equation (5.3)): applying
`beta_polynomial_acceleration` with $s = 0$, $k = 2$, $Z = (xz)^{-2}$, $P(y) = 1 - xyz$, and
$Q(y) = \frac{y}{xz} + \frac{1}{(xz)^2}$ groups consecutive terms of the Euler integrand for
${}_2 F_1(1, x_1; y_1; xz)$. -/
theorem beta_accel_inner_integral_5_3 {x₁ y₁ x z : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ < y₁) (hxz0 : 0 < |x * z|) (hxz1 : |x * z| < 1) :
    ∫ y : ℝ in (0 : ℝ)..1, y ^ (x₁ - 1) * (1 - y) ^ (y₁ - x₁ - 1) / (1 - x * y * z) =
      ((x * z) ^ 2 * Real.Gamma x₁ * Real.Gamma (y₁ - x₁) / Real.Gamma y₁) *
        ∑' n : ℕ,
          ((ascPochhammer ℝ (2 * n)).eval x₁ * (x * z) ^ (2 * n) /
            (ascPochhammer ℝ (2 * n)).eval y₁) *
          ((x₁ + 2 * n) / (x * z * (y₁ + 2 * n)) + 1 / (x * z) ^ 2) := by
  have hy₁ : 0 < y₁ := lt_trans hx₁ hxy₁
  have hxz_ne : x * z ≠ 0 := abs_pos.mp hxz0
  let Z : ℝ := ((x * z) ^ 2)⁻¹
  let r : ℝ := |x * z| ^ 2
  have hZ_ne : Z ≠ 0 := inv_ne_zero (pow_ne_zero 2 hxz_ne)
  have hr : r < 1 := by
    dsimp [r]
    nlinarith [abs_nonneg (x * z)]
  let P : ℝ[X] := C 1 - C (x * z) * X
  let Q : ℝ[X] := C Z + C ((x * z)⁻¹) * X
  have hbound : ∀ y ∈ Ioo (0 : ℝ) 1, y ^ 2 * (1 - y) ^ 0 ≤ r * |Z| := by
    intro y hy
    have hrZ : r * |Z| = 1 := by
      simp only [r, Z, abs_inv, abs_pow]
      field_simp [hxz0.ne']
    rw [hrZ, pow_zero, mul_one]
    nlinarith [hy.1, hy.2]
  have hPQ : ∀ y ∈ Ioo (0 : ℝ) 1, P.eval y * Q.eval y = Z - y ^ 2 * (1 - y) ^ 0 := by
    intro y _
    simp only [P, Q, Z, eval_sub, eval_add, eval_mul, eval_C, eval_X, pow_zero, mul_one]
    have hmul : (1 - x * z * y) * (((x * z) ^ 2)⁻¹ + (x * z)⁻¹ * y) =
        ((x * z) ^ 2)⁻¹ + y * ((x * z)⁻¹ - x * z * ((x * z) ^ 2)⁻¹) -
          y ^ 2 * (x * z * (x * z)⁻¹) := by ring
    have h1 : x * z * (x * z)⁻¹ = 1 := mul_inv_cancel₀ hxz_ne
    have h2 : (x * z)⁻¹ - x * z * ((x * z) ^ 2)⁻¹ = 0 := by
      have : x * z * ((x * z) ^ 2)⁻¹ = (x * z)⁻¹ := by
        rw [sq, mul_inv, ← mul_assoc, h1, one_mul]
      linarith
    rw [hmul, h1, h2]
    ring
  have hP_ne : ∀ y ∈ Ioo (0 : ℝ) 1, P.eval y ≠ 0 := by
    intro y hy
    simp only [P, eval_sub, eval_mul, eval_C, eval_X]
    intro h0
    have h1 : x * z * y = 1 := by linarith
    have habs : |x * z * y| = 1 := by rw [h1, abs_one]
    rw [abs_mul, abs_of_pos hy.1] at habs
    nlinarith [hy.2]
  have hacc := beta_polynomial_acceleration (a := x₁ - 1) (b := y₁ - x₁ - 1)
    (by linarith) (by linarith) hZ_ne hr 2 0 hbound P Q hPQ hP_ne
  have hP_int : (∫ y : ℝ in (0 : ℝ)..1, y ^ (x₁ - 1) * (1 - y) ^ (y₁ - x₁ - 1) / P.eval y) =
      ∫ y : ℝ in (0 : ℝ)..1, y ^ (x₁ - 1) * (1 - y) ^ (y₁ - x₁ - 1) / (1 - x * y * z) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [P, eval_sub, eval_mul, eval_C, eval_X]
    ring
  rw [hP_int] at hacc
  rw [hacc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hw : betaAccelWeight Q (x₁ - 1) (y₁ - x₁ - 1) 2 0 n =
      (x₁ + 2 * n) / (x * z * (y₁ + 2 * n)) + 1 / (x * z) ^ 2 := by
    rw [betaAccelWeight_def]
    have hdeg1 : Q.natDegree = 1 := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
      · have hm0 : m ≠ 0 := by omega
        have hm1 : m ≠ 1 := by omega
        simp only [Q, coeff_add, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, zero_add]
        rw [← pow_one X, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
      · simp only [Q, coeff_add, coeff_C_succ, coeff_C_mul_X, zero_add]
        exact inv_ne_zero hxz_ne
    have hIcc0 : Finset.Icc (1 : ℕ) 0 = ∅ := rfl
    have hy1n : y₁ + 2 * (n : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := left_ne_zero_of_mul hxz_ne
    have hz_ne : z ≠ 0 := right_ne_zero_of_mul hxz_ne
    rw [hdeg1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Q, Z, coeff_add, coeff_C_zero, coeff_C_succ, coeff_C_mul_X, zero_add,
      Finset.Icc_self, Finset.prod_singleton, hIcc0, Finset.prod_empty, Nat.cast_one]
    push_cast
    have hsimp_frac : (x₁ - 1 + 1 + 2 * (n : ℝ)) /
        (x₁ - 1 + (y₁ - x₁ - 1) + 1 + 1 + (2 + 0) * (n : ℝ)) =
        (x₁ + 2 * n) / (y₁ + 2 * n) := by
      congr 1 <;> ring
    rw [hsimp_frac]
    field_simp [hx_ne, hz_ne, hy1n]
    ring
  have hy1_poch : (ascPochhammer ℝ ((2 + 0) * n)).eval (x₁ - 1 + (y₁ - x₁ - 1) + 2) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hgy1 : Real.Gamma y₁ ≠ 0 := (Real.Gamma_pos_of_pos hy₁).ne'
  rw [hw]
  simp only [Z, sub_add_cancel, ascPochhammer_zero, Polynomial.eval_one, mul_one, zero_mul,
    add_zero, inv_pow, ← pow_mul]
  have hab2 : x₁ - 1 + (y₁ - x₁ - 1) + 2 = y₁ := by ring
  rw [hab2] at hy1_poch ⊢
  field_simp [hxz_ne, hgy1, hy1_poch]

/-- Pairwise acceleration of ${}_3 F_2(1, x_1, x_2; y_1, y_2; z)$ (equation (5.6)). -/
theorem hypergeometric3F2_one_even_odd_accel {x₁ x₂ y₁ y₂ z : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ < y₁) (hx₂ : 0 < x₂) (hxy₂ : x₂ < y₂) (hz : |z| < 1) :
    hypergeometric3F2 (1 : ℝ) x₁ x₂ y₁ y₂ z =
      ∑' n : ℕ,
        ((ascPochhammer ℝ (2 * n)).eval x₁ * (ascPochhammer ℝ (2 * n)).eval x₂ * z ^ (2 * n) /
          ((ascPochhammer ℝ (2 * n)).eval y₁ * (ascPochhammer ℝ (2 * n)).eval y₂)) *
        (z * (x₁ + 2 * n) * (x₂ + 2 * n) / ((y₁ + 2 * n) * (y₂ + 2 * n)) + 1) := by
  rw [hypergeometric3F2_one_eq_tsum]
  let f : ℕ → ℝ := fun m ↦
    ((ascPochhammer ℝ m).eval x₁ * (ascPochhammer ℝ m).eval x₂ /
      ((ascPochhammer ℝ m).eval y₁ * (ascPochhammer ℝ m).eval y₂)) * z ^ m
  have hf : Summable f := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ |z| ^ m)
      (summable_geometric_of_lt_one (abs_nonneg z) hz) fun m ↦ ?_
    obtain ⟨h1a, h1b⟩ := ascPochhammer_ratio_nonneg_le_one hx₁ hxy₁ m
    obtain ⟨h2a, h2b⟩ := ascPochhammer_ratio_nonneg_le_one hx₂ hxy₂ m
    have hprod : 0 ≤ (ascPochhammer ℝ m).eval x₁ * (ascPochhammer ℝ m).eval x₂ /
        ((ascPochhammer ℝ m).eval y₁ * (ascPochhammer ℝ m).eval y₂) := by
      rw [← div_mul_div_comm]
      exact mul_nonneg h1a h2a
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hprod]
    rw [← div_mul_div_comm]
    calc
      ((ascPochhammer ℝ m).eval x₁ / (ascPochhammer ℝ m).eval y₁ *
          ((ascPochhammer ℝ m).eval x₂ / (ascPochhammer ℝ m).eval y₂)) * |z| ^ m
        ≤ (1 * 1) * |z| ^ m := by gcongr
      _ = |z| ^ m := by ring
  change ∑' m, f m = _
  rw [tsum_eq_tsum_even_add_odd hf]
  refine tsum_congr fun n ↦ ?_
  have hy1_ne : (ascPochhammer ℝ (2 * n)).eval y₁ ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
  have hy2_ne : (ascPochhammer ℝ (2 * n)).eval y₂ ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hy1n : y₁ + 2 * (n : ℝ) ≠ 0 := by linarith
  have hy2n : y₂ + 2 * (n : ℝ) ≠ 0 := by linarith
  simp only [f, ascPochhammer_succ_eval, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hy1_ne, hy2_ne, hy1n, hy2n]
  ring

/-- Counterexample showing that the printed equation (5.7) in
`main.tex` (omitting $z^{2n}$ and starting at $n = 1$) fails at
$x_1 = 1/2$, $y_1 = 3/2$, $z = 1/4$. -/
theorem eq_5_7_counterexample :
    let x₁ : ℝ := 1 / 2
    let y₁ : ℝ := 3 / 2
    let z : ℝ := 1 / 4
    generalizedHypergeometric ![1, x₁] ![y₁] z ≠
      ∑' n : ℕ,
        ((z * (x₁ + 2 * (n + 1)) / (y₁ + 2 * (n + 1))) + 1) *
          ((ascPochhammer ℝ (2 * (n + 1))).eval x₁ /
            (ascPochhammer ℝ (2 * (n + 1))).eval y₁) := by
  dsimp only
  have hpoch_ratio : ∀ m : ℕ,
      (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (ascPochhammer ℝ m).eval (3 / 2 : ℝ) =
        1 / (2 * (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih]
      push_cast
      have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 3 / 2 + (m : ℝ) ≠ 0 := by linarith
      have h3 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by linarith
      field_simp [h1, h2, h3]
      ring
  have hrhs_zero : (∑' n : ℕ,
      (((1 / 4 : ℝ) * (1 / 2 + 2 * (n + 1)) / (3 / 2 + 2 * (n + 1))) + 1) *
        ((ascPochhammer ℝ (2 * (n + 1))).eval (1 / 2 : ℝ) /
          (ascPochhammer ℝ (2 * (n + 1))).eval (3 / 2 : ℝ))) = 0 := by
    refine tsum_eq_zero_of_not_summable fun hsum ↦ ?_
    have hcomp : Summable (fun n : ℕ ↦ (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
      rw [hpoch_ratio (2 * (n + 1))]
      push_cast
      have hfac : 1 ≤
          (1 / 4 : ℝ) * (1 / 2 + 2 * ((n : ℝ) + 1)) / (3 / 2 + 2 * ((n : ℝ) + 1)) + 1 := by
        have hpos :
            0 ≤ (1 / 4 : ℝ) * (1 / 2 + 2 * ((n : ℝ) + 1)) / (3 / 2 + 2 * ((n : ℝ) + 1)) := by
          positivity
        linarith
      have hden : 2 * (2 * ((n : ℝ) + 1)) + 1 ≤ 5 * ((n : ℝ) + 1) := by linarith
      have hle : (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / (2 * (2 * ((n : ℝ) + 1)) + 1) := by
        have hstep : 1 / (5 * ((n : ℝ) + 1)) ≤ 1 / (2 * (2 * ((n : ℝ) + 1)) + 1) := by gcongr
        have hrew : (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (5 * ((n : ℝ) + 1)) := by
          field_simp
        linarith
      calc
        (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 * (1 / (2 * (2 * ((n : ℝ) + 1)) + 1)) := by
          linarith
        _ ≤ _ := by gcongr
    have hharm : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) := by
      simpa using hcomp.mul_left 5
    have hharm' : Summable (fun n : ℕ ↦ (1 / (n : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hharm
    exact Real.not_summable_one_div_natCast hharm'
  rw [hrhs_zero]
  have hlhs_ge : 1 ≤ generalizedHypergeometric ![1, (1 / 2 : ℝ)] ![(3 / 2 : ℝ)] (1 / 4 : ℝ) := by
    rw [generalizedHypergeometric_def]
    let g : ℕ → ℝ := fun n ↦
      ((n !⁻¹ : ℝ) * (∏ i : Fin 2, (ascPochhammer ℝ n).eval (![1, (1 / 2 : ℝ)] i)) *
        (∏ j : Fin 1, ((ascPochhammer ℝ n).eval (![(3 / 2 : ℝ)] j))⁻¹)) • (1 / 4 : ℝ) ^ n
    have hg_eq : ∀ n : ℕ, g n = (1 / (2 * (n : ℝ) + 1)) * (1 / 4 : ℝ) ^ n := by
      intro n
      simp only [g, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ascPochhammer_eval_one_eq_factorial, smul_eq_mul]
      have hfac : ((n ! : ℝ))⁻¹ * (n ! : ℝ) = 1 :=
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      calc
        ((n ! : ℝ))⁻¹ * ((n ! : ℝ) * (ascPochhammer ℝ n).eval (1 / 2)) *
            ((ascPochhammer ℝ n).eval (3 / 2))⁻¹ * (1 / 4 : ℝ) ^ n
          = (((n ! : ℝ))⁻¹ * (n ! : ℝ)) *
              ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (3 / 2)) *
              (1 / 4 : ℝ) ^ n := by ring
        _ = (1 / (2 * (n : ℝ) + 1)) * (1 / 4 : ℝ) ^ n := by rw [hfac, hpoch_ratio n, one_mul]
    have hg_sum : Summable g := by
      refine Summable.of_nonneg_of_le (fun n ↦ by rw [hg_eq]; positivity)
        (fun n ↦ ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
      rw [hg_eq]
      have h1 : 1 / (2 * (n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        (1 / (2 * (n : ℝ) + 1)) * (1 / 4 : ℝ) ^ n ≤ 1 * (1 / 4 : ℝ) ^ n := by gcongr
        _ = (1 / 4 : ℝ) ^ n := one_mul _
    have h0 := hg_sum.le_tsum 0 (fun n _ ↦ by rw [hg_eq]; positivity)
    have hg0 : g 0 = 1 := by simp [hg_eq]
    rw [hg0] at h0
    exact h0
  linarith

/-- Repaired equation (5.7): pairwise acceleration of
${}_{q+1} F_q(1, x_1, \dots, x_q; y_1, \dots, y_q; z)$ including $z^{2n}$ and starting at
$n = 0$. -/
theorem generalizedHypergeometric_one_even_odd_accel_repaired {q : ℕ}
    (x y : Fin q → ℝ) (hxy : ∀ g : Fin q, 0 < x g ∧ x g < y g)
    {z : ℝ} (hz : |z| < 1) :
    generalizedHypergeometric (Fin.cons (1 : ℝ) x) y z =
      ∑' n : ℕ,
        (((z * ∏ g : Fin q, (x g + 2 * n) / (y g + 2 * n)) + 1) * z ^ (2 * n) *
          ∏ g : Fin q, (ascPochhammer ℝ (2 * n)).eval (x g) /
            (ascPochhammer ℝ (2 * n)).eval (y g)) := by
  rw [generalizedHypergeometric_def]
  let f : ℕ → ℝ := fun m ↦
    (∏ g : Fin q, (ascPochhammer ℝ m).eval (x g) / (ascPochhammer ℝ m).eval (y g)) * z ^ m
  have hterm : ∀ m : ℕ,
      ((m !⁻¹ : ℝ) * (∏ i : Fin (q + 1), (ascPochhammer ℝ m).eval (Fin.cons (1 : ℝ) x i)) *
        (∏ j : Fin q, ((ascPochhammer ℝ m).eval (y j))⁻¹)) • z ^ m = f m := by
    intro m
    simp only [f, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ascPochhammer_eval_one_eq_factorial, smul_eq_mul, div_eq_mul_inv, Finset.prod_mul_distrib]
    have hfac : ((m ! : ℝ))⁻¹ * (m ! : ℝ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    calc
      ((m ! : ℝ))⁻¹ * ((m ! : ℝ) * ∏ i : Fin q, (ascPochhammer ℝ m).eval (x i)) *
          (∏ j : Fin q, ((ascPochhammer ℝ m).eval (y j))⁻¹) * z ^ m
        = (((m ! : ℝ))⁻¹ * (m ! : ℝ)) * (∏ i : Fin q, (ascPochhammer ℝ m).eval (x i)) *
            (∏ j : Fin q, ((ascPochhammer ℝ m).eval (y j))⁻¹) * z ^ m := by ring
      _ = (∏ i : Fin q, (ascPochhammer ℝ m).eval (x i)) *
            (∏ j : Fin q, ((ascPochhammer ℝ m).eval (y j))⁻¹) * z ^ m := by rw [hfac, one_mul]
  simp_rw [hterm]
  have hf : Summable f := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ |z| ^ m)
      (summable_geometric_of_lt_one (abs_nonneg z) hz) fun m ↦ ?_
    have hprod0 :
        0 ≤ ∏ g : Fin q, (ascPochhammer ℝ m).eval (x g) / (ascPochhammer ℝ m).eval (y g) :=
      Finset.prod_nonneg fun g _ ↦ (ascPochhammer_ratio_nonneg_le_one (hxy g).1 (hxy g).2 m).1
    have hprod1 :
        (∏ g : Fin q, (ascPochhammer ℝ m).eval (x g) / (ascPochhammer ℝ m).eval (y g)) ≤ 1 :=
      prod_le_one_of_nonneg Finset.univ _
        (fun g _ ↦ (ascPochhammer_ratio_nonneg_le_one (hxy g).1 (hxy g).2 m).1)
        (fun g _ ↦ (ascPochhammer_ratio_nonneg_le_one (hxy g).1 (hxy g).2 m).2)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hprod0]
    calc
      (∏ g : Fin q, (ascPochhammer ℝ m).eval (x g) / (ascPochhammer ℝ m).eval (y g)) * |z| ^ m
        ≤ 1 * |z| ^ m := by gcongr
      _ = |z| ^ m := one_mul _
  rw [tsum_eq_tsum_even_add_odd hf]
  refine tsum_congr fun n ↦ ?_
  have hf_succ : f (2 * n + 1) =
      (z * ∏ g : Fin q, (x g + 2 * n) / (y g + 2 * n)) * f (2 * n) := by
    simp only [f, ascPochhammer_succ_eval, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_comm, Finset.prod_mul_distrib]
    ring
  rw [hf_succ]
  ring

/-! ### Catalan's Constant Series (Equations 5.8–5.10) -/
end Papers.arxiv_2402_08693
