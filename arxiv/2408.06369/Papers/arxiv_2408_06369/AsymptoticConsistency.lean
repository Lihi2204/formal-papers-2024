module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06369.AndradeAsymptotics
public import Papers.arxiv_2408_06369.RabotnovInversion

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sectorial Mittag-Leffler Asymptotics and Series Consistency Tests

Formalizes the analytical asymptotic consistency tests of Sections 4.1 and 4.2 of
González-Santander, Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`, lines 748–758 and
836–839):

1. **Erdélyi 18.1(22) sectorial expansion of $E_{\alpha, \beta}(z)$ (`\label{ML_t->inf}`,
   Eq. 70)**: Exact finite inverse-power recurrence
   $E_{\alpha, \beta}(z) = -\sum_{k=1}^N \frac{z^{-k}}{\Gamma(\beta - \alpha k)} +
   z^{-N} E_{\alpha, \beta - \alpha N}(z)$ for $\mathrm{Re}(\alpha) > 0$, $z \ne 0$, together
   with uniform sectorial remainder bounds $O(\|z\|^{-(N + 1)})$ and $O(\|z\|^{-N})$ on closed
   sectors $|\arg(-z)| \le \delta < (1 - \alpha / 2)\pi$.
2. **Large-time consistency test (Section 4.1)**: Using the unconditional sectorial root bound
   $|\arg(-r_k)| < (1 - \frac{1}{2n})\pi$ and negative-moment identities for $p_{n,m}$, we derive
   unconditionally from the Mittag-Leffler series `relaxationRational` both the leading asymptotic
   law $G_{m/n}(t) \sim \mu \frac{m}{n}\bigl(1 - \frac{m}{n}\bigr)(t/\tau)^{m/n - 2}$ and the
   second-order asymptotic term matching repaired `\label{G_a(t)_t->inf_general}` for
   $2 m \ne n$, together with specializations to $G_{1/3}^{\mathrm{R}}$ and
   $G_{1/3}^{\mathrm{MR}}$.
3. **Small-time consistency test (Section 4.2)**: Using `mittagLeffler_eq_sum_add_pow_mul` and
   positive-moment identities for $p_{n,m}$, we derive unconditionally from `relaxationRational`
   both $G_{m/n}(t) - \mu\bigl(1 - (t/\tau)^{m/n}\bigr) = O(t^{(m+1)/n})$ and (for $2m < n$)
   the second-order expansion confirming repaired `\label{G_a(t)_t->0_general}` at $\alpha = 1/3$.

## Main declarations

- `mittagLeffler_eq_neg_sum_add_pow_neg_mul`, `exists_norm_mittagLeffler_add_sum_le`,
  `exists_norm_mittagLeffler_add_sum_le_pow`: Erdélyi 18.1(22) sectorial expansion.
- `isBigO_relaxationRational_sub_atTop`, `isEquivalent_relaxationRational_atTop`,
  `isBigO_relaxationRational_sub_second_atTop`, `isEquivalent_relaxationOneThirdR_atTop`,
  `isEquivalent_relaxationOneThirdMR_atTop`, `isBigO_relaxationOneThirdMR_sub_second_atTop`:
  large-time consistency test of Section 4.1.
- `isBigO_relaxationRational_sub_first_nhdsGT`,
  `isBigO_relaxationRational_sub_second_nhdsGT`,
  `isBigO_relaxationRational_sub_second_full_nhdsGT`,
  `isBigO_relaxationOneThirdMR_sub_first_nhdsGT`,
  `isBigO_relaxationOneThirdMR_sub_second_nhdsGT`: small-time consistency test of Section 4.2.

## Source correspondence

In `ANDRADE_ARXIV.tex`:
- `\label{ML_t->inf}` (Eq. 70, lines 748–758):
  `mittagLeffler_eq_neg_sum_add_pow_neg_mul`, `exists_norm_mittagLeffler_add_sum_le`,
  `exists_norm_mittagLeffler_add_sum_le_pow`.
- Section 4.1 consistency test (`\label{Asymp_G_t->inf}`, `\label{G_a(t)_t->inf_general}`, lines
  734–758): `isBigO_relaxationRational_sub_atTop`, `isEquivalent_relaxationRational_atTop`,
  `isBigO_relaxationRational_sub_second_atTop`, `isEquivalent_relaxationOneThirdR_atTop`,
  `isEquivalent_relaxationOneThirdMR_atTop`, `isBigO_relaxationOneThirdMR_sub_second_atTop`.
- Section 4.2 consistency test (`\label{Asymp_G_t->0}`, `\label{G_a(t)_t->0_general}`, lines
  819–839): `isBigO_relaxationRational_sub_first_nhdsGT`,
  `isBigO_relaxationRational_sub_second_nhdsGT`,
  `isBigO_relaxationRational_sub_second_full_nhdsGT`,
  `isBigO_relaxationOneThirdMR_sub_first_nhdsGT`,
  `isBigO_relaxationOneThirdMR_sub_second_nhdsGT`.
-/

public section

namespace Papers.arxiv_2408_06369

open Asymptotics Filter MeasureTheory Set
open scoped Polynomial Real Topology

/-! ### 1. Erdélyi 18.1(22) Sectorial Asymptotic Expansion of $E_{\alpha, \beta}(z)$ -/

/-- Exact finite inverse-power expansion of the two-parameter Mittag-Leffler function for
$\mathrm{Re}(\alpha) > 0$ and $z \ne 0$:
$E_{\alpha, \beta}(z) = -\sum_{k=1}^N \frac{z^{-k}}{\Gamma(\beta - \alpha k)} +
z^{-N} E_{\alpha, \beta - \alpha N}(z)$. -/
theorem mittagLeffler_eq_neg_sum_add_pow_neg_mul {α : ℂ} (hα : 0 < α.re) (β : ℂ) {z : ℂ}
    (hz : z ≠ 0) (N : ℕ) :
    Complex.mittagLeffler α β z =
      -(∑ k ∈ Finset.Icc 1 N, z ^ (-(k : ℤ)) / Complex.Gamma (β - α * k)) +
        z ^ (-(N : ℤ)) * Complex.mittagLeffler α (β - α * N) z := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hshift := Complex.mul_mittagLeffler_add_left hα (β - α * ((N + 1 : ℕ) : ℂ)) z
    rw [show α + (β - α * ((N + 1 : ℕ) : ℂ)) = β - α * (N : ℂ) by push_cast; ring] at hshift
    have hz_pow : z ^ (-((N + 1 : ℕ) : ℤ)) * z = z ^ (-(N : ℤ)) := by
      rw [show (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) - 1 by omega, sub_eq_add_neg,
        zpow_add₀ hz, zpow_neg_one, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    have hstep : z ^ (-(N : ℤ)) * Complex.mittagLeffler α (β - α * N) z =
        -(z ^ (-((N + 1 : ℕ) : ℤ)) / Complex.Gamma (β - α * ((N + 1 : ℕ) : ℂ))) +
          z ^ (-((N + 1 : ℕ) : ℤ)) *
            Complex.mittagLeffler α (β - α * ((N + 1 : ℕ) : ℂ)) z := by
      rw [← hz_pow, mul_assoc]
      calc z ^ (-((N + 1 : ℕ) : ℤ)) * (z * Complex.mittagLeffler α (β - α * N) z)
          = z ^ (-((N + 1 : ℕ) : ℤ)) *
              (Complex.mittagLeffler α (β - α * ((N + 1 : ℕ) : ℂ)) z -
                (Complex.Gamma (β - α * ((N + 1 : ℕ) : ℂ)))⁻¹) := by rw [hshift]
        _ = -(z ^ (-((N + 1 : ℕ) : ℤ)) / Complex.Gamma (β - α * ((N + 1 : ℕ) : ℂ))) +
              z ^ (-((N + 1 : ℕ) : ℤ)) *
                Complex.mittagLeffler α (β - α * ((N + 1 : ℕ) : ℂ)) z := by
            rw [div_eq_mul_inv]; ring
    rw [ih, hstep, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    ring

private lemma abs_arg_neg_add_abs_arg {z : ℂ} (hz : z ≠ 0) : |(-z).arg| + |z.arg| = π := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him,
      abs_of_nonneg (by linarith [Complex.neg_pi_lt_arg z]),
      abs_of_neg (Complex.arg_neg_iff.mpr him)]
    ring
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hneg_eq : (-z).arg = ((-z.re : ℝ) : ℂ).arg :=
      congrArg Complex.arg (by rw [hz_eq]; push_cast; rfl)
    have hpos_eq : z.arg = (z.re : ℂ).arg := congrArg Complex.arg hz_eq
    rcases lt_trichotomy z.re 0 with hre | hre | hre
    · rw [hpos_eq, hneg_eq, Complex.arg_ofReal_of_neg hre,
        Complex.arg_ofReal_of_nonneg (by linarith), abs_zero, zero_add, abs_of_pos Real.pi_pos]
    · exact False.elim (hz (by rw [hz_eq, hre, Complex.ofReal_zero]))
    · rw [hpos_eq, hneg_eq, Complex.arg_ofReal_of_nonneg hre.le,
        Complex.arg_ofReal_of_neg (by linarith), abs_zero, add_zero, abs_of_pos Real.pi_pos]
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him,
      abs_of_nonpos (by linarith [Complex.arg_le_pi z]),
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr him.le)]
    ring

private lemma arg_mul_pos_real {z : ℂ} {u : ℝ} (hu : 0 < u) : (z * (u : ℂ)).arg = z.arg := by
  by_cases hz : z = 0
  · simp [hz]
  · have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hmem : z.arg + (u : ℂ).arg ∈ Ioc (-π) π := by
      rw [Complex.arg_ofReal_of_nonneg hu.le, add_zero]; exact Complex.arg_mem_Ioc z
    rw [Complex.arg_mul hz hu_ne hmem, Complex.arg_ofReal_of_nonneg hu.le, add_zero]

/-- Uniform Erdélyi 18.1(22) sectorial asymptotic bound (`\label{ML_t->inf}`, Eq. 70) at sharp
remainder order $O(\|z\|^{-(N + 1)})$: for $0 < \alpha < 2$, $\beta \in \mathbb{C}$, and
$\delta < (1 - \alpha / 2)\pi$, there exists $C > 0$ such that for all $z \ne 0$ with
$|\arg(-z)| \le \delta$,
$\bigl\|E_{\alpha, \beta}(z) + \sum_{k=1}^N \frac{z^{-k}}{\Gamma(\beta - \alpha k)}\bigr\|
\le C \|z\|^{-(N + 1)}$. -/
theorem exists_norm_mittagLeffler_add_sum_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (β : ℂ)
    {δ : ℝ} (hδ : δ < (1 - α / 2) * π) (N : ℕ) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |(-z).arg| ≤ δ →
      ‖Complex.mittagLeffler (α : ℂ) β z +
          ∑ k ∈ Finset.Icc 1 N, z ^ (-(k : ℤ)) / Complex.Gamma (β - (α : ℂ) * k)‖ ≤
        C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) := by
  let r_mid : ℝ := (π * α / 2 + min π (π * α)) / 2
  have hr_mid_gt : π * α / 2 < r_mid := by
    dsimp only [r_mid]
    linarith [lt_min (by nlinarith [Real.pi_pos] : π * α / 2 < π)
      (by nlinarith [Real.pi_pos] : π * α / 2 < π * α)]
  have hr_mid_lt : r_mid < min π (π * α) := by
    dsimp only [r_mid]
    linarith [lt_min (by nlinarith [Real.pi_pos] : π * α / 2 < π)
      (by nlinarith [Real.pi_pos] : π * α / 2 < π * α)]
  let r : ℝ := min (π - δ) r_mid
  have hr₁ : π * α / 2 < r := lt_min (by linarith) hr_mid_gt
  have hr₂ : r < min π (π * α) := (min_le_right _ _).trans_lt hr_mid_lt
  obtain ⟨C, hC, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα0 (β - (α : ℂ) * N) hr₁ hr₂
  refine ⟨C, hC, fun z hz harg ↦ ?_⟩
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα0
  rw [mittagLeffler_eq_neg_sum_add_pow_neg_mul hα_re β hz N, neg_add_cancel_comm, norm_mul,
    norm_zpow]
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have harg_z : r ≤ |z.arg| := by
    have hsum := abs_arg_neg_add_abs_arg hz
    exact (min_le_left _ _).trans (by linarith)
  have hml := (hbd z harg_z).trans
    (div_le_div_of_nonneg_left hC.le hz_norm (by linarith))
  have hpow_le : ‖z‖ ^ (-(N : ℤ)) * (C / ‖z‖) = C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_intCast ‖z‖ (-(N : ℤ)), Int.cast_neg, Int.cast_natCast, div_eq_mul_inv,
      ← Real.rpow_neg_one, ← mul_assoc, mul_comm (‖z‖ ^ (-(N : ℝ))) C, mul_assoc,
      ← Real.rpow_add hz_norm]
    congr 2; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hml (zpow_nonneg (norm_nonneg z) _)).trans_eq hpow_le

/-- Literal $O(\|z\|^{-N})$ form of Erdélyi 18.1(22) (`\label{ML_t->inf}`, Eq. 70) for $\|z\| \ge 1$
and $|\arg(-z)| \le \delta < (1 - \alpha / 2)\pi$. -/
theorem exists_norm_mittagLeffler_add_sum_le_pow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (β : ℂ)
    {δ : ℝ} (hδ : δ < (1 - α / 2) * π) (N : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |(-z).arg| ≤ δ →
      ‖Complex.mittagLeffler (α : ℂ) β z +
          ∑ k ∈ Finset.Icc 1 N, z ^ (-(k : ℤ)) / Complex.Gamma (β - (α : ℂ) * k)‖ ≤
        C * ‖z‖ ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLeffler_add_sum_le hα0 hα2 β hδ N
  refine ⟨C, hC, fun z hz1 harg ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
  refine (hbd z hz_ne harg).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le hz1 (by push_cast; linarith)

/-! ### 2. Section 4.1 Consistency Test: Large-$t$ Asymptotics of $G_{m/n}(t)$ and $G_{1/3}(t)$ -/

private lemma one_div_complex_Gamma_neg_nat (k : ℕ) :
    (1 : ℂ) / Complex.Gamma (-(k : ℂ)) = 0 := by
  rw [Complex.Gamma_neg_nat_eq_zero, div_zero]

private lemma sum_inv_pow_div_derivative_rabotnovPoly_closed {n m : ℕ} {r : Fin n → ℂ}
    (hm : 0 < m) (hmn : m < n) (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 * (n - m) + 1 →
      ∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
        (if j = 1 then -1 else 0) +
          (if j = n - m + 1 then (Real.Gamma (1 + (m : ℝ) / n) : ℂ) else 0) +
          (if j = n + 1 then 1 else 0) +
          (if j = 2 * (n - m) + 1 then -((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) else 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hj_ub
    set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
    let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
    have hq_pos : 1 ≤ n - m := by omega
    by_cases hj_eq1 : j = 1
    · have h1 := sum_inv_div_derivative_rabotnovPoly hmn hr
      rw [hj_eq1]
      simp_rw [pow_one]
      rw [h1]
      split_ifs <;> first | (exfalso; omega) | ring
    · by_cases hj_le_q : j ≤ n - m
      · have h0 := sum_inv_pow_div_derivative_rabotnovPoly_eq_zero hmn hr (by omega) hj_le_q
        rw [h0]
        split_ifs <;> first | (exfalso; omega) | ring
      · by_cases hj_eq_q1 : j = n - m + 1
        · have hlead := sum_inv_pow_div_derivative_rabotnovPoly_lead hm hmn hr
          rw [hj_eq_q1, hlead]
          split_ifs <;> first | (exfalso; omega) | ring
        · have hj_ge_q2 : n - m + 2 ≤ j := by omega
          have hjm_ge2 : 2 ≤ j - (n - m) := by omega
          have hjm_le : j - (n - m) ≤ n - m + 1 := by omega
          have hjm_lt : j - (n - m) < j := by omega
          have ih_m := ih (j - (n - m)) hjm_lt (by omega) (by omega)
          by_cases hj_le_n : j ≤ n
          · have hsplit : ∀ k : Fin n, ((r k) ^ j)⁻¹ / d k =
                -((r k) ^ (n - j) / d k) - γ * (((r k) ^ (j - (n - m)))⁻¹ / d k) := fun k ↦ by
              have hrk := ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k)
              have hrkj : (r k) ^ j ≠ 0 := pow_ne_zero j hrk
              have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
              have hinv : ((r k) ^ j)⁻¹ = -(r k) ^ (n - j) - γ * ((r k) ^ (j - (n - m)))⁻¹ := by
                have hp1 : (r k) ^ (n - j) * (r k) ^ j = (r k) ^ n := by
                  rw [← pow_add, Nat.sub_add_cancel hj_le_n]
                have hp2 : ((r k) ^ (j - (n - m)))⁻¹ * (r k) ^ j = (r k) ^ (n - m) := by
                  have hj_add : j = (j - (n - m)) + (n - m) := by omega
                  nth_rw 2 [hj_add]
                  rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hrk), one_mul]
                apply mul_right_cancel₀ hrkj
                rw [inv_mul_cancel₀ hrkj, sub_mul, neg_mul, mul_assoc, hp1, hp2]
                linear_combination hroot
              rw [hinv]; ring
            change ∑ k : Fin n, ((r k) ^ j)⁻¹ / d k = _
            simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
            dsimp only [d]
            rw [sum_pow_div_derivative_eq_zero hr (j := n - j) (by omega), neg_zero, zero_sub,
              ih_m]
            have hite1 : (if j - (n - m) = 1 then (-1 : ℂ) else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hite2 : (if j - (n - m) = n - m + 1 then γ else 0) =
                if j = 2 * (n - m) + 1 then γ else 0 := by
              congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            have hite3 : (if j - (n - m) = n + 1 then (1 : ℂ) else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hite4 : (if j - (n - m) = 2 * (n - m) + 1 then -γ ^ 2 else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            rw [hite1, hite2, hite3, hite4]
            split_ifs <;> first | (exfalso; omega) | ring
          · have hj_gt_n : n < j := by omega
            have hjn_lt : j - n < j := by omega
            have hjn_le : j - n ≤ n - m + 1 := by omega
            have ih_n := ih (j - n) hjn_lt (by omega) (by omega)
            have hsplit : ∀ k : Fin n, ((r k) ^ j)⁻¹ / d k =
                -(((r k) ^ (j - n))⁻¹ / d k) - γ * (((r k) ^ (j - (n - m)))⁻¹ / d k) :=
              fun k ↦ by
                have hrk := ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k)
                have hrkj : (r k) ^ j ≠ 0 := pow_ne_zero j hrk
                have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
                have hinv : ((r k) ^ j)⁻¹ =
                    -((r k) ^ (j - n))⁻¹ - γ * ((r k) ^ (j - (n - m)))⁻¹ := by
                  have hp1 : ((r k) ^ (j - n))⁻¹ * (r k) ^ j = (r k) ^ n := by
                    have hj_add : j = (j - n) + n := by omega
                    nth_rw 2 [hj_add]
                    rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hrk), one_mul]
                  have hp2 : ((r k) ^ (j - (n - m)))⁻¹ * (r k) ^ j = (r k) ^ (n - m) := by
                    have hj_add : j = (j - (n - m)) + (n - m) := by omega
                    nth_rw 2 [hj_add]
                    rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hrk), one_mul]
                  apply mul_right_cancel₀ hrkj
                  rw [inv_mul_cancel₀ hrkj, sub_mul, neg_mul, mul_assoc, hp1, hp2]
                  linear_combination hroot
                rw [hinv]; ring
            change ∑ k : Fin n, ((r k) ^ j)⁻¹ / d k = _
            simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
            dsimp only [d]
            rw [ih_n, ih_m]
            have hjn_1 : (if j - n = 1 then (-1 : ℂ) else 0) = if j = n + 1 then -1 else 0 := by
              congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            have hjn_q1 : (if j - n = n - m + 1 then γ else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hjn_n1 : (if j - n = n + 1 then (1 : ℂ) else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hjn_2q1 : (if j - n = 2 * (n - m) + 1 then -γ ^ 2 else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hjm_1 : (if j - (n - m) = 1 then (-1 : ℂ) else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hjm_q1 : (if j - (n - m) = n - m + 1 then γ else 0) =
                if j = 2 * (n - m) + 1 then γ else 0 := by
              congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            have hjm_n1 : (if j - (n - m) = n + 1 then (1 : ℂ) else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            have hjm_2q1 : (if j - (n - m) = 2 * (n - m) + 1 then -γ ^ 2 else 0) = 0 := by
              split_ifs <;> first | (exfalso; omega) | rfl
            rw [hjn_1, hjn_q1, hjn_n1, hjn_2q1, hjm_1, hjm_q1, hjm_n1, hjm_2q1]
            split_ifs <;> ring

private lemma sum_inv_pow_div_gamma_eq {n m : ℕ} {r : Fin n → ℂ} (hm : 0 < m) (hmn : m < n)
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) (N : ℕ) (hN : N ≤ 2 * (n - m) + 1) :
    (∑ j ∈ Finset.Icc 1 N,
        (∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
          Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) =
      (if n - m + 1 ≤ N then
        (Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
          Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n)) else 0) +
      (if 2 * (n - m) + 1 ≤ N then
        -((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
          Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n)) else 0) := by
  have hn_pos : 0 < n := hm.trans hmn
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      (∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
        Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) =
      (if j = n - m + 1 then
        (Real.Gamma (1 + (m : ℝ) / n) : ℂ) / Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))
      else 0) +
      (if j = 2 * (n - m) + 1 then
        -((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) / Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))
      else 0) := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    rw [sum_inv_pow_div_derivative_rabotnovPoly_closed hm hmn hr j hj_mem.1 (hj_mem.2.trans hN)]
    have hg1 : (if j = 1 then (-1 : ℂ) else 0) /
        Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) = 0 := by
      split_ifs with h
      · rw [h, Nat.cast_one, sub_self, neg_div, Complex.Gamma_zero, div_zero, neg_zero]
      · exact zero_div _
    have hgn1 : (if j = n + 1 then (1 : ℂ) else 0) /
        Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) = 0 := by
      split_ifs with h
      · have heq : 1 / (n : ℂ) - ((j : ℂ) / n) = -(1 : ℕ) := by
          rw [h]; push_cast; field_simp [hn_c]; ring
        rw [heq, one_div_complex_Gamma_neg_nat 1]
      · exact zero_div _
    rw [add_div, add_div, add_div, hg1, hgn1, zero_add, add_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
    by_cases h1 : n - m + 1 ≤ N
    · simp [h1, show 1 ≤ n - m + 1 by omega]
    · simp [h1]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
    by_cases h2 : 2 * (n - m) + 1 ≤ N
    · simp [h2, show 1 ≤ 2 * (n - m) + 1 by omega]
    · simp [h2]

private lemma relaxationRational_ml_asymptotic_split (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) (N : ℕ) (hN : N ≤ 2 * (n - m) + 1) :
    ∃ C > 0, ∀ t ≥ τ,
      ‖(relaxationRational μ τ n m r t).re -
          (μ * (((if n - m + 1 ≤ N then (m : ℝ) / n * (1 - (m : ℝ) / n) *
              (t / τ) ^ ((m : ℝ) / n - 2) else 0) +
            (if 2 * (n - m) + 1 ≤ N then
              Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
                (t / τ) ^ (2 * ((m : ℝ) / n) - 3) else 0))))‖ ≤
        C * (t / τ) ^ (-((N + n : ℕ) : ℝ) / n) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn_lt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1n_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr hn_pos
  have h1n_lt2 : (1 / (n : ℝ)) < 2 := (div_le_one hn_pos).mpr (by exact_mod_cast hn) |>.trans_lt
    one_lt_two
  have hn_fin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |(-r k).arg|
  have hδ_lt : δ < (1 - 1 / (n : ℝ) / 2) * π := by
    rw [Finset.sup'_lt_iff]
    intro k _
    have hk := abs_arg_neg_lt_of_eval_rabotnovPoly_eq_zero hm hmn (hr.2.2.2 k)
    rwa [show 1 - 1 / (n : ℝ) / 2 = 1 - 1 / (2 * (n : ℝ)) by ring]
  obtain ⟨C₀, hC₀, hml_bd⟩ :=
    exists_norm_mittagLeffler_add_sum_le h1n_pos h1n_lt2 (1 / (n : ℂ)) hδ_lt N
  let S_r : ℝ := ∑ k : Fin n,
    (‖r k‖ ^ (-((N + 1 : ℕ) : ℝ)) / ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖)
  refine ⟨(|μ| + 1) * C₀ * (S_r + 1), by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hτ.trans_le ht
  have hu_pos : 0 < t / τ := div_pos ht_pos hτ
  have hu1 : 1 ≤ t / τ := (one_le_div hτ).mpr ht
  set u : ℝ := (t / τ) ^ (1 / (n : ℝ))
  have hu_pos' : 0 < u := Real.rpow_pos_of_pos hu_pos _
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos'.ne'
  have hpow_pre : ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ) - 1) = (u : ℂ) ^ (1 - (n : ℤ)) := by
    dsimp only [u]
    rw [show 1 / (n : ℂ) - 1 = ((1 / (n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hu_pos.le, ← Complex.ofReal_zpow, ← Real.rpow_intCast _ (1 - (n : ℤ)),
      ← Real.rpow_mul hu_pos.le]
    congr 2; push_cast; field_simp [hn_pos.ne']
  have hrk_ne : ∀ k : Fin n, r k ≠ 0 := fun k ↦
    ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k)
  let rem : Fin n → ℂ := fun k ↦
    Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * (u : ℂ)) +
      ∑ j ∈ Finset.Icc 1 N, (r k * (u : ℂ)) ^ (-(j : ℤ)) /
        Complex.Gamma (1 / (n : ℂ) - (1 / (n : ℂ)) * j)
  have hrem_bd : ∀ k : Fin n,
      ‖rem k‖ ≤ C₀ * (‖r k‖ ^ (-((N + 1 : ℕ) : ℝ)) * u ^ (-((N + 1 : ℕ) : ℝ))) := fun k ↦ by
    have hne : r k * (u : ℂ) ≠ 0 := mul_ne_zero (hrk_ne k) hu_ne
    have harg : |(-(r k * (u : ℂ))).arg| ≤ δ := by
      rw [show -(r k * (u : ℂ)) = (-r k) * (u : ℂ) by ring, arg_mul_pos_real hu_pos']
      exact Finset.le_sup' (fun k : Fin n ↦ |(-r k).arg|) (Finset.mem_univ k)
    have h := hml_bd (r k * (u : ℂ)) hne harg
    rw [show ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) by push_cast; rfl] at h
    refine h.trans_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos'.le,
      Real.mul_rpow (norm_nonneg _) hu_pos'.le]
  have hterm_eq : ∀ k : Fin n,
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * (u : ℂ)) =
        -(∑ j ∈ Finset.Icc 1 N, ((r k) ^ j)⁻¹ * (u : ℂ) ^ (-(j : ℤ)) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) + rem k := fun k ↦ by
    dsimp only [rem]
    have hsum_eq : ∑ j ∈ Finset.Icc 1 N, (r k * (u : ℂ)) ^ (-(j : ℤ)) /
          Complex.Gamma (1 / (n : ℂ) - (1 / (n : ℂ)) * j) =
        ∑ j ∈ Finset.Icc 1 N, ((r k) ^ j)⁻¹ * (u : ℂ) ^ (-(j : ℤ)) /
          Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_zpow, zpow_neg, zpow_natCast, one_div_mul_eq_div]
    rw [← hsum_eq]; ring
  let main_c : ℂ := ((μ : ℂ) * (u : ℂ) ^ (1 - (n : ℤ))) *
    (-(∑ j ∈ Finset.Icc 1 N, (u : ℂ) ^ (-(j : ℤ)) *
      ((∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
        Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)))))
  have hsub_eq : relaxationRational μ τ n m r t - main_c =
      (μ : ℂ) * (u : ℂ) ^ (1 - (n : ℤ)) *
        ∑ k : Fin n, rem k / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := by
    rw [relaxationRational_def, show ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ)) = (u : ℂ) by
      dsimp only [u]; rw [show 1 / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hu_pos.le], hpow_pre]
    simp_rw [hterm_eq, add_div, neg_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 N,
        (∑ k : Fin n, ((r k) ^ j)⁻¹ * (u : ℂ) ^ (-(j : ℤ)) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) =
        (u : ℂ) ^ (-(j : ℤ)) *
          ((∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) := fun j _ ↦ by
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hinner]; dsimp only [main_c]; ring
  have hmain_eq : main_c = ((μ * ((if n - m + 1 ≤ N then (m : ℝ) / n * (1 - (m : ℝ) / n) *
      (t / τ) ^ ((m : ℝ) / n - 2) else 0) +
      (if 2 * (n - m) + 1 ≤ N then
        Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
          (t / τ) ^ (2 * ((m : ℝ) / n) - 3) else 0)) : ℝ) : ℂ) := by
    dsimp only [main_c]
    have hsplit_sum :
        (∑ j ∈ Finset.Icc 1 N, (u : ℂ) ^ (-(j : ℤ)) *
          ((∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)))) =
        (if n - m + 1 ≤ N then (u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ)) *
          ((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
            Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n))) else 0) +
        (if 2 * (n - m) + 1 ≤ N then (u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ)) *
          (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
            Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n))) else 0) := by
      have hterm_j : ∀ j ∈ Finset.Icc 1 N,
          (u : ℂ) ^ (-(j : ℤ)) *
            ((∑ k : Fin n, ((r k) ^ j)⁻¹ /
                (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) /
              Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) =
          (if j = n - m + 1 then (u : ℂ) ^ (-(j : ℤ)) *
            ((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
              Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) else 0) +
          (if j = 2 * (n - m) + 1 then (u : ℂ) ^ (-(j : ℤ)) *
            (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
              Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n))) else 0) := fun j hj ↦ by
        have hj_mem := Finset.mem_Icc.mp hj
        rw [sum_inv_pow_div_derivative_rabotnovPoly_closed hm hmn hr j hj_mem.1 (hj_mem.2.trans hN)]
        have hg1 : (if j = 1 then (-1 : ℂ) else 0) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) = 0 := by
          split_ifs with h
          · subst h; rw [Nat.cast_one, sub_self, Complex.Gamma_zero, div_zero]
          · exact zero_div _
        have hgn1 : (if j = n + 1 then (1 : ℂ) else 0) /
            Complex.Gamma (1 / (n : ℂ) - ((j : ℂ) / n)) = 0 := by
          split_ifs with h
          · subst h
            rw [show 1 / (n : ℂ) - (((n + 1 : ℕ) : ℂ) / n) = -(1 : ℕ) by
              push_cast; field_simp [hn_c_ne]; ring, one_div_complex_Gamma_neg_nat 1]
          · exact zero_div _
        rw [add_div, add_div, add_div, hg1, hgn1, zero_add, add_zero, mul_add]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm_j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite_eq']
        simp only [Finset.mem_Icc]
        by_cases h1 : n - m + 1 ≤ N <;> simp [h1, show 1 ≤ n - m + 1 by omega]
      · rw [Finset.sum_ite_eq']
        simp only [Finset.mem_Icc]
        by_cases h2 : 2 * (n - m) + 1 ≤ N <;> simp [h2, show 1 ≤ 2 * (n - m) + 1 by omega]
    rw [hsplit_sum]
    have hpow1 : (u : ℂ) ^ (1 - (n : ℤ)) * (u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ)) =
        (((t / τ) ^ ((m : ℝ) / n - 2) : ℝ) : ℂ) := by
      dsimp only [u]
      rw [← zpow_add₀ hu_ne, ← Complex.ofReal_zpow, ← Real.rpow_intCast _ _,
        ← Real.rpow_mul hu_pos.le]
      congr 2; rw [Nat.cast_add, Nat.cast_sub hmn.le, Nat.cast_one]
      push_cast; field_simp [hn_pos.ne']; ring
    have hpow2 : (u : ℂ) ^ (1 - (n : ℤ)) * (u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ)) =
        (((t / τ) ^ (2 * ((m : ℝ) / n) - 3) : ℝ) : ℂ) := by
      dsimp only [u]
      rw [← zpow_add₀ hu_ne, ← Complex.ofReal_zpow, ← Real.rpow_intCast _ _,
        ← Real.rpow_mul hu_pos.le]
      congr 2; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_ofNat, Nat.cast_one]
      push_cast; field_simp [hn_pos.ne']; ring
    have hcoeff1 : -((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
        Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n))) =
        (((m : ℝ) / n * (1 - (m : ℝ) / n) : ℝ) : ℂ) := by
      have harg1 : 1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n) =
          ((((m : ℝ) / n - 1 : ℝ) : ℂ)) := by
        rw [Nat.cast_add, Nat.cast_sub hmn.le, Nat.cast_one]
        push_cast; field_simp [hn_c_ne]; ring
      rw [harg1, Complex.Gamma_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← neg_div,
        add_comm (1 : ℝ) ((m : ℝ) / n),
        neg_gamma_add_one_div_gamma_sub_one (div_pos hm_pos hn_pos)
          ((div_lt_one hn_pos).mpr hmn_lt)]
    have hcoeff2 : -(-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
        Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n))) =
        ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) : ℝ) : ℂ) := by
      have harg2 : 1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n) =
          (((2 * ((m : ℝ) / n) - 2 : ℝ) : ℂ)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_ofNat, Nat.cast_one]
        push_cast; field_simp [hn_c_ne]; ring
      rw [harg2, Complex.Gamma_ofReal, neg_div, neg_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_div]
    have hterm1 : (if n - m + 1 ≤ N then (u : ℂ) ^ (1 - (n : ℤ)) *
        -((u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ)) * ((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
          Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n)))) else 0) =
        (if n - m + 1 ≤ N then (((m : ℝ) / n * (1 - (m : ℝ) / n) *
          (t / τ) ^ ((m : ℝ) / n - 2) : ℝ) : ℂ) else 0) := by
      split_ifs with h1
      · calc (u : ℂ) ^ (1 - (n : ℤ)) * -((u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ)) *
              ((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
                Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n))))
            = ((u : ℂ) ^ (1 - (n : ℤ)) * (u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ))) *
                (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
                  Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n)))) := by ring
          _ = (((t / τ) ^ ((m : ℝ) / n - 2) : ℝ) : ℂ) *
                (((m : ℝ) / n * (1 - (m : ℝ) / n) : ℝ) : ℂ) := by rw [hpow1, hcoeff1]
          _ = _ := by push_cast; ring
      · rfl
    have hterm2 : (if 2 * (n - m) + 1 ≤ N then (u : ℂ) ^ (1 - (n : ℤ)) *
        -((u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ)) *
          (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
            Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n)))) else 0) =
        (if 2 * (n - m) + 1 ≤ N then
          ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
            (t / τ) ^ (2 * ((m : ℝ) / n) - 3) : ℝ) : ℂ) else 0) := by
      split_ifs with h2
      · calc (u : ℂ) ^ (1 - (n : ℤ)) * -((u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ)) *
              (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
                Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n))))
            = ((u : ℂ) ^ (1 - (n : ℤ)) * (u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ))) *
                (-(-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
                  Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n)))) := by ring
          _ = (((t / τ) ^ (2 * ((m : ℝ) / n) - 3) : ℝ) : ℂ) *
                ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
                  Real.Gamma (2 * ((m : ℝ) / n) - 2) : ℝ) : ℂ) := by rw [hpow2, hcoeff2]
          _ = _ := by push_cast; ring
      · rfl
    have hterm1' : -((u : ℂ) ^ (1 - (n : ℤ)) *
        (if n - m + 1 ≤ N then (u : ℂ) ^ (-((n - m + 1 : ℕ) : ℤ)) *
          ((Real.Gamma (1 + (m : ℝ) / n) : ℂ) /
            Complex.Gamma (1 / (n : ℂ) - (((n - m + 1 : ℕ) : ℂ) / n))) else 0)) =
        (if n - m + 1 ≤ N then (((m : ℝ) / n * (1 - (m : ℝ) / n) *
          (t / τ) ^ ((m : ℝ) / n - 2) : ℝ) : ℂ) else 0) := by
      rw [← hterm1]; split_ifs <;> ring
    have hterm2' : -((u : ℂ) ^ (1 - (n : ℤ)) *
        (if 2 * (n - m) + 1 ≤ N then (u : ℂ) ^ (-((2 * (n - m) + 1 : ℕ) : ℤ)) *
          (-((Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2) /
            Complex.Gamma (1 / (n : ℂ) - (((2 * (n - m) + 1 : ℕ) : ℂ) / n))) else 0)) =
        (if 2 * (n - m) + 1 ≤ N then
          ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
            (t / τ) ^ (2 * ((m : ℝ) / n) - 3) : ℝ) : ℂ) else 0) := by
      rw [← hterm2]; split_ifs <;> ring
    calc (μ : ℂ) * (u : ℂ) ^ (1 - (n : ℤ)) * -((if n - m + 1 ≤ N then _ else 0) +
            (if 2 * (n - m) + 1 ≤ N then _ else 0))
        = (μ : ℂ) * (-((u : ℂ) ^ (1 - (n : ℤ)) * (if n - m + 1 ≤ N then _ else 0)) +
            -((u : ℂ) ^ (1 - (n : ℤ)) * (if 2 * (n - m) + 1 ≤ N then _ else 0))) := by ring
      _ = (μ : ℂ) * ((if n - m + 1 ≤ N then (((m : ℝ) / n * (1 - (m : ℝ) / n) *
              (t / τ) ^ ((m : ℝ) / n - 2) : ℝ) : ℂ) else 0) +
            (if 2 * (n - m) + 1 ≤ N then
              ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
                (t / τ) ^ (2 * ((m : ℝ) / n) - 3) : ℝ) : ℂ) else 0)) := by
          rw [hterm1', hterm2']
      _ = _ := by
          by_cases h1 : n - m + 1 ≤ N <;> by_cases h2 : 2 * (n - m) + 1 ≤ N <;>
            simp [h1, h2]
  have hre_sub : (relaxationRational μ τ n m r t).re -
      (μ * (((if n - m + 1 ≤ N then (m : ℝ) / n * (1 - (m : ℝ) / n) *
          (t / τ) ^ ((m : ℝ) / n - 2) else 0) +
        (if 2 * (n - m) + 1 ≤ N then
          Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 2) *
            (t / τ) ^ (2 * ((m : ℝ) / n) - 3) else 0)))) =
      (relaxationRational μ τ n m r t - main_c).re := by
    rw [Complex.sub_re, hmain_eq, Complex.ofReal_re]
  rw [hre_sub, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsub_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow,
    Complex.norm_real, Real.norm_of_nonneg hu_pos'.le]
  have hsum_bd : ‖∑ k : Fin n, rem k / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ ≤
      C₀ * S_r * u ^ (-((N + 1 : ℕ) : ℝ)) := by
    calc ‖∑ k : Fin n, rem k / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖
        ≤ ∑ k : Fin n, ‖rem k / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin n, C₀ * u ^ (-((N + 1 : ℕ) : ℝ)) *
            (‖r k‖ ^ (-((N + 1 : ℕ) : ℝ)) /
              ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_div]
          have hd_nn : 0 ≤ ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ := norm_nonneg _
          exact (div_le_div_of_nonneg_right (hrem_bd k) hd_nn).trans_eq (by ring)
      _ = C₀ * S_r * u ^ (-((N + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]; dsimp only [S_r]; ring
  have hupow : u ^ (1 - (n : ℤ)) * u ^ (-((N + 1 : ℕ) : ℝ)) =
      (t / τ) ^ (-((N + n : ℕ) : ℝ) / n) := by
    dsimp only [u]
    rw [← Real.rpow_intCast _ (1 - (n : ℤ)), ← Real.rpow_add hu_pos', ← Real.rpow_mul hu_pos.le]
    congr 1; push_cast; field_simp [hn_pos.ne']; ring
  calc |μ| * u ^ (1 - (n : ℤ)) *
        ‖∑ k : Fin n, rem k / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖
      ≤ |μ| * u ^ (1 - (n : ℤ)) * (C₀ * S_r * u ^ (-((N + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = |μ| * C₀ * S_r * (t / τ) ^ (-((N + n : ℕ) : ℝ) / n) := by
        rw [← hupow]; ring
    _ ≤ (|μ| + 1) * C₀ * (S_r + 1) * (t / τ) ^ (-((N + n : ℕ) : ℝ) / n) := by
        have hSr : 0 ≤ S_r := Finset.sum_nonneg fun _ _ ↦ by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg μ, hC₀, hSr]) (by positivity)

/-- Leading large-time Big-$O$ asymptotic test for `relaxationRational`: for $\mu \in \mathbb{R}$,
$\tau > 0$, $0 < m < n$, and any `IsRootEnumeration (rabotnovPoly n m) n r`,
$\mathrm{Re}\,G_{m/n}(t) - \mu \frac{m}{n}\bigl(1 - \frac{m}{n}\bigr)(t/\tau)^{m/n - 2} =
O\bigl((t / \tau)^{m/n - 2 - 1/n}\bigr)$ as $t \to +\infty$. -/
theorem isBigO_relaxationRational_sub_atTop (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m)
    (hmn : m < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re -
        μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2)) =O[atTop]
      fun t ↦ (t / τ) ^ ((m : ℝ) / n - 2 - 1 / n) := by
  obtain ⟨C, hC, hbd⟩ :=
    relaxationRational_ml_asymptotic_split μ hτ hm hmn hr (n - m + 1) (by omega)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop τ] with t ht
  have ht_pos : 0 < t := hτ.trans_le ht
  have hu_pos : 0 < t / τ := div_pos ht_pos hτ
  have hexp : -((n - m + 1 + n : ℕ) : ℝ) / n = (m : ℝ) / n - 2 - 1 / n := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hmn.le, Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm.trans hmn)).ne'
    field_simp [hn_ne]; ring
  have h1 := hbd t ht
  simp only [le_refl, ↓reduceIte, show ¬ 2 * (n - m) + 1 ≤ n - m + 1 by omega, add_zero] at h1
  rw [hexp] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
  refine le_trans (le_of_eq ?_) h1
  congr 2; ring

/-- Unconditional large-time asymptotic equivalence derived directly from the Mittag-Leffler series
of $G_{m/n}(t)$ (`\label{ML_t->inf}` consistency test): for $\mu \ne 0$, $\tau > 0$, $0 < m < n$,
$\mathrm{Re}\,G_{m/n}(t) \sim \mu \frac{m}{n}\bigl(1 - \frac{m}{n}\bigr)(t/\tau)^{m/n - 2}$
as $t \to +\infty$. -/
theorem isEquivalent_relaxationRational_atTop {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re) ~[atTop]
      fun t ↦ μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_ne : μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hμ (div_pos hm_pos hn_pos).ne') ?_
    exact (sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hmn))).ne'
  rw [IsEquivalent]
  refine (isBigO_relaxationRational_sub_atTop μ hτ hm hmn hr).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    have hpu : (t / τ) ^ ((m : ℝ) / n - 2) ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne'
    exact absurd h0 (mul_ne_zero hc_ne hpu))]
  have hlim : Tendsto (fun t : ℝ ↦ (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n))⁻¹ *
      (t / τ) ^ (-(1 / (n : ℝ)))) atTop (𝓝 0) := by
    have ht_inv : Tendsto (fun t : ℝ ↦ (t / τ) ^ (-(1 / (n : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hn_pos)).comp (tendsto_id.atTop_div_const hτ)
    simpa only [mul_zero] using ht_inv.const_mul _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hu_pos : 0 < t / τ := div_pos ht hτ
  have hp1 : (t / τ) ^ (-(1 / (n : ℝ))) * (t / τ) ^ ((m : ℝ) / n - 2) =
      (t / τ) ^ ((m : ℝ) / n - 2 - 1 / n) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  rw [eq_div_iff (mul_ne_zero hc_ne (Real.rpow_pos_of_pos hu_pos _).ne')]
  calc (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n))⁻¹ * (t / τ) ^ (-(1 / (n : ℝ))) *
        (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2))
      = ((μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n))⁻¹ *
          (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
          ((t / τ) ^ (-(1 / (n : ℝ))) * (t / τ) ^ ((m : ℝ) / n - 2)) := by ring
    _ = (t / τ) ^ ((m : ℝ) / n - 2 - 1 / n) := by rw [inv_mul_cancel₀ hc_ne, one_mul, hp1]

/-- Second-order large-time Big-$O$ consistency test for `relaxationRational`: for $0 < m < n$
with $2 m \ne n$, $\mu \in \mathbb{R}$, and $\tau > 0$,
$\mathrm{Re}\,G_{m/n}(t) - \mu\bigl(\frac{m}{n}\bigl(1 - \frac{m}{n}\bigr)(t/\tau)^{m/n - 2} -
2\bigl(1 - \frac{m}{n}\bigr)\frac{\Gamma(1 + m/n)^2}{\Gamma(2m/n - 1)}(t/\tau)^{2m/n - 3}\bigr)
= O\bigl((t/\tau)^{2m/n - 3 - 1/n}\bigr)$ as $t \to +\infty$, confirming the repaired sign and
factor of `\label{G_a(t)_t->inf_general}` (Eq. 68). -/
theorem isBigO_relaxationRational_sub_second_atTop (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) (h2mn : 2 * m ≠ n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re -
        (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2) +
          (-2 * μ * (1 - (m : ℝ) / n) * Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (2 * ((m : ℝ) / n) - 1)) * (t / τ) ^ (2 * ((m : ℝ) / n) - 3))) =O[atTop]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n) - 3 - 1 / n) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα0 : 0 < (m : ℝ) / n := div_pos hm_pos hn_pos
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hmn)
  have hα_half : (m : ℝ) / n ≠ 1 / 2 := fun h ↦ by
    apply h2mn
    have heq : (2 : ℝ) * m = n := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne] at h; linarith
    exact_mod_cast heq
  have hcoeff := andradeSecondLargeTimeCoeff_eq μ hα0 hα1 hα_half
  obtain ⟨C, hC, hbd⟩ :=
    relaxationRational_ml_asymptotic_split μ hτ hm hmn hr (2 * (n - m) + 1) le_rfl
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop τ] with t ht
  have ht_pos : 0 < t := hτ.trans_le ht
  have hu_pos : 0 < t / τ := div_pos ht_pos hτ
  have hexp : -((2 * (n - m) + 1 + n : ℕ) : ℝ) / n = 2 * ((m : ℝ) / n) - 3 - 1 / n := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_ofNat, Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hn_ne]; ring
  have h1 := hbd t ht
  simp only [show n - m + 1 ≤ 2 * (n - m) + 1 by omega, ↓reduceIte, le_refl] at h1
  rw [hexp] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
  refine le_trans (le_of_eq ?_) h1
  congr 2; rw [← hcoeff]; ring

/-- Specialization of `isEquivalent_relaxationRational_atTop` to `relaxationOneThirdR`: for
$\mu \ne 0$, $\tau > 0$, and any root enumeration $r$ of $p_{3,1}$,
$\mathrm{Re}\,G_{1/3}^{\mathrm{R}}(t) \sim \frac{2}{9}\mu(t/\tau)^{-5/3}$ as $t \to +\infty$. -/
theorem isEquivalent_relaxationOneThirdR_atTop {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ)
    {r : Fin 3 → ℂ} (hr : IsRootEnumeration (rabotnovPoly 3 1) 3 r) :
    (fun t ↦ (relaxationOneThirdR μ τ r t).re) ~[atTop]
      fun t ↦ (2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) := by
  have heq_fun : (fun t ↦ (relaxationOneThirdR μ τ r t).re) =
      fun t ↦ (relaxationRational μ τ 3 1 r t).re :=
    funext fun t ↦ congrArg Complex.re (relaxationOneThirdR_eq_relaxationRational μ τ r t)
  rw [heq_fun]
  refine (isEquivalent_relaxationRational_atTop hμ hτ zero_lt_one (by decide) hr).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  push_cast; rw [show (1 : ℝ) / 3 - 2 = -(5 / 3 : ℝ) by norm_num]; ring

/-- Unconditional large-time asymptotic equivalence of `relaxationOneThirdMR` via the Rabotnov
equivalence $G_{1/3}^{\mathrm{MR}} = G_{1/3}^{\mathrm{R}}$ on $(0, \infty)$: for $\mu \ne 0$ and
$\tau > 0$,
$\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t) \sim \frac{2}{9}\mu(t/\tau)^{-5/3}$ as $t \to +\infty$. -/
theorem isEquivalent_relaxationOneThirdMR_atTop {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) :
    (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) ~[atTop]
      fun t ↦ (2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have heq := eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr
  refine (isEquivalent_relaxationOneThirdR_atTop hμ hτ hr).congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (congrArg Complex.re (heq ht)).symm

/-- Second-order large-time Big-$O$ confirmation for `relaxationOneThirdMR`: for
$\mu \in \mathbb{R}$ and $\tau > 0$,
$\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t) - \bigl(\frac{2}{9}\mu(t/\tau)^{-5/3} -
\frac{4}{3}\mu\frac{\Gamma(4/3)^2}{\Gamma(-1/3)}(t/\tau)^{-7/3}\bigr) =
O\bigl((t/\tau)^{-8/3}\bigr)$ as $t \to +\infty$, confirming the repaired second-order term of
`\label{G_a(t)_t->inf_general}` at $\alpha = 1/3$. -/
theorem isBigO_relaxationOneThirdMR_sub_second_atTop (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        ((2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) -
          ((4 / 3) * μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ))) *
            (t / τ) ^ (-(7 / 3 : ℝ)))) =O[atTop]
      fun t ↦ (t / τ) ^ (-(8 / 3 : ℝ)) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have heq := eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr
  have h2 := isBigO_relaxationRational_sub_second_atTop μ hτ zero_lt_one (n := 3) (m := 1)
    (by decide) (by decide) hr
  refine h2.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [congrArg Complex.re (heq ht), relaxationOneThirdR_eq_relaxationRational]
    push_cast
    rw [show (1 : ℝ) / 3 - 2 = -(5 / 3 : ℝ) by norm_num,
      show 2 * ((1 : ℝ) / 3) - 3 = -(7 / 3 : ℝ) by norm_num,
      show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
      show 2 * ((1 : ℝ) / 3) - 1 = -(1 / 3 : ℝ) by norm_num]
    ring
  · filter_upwards with t
    push_cast
    rw [show 2 * ((1 : ℝ) / 3) - 3 - 1 / 3 = -(8 / 3 : ℝ) by norm_num]

/-! ### 3. Section 4.2 Consistency Test: Small-$t$ Expansions from the Mittag-Leffler Series -/

private lemma sum_pow_div_derivative_rabotnovPoly_closed {n m : ℕ} {r : Fin n → ℂ}
    (hm : 0 < m) (hmn : m < n) (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∀ j : ℕ, j ≤ min n (2 * m) →
      ∑ k : Fin n, (r k) ^ (n - 1 + j) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
        (if j = 0 then 1 else 0) +
          (if j = m then -(Real.Gamma (1 + (m : ℝ) / n) : ℂ) else 0) +
          (if j = 2 * m then (Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2 else 0) +
          (if j = n then -1 else 0) := by
  intro j hj_le
  set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  by_cases hj0 : j = 0
  · rw [hj0, add_zero, sum_pow_pred_div_derivative_eq_one (hm.trans hmn) hr]
    split_ifs <;> first | (exfalso; omega) | ring
  · by_cases hjm : j < m
    · rw [sum_pow_div_derivative_rabotnovPoly_eq_zero hmn hr (by omega) (by omega)]
      split_ifs <;> first | (exfalso; omega) | ring
    · by_cases hjeqm : j = m
      · have htop := sum_pow_div_derivative_rabotnovPoly_top hm hmn hr
        rw [show n + m - 1 = n - 1 + m by omega] at htop
        rw [hjeqm, htop]
        split_ifs <;> first | (exfalso; omega) | ring
      · have hj_ge_m1 : m + 1 ≤ j := by omega
        have hj_le_n : j ≤ n := hj_le.trans (min_le_left _ _)
        have hj_le_2m : j ≤ 2 * m := hj_le.trans (min_le_right _ _)
        have hsplit : ∀ k : Fin n, (r k) ^ (n - 1 + j) / d k =
            -γ * ((r k) ^ (n - 1 + (j - m)) / d k) - (r k) ^ (j - 1) / d k := fun k ↦ by
          have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
          have hzn : (r k) ^ n = -γ * (r k) ^ (n - m) - 1 := by linear_combination hroot
          have hp1 : (r k) ^ (n - 1 + j) = (r k) ^ (j - 1) * (r k) ^ n := by
            rw [← pow_add, show j - 1 + n = n - 1 + j by omega]
          have hp2 : (r k) ^ (j - 1) * (r k) ^ (n - m) = (r k) ^ (n - 1 + (j - m)) := by
            rw [← pow_add, show j - 1 + (n - m) = n - 1 + (j - m) by omega]
          rw [hp1, hzn]; linear_combination -γ * hp2 / d k
        change ∑ k : Fin n, (r k) ^ (n - 1 + j) / d k = _
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [d]
        have hlow := sum_pow_div_derivative_of_isRootEnumeration hr (j := j - 1) (by omega)
        have hmid : (∑ k : Fin n,
            (r k) ^ (n - 1 + (j - m)) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) =
            if j = 2 * m then -γ else 0 := by
          by_cases hj2m : j = 2 * m
          · simp only [hj2m, ↓reduceIte]
            rw [show n - 1 + (2 * m - m) = n + m - 1 by omega]
            exact sum_pow_div_derivative_rabotnovPoly_top hm hmn hr
          · simp only [hj2m, ↓reduceIte]
            exact sum_pow_div_derivative_rabotnovPoly_eq_zero hmn hr (by omega) (by omega)
        have hlow' : (if j - 1 = n - 1 then (1 : ℂ) else 0) = if j = n then 1 else 0 := by
          congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hmid, hlow, hlow']
        split_ifs <;> ring

private lemma relaxationRational_small_time_split (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) (K : ℕ) (hK : K ≤ min n (2 * m) + 1) :
    ∃ C > 0, ∀ t ∈ Ioc 0 τ,
      ‖(relaxationRational μ τ n m r t).re -
          μ * ((if 0 < K then 1 else 0) +
            (if m < K then -((t / τ) ^ ((m : ℝ) / n)) else 0) +
            (if 2 * m < K then Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
                Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) else 0) +
            (if n < K then -(t / τ) else 0))‖ ≤
        C * (t / τ) ^ ((K : ℝ) / n) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1n_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr hn_pos
  have hre : 0 < (1 / (n : ℂ)).re := by
    rw [show 1 / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact h1n_pos
  let R : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun k : Fin n ↦ ‖r k‖
  have hR_nn : 0 ≤ R := Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (norm_nonneg _)
  have hml_cont : Continuous (Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1)) :=
    (Complex.differentiable_mittagLeffler hre _).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hml_cont.continuousOn
  let S_k : ℝ := ∑ k : Fin n,
    (‖r k‖ ^ (n - 1 + K) / ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖)
  let C : ℝ := (|μ| + 1) * max M 1 * (S_k + 1)
  refine ⟨C, by positivity, fun t ht_mem ↦ ?_⟩
  have ht_pos : 0 < t := ht_mem.1
  have hu_pos : 0 < t / τ := div_pos ht_pos hτ
  have hu1 : t / τ ≤ 1 := (div_le_one hτ).mpr ht_mem.2
  set u : ℝ := (t / τ) ^ (1 / (n : ℝ))
  have hu_pos' : 0 < u := Real.rpow_pos_of_pos hu_pos _
  have hu_le1 : u ≤ 1 := Real.rpow_le_one hu_pos.le hu1 h1n_pos.le
  let main_c : ℂ := (μ : ℂ) *
    ((if 0 < K then 1 else 0) +
      (if m < K then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0) +
      (if 2 * m < K then ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
          Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ) else 0) +
      (if n < K then -((t / τ : ℝ) : ℂ) else 0))
  have hsum_j : ∀ j ∈ Finset.range K,
      ((u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1)) *
        (∑ k : Fin n, (r k) ^ (n - 1 + j) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) =
      (if j = 0 then (1 : ℂ) else 0) +
        (if j = m then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0) +
        (if j = 2 * m then ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ)
          else 0) +
        (if j = n then -((t / τ : ℝ) : ℂ) else 0) := fun j hj ↦ by
    have hj_lt : j ≤ min n (2 * m) := by rw [Finset.mem_range] at hj; omega
    rw [sum_pow_div_derivative_rabotnovPoly_closed hm hmn hr j hj_lt]
    have hun : ∀ a : ℕ, (u : ℂ) ^ a = (((t / τ) ^ ((a : ℝ) / n) : ℝ) : ℂ) := fun a ↦ by
      dsimp only [u]
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      congr 2; ring
    have hg_r : ∀ a : ℕ, Complex.Gamma (1 / (n : ℂ) * a + 1) =
        (Real.Gamma (1 + (a : ℝ) / n) : ℂ) := fun a ↦ by
      rw [show 1 / (n : ℂ) * a + 1 = ((1 + (a : ℝ) / n : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal]
    have h0 : (u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1) *
        (if j = 0 then (1 : ℂ) else 0) = if j = 0 then 1 else 0 := by
      split_ifs with h
      · rw [h]; simp
      · simp
    have hm' : (u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1) *
        (if j = m then -(Real.Gamma (1 + (m : ℝ) / n) : ℂ) else 0) =
        if j = m then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0 := by
      split_ifs with h
      · have hΓ : (Real.Gamma (1 + (m : ℝ) / n) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
        rw [h, hun m, hg_r m, mul_neg, div_mul_cancel₀ _ hΓ]
      · simp
    have h2m' : (u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1) *
        (if j = 2 * m then (Real.Gamma (1 + (m : ℝ) / n) : ℂ) ^ 2 else 0) =
        if j = 2 * m then ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ)
          else 0 := by
      split_ifs with h
      · rw [h, hun (2 * m), hg_r (2 * m), Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        push_cast; ring
      · simp
    have hn' : (u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1) *
        (if j = n then (-1 : ℂ) else 0) =
        if j = n then -((t / τ : ℝ) : ℂ) else 0 := by
      split_ifs with h
      · rw [h, hun n, div_self hn_pos.ne', Real.rpow_one, hg_r n, div_self hn_pos.ne',
          show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Complex.ofReal_one]
        ring
      · simp
    rw [mul_add, mul_add, mul_add, h0, hm', h2m', hn']
  have hmain_sum : (μ : ℂ) * ∑ j ∈ Finset.range K,
      ((u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1)) *
        (∑ k : Fin n, (r k) ^ (n - 1 + j) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) = main_c := by
    rw [Finset.sum_congr rfl hsum_j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hs0 : (∑ j ∈ Finset.range K, if j = 0 then (1 : ℂ) else 0) =
        if 0 < K then 1 else 0 := by
      rw [Finset.sum_ite_eq']; simp
    have hsm : (∑ j ∈ Finset.range K, if j = m then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0) =
        if m < K then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_ite_eq']; simp
    have hs2m : (∑ j ∈ Finset.range K, if j = 2 * m then
          ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n)) *
            (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ) else 0) =
        if 2 * m < K then
          ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n)) *
            (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_ite_eq']; simp
    have hsn : (∑ j ∈ Finset.range K, if j = n then -((t / τ : ℝ) : ℂ) else 0) =
        if n < K then -((t / τ : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [hs0, hsm, hs2m, hsn]
  have hdiff : relaxationRational μ τ n m r t - main_c =
      (μ : ℂ) * (u : ℂ) ^ K * ∑ k : Fin n,
        ((r k) ^ (n - 1 + K) *
          Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1) (r k * (u : ℂ))) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := by
    rw [relaxationRational_eq_sum_mittagLeffler_one μ hτ ht_pos hn hr, ← hmain_sum]
    change (μ : ℂ) * ∑ k : Fin n, (r k ^ (n - 1) *
        Complex.mittagLeffler (1 / (n : ℂ)) 1 (r k * (u : ℂ))) /
        (Polynomial.derivative (rabotnovPoly n m)).eval (r k) - _ = _
    have hsplit_k : ∀ k : Fin n,
        (r k ^ (n - 1) * Complex.mittagLeffler (1 / (n : ℂ)) 1 (r k * (u : ℂ))) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
        (∑ j ∈ Finset.range K, ((u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1)) *
          ((r k) ^ (n - 1 + j) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k))) +
        (u : ℂ) ^ K * (((r k) ^ (n - 1 + K) *
          Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1) (r k * (u : ℂ))) /
          (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) := fun k ↦ by
      rw [mittagLeffler_eq_sum_add_pow_mul hre 1 (r k * (u : ℂ)) K,
        mul_add, add_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, pow_add]; ring
      · rw [mul_pow, pow_add]; ring
    simp_rw [hsplit_k, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
    have hpull : ∀ j ∈ Finset.range K,
        (∑ k : Fin n, ((u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1)) *
          ((r k) ^ (n - 1 + j) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k))) =
        ((u : ℂ) ^ j / Complex.Gamma (1 / (n : ℂ) * j + 1)) *
          (∑ k : Fin n, (r k) ^ (n - 1 + j) /
            (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) :=
      fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]; ring
  have hre_sub : (relaxationRational μ τ n m r t).re -
      μ * ((if 0 < K then 1 else 0) +
        (if m < K then -((t / τ) ^ ((m : ℝ) / n)) else 0) +
        (if 2 * m < K then Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) else 0) +
        (if n < K then -(t / τ) else 0)) =
      (relaxationRational μ τ n m r t - main_c).re := by
    have hcoe : main_c = ((μ * ((if 0 < K then 1 else 0) +
        (if m < K then -((t / τ) ^ ((m : ℝ) / n)) else 0) +
        (if 2 * m < K then Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) else 0) +
        (if n < K then -(t / τ) else 0)) : ℝ) : ℂ) := by
      dsimp only [main_c]
      have h1 : (if 0 < K then (1 : ℂ) else 0) = ((if 0 < K then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        split_ifs <;> simp
      have h2 : (if m < K then -(((t / τ) ^ ((m : ℝ) / n) : ℝ) : ℂ) else 0) =
          ((if m < K then -((t / τ) ^ ((m : ℝ) / n)) else 0 : ℝ) : ℂ) := by
        split_ifs <;> simp
      have h3 : (if 2 * m < K then ((Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (1 + 2 * ((m : ℝ) / n)) * (t / τ) ^ (2 * ((m : ℝ) / n)) : ℝ) : ℂ) else 0) =
          ((if 2 * m < K then Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n))
              * (t / τ) ^ (2 * ((m : ℝ) / n)) else 0 : ℝ) : ℂ) := by
        split_ifs <;> simp
      have h4 : (if n < K then -((t / τ : ℝ) : ℂ) else 0) =
          ((if n < K then -(t / τ) else 0 : ℝ) : ℂ) := by
        split_ifs <;> simp
      rw [h1, h2, h3, h4]
      simp only [← Complex.ofReal_add, ← Complex.ofReal_mul]
    rw [Complex.sub_re, hcoe, Complex.ofReal_re]
  rw [hre_sub, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hu_pos'.le]
  have hsum_bd : ‖∑ k : Fin n, ((r k) ^ (n - 1 + K) *
        Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1) (r k * (u : ℂ))) /
        (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ ≤ max M 1 * S_k := by
    calc ‖∑ k : Fin n, _‖
        ≤ ∑ k : Fin n, ‖((r k) ^ (n - 1 + K) *
            Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1) (r k * (u : ℂ))) /
            (Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin n, max M 1 * (‖r k‖ ^ (n - 1 + K) /
            ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_div, norm_mul, norm_pow]
          have hmem : r k * (u : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hu_pos'.le]
            exact (mul_le_of_le_one_right (norm_nonneg _) hu_le1).trans
              (Finset.le_sup' (fun j : Fin n ↦ ‖r j‖) (Finset.mem_univ k))
          have hmk : ‖Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ) * K + 1) (r k * (u : ℂ))‖ ≤
              max M 1 := (hM _ hmem).trans (le_max_left _ _)
          have hd_nn : 0 ≤ ‖(Polynomial.derivative (rabotnovPoly n m)).eval (r k)‖ := norm_nonneg _
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmk
            (pow_nonneg (norm_nonneg _) _)) hd_nn).trans_eq (by ring)
      _ = max M 1 * S_k := (Finset.mul_sum _ _ _).symm
  have huk : u ^ K = (t / τ) ^ ((K : ℝ) / n) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; congr 1; ring
  rw [huk]
  calc |μ| * (t / τ) ^ ((K : ℝ) / n) * ‖∑ k : Fin n, _‖
      ≤ |μ| * (t / τ) ^ ((K : ℝ) / n) * (max M 1 * S_k) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = |μ| * max M 1 * S_k * (t / τ) ^ ((K : ℝ) / n) := by ring
    _ ≤ C * (t / τ) ^ ((K : ℝ) / n) := by
        dsimp only [C]
        have hSk : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg μ, le_max_right M 1, hSk])
          (by positivity)

/-- Small-time first-order Big-$O$ consistency test for `relaxationRational`: for
$\mu \in \mathbb{R}$, $\tau > 0$, $0 < m < n$, and any
`IsRootEnumeration (rabotnovPoly n m) n r`,
$\mathrm{Re}\,G_{m/n}(t) - \mu\bigl(1 - (t / \tau)^{m / n}\bigr) =
O\bigl((t / \tau)^{(m + 1) / n}\bigr)$ as $t \to 0^+$. -/
theorem isBigO_relaxationRational_sub_first_nhdsGT (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re -
        μ * (1 - (t / τ) ^ ((m : ℝ) / n))) =O[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (((m + 1 : ℕ) : ℝ) / n) := by
  obtain ⟨C, hC, hbd⟩ :=
    relaxationRational_small_time_split μ hτ hm hmn hr (m + 1) (by omega)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
  have hu_pos : 0 < t / τ := div_pos ht.1 hτ
  have h1 := hbd t ht
  simp only [Nat.succ_pos', ↓reduceIte, lt_add_one, show ¬ 2 * m < m + 1 by omega,
    show ¬ n < m + 1 by omega, add_zero] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
  refine le_trans (le_of_eq ?_) h1
  congr 2

/-- Small-time second-order Big-$O$ consistency test for `relaxationRational` when $2 m < n$:
$\mathrm{Re}\,G_{m/n}(t) - \mu\bigl(1 - (t/\tau)^{m/n} +
\frac{\Gamma(1 + m/n)^2}{\Gamma(1 + 2m/n)} (t/\tau)^{2m/n}\bigr) =
O\bigl((t/\tau)^{(2m + 1)/n}\bigr)$ as $t \to 0^+$, confirming the repaired denominator
$\Gamma(2\alpha + 1)$ of `\label{G_a(t)_t->0_general}` (Eq. 79). -/
theorem isBigO_relaxationRational_sub_second_nhdsGT (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ}
    (hm : 0 < m) (h2mn : 2 * m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re -
        μ * (1 - (t / τ) ^ ((m : ℝ) / n) +
          Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n)) *
            (t / τ) ^ (2 * ((m : ℝ) / n)))) =O[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := by
  have hmn : m < n := by omega
  obtain ⟨C, hC, hbd⟩ :=
    relaxationRational_small_time_split μ hτ hm hmn hr (2 * m + 1) (by omega)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
  have hu_pos : 0 < t / τ := div_pos ht.1 hτ
  have h1 := hbd t ht
  simp only [Nat.succ_pos', ↓reduceIte, show m < 2 * m + 1 by omega, lt_add_one,
    show ¬ n < 2 * m + 1 by omega, add_zero] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
  refine le_trans (le_of_eq ?_) h1
  congr 2

/-- Small-time first-order Big-$O$ consistency test for `relaxationOneThirdMR`: for
$\mu \in \mathbb{R}$ and $\tau > 0$,
$\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t) - \mu\bigl(1 - (t / \tau)^{1/3}\bigr) =
O\bigl((t / \tau)^{2/3}\bigr)$ as $t \to 0^+$. -/
theorem isBigO_relaxationOneThirdMR_sub_first_nhdsGT (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        μ * (1 - (t / τ) ^ (1 / 3 : ℝ))) =O[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 / 3 : ℝ) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have heq := eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr
  have h1 := isBigO_relaxationRational_sub_first_nhdsGT μ hτ zero_lt_one (n := 3) (m := 1)
    (by decide) hr
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [congrArg Complex.re (heq ht), relaxationOneThirdR_eq_relaxationRational]; norm_num
  · filter_upwards with t; norm_num

/-- Small-time second-order Big-$O$ confirmation for `relaxationOneThirdMR`: for
$\mu \in \mathbb{R}$ and $\tau > 0$,
$\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t) - \mu\bigl(1 - (t / \tau)^{1/3} +
\frac{\Gamma(4/3)^2}{\Gamma(5/3)} (t / \tau)^{2/3}\bigr) = O(t / \tau)$ as $t \to 0^+$,
confirming the repaired coefficient $+\mu\frac{\Gamma(4/3)^2}{\Gamma(5/3)}$ of
`\label{G_a(t)_t->0_general}` at $\alpha = 1/3$. -/
theorem isBigO_relaxationOneThirdMR_sub_second_nhdsGT (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        μ * (1 - (t / τ) ^ (1 / 3 : ℝ) +
          Real.Gamma (4 / 3) ^ 2 / Real.Gamma (5 / 3) * (t / τ) ^ (2 / 3 : ℝ))) =O[𝓝[>] 0]
      fun t ↦ t / τ := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have heq := eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr
  have h2 := isBigO_relaxationRational_sub_second_nhdsGT μ hτ zero_lt_one (n := 3) (m := 1)
    (by decide) hr
  refine h2.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [congrArg Complex.re (heq ht), relaxationOneThirdR_eq_relaxationRational]
    push_cast
    rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
      show (1 : ℝ) + 2 * (1 / 3) = 5 / 3 by norm_num,
      show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
  · filter_upwards with t
    push_cast
    norm_num

/-- Full rational-order second-order small-time Big-$O$ expansion covering **all** $0 < m < n$
(including $\alpha = m/n \in [1/2, 1)$ where $-(t/\tau)$ enters at order $\le 2\alpha$):
$\mathrm{Re}\,G_{m/n}(t) - \mu\bigl(1 - (t/\tau)^{m/n} +
\frac{\Gamma(1 + m/n)^2}{\Gamma(1 + 2m/n)}(t/\tau)^{2m/n} - \frac{t}{\tau}\bigr) =
O\bigl((t/\tau)^{(\min(n, 2m) + 1)/n}\bigr)$ as $t \to 0^+$. -/
theorem isBigO_relaxationRational_sub_second_full_nhdsGT (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (fun t ↦ (relaxationRational μ τ n m r t).re -
        μ * (1 - (t / τ) ^ ((m : ℝ) / n) +
          Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n)) *
            (t / τ) ^ (2 * ((m : ℝ) / n)) - t / τ)) =O[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (((min n (2 * m) + 1 : ℕ) : ℝ) / n) := by
  let c₂ : ℝ := Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n))
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt (2 * m) n with h2mn | hn2m
  · rcases eq_or_lt_of_le h2mn with h_eq | h_lt
    · obtain ⟨C, _, hbd⟩ := relaxationRational_small_time_split μ hτ hm hmn hr (n + 1) (by omega)
      refine IsBigO.of_bound C ?_
      filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
      have h1 := hbd t ht
      have hn1 : min n (2 * m) + 1 = n + 1 := by omega
      simp only [Nat.succ_pos', ↓reduceIte, h_eq, lt_add_one, show m < n + 1 by omega] at h1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_pos ht.1 hτ).le _), hn1]
      refine le_trans (le_of_eq ?_) h1
      congr 2
    · obtain ⟨C, _, hbd⟩ :=
        relaxationRational_small_time_split μ hτ hm hmn hr (2 * m + 1) (by omega)
      refine IsBigO.of_bound (C + |μ|) ?_
      filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
      have hu_pos : 0 < t / τ := div_pos ht.1 hτ
      have hu1 : t / τ ≤ 1 := (div_le_one hτ).mpr ht.2
      have h1 := hbd t ht
      have hn1 : min n (2 * m) + 1 = 2 * m + 1 := by omega
      simp only [Nat.succ_pos', ↓reduceIte, show m < 2 * m + 1 by omega, lt_add_one,
        show ¬ n < 2 * m + 1 by omega, add_zero] at h1
      have hsplit : (relaxationRational μ τ n m r t).re -
          μ * (1 - (t / τ) ^ ((m : ℝ) / n) + c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)) - t / τ) =
          ((relaxationRational μ τ n m r t).re -
            μ * (1 + -((t / τ) ^ ((m : ℝ) / n)) + c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)))) +
            μ * (t / τ) := by ring
      have hu_le : t / τ ≤ (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := by
        have hexp : (((2 * m + 1 : ℕ) : ℝ) / n) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast (by omega : 2 * m + 1 ≤ n)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hexp
      rw [Real.norm_eq_abs, hsplit, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), hn1]
      refine (abs_add_le _ _).trans ?_
      have h2 : |μ * (t / τ)| ≤ |μ| * (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := by
        rw [abs_mul, abs_of_pos hu_pos]
        exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      rw [Real.norm_eq_abs] at h1
      calc |(relaxationRational μ τ n m r t).re -
              μ * (1 + -((t / τ) ^ ((m : ℝ) / n)) + c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)))| +
            |μ * (t / τ)|
          ≤ C * (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) +
              |μ| * (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := add_le_add h1 h2
        _ = (C + |μ|) * (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := by ring
  · obtain ⟨C, _, hbd⟩ := relaxationRational_small_time_split μ hτ hm hmn hr (n + 1) (by omega)
    refine IsBigO.of_bound (C + |μ| * c₂) ?_
    filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
    have hu_pos : 0 < t / τ := div_pos ht.1 hτ
    have hu1 : t / τ ≤ 1 := (div_le_one hτ).mpr ht.2
    have h1 := hbd t ht
    have hn1 : min n (2 * m) + 1 = n + 1 := by omega
    simp only [Nat.succ_pos', ↓reduceIte, show m < n + 1 by omega, show ¬ 2 * m < n + 1 by omega,
      lt_add_one, add_zero] at h1
    have hsplit : (relaxationRational μ τ n m r t).re -
        μ * (1 - (t / τ) ^ ((m : ℝ) / n) + c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)) - t / τ) =
        ((relaxationRational μ τ n m r t).re -
          μ * (1 + -((t / τ) ^ ((m : ℝ) / n)) + -(t / τ))) -
          μ * (c₂ * (t / τ) ^ (2 * ((m : ℝ) / n))) := by ring
    have hu_le : (t / τ) ^ (2 * ((m : ℝ) / n)) ≤ (t / τ) ^ (((n + 1 : ℕ) : ℝ) / n) := by
      have hexp : (((n + 1 : ℕ) : ℝ) / n) ≤ 2 * ((m : ℝ) / n) := by
        rw [show 2 * ((m : ℝ) / n) = ((2 * m : ℕ) : ℝ) / n by push_cast; ring]
        refine div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ 2 * m)) hn_pos.le
      exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hexp
    rw [Real.norm_eq_abs, hsplit, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), hn1]
    refine (abs_sub _ _).trans ?_
    have h2 : |μ * (c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)))| ≤
        |μ| * c₂ * (t / τ) ^ (((n + 1 : ℕ) : ℝ) / n) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc₂,
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le hc₂) (abs_nonneg _)
    rw [Real.norm_eq_abs] at h1
    calc |(relaxationRational μ τ n m r t).re -
            μ * (1 + -((t / τ) ^ ((m : ℝ) / n)) + -(t / τ))| +
          |μ * (c₂ * (t / τ) ^ (2 * ((m : ℝ) / n)))|
        ≤ C * (t / τ) ^ (((n + 1 : ℕ) : ℝ) / n) +
            |μ| * c₂ * (t / τ) ^ (((n + 1 : ℕ) : ℝ) / n) := add_le_add h1 h2
      _ = (C + |μ| * c₂) * (t / τ) ^ (((n + 1 : ℕ) : ℝ) / n) := by ring

end Papers.arxiv_2408_06369
