module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10437.DominantRoot

import Mathlib.Analysis.Complex.Basic

/-!
# Rounding Formula and Uniform Binet Estimate for $D$-Bounded Compositions

This module proves the Dresden–Du uniform Binet error bound
$|F_t^D - d_D \alpha_D^t| < 1 / 2$ for every $D \ge 2$ and $t \in \mathbb{N}$, where
$F_t^D = |C_{t, D}|$ is `Combinatorics.generalizedFib D t` (equivalently
`Fintype.card (Combinatorics.BoundedComposition t D)`), $\alpha_D$ is the unique positive root
of $z^D - z^{D-1} - \dots - 1$, and $d_D = (\alpha_D - 1) / (2 + (D + 1)(\alpha_D - 2))$.

As immediate corollaries we obtain equation `(2.1)` of
`arXiv:2402.10437v1`:
$$|C_{t, D}| = \lfloor d_D \alpha_D^t + 1 / 2 \rfloor$$
together with the two-sided squeeze inequalities
$d_D \alpha_D^t - 1 / 2 \le |C_{t, D}| \le d_D \alpha_D^t + 1 / 2$.

## Main declarations

* `Papers.arxiv_2402_10437.abs_generalizedFib_sub_coeffD_mul_pow_lt_half`: uniform Binet error
  estimate $|F_t^D - d_D \alpha_D^t| < 1 / 2$ for $2 \le D$ and all $t : \mathbb{N}$.
* `Papers.arxiv_2402_10437.generalizedFib_eq_floor_add_half`: exact rounding formula
  $F_t^D = \lfloor d_D \alpha_D^t + 1 / 2 \rfloor$.
* `Papers.arxiv_2402_10437.card_boundedComposition_eq_floor_add_half`: equation `(2.1)` for
  `Fintype.card (Combinatorics.BoundedComposition t D)`.
* `Papers.arxiv_2402_10437.coeffD_mul_pow_sub_half_le_card_boundedComposition` and
  `Papers.arxiv_2402_10437.card_boundedComposition_le_coeffD_mul_pow_add_half`: lower and upper
  squeeze inequalities feeding into the Section 3.2 double-sum estimates.

## Source correspondence

Source file: `Cusp_Excursions_and_Rec_geodesics_Accepted.tex`
(`arXiv:2402.10437v1`), Section 2 (`\label{boundedcompositions}`, lines 324–333):

* Equation `(2.1)`: `generalizedFib_eq_floor_add_half`,
  `card_boundedComposition_eq_floor_add_half`,
  `coeffD_mul_pow_sub_half_le_card_boundedComposition`,
  `card_boundedComposition_le_coeffD_mul_pow_add_half`.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2402_10437

private lemma nat_le_two_pow_sub_five {D : ℕ} (hD : 8 ≤ D) : D ≤ 2 ^ (D - 5) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ k hk _ =>
    have hpow8 : 8 ≤ 2 ^ (k - 5) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk5 : k + 1 - 5 = (k - 5) + 1 := by omega
    have hstep : 2 ^ (k + 1 - 5) = 2 ^ (k - 5) * 2 := by rw [hk5, pow_succ]
    linarith

private lemma norm_binetCoeffC_mul_pow_lt {D : ℕ} (hD : 2 ≤ D) {β : ℂ}
    (hβ : (charPolyC D).eval β = 0) (hne : β ≠ (alphaD D : ℂ)) :
    ‖binetCoeffC D β * β ^ (D + 1)‖ < 1 / (2 * ((D : ℝ) - 1)) := by
  have hnorm_lt : ‖β‖ < 1 := norm_lt_one_of_root_charPolyC hD hβ hne
  have hrel := congrArg (eval β) (mul_charPolyC_eq D)
  rw [eval_mul, hβ, mul_zero] at hrel
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one] at hrel
  have hev2 : (2 : ℂ[X]).eval β = 2 := by simp
  rw [hev2] at hrel
  have hβD : β ^ (D + 1) * (2 - β) = β := by
    have hpow : β ^ (D + 1) = β ^ D * β := pow_succ β D
    have h1 : β ^ D * (2 - β) = 1 := by linear_combination hrel - hpow
    calc β ^ (D + 1) * (2 - β) = β * (β ^ D * (2 - β)) := by rw [hpow]; ring
      _ = β := by rw [h1, mul_one]
  have h2β_ne : (2 : ℂ) - β ≠ 0 := by
    intro h0
    have hβ2 : β = 2 := (sub_eq_zero.mp h0).symm
    rw [hβ2] at hnorm_lt
    norm_num at hnorm_lt
  rw [binetCoeffC_eq_rat hD hβ, eq_div_of_mul_eq h2β_ne hβD, div_mul_div_comm]
  set w : ℂ := 1 - β
  have hβ_eq : β = 1 - w := by dsimp [w]; ring
  have hnum : (β - 1) * β = - (w * (1 - w)) := by rw [hβ_eq]; ring
  have hden : (2 + (D + 1 : ℂ) * (β - 2)) * (2 - β) =
      - ((1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)) := by
    rw [hβ_eq]; ring
  rw [hnum, hden, neg_div_neg_eq, norm_div]
  set x : ℝ := w.re ^ 2 + w.im ^ 2
  have hx_eq : x = w.re ^ 2 + w.im ^ 2 := rfl
  have hx_lt_re : x < 2 * w.re := by
    have h1 : ‖1 - w‖ ^ 2 < 1 := by rw [← hβ_eq]; nlinarith [norm_nonneg β]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, zero_sub, ← sq] at h1
    linarith
  have hx_pos : 0 < x := by
    by_contra hle
    have hle' : x ≤ 0 := not_lt.mp hle
    have hre0 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    linarith [sq_nonneg w.re, sq_nonneg w.im, hx_eq]
  have hnum_sq : ‖w * (1 - w)‖ ^ 2 < x := by
    rw [norm_mul, mul_pow]
    have hw_sq : ‖w‖ ^ 2 = x := by simp [Complex.sq_norm, Complex.normSq_apply, ← sq, x]
    have h1w_sq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + x := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, zero_sub, ← sq]
      linarith
    rw [hw_sq, h1w_sq]
    nlinarith
  have hden1_sq : 1 + 2 * x < ‖1 + w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, zero_add, ← sq]
    linarith
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hden2_sq : ((D : ℝ) - 1) ^ 2 + 2 * (D : ℝ) * ((D : ℝ) + 1) * x <
      ‖((D : ℂ) - 1) + ((D : ℂ) + 1) * w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.natCast_re, Complex.one_re, Complex.mul_re, Complex.natCast_im, Complex.one_im,
      zero_mul, sub_zero, Complex.add_im, Complex.sub_im, zero_add, Complex.mul_im, ← sq]
    nlinarith
  have hden_sq : (1 + 2 * x) * (((D : ℝ) - 1) ^ 2 + 2 * (D : ℝ) * ((D : ℝ) + 1) * x) <
      ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_lt_mul'' hden1_sq hden2_sq (by positivity) (by positivity)
  have hpoly_pos : 4 * ((D : ℝ) - 1) ^ 2 * x <
      (1 + 2 * x) * (((D : ℝ) - 1) ^ 2 + 2 * (D : ℝ) * ((D : ℝ) + 1) * x) := by
    have hsos : (1 + 2 * x) * (((D : ℝ) - 1) ^ 2 + 2 * (D : ℝ) * ((D : ℝ) + 1) * x) -
        4 * ((D : ℝ) - 1) ^ 2 * x =
        (((D : ℝ) - 1) - 2 * (D : ℝ) * x) ^ 2 +
          (4 * (D : ℝ) ^ 2 + 2 * (D : ℝ) - 2) * x + 4 * (D : ℝ) * x ^ 2 := by ring
    nlinarith [sq_nonneg (((D : ℝ) - 1) - 2 * (D : ℝ) * x), sq_nonneg x]
  have h4D : 0 < 4 * ((D : ℝ) - 1) ^ 2 := by nlinarith
  have hsq_final : (2 * ((D : ℝ) - 1) * ‖w * (1 - w)‖) ^ 2 <
      ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ ^ 2 := by
    calc (2 * ((D : ℝ) - 1) * ‖w * (1 - w)‖) ^ 2
        = (4 * ((D : ℝ) - 1) ^ 2) * ‖w * (1 - w)‖ ^ 2 := by ring
      _ < (4 * ((D : ℝ) - 1) ^ 2) * x := mul_lt_mul_of_pos_left hnum_sq h4D
      _ < ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ ^ 2 := hpoly_pos.trans hden_sq
  have hden_pos : 0 < ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ := by
    by_contra hle
    have h0 : ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq_final
    nlinarith [sq_nonneg (2 * ((D : ℝ) - 1) * ‖w * (1 - w)‖)]
  have hlin_final : 2 * ((D : ℝ) - 1) * ‖w * (1 - w)‖ <
      ‖(1 + w) * (((D : ℂ) - 1) + ((D : ℂ) + 1) * w)‖ := by
    nlinarith [norm_nonneg (w * (1 - w))]
  rw [div_lt_div_iff₀ hden_pos (by linarith)]
  linarith

private lemma epsilon_le_of_eight_le {D : ℕ} (hD : 8 ≤ D) :
    2 - alphaD D ≤ (32 / 31) * (2 : ℝ)⁻¹ ^ D := by
  have hD2 : 2 ≤ D := by omega
  have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ (D - 5) := by exact_mod_cast nat_le_two_pow_sub_five hD
  have hD_inv : (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ 1 / 32 := by
    calc (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ) ^ (D - 5) * (2 : ℝ)⁻¹ ^ D := by gcongr
      _ = (2 : ℝ)⁻¹ ^ 5 := two_pow_sub_mul_inv_pow (by omega)
      _ = 1 / 32 := by norm_num
  have hinv_le1 : (2 : ℝ)⁻¹ ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbern : 31 / 32 ≤ (1 - (2 : ℝ)⁻¹ ^ D) ^ D := by
    have h1 := bernoulli_sub (y := (2 : ℝ)⁻¹ ^ D) hinv_le1 D
    linarith
  have haD_ge : (31 / 32) * (2 : ℝ) ^ D ≤ (alphaD D) ^ D := by
    calc (31 / 32) * (2 : ℝ) ^ D ≤ (1 - (2 : ℝ)⁻¹ ^ D) ^ D * (2 : ℝ) ^ D := by gcongr
      _ = (2 * (1 - (2 : ℝ)⁻¹ ^ D)) ^ D := by rw [mul_pow]; ring
      _ ≤ (alphaD D) ^ D := pow_le_pow_left₀ (by positivity) (two_mul_one_sub_pow_le_alphaD hD2) D
  have h2a_nonneg : 0 ≤ 2 - alphaD D := (sub_pos.mpr (alphaD_lt_two hD2)).le
  have hmul : (31 / 32) * (2 : ℝ) ^ D * (2 - alphaD D) ≤ 1 := by
    calc (31 / 32) * (2 : ℝ) ^ D * (2 - alphaD D)
        ≤ (alphaD D) ^ D * (2 - alphaD D) := by gcongr
      _ = 1 := alphaD_pow_mul_two_sub hD2
  have hinv2 : (2 : ℝ)⁻¹ ^ D * (2 : ℝ) ^ D = 1 := by rw [← mul_pow]; norm_num
  have hrewrite : 2 - alphaD D =
      (32 / 31) * (2 : ℝ)⁻¹ ^ D * ((31 / 32) * (2 : ℝ) ^ D * (2 - alphaD D)) := by
    calc 2 - alphaD D = ((32 / 31) * (31 / 32) * 1) * (2 - alphaD D) := by norm_num
      _ = ((32 / 31) * (31 / 32) * ((2 : ℝ)⁻¹ ^ D * (2 : ℝ) ^ D)) * (2 - alphaD D) := by rw [hinv2]
      _ = (32 / 31) * (2 : ℝ)⁻¹ ^ D * ((31 / 32) * (2 : ℝ) ^ D * (2 - alphaD D)) := by ring
  rw [hrewrite]
  calc (32 / 31) * (2 : ℝ)⁻¹ ^ D * ((31 / 32) * (2 : ℝ) ^ D * (2 - alphaD D))
      ≤ (32 / 31) * (2 : ℝ)⁻¹ ^ D * 1 := by gcongr
    _ = (32 / 31) * (2 : ℝ)⁻¹ ^ D := mul_one _

private lemma d_mul_d1_mul_inv2D_le {D : ℕ} (hD : 8 ≤ D) :
    (D : ℝ) * ((D : ℝ) + 1) * (2 : ℝ)⁻¹ ^ D ≤ 9 / 32 := by
  have hnat : D * (D + 1) ≤ 9 * 2 ^ (D - 5) := by
    induction D, hD using Nat.le_induction with
    | base => norm_num
    | succ k hk _ =>
      have hk_le : k ≤ 2 ^ (k - 5) := nat_le_two_pow_sub_five hk
      have hpow8 : 8 ≤ 2 ^ (k - 5) :=
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        _ ≤ 9 * 2 ^ (k - 5) + 9 * 2 ^ (k - 5) := by omega
        _ = 9 * 2 ^ (k + 1 - 5) := by rw [show k + 1 - 5 = (k - 5) + 1 by omega, pow_succ]; ring
  have hreal : (D : ℝ) * ((D : ℝ) + 1) ≤ 9 * (2 : ℝ) ^ (D - 5) := by exact_mod_cast hnat
  calc (D : ℝ) * ((D : ℝ) + 1) * (2 : ℝ)⁻¹ ^ D
      ≤ (9 * (2 : ℝ) ^ (D - 5)) * (2 : ℝ)⁻¹ ^ D := by gcongr
    _ = 9 * ((2 : ℝ) ^ (D - 5) * (2 : ℝ)⁻¹ ^ D) := by ring
    _ = 9 * (2 : ℝ)⁻¹ ^ 5 := by rw [two_pow_sub_mul_inv_pow (by omega)]
    _ = 9 / 32 := by norm_num

private lemma eight_le_eps_estimates {D : ℕ} (hD : 8 ≤ D) {t : ℕ} (ht1 : 1 ≤ t) (htD : t ≤ D) :
    let ε := 2 - alphaD D
    0 < ε ∧ ε < 1 / 2 ∧ ((D : ℝ) + 1) * ε ≤ 9 / 248 ∧ (t : ℝ) * (ε / 2) ≤ 1 ∧
      (2 : ℝ) ^ (t - 1) * ε ≤ 16 / 31 ∧
      (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2) ≤ 144 / 961 := by
  intro ε
  have hD2 : 2 ≤ D := by omega
  have hε_pos : 0 < ε := sub_pos.mpr (alphaD_lt_two hD2)
  have hε_le : ε ≤ (32 / 31) * (2 : ℝ)⁻¹ ^ D := epsilon_le_of_eight_le hD
  have hD_real : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have ht_real : (t : ℝ) ≤ D := by exact_mod_cast htD
  have hD_inv : (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ 1 / 32 := by
    have hle : (D : ℝ) ≤ (2 : ℝ) ^ (D - 5) := by exact_mod_cast nat_le_two_pow_sub_five hD
    calc (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ) ^ (D - 5) * (2 : ℝ)⁻¹ ^ D := by gcongr
      _ = (2 : ℝ)⁻¹ ^ 5 := two_pow_sub_mul_inv_pow (by omega)
      _ = 1 / 32 := by norm_num
  have hD1_ε : ((D : ℝ) + 1) * ε ≤ 9 / 248 := by
    have hD1_le : (D : ℝ) + 1 ≤ 9 / 8 * (D : ℝ) := by linarith
    calc ((D : ℝ) + 1) * ε ≤ (9 / 8 * (D : ℝ)) * ((32 / 31) * (2 : ℝ)⁻¹ ^ D) := by gcongr
      _ = (36 / 31) * ((D : ℝ) * (2 : ℝ)⁻¹ ^ D) := by ring
      _ ≤ (36 / 31) * (1 / 32) := by gcongr
      _ = 9 / 248 := by norm_num
  have h2t_le : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (D - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm1 : (2 : ℝ) ^ (t - 1) * ε ≤ 16 / 31 := by
    calc (2 : ℝ) ^ (t - 1) * ε ≤ (2 : ℝ) ^ (D - 1) * ((32 / 31) * (2 : ℝ)⁻¹ ^ D) := by gcongr
      _ = (32 / 31) * ((2 : ℝ) ^ (D - 1) * (2 : ℝ)⁻¹ ^ D) := by ring
      _ = (32 / 31) * (2 : ℝ)⁻¹ ^ 1 := by rw [two_pow_sub_mul_inv_pow (by omega)]
      _ = 16 / 31 := by norm_num
  have hsq_half : (2 : ℝ) ^ (D - 1) * ((2 : ℝ)⁻¹ ^ D) ^ 2 = (1 / 2) * (2 : ℝ)⁻¹ ^ D := by
    calc (2 : ℝ) ^ (D - 1) * ((2 : ℝ)⁻¹ ^ D) ^ 2
        = ((2 : ℝ) ^ (D - 1) * (2 : ℝ)⁻¹ ^ D) * (2 : ℝ)⁻¹ ^ D := by ring
      _ = (2 : ℝ)⁻¹ ^ 1 * (2 : ℝ)⁻¹ ^ D := by rw [two_pow_sub_mul_inv_pow (by omega)]
      _ = (1 / 2) * (2 : ℝ)⁻¹ ^ D := by norm_num
  have hterm2 : (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2) ≤ 144 / 961 := by
    calc (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2)
        ≤ (2 : ℝ) ^ (D - 1) * ((D : ℝ) * ((D : ℝ) + 1) * ((32 / 31) * (2 : ℝ)⁻¹ ^ D) ^ 2) := by
          gcongr
      _ = (512 / 961) * ((D : ℝ) * ((D : ℝ) + 1) * (2 : ℝ)⁻¹ ^ D) := by
          calc (2 : ℝ) ^ (D - 1) * ((D : ℝ) * ((D : ℝ) + 1) * ((32 / 31) * (2 : ℝ)⁻¹ ^ D) ^ 2)
              = (1024 / 961) * ((D : ℝ) * ((D : ℝ) + 1) *
                  ((2 : ℝ) ^ (D - 1) * ((2 : ℝ)⁻¹ ^ D) ^ 2)) := by ring
            _ = (512 / 961) * ((D : ℝ) * ((D : ℝ) + 1) * (2 : ℝ)⁻¹ ^ D) := by rw [hsq_half]; ring
      _ ≤ (512 / 961) * (9 / 32) := by gcongr; exact d_mul_d1_mul_inv2D_le hD
      _ = 144 / 961 := by norm_num
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := one_le_pow₀ (by norm_num)
  exact ⟨hε_pos, by nlinarith, hD1_ε, by nlinarith, hterm1, hterm2⟩

private lemma abs_two_pow_sub_coeffD_mul_pow_lt_half_of_eight_le {D : ℕ} (hD : 8 ≤ D)
    {t : ℕ} (ht1 : 1 ≤ t) (htD : t ≤ D) :
    |(2 : ℝ) ^ (t - 1) - coeffD D * (alphaD D) ^ t| < 1 / 2 := by
  have hD2 : 2 ≤ D := by omega
  obtain ⟨hε_pos, hε_half, hD1_ε, htε, hterm1_16, hterm2_sq⟩ := eight_le_eps_estimates hD ht1 htD
  have hε_le : 2 - alphaD D ≤ (32 / 31) * (2 : ℝ)⁻¹ ^ D := epsilon_le_of_eight_le hD
  set a : ℝ := alphaD D
  set ε : ℝ := 2 - a
  change 0 < ε at hε_pos
  change ε < 1 / 2 at hε_half
  change ((D : ℝ) + 1) * ε ≤ 9 / 248 at hD1_ε
  change (t : ℝ) * (ε / 2) ≤ 1 at htε
  change (2 : ℝ) ^ (t - 1) * ε ≤ 16 / 31 at hterm1_16
  change (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2) ≤ 144 / 961 at hterm2_sq
  change ε ≤ (32 / 31) * (2 : ℝ)⁻¹ ^ D at hε_le
  have hD_real : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have ht_real : (t : ℝ) ≤ D := by exact_mod_cast htD
  have hden_pos : 0 < 2 - ((D : ℝ) + 1) * ε := by linarith
  have hcoeff_eq : 2 * coeffD D = (2 - 2 * ε) / (2 - ((D : ℝ) + 1) * ε) := by
    rw [coeffD_def, show a - 1 = 1 - ε by dsimp [ε]; ring, show a - 2 = -ε by dsimp [ε]; ring]
    ring
  have hmain : coeffD D * a ^ t - (2 : ℝ) ^ (t - 1) =
      (2 : ℝ) ^ (t - 1) * (2 * coeffD D * (1 - ε / 2) ^ t - 1) := by
    calc coeffD D * a ^ t - (2 : ℝ) ^ (t - 1)
        = coeffD D * ((2 : ℝ) ^ (1 + (t - 1)) * (1 - ε / 2) ^ t) - (2 : ℝ) ^ (t - 1) := by
          rw [show a = 2 * (1 - ε / 2) by dsimp [ε]; ring, mul_pow,
            ← show t = 1 + (t - 1) by omega]
      _ = (2 : ℝ) ^ (t - 1) * (2 * coeffD D * (1 - ε / 2) ^ t - 1) := by rw [pow_add, pow_one]; ring
  have h1e : 0 ≤ 1 - ε / 2 := by linarith
  have h_one_sub_ge : 1 - (t : ℝ) * (ε / 2) ≤ (1 - ε / 2) ^ t := bernoulli_sub (by linarith) t
  have h_one_sub_le : (1 - ε / 2) ^ t * (1 + (t : ℝ) * (ε / 2)) ≤ 1 := by
    calc (1 - ε / 2) ^ t * (1 + (t : ℝ) * (ε / 2))
        ≤ (1 - ε / 2) ^ t * (1 + ε / 2) ^ t :=
          mul_le_mul_of_nonneg_left (bernoulli_add (by linarith : 0 ≤ ε / 2) t) (pow_nonneg h1e t)
      _ = ((1 - ε / 2) * (1 + ε / 2)) ^ t := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [abs_lt]
  constructor
  · have hden2_gt : 31 / 16 < (2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2)) := by
      have : 0 ≤ (2 - ((D : ℝ) + 1) * ε) * ((t : ℝ) * (ε / 2)) := by positivity
      linarith [show (2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2)) =
        (2 - ((D : ℝ) + 1) * ε) + (2 - ((D : ℝ) + 1) * ε) * ((t : ℝ) * (ε / 2)) by ring]
    have hden2_pos : 0 < (2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2)) := by linarith
    have h2ε : 0 ≤ 2 - 2 * ε := by linarith
    have hbound : 2 * coeffD D * (1 - ε / 2) ^ t - 1 ≤
        (((D : ℝ) - 1 - (t : ℝ)) * ε + (t : ℝ) * ((D : ℝ) + 1) / 2 * ε ^ 2) /
          ((2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2))) := by
      rw [hcoeff_eq, le_div_iff₀ hden2_pos]
      have h1 : (2 - 2 * ε) / (2 - ((D : ℝ) + 1) * ε) * (1 - ε / 2) ^ t *
          ((2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2))) =
          (2 - 2 * ε) * ((1 - ε / 2) ^ t * (1 + (t : ℝ) * (ε / 2))) := by
        calc (2 - 2 * ε) / (2 - ((D : ℝ) + 1) * ε) * (1 - ε / 2) ^ t *
              ((2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2)))
            = ((2 - 2 * ε) / (2 - ((D : ℝ) + 1) * ε) * (2 - ((D : ℝ) + 1) * ε)) *
                ((1 - ε / 2) ^ t * (1 + (t : ℝ) * (ε / 2))) := by ring
          _ = (2 - 2 * ε) * ((1 - ε / 2) ^ t * (1 + (t : ℝ) * (ε / 2))) := by
                rw [div_mul_cancel₀ _ hden_pos.ne']
      rw [sub_mul, one_mul, h1]
      nlinarith
    have hshift : (2 : ℝ) ^ (t - 1) * ((D : ℝ) - 1 - (t : ℝ)) ≤ (2 : ℝ) ^ (D - 3) := by
      rcases lt_trichotomy t (D - 1) with hlt | rfl | hgt
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
        have hk_le : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
        have hD_eq : (D : ℝ) = (t : ℝ) + (k : ℝ) + 2 := by
          exact_mod_cast (by omega : D = t + k + 2)
        calc (2 : ℝ) ^ (t - 1) * ((D : ℝ) - 1 - (t : ℝ))
            = (2 : ℝ) ^ (t - 1) * ((k : ℝ) + 1) := by congr 1; linarith
          _ ≤ (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ k := by gcongr
          _ = (2 : ℝ) ^ (t - 1 + k) := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ (D - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      · rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
        have : (D : ℝ) - 1 - ((D : ℝ) - 1) = 0 := by ring
        rw [this, mul_zero]; positivity
      · have hle : (D : ℝ) - 1 - (t : ℝ) ≤ 0 := by
          have : (D : ℝ) ≤ t := by exact_mod_cast (by omega : D ≤ t)
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle).trans (by positivity)
    have hterm1 : (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) * ε) ≤ 4 / 31 := by
      calc (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) * ε)
          = ((2 : ℝ) ^ (t - 1) * ((D : ℝ) - 1 - (t : ℝ))) * ε := by ring
        _ ≤ (2 : ℝ) ^ (D - 3) * ((32 / 31) * (2 : ℝ)⁻¹ ^ D) :=
            mul_le_mul hshift hε_le hε_pos.le (by positivity)
        _ = (32 / 31) * ((2 : ℝ) ^ (D - 3) * (2 : ℝ)⁻¹ ^ D) := by ring
        _ = (32 / 31) * (2 : ℝ)⁻¹ ^ 3 := by rw [two_pow_sub_mul_inv_pow (by omega)]
        _ = 4 / 31 := by norm_num
    have hterm2_hi : (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) / 2 * ε ^ 2) ≤ 72 / 961 := by
      linarith [show (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) / 2 * ε ^ 2) =
        (1 / 2) * ((2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2)) by ring]
    have hupper : (2 : ℝ) ^ (t - 1) * (2 * coeffD D * (1 - ε / 2) ^ t - 1) < 1 / 2 := by
      calc (2 : ℝ) ^ (t - 1) * (2 * coeffD D * (1 - ε / 2) ^ t - 1)
          ≤ (2 : ℝ) ^ (t - 1) * ((((D : ℝ) - 1 - (t : ℝ)) * ε +
              (t : ℝ) * ((D : ℝ) + 1) / 2 * ε ^ 2) /
              ((2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2)))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = ((2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) * ε) +
              (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) / 2 * ε ^ 2)) /
              ((2 - ((D : ℝ) + 1) * ε) * (1 + (t : ℝ) * (ε / 2))) := by ring
        _ ≤ (4 / 31 + 72 / 961) / (31 / 16) :=
              div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden2_gt.le
        _ < 1 / 2 := by norm_num
    linarith
  · have h2c_pos : 0 < 2 * coeffD D := by linarith [coeffD_pos hD2]
    have h2c_ge : 1 + ((D : ℝ) - 1) / 2 * ε ≤ 2 * coeffD D := by
      rw [hcoeff_eq, le_div_iff₀ hden_pos]
      have hquad : 0 ≤ ((D : ℝ) - 1) * ((D : ℝ) + 1) * ε ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg ε)
      linarith [show (1 + ((D : ℝ) - 1) / 2 * ε) * (2 - ((D : ℝ) + 1) * ε) =
        2 - 2 * ε - ((D : ℝ) - 1) * ((D : ℝ) + 1) / 2 * ε ^ 2 by ring]
    have hprod_ge : 1 + ((D : ℝ) - 1 - (t : ℝ)) / 2 * ε -
        (t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2 ≤ 2 * coeffD D * (1 - ε / 2) ^ t := by
      calc 1 + ((D : ℝ) - 1 - (t : ℝ)) / 2 * ε - (t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2
          = (1 + ((D : ℝ) - 1) / 2 * ε) * (1 - (t : ℝ) * (ε / 2)) := by ring
        _ ≤ (2 * coeffD D) * (1 - ε / 2) ^ t :=
          mul_le_mul h2c_ge h_one_sub_ge (by linarith) h2c_pos.le
    have hterm2_lo : (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2) ≤ 36 / 961 := by
      have hpos_f : 0 ≤ (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ε ^ 2) := by positivity
      have hle : (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2) ≤
          (1 / 4) * ((2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) + 1) * ε ^ 2)) := by nlinarith
      linarith
    have hge_neg1 : -1 ≤ (D : ℝ) - 1 - (t : ℝ) := by linarith
    have hpos_e : 0 ≤ (2 : ℝ) ^ (t - 1) * ε := by positivity
    have h1 : (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) / 2 * ε -
        (t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2) ≤
        (2 : ℝ) ^ (t - 1) * (2 * coeffD D * (1 - ε / 2) ^ t - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : -(8 / 31) ≤ (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) / 2 * ε) := by
      have : -(1 / 2) * ((2 : ℝ) ^ (t - 1) * ε) ≤
          (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) / 2 * ε) := by nlinarith
      linarith
    linarith [show (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) / 2 * ε -
      (t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2) =
      (2 : ℝ) ^ (t - 1) * (((D : ℝ) - 1 - (t : ℝ)) / 2 * ε) -
      (2 : ℝ) ^ (t - 1) * ((t : ℝ) * ((D : ℝ) - 1) / 4 * ε ^ 2) by ring]

private lemma abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket {D : ℕ} (hD : 2 ≤ D)
    {l u : ℝ} (hl1 : 1 ≤ l) (hu1 : 1 ≤ u) (hl_neg : (charPoly D).eval l < 0)
    (hu_pos : 0 < (charPoly D).eval u) (hden_l : 0 < 2 + (D + 1 : ℝ) * (l - 2))
    (hall : ∀ t ∈ Finset.Icc 1 D,
      (2 : ℝ) ^ (t - 1) - 1 / 2 < (l - 1) / (2 + (D + 1 : ℝ) * (u - 2)) * l ^ t ∧
      (u - 1) / (2 + (D + 1 : ℝ) * (l - 2)) * u ^ t < (2 : ℝ) ^ (t - 1) + 1 / 2)
    {t : ℕ} (ht1 : 1 ≤ t) (htD : t ≤ D) :
    |(2 : ℝ) ^ (t - 1) - coeffD D * (alphaD D) ^ t| < 1 / 2 := by
  have hl_pos : 0 < l := zero_lt_one.trans_le hl1
  have hl_lt_a : l < alphaD D := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · rw [eval_alphaD hD] at hl_neg; exact lt_irrefl 0 hl_neg
    · linarith [charPoly_eval_pos_of_gt_alphaD hD hgt]
  have ha_lt_u : alphaD D < u := by
    by_contra hge
    have hle' : u ≤ alphaD D := not_lt.mp hge
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · rw [eval_alphaD hD] at hu_pos; exact lt_irrefl 0 hu_pos
    · linarith [charPoly_eval_neg_of_one_le_lt_alphaD hD hu1 hlt]
  have hden_a := coeffD_denom_pos hD
  have hc_lo : (l - 1) / (2 + (D + 1 : ℝ) * (u - 2)) ≤ coeffD D := by
    rw [coeffD_def]
    refine div_le_div₀ (by nlinarith [one_lt_alphaD hD]) (by linarith) hden_a (by nlinarith)
  have hc_hi : coeffD D ≤ (u - 1) / (2 + (D + 1 : ℝ) * (l - 2)) := by
    rw [coeffD_def]
    refine div_le_div₀ (by linarith [one_lt_alphaD hD]) (by linarith) hden_l (by nlinarith)
  have hpow_lo : l ^ t ≤ (alphaD D) ^ t := pow_le_pow_left₀ hl_pos.le hl_lt_a.le t
  have hpow_hi : (alphaD D) ^ t ≤ u ^ t := pow_le_pow_left₀ (alphaD_pos hD).le ha_lt_u.le t
  have h1 : (l - 1) / (2 + (D + 1 : ℝ) * (u - 2)) * l ^ t ≤ coeffD D * (alphaD D) ^ t :=
    mul_le_mul hc_lo hpow_lo (pow_nonneg hl_pos.le t) (coeffD_pos hD).le
  have h2 : coeffD D * (alphaD D) ^ t ≤ (u - 1) / (2 + (D + 1 : ℝ) * (l - 2)) * u ^ t :=
    mul_le_mul hc_hi hpow_hi (pow_nonneg (alphaD_pos hD).le t)
      (div_nonneg (by linarith [one_lt_alphaD hD]) hden_l.le)
  obtain ⟨hlo, hhi⟩ := hall t (Finset.mem_Icc.mpr ⟨ht1, htD⟩)
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_two_pow_sub_coeffD_mul_pow_lt_half {D : ℕ} (hD : 2 ≤ D)
    {t : ℕ} (ht1 : 1 ≤ t) (htD : t ≤ D) :
    |(2 : ℝ) ^ (t - 1) - coeffD D * (alphaD D) ^ t| < 1 / 2 := by
  by_cases hD8 : 8 ≤ D
  · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_eight_le hD8 ht1 htD
  · interval_cases D
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 8 / 5) (u := 13 / 8)
        (by norm_num) (by norm_num) (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 183 / 100) (u := 37 / 20)
        (by norm_num) (by norm_num) (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 48 / 25) (u := 193 / 100)
        (by norm_num) (by norm_num) (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 393 / 200)
        (u := 1967 / 1000) (by norm_num) (by norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 1983 / 1000)
        (u := 248 / 125) (by norm_num) (by norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD
    · exact abs_two_pow_sub_coeffD_mul_pow_lt_half_of_bracket hD (l := 9959 / 5000)
        (u := 9961 / 5000) (by norm_num) (by norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num)
        (by simp [charPoly_eval, Finset.sum_range_succ]; norm_num) (by norm_num)
        (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; interval_cases s <;> constructor <;> norm_num)
        ht1 htD

/-- Uniform Dresden–Du Binet error bound
`|Combinatorics.generalizedFib D t - coeffD D * (alphaD D) ^ t| < 1 / 2` for all `2 ≤ D` and
`t : ℕ`. -/
theorem abs_generalizedFib_sub_coeffD_mul_pow_lt_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    |(Combinatorics.generalizedFib D t : ℝ) - coeffD D * (alphaD D) ^ t| < 1 / 2 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Combinatorics.generalizedFib_zero, Nat.cast_one, pow_zero, mul_one]
    rw [abs_lt]
    constructor <;> linarith [half_lt_coeffD hD, coeffD_lt_one hD]
  · by_cases htD : t ≤ D
    · rw [generalizedFib_eq_two_pow_of_le (by omega) htD, Nat.cast_pow, Nat.cast_ofNat]
      exact abs_two_pow_sub_coeffD_mul_pow_lt_half hD (by omega) htD
    · have htD' : D < t := not_le.mp htD
      set S := (charPolyC D).roots.toFinset
      have hα_eval : (charPolyC D).eval (alphaD D : ℂ) = 0 := by
        have h := eval_alphaD hD
        rw [charPoly_eval] at h
        simp only [charPolyC_eval, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
          ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
        exact h
      have hα_mem : (alphaD D : ℂ) ∈ S := by
        rw [Multiset.mem_toFinset, mem_roots (charPolyC_monic D).ne_zero,
          IsRoot.def]
        exact hα_eval
      have hα_coeff : binetCoeffC D (alphaD D : ℂ) = (coeffD D : ℂ) := by
        rw [binetCoeffC_eq_rat hD hα_eval, coeffD_def]
        push_cast; rfl
      have hbinet := generalizedFib_eq_sum_binetCoeffC hD t
      rw [← Finset.add_sum_erase S _ hα_mem, hα_coeff] at hbinet
      have hdiff : (((Combinatorics.generalizedFib D t : ℝ) -
          coeffD D * (alphaD D) ^ t : ℝ) : ℂ) =
          ∑ β ∈ S.erase (alphaD D : ℂ), binetCoeffC D β * β ^ t := by
        push_cast
        linear_combination hbinet
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
      have hcard_erase : (S.erase (alphaD D : ℂ)).card = D - 1 := by
        rw [Finset.card_erase_of_mem hα_mem, charPolyC_roots_card hD]
      have hnonempty : (S.erase (alphaD D : ℂ)).Nonempty := by
        rw [Finset.card_pos.symm, hcard_erase]
        omega
      calc ‖∑ β ∈ S.erase (alphaD D : ℂ), binetCoeffC D β * β ^ t‖
          ≤ ∑ β ∈ S.erase (alphaD D : ℂ), ‖binetCoeffC D β * β ^ t‖ := norm_sum_le _ _
        _ < ∑ _β ∈ S.erase (alphaD D : ℂ), (1 / (2 * ((D : ℝ) - 1))) := by
          refine Finset.sum_lt_sum_of_nonempty hnonempty fun β hβ ↦ ?_
          rw [Finset.mem_erase, Multiset.mem_toFinset,
            mem_roots (charPolyC_monic D).ne_zero, IsRoot.def] at hβ
          have hnorm_lt := norm_lt_one_of_root_charPolyC hD hβ.2 hβ.1
          have ht_eq : t = (D + 1) + (t - (D + 1)) := by omega
          calc ‖binetCoeffC D β * β ^ t‖
              = ‖binetCoeffC D β * β ^ (D + 1)‖ * ‖β‖ ^ (t - (D + 1)) := by
                conv_lhs => rw [ht_eq, pow_add, ← mul_assoc, norm_mul, norm_pow]
            _ ≤ ‖binetCoeffC D β * β ^ (D + 1)‖ * 1 := by
                gcongr
                exact pow_le_one₀ (norm_nonneg β) hnorm_lt.le
            _ = ‖binetCoeffC D β * β ^ (D + 1)‖ := mul_one _
            _ < 1 / (2 * ((D : ℝ) - 1)) := norm_binetCoeffC_mul_pow_lt hD hβ.2 hβ.1
        _ = 1 / 2 := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
          have hD1 : (D : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ D := by exact_mod_cast hD
            linarith
          field_simp [hD1]

/-- Lower bound `coeffD D * (alphaD D) ^ t - 1 / 2 ≤ Combinatorics.generalizedFib D t`. -/
theorem coeffD_mul_pow_sub_half_le_generalizedFib {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    coeffD D * (alphaD D) ^ t - 1 / 2 ≤ (Combinatorics.generalizedFib D t : ℝ) := by
  have h := (abs_lt.mp (abs_generalizedFib_sub_coeffD_mul_pow_lt_half hD t)).1
  linarith

/-- Upper bound `Combinatorics.generalizedFib D t ≤ coeffD D * (alphaD D) ^ t + 1 / 2`. -/
theorem generalizedFib_le_coeffD_mul_pow_add_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    (Combinatorics.generalizedFib D t : ℝ) ≤ coeffD D * (alphaD D) ^ t + 1 / 2 := by
  have h := (abs_lt.mp (abs_generalizedFib_sub_coeffD_mul_pow_lt_half hD t)).2
  linarith

/-- Equation `(2.1)`: for every `2 ≤ D` and `t : ℕ`,
`Combinatorics.generalizedFib D t` equals `⌊coeffD D * (alphaD D) ^ t + 1 / 2⌋₊`. -/
theorem generalizedFib_eq_floor_add_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    Combinatorics.generalizedFib D t = ⌊coeffD D * (alphaD D) ^ t + 1 / 2⌋₊ := by
  have hc := coeffD_pos hD
  have ha := alphaD_pos hD
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have h := abs_lt.mp (abs_generalizedFib_sub_coeffD_mul_pow_lt_half hD t)
  exact ⟨by linarith, by linarith⟩

/-- Equation `(2.1)` in terms of bounded compositions:
`|C_{t, D}| = ⌊d_D * α_D ^ t + 1 / 2⌋₊`. -/
theorem card_boundedComposition_eq_floor_add_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    Fintype.card (Combinatorics.BoundedComposition t D) =
      ⌊coeffD D * (alphaD D) ^ t + 1 / 2⌋₊ := by
  rw [Combinatorics.card_boundedComposition, generalizedFib_eq_floor_add_half hD t]

/-- Lower bound `d_D * α_D ^ t - 1 / 2 ≤ |C_{t, D}|`. -/
theorem coeffD_mul_pow_sub_half_le_card_boundedComposition {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    coeffD D * (alphaD D) ^ t - 1 / 2 ≤
      (Fintype.card (Combinatorics.BoundedComposition t D) : ℝ) := by
  rw [Combinatorics.card_boundedComposition]
  exact coeffD_mul_pow_sub_half_le_generalizedFib hD t

/-- Upper bound `|C_{t, D}| ≤ d_D * α_D ^ t + 1 / 2`. -/
theorem card_boundedComposition_le_coeffD_mul_pow_add_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    (Fintype.card (Combinatorics.BoundedComposition t D) : ℝ) ≤
      coeffD D * (alphaD D) ^ t + 1 / 2 := by
  rw [Combinatorics.card_boundedComposition]
  exact generalizedFib_le_coeffD_mul_pow_add_half hD t

end Papers.arxiv_2402_10437
