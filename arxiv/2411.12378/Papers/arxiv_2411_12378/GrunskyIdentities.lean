module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "An
   improvement of the estimates of the modulus of the Hankel determinants of second and third
   order for the class $\mathcal{S}$ of univalent functions", arXiv:2411.12378,
   https://arxiv.org/abs/2411.12378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12378.OddLiftCoefficients

/-!
# Third-Row Lebedev Grunsky Relations and Hankel Determinant Bounds via $F_1$ and $F_2$

This module formalizes the third-row Faber–Grunsky coefficient relations for $\omega_{33}$ and
$\omega_{35}$ (Equations (7), (11), and (14)) of the odd square-root lift
$f_2(z) = \sqrt{f(z^2)}$, together with the Section 2 algebraic reductions of the Hankel
determinants $H_2(2)$ and $H_3(1)$ and their modulus bounds
$|H_2(2)| \le F_1(|\omega_{11}|, |\omega_{13}|)$ and
$|H_3(1)| \le F_2(|\omega_{11}|, |\omega_{13}|)$.

## Main declarations

* `Papers.arxiv_2411_12378.oddGrunskyCoeff_three_three`,
  `Papers.arxiv_2411_12378.lebedev_grunsky_rel_five`,
  `Papers.arxiv_2411_12378.oddGrunskyCoeff_three_five`,
  `Papers.arxiv_2411_12378.lebedev_grunsky_rel_six`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_four_eq_oddGrunskyCoeff`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_five_eq_oddGrunskyCoeff`: Equations (11), (14), and
  the remaining four Lebedev identities of Equation (7).
* `Papers.arxiv_2411_12378.taylorHankelDet_two_two_eq_oddGrunskyCoeff_three_three`,
  `Papers.arxiv_2411_12378.taylorHankelDet_two_two_eq_oddGrunskyCoeff`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_two_two_le_sum`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_two_two_le_hankelBoundF1`: $H_2(2)$ in terms of
  Grunsky coefficients and Equation (12).
* `Papers.arxiv_2411_12378.taylorHankelDet_three_one_eq_oddGrunskyCoeff`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_three_one_le_sum`,
  `Papers.arxiv_2411_12378.two_mul_oddGrunskyCoeff_one_three_sub_sq_eq`,
  `Papers.arxiv_2411_12378.norm_two_mul_oddGrunskyCoeff_one_three_sub_sq_le_one`,
  `Papers.arxiv_2411_12378.two_mul_norm_oddGrunskyCoeff_one_seven_mul_le`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_three_one_le_hankelBoundF2`: $H_3(1)$ in terms
  of Grunsky coefficients and Equations (16), (18), and (19).

## Source correspondence

In `main.tex`:

* `\label{eq 7}` (lines 253–262, relations 3–6): `taylorCoeffZero_four_eq_oddGrunskyCoeff`,
  `taylorCoeffZero_five_eq_oddGrunskyCoeff`, `lebedev_grunsky_rel_five`,
  `lebedev_grunsky_rel_six`.
* `\label{eq 11}` (lines 317–323): `oddGrunskyCoeff_three_three`,
  `taylorHankelDet_two_two_eq_oddGrunskyCoeff_three_three`,
  `taylorHankelDet_two_two_eq_oddGrunskyCoeff`,
  `norm_taylorHankelDet_two_two_le_sum`.
* `\label{eq 12}` (lines 325–327): `norm_taylorHankelDet_two_two_le_hankelBoundF1`.
* `\label{eq 14}` (lines 364–366): `oddGrunskyCoeff_three_five`.
* Lines 378–379: `taylorHankelDet_three_one_eq_oddGrunskyCoeff`.
* `\label{eq 16-2}` (lines 383–389): `norm_taylorHankelDet_three_one_le_sum`.
* `\label{eq 18}` (lines 397–423): `two_mul_oddGrunskyCoeff_one_three_sub_sq_eq`,
  `norm_two_mul_oddGrunskyCoeff_one_three_sub_sq_le_one`,
  `two_mul_norm_oddGrunskyCoeff_one_seven_mul_le`,
  `norm_taylorHankelDet_three_one_le_hankelBoundF2`.

## Formalization Notes

None.
-/

public section

open Complex PaperLib.Complex
open scoped LaurentSeries

namespace Papers.arxiv_2411_12378

/-! ### Third-row Faber–Grunsky coefficients $\omega_{33}$ and $\omega_{35}$ -/

private lemma faberPoly_three_of_zero {c : ℕ → ℂ} (hc0 : c 0 = 0) (hc2 : c 2 = 0) :
    Polynomial.faberPoly c 3 = Polynomial.X ^ 3 - Polynomial.C (3 * c 1) * Polynomial.X := by
  have h1 := Polynomial.faberPoly_one c
  have h2 := Polynomial.faberPoly_succ_succ c 0
  have h3 := Polynomial.faberPoly_succ_succ c 1
  simp only [hc0, hc2, map_zero, sub_zero, Finset.Icc_eq_empty (by norm_num : ¬1 ≤ 0),
    Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, mul_zero] at h1 h2 h3
  rw [h1] at h2 h3
  rw [h2] at h3
  rw [h3]
  push_cast
  simp only [map_mul, map_ofNat]
  ring

private lemma simplePoleLaurent_eq_single_mul_coe (c : ℕ → ℂ) :
    LaurentSeries.simplePoleLaurent c =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        (HahnSeries.ofPowerSeries ℤ ℂ) (1 + PowerSeries.X * PowerSeries.mk c) := by
  ext n
  rw [HahnSeries.coeff_single_mul, one_mul]
  rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c hlt,
      PowerSeries.coeff_coe, ite_eq_left (by omega)]
  · rw [LaurentSeries.coeff_simplePoleLaurent_neg_one, sub_self,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    rw [LaurentSeries.coeff_simplePoleLaurent_natCast,
      show (k : ℤ) - (-1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega,
      HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_simplePoleLaurent_cube (c : ℕ → ℂ) (n : ℕ) :
    (LaurentSeries.simplePoleLaurent c ^ 3).coeff (n : ℤ) =
      PowerSeries.coeff (n + 3) ((1 + PowerSeries.X * PowerSeries.mk c) ^ 3) := by
  let P : PowerSeries ℂ := 1 + PowerSeries.X * PowerSeries.mk c
  have hcube : LaurentSeries.simplePoleLaurent c ^ 3 =
      HahnSeries.single (-3 : ℤ) (1 : ℂ) * (HahnSeries.ofPowerSeries ℤ ℂ) (P ^ 3) := by
    rw [simplePoleLaurent_eq_single_mul_coe c, mul_pow, ← RingHom.map_pow]
    have hs3 : (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ^ 3 =
        HahnSeries.single (-3 : ℤ) (1 : ℂ) := by
      rw [pow_three, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      norm_num
    rw [hs3]
  rw [hcube, HahnSeries.coeff_single_mul, one_mul,
    show (n : ℤ) - (-3 : ℤ) = ((n + 3 : ℕ) : ℤ) by omega]
  exact PowerSeries.coeff_coe ((1 + PowerSeries.X * PowerSeries.mk c) ^ 3) (n + 3)

private lemma grunskyCoeff_three_three_of_even_zero {c : ℕ → ℂ}
    (hc0 : c 0 = 0) (hc2 : c 2 = 0) (hc4 : c 4 = 0) :
    Polynomial.grunskyCoeff c 3 3 = 3 * c 5 + 3 * c 1 * c 3 + c 1 ^ 3 := by
  let S : PowerSeries ℂ := PowerSeries.X * PowerSeries.mk c
  have hexp : (1 + S) ^ 3 = 1 + 3 * S + 3 * (S * S) + S * (S * S) := by ring
  rw [Polynomial.grunskyCoeff_def, faberPoly_three_of_zero hc0 hc2]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, HahnSeries.coeff_sub,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
    LaurentSeries.coeff_simplePoleLaurent_natCast, coeff_simplePoleLaurent_cube]
  change PowerSeries.coeff 6 ((1 + S) ^ 3) - 3 * c 1 * c 3 = _
  rw [hexp]
  simp only [map_add, PowerSeries.coeff_C_mul,
    show (3 : PowerSeries ℂ) = PowerSeries.C 3 from rfl,
    PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, S]
  simp only [PowerSeries.coeff_X, PowerSeries.coeff_mk, hc0, hc2, hc4]
  norm_num
  ring

private lemma grunskyCoeff_three_five_of_even_zero {c : ℕ → ℂ}
    (hc0 : c 0 = 0) (hc2 : c 2 = 0) (hc4 : c 4 = 0) (hc6 : c 6 = 0) :
    Polynomial.grunskyCoeff c 3 5 =
      3 * c 7 + 3 * c 1 * c 5 + 3 * c 3 ^ 2 + 3 * c 1 ^ 2 * c 3 := by
  let S : PowerSeries ℂ := PowerSeries.X * PowerSeries.mk c
  have hexp : (1 + S) ^ 3 = 1 + 3 * S + 3 * (S * S) + S * (S * S) := by ring
  rw [Polynomial.grunskyCoeff_def, faberPoly_three_of_zero hc0 hc2]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, HahnSeries.coeff_sub,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
    LaurentSeries.coeff_simplePoleLaurent_natCast, coeff_simplePoleLaurent_cube]
  change PowerSeries.coeff 8 ((1 + S) ^ 3) - 3 * c 1 * c 5 = _
  rw [hexp]
  simp only [map_add, PowerSeries.coeff_C_mul,
    show (3 : PowerSeries ℂ) = PowerSeries.C 3 from rfl,
    PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, S]
  simp only [PowerSeries.coeff_X, PowerSeries.coeff_mk, hc0, hc2, hc4, hc6]
  norm_num
  ring

/-- Equation (11): for $f \in \mathcal{S}$,
$\omega_{33} = \omega_{15} - \omega_{11}\omega_{13} + \frac{1}{3}\omega_{11}^3$. -/
theorem oddGrunskyCoeff_three_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    oddGrunskyCoeff f 3 3 =
      oddGrunskyCoeff f 1 5 - oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
        (1 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 3 := by
  have hc1 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 1)
  have hc3 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 3)
  have hc5 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 5)
  rw [oddGrunskyCoeff_apply, schlichtGrunskyCoeff_apply,
    grunskyCoeff_three_three_of_even_zero (exteriorLaurentCoeff_oddLift_zero hf)
      (exteriorLaurentCoeff_oddLift_two hf) (exteriorLaurentCoeff_oddLift_four hf)]
  have h1 : exteriorLaurentCoeff (rootTransformDisc 2 f) 1 = -oddGrunskyCoeff f 1 1 := by
    linear_combination hc1
  have h3 : exteriorLaurentCoeff (rootTransformDisc 2 f) 3 = -oddGrunskyCoeff f 1 3 := by
    linear_combination hc3
  have h5 : exteriorLaurentCoeff (rootTransformDisc 2 f) 5 = -oddGrunskyCoeff f 1 5 := by
    linear_combination hc5
  rw [h1, h3, h5]; ring

/-- Equation (7), fifth relation:
$3\omega_{15} - 3\omega_{11}\omega_{13} + \omega_{11}^3 - 3\omega_{33} = 0$. -/
theorem lebedev_grunsky_rel_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    3 * oddGrunskyCoeff f 1 5 - 3 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
      (oddGrunskyCoeff f 1 1) ^ 3 - 3 * oddGrunskyCoeff f 3 3 = 0 := by
  rw [oddGrunskyCoeff_three_three hf]; ring

/-- Equation (14): for $f \in \mathcal{S}$,
$\omega_{35} = \omega_{17} - \omega_{11}\omega_{15} + \omega_{11}^2\omega_{13} - \omega_{13}^2$. -/
theorem oddGrunskyCoeff_three_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    oddGrunskyCoeff f 3 5 =
      oddGrunskyCoeff f 1 7 - oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5 +
        (oddGrunskyCoeff f 1 1) ^ 2 * oddGrunskyCoeff f 1 3 -
        (oddGrunskyCoeff f 1 3) ^ 2 := by
  have hc1 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 1)
  have hc3 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 3)
  have hc5 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 5)
  have hc7 := oddGrunskyCoeff_one f (by norm_num : 1 ≤ 7)
  rw [oddGrunskyCoeff_apply, schlichtGrunskyCoeff_apply,
    grunskyCoeff_three_five_of_even_zero (exteriorLaurentCoeff_oddLift_zero hf)
      (exteriorLaurentCoeff_oddLift_two hf) (exteriorLaurentCoeff_oddLift_four hf)
      (exteriorLaurentCoeff_oddLift_six hf)]
  have h1 : exteriorLaurentCoeff (rootTransformDisc 2 f) 1 = -oddGrunskyCoeff f 1 1 := by
    linear_combination hc1
  have h3 : exteriorLaurentCoeff (rootTransformDisc 2 f) 3 = -oddGrunskyCoeff f 1 3 := by
    linear_combination hc3
  have h5 : exteriorLaurentCoeff (rootTransformDisc 2 f) 5 = -oddGrunskyCoeff f 1 5 := by
    linear_combination hc5
  have h7 : exteriorLaurentCoeff (rootTransformDisc 2 f) 7 = -oddGrunskyCoeff f 1 7 := by
    linear_combination hc7
  rw [h1, h3, h5, h7]; ring

/-- Equation (7), sixth relation:
$\omega_{17} - \omega_{35} - \omega_{11}\omega_{33} - \omega_{13}^2
+ \frac{1}{3}\omega_{11}^4 = 0$. -/
theorem lebedev_grunsky_rel_six {f : ℂ → ℂ} (hf : IsSchlicht f) :
    oddGrunskyCoeff f 1 7 - oddGrunskyCoeff f 3 5 -
      oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 3 3 -
      (oddGrunskyCoeff f 1 3) ^ 2 + (1 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 4 = 0 := by
  rw [oddGrunskyCoeff_three_five hf, oddGrunskyCoeff_three_three hf]; ring

/-- Equation (7), third relation:
$a_4 = 2\omega_{33} + 8\omega_{11}\omega_{13} + \frac{10}{3}\omega_{11}^3$. -/
theorem taylorCoeffZero_four_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 4 =
      2 * oddGrunskyCoeff f 3 3 + 8 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
        (10 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 3 := by
  rw [taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five hf, oddGrunskyCoeff_three_three hf]; ring

/-- Equation (7), fourth relation:
$a_5 = 2\omega_{35} + 8\omega_{11}\omega_{33} + 5\omega_{13}^2 + 18\omega_{11}^2\omega_{13}
+ \frac{7}{3}\omega_{11}^4$. -/
theorem taylorCoeffZero_five_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 5 =
      2 * oddGrunskyCoeff f 3 5 + 8 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 3 3 +
        5 * (oddGrunskyCoeff f 1 3) ^ 2 +
        18 * (oddGrunskyCoeff f 1 1) ^ 2 * oddGrunskyCoeff f 1 3 +
        (7 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 4 := by
  rw [taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven hf, oddGrunskyCoeff_three_five hf,
    oddGrunskyCoeff_three_three hf]
  ring

/-! ### Section 2: Reductions of $H_2(2)$ and $H_3(1)$ to $F_1$ and $F_2$ -/

/-- Expression of $H_2(2)$ in terms of $\omega_{11}, \omega_{13}, \omega_{33}$ (line 314):
$H_2(2) = 4\omega_{11}\omega_{33} - \frac{7}{3}\omega_{11}^4 - 4\omega_{13}^2
+ 4\omega_{11}^2\omega_{13}$. -/
theorem taylorHankelDet_two_two_eq_oddGrunskyCoeff_three_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorHankelDet f 2 2 =
      4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 3 3 -
        (7 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 4 - 4 * (oddGrunskyCoeff f 1 3) ^ 2 +
        4 * (oddGrunskyCoeff f 1 1) ^ 2 * oddGrunskyCoeff f 1 3 := by
  rw [taylorHankelDet_two_two, taylorCoeffZero_two_eq_oddGrunskyCoeff hf,
    taylorCoeffZero_three_eq_oddGrunskyCoeff hf, taylorCoeffZero_four_eq_oddGrunskyCoeff hf]
  ring

/-- Expression of $H_2(2)$ in terms of $\omega_{11}, \omega_{13}, \omega_{15}$ (line 321):
$H_2(2) = 4\omega_{11}\omega_{15} - \omega_{11}^4 - 4\omega_{13}^2$. -/
theorem taylorHankelDet_two_two_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorHankelDet f 2 2 =
      4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5 -
        (oddGrunskyCoeff f 1 1) ^ 4 - 4 * (oddGrunskyCoeff f 1 3) ^ 2 := by
  rw [taylorHankelDet_two_two_eq_oddGrunskyCoeff_three_three hf, oddGrunskyCoeff_three_three hf]
  ring

/-- Triangle-inequality bound on $|H_2(2)|$ (line 323):
$|H_2(2)| \le 4|\omega_{11}||\omega_{15}| + |\omega_{11}|^4 + 4|\omega_{13}|^2$. -/
theorem norm_taylorHankelDet_two_two_le_sum {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ ≤
      4 * ‖oddGrunskyCoeff f 1 1‖ * ‖oddGrunskyCoeff f 1 5‖ +
        ‖oddGrunskyCoeff f 1 1‖ ^ 4 + 4 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 := by
  rw [taylorHankelDet_two_two_eq_oddGrunskyCoeff hf]
  have h1 := norm_sub_le
    (4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5 - (oddGrunskyCoeff f 1 1) ^ 4)
    (4 * (oddGrunskyCoeff f 1 3) ^ 2)
  have h2 := norm_sub_le
    (4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5) ((oddGrunskyCoeff f 1 1) ^ 4)
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2
  linarith

/-- Equation (12): for every univalent function $f \in \mathcal{S}$,
$|H_2(2)| \le F_1(|\omega_{11}|, |\omega_{13}|)$. -/
theorem norm_taylorHankelDet_two_two_le_hankelBoundF1 {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ ≤
      hankelBoundF1 ‖oddGrunskyCoeff f 1 1‖ ‖oddGrunskyCoeff f 1 3‖ := by
  have hsum := norm_taylorHankelDet_two_two_le_sum hf
  have h15 := norm_oddGrunskyCoeff_one_five_le hf
  have hmul := mul_le_mul_of_nonneg_left h15 (by positivity : 0 ≤ 4 * ‖oddGrunskyCoeff f 1 1‖)
  have hring : 4 * ‖oddGrunskyCoeff f 1 1‖ *
      (1 / Real.sqrt 5 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2)) =
      4 / Real.sqrt 5 * ‖oddGrunskyCoeff f 1 1‖ *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) := by ring
  rw [hankelBoundF1_apply]
  linarith

/-- Expression of $H_3(1)$ in terms of $\omega_{11}, \omega_{13}, \omega_{15}, \omega_{17}$
(lines 378–379):
$H_3(1) = 2\omega_{17}(2\omega_{13} - \omega_{11}^2) + 4\omega_{11}\omega_{13}\omega_{15}
+ 2\omega_{11}^3\omega_{15} - 3\omega_{11}^2\omega_{13}^2 - 2\omega_{13}^3 - 4\omega_{15}^2$. -/
theorem taylorHankelDet_three_one_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorHankelDet f 3 1 =
      2 * oddGrunskyCoeff f 1 7 * (2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2) +
        4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 * oddGrunskyCoeff f 1 5 +
        2 * (oddGrunskyCoeff f 1 1) ^ 3 * oddGrunskyCoeff f 1 5 -
        3 * (oddGrunskyCoeff f 1 1) ^ 2 * (oddGrunskyCoeff f 1 3) ^ 2 -
        2 * (oddGrunskyCoeff f 1 3) ^ 3 - 4 * (oddGrunskyCoeff f 1 5) ^ 2 := by
  rw [taylorHankelDet_three_one hf.isNormalizedAnalytic,
    taylorCoeffZero_two_eq_oddGrunskyCoeff hf,
    taylorCoeffZero_three_eq_oddGrunskyCoeff hf,
    taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five hf,
    taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven hf]
  ring

/-- Equation (16): triangle-inequality bound on $|H_3(1)|$:
$|H_3(1)| \le 2|\omega_{17}||2\omega_{13} - \omega_{11}^2|
+ 4|\omega_{11}||\omega_{13}||\omega_{15}| + 2|\omega_{11}|^3|\omega_{15}|
+ 3|\omega_{11}|^2|\omega_{13}|^2 + 2|\omega_{13}|^3 + 4|\omega_{15}|^2$. -/
theorem norm_taylorHankelDet_three_one_le_sum {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 3 1‖ ≤
      2 * ‖oddGrunskyCoeff f 1 7‖ * ‖2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2‖ +
        4 * ‖oddGrunskyCoeff f 1 1‖ * ‖oddGrunskyCoeff f 1 3‖ * ‖oddGrunskyCoeff f 1 5‖ +
        2 * ‖oddGrunskyCoeff f 1 1‖ ^ 3 * ‖oddGrunskyCoeff f 1 5‖ +
        3 * ‖oddGrunskyCoeff f 1 1‖ ^ 2 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 +
        2 * ‖oddGrunskyCoeff f 1 3‖ ^ 3 + 4 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 := by
  rw [taylorHankelDet_three_one_eq_oddGrunskyCoeff hf]
  let t1 := 2 * oddGrunskyCoeff f 1 7 * (2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2)
  let t2 := 4 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 * oddGrunskyCoeff f 1 5
  let t3 := 2 * (oddGrunskyCoeff f 1 1) ^ 3 * oddGrunskyCoeff f 1 5
  let t4 := 3 * (oddGrunskyCoeff f 1 1) ^ 2 * (oddGrunskyCoeff f 1 3) ^ 2
  let t5 := 2 * (oddGrunskyCoeff f 1 3) ^ 3
  let t6 := 4 * (oddGrunskyCoeff f 1 5) ^ 2
  have h1 := norm_sub_le (t1 + t2 + t3 - t4 - t5) t6
  have h2 := norm_sub_le (t1 + t2 + t3 - t4) t5
  have h3 := norm_sub_le (t1 + t2 + t3) t4
  have h4 := norm_add_le (t1 + t2) t3
  have h5 := norm_add_le t1 t2
  dsimp only [t1, t2, t3, t4, t5, t6] at h1 h2 h3 h4 h5
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2 h3 h4 h5
  linarith

/-- Line 399 identity: $2\omega_{13} - \omega_{11}^2 = a_3 - a_2^2$. -/
theorem two_mul_oddGrunskyCoeff_one_three_sub_sq_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2 =
      taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2 := by
  rw [taylorCoeffZero_two_eq_oddGrunskyCoeff hf, taylorCoeffZero_three_eq_oddGrunskyCoeff hf]
  ring

/-- Line 403 inequality: $|2\omega_{13} - \omega_{11}^2| \le 1$ for $f \in \mathcal{S}$. -/
theorem norm_two_mul_oddGrunskyCoeff_one_three_sub_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2‖ ≤ 1 := by
  rw [two_mul_oddGrunskyCoeff_one_three_sub_sq_eq hf]
  exact norm_taylorCoeffZero_three_sub_sq_le_one hf

/-- Equation (18): for $f \in \mathcal{S}$,
$2|\omega_{17}||2\omega_{13} - \omega_{11}^2| \le
\frac{2}{\sqrt{7}}\sqrt{1 - |\omega_{11}|^2 - 3|\omega_{13}|^2}$. -/
theorem two_mul_norm_oddGrunskyCoeff_one_seven_mul_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    2 * ‖oddGrunskyCoeff f 1 7‖ * ‖2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2‖ ≤
      2 / Real.sqrt 7 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) := by
  have h1 := norm_two_mul_oddGrunskyCoeff_one_three_sub_sq_le_one hf
  have h17 := norm_oddGrunskyCoeff_one_seven_le hf
  have hsqrt : Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 -
      5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2) ≤
      Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 5‖])
  have h17' : ‖oddGrunskyCoeff f 1 7‖ ≤
      1 / Real.sqrt 7 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) :=
    h17.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hmul : 2 * ‖oddGrunskyCoeff f 1 7‖ *
      ‖2 * oddGrunskyCoeff f 1 3 - (oddGrunskyCoeff f 1 1) ^ 2‖ ≤
      2 * ‖oddGrunskyCoeff f 1 7‖ * 1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hring : 2 * (1 / Real.sqrt 7 *
      Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2)) * 1 =
      2 / Real.sqrt 7 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) := by ring
  linarith

/-- Equation (19) inequality (lines 418–421): for every univalent function $f \in \mathcal{S}$,
$|H_3(1)| \le F_2(|\omega_{11}|, |\omega_{13}|)$. -/
theorem norm_taylorHankelDet_three_one_le_hankelBoundF2 {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 3 1‖ ≤
      hankelBoundF2 ‖oddGrunskyCoeff f 1 1‖ ‖oddGrunskyCoeff f 1 3‖ := by
  have hsum := norm_taylorHankelDet_three_one_le_sum hf
  have h18 := two_mul_norm_oddGrunskyCoeff_one_seven_mul_le hf
  have h15_sq : 4 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 ≤
      4 / 5 - 4 / 5 * ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 12 / 5 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 := by
    have h := norm_oddGrunskyCoeff_one_one_three_five_sq_le_one hf
    linarith
  have h5_ge_one : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv5 : 1 / Real.sqrt 5 ≤ 1 := div_le_one_of_le₀ h5_ge_one (by positivity)
  have h15 : ‖oddGrunskyCoeff f 1 5‖ ≤
      Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) := by
    refine (norm_oddGrunskyCoeff_one_five_le hf).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hinv5 (Real.sqrt_nonneg _)
  have hmid := mul_le_mul_of_nonneg_left h15
    (by positivity : 0 ≤ 4 * ‖oddGrunskyCoeff f 1 1‖ * ‖oddGrunskyCoeff f 1 3‖ +
      2 * ‖oddGrunskyCoeff f 1 1‖ ^ 3)
  rw [hankelBoundF2_apply]
  linarith

end Papers.arxiv_2411_12378
