module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Series
   associated with a forgotten identity of N\"orlund", arXiv:2410.22343 (v1),
   https://arxiv.org/abs/2410.22343. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Analysis.SpecialFunctions.NorlundDigamma
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Series Identities for `π` from Section 2 of `arXiv:2410.22343v1`

Formalizes Section 2 of Kunle Adegoke and Robert Frontczak, *Series associated with a forgotten
identity of Nörlund* (`arXiv:2410.22343v1`), deriving inverse-factorial series for `π` and
trigonometric values from `Complex.hasSum_norlundDigamma`:

* `thm_series_pi` (`k = 2` summability via a product bound against `n ^ (-3 / 2)` and `k ≥ 3`
  via Nörlund's series at `z = 1 / k`, `h = 1 - 2 / k`), plus `pi_id1`–`pi_id4`.
* Strip tangent series `thm2_series_pi` (`-1 / 2 < z.re < 1 / 2`), shifted real form
  `thm2_series_pi_of_real`, and specializations at `z = 1 / 3`, `1 / 4`, and `1 / 5`.

## Main declarations

* `Papers.arxiv_2410_22343.hasSum_thm_series_pi`,
  `Papers.arxiv_2410_22343.summable_series_pi`, `Papers.arxiv_2410_22343.thm_series_pi`
* `Papers.arxiv_2410_22343.hasSum_pi_id1`, `Papers.arxiv_2410_22343.pi_id1`
* `Papers.arxiv_2410_22343.hasSum_pi_id2`, `Papers.arxiv_2410_22343.pi_id2`
* `Papers.arxiv_2410_22343.hasSum_pi_id3`, `Papers.arxiv_2410_22343.pi_id3`
* `Papers.arxiv_2410_22343.hasSum_pi_id4`, `Papers.arxiv_2410_22343.pi_id4`
* `Papers.arxiv_2410_22343.hasSum_thm2_series_pi`, `Papers.arxiv_2410_22343.thm2_series_pi`
* `Papers.arxiv_2410_22343.hasSum_thm2_series_pi_of_real`,
  `Papers.arxiv_2410_22343.thm2_series_pi_of_real`
* `Papers.arxiv_2410_22343.thm2_series_pi_one_third`,
  `Papers.arxiv_2410_22343.thm2_series_pi_one_fourth`,
  `Papers.arxiv_2410_22343.hasSum_pi_id_one_fifth`, `Papers.arxiv_2410_22343.pi_id_one_fifth`

## Source correspondence

* `main.tex`:
  - Previews (L169, L172): `pi_id1`, `pi_id_one_fifth`.
  - `\label{thm_series_pi}` (L194–198): `hasSum_thm_series_pi`, `summable_series_pi`,
    `thm_series_pi`; `\eqref{pi_id1}`–`\eqref{pi_id4}` (L200–212): `pi_id1`–`pi_id4`.
  - `\label{thm2_series_pi}`, `\eqref{thm2_pi_id}` (L222–226): `hasSum_thm2_series_pi`,
    `thm2_series_pi`; `z = 1 / 3`, `1 / 4`, `1 / 5` (L227–231): `thm2_series_pi_one_third`,
    `thm2_series_pi_one_fourth`, `hasSum_pi_id_one_fifth`, `pi_id_one_fifth`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22343

open Filter Finset Set
open scoped Real Topology

/-! ### Private Helpers -/

private lemma prod_Icc_one_eq_prod_range {α : Type*} [CommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, f j = ∏ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Finset.prod_range_succ, ih]

private lemma prod_Icc_two_mul_div (a b c d : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, ((2 * a * j - 2 * b) / (c * j + d)) =
      (2 : ℝ) ^ m * ∏ j ∈ Finset.Icc 1 m, ((a * j - b) / (c * j + d)) := by
  have hconst : (2 : ℝ) ^ m = ∏ _j ∈ Finset.range m, (2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range, hconst, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma even_odd_prod_sq_le (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (2 * (j : ℝ) / (2 * (j : ℝ) + 1))) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), mul_pow]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    have hmul := mul_le_mul_of_nonneg_right ih
      (sq_nonneg (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) + 1)))
    refine hmul.trans ?_
    have halg : (1 / ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) + 1)) ^ 2 =
        4 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) + 1) ^ 2 := by
      field_simp [hm1.ne', hden.ne']; ring
    rw [halg, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      div_le_div_iff₀ (sq_pos_of_pos hden) hm2]
    nlinarith

private lemma summable_series_pi_two :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) *
      ∏ j ∈ Finset.Icc 1 (n + 1), (((2 : ℝ) * j - ((2 : ℝ) - 2)) / ((2 : ℝ) * j + 1))) := by
  have hp : Summable (fun n : ℕ ↦ (((n : ℝ) + 2) ^ (3 / 2 : ℝ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      (add_left_injective 2)).congr fun n ↦ by simp
  refine hp.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun j hj ↦
      div_nonneg (by
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        linarith) (by positivity))) (fun n ↦ ?_)
  have hprod_eq :
      ∏ j ∈ Finset.Icc 1 (n + 1), (((2 : ℝ) * j - ((2 : ℝ) - 2)) / ((2 : ℝ) * j + 1)) =
        ∏ j ∈ Finset.Icc 1 (n + 1), (2 * (j : ℝ) / (2 * (j : ℝ) + 1)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_eq]
  have hnn : 0 ≤ ∏ j ∈ Finset.Icc 1 (n + 1), (2 * (j : ℝ) / (2 * (j : ℝ) + 1)) :=
    Finset.prod_nonneg fun j _ ↦ by positivity
  have hsq := even_odd_prod_sq_le (n + 1)
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring] at hsq
  have hprod_le : ∏ j ∈ Finset.Icc 1 (n + 1), (2 * (j : ℝ) / (2 * (j : ℝ) + 1)) ≤
      Real.sqrt (1 / ((n : ℝ) + 2)) := by
    rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  calc
    1 / ((n : ℝ) + 2) * ∏ j ∈ Finset.Icc 1 (n + 1), (2 * (j : ℝ) / (2 * (j : ℝ) + 1))
      ≤ 1 / ((n : ℝ) + 2) * Real.sqrt (1 / ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (((n : ℝ) + 2) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← mul_inv,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn2, Real.rpow_one]

private lemma norlund_cot_term_zero {k : ℕ} (hk : 2 ≤ k) :
    Complex.norlundDigammaTerm ((k : ℂ)⁻¹) (1 - 2 * (k : ℂ)⁻¹) 0 = (k : ℂ) - 2 := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Complex.norlundDigammaTerm_def]
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, Finset.range_one, Finset.prod_singleton,
    sub_zero, add_zero]
  field_simp [hk_ne]

private lemma natCast_inv_add_natCast_ne_zero {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (k : ℂ)⁻¹ + (m : ℂ) ≠ 0 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [show (k : ℂ)⁻¹ + (m : ℂ) = (((k : ℝ)⁻¹ + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma norlund_cot_term_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Complex.norlundDigammaTerm ((k : ℂ)⁻¹) (1 - 2 * (k : ℂ)⁻¹) (n + 1) =
      ((k : ℂ) - 2) * (1 / ((n : ℂ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1),
          (((k : ℂ) * j - ((k : ℂ) - 2)) / ((k : ℂ) * j + 1))) := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Complex.norlundDigammaTerm_def, show n + 1 + 1 = (n + 1) + 1 by omega,
    Finset.prod_range_succ' (fun j : ℕ ↦ (1 - 2 * (k : ℂ)⁻¹) - j) (n + 1),
    Finset.prod_range_succ' (fun j : ℕ ↦ (k : ℂ)⁻¹ + j) (n + 1)]
  simp only [Nat.cast_zero, sub_zero, add_zero]
  have hneg : (-1 : ℂ) ^ (n + 1) *
      ∏ j ∈ Finset.range (n + 1), (1 - 2 * (k : ℂ)⁻¹ - ((j + 1 : ℕ) : ℂ)) =
      ∏ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℂ) - (1 - 2 * (k : ℂ)⁻¹)) := by
    rw [show (-1 : ℂ) ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), (-1 : ℂ) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hdiv_prod :
      (∏ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℂ) - (1 - 2 * (k : ℂ)⁻¹))) /
          ∏ j ∈ Finset.range (n + 1), ((k : ℂ)⁻¹ + ((j + 1 : ℕ) : ℂ)) =
        ∏ j ∈ Finset.Icc 1 (n + 1),
          (((k : ℂ) * j - ((k : ℂ) - 2)) / ((k : ℂ) * j + 1)) := by
    rw [← Finset.prod_div_distrib, prod_Icc_one_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hden_ne : (k : ℂ) * ((j + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (k : ℝ) * (j + 1 : ℕ) + 1 ≠ 0)
    field_simp [hk_ne, hden_ne]; ring
  have hz_prod_ne : ∏ j ∈ Finset.range (n + 1), ((k : ℂ)⁻¹ + ((j + 1 : ℕ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ natCast_inv_add_natCast_ne_zero (by omega) (j + 1)
  have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [show ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 by push_cast; ring]
  calc
    (-1 : ℂ) ^ (n + 1) *
          ((∏ j ∈ Finset.range (n + 1), (1 - 2 * (k : ℂ)⁻¹ - ((j + 1 : ℕ) : ℂ))) *
            (1 - 2 * (k : ℂ)⁻¹)) /
        (((n : ℂ) + 2) *
          ((∏ j ∈ Finset.range (n + 1), ((k : ℂ)⁻¹ + ((j + 1 : ℕ) : ℂ))) * (k : ℂ)⁻¹))
      = ((1 - 2 * (k : ℂ)⁻¹) / (k : ℂ)⁻¹) * (1 / ((n : ℂ) + 2) *
          (((-1 : ℂ) ^ (n + 1) *
              ∏ j ∈ Finset.range (n + 1), (1 - 2 * (k : ℂ)⁻¹ - ((j + 1 : ℕ) : ℂ))) /
            ∏ j ∈ Finset.range (n + 1), ((k : ℂ)⁻¹ + ((j + 1 : ℕ) : ℂ)))) := by
          field_simp [hk_ne, hn2_ne, hz_prod_ne]
    _ = ((k : ℂ) - 2) * (1 / ((n : ℂ) + 2) * ∏ j ∈ Finset.Icc 1 (n + 1),
          (((k : ℂ) * j - ((k : ℂ) - 2)) / ((k : ℂ) * j + 1))) := by
          rw [hneg, hdiv_prod]; field_simp [hk_ne]

private lemma cot_pi_div_five :
    Real.cot (Real.pi / 5) = Real.sqrt (Real.goldenRatio ^ 3 / Real.sqrt 5) := by
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_eq : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]; ring
  have hcos_pos : 0 < Real.cos (Real.pi / 5) := hcos_eq ▸ half_pos Real.goldenRatio_pos
  have hcot_nonneg : 0 ≤ Real.cot (Real.pi / 5) :=
    Real.cot_eq_cos_div_sin (Real.pi / 5) ▸ div_nonneg hcos_pos.le hsin_pos.le
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h3_sub : 0 < 3 - Real.goldenRatio := by linarith [Real.goldenRatio_lt_two]
  have hφ_rel : Real.goldenRatio * (3 - Real.goldenRatio) = Real.sqrt 5 := by
    have h1 : Real.goldenRatio * (3 - Real.goldenRatio) = 2 * Real.goldenRatio - 1 := by
      linear_combination -hφ_sq
    rw [h1, Real.goldenRatio]; ring
  have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = (3 - Real.goldenRatio) / 4 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hcos_eq] at h1
    linear_combination h1 - (1 / 4 : ℝ) * hφ_sq
  have hcot_sq : Real.cot (Real.pi / 5) ^ 2 = Real.goldenRatio ^ 3 / Real.sqrt 5 := by
    rw [Real.cot_eq_cos_div_sin, div_pow, hcos_eq, hsin_sq, ← hφ_rel]
    field_simp [Real.goldenRatio_ne_zero, h3_sub.ne']; ring
  rw [← Real.sqrt_sq hcot_nonneg, hcot_sq]

private lemma tan_pi_div_five :
    Real.tan (Real.pi / 5) = Real.sqrt (Real.sqrt 5 / Real.goldenRatio ^ 3) := by
  rw [← Real.cot_inv_eq_tan, cot_pi_div_five]
  have hφ_pos : 0 < Real.goldenRatio ^ 3 := pow_pos Real.goldenRatio_pos 3
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.sqrt_div hφ_pos.le, inv_div, Real.sqrt_div h5_pos.le]

private lemma ne_intCast_of_re_mem_Ioo {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) (m : ℤ) :
    w ≠ m := by
  intro hm; have hre := congrArg Complex.re hm
  rw [Complex.intCast_re] at hre
  rcases le_or_gt m 0 with hm0 | hm1
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith

private lemma strip_inv_re_pos {z : ℂ} (hz : z.re < 1 / 2) (k : ℕ) :
    (1 / 2 : ℂ) - z + k ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.natCast_re, Complex.zero_re] at hre
  norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma strip_half_sub_ne_int {z : ℂ} (hz1 : -(1 / 2 : ℝ) < z.re) (hz2 : z.re < 1 / 2)
    (n : ℤ) : (1 / 2 : ℂ) - z ≠ n := by
  refine ne_intCast_of_re_mem_Ioo ?_ ?_ n <;>
    · simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith

private lemma strip_two_mul_sub_odd_ne_zero {z : ℂ} (hz : z.re < 1 / 2) (j : ℕ) :
    2 * z - (2 * (j : ℂ) + 1) ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-! ### Main Results of Section 2 -/

/-- `HasSum` form of `thm_series_pi` (`main.tex:197`) for every integer `k ≥ 2`. -/
theorem hasSum_thm_series_pi {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ ((k : ℝ) - 2) * (1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (((k : ℝ) * j - ((k : ℝ) - 2)) / ((k : ℝ) * j + 1))))
      (Real.pi * Real.cot (Real.pi / k) - ((k : ℝ) - 2)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hcot : Real.cot (Real.pi / 2) = 0 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    simp only [Nat.cast_ofNat, sub_self, zero_mul, hcot, mul_zero, sub_zero]
    exact hasSum_zero
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hinv_pos : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
    have hinv_lt : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk1
    have hre_pos : 0 < ((k : ℂ)⁻¹ + (1 - 2 * (k : ℂ)⁻¹)).re := by
      rw [show (k : ℂ)⁻¹ + (1 - 2 * (k : ℂ)⁻¹) = (((1 - (k : ℝ)⁻¹ : ℝ) : ℂ)) by push_cast; ring,
        Complex.ofReal_re]
      linarith
    have hkinv_re : ((k : ℂ)⁻¹).re = (k : ℝ)⁻¹ := by
      rw [show (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hnot_int : ∀ m : ℤ, (k : ℂ)⁻¹ ≠ m :=
      ne_intCast_of_re_mem_Ioo (hkinv_re ▸ hinv_pos) (hkinv_re ▸ hinv_lt)
    have hs := Complex.hasSum_norlundDigamma (natCast_inv_add_natCast_ne_zero (by omega)) hre_pos
    have hdiff : Complex.digamma ((k : ℂ)⁻¹ + (1 - 2 * (k : ℂ)⁻¹)) - Complex.digamma ((k : ℂ)⁻¹) =
        ((Real.pi * Real.cot (Real.pi / k) : ℝ) : ℂ) := by
      rw [show (k : ℂ)⁻¹ + (1 - 2 * (k : ℂ)⁻¹) = 1 - (k : ℂ)⁻¹ by ring,
        Complex.digamma_one_sub hnot_int, add_sub_cancel_left]
      push_cast; rw [div_eq_mul_inv]
    rw [hdiff] at hs
    have hs' := (hasSum_nat_add_iff' 1).mpr hs
    rw [Finset.sum_range_one, norlund_cot_term_zero hk] at hs'
    have hshift : HasSum (fun n : ℕ ↦
        Complex.norlundDigammaTerm ((k : ℂ)⁻¹) (1 - 2 * (k : ℂ)⁻¹) (n + 1))
        (((Real.pi * Real.cot (Real.pi / k) - ((k : ℝ) - 2) : ℝ) : ℂ)) := by
      simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hs'
    refine Complex.hasSum_ofReal.mp (hshift.congr_fun fun n ↦ ?_)
    rw [norlund_cot_term_succ hk n]; push_cast; rfl

/-- Summability of the inner inverse-factorial series in `thm_series_pi` (`main.tex:197`)
for every integer `k ≥ 2`, including the boundary case `k = 2`. -/
theorem summable_series_pi {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) *
      ∏ j ∈ Finset.Icc 1 (n + 1), (((k : ℝ) * j - ((k : ℝ) - 2)) / ((k : ℝ) * j + 1))) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact summable_series_pi_two
  · have hk_sub_ne : (k : ℝ) - 2 ≠ 0 := by
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    exact ((hasSum_thm_series_pi hk).summable.mul_left (((k : ℝ) - 2)⁻¹)).congr fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hk_sub_ne, one_mul]

/-- **Identity `thm_series_pi`** (`main.tex:194–198`): for every integer `k ≥ 2`,
`(k - 2) * (1 + ∑' n, 1 / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (k * j - (k - 2)) / (k * j + 1))`
equals `π * cot (π / k)`. -/
theorem thm_series_pi {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) - 2) * (1 + ∑' n : ℕ, 1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (((k : ℝ) * j - ((k : ℝ) - 2)) / ((k : ℝ) * j + 1))) =
      Real.pi * Real.cot (Real.pi / k) := by
  have hts := (hasSum_thm_series_pi hk).tsum_eq
  rw [tsum_mul_left] at hts
  linear_combination hts

/-- `HasSum` form of `pi_id1` (`main.tex:169, 201`). -/
theorem hasSum_pi_id1 :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((3 * (j : ℝ) - 1) / (3 * (j : ℝ) + 1)))
      (Real.pi / Real.sqrt 3 - 1) := by
  have h := hasSum_thm_series_pi (k := 3) (by decide)
  have hcot : Real.cot (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
  rw [hcot, show Real.pi * (1 / Real.sqrt 3) - (3 - 2) = Real.pi / Real.sqrt 3 - 1 by ring] at h
  exact h.congr_fun fun n ↦ by rw [show (3 : ℝ) - 2 = 1 by norm_num, one_mul]

/-- **Identity `pi_id1`** (`main.tex:169, 201`):
`1 + ∑' n, 1 / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (3 * j - 1) / (3 * j + 1) = π / √3`. -/
theorem pi_id1 :
    1 + ∑' n : ℕ, 1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((3 * (j : ℝ) - 1) / (3 * (j : ℝ) + 1)) =
      Real.pi / Real.sqrt 3 := by
  linarith [hasSum_pi_id1.tsum_eq]

/-- `HasSum` form of `pi_id2` (`main.tex:204`). -/
theorem hasSum_pi_id2 :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((2 * (j : ℝ) - 1) / (4 * (j : ℝ) + 1)))
      (Real.pi / 2 - 1) := by
  have h := (hasSum_thm_series_pi (k := 4) (by decide)).div_const 2
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
  rw [hcot, show (Real.pi * 1 - (4 - 2)) / 2 = Real.pi / 2 - 1 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hprod := prod_Icc_two_mul_div 2 1 4 1 (n + 1)
  rw [show (4 : ℝ) - 2 = 2 by norm_num]
  simp only [show 2 * (2 : ℝ) = 4 by norm_num, show 2 * (1 : ℝ) = 2 by norm_num] at hprod
  rw [hprod]; ring

/-- **Identity `pi_id2`** (`main.tex:204`):
`1 + ∑' n, 2 ^ (n + 1) / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (2 * j - 1) / (4 * j + 1) = π / 2`. -/
theorem pi_id2 :
    1 + ∑' n : ℕ, (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((2 * (j : ℝ) - 1) / (4 * (j : ℝ) + 1)) =
      Real.pi / 2 := by
  linarith [hasSum_pi_id2.tsum_eq]

/-- `HasSum` form of `pi_id3` (`main.tex:207`). -/
theorem hasSum_pi_id3 :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((5 * (j : ℝ) - 3) / (5 * (j : ℝ) + 1)))
      (Real.pi / 3 * Real.sqrt (Real.goldenRatio ^ 3 / Real.sqrt 5) - 1) := by
  have h := (hasSum_thm_series_pi (k := 5) (by decide)).div_const 3
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at h
  rw [cot_pi_div_five, show (Real.pi * Real.sqrt (Real.goldenRatio ^ 3 / Real.sqrt 5) -
      (5 - 2)) / 3 = Real.pi / 3 * Real.sqrt (Real.goldenRatio ^ 3 / Real.sqrt 5) - 1 by ring] at h
  exact h.congr_fun fun n ↦ by rw [show (5 : ℝ) - 2 = 3 by norm_num]; ring

/-- **Identity `pi_id3`** (`main.tex:207`):
`1 + ∑' n, 1 / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (5 * j - 3) / (5 * j + 1)`
`= π / 3 * √(φ ^ 3 / √5)`. -/
theorem pi_id3 :
    1 + ∑' n : ℕ, 1 / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((5 * (j : ℝ) - 3) / (5 * (j : ℝ) + 1)) =
      Real.pi / 3 * Real.sqrt (Real.goldenRatio ^ 3 / Real.sqrt 5) := by
  linarith [hasSum_pi_id3.tsum_eq]

/-- `HasSum` form of `pi_id4` (`main.tex:211`). -/
theorem hasSum_pi_id4 :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((3 * (j : ℝ) - 2) / (6 * (j : ℝ) + 1)))
      (Real.sqrt 3 * Real.pi / 4 - 1) := by
  have h := (hasSum_thm_series_pi (k := 6) (by decide)).div_const 4
  have hcot : Real.cot (Real.pi / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  rw [show ((6 : ℕ) : ℝ) = 6 by norm_num] at h
  rw [hcot, show (Real.pi * Real.sqrt 3 - (6 - 2)) / 4 = Real.sqrt 3 * Real.pi / 4 - 1 by ring]
    at h
  refine h.congr_fun fun n ↦ ?_
  have hprod := prod_Icc_two_mul_div 3 2 6 1 (n + 1)
  rw [show (6 : ℝ) - 2 = 4 by norm_num]
  simp only [show 2 * (3 : ℝ) = 6 by norm_num, show 2 * (2 : ℝ) = 4 by norm_num] at hprod
  rw [hprod]; ring

/-- **Identity `pi_id4`** (`main.tex:211`):
`1 + ∑' n, 2 ^ (n + 1) / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (3 * j - 2) / (6 * j + 1) = √3 * π / 4`. -/
theorem pi_id4 :
    1 + ∑' n : ℕ, (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((3 * (j : ℝ) - 2) / (6 * (j : ℝ) + 1)) =
      Real.sqrt 3 * Real.pi / 4 := by
  linarith [hasSum_pi_id4.tsum_eq]

/-- `HasSum` form of `thm2_series_pi` / `thm2_pi_id` (`main.tex:222–226`): for `z : ℂ` with
`-1 / 2 < z.re < 1 / 2`,
`∑_{n=0}^∞ 2^(n + 1) / (n + 1) * ∏_{j=0}^n (2z - j) / (2z - (2j + 1)) = -π * tan(π * z)`. -/
theorem hasSum_thm2_series_pi {z : ℂ} (hz1 : -(1 / 2 : ℝ) < z.re) (hz2 : z.re < 1 / 2) :
    HasSum (fun n : ℕ ↦ (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1), ((2 * z - j) / (2 * z - (2 * (j : ℂ) + 1))))
      (-Real.pi * Complex.tan (Real.pi * z)) := by
  have hre : 0 < ((1 / 2 : ℂ) - z + 2 * z).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    norm_num; linarith
  have hs := Complex.hasSum_norlundDigamma (strip_inv_re_pos hz2) hre
  have hdiff : Complex.digamma ((1 / 2 : ℂ) - z + 2 * z) - Complex.digamma ((1 / 2 : ℂ) - z) =
      Real.pi * Complex.tan (Real.pi * z) := by
    rw [show (1 / 2 : ℂ) - z + 2 * z = 1 - ((1 / 2 : ℂ) - z) by ring,
      Complex.digamma_one_sub (strip_half_sub_ne_int hz1 hz2), add_sub_cancel_left,
      show (Real.pi : ℂ) * ((1 / 2 : ℂ) - z) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * z by ring,
      Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub,
      ← Complex.tan_eq_sin_div_cos]
  rw [hdiff] at hs
  have hs_neg := hs.neg
  rw [← neg_mul] at hs_neg
  refine hs_neg.congr_fun fun n ↦ Eq.symm ?_
  rw [Complex.norlundDigammaTerm_def]
  have hden_prod : ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - z + j) =
      (-1 / 2 : ℂ) ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (2 * z - (2 * (j : ℂ) + 1)) := by
    rw [show (-1 / 2 : ℂ) ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), (-1 / 2 : ℂ) by
        rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hodd_prod_ne : ∏ j ∈ Finset.range (n + 1), (2 * z - (2 * (j : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ strip_two_mul_sub_odd_ne_zero hz2 j
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hhalf_ne : (-1 / 2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign : -((-1 : ℂ) ^ n / ((-1 / 2 : ℂ) ^ (n + 1))) = (2 : ℂ) ^ (n + 1) := by
    have hpow_ne : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (-1 / 2 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1) by rw [← div_pow],
      pow_succ]
    field_simp [hpow_ne]
  rw [hden_prod, Finset.prod_div_distrib,
    show -((-1 : ℂ) ^ n * (∏ j ∈ Finset.range (n + 1), (2 * z - j)) /
      (((n : ℂ) + 1) * ((-1 / 2 : ℂ) ^ (n + 1) *
        ∏ j ∈ Finset.range (n + 1), (2 * z - (2 * (j : ℂ) + 1))))) =
      (-((-1 : ℂ) ^ n / (-1 / 2 : ℂ) ^ (n + 1))) / ((n : ℂ) + 1) *
        ((∏ j ∈ Finset.range (n + 1), (2 * z - j)) /
          ∏ j ∈ Finset.range (n + 1), (2 * z - (2 * (j : ℂ) + 1))) by
      field_simp [hn1, hhalf_ne, hodd_prod_ne],
    hsign]

/-- **Identity `thm2_series_pi` / `thm2_pi_id`** (`main.tex:222–226`): for all `z : ℂ` with
`-1 / 2 < z.re < 1 / 2`,
`∑' n, 2 ^ (n + 1) / (n + 1) * ∏ j ∈ range (n + 1), (2 * z - j) / (2 * z - (2 * j + 1))`
equals `-π * tan(π * z)`. -/
theorem thm2_series_pi {z : ℂ} (hz1 : -(1 / 2 : ℝ) < z.re) (hz2 : z.re < 1 / 2) :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1), ((2 * z - j) / (2 * z - (2 * (j : ℂ) + 1))) =
      -Real.pi * Complex.tan (Real.pi * z) :=
  (hasSum_thm2_series_pi hz1 hz2).tsum_eq

/-- Real shifted `HasSum` specialization of `thm2_pi_id` for `-(1 / 2 : ℝ) < x < 1 / 2`
with `x ≠ 0`. -/
theorem hasSum_thm2_series_pi_of_real {x : ℝ} (hx1 : -(1 / 2 : ℝ) < x) (hx2 : x < 1 / 2)
    (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (((j : ℝ) - 2 * x) / (2 * (j : ℝ) + 1 - 2 * x)))
      (Real.pi * Real.tan (Real.pi * x) * (1 - 2 * x) / (4 * x) - 1) := by
  have hz1 : -(1 / 2 : ℝ) < (x : ℂ).re := by simpa using hx1
  have hz2 : (x : ℂ).re < 1 / 2 := by simpa using hx2
  have hs := hasSum_thm2_series_pi hz1 hz2
  have hrhs : (-Real.pi : ℂ) * Complex.tan (Real.pi * (x : ℂ)) =
      ((-Real.pi * Real.tan (Real.pi * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_tan, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [hrhs] at hs
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hs'
  simp only [Nat.cast_zero, zero_add, pow_one, div_one, Finset.range_one, Finset.prod_singleton,
    sub_zero, mul_zero] at hs'
  have hterm0 : (2 : ℂ) * ((2 * (x : ℂ)) / (2 * (x : ℂ) - 1)) =
      ((4 * x / (2 * x - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hterm0, ← Complex.ofReal_sub] at hs'
  have hs_real : HasSum (fun n : ℕ ↦ (4 * x / (2 * x - 1)) *
      ((2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (((j : ℝ) - 2 * x) / (2 * (j : ℝ) + 1 - 2 * x))))
      (-Real.pi * Real.tan (Real.pi * x) - 4 * x / (2 * x - 1)) := by
    refine Complex.hasSum_ofReal.mp (hs'.congr_fun fun n ↦ ?_)
    have hsplit :
        ∏ j ∈ Finset.range (n + 2),
          ((2 * (x : ℂ) - j) / (2 * (x : ℂ) - (2 * (j : ℂ) + 1))) =
          ((2 * (x : ℂ)) / (2 * (x : ℂ) - 1)) *
            ∏ j ∈ Finset.Icc 1 (n + 1),
              (((j : ℂ) - 2 * (x : ℂ)) / (2 * (j : ℂ) + 1 - 2 * (x : ℂ))) := by
      rw [Finset.prod_range_succ'
          (fun j : ℕ ↦ (2 * (x : ℂ) - j) / (2 * (x : ℂ) - (2 * (j : ℂ) + 1))) (n + 1),
        prod_Icc_one_eq_prod_range, mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hodd := strip_two_mul_sub_odd_ne_zero hz2 (j + 1)
        have hden_ne : 2 * ((j + 1 : ℕ) : ℂ) + 1 - 2 * (x : ℂ) ≠ 0 :=
          fun heq ↦ hodd (by linear_combination -heq)
        field_simp [hden_ne, hodd]; ring
    rw [show n + 1 + 1 = n + 2 by omega] at *
    rw [hsplit]
    have hx_ne' : 2 * (x : ℂ) - 1 ≠ 0 := by simpa using strip_two_mul_sub_odd_ne_zero hz2 0
    push_cast
    rw [show (2 : ℂ) ^ (n + 2) = 2 * (2 : ℂ) ^ (n + 1) by rw [pow_succ']]
    field_simp [hx_ne']; ring
  have h2x1 : 2 * x - 1 ≠ 0 := by linarith
  have hcoef : 4 * x / (2 * x - 1) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hx0) h2x1
  have hlim : (-Real.pi * Real.tan (Real.pi * x) - 4 * x / (2 * x - 1)) / (4 * x / (2 * x - 1)) =
      Real.pi * Real.tan (Real.pi * x) * (1 - 2 * x) / (4 * x) - 1 := by
    rw [sub_div, div_self hcoef, div_div_eq_mul_div]; ring
  have hdiv := hs_real.div_const (4 * x / (2 * x - 1))
  rw [hlim] at hdiv
  exact hdiv.congr_fun fun n ↦ (mul_div_cancel_left₀ _ hcoef).symm

/-- Real shifted `tsum` specialization of `thm2_pi_id` (`main.tex:225`) for
`-(1 / 2 : ℝ) < x < 1 / 2` with `x ≠ 0`. -/
theorem thm2_series_pi_of_real {x : ℝ} (hx1 : -(1 / 2 : ℝ) < x) (hx2 : x < 1 / 2)
    (hx0 : x ≠ 0) :
    1 + ∑' n : ℕ, (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (((j : ℝ) - 2 * x) / (2 * (j : ℝ) + 1 - 2 * x)) =
      Real.pi * Real.tan (Real.pi * x) * (1 - 2 * x) / (4 * x) := by
  linarith [(hasSum_thm2_series_pi_of_real hx1 hx2 hx0).tsum_eq]

/-- Specialization of `thm2_series_pi` at `z = 1 / 3` (`main.tex:227`), summing to `-(√3 * π)`. -/
theorem thm2_series_pi_one_third :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          ((2 * (1 / 3 : ℂ) - j) / (2 * (1 / 3 : ℂ) - (2 * (j : ℂ) + 1))) =
      -((Real.sqrt 3 * Real.pi : ℝ) : ℂ) := by
  have h := thm2_series_pi (z := 1 / 3) (by norm_num) (by norm_num)
  have htan : Complex.tan (Real.pi * (1 / 3 : ℂ)) = (Real.sqrt 3 : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_tan, Real.tan_pi_div_three]
  rw [h, htan]; push_cast; ring

/-- Specialization of `thm2_series_pi` at `z = 1 / 4` (`main.tex:228`), summing to `-π`. -/
theorem thm2_series_pi_one_fourth :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          ((2 * (1 / 4 : ℂ) - j) / (2 * (1 / 4 : ℂ) - (2 * (j : ℂ) + 1))) =
      -(Real.pi : ℂ) := by
  have h := thm2_series_pi (z := 1 / 4) (by norm_num) (by norm_num)
  have htan : Complex.tan (Real.pi * (1 / 4 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one]
  rw [h, htan, mul_one]

/-- `HasSum` form of the `z = 1 / 5` specialization of `thm2_pi_id` (`main.tex:172, 230`). -/
theorem hasSum_pi_id_one_fifth :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((5 * (j : ℝ) - 2) / (10 * (j : ℝ) + 3)))
      (3 * Real.pi / 4 * Real.sqrt (Real.sqrt 5 / Real.goldenRatio ^ 3) - 1) := by
  have h := hasSum_thm2_series_pi_of_real (x := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 5 : ℝ) = Real.pi / 5 by ring, tan_pi_div_five,
    show Real.pi * Real.sqrt (Real.sqrt 5 / Real.goldenRatio ^ 3) * (1 - 2 * (1 / 5)) /
        (4 * (1 / 5)) - 1 =
      3 * Real.pi / 4 * Real.sqrt (Real.sqrt 5 / Real.goldenRatio ^ 3) - 1 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hden : 10 * (j : ℝ) + 3 ≠ 0 := by positivity
  have hden' : 2 * (j : ℝ) + 1 - 2 * (1 / 5 : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [div_eq_div_iff hden hden']; ring

/-- **Identity `pi_id_one_fifth`** (`main.tex:172, 230`), the `z = 1 / 5` specialization of
`thm2_pi_id`:
`1 + ∑' n, 2 ^ (n + 1) / (n + 2) * ∏ j ∈ Icc 1 (n + 1), (5 * j - 2) / (10 * j + 3)`
`= 3 * π / 4 * √(√5 / φ ^ 3)`. -/
theorem pi_id_one_fifth :
    1 + ∑' n : ℕ, (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) *
        ∏ j ∈ Finset.Icc 1 (n + 1), ((5 * (j : ℝ) - 2) / (10 * (j : ℝ) + 3)) =
      3 * Real.pi / 4 * Real.sqrt (Real.sqrt 5 / Real.goldenRatio ^ 3) := by
  linarith [hasSum_pi_id_one_fifth.tsum_eq]

end Papers.arxiv_2410_22343
