module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v2),
   https://arxiv.org/abs/2403.19693v2, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19693.CubicFamily
public import Papers.arxiv_2403_19693.Defs
public import Papers.arxiv_2403_19693.LinearFamily
public import Papers.arxiv_2403_19693.LowerBranchMinimax
public import Papers.arxiv_2403_19693.QuadraticFamily
public import Papers.arxiv_2403_19693.QuarticFamily
public import Papers.arxiv_2403_19693.StatementA
public import Papers.arxiv_2403_19693.StatementB
public import Papers.arxiv_2403_19693.UpperBranchMinimax

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Approximations of the Sinc Function and Maximum Deviations

This module formalizes the boundary coincidence identities, upper-bound maximum deviations,
lower-bound maximum deviations, and minimax approximation summaries for `Real.sinc` on
`(0, π / 2)` from Miloš Mićović and Branko Malešević, *"Jordan-Type Inequalities and
Stratification"* (`arXiv:2403.19693v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.bestUpperBound_T2_eq_A`,
  `Papers.arxiv_2403_19693.bestLowerBound_A_eq_B`: exact coincidence of the optimal quadratic
  upper bound with the upper-branch threshold bound at `q2A = 2`, and of the optimal upper-branch
  lower bound at `q1A = 2 / (π - 2)` with the optimal lower-branch lower bound at `q2B`.
* `Papers.arxiv_2403_19693.table1_row1_erratum`,
  `Papers.arxiv_2403_19693.table1_row1_maxDeviation`,
  `Papers.arxiv_2403_19693.table1_row2_maxDeviation`,
  `Papers.arxiv_2403_19693.table1_row3_maxDeviation`,
  `Papers.arxiv_2403_19693.table1_row4_maxDeviation`,
  `Papers.arxiv_2403_19693.table1_row5_maxDeviation`: exact closed-form formulas and certified
  decimal enclosures for the maximum deviations of the five upper bounds of `Real.sinc` on
  `(0, π / 2)`.
* `Papers.arxiv_2403_19693.table2_row1_maxDeviation`,
  `Papers.arxiv_2403_19693.table2_row2_maxDeviation`,
  `Papers.arxiv_2403_19693.table2_row3_maxDeviation`,
  `Papers.arxiv_2403_19693.table2_row4_maxDeviation`,
  `Papers.arxiv_2403_19693.table2_row5_maxDeviation`: exact closed-form formulas and certified
  decimal enclosures for the maximum deviations of the five lower bounds of `Real.sinc` on
  `(0, π / 2)`.
* `Papers.arxiv_2403_19693.table3_row1_minimax`,
  `Papers.arxiv_2403_19693.table3_row2_minimax`,
  `Papers.arxiv_2403_19693.table3_row3_minimax`,
  `Papers.arxiv_2403_19693.table3_row4_minimax`,
  `Papers.arxiv_2403_19693.table3_row5_minimax`,
  `Papers.arxiv_2403_19693.table3_row6_minimax`: summary minimax approximation theorems for the
  six stratified Jordan-type families on `(0, π / 2)`.

## Source correspondence

* `arXiv.TeX`:
  - Section 4.2 prose identities (lines 1884–1885 and 1914–1915):
    `bestUpperBound_T2_eq_A`, `bestLowerBound_A_eq_B`.
  - Table 1 (`\label{table_upper_bounds}`, lines 1887–1909):
    `table1_row1_erratum`, `table1_row1_maxDeviation`..`table1_row5_maxDeviation`.
  - Table 2 (`\label{table_lower_bounds}`, lines 1917–1937):
    `table2_row1_maxDeviation`..`table2_row5_maxDeviation`.
  - Table 3 (`\label{table_minimax_approximations}`, lines 1944–1967):
    `table3_row1_minimax`..`table3_row6_minimax`.

## Formalization Notes

* In Table 1, Row 1 (`\label{table_upper_bounds}`, `arXiv:2403.19693v2`, line 1896), the maximum
  deviation of `(2 / π) + (2 / π ^ 2) * (π - 2 * x)` from `Real.sinc x` on `(0, π / 2)` is printed
  as `(π - 4) / π = 0.27323...`. Because `π < 4`, `(π - 4) / π < 0` (`table1_row1_erratum`),
  whereas the maximum absolute deviation is `(4 - π) / π = 0.27323954...`
  (`table1_row1_maxDeviation`).
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Coincidence Identities Between Optimal Family Bounds -/

/-- The optimal quadratic upper-bound parameter `p2T2 = (π - 2) / π ^ 3` coincides with
`coeffA q2A`, and `jordanPhiT2 p2T2` agrees with `jordanPhiA q2A` on `[0, ∞)`. -/
theorem bestUpperBound_T2_eq_A :
    coeffA q2A = p2T2 ∧
      (∀ x ≥ 0, jordanPhiT2 p2T2 x = jordanPhiA q2A x) ∧
      (∀ x ≥ 0,
        2 / Real.pi + p2T2 * (Real.pi ^ 2 - 4 * x ^ 2) =
          2 / Real.pi + coeffA q2A * (Real.pi ^ q2A - (2 * x) ^ q2A)) := by
  have hc : coeffA q2A = p2T2 := by rw [q2A_def, p2T2_eq_coeffA_two]
  have hpow : ∀ x : ℝ, (2 * x) ^ (2 : ℝ) = 4 * x ^ 2 := fun x ↦ by rw [Real.rpow_two]; ring
  refine ⟨hc, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [jordanPhiT2_apply, jordanPhiA_apply, hc, q2A_def, Real.rpow_two, hpow]
  · rw [hc, q2A_def, Real.rpow_two, hpow]

/-- The lower critical exponent `q1A = 2 / (π - 2)` of the upper-branch family equals the upper
critical exponent `q2B` of the lower-branch family, with identical coefficients
`coeffA q1A = coeffB q2B` and identical residual functions `jordanPhiA q1A = jordanPhiB q2B`. -/
theorem bestLowerBound_A_eq_B :
    q1A = q2B ∧ coeffA q1A = coeffB q2B ∧ ∀ x : ℝ, jordanPhiA q1A x = jordanPhiB q2B x := by
  have hq : q1A = q2B := by rw [q1A_def, q2B_def]
  have hc : coeffA q1A = coeffB q2B := by
    rw [← hq, coeffA_apply, coeffB_apply, q1A_def]
    have hsub : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
    have hpow : Real.pi ^ (2 / (Real.pi - 2) + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hsub, hpow]
  refine ⟨hq, hc, fun x ↦ ?_⟩
  rw [jordanPhiA_apply, jordanPhiB_apply, hc, hq]

/-! ### General Endpoint and Unimodal Deviation Infrastructure -/

private lemma Ioo_pi_div_two_nonempty : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma bddAbove_abs_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (Real.pi / 2))) :
    BddAbove ((fun x ↦ |f x|) '' Ioo 0 (Real.pi / 2)) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove.mono
    (Set.image_mono Ioo_subset_Icc_self)

private lemma sSup_abs_eq_neg_zero_of_strictMonoOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)))
    (hf_mono : StrictMonoOn f (Icc 0 (Real.pi / 2)))
    (hf_pi : f (Real.pi / 2) = 0) :
    sSup ((fun x ↦ |f x|) '' Ioo 0 (Real.pi / 2)) = -f 0 := by
  have hbdd := bddAbove_abs_of_continuousOn hf_cont
  have hle : sSup ((fun x ↦ |f x|) '' Ioo 0 (Real.pi / 2)) ≤ -f 0 := by
    refine csSup_le (Ioo_pi_div_two_nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx_lt0 : f x < 0 := by
      conv_rhs => rw [← hf_pi]
      exact hf_mono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr Real.pi_div_two_pos.le) hx.2
    have h0_lt : f 0 < f x :=
      hf_mono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1
    rw [abs_of_neg hx_lt0]; linarith
  have h0_neg : f 0 < 0 := by
    conv_rhs => rw [← hf_pi]
    exact hf_mono (left_mem_Icc.mpr Real.pi_div_two_pos.le)
      (right_mem_Icc.mpr Real.pi_div_two_pos.le) Real.pi_div_two_pos
  have htend0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf_cont.continuousWithinAt (left_mem_Icc.mpr Real.pi_div_two_pos.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT Real.pi_div_two_pos)
  have hge : -f 0 ≤ sSup ((fun x ↦ |f x|) '' Ioo 0 (Real.pi / 2)) := by
    rw [← abs_of_neg h0_neg]
    refine le_of_tendsto htend0.abs ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  exact le_antisymm hle hge

private lemma sSup_abs_eq_zero_of_strictAntiOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)))
    (hf_anti : StrictAntiOn f (Icc 0 (Real.pi / 2)))
    (hf_pi : f (Real.pi / 2) = 0) :
    sSup ((fun x ↦ |f x|) '' Ioo 0 (Real.pi / 2)) = f 0 := by
  have h := sSup_abs_eq_neg_zero_of_strictMonoOn hf_cont.neg hf_anti.neg (by simp [hf_pi])
  simpa only [Pi.neg_apply, abs_neg, neg_neg] using h

private lemma lt_of_hasDerivAt_neg_of_strictMonoOn_right {f : ℝ → ℝ} {a m : ℝ}
    (ha : a ∈ Ioo 0 (Real.pi / 2)) (hmono : StrictMonoOn f (Icc m (Real.pi / 2)))
    {d : ℝ} (hd : HasDerivAt f d a) (hd_neg : d < 0) : a < m := by
  by_contra hle
  have hma : m ≤ a := not_lt.mp hle
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (a + t) - f a) < 0 ∧ t ∈ Ioo 0 (Real.pi / 2 - a) :=
    (ht.eventually (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsGT (sub_pos.mpr ha.2))
  obtain ⟨t, ⟨hsl, ht0, ht_ub⟩⟩ := hev.exists
  rw [smul_eq_mul] at hsl
  have hlt_f : f (a + t) < f a := by
    by_contra hge
    have hnn : 0 ≤ t⁻¹ * (f (a + t) - f a) :=
      mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (not_lt.mp hge))
    linarith
  have hgt_f : f a < f (a + t) :=
    hmono ⟨hma, ha.2.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

private lemma lt_of_hasDerivAt_pos_of_strictAntiOn_left {f : ℝ → ℝ} {b m : ℝ}
    (hb : b ∈ Ioo 0 (Real.pi / 2)) (hanti : StrictAntiOn f (Icc 0 m))
    {d : ℝ} (hd : HasDerivAt f d b) (hd_pos : 0 < d) : m < b := by
  by_contra hle
  have hbm : b ≤ m := not_lt.mp hle
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsLT_le_nhdsNE 0)
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      0 < t⁻¹ • (f (b + t) - f b) ∧ t ∈ Ioo (-b) 0 :=
    (ht.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT (neg_lt_zero.mpr hb.1))
  obtain ⟨t, ⟨hsl, ht_lb, ht0⟩⟩ := hev.exists
  rw [smul_eq_mul] at hsl
  have hlt_f : f (b + t) < f b := by
    by_contra hge
    have hnp : t⁻¹ * (f (b + t) - f b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) (sub_nonneg.mpr (not_lt.mp hge))
    linarith
  have hgt_f : f b < f (b + t) :=
    hanti ⟨by linarith, by linarith⟩ ⟨hb.1.le, hbm⟩ (by linarith)
  linarith

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

/-- General two-sided enclosure for `supAbsError jordanPhiA (Ioo 0 (π / 2)) q` when `jordanPhiA q`
is nonpositive on `(0, π / 2)` with a unique interior minimum `m` bracketed by `a` and `b`. -/
private lemma jordanPhiA_supAbsError_bounds_of_min {q m a b : ℝ} (hq : 0 < q)
    (hm : m ∈ Ioo 0 (Real.pi / 2))
    (hanti : StrictAntiOn (jordanPhiA q) (Icc 0 m))
    (hmono : StrictMonoOn (jordanPhiA q) (Icc m (Real.pi / 2)))
    (hmin : IsMinOn (jordanPhiA q) (Ioo 0 (Real.pi / 2)) m)
    (hnonpos : ∀ x ∈ Ioo 0 (Real.pi / 2), jordanPhiA q x ≤ 0)
    (ha : a ∈ Ioo 0 (Real.pi / 2)) (hb : b ∈ Ioo 0 (Real.pi / 2))
    (hda : sincNumer₁ a + q * (Real.pi - 2) / 2 * (2 * a / Real.pi) ^ (q + 1) < 0)
    (hdb : 0 < sincNumer₁ b + q * (Real.pi - 2) / 2 * (2 * b / Real.pi) ^ (q + 1)) :
    -jordanPhiA q a ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ∧
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ≤
        1 - Real.sinc b - (2 * a / Real.pi) ^ q * (1 - 2 / Real.pi) := by
  have hbdd := bddAbove_abs_of_continuousOn
    ((continuousOn_jordanPhiA hq).mono fun _ hx ↦ hx.1)
  have hlb : -jordanPhiA q a ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q := by
    calc -jordanPhiA q a ≤ |jordanPhiA q a| := neg_le_abs _
      _ ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q := abs_le_supAbsError hbdd ha
  have ham : a < m := lt_of_hasDerivAt_neg_of_strictMonoOn_right ha hmono
    (hasDerivAt_jordanPhiA_x ha.1) (div_neg_of_neg_of_pos hda (sq_pos_of_pos ha.1))
  have hmb : m < b := lt_of_hasDerivAt_pos_of_strictAntiOn_left hb hanti
    (hasDerivAt_jordanPhiA_x hb.1) (div_pos hdb (sq_pos_of_pos hb.1))
  have hsup_le : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ≤ -jordanPhiA q m := by
    refine supAbsError_le Ioo_pi_div_two_nonempty fun x hx ↦ ?_
    rw [abs_of_nonpos (hnonpos x hx)]
    exact neg_le_neg (hmin hx)
  have hsinc_le : Real.sinc b ≤ Real.sinc m :=
    (Real.strictAntiOn_sinc_Icc ⟨hm.1.le, by linarith [hm.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hmb).le
  have hpow_le : (2 * a / Real.pi) ^ q ≤ (2 * m / Real.pi) ^ q :=
    Real.rpow_le_rpow (div_pos (mul_pos two_pos ha.1) Real.pi_pos).le
      (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) hq.le
  have h1m2 : 0 ≤ 1 - 2 / Real.pi :=
    sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  have hm_eq := jordanPhiA_eq (q := q) hm.1.le
  have hneg_m : -jordanPhiA q m ≤
      1 - Real.sinc b - (2 * a / Real.pi) ^ q * (1 - 2 / Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le h1m2
    linarith [hm_eq]
  exact ⟨hlb, hsup_le.trans hneg_m⟩

/-- General two-sided enclosure for `supAbsError jordanPhiA (Ioo 0 (π / 2)) q` when `jordanPhiA q`
is nonnegative on `(0, π / 2)` with a unique interior maximum `m` bracketed by `a` and `b`. -/
private lemma jordanPhiA_supAbsError_bounds_of_max {q m a b : ℝ} (hq : 0 < q)
    (hm : m ∈ Ioo 0 (Real.pi / 2))
    (hmono : StrictMonoOn (jordanPhiA q) (Icc 0 m))
    (hanti : StrictAntiOn (jordanPhiA q) (Icc m (Real.pi / 2)))
    (hmax : IsMaxOn (jordanPhiA q) (Ioo 0 (Real.pi / 2)) m)
    (hnonneg : ∀ x ∈ Ioo 0 (Real.pi / 2), 0 ≤ jordanPhiA q x)
    (ha : a ∈ Ioo 0 (Real.pi / 2)) (hb : b ∈ Ioo 0 (Real.pi / 2))
    (hda : 0 < sincNumer₁ a + q * (Real.pi - 2) / 2 * (2 * a / Real.pi) ^ (q + 1))
    (hdb : sincNumer₁ b + q * (Real.pi - 2) / 2 * (2 * b / Real.pi) ^ (q + 1) < 0) :
    jordanPhiA q a ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ∧
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ≤
        Real.sinc a - 1 + (2 * b / Real.pi) ^ q * (1 - 2 / Real.pi) := by
  have hbdd := bddAbove_abs_of_continuousOn
    ((continuousOn_jordanPhiA hq).mono fun _ hx ↦ hx.1)
  have hlb : jordanPhiA q a ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q := by
    calc jordanPhiA q a ≤ |jordanPhiA q a| := le_abs_self _
      _ ≤ supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q := abs_le_supAbsError hbdd ha
  have ham : a < m := lt_of_hasDerivAt_neg_of_strictMonoOn_right ha hanti.neg
    (hasDerivAt_jordanPhiA_x ha.1).neg
    (neg_neg_of_pos (div_pos hda (sq_pos_of_pos ha.1)))
  have hmb : m < b := lt_of_hasDerivAt_pos_of_strictAntiOn_left hb hmono.neg
    (hasDerivAt_jordanPhiA_x hb.1).neg
    (neg_pos.mpr (div_neg_of_neg_of_pos hdb (sq_pos_of_pos hb.1)))
  have hsup_le : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q ≤ jordanPhiA q m := by
    refine supAbsError_le Ioo_pi_div_two_nonempty fun x hx ↦ ?_
    rw [abs_of_nonneg (hnonneg x hx)]
    exact hmax hx
  have hsinc_le : Real.sinc m ≤ Real.sinc a :=
    (Real.strictAntiOn_sinc_Icc ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hm.1.le, by linarith [hm.2, Real.pi_pos]⟩ ham).le
  have hpow_le : (2 * m / Real.pi) ^ q ≤ (2 * b / Real.pi) ^ q :=
    Real.rpow_le_rpow (div_pos (mul_pos two_pos hm.1) Real.pi_pos).le
      (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) hq.le
  have h1m2 : 0 ≤ 1 - 2 / Real.pi :=
    sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  have hm_eq := jordanPhiA_eq (q := q) hm.1.le
  have hpos_m : jordanPhiA q m ≤
      Real.sinc a - 1 + (2 * b / Real.pi) ^ q * (1 - 2 / Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le h1m2
    linarith [hm_eq]
  exact ⟨hlb, hsup_le.trans hpos_m⟩

/-! ### Polynomial Unpackers and Rational `π` Certificates -/

private noncomputable def piLo : ℝ := 23657531 / 7530426
private noncomputable def piHi : ℝ := 30535979 / 9719904

private lemma piLo_lt_pi : piLo < Real.pi :=
  lt_trans (by rw [piLo]; norm_num) Real.pi_gt_d20

private lemma pi_lt_piHi : Real.pi < piHi :=
  lt_trans Real.pi_lt_d20 (by rw [piHi]; norm_num)

private lemma piLo_pos : 0 < piLo := by rw [piLo]; norm_num

private lemma sinPoly_eight_eq (x : ℝ) :
    sinPoly 8 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_nine_eq (x : ℝ) :
    sinPoly 9 x = sinPoly 8 x + x ^ 17 / 355687428096000 := by
  rw [sinPoly_succ 8 x]; norm_num [Nat.factorial]

private lemma cosPoly_seven_eq (x : ℝ) :
    cosPoly 7 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_eight_eq (x : ℝ) :
    cosPoly 8 x = cosPoly 7 x - x ^ 14 / 87178291200 := by
  rw [cosPoly_succ 7 x]; norm_num [Nat.factorial]; ring

private noncomputable def expPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k ! : ℝ)

private lemma expPoly_succ (n : ℕ) (x : ℝ) :
    expPoly (n + 1) x = expPoly n x + x ^ n / (n ! : ℝ) := Finset.sum_range_succ _ n

private lemma expPoly_eval_zero {n : ℕ} (hn : 1 ≤ n) : expPoly n 0 = 1 := by
  rw [expPoly, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h0; exact absurd (Finset.mem_range.mpr hn) h0

private lemma hasDerivAt_expPoly_neg (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ expPoly (n + 1) (-t)) (-expPoly n (-x)) x := by
  induction n with
  | zero =>
    have hfun : (fun t ↦ expPoly 1 (-t)) = fun _ ↦ (1 : ℝ) := by ext t; simp [expPoly]
    rw [hfun]; simpa [expPoly] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hterm : HasDerivAt (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n + 1)! : ℝ))
        (-((-x) ^ n / (n ! : ℝ))) x := by
      refine (((hasDerivAt_neg x).pow (n + 1)).div_const ((n + 1)! : ℝ)).congr_deriv ?_
      have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, hfac]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hne, hne1]
    have hfun : (fun t ↦ expPoly (n + 2) (-t)) =
        fun t ↦ expPoly (n + 1) (-t) + (-t) ^ (n + 1) / ((n + 1)! : ℝ) := by
      ext t; exact expPoly_succ (n + 1) (-t)
    rw [hfun, expPoly_succ]; convert ih.add hterm using 1; ring

private lemma expPoly_neg_bounds (k : ℕ) :
    (∀ t : ℝ, 0 < t → expPoly (2 * k + 2) (-t) < Real.exp (-t)) ∧
    (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly (2 * k + 1) (-t)) := by
  have step_up : ∀ m : ℕ, 1 ≤ m →
      (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly m (-t)) →
      (∀ t : ℝ, 0 < t → expPoly (m + 1) (-t) < Real.exp (-t)) := fun m _ hup t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) - expPoly (m + 1) (-s)
    have hmono : StrictMonoOn ψ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ ↦
        (((hasDerivAt_neg s).exp).continuousAt.sub
          (hasDerivAt_expPoly_neg m s).continuousAt).continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hd : HasDerivAt ψ (-Real.exp (-s) - -expPoly m (-s)) s :=
        ((hasDerivAt_neg s).exp.congr_deriv (by simp)).sub (hasDerivAt_expPoly_neg m s)
      rw [hd.deriv]; linarith [hup s hs]
    simpa [ψ, expPoly_eval_zero (Nat.succ_pos m)] using hmono self_mem_Ici ht.le ht
  have step_lo : ∀ m : ℕ, 1 ≤ m →
      (∀ t : ℝ, 0 < t → expPoly m (-t) < Real.exp (-t)) →
      (∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly (m + 1) (-t)) := fun m _ hlo t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ expPoly (m + 1) (-s) - Real.exp (-s)
    have hmono : StrictMonoOn ψ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ ↦
        ((hasDerivAt_expPoly_neg m s).continuousAt.sub
          ((hasDerivAt_neg s).exp).continuousAt).continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hd : HasDerivAt ψ (-expPoly m (-s) - -Real.exp (-s)) s :=
        (hasDerivAt_expPoly_neg m s).sub ((hasDerivAt_neg s).exp.congr_deriv (by simp))
      rw [hd.deriv]; linarith [hlo s hs]
    simpa [ψ, expPoly_eval_zero (Nat.succ_pos m)] using hmono self_mem_Ici ht.le ht
  induction k with
  | zero =>
    have h1 : ∀ t : ℝ, 0 < t → Real.exp (-t) < expPoly 1 (-t) := fun t ht ↦ by
      simpa [expPoly] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact ⟨step_up 1 le_rfl h1, h1⟩
  | succ k ih =>
    have h2k3 := step_lo (2 * k + 2) (by omega) ih.1
    exact ⟨step_up (2 * k + 3) (by omega) h2k3, h2k3⟩

private lemma expPoly_seven_eq (x : ℝ) :
    expPoly 7 x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

private lemma expPoly_eight_eq (x : ℝ) :
    expPoly 8 x = expPoly 7 x + x ^ 7 / 5040 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, expPoly_succ]; norm_num [Nat.factorial]

private lemma exp_eq_pow_sixteen (y : ℝ) : Real.exp y = Real.exp (y / 16) ^ 16 := by
  have sq_exp : ∀ z : ℝ, Real.exp (2 * z) = Real.exp z ^ 2 := fun z ↦ by
    rw [two_mul, Real.exp_add, sq]
  conv_lhs => rw [show y = 2 * (2 * (2 * (2 * (y / 16)))) by ring]
  rw [sq_exp, sq_exp, sq_exp, sq_exp]; ring

private lemma rpow_ge_of_expPoly {a a_lo q t1 r1 t3 r3 : ℝ}
    (ha_lo_pos : 0 < a_lo) (ha_lo : a_lo ≤ a) (hq : 0 < q)
    (ht1 : t1 < 0) (ht3 : t3 < 0) (hr3_0 : 0 ≤ r3)
    (h1 : expPoly 7 t1 ≤ r1) (h2 : r1 ^ 16 ≤ a_lo)
    (h3 : t3 ≤ q * t1) (h4 : r3 ≤ expPoly 8 t3) : r3 ^ 16 ≤ a ^ q := by
  have ha_pos : 0 < a := ha_lo_pos.trans_le ha_lo
  have hlt1 : Real.exp t1 < r1 := by
    have := (expPoly_neg_bounds 3).2 (-t1) (neg_pos.mpr ht1); rw [neg_neg] at this
    exact this.trans_le h1
  have hexp_a : Real.exp (16 * t1) < a := by
    rw [exp_eq_pow_sixteen, show 16 * t1 / 16 = t1 by ring]
    exact (pow_lt_pow_left₀ hlt1 (Real.exp_pos _).le (by norm_num)).trans_le (h2.trans ha_lo)
  have hmul : 16 * t3 < q * Real.log a :=
    (show 16 * t3 ≤ q * (16 * t1) by linarith).trans_lt
      (mul_lt_mul_of_pos_left ((Real.lt_log_iff_exp_lt ha_pos).mpr hexp_a) hq)
  have hlt3 : r3 < Real.exp t3 := by
    have := (expPoly_neg_bounds 3).1 (-t3) (neg_pos.mpr ht3); rw [neg_neg] at this
    exact h4.trans_lt this
  have hexp_z : r3 ^ 16 < Real.exp (16 * t3) := by
    rw [exp_eq_pow_sixteen, show 16 * t3 / 16 = t3 by ring]
    exact pow_lt_pow_left₀ hlt3 hr3_0 (by norm_num)
  rw [Real.rpow_def_of_pos ha_pos, mul_comm]
  exact (hexp_z.trans (Real.exp_lt_exp.mpr hmul)).le

private lemma rpow_le_of_expPoly {a a_hi q t2 r2 t4 r4 : ℝ}
    (ha_pos : 0 < a) (ha_hi : a ≤ a_hi) (hq : 0 < q)
    (ht2 : t2 < 0) (ht4 : t4 < 0) (hr2_0 : 0 ≤ r2)
    (h1 : r2 ≤ expPoly 8 t2) (h2 : a_hi ≤ r2 ^ 16)
    (h3 : q * t2 ≤ t4) (h4 : expPoly 7 t4 ≤ r4) : a ^ q ≤ r4 ^ 16 := by
  have hlt2 : r2 < Real.exp t2 := by
    have := (expPoly_neg_bounds 3).1 (-t2) (neg_pos.mpr ht2); rw [neg_neg] at this
    exact h1.trans_lt this
  have hexp_a : a < Real.exp (16 * t2) := by
    rw [exp_eq_pow_sixteen, show 16 * t2 / 16 = t2 by ring]
    exact (ha_hi.trans h2).trans_lt (pow_lt_pow_left₀ hlt2 hr2_0 (by norm_num))
  have hmul : q * Real.log a < 16 * t4 :=
    (mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp ha_pos).mpr hexp_a) hq).trans_le
      (by linarith)
  have hlt4 : Real.exp t4 < r4 := by
    have := (expPoly_neg_bounds 3).2 (-t4) (neg_pos.mpr ht4); rw [neg_neg] at this
    exact this.trans_le h4
  have hexp_z : Real.exp (16 * t4) < r4 ^ 16 := by
    rw [exp_eq_pow_sixteen, show 16 * t4 / 16 = t4 by ring]
    exact pow_lt_pow_left₀ hlt4 (Real.exp_pos _).le (by norm_num)
  rw [Real.rpow_def_of_pos ha_pos, mul_comm]
  exact ((Real.exp_lt_exp.mpr hmul).trans hexp_z).le

/-- Certified enclosure for `supAbsError jordanPhiA (Ioo 0 (π / 2)) n` at natural exponents
`n ≥ 2` where `jordanPhiA n` is nonpositive on `(0, π / 2)` with a unique interior minimum. -/
private lemma jordanPhiA_nat_min_enclosure {n : ℕ} {m a b lo hi : ℝ}
    (hn : 2 ≤ n) (hm : m ∈ Ioo 0 (Real.pi / 2))
    (hanti : StrictAntiOn (jordanPhiA (n : ℝ)) (Icc 0 m))
    (hmono : StrictMonoOn (jordanPhiA (n : ℝ)) (Icc m (Real.pi / 2)))
    (hmin : IsMinOn (jordanPhiA (n : ℝ)) (Ioo 0 (Real.pi / 2)) m)
    (ha_pos : 0 < a) (hab : a < b) (hb_ub : b < 3 / 2)
    (hc1 : a * cosPoly 7 a - sinPoly 8 a +
      (n : ℝ) * (piHi - 2) / 2 * (2 * a / piLo) ^ (n + 1) < 0)
    (hc2 : 0 < b * cosPoly 8 b - sinPoly 9 b +
      (n : ℝ) * (piLo - 2) / 2 * (2 * b / piHi) ^ (n + 1))
    (hc3 : lo < 1 - sinPoly 9 a / a - (2 * a / piLo) ^ n * (1 - 2 / piHi))
    (hc4 : 1 - sinPoly 8 b / b - (2 * a / piHi) ^ n * (1 - 2 / piLo) < hi) :
    lo < supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) (n : ℝ) ∧
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) (n : ℝ) < hi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqn : q2A ≤ (n : ℝ) := by
    rw [q2A_def]
    exact_mod_cast hn
  have hnonpos : ∀ x ∈ Ioo 0 (Real.pi / 2), jordanPhiA (n : ℝ) x ≤ 0 := fun x hx ↦
    ((statementA_part_iii hqn hx).1.trans_lt (statementA_part_iii hqn hx).2).le
  have ha_oo : a ∈ Ioo 0 (Real.pi / 2) := ⟨ha_pos, by linarith [Real.pi_gt_three]⟩
  have hb_oo : b ∈ Ioo 0 (Real.pi / 2) := ⟨ha_pos.trans hab, by linarith [Real.pi_gt_three]⟩
  have hpow_a1 : (2 * a / Real.pi) ^ ((n : ℝ) + 1) ≤ (2 * a / piLo) ^ (n + 1) := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_left₀ (div_pos (mul_pos two_pos ha_pos) Real.pi_pos).le
      (div_le_div_of_nonneg_left (by positivity) piLo_pos piLo_lt_pi.le) (n + 1)
  have hpow_b1 : (2 * b / piHi) ^ (n + 1) ≤ (2 * b / Real.pi) ^ ((n : ℝ) + 1) := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_left₀ (div_pos (mul_pos two_pos hb_oo.1) (Real.pi_pos.trans pi_lt_piHi)).le
      (div_le_div_of_nonneg_left (by positivity [hb_oo.1]) Real.pi_pos pi_lt_piHi.le) (n + 1)
  have hda :
      sincNumer₁ a + (n : ℝ) * (Real.pi - 2) / 2 * (2 * a / Real.pi) ^ ((n : ℝ) + 1) < 0 := by
    rw [sincNumer₁_eq]
    have hcos : Real.cos a < cosPoly 7 a := cos_lt_cosPoly_odd (k := 3) (by norm_num) ha_pos
    have hsin : sinPoly 8 a < Real.sin a := sinPoly_even_lt_sin 3 ha_pos
    have hm1 := mul_lt_mul_of_pos_left hcos ha_pos
    have hm2 : (n : ℝ) * (Real.pi - 2) / 2 * (2 * a / Real.pi) ^ ((n : ℝ) + 1) ≤
        (n : ℝ) * (piHi - 2) / 2 * (2 * a / piLo) ^ (n + 1) := by
      refine mul_le_mul ?_ hpow_a1
        (Real.rpow_nonneg (div_pos (mul_pos two_pos ha_pos) Real.pi_pos).le _)
        (div_nonneg (mul_nonneg hn_pos.le (by linarith [Real.pi_gt_three, pi_lt_piHi]))
          zero_le_two)
      nlinarith [pi_lt_piHi, hn_pos]
    linarith
  have hdb : 0 < sincNumer₁ b +
      (n : ℝ) * (Real.pi - 2) / 2 * (2 * b / Real.pi) ^ ((n : ℝ) + 1) := by
    rw [sincNumer₁_eq]
    have hcos : cosPoly 8 b < Real.cos b := cosPoly_even_lt_cos 3 hb_oo.1
    have hsin : Real.sin b < sinPoly 9 b := sin_lt_sinPoly_odd 4 hb_oo.1
    have hm1 := mul_lt_mul_of_pos_left hcos hb_oo.1
    have hm2 : (n : ℝ) * (piLo - 2) / 2 * (2 * b / piHi) ^ (n + 1) ≤
        (n : ℝ) * (Real.pi - 2) / 2 * (2 * b / Real.pi) ^ ((n : ℝ) + 1) := by
      refine mul_le_mul ?_ hpow_b1
        (pow_pos (div_pos (mul_pos two_pos hb_oo.1) (Real.pi_pos.trans pi_lt_piHi)) _).le
        (div_nonneg (mul_nonneg hn_pos.le (by linarith [Real.pi_gt_three])) zero_le_two)
      have hpiLo2 : 0 < piLo - 2 := by rw [piLo]; norm_num
      nlinarith [piLo_lt_pi, hn_pos, hpiLo2]
    linarith
  obtain ⟨hlb, hub⟩ := jordanPhiA_supAbsError_bounds_of_min hn_pos hm hanti hmono hmin hnonpos
    ha_oo hb_oo hda hdb
  have hlo : lo < -jordanPhiA (n : ℝ) a := by
    rw [jordanPhiA_eq ha_pos.le, Real.sinc_of_ne_zero ha_pos.ne', Real.rpow_natCast]
    have hs : Real.sin a / a < sinPoly 9 a / a :=
      div_lt_div_of_pos_right (sin_lt_sinPoly_odd 4 ha_pos) ha_pos
    have hp : (2 * a / Real.pi) ^ n * (1 - 2 / Real.pi) ≤
        (2 * a / piLo) ^ n * (1 - 2 / piHi) := by
      refine mul_le_mul
        (pow_le_pow_left₀ (div_pos (mul_pos two_pos ha_pos) Real.pi_pos).le
          (div_le_div_of_nonneg_left (by positivity) piLo_pos piLo_lt_pi.le) n)
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two Real.pi_pos pi_lt_piHi.le) 1)
        (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])))
        (pow_nonneg (div_pos (mul_pos two_pos ha_pos) piLo_pos).le n)
    linarith
  have hhi : 1 - Real.sinc b - (2 * a / Real.pi) ^ (n : ℝ) * (1 - 2 / Real.pi) < hi := by
    rw [Real.sinc_of_ne_zero hb_oo.1.ne', Real.rpow_natCast]
    have hs : sinPoly 8 b / b < Real.sin b / b :=
      div_lt_div_of_pos_right (sinPoly_even_lt_sin 3 hb_oo.1) hb_oo.1
    have hp : (2 * a / piHi) ^ n * (1 - 2 / piLo) ≤
        (2 * a / Real.pi) ^ n * (1 - 2 / Real.pi) := by
      have h1m2_lo : 0 ≤ 1 - 2 / piLo := by rw [piLo]; norm_num
      refine mul_le_mul
        (pow_le_pow_left₀ (div_pos (mul_pos two_pos ha_pos) (Real.pi_pos.trans pi_lt_piHi)).le
          (div_le_div_of_nonneg_left (by positivity) Real.pi_pos pi_lt_piHi.le) n)
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two piLo_pos piLo_lt_pi.le) 1)
        h1m2_lo (pow_nonneg (div_pos (mul_pos two_pos ha_pos) Real.pi_pos).le n)
    linarith
  exact ⟨hlo.trans_le hlb, hub.trans_lt hhi⟩

/-! ### Upper-Bound Maximum Deviations -/

/-- Counterexample showing that the printed formula `(π - 4) / π` for the maximum deviation of the
linear upper bound `(2 / π) + (2 / π ^ 2) * (π - 2 * x)` on `(0, π / 2)` is strictly negative and
therefore cannot equal `supAbsError jordanPhiT1 (Ioo 0 (π / 2)) p2T1`. -/
theorem table1_row1_erratum :
    (Real.pi - 4) / Real.pi < 0 ∧
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p2T1 ≠ (Real.pi - 4) / Real.pi := by
  have hneg : (Real.pi - 4) / Real.pi < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.pi_lt_four]) Real.pi_pos
  have hbdd := bddAbove_abs_of_continuousOn (continuous_jordanPhiT1 p2T1).continuousOn
  have hnn : 0 ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p2T1 :=
    supAbsError_nonneg Ioo_pi_div_two_nonempty hbdd
  exact ⟨hneg, by linarith⟩

/-- Repaired exact formula `(4 - π) / π` and certified decimal enclosure `0.27323 < d < 0.27324`
for the maximum deviation of `(2 / π) + (2 / π ^ 2) * (π - 2 * x)` from `Real.sinc` on
`(0, π / 2)`. -/
theorem table1_row1_maxDeviation :
    supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p2T1 = (4 - Real.pi) / Real.pi ∧
      (0.27323 : ℝ) < (4 - Real.pi) / Real.pi ∧
      (4 - Real.pi) / Real.pi < 0.27324 := by
  have hsup : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p2T1 = (4 - Real.pi) / Real.pi := by
    rw [supAbsError_def, sSup_abs_eq_neg_zero_of_strictMonoOn
      (continuous_jordanPhiT1 p2T1).continuousOn strictMonoOn_jordanPhiT1_p2
      (jordanPhiT1_pi_div_two p2T1), jordanPhiT1_zero, p2T1_def]
    field_simp [Real.pi_pos.ne']; ring
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  refine ⟨hsup, ?_, ?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

/-- Certified decimal enclosure `0.011612 < d < 0.011613` for the maximum deviation of the
quadratic upper bound `(2 / π) + ((π - 2) / π ^ 3) * (π ^ 2 - 4 * x ^ 2)` from `Real.sinc` on
`(0, π / 2)`. -/
theorem table1_row2_maxDeviation :
    supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p2T2 =
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q2A ∧
      (0.011612 : ℝ) < supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p2T2 ∧
      supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p2T2 < 0.011613 := by
  have hfun : jordanPhiT2 p2T2 = jordanPhiA 2 := by
    rw [jordanPhiT2_def, p2T2_eq_coeffA_two, ← jordanPhiA_def]
  have heq : supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p2T2 =
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q2A := by
    rw [supAbsError_def, supAbsError_def, hfun, q2A_def]
  obtain ⟨m, hm, hanti, hmono, _, hgmin, _⟩ := statementA_part_iv_q2
  have hmin : IsMinOn (jordanPhiA ((2 : ℕ) : ℝ)) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    rw [Nat.cast_ofNat, ← q2A_def]
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmin x hx hxm).le
  have hanti' : StrictAntiOn (jordanPhiA ((2 : ℕ) : ℝ)) (Icc 0 m) := by
    simpa [q2A_def] using hanti
  have hmono' : StrictMonoOn (jordanPhiA ((2 : ℕ) : ℝ)) (Icc m (Real.pi / 2)) := by
    simpa [q2A_def] using hmono
  obtain ⟨hlo, hhi⟩ := jordanPhiA_nat_min_enclosure (n := 2)
    (a := 4555 / 4132) (b := 5438 / 4933) (lo := 0.011612) (hi := 0.011613)
    le_rfl hm hanti' hmono' hmin (by norm_num) (by norm_num) (by norm_num)
    (by rw [cosPoly_seven_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [cosPoly_eight_eq, cosPoly_seven_eq, sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]
        norm_num)
    (by rw [sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [sinPoly_eight_eq, piLo, piHi]; norm_num)
  rw [Nat.cast_ofNat] at hlo hhi
  refine ⟨heq, ?_, ?_⟩
  · rwa [heq, q2A_def]
  · rwa [heq, q2A_def]

/-- Certified decimal enclosure `0.065358 < d < 0.065359` for the maximum deviation of the cubic
upper bound `(2 / π) + ((π - 2) / π ^ 4) * (π ^ 3 - 8 * x ^ 3)` from `Real.sinc` on
`(0, π / 2)`. -/
theorem table1_row3_maxDeviation :
    supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p2T3 =
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 3 ∧
      (0.065358 : ℝ) < supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p2T3 ∧
      supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p2T3 < 0.065359 := by
  have hfun : jordanPhiT3 p2T3 = jordanPhiA 3 := by
    rw [jordanPhiT3_def, p2T3_eq_coeffA, ← jordanPhiA_def]
  have heq : supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p2T3 =
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 3 := by
    rw [supAbsError_def, supAbsError_def, hfun]
  have hp : p1T3 < p2T3 := p1T3_lt_p2T3
  have hm := minPointT3_mem_Ioo hp
  have hanti : StrictAntiOn (jordanPhiA ((3 : ℕ) : ℝ)) (Icc 0 (minPointT3 p2T3)) := by
    simpa [Nat.cast_ofNat, ← hfun] using strictAntiOn_jordanPhiT3_Icc_minPointT3 hp
  have hmono : StrictMonoOn (jordanPhiA ((3 : ℕ) : ℝ)) (Icc (minPointT3 p2T3) (Real.pi / 2)) := by
    simpa [Nat.cast_ofNat, ← hfun] using strictMonoOn_jordanPhiT3_minPointT3_Icc hp
  have hmin : IsMinOn (jordanPhiA ((3 : ℕ) : ℝ)) (Ioo 0 (Real.pi / 2)) (minPointT3 p2T3) := by
    simpa [Nat.cast_ofNat, ← hfun] using minPointT3_isMinOn hp
  obtain ⟨hlo, hhi⟩ := jordanPhiA_nat_min_enclosure (n := 3)
    (a := 5077 / 4800) (b := 3794 / 3587) (lo := 0.065358) (hi := 0.065359)
    (by omega) hm hanti hmono hmin (by norm_num) (by norm_num) (by norm_num)
    (by rw [cosPoly_seven_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [cosPoly_eight_eq, cosPoly_seven_eq, sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]
        norm_num)
    (by rw [sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [sinPoly_eight_eq, piLo, piHi]; norm_num)
  rw [Nat.cast_ofNat, ← heq] at hlo hhi
  exact ⟨heq, hlo, hhi⟩

/-- Certified decimal enclosure `0.10245 < d < 0.10246` for the maximum deviation of the quartic
upper bound `(2 / π) + ((π - 2) / π ^ 5) * (π ^ 4 - 16 * x ^ 4)` from `Real.sinc` on
`(0, π / 2)`. -/
theorem table1_row4_maxDeviation :
    supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p2T4 =
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 4 ∧
      (0.10245 : ℝ) < supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p2T4 ∧
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p2T4 < 0.10246 := by
  have hfun : jordanPhiT4 p2T4 = jordanPhiA 4 := by
    rw [jordanPhiT4_def, p2T4_eq_coeffA, ← jordanPhiA_def]
  have heq : supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p2T4 =
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 4 := by
    rw [supAbsError_def, supAbsError_def, hfun]
  have hp : p1T4 < p2T4 := p1T4_lt_p2T4
  have hm := minPointT4_mem_Ioo hp
  have hanti : StrictAntiOn (jordanPhiA ((4 : ℕ) : ℝ)) (Icc 0 (minPointT4 p2T4)) := by
    simpa [Nat.cast_ofNat, ← hfun] using strictAntiOn_jordanPhiT4_Icc_minPointT4 hp
  have hmono : StrictMonoOn (jordanPhiA ((4 : ℕ) : ℝ)) (Icc (minPointT4 p2T4) (Real.pi / 2)) := by
    simpa [Nat.cast_ofNat, ← hfun] using strictMonoOn_jordanPhiT4_minPointT4_Icc hp
  have hmin : IsMinOn (jordanPhiA ((4 : ℕ) : ℝ)) (Ioo 0 (Real.pi / 2)) (minPointT4 p2T4) := by
    simpa [Nat.cast_ofNat, ← hfun] using minPointT4_isMinOn hp
  obtain ⟨hlo, hhi⟩ := jordanPhiA_nat_min_enclosure (n := 4)
    (a := 3144 / 2833) (b := 2497 / 2250) (lo := 0.10245) (hi := 0.10246)
    (by omega) hm hanti hmono hmin (by norm_num) (by norm_num) (by norm_num)
    (by rw [cosPoly_seven_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [cosPoly_eight_eq, cosPoly_seven_eq, sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]
        norm_num)
    (by rw [sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]; norm_num)
    (by rw [sinPoly_eight_eq, piLo, piHi]; norm_num)
  rw [Nat.cast_ofNat, ← heq] at hlo hhi
  exact ⟨heq, hlo, hhi⟩

/-- Exact closed-form formula `(-π ^ 2 + 2 * π + 4) / (π ^ 2 - 4)` and certified decimal enclosure
`0.070461 < d < 0.070462` for the maximum deviation of the optimal lower-branch upper bound at
`q1B = π ^ 2 / 4 - 1` on `(0, π / 2)`. -/
theorem table1_row5_maxDeviation :
    supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q1B =
        (-Real.pi ^ 2 + 2 * Real.pi + 4) / (Real.pi ^ 2 - 4) ∧
      (0.070461 : ℝ) < (-Real.pi ^ 2 + 2 * Real.pi + 4) / (Real.pi ^ 2 - 4) ∧
      (-Real.pi ^ 2 + 2 * Real.pi + 4) / (Real.pi ^ 2 - 4) < 0.070462 := by
  have hden_pos : 0 < Real.pi ^ 2 - 4 := by nlinarith [Real.pi_gt_three]
  have hsup : supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q1B =
      (-Real.pi ^ 2 + 2 * Real.pi + 4) / (Real.pi ^ 2 - 4) := by
    rw [supAbsError_def, sSup_abs_eq_neg_zero_of_strictMonoOn
      ((continuousOn_jordanPhiB q1B_pos).mono fun _ hx ↦ hx.1)
      strictMonoOn_jordanPhiB_q1 (jordanPhiB_pi_div_two q1B),
      jordanPhiB_zero q1B_pos, q1B_def]
    have hq_ne : Real.pi ^ 2 / 4 - 1 ≠ 0 := by linarith [hden_pos]
    field_simp [Real.pi_pos.ne', hden_pos.ne', hq_ne]; ring
  have hpi1 := piLo_lt_pi
  have hpi2 := pi_lt_piHi
  have hsq1 : piLo ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hpi1 piLo_pos.le (by norm_num)
  have hsq2 : Real.pi ^ 2 < piHi ^ 2 := pow_lt_pow_left₀ hpi2 Real.pi_pos.le (by norm_num)
  rw [piLo] at hpi1 hsq1
  rw [piHi] at hpi2 hsq2
  refine ⟨hsup, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-! ### Lower-Bound Maximum Deviations -/

/-- Certified decimal enclosure `0.082395 < d < 0.082396` for the maximum deviation of the linear
lower bound `(2 / π) + ((π - 2) / π ^ 2) * (π - 2 * x)` from `Real.sinc` on `(0, π / 2)`. -/
theorem table2_row1_maxDeviation :
    supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 =
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 1 ∧
      (0.082395 : ℝ) < supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 ∧
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 < 0.082396 := by
  have hfun : jordanPhiT1 p1T1 = jordanPhiA 1 := by
    rw [jordanPhiT1_def, p1T1_eq_coeffA_one, ← jordanPhiA_def]
  have heq : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 =
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) 1 := by
    rw [supAbsError_def, supAbsError_def, hfun]
  obtain ⟨m, ⟨hm_oo, hmax, hlmax, _⟩, _⟩ := statementT1_part_iv ⟨le_rfl, p1T1_lt_p2T1⟩
  have hdm : deriv (jordanPhiT1 p1T1) m = 0 := ((hlmax m hm_oo).mpr rfl).deriv_eq_zero
  let a : ℝ := 2764 / 3773
  let b : ℝ := 1093 / 1492
  have ha_oo : a ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [a], by linarith [Real.pi_gt_three]⟩
  have hb_oo : b ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [b], by linarith [Real.pi_gt_three]⟩
  have hda : 0 < deriv (jordanPhiT1 p1T1) a := by
    rw [deriv_jordanPhiT1_x ha_oo.1.ne', sincNumer₁_eq, p1T1_def]
    have hcos : cosPoly 8 a < Real.cos a := cosPoly_even_lt_cos 3 ha_oo.1
    have hsin : Real.sin a < sinPoly 9 a := sin_lt_sinPoly_odd 4 ha_oo.1
    have hm1 := mul_lt_mul_of_pos_left hcos ha_oo.1
    have hp1 : 2 * ((piLo - 2) / piHi ^ 2) ≤ 2 * ((Real.pi - 2) / Real.pi ^ 2) := by
      have hsub : 0 < piLo - 2 := by rw [piLo]; norm_num
      have hsq : Real.pi ^ 2 ≤ piHi ^ 2 := pow_le_pow_left₀ Real.pi_pos.le pi_lt_piHi.le 2
      have hdiv : (piLo - 2) / piHi ^ 2 ≤ (Real.pi - 2) / Real.pi ^ 2 :=
        (div_le_div_of_nonneg_left hsub.le (sq_pos_of_pos Real.pi_pos) hsq).trans
          (div_le_div_of_nonneg_right (by linarith [piLo_lt_pi]) (sq_nonneg Real.pi))
      linarith
    have hnum : 0 < (a * cosPoly 8 a - sinPoly 9 a) / a ^ 2 + 2 * ((piLo - 2) / piHi ^ 2) := by
      rw [cosPoly_eight_eq, cosPoly_seven_eq, sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]
      norm_num [a]
    have hquot : (a * cosPoly 8 a - sinPoly 9 a) / a ^ 2 <
        (a * Real.cos a - Real.sin a) / a ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos ha_oo.1)
    linarith
  have hdb : deriv (jordanPhiT1 p1T1) b < 0 := by
    rw [deriv_jordanPhiT1_x hb_oo.1.ne', sincNumer₁_eq, p1T1_def]
    have hcos : Real.cos b < cosPoly 7 b := cos_lt_cosPoly_odd (k := 3) (by norm_num) hb_oo.1
    have hsin : sinPoly 8 b < Real.sin b := sinPoly_even_lt_sin 3 hb_oo.1
    have hm1 := mul_lt_mul_of_pos_left hcos hb_oo.1
    have hp2 : 2 * ((Real.pi - 2) / Real.pi ^ 2) ≤ 2 * ((piHi - 2) / piLo ^ 2) := by
      have hsub : 0 ≤ Real.pi - 2 := by linarith [Real.pi_gt_three]
      have hsq : piLo ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ piLo_pos.le piLo_lt_pi.le 2
      have hdiv : (Real.pi - 2) / Real.pi ^ 2 ≤ (piHi - 2) / piLo ^ 2 :=
        (div_le_div_of_nonneg_left hsub (sq_pos_of_pos piLo_pos) hsq).trans
          (div_le_div_of_nonneg_right (by linarith [pi_lt_piHi]) (sq_nonneg piLo))
      linarith
    have hnum : (b * cosPoly 7 b - sinPoly 8 b) / b ^ 2 + 2 * ((piHi - 2) / piLo ^ 2) < 0 := by
      rw [cosPoly_seven_eq, sinPoly_eight_eq, piLo, piHi]
      norm_num [b]
    have hquot : (b * Real.cos b - Real.sin b) / b ^ 2 <
        (b * cosPoly 7 b - sinPoly 8 b) / b ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hb_oo.1)
    linarith
  have ham : a < m := by
    by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with rfl | hgt
    · linarith
    · linarith [strictAntiOn_deriv_jordanPhiT1 p1T1 ⟨hm_oo.1, hm_oo.2.le⟩
        ⟨ha_oo.1, ha_oo.2.le⟩ hgt]
  have hmb : m < b := by
    by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with rfl | hgt
    · linarith
    · linarith [strictAntiOn_deriv_jordanPhiT1 p1T1 ⟨hb_oo.1, hb_oo.2.le⟩
        ⟨hm_oo.1, hm_oo.2.le⟩ hgt]
  have hbdd := bddAbove_abs_of_continuousOn (continuous_jordanPhiT1 p1T1).continuousOn
  have hlb : (0.082395 : ℝ) < supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 := by
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (abs_le_supAbsError hbdd ha_oo))
    have hja : jordanPhiT1 p1T1 a = jordanPhiA 1 a := congrFun hfun a
    rw [hja, jordanPhiA_eq ha_oo.1.le, Real.rpow_one, Real.sinc_of_ne_zero ha_oo.1.ne']
    have hs : sinPoly 8 a / a < Real.sin a / a :=
      div_lt_div_of_pos_right (sinPoly_even_lt_sin 3 ha_oo.1) ha_oo.1
    have hp : (2 * a / piHi) * (1 - 2 / piLo) ≤ (2 * a / Real.pi) * (1 - 2 / Real.pi) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num [a]) Real.pi_pos pi_lt_piHi.le)
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two piLo_pos piLo_lt_pi.le) 1)
        (by rw [piLo]; norm_num) (div_pos (by norm_num [a]) Real.pi_pos).le
    have hrat : (0.082395 : ℝ) < sinPoly 8 a / a - 1 + (2 * a / piHi) * (1 - 2 / piLo) := by
      rw [sinPoly_eight_eq, piLo, piHi]; norm_num [a]
    linarith
  have hub : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 < 0.082396 := by
    have hsup_le : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p1T1 ≤ jordanPhiT1 p1T1 m := by
      refine supAbsError_le Ioo_pi_div_two_nonempty fun x hx ↦ ?_
      have hpos : 0 < jordanPhiT1 p1T1 x := by
        rw [jordanPhiT1_apply]; linarith [(statementT1_part_i_sinc ⟨p1T1_pos, le_rfl⟩ hx).2]
      rw [abs_of_pos hpos]
      exact hmax hx
    refine hsup_le.trans_lt ?_
    have hjm : jordanPhiT1 p1T1 m = jordanPhiA 1 m := congrFun hfun m
    rw [hjm, jordanPhiA_eq hm_oo.1.le, Real.rpow_one]
    have hs1 : Real.sinc m ≤ Real.sinc a :=
      (Real.strictAntiOn_sinc_Icc ⟨ha_oo.1.le, ha_oo.2.le.trans (half_le_self Real.pi_pos.le)⟩
        ⟨hm_oo.1.le, hm_oo.2.le.trans (half_le_self Real.pi_pos.le)⟩ ham).le
    have hs2 : Real.sinc a < sinPoly 9 a / a := by
      rw [Real.sinc_of_ne_zero ha_oo.1.ne']
      exact div_lt_div_of_pos_right (sin_lt_sinPoly_odd 4 ha_oo.1) ha_oo.1
    have hp : (2 * m / Real.pi) * (1 - 2 / Real.pi) ≤ (2 * b / piLo) * (1 - 2 / piHi) := by
      have hm_le : 2 * m / Real.pi ≤ 2 * b / piLo :=
        (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num [b]) piLo_pos piLo_lt_pi.le)
      exact mul_le_mul hm_le
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two Real.pi_pos pi_lt_piHi.le) 1)
        (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])))
        (div_pos (by norm_num [b]) piLo_pos).le
    have hrat : sinPoly 9 a / a - 1 + (2 * b / piLo) * (1 - 2 / piHi) < 0.082396 := by
      rw [sinPoly_nine_eq, sinPoly_eight_eq, piLo, piHi]; norm_num [a, b]
    linarith
  exact ⟨heq, hlb, hub⟩

/-- Exact closed-form formula `(π - 3) / π` and certified decimal enclosure
`0.045070 < d < 0.045071` for the maximum deviation of
`(2 / π) + (1 / π ^ 3) * (π ^ 2 - 4 * x ^ 2)` from `Real.sinc` on `(0, π / 2)`. -/
theorem table2_row2_maxDeviation :
    supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p1T2 = (Real.pi - 3) / Real.pi ∧
      (0.045070 : ℝ) < (Real.pi - 3) / Real.pi ∧
      (Real.pi - 3) / Real.pi < 0.045071 := by
  have hsup : supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p1T2 = (Real.pi - 3) / Real.pi := by
    rw [supAbsError_def, sSup_abs_eq_zero_of_strictAntiOn
      (continuous_jordanPhiT2 p1T2).continuousOn strictAntiOn_jordanPhiT2_p1
      (jordanPhiT2_pi_div_two p1T2), jordanPhiT2_zero, p1T2_def]
    field_simp [Real.pi_pos.ne']; ring
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  refine ⟨hsup, ?_, ?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

/-- Exact closed-form formula `(3 * π - 8) / (3 * π)` and certified decimal enclosure
`0.15117 < d < 0.15118` for the maximum deviation of
`(2 / π) + (2 / (3 * π ^ 4)) * (π ^ 3 - 8 * x ^ 3)` from `Real.sinc` on `(0, π / 2)`. -/
theorem table2_row3_maxDeviation :
    supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p1T3 = (3 * Real.pi - 8) / (3 * Real.pi) ∧
      (0.15117 : ℝ) < (3 * Real.pi - 8) / (3 * Real.pi) ∧
      (3 * Real.pi - 8) / (3 * Real.pi) < 0.15118 := by
  have hsup : supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p1T3 =
      (3 * Real.pi - 8) / (3 * Real.pi) := by
    rw [supAbsError_def, sSup_abs_eq_zero_of_strictAntiOn
      (continuous_jordanPhiT3 p1T3).continuousOn strictAntiOn_jordanPhiT3_p1
      (jordanPhiT3_pi_div_two p1T3), jordanPhiT3_zero, p1T3_def]
    field_simp [Real.pi_pos.ne']; ring
  have h3pi : 0 < 3 * Real.pi := by positivity [Real.pi_pos]
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  refine ⟨hsup, ?_, ?_⟩
  · rw [lt_div_iff₀ h3pi]; linarith
  · rw [div_lt_iff₀ h3pi]; linarith

/-- Exact closed-form formula `(2 * π - 5) / (2 * π)` and certified decimal enclosure
`0.20422 < d < 0.20423` for the maximum deviation of
`(2 / π) + (1 / (2 * π ^ 5)) * (π ^ 4 - 16 * x ^ 4)` from `Real.sinc` on `(0, π / 2)`. -/
theorem table2_row4_maxDeviation :
    supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p1T4 = (2 * Real.pi - 5) / (2 * Real.pi) ∧
      (0.20422 : ℝ) < (2 * Real.pi - 5) / (2 * Real.pi) ∧
      (2 * Real.pi - 5) / (2 * Real.pi) < 0.20423 := by
  have hsup : supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p1T4 =
      (2 * Real.pi - 5) / (2 * Real.pi) := by
    rw [supAbsError_def, sSup_abs_eq_zero_of_strictAntiOn
      (continuous_jordanPhiT4 p1T4).continuousOn strictAntiOn_jordanPhiT4_p1
      (jordanPhiT4_pi_div_two p1T4), jordanPhiT4_zero, p1T4_def]
    field_simp [Real.pi_pos.ne']; ring
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  refine ⟨hsup, ?_, ?_⟩
  · rw [lt_div_iff₀ h2pi]; linarith
  · rw [div_lt_iff₀ h2pi]; linarith

private lemma rpow_t2r5_a_lower :
    let a : ℝ := 13433 / 19997
    (313395 / 343943 : ℝ) ^ 16 ≤ (2 * a / Real.pi) ^ q1A := by
  intro a
  have hq_ub : q1A ≤ 2 / (piLo - 2) := by
    rw [q1A_def]
    exact div_le_div_of_nonneg_left zero_le_two (by rw [piLo]; norm_num) (by linarith [piLo_lt_pi])
  refine rpow_ge_of_expPoly (a_lo := 2 * a / piHi)
    (t1 := -23342 / 439663) (r1 := 45887 / 48389)
    (t3 := -42389 / 455739) (r3 := 313395 / 343943)
    (by rw [piHi]; norm_num [a])
    (div_le_div_of_nonneg_left (by norm_num [a]) Real.pi_pos pi_lt_piHi.le)
    q1A_pos (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_seven_eq]; norm_num) (by rw [piHi]; norm_num [a])
    ?_ (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num)
  have hmul : (2 / (piLo - 2)) * (-23342 / 439663 : ℝ) ≤ q1A * (-23342 / 439663) :=
    mul_le_mul_of_nonpos_right hq_ub (by norm_num)
  have hstep : (-42389 / 455739 : ℝ) ≤ (2 / (piLo - 2)) * (-23342 / 439663) := by
    rw [piLo]; norm_num
  exact hstep.trans hmul

private lemma rpow_t2r5_b_upper :
    let b : ℝ := 7355 / 10949
    (2 * b / Real.pi) ^ q1A ≤ (113558 / 124627 : ℝ) ^ 16 := by
  intro b
  have hq_lb : 2 / (piHi - 2) ≤ q1A := by
    rw [q1A_def]
    exact div_le_div_of_nonneg_left zero_le_two (by linarith [Real.pi_gt_three])
      (by linarith [pi_lt_piHi])
  refine rpow_le_of_expPoly (a_hi := 2 * b / piLo)
    (t2 := -7444 / 140213) (r2 := 390333 / 411616)
    (t4 := -27179 / 292211) (r4 := 113558 / 124627)
    (div_pos (by norm_num [b]) Real.pi_pos)
    (div_le_div_of_nonneg_left (by norm_num [b]) piLo_pos piLo_lt_pi.le)
    q1A_pos (by norm_num) (by norm_num) (by norm_num)
    (by rw [expPoly_eight_eq, expPoly_seven_eq]; norm_num) (by rw [piLo]; norm_num [b])
    ?_ (by rw [expPoly_seven_eq]; norm_num)
  have hmul : q1A * (-7444 / 140213 : ℝ) ≤ (2 / (piHi - 2)) * (-7444 / 140213) :=
    mul_le_mul_of_nonpos_right hq_lb (by norm_num)
  exact hmul.trans
    (by rw [piHi]; norm_num : (2 / (piHi - 2)) * (-7444 / 140213 : ℝ) ≤ -27179 / 292211)

/-- Coincidence with `jordanPhiB q2B` and certified decimal enclosure `0.0085153 < d < 0.0085154`
for the maximum deviation of the optimal exponential lower bound at `q1A = 2 / (π - 2)` from
`Real.sinc` on `(0, π / 2)`. -/
theorem table2_row5_maxDeviation :
    supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q2B =
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q1A ∧
      (0.0085153 : ℝ) < supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q1A ∧
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q1A < 0.0085154 := by
  have hfun : jordanPhiB q2B = jordanPhiA q1A := by
    ext x; exact (bestLowerBound_A_eq_B.2.2 x).symm
  have heq : supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q2B =
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q1A := by
    rw [supAbsError_def, supAbsError_def, hfun]
  obtain ⟨m, hm, hmono, hanti, _, hgmax, _⟩ := statementA_part_iv_q1
  have hmax : IsMaxOn (jordanPhiA q1A) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmax x hx hxm).le
  have hnonneg : ∀ x ∈ Ioo 0 (Real.pi / 2), 0 ≤ jordanPhiA q1A x :=
    fun x hx ↦ ((statementA_part_i ⟨q1A_pos, le_rfl⟩ hx).1).le
  let a : ℝ := 13433 / 19997
  let b : ℝ := 7355 / 10949
  have ha_oo : a ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [a], by linarith [Real.pi_gt_three]⟩
  have hb_oo : b ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [b], by linarith [Real.pi_gt_three]⟩
  have hcoeff_one : q1A * (Real.pi - 2) / 2 = 1 := by
    rw [q1A_def]
    have hsub : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
    field_simp [hsub]
  have ha_pow := rpow_t2r5_a_lower
  have hb_pow := rpow_t2r5_b_upper
  have hda : 0 < sincNumer₁ a + q1A * (Real.pi - 2) / 2 * (2 * a / Real.pi) ^ (q1A + 1) := by
    rw [sincNumer₁_eq, hcoeff_one, one_mul,
      Real.rpow_add (div_pos (mul_pos two_pos ha_oo.1) Real.pi_pos) q1A 1, Real.rpow_one]
    have hcos : cosPoly 8 a < Real.cos a := cosPoly_even_lt_cos 3 ha_oo.1
    have hsin : Real.sin a < sinPoly 9 a := sin_lt_sinPoly_odd 4 ha_oo.1
    have hm1 := mul_lt_mul_of_pos_left hcos ha_oo.1
    have hm2 : (2 * a / piHi) * (313395 / 343943 : ℝ) ^ 16 ≤
        (2 * a / Real.pi) ^ q1A * (2 * a / Real.pi) := by
      rw [mul_comm ((2 * a / Real.pi) ^ q1A)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num [a]) Real.pi_pos pi_lt_piHi.le)
        ha_pow (by norm_num) (div_pos (by norm_num [a]) Real.pi_pos).le
    have hrat : 0 < a * cosPoly 8 a - sinPoly 9 a +
        (2 * a / piHi) * (313395 / 343943 : ℝ) ^ 16 := by
      rw [cosPoly_eight_eq, cosPoly_seven_eq, sinPoly_nine_eq, sinPoly_eight_eq, piHi]
      norm_num [a]
    linarith
  have hdb : sincNumer₁ b + q1A * (Real.pi - 2) / 2 * (2 * b / Real.pi) ^ (q1A + 1) < 0 := by
    rw [sincNumer₁_eq, hcoeff_one, one_mul,
      Real.rpow_add (div_pos (mul_pos two_pos hb_oo.1) Real.pi_pos) q1A 1, Real.rpow_one]
    have hcos : Real.cos b < cosPoly 7 b := cos_lt_cosPoly_odd (k := 3) (by norm_num) hb_oo.1
    have hsin : sinPoly 8 b < Real.sin b := sinPoly_even_lt_sin 3 hb_oo.1
    have hm1 := mul_lt_mul_of_pos_left hcos hb_oo.1
    have hm2 : (2 * b / Real.pi) ^ q1A * (2 * b / Real.pi) ≤
        (2 * b / piLo) * (113558 / 124627 : ℝ) ^ 16 := by
      rw [mul_comm ((2 * b / Real.pi) ^ q1A)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num [b]) piLo_pos piLo_lt_pi.le)
        hb_pow (Real.rpow_nonneg (div_pos (by norm_num [b]) Real.pi_pos).le _)
        (div_pos (by norm_num [b]) piLo_pos).le
    have hrat : b * cosPoly 7 b - sinPoly 8 b +
        (2 * b / piLo) * (113558 / 124627 : ℝ) ^ 16 < 0 := by
      rw [cosPoly_seven_eq, sinPoly_eight_eq, piLo]
      norm_num [b]
    linarith
  obtain ⟨hlb, hub⟩ := jordanPhiA_supAbsError_bounds_of_max q1A_pos hm hmono hanti hmax hnonneg
    ha_oo hb_oo hda hdb
  have hlo : (0.0085153 : ℝ) < jordanPhiA q1A a := by
    rw [jordanPhiA_eq ha_oo.1.le, Real.sinc_of_ne_zero ha_oo.1.ne']
    have hs : sinPoly 8 a / a < Real.sin a / a :=
      div_lt_div_of_pos_right (sinPoly_even_lt_sin 3 ha_oo.1) ha_oo.1
    have hp : (313395 / 343943 : ℝ) ^ 16 * (1 - 2 / piLo) ≤
        (2 * a / Real.pi) ^ q1A * (1 - 2 / Real.pi) :=
      mul_le_mul ha_pow
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two piLo_pos piLo_lt_pi.le) 1)
        (by rw [piLo]; norm_num) (Real.rpow_nonneg (div_pos (by norm_num [a]) Real.pi_pos).le _)
    have hrat : (0.0085153 : ℝ) < sinPoly 8 a / a - 1 +
        (313395 / 343943 : ℝ) ^ 16 * (1 - 2 / piLo) := by
      rw [sinPoly_eight_eq, piLo]; norm_num [a]
    linarith
  have hhi : Real.sinc a - 1 + (2 * b / Real.pi) ^ q1A * (1 - 2 / Real.pi) < 0.0085154 := by
    rw [Real.sinc_of_ne_zero ha_oo.1.ne']
    have hs : Real.sin a / a < sinPoly 9 a / a :=
      div_lt_div_of_pos_right (sin_lt_sinPoly_odd 4 ha_oo.1) ha_oo.1
    have hp : (2 * b / Real.pi) ^ q1A * (1 - 2 / Real.pi) ≤
        (113558 / 124627 : ℝ) ^ 16 * (1 - 2 / piHi) :=
      mul_le_mul hb_pow
        (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two Real.pi_pos pi_lt_piHi.le) 1)
        (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])))
        (by norm_num)
    have hrat : sinPoly 9 a / a - 1 + (113558 / 124627 : ℝ) ^ 16 * (1 - 2 / piHi) < 0.0085154 := by
      rw [sinPoly_nine_eq, sinPoly_eight_eq, piHi]; norm_num [a]
    linarith
  exact ⟨heq, hlo.trans_le hlb, hub.trans_lt hhi⟩

/-! ### Minimax Approximation Summary -/

/-- Minimax approximation and maximum deviation enclosure for the linear family `jordanPhiT1` on
`(0, π / 2)`. -/
theorem table3_row1_minimax :
    ∃! p₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (0.13323 : ℝ) < p₀ ∧ p₀ < 0.13324 ∧
      (0.055187 : ℝ) < supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ < 0.055188 := by
  obtain ⟨p₀, ⟨hp₀_oo, _, hmin, _, h1, h2, h3, h4⟩, _⟩ := statementT1_part_v
  have hp₀_pos : p₀ ∈ Ioi (0 : ℝ) := p1T1_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, hmin, h1, h2, h3, h4⟩, fun p' ⟨hp'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiT1.unique ⟨hp'_pos, hmin'⟩ ⟨hp₀_pos, hmin⟩

/-- Minimax approximation and maximum deviation enclosure for the quadratic family `jordanPhiT2`
on `(0, π / 2)`. -/
theorem table3_row2_minimax :
    ∃! p₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (0.036014 : ℝ) < p₀ ∧ p₀ < 0.036015 ∧
      (0.0079283 : ℝ) < supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ < 0.0079284 := by
  obtain ⟨p₀, ⟨hp₀_oo, _, hmin, _, h1, h2, h3, h4⟩, _⟩ := statementT2_part_v
  have hp₀_pos : p₀ ∈ Ioi (0 : ℝ) := p1T2_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, hmin, h1, h2, h3, h4⟩, fun p' ⟨hp'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiT2.unique ⟨hp'_pos, hmin'⟩ ⟨hp₀_pos, hmin⟩

/-- Minimax approximation and maximum deviation enclosure for the cubic family `jordanPhiT3` on
`(0, π / 2)`. -/
theorem table3_row3_minimax :
    ∃! p₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiT3 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (0.010441 : ℝ) < p₀ ∧ p₀ < 0.010442 ∧
      (0.039635 : ℝ) < supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT3 (Ioo 0 (Real.pi / 2)) p₀ < 0.039636 := by
  obtain ⟨p₀, ⟨hp₀_oo, _, _, hmin, _, h1, h2, h3, h4⟩, _⟩ := statementT3_part_v
  have hp₀_pos : p₀ ∈ Ioi (0 : ℝ) := p1T3_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, hmin, h1, h2, h3, h4⟩, fun p' ⟨hp'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiT3.unique ⟨hp'_pos, hmin'⟩ ⟨hp₀_pos, hmin⟩

/-- Minimax approximation and maximum deviation enclosure for the quartic family `jordanPhiT4` on
`(0, π / 2)`. -/
theorem table3_row4_minimax :
    ∃! p₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (0.0031146 : ℝ) < p₀ ∧ p₀ < 0.0031147 ∧
      (0.059981 : ℝ) < supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ < 0.059982 := by
  obtain ⟨p₀, ⟨hp₀_oo, _, _, hmin, _, h1, h2, h3, h4⟩, _⟩ := statementT4_part_v
  have hp₀_pos : p₀ ∈ Ioi (0 : ℝ) := p1T4_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, hmin, h1, h2, h3, h4⟩, fun p' ⟨hp'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiT4.unique ⟨hp'_pos, hmin'⟩ ⟨hp₀_pos, hmin⟩

/-- Minimax approximation and maximum deviation enclosure for the upper-branch family `jordanPhiA`
on `(0, π / 2)`. -/
theorem table3_row5_minimax :
    ∃! q₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiA (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ ∧
      (1.84823 : ℝ) < q₀ ∧ q₀ < 1.84824 ∧
      (0.043803 : ℝ) < coeffA q₀ ∧ coeffA q₀ < 0.043804 ∧
      (0.0026604 : ℝ) < supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ ∧
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ < 0.0026605 := by
  obtain ⟨q₀, hq₀_oo, _, _, hmin, _, ⟨hq1, hq2⟩, ⟨hd1, hd2⟩, ⟨hc1, hc2⟩⟩ := statementA_part_v
  have hq₀_pos : q₀ ∈ Ioi (0 : ℝ) := q1A_pos.trans hq₀_oo.1
  refine ⟨q₀, ⟨hq₀_pos, hmin, hq1, hq2, hc1, hc2, hd1, hd2⟩, fun q' ⟨hq'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiA.unique ⟨hq'_pos, hmin'⟩ ⟨hq₀_pos, hmin⟩

/-- Minimax approximation and maximum deviation enclosure for the lower-branch family `jordanPhiB`
on `(0, π / 2)`. -/
theorem table3_row6_minimax :
    ∃! q₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ ∧
      (1.72287 : ℝ) < q₀ ∧ q₀ < 1.72288 ∧
      (0.051415 : ℝ) < coeffB q₀ ∧ coeffB q₀ < 0.051416 ∧
      (0.0061296 : ℝ) < supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ ∧
      supAbsError jordanPhiB (Ioo 0 (Real.pi / 2)) q₀ < 0.0061297 := by
  obtain ⟨q₀, ⟨hq₀_oo, _, hmin, hq1, hq2, hd1, hd2, hc1, hc2⟩, _⟩ := statementB_part_v
  have hq₀_pos : q₀ ∈ Ioi (0 : ℝ) := q1B_pos.trans hq₀_oo.1
  refine ⟨q₀, ⟨hq₀_pos, hmin, hq1, hq2, hc1, hc2, hd1, hd2⟩, fun q' ⟨hq'_pos, hmin', _⟩ ↦ ?_⟩
  exact existsUnique_minimax_jordanPhiB.unique ⟨hq'_pos, hmin'⟩ ⟨hq₀_pos, hmin⟩

end Papers.arxiv_2403_19693
