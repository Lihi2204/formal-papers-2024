module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maja Petrovic, Branko Malesevic, "The area
   of H\"ugelsch\"affer curves via Taylor series", arXiv:2403.04944,
   https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maja Petrović and Branko Malešević,
"The area of Hügelschäffer curves via Taylor series", arXiv:2403.04944 (v1),
https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 Maja Petrović and Branko
Malešević (figures: (c) First Author), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_04944/README.md.
-/

public import Papers.arxiv_2403_04944.AreaTaylorBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Approximative Area Bounds, Counterexamples, and Intended-Domain Witnesses

This module formalizes Section 5 of Maja Petrović and Branko Malešević,
*"The area of Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`, including:
1. the coarse parabolic-to-elliptic area bounds `8 / 3 * a * b * q ≤ A(k) ≤ π * a * b * q`;
2. the refined degree-1/degree-2 double-sided Taylor estimates, recording both the verbatim
   increment `Δ_q^raw = a b q π (1 - k)` (with compiling counterexamples on non-degenerate Case I
   and Case II Hügelschäffer curves) and the sharp repaired increment
   `Δ_q = a b q (π - 8 / 3) (1 - k)` matching the proof's Taylor polynomial `𝕋_1^{A; 0, 1}(k)`;
3. higher-degree Table 4 polynomial refinements (including strict interior improvements and the
   explicit degree-10 sandwich); and
4. joint non-vacuity witnesses on concrete non-degenerate Case I (`w < a`) and Case II (`a < w`)
   Hügelschäffer curves.

## Main declarations

* `HugelschafferCurve.eggArea_bounds_coarse`,
  `HugelschafferCurve.eggArea_strict_bounds_coarse`,
  `HugelschafferCurve.volume_real_eggRegion_strict_bounds_coarse`: coarse area bounds on `[0, 1]`
  and strict interior bounds on `(0, 1)` and on `eggRegion`.
* `HugelschafferCurve.eggAreaUpperDecrement`,
  `HugelschafferCurve.eggAreaUpperDecrement_of_lt`,
  `HugelschafferCurve.eggAreaUpperDecrement_of_gt`: degree-2 upper decrement `∇_q` and its Case I /
  Case II geometric formulas.
* `HugelschafferCurve.eggAreaLowerIncrementRaw`,
  `HugelschafferCurve.secondTaylorPolyArea_one_one_eq_mul_add_raw`,
  `HugelschafferCurve.not_raw_lower_bound_of_lt`,
  `HugelschafferCurve.not_raw_lower_bound_caseI`,
  `HugelschafferCurve.not_raw_lower_bound_caseII`: verbatim display increment `a b q π (1 - k)` and
  formal refutations on `[0, 8 / (3π))` and on non-degenerate Case I and Case II curves.
* `HugelschafferCurve.eggAreaLowerIncrement`,
  `HugelschafferCurve.eggAreaLowerIncrement_of_lt`,
  `HugelschafferCurve.eggAreaLowerIncrement_of_gt`,
  `HugelschafferCurve.secondTaylorPolyArea_one_one_eq_add_lowerIncrement`,
  `HugelschafferCurve.eggArea_bounds_refined`,
  `HugelschafferCurve.eggArea_strict_bounds_refined`,
  `HugelschafferCurve.volume_real_eggRegion_strict_bounds_refined`: sharp repaired increment `Δ_q`
  and full double-sided area estimates.
* `HugelschafferCurve.eggArea_higher_degree_refinement`,
  `HugelschafferCurve.eggArea_strict_degree_two_four_refinement`,
  `HugelschafferCurve.eggArea_degree_ten_sandwich`: higher-degree Table 4 refinements.
* `HugelschafferCurve.caseI_intended_domain_witness`,
  `HugelschafferCurve.caseII_intended_domain_witness`: joint non-vacuity witnesses across both
  non-degenerate regimes.

## Source correspondence

* Section 5 (`\label{Theorem P-Egg-E}`, `\label{procena1}`, `\label{procena2}`, Eqs. (65)–(67),
  lines 1261–1336):
  `HugelschafferCurve.eggArea_bounds_coarse`, `HugelschafferCurve.eggArea_strict_bounds_coarse`,
  `HugelschafferCurve.eggAreaUpperDecrement`, `HugelschafferCurve.eggAreaLowerIncrementRaw`,
  `HugelschafferCurve.eggAreaLowerIncrement`, `HugelschafferCurve.eggArea_bounds_refined`,
  `HugelschafferCurve.volume_real_eggRegion_strict_bounds_refined`.
* Section 5, Remark 5.2 (lines 1350–1352):
  `HugelschafferCurve.eggArea_higher_degree_refinement`,
  `HugelschafferCurve.eggArea_strict_degree_two_four_refinement`,
  `HugelschafferCurve.eggArea_degree_ten_sandwich`.
-/

public section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open MeasureTheory Real Set
open scoped Nat Real

noncomputable section

/-! ### 1. Coarse parabolic-to-elliptic bounds (`\label{procena1}`) -/

/-- Coarse bounds `8 / 3 * a * b * q ≤ eggArea a b q k ≤ π * a * b * q` for `0 ≤ a * b * q` and
`k ∈ [0, 1]`. -/
theorem eggArea_bounds_coarse {a b q : ℝ} (habq : 0 ≤ a * b * q) {k : ℝ} (hk : k ∈ Icc 0 1) :
    8 / 3 * a * b * q ≤ eggArea a b q k ∧ eggArea a b q k ≤ π * a * b * q := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hlow := secondTaylorPolyArea_le_eggArea habq hβ 0 hk
  have hhigh := eggArea_le_taylorPolyArea habq 0 ⟨by linarith [hk.1], hk.2⟩
  rw [secondTaylorPolyArea_one_zero] at hlow
  rw [taylorPolyArea_zero] at hhigh
  exact ⟨hlow, by linarith⟩

/-- Strict coarse bounds `8 / 3 * a * b * q < eggArea a b q k < π * a * b * q` for `a, b, q > 0`
and `k ∈ (0, 1)`, proved directly from the strict antitonicity of `eggArea` on `[0, 1]`. -/
theorem eggArea_strict_bounds_coarse {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {k : ℝ} (hk : k ∈ Ioo 0 1) :
    8 / 3 * a * b * q < eggArea a b q k ∧ eggArea a b q k < π * a * b * q := by
  have hanti := strictAntiOn_eggArea ha hb hq
  have hk_Icc : k ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hk
  have h1 : eggArea a b q 1 < eggArea a b q k := hanti hk_Icc ⟨zero_le_one, le_rfl⟩ hk.2
  have h0 : eggArea a b q k < eggArea a b q 0 := hanti ⟨le_rfl, zero_le_one⟩ hk_Icc hk.1
  rw [eggArea_one] at h1
  rw [eggArea_zero] at h0
  exact ⟨h1, by linarith⟩

/-- For every non-degenerate Hügelschäffer curve (`a, b, w > 0`, `w ≠ a`), the planar Lebesgue area
of `eggRegion` lies strictly between `8 / 3 * a * b * q` and `π * a * b * q` at
`q = shapeParam a w`. -/
theorem volume_real_eggRegion_strict_bounds_coarse {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hne : w ≠ a) :
    8 / 3 * a * b * shapeParam a w <
        MeasureTheory.volume.real (eggRegion a b w (shapeParam a w)) ∧
      MeasureTheory.volume.real (eggRegion a b w (shapeParam a w)) <
        π * a * b * shapeParam a w := by
  rw [volume_real_eggRegion_eq_eggArea ha hb hw hne]
  exact eggArea_strict_bounds_coarse ha hb (shapeParam_pos ha hw)
    ⟨eggModulus_pos ha hw, eggModulus_lt_one ha hw hne⟩

/-! ### 2. Upper decrement `∇_q`, lower increments `Δ_q`, and counterexamples -/

/-- The degree-2 Taylor upper decrement `∇_q = π / 8 * a * b * q * k^2`. -/
def eggAreaUpperDecrement (a b q k : ℝ) : ℝ := π / 8 * a * b * q * k ^ 2

/-- Defining equation for `eggAreaUpperDecrement`. -/
theorem eggAreaUpperDecrement_def (a b q k : ℝ) :
    eggAreaUpperDecrement a b q k = π / 8 * a * b * q * k ^ 2 := (rfl)

/-- Case I (`w < a`, `a ≠ 0`) geometric formula `∇_q = π / (8 a) * b * w^2`. -/
theorem eggAreaUpperDecrement_of_lt {a b w : ℝ} (ha : a ≠ 0) (h : w < a) :
    eggAreaUpperDecrement a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      π / (8 * a) * b * w ^ 2 := by
  rw [eggAreaUpperDecrement_def, eggModulus_of_lt h, shapeParam_of_lt h]
  field_simp [ha]

/-- Case II (`a < w`, `w ≠ 0`) geometric formula `∇_q = π / (8 w^3) * a^4 * b`. -/
theorem eggAreaUpperDecrement_of_gt {a b w : ℝ} (hw : w ≠ 0) (h : a < w) :
    eggAreaUpperDecrement a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      π / (8 * w ^ 3) * a ^ 4 * b := by
  rw [eggAreaUpperDecrement_def, eggModulus_def, shapeParam_of_gt h]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp [ha, hw]

/-- Identity `π * a * b * q - eggAreaUpperDecrement a b q k = taylorPolyArea a b q 2 k`. -/
theorem pi_sub_eggAreaUpperDecrement_eq_taylorPolyArea_two (a b q k : ℝ) :
    π * a * b * q - eggAreaUpperDecrement a b q k = taylorPolyArea a b q 2 k := by
  rw [eggAreaUpperDecrement_def, taylorPolyArea_two]; ring

/-- The unscaled lower increment `Δ_q^raw = a * b * q * π * (1 - k)` omitting the `8 / 3` offset. -/
def eggAreaLowerIncrementRaw (a b q k : ℝ) : ℝ := a * b * q * π * (1 - k)

/-- Defining equation for `eggAreaLowerIncrementRaw`. -/
theorem eggAreaLowerIncrementRaw_def (a b q k : ℝ) :
    eggAreaLowerIncrementRaw a b q k = a * b * q * π * (1 - k) := (rfl)

/-- Case I (`w < a`, `a ≠ 0`) evaluation of `eggAreaLowerIncrementRaw`: `b * π * (a - w)`. -/
theorem eggAreaLowerIncrementRaw_of_lt {a b w : ℝ} (ha : a ≠ 0) (h : w < a) :
    eggAreaLowerIncrementRaw a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      b * π * (a - w) := by
  rw [eggAreaLowerIncrementRaw_def, eggModulus_of_lt h, shapeParam_of_lt h]
  field_simp [ha]

/-- Case II (`a < w`, `w ≠ 0`) evaluation of `eggAreaLowerIncrementRaw`:
`a^2 / w^2 * b * π * (w - a)`. -/
theorem eggAreaLowerIncrementRaw_of_gt {a b w : ℝ} (hw : w ≠ 0) (h : a < w) :
    eggAreaLowerIncrementRaw a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      a ^ 2 / w ^ 2 * b * π * (w - a) := by
  rw [eggAreaLowerIncrementRaw_def, eggModulus_def, shapeParam_of_gt h]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp [ha, hw]

/-- Algebraic relation showing that `eggAreaLowerIncrementRaw` pairs with `8 / 3 * a * b * q * k`
(with the factor `k`), rather than `8 / 3 * a * b * q`:
`secondTaylorPolyArea a b q 1 1 k = 8 / 3 * a * b * q * k + eggAreaLowerIncrementRaw a b q k`. -/
theorem secondTaylorPolyArea_one_one_eq_mul_add_raw (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 1 k =
      8 / 3 * a * b * q * k + eggAreaLowerIncrementRaw a b q k := by
  rw [secondTaylorPolyArea_one_one, taylorPolyArea_zero, eggAreaLowerIncrementRaw_def]; ring

/-- General refutation of the unscaled lower bound `8 / 3 * a * b * q + Δ_q^raw ≤ A(k)`: for any
`a, b, q > 0` and `k ∈ [0, 8 / (3π))`, `8 / 3 * a * b * q + a * b * q * π * (1 - k)` strictly
exceeds `π * a * b * q ≥ eggArea a b q k`. -/
theorem not_raw_lower_bound_of_lt {a b q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hk0 : 0 ≤ k) (hk : k < 8 / (3 * π)) :
    ¬ (8 / 3 * a * b * q + eggAreaLowerIncrementRaw a b q k ≤ eggArea a b q k) := by
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi_pos : 0 < π := Real.pi_pos
  have hk1 : k ≤ 1 := by
    have h8 : 8 / (3 * π) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have habq_pos : 0 < a * b * q := mul_pos (mul_pos ha hb) hq
  have hupper : eggArea a b q k ≤ π * a * b * q :=
    (eggArea_bounds_coarse habq_pos.le ⟨hk0, hk1⟩).2
  have hk_mul : k * (3 * π) < 8 := (lt_div_iff₀ (by positivity)).mp hk
  have hexcess : π * a * b * q < 8 / 3 * a * b * q + eggAreaLowerIncrementRaw a b q k := by
    rw [eggAreaLowerIncrementRaw_def]
    nlinarith
  linarith

/-- Concrete Case I counterexample (`a = 2, b = 1, w = 1`, satisfying `a, b, w > 0` and `w < a`):
the unscaled lower bound `8 / 3 * a * b * q + Δ_q^raw ≤ Area(F_{q, egg})` fails on the genuine
planar Lebesgue area `MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1))`. -/
theorem not_raw_lower_bound_caseI :
    ¬ (8 / 3 * 2 * 1 * shapeParam 2 1 +
        eggAreaLowerIncrementRaw 2 1 (shapeParam 2 1) (eggModulus 2 1 (shapeParam 2 1)) ≤
      MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1))) := by
  rw [volume_real_eggRegion_eq_eggArea (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine not_raw_lower_bound_of_lt (by norm_num) (by norm_num)
    (shapeParam_pos (by norm_num) (by norm_num)) (eggModulus_pos (by norm_num) (by norm_num)).le ?_
  rw [eggModulus_of_lt (by norm_num), lt_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

/-- Concrete Case II counterexample (`a = 1, b = 1, w = 2`, satisfying `a, b, w > 0` and `a < w`):
the unscaled lower bound `8 / 3 * a * b * q + Δ_q^raw ≤ Area(F_{q, egg})` also fails in Case II. -/
theorem not_raw_lower_bound_caseII :
    ¬ (8 / 3 * 1 * 1 * shapeParam 1 2 +
        eggAreaLowerIncrementRaw 1 1 (shapeParam 1 2) (eggModulus 1 2 (shapeParam 1 2)) ≤
      MeasureTheory.volume.real (eggRegion 1 1 2 (shapeParam 1 2))) := by
  rw [volume_real_eggRegion_eq_eggArea (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine not_raw_lower_bound_of_lt (by norm_num) (by norm_num)
    (shapeParam_pos (by norm_num) (by norm_num)) (eggModulus_pos (by norm_num) (by norm_num)).le ?_
  rw [eggModulus_of_gt (by norm_num), lt_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

/-- Sharp repaired degree-1 Taylor lower increment `Δ_q = a * b * q * (π - 8 / 3) * (1 - k)`
corresponding to `secondTaylorPolyArea a b q 1 1 k - 8 / 3 * a * b * q`. -/
def eggAreaLowerIncrement (a b q k : ℝ) : ℝ := a * b * q * (π - 8 / 3) * (1 - k)

/-- Defining equation for `eggAreaLowerIncrement`. -/
theorem eggAreaLowerIncrement_def (a b q k : ℝ) :
    eggAreaLowerIncrement a b q k = a * b * q * (π - 8 / 3) * (1 - k) := (rfl)

/-- Case I (`w < a`, `a ≠ 0`) geometric formula `Δ_q = b * (π - 8 / 3) * (a - w)`. -/
theorem eggAreaLowerIncrement_of_lt {a b w : ℝ} (ha : a ≠ 0) (h : w < a) :
    eggAreaLowerIncrement a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      b * (π - 8 / 3) * (a - w) := by
  rw [eggAreaLowerIncrement_def, eggModulus_of_lt h, shapeParam_of_lt h]
  field_simp [ha]

/-- Case II (`a < w`, `w ≠ 0`) geometric formula
`Δ_q = a^2 / w^2 * b * (π - 8 / 3) * (w - a)`. -/
theorem eggAreaLowerIncrement_of_gt {a b w : ℝ} (hw : w ≠ 0) (h : a < w) :
    eggAreaLowerIncrement a b (shapeParam a w) (eggModulus a w (shapeParam a w)) =
      a ^ 2 / w ^ 2 * b * (π - 8 / 3) * (w - a) := by
  rw [eggAreaLowerIncrement_def, eggModulus_def, shapeParam_of_gt h]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp [ha, hw]

/-- Exact algebraic identity linking `eggAreaLowerIncrement` to the degree-1 second Taylor
polynomial `secondTaylorPolyArea a b q 1 1 k = a * b * q * π + a * b * q * (8 / 3 - π) * k`. -/
theorem secondTaylorPolyArea_one_one_eq_add_lowerIncrement (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 1 k =
      8 / 3 * a * b * q + eggAreaLowerIncrement a b q k := by
  rw [secondTaylorPolyArea_one_one, taylorPolyArea_zero, eggAreaLowerIncrement_def]; ring

/-- Full four-step double-sided Taylor inequality chain for `0 ≤ a * b * q` and `k ∈ [0, 1]`:
`8 / 3 * a * b * q ≤ 8 / 3 * a * b * q + Δ_q ≤ A(k) ≤ π * a * b * q - ∇_q ≤ π * a * b * q`. -/
theorem eggArea_bounds_refined {a b q : ℝ} (habq : 0 ≤ a * b * q) {k : ℝ} (hk : k ∈ Icc 0 1) :
    8 / 3 * a * b * q ≤ 8 / 3 * a * b * q + eggAreaLowerIncrement a b q k ∧
      8 / 3 * a * b * q + eggAreaLowerIncrement a b q k ≤ eggArea a b q k ∧
      eggArea a b q k ≤ π * a * b * q - eggAreaUpperDecrement a b q k ∧
      π * a * b * q - eggAreaUpperDecrement a b q k ≤ π * a * b * q := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hpi : (8 : ℝ) / 3 < π := by linarith [Real.pi_gt_three]
  have hinc_nn : 0 ≤ eggAreaLowerIncrement a b q k := by
    rw [eggAreaLowerIncrement_def]
    exact mul_nonneg (mul_nonneg habq (by linarith)) (sub_nonneg.mpr hk.2)
  have hdec_nn : 0 ≤ eggAreaUpperDecrement a b q k := by
    rw [eggAreaUpperDecrement_def]
    have : 0 ≤ π / 8 * (a * b * q) * k ^ 2 := by positivity
    linarith
  have hlow := secondTaylorPolyArea_le_eggArea habq hβ 1 hk
  rw [secondTaylorPolyArea_one_one_eq_add_lowerIncrement] at hlow
  have hhigh := eggArea_le_taylorPolyArea habq 2 ⟨by linarith [hk.1], hk.2⟩
  rw [← pi_sub_eggAreaUpperDecrement_eq_taylorPolyArea_two] at hhigh
  exact ⟨by linarith, hlow, hhigh, by linarith⟩

/-! ### 3. Higher-degree Table 4 refinements (Remark 5.2) and strict interior bounds -/

/-- Higher-degree Taylor refinement: for `0 ≤ a * b * q`, `k ∈ [0, 1]`, `1 ≤ j`, and `2 ≤ n`,
`secondTaylorPolyArea a b q 1 j k` and `taylorPolyArea a b q n k` bound `eggArea a b q k` at least
as tightly as the degree-1 / degree-2 estimates. -/
theorem eggArea_higher_degree_refinement {a b q : ℝ} (habq : 0 ≤ a * b * q)
    {k : ℝ} (hk : k ∈ Icc 0 1) {j n : ℕ} (hj : 1 ≤ j) (hn : 2 ≤ n) :
    8 / 3 * a * b * q + eggAreaLowerIncrement a b q k ≤ secondTaylorPolyArea a b q 1 j k ∧
      secondTaylorPolyArea a b q 1 j k ≤ eggArea a b q k ∧
      eggArea a b q k ≤ taylorPolyArea a b q n k ∧
      taylorPolyArea a b q n k ≤ π * a * b * q - eggAreaUpperDecrement a b q k := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  refine ⟨?_, secondTaylorPolyArea_le_eggArea habq hβ j hk,
    eggArea_le_taylorPolyArea habq n ⟨by linarith [hk.1], hk.2⟩, ?_⟩
  · rw [← secondTaylorPolyArea_one_one_eq_add_lowerIncrement]
    exact monotone_secondTaylorPolyArea habq hβ hk hj
  · rw [pi_sub_eggAreaUpperDecrement_eq_taylorPolyArea_two]
    exact antitone_taylorPolyArea habq k hn

/-- Strict interior improvement at degrees `j = 2` and `n = 4`: for `a, b, q > 0` and `k ∈ (0, 1)`,
the quadratic second Taylor polynomial and quartic first Taylor polynomial strictly improve upon
the degree-1 lower bound and degree-2 upper bound. -/
theorem eggArea_strict_degree_two_four_refinement {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) {k : ℝ} (hk : k ∈ Ioo 0 1) :
    8 / 3 * a * b * q + eggAreaLowerIncrement a b q k < secondTaylorPolyArea a b q 1 2 k ∧
      secondTaylorPolyArea a b q 1 2 k ≤ eggArea a b q k ∧
      eggArea a b q k ≤ taylorPolyArea a b q 4 k ∧
      taylorPolyArea a b q 4 k < π * a * b * q - eggAreaUpperDecrement a b q k := by
  have habq : 0 < a * b * q := mul_pos (mul_pos ha hb) hq
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hk_Icc : k ∈ Icc 0 1 := Ioo_subset_Icc_self hk
  have hpi : (8 : ℝ) / 3 < π := by linarith [Real.pi_gt_three]
  refine ⟨?_, secondTaylorPolyArea_le_eggArea habq.le hβ 2 hk_Icc,
    eggArea_le_taylorPolyArea habq.le 4 ⟨by linarith [hk.1], hk.2.le⟩, ?_⟩
  · have hdiff : secondTaylorPolyArea a b q 1 2 k -
        (8 / 3 * a * b * q + eggAreaLowerIncrement a b q k) =
        a * b * q * (π - 8 / 3) * k * (1 - k) := by
      rw [secondTaylorPolyArea_one_two, taylorPolyArea_one, eggAreaLowerIncrement_def]; ring
    have hpos : 0 < a * b * q * (π - 8 / 3) * k * (1 - k) :=
      mul_pos (mul_pos (mul_pos habq (by linarith)) hk.1) (sub_pos.mpr hk.2)
    linarith
  · have hdiff : (π * a * b * q - eggAreaUpperDecrement a b q k) - taylorPolyArea a b q 4 k =
        1 / 64 * (a * b * q) * π * k ^ 4 := by
      rw [pi_sub_eggAreaUpperDecrement_eq_taylorPolyArea_two, taylorPolyArea_two,
        taylorPolyArea_four]
      ring
    have hk4 : 0 < k ^ 4 := pow_pos hk.1 4
    have hpos : 0 < 1 / 64 * (a * b * q) * π * k ^ 4 := by positivity
    linarith

/-- Strict refined bounds on `(0, 1)`: for `a, b, q > 0` and `k ∈ (0, 1)`, all four inequalities in
`8 / 3 * a * b * q < 8 / 3 * a * b * q + Δ_q < A(k) < π * a * b * q - ∇_q < π * a * b * q`
hold strictly. -/
theorem eggArea_strict_bounds_refined {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {k : ℝ} (hk : k ∈ Ioo 0 1) :
    8 / 3 * a * b * q < 8 / 3 * a * b * q + eggAreaLowerIncrement a b q k ∧
      8 / 3 * a * b * q + eggAreaLowerIncrement a b q k < eggArea a b q k ∧
      eggArea a b q k < π * a * b * q - eggAreaUpperDecrement a b q k ∧
      π * a * b * q - eggAreaUpperDecrement a b q k < π * a * b * q := by
  have habq : 0 < a * b * q := mul_pos (mul_pos ha hb) hq
  have hpi : (8 : ℝ) / 3 < π := by linarith [Real.pi_gt_three]
  have h24 := eggArea_strict_degree_two_four_refinement ha hb hq hk
  have hinc_pos : 0 < eggAreaLowerIncrement a b q k := by
    rw [eggAreaLowerIncrement_def]
    exact mul_pos (mul_pos habq (by linarith)) (sub_pos.mpr hk.2)
  have hdec_pos : 0 < eggAreaUpperDecrement a b q k := by
    rw [eggAreaUpperDecrement_def]
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
    have : 0 < π / 8 * (a * b * q) * k ^ 2 := by positivity
    linarith
  exact ⟨by linarith, h24.1.trans_le h24.2.1, h24.2.2.1.trans_lt h24.2.2.2, by linarith⟩

/-- Geometric refined area sandwich for every non-degenerate Hügelschäffer curve (`a, b, w > 0`,
`w ≠ a`) on the planar Lebesgue area `MeasureTheory.volume.real (eggRegion a b w (shapeParam a w))`.
-/
theorem volume_real_eggRegion_strict_bounds_refined {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hne : w ≠ a) :
    let q := shapeParam a w
    let k := eggModulus a w q
    8 / 3 * a * b * q < 8 / 3 * a * b * q + eggAreaLowerIncrement a b q k ∧
      8 / 3 * a * b * q + eggAreaLowerIncrement a b q k <
        MeasureTheory.volume.real (eggRegion a b w q) ∧
      MeasureTheory.volume.real (eggRegion a b w q) <
        π * a * b * q - eggAreaUpperDecrement a b q k ∧
      π * a * b * q - eggAreaUpperDecrement a b q k < π * a * b * q := by
  dsimp only
  rw [volume_real_eggRegion_eq_eggArea ha hb hw hne]
  exact eggArea_strict_bounds_refined ha hb (shapeParam_pos ha hw)
    ⟨eggModulus_pos ha hw, eggModulus_lt_one ha hw hne⟩

/-- Explicit degree-10 first and second Taylor polynomial sandwich for `eggArea a b q k` on
`[0, 1]`. -/
theorem eggArea_degree_ten_sandwich {a b q : ℝ} (habq : 0 ≤ a * b * q) {k : ℝ} (hk : k ∈ Icc 0 1) :
    a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6 - 35 / 16384 * k ^ 8) +
        a * b * q * (8 / 3 - 13965 / 16384 * π) * k ^ 10 ≤
      eggArea a b q k ∧
      eggArea a b q k ≤
        a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6 -
          35 / 16384 * k ^ 8 - 147 / 131072 * k ^ 10) := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hlow := secondTaylorPolyArea_le_eggArea habq hβ 10 hk
  rw [secondTaylorPolyArea_one_ten, taylorPolyArea_nine] at hlow
  have hhigh := eggArea_le_taylorPolyArea habq 10 ⟨by linarith [hk.1], hk.2⟩
  rw [taylorPolyArea_ten] at hhigh
  exact ⟨hlow, hhigh⟩

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

/-- Joint Case I (`a = 2, b = 1, w = 1`, `w < a`) intended-domain witness verifying the disjoint
algebraic locus decomposition, parametric surjectivity, Green/Lebesgue/`eggArea` identity, and
strict refined Taylor area bounds on a genuine non-degenerate Hügelschäffer curve. -/
theorem caseI_intended_domain_witness :
    curveLocus 2 1 1 = eggLocus 2 1 1 ∪ hypLocus 2 1 1 ∧
      Disjoint (eggLocus 2 1 1) (hypLocus 2 1 1) ∧
      eggLocus 2 1 1 = eggPoint 2 1 1 (shapeParam 2 1) '' Icc 0 (2 * π) ∧
      MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1)) =
        TauCeti.signedArea (eggComplexCurve 2 1 1 (shapeParam 2 1)) 0 (2 * π) ∧
      MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1)) = eggArea 2 1 1 (1 / 2) ∧
      16 / 3 + (π - 8 / 3) < MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1)) ∧
      MeasureTheory.volume.real (eggRegion 2 1 1 (shapeParam 2 1)) < 2 * π - π / 16 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hw : (0 : ℝ) < 1 := by norm_num
  have hlt : (1 : ℝ) < 2 := by norm_num
  have hne : (1 : ℝ) ≠ 2 := by norm_num
  have hq : shapeParam 2 1 = 1 := shapeParam_of_lt hlt
  have hk : eggModulus 2 1 (shapeParam 2 1) = 1 / 2 := eggModulus_of_lt hlt
  have href := volume_real_eggRegion_strict_bounds_refined ha hb hw hne
  dsimp only at href
  rw [eggAreaLowerIncrement_of_lt (by norm_num) hlt,
    eggAreaUpperDecrement_of_lt (by norm_num) hlt, hq] at href
  refine ⟨curveLocus_eq_eggLocus_union_hypLocus ha hb hw,
    disjoint_eggLocus_hypLocus hw,
    eggLocus_eq_image_eggPoint ha hb hw hne,
    (volume_real_eggRegion_eq_eggArea ha hb hw hne).trans
      (signedArea_eggComplexCurve_eq_eggArea ha hw hne).symm,
    by rw [volume_real_eggRegion_eq_eggArea ha hb hw hne, hk, hq],
    by rw [hq]; linarith [href.2.1],
    by rw [hq]; linarith [href.2.2.1]⟩

/-- Joint Case II (`a = 1, b = 1, w = 2`, `a < w`) intended-domain witness verifying the disjoint
algebraic locus decomposition, parametric surjectivity, Green/Lebesgue/`eggArea` identity, and
strict refined Taylor area bounds on a genuine non-degenerate Case II Hügelschäffer curve. -/
theorem caseII_intended_domain_witness :
    curveLocus 1 1 2 = eggLocus 1 1 2 ∪ hypLocus 1 1 2 ∧
      Disjoint (eggLocus 1 1 2) (hypLocus 1 1 2) ∧
      eggLocus 1 1 2 = eggPoint 1 1 2 (shapeParam 1 2) '' Icc 0 (2 * π) ∧
      MeasureTheory.volume.real (eggRegion 1 1 2 (shapeParam 1 2)) =
        TauCeti.signedArea (eggComplexCurve 1 1 2 (shapeParam 1 2)) 0 (2 * π) ∧
      MeasureTheory.volume.real (eggRegion 1 1 2 (shapeParam 1 2)) =
        eggArea 1 1 (1 / 2) (1 / 2) ∧
      4 / 3 + 1 / 4 * (π - 8 / 3) <
        MeasureTheory.volume.real (eggRegion 1 1 2 (shapeParam 1 2)) ∧
      MeasureTheory.volume.real (eggRegion 1 1 2 (shapeParam 1 2)) < π / 2 - π / 64 := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hw : (0 : ℝ) < 2 := by norm_num
  have hgt : (1 : ℝ) < 2 := by norm_num
  have hne : (2 : ℝ) ≠ 1 := by norm_num
  have hq : shapeParam 1 2 = 1 / 2 := shapeParam_of_gt hgt
  have hk : eggModulus 1 2 (shapeParam 1 2) = 1 / 2 := eggModulus_of_gt hgt
  have href := volume_real_eggRegion_strict_bounds_refined ha hb hw hne
  dsimp only at href
  rw [eggAreaLowerIncrement_of_gt (by norm_num) hgt,
    eggAreaUpperDecrement_of_gt (by norm_num) hgt, hq] at href
  refine ⟨curveLocus_eq_eggLocus_union_hypLocus ha hb hw,
    disjoint_eggLocus_hypLocus hw,
    eggLocus_eq_image_eggPoint ha hb hw hne,
    (volume_real_eggRegion_eq_eggArea ha hb hw hne).trans
      (signedArea_eggComplexCurve_eq_eggArea ha hw hne).symm,
    by rw [volume_real_eggRegion_eq_eggArea ha hb hw hne, hk, hq],
    by rw [hq]; linarith [href.2.1],
    by rw [hq]; linarith [href.2.2.1]⟩

end

end Papers.arxiv_2403_04944.HugelschafferCurve
