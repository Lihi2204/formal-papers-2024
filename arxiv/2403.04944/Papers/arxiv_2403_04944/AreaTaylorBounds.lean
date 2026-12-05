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

public import Papers.arxiv_2403_04944.CurveAndArea
public import Papers.arxiv_2403_04944.DoubleSidedTaylor
public import Papers.arxiv_2403_04944.EllipticSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Parametric Completeness, Geometric Area Bridges, and Taylor Polynomials for the Egg Area

This module connects the geometric Hügelschäffer egg curve of Sections 1–2 to the analytic area
function `eggArea` of Section 4, proves exact parametric surjectivity of the egg parametrization
over `[0, 2π]` and `[0, π]` / `[π, 2π]`, establishes the degenerate parabola-and-line factorization
at `k = 1`, and formalizes the first and second Taylor approximations of `eggArea` together with
their double-sided monotonicity chain and explicit degree `0..10` polynomials (Table 4) from
Maja Petrović and Branko Malešević, *"The area of Hügelschäffer curves via Taylor series"*,
`arXiv:2403.04944v1`.

## Main declarations

* `HugelschafferCurve.upperEggArc_eq_unifiedEggLocus_nonneg`,
  `HugelschafferCurve.lowerEggArc_eq_unifiedEggLocus_nonpos`,
  `HugelschafferCurve.unifiedEggLocus_eq_upperEggArc_union_lowerEggArc`,
  `HugelschafferCurve.unifiedEggLocus_eq_image_eggPoint`,
  `HugelschafferCurve.eggLocus_eq_image_eggPoint`: exact set equalities identifying the upper,
  lower, and full algebraic egg loci with the trigonometric parametrization `eggPoint`.
* `HugelschafferCurve.eggAreaIntegral_eq_eggArea`,
  `HugelschafferCurve.eggAreaIntegral_shapeParam_eq_eggArea`,
  `HugelschafferCurve.volume_real_eggRegion_eq_eggArea`,
  `HugelschafferCurve.signedArea_eggComplexCurve_eq_eggArea`: bridges identifying the parametric
  integral, two-dimensional Lebesgue area, and Green's-theorem signed area of a non-degenerate
  Hügelschäffer egg curve with `eggArea a b q k` at `k = eggModulus a w q`.
* `HugelschafferCurve.unifiedCubicPoly_of_zero_dist`,
  `HugelschafferCurve.unifiedCubicPoly_of_sq_mul_eq`: degenerate factorizations of the unified
  cubic into an ellipse at `w = 0` (`k = 0`) and into a line `x = -a` times a parabola at
  `q^2 w = a` (`k = 1`).
* `HugelschafferCurve.taylorPolyArea`, `HugelschafferCurve.secondTaylorPolyArea`,
  `HugelschafferCurve.taylorPolyArea_eq_rightTaylorPoly`,
  `HugelschafferCurve.secondTaylorPolyArea_eq_secondRightTaylorPoly`: first and second Taylor
  approximations of `eggArea` at `0` and their bridges to `DoubleSidedTaylor`.
* `HugelschafferCurve.taylorPolyArea_two_mul_eq_succ`,
  `HugelschafferCurve.antitone_taylorPolyArea`,
  `HugelschafferCurve.eggArea_le_taylorPolyArea`,
  `HugelschafferCurve.monotone_secondTaylorPolyArea`,
  `HugelschafferCurve.secondTaylorPolyArea_le_eggArea`: double-sided Taylor monotonicity chain
  for `eggArea`.
* `HugelschafferCurve.taylorPolyArea_zero`..`HugelschafferCurve.taylorPolyArea_ten`,
  `HugelschafferCurve.secondTaylorPolyArea_one_zero`..
  `HugelschafferCurve.secondTaylorPolyArea_one_ten`: explicit degree `0..10` polynomials (Table 4).

## Source correspondence

* Section 1 (`\label{11}`, lines 273–302):
  `HugelschafferCurve.upperEggArc_eq_unifiedEggLocus_nonneg`,
  `HugelschafferCurve.lowerEggArc_eq_unifiedEggLocus_nonpos`,
  `HugelschafferCurve.unifiedEggLocus_eq_upperEggArc_union_lowerEggArc`,
  `HugelschafferCurve.unifiedEggLocus_eq_image_eggPoint`,
  `HugelschafferCurve.eggLocus_eq_image_eggPoint`.
* Section 4 (`\label{3_putica}`, `\label{FirstA}`, `\label{SecondA}`, `\label{Nejednakosti_za_A}`,
  Table 4, lines 1082–1255):
  `HugelschafferCurve.eggAreaIntegral_eq_eggArea`,
  `HugelschafferCurve.volume_real_eggRegion_eq_eggArea`,
  `HugelschafferCurve.signedArea_eggComplexCurve_eq_eggArea`,
  `HugelschafferCurve.unifiedCubicPoly_of_zero_dist`,
  `HugelschafferCurve.unifiedCubicPoly_of_sq_mul_eq`,
  `HugelschafferCurve.taylorPolyArea`, `HugelschafferCurve.secondTaylorPolyArea`,
  `HugelschafferCurve.antitone_taylorPolyArea`, `HugelschafferCurve.eggArea_le_taylorPolyArea`,
  `HugelschafferCurve.monotone_secondTaylorPolyArea`,
  `HugelschafferCurve.secondTaylorPolyArea_le_eggArea`, and explicit Table 4 evaluations.
-/

public section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open MeasureTheory Real Set
open scoped Nat Real

noncomputable section

/-! ### 1. Parametric completeness of the Hügelschäffer egg curve -/

private lemma eggPoint_two_pi_sub (a b w q t : ℝ) :
    eggPoint a b w q (2 * π - t) = ((eggPoint a b w q t).1, -(eggPoint a b w q t).2) := by
  have hs : Real.sin (2 * π - t) = -Real.sin t := by
    rw [show 2 * π - t = -t + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
  have hc : Real.cos (2 * π - t) = Real.cos t := by
    rw [show 2 * π - t = -t + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg]
  ext <;> simp [eggPoint_def, eggX_def, eggY_def, hs, hc]

/-- For positive parameters `b, q > 0` with `0 ≤ q^2 w < a`, the upper egg arc
`upperEggArc a b w q` equals the upper half `{p ∈ unifiedEggLocus a b w q | 0 ≤ p.2}` of the
unified algebraic egg locus. -/
theorem upperEggArc_eq_unifiedEggLocus_nonneg {a b w q : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    upperEggArc a b w q = {p ∈ unifiedEggLocus a b w q | 0 ≤ p.2} := by
  rw [upperEggArc_def]
  have ha : 0 < a := hqw0.trans_lt hqwa
  have hqb : 0 < q * b := mul_pos hq hb
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨eggPoint_mem_unifiedEggLocus ha hqw0 hqwa.le t,
      by rw [eggPoint_snd, eggY_def]
         exact mul_nonneg hqb.le (Real.sin_nonneg_of_mem_Icc ht)⟩
  · rintro ⟨hp, hy0⟩
    rcases p with ⟨x, y⟩
    dsimp only at hy0
    rw [mem_unifiedEggLocus] at hp
    rcases hp with ⟨hpoly, hx⟩
    have hD_pos : 0 < a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hqwa), hx.1]
    have hDy : (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) * y ^ 2 =
        q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) := by
      rw [unifiedCubicPoly_def] at hpoly; linarith
    have ha2_le : a ^ 2 - x ^ 2 ≤ a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x := by
      nlinarith [sq_nonneg (x + q ^ 2 * w)]
    have hy2_le : y ^ 2 ≤ (q * b) ^ 2 := by
      have h1 : (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) * y ^ 2 ≤
          (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) * (q * b) ^ 2 := by
        calc (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) * y ^ 2
            = q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) := hDy
          _ ≤ q ^ 2 * b ^ 2 * (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) :=
              mul_le_mul_of_nonneg_left ha2_le (by positivity)
          _ = (a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x) * (q * b) ^ 2 := by ring
      exact le_of_mul_le_mul_left h1 hD_pos
    have hy_le : y ≤ q * b := by
      have habs := sq_le_sq.mp hy2_le
      rwa [abs_of_nonneg hy0, abs_of_pos hqb] at habs
    set s : ℝ := y / (q * b)
    have hs0 : 0 ≤ s := div_nonneg hy0 hqb.le
    have hs1 : s ≤ 1 := (div_le_one hqb).mpr hy_le
    have hy_eq : y = q * b * s := by dsimp only [s]; field_simp [hqb.ne']
    have hquad : (x + q ^ 2 * w * s ^ 2) ^ 2 = (1 - s ^ 2) * (a ^ 2 - q ^ 4 * w ^ 2 * s ^ 2) := by
      have h0 : q ^ 2 * b ^ 2 *
          ((x + q ^ 2 * w * s ^ 2) ^ 2 - (1 - s ^ 2) * (a ^ 2 - q ^ 4 * w ^ 2 * s ^ 2)) = 0 := by
        rw [unifiedCubicPoly_def, hy_eq] at hpoly
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
    set θ : ℝ := Real.arcsin s
    have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hs0
    have hθ1 : θ ≤ π / 2 := Real.arcsin_le_pi_div_two s
    have hsinθ : Real.sin θ = s := Real.sin_arcsin (by linarith) hs1
    have hcosθ : Real.cos θ = √(1 - s ^ 2) := Real.cos_arcsin s
    have hrad0 : 0 ≤ a ^ 2 - q ^ 4 * w ^ 2 * s ^ 2 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hu2 : q ^ 4 * w ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg s, sq_nonneg (q ^ 2 * w)]
    have hsq_eq : (x + q ^ 2 * w * s ^ 2) ^ 2 =
        (Real.cos θ * √(a ^ 2 - q ^ 4 * w ^ 2 * s ^ 2)) ^ 2 := by
      rw [hquad, mul_pow, hcosθ, Real.sq_sqrt (by nlinarith), Real.sq_sqrt hrad0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · refine ⟨θ, ⟨hθ0, by linarith [Real.pi_pos]⟩, ?_⟩
      ext <;> simp [eggPoint_def, eggX_def, eggY_def, hsinθ, hy_eq]
      linarith
    · refine ⟨π - θ, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [eggPoint_def, eggX_def, eggY_def, Real.sin_pi_sub, Real.cos_pi_sub,
        hsinθ, hy_eq]
      linarith

/-- For positive parameters `b, q > 0` with `0 ≤ q^2 w < a`, the lower egg arc
`lowerEggArc a b w q` equals the lower half `{p ∈ unifiedEggLocus a b w q | p.2 ≤ 0}` of the
unified algebraic egg locus. -/
theorem lowerEggArc_eq_unifiedEggLocus_nonpos {a b w q : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    lowerEggArc a b w q = {p ∈ unifiedEggLocus a b w q | p.2 ≤ 0} := by
  rw [lowerEggArc_def]
  have ha : 0 < a := hqw0.trans_lt hqwa
  have hqb : 0 < q * b := mul_pos hq hb
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, ht, hEq⟩
    have ht' : 2 * π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsym := eggPoint_two_pi_sub a b w q (2 * π - t)
    rw [show 2 * π - (2 * π - t) = t by ring] at hsym
    have hy : y ≤ 0 := by
      have h2 := congrArg Prod.snd (hEq.symm.trans hsym)
      dsimp only at h2
      rw [h2, eggPoint_snd, eggY_def]
      linarith [mul_nonneg hqb.le (Real.sin_nonneg_of_mem_Icc ht')]
    exact ⟨hEq ▸ eggPoint_mem_unifiedEggLocus ha hqw0 hqwa.le t, hy⟩
  · rintro ⟨hp, hy0⟩
    dsimp only at hy0
    have hp_neg : (x, -y) ∈ {p ∈ unifiedEggLocus a b w q | 0 ≤ p.2} := by
      refine ⟨?_, by dsimp; linarith⟩
      rw [mem_unifiedEggLocus] at hp ⊢
      exact ⟨by rw [unifiedCubicPoly_def] at hp ⊢; linear_combination hp.1, hp.2⟩
    rw [← upperEggArc_eq_unifiedEggLocus_nonneg hb hq hqw0 hqwa, upperEggArc_def] at hp_neg
    rcases hp_neg with ⟨t, ht, htEq⟩
    refine ⟨2 * π - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [eggPoint_two_pi_sub, htEq, neg_neg]

/-- The unified algebraic egg locus decomposes into the union of the upper and lower egg arcs:
`unifiedEggLocus a b w q = upperEggArc a b w q ∪ lowerEggArc a b w q`. -/
theorem unifiedEggLocus_eq_upperEggArc_union_lowerEggArc {a b w q : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    unifiedEggLocus a b w q = upperEggArc a b w q ∪ lowerEggArc a b w q := by
  rw [upperEggArc_eq_unifiedEggLocus_nonneg hb hq hqw0 hqwa,
    lowerEggArc_eq_unifiedEggLocus_nonpos hb hq hqw0 hqwa]
  ext p
  simp only [mem_union, mem_ofPred_eq]
  exact ⟨fun hp ↦ (le_total 0 p.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Exact parametric surjectivity: for `b, q > 0` and `0 ≤ q^2 w < a`, the parametrization
`eggPoint a b w q` over `[0, 2π]` traces out the entire locus `unifiedEggLocus a b w q`. -/
theorem unifiedEggLocus_eq_image_eggPoint {a b w q : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    unifiedEggLocus a b w q = eggPoint a b w q '' Icc 0 (2 * π) := by
  rw [unifiedEggLocus_eq_upperEggArc_union_lowerEggArc hb hq hqw0 hqwa, upperEggArc_def,
    lowerEggArc_def, ← image_union,
    Icc_union_Icc_eq_Icc Real.pi_pos.le (by linarith [Real.pi_pos])]

/-- For every non-degenerate Hügelschäffer curve (`a, b, w > 0`, `w ≠ a`), the egg branch
`eggLocus a b w` of the cubic curve equals the image of `[0, 2π]` under
`eggPoint a b w (shapeParam a w)`. -/
theorem eggLocus_eq_image_eggPoint {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hne : w ≠ a) :
    eggLocus a b w = eggPoint a b w (shapeParam a w) '' Icc 0 (2 * π) := by
  rw [← unifiedEggLocus_shapeParam ha hb hw]
  exact unifiedEggLocus_eq_image_eggPoint hb (shapeParam_pos ha hw)
    (mul_nonneg (sq_nonneg _) hw.le) (shapeParam_sq_mul_lt ha hw hne)

/-! ### 2. Bridges between geometric egg area (`CurveAndArea`) and `eggArea` -/

/-- For `w, q > 0` with `q^2 w < a`, the parametric area integral `eggAreaIntegral a b w q` agrees
with `eggArea a b q (eggModulus a w q)` expressed via the complete elliptic integrals `K`, `E`, and
`D`. -/
theorem eggAreaIntegral_eq_eggArea {a b w q : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    eggAreaIntegral a b w q = eggArea a b q (eggModulus a w q) := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  have ha : 0 < a := hqw_pos.trans hqwa
  have hk_pos : 0 < eggModulus a w q := by rw [eggModulus_def]; exact div_pos hqw_pos ha
  have hk_lt : eggModulus a w q < 1 := by rw [eggModulus_def]; exact (div_lt_one ha).mpr hqwa
  have hk_Ioo : eggModulus a w q ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hk_lt⟩
  rw [eggAreaIntegral_eq_legendre_of_lt hw hq hqwa, eggArea_of_mem_Ioo a b q hk_Ioo,
    ellipticD_of_ne_zero hk_pos.ne']
  have hk2 : (eggModulus a w q) ^ 2 ≠ 0 := pow_ne_zero 2 hk_pos.ne'
  field_simp [hk2]
  ring

/-- For a non-degenerate Hügelschäffer curve (`a, w > 0`, `w ≠ a`), the parametric area integral at
`q = shapeParam a w` equals `eggArea a b (shapeParam a w) (eggModulus a w (shapeParam a w))`. -/
theorem eggAreaIntegral_shapeParam_eq_eggArea {a b w : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    eggAreaIntegral a b w (shapeParam a w) =
      eggArea a b (shapeParam a w) (eggModulus a w (shapeParam a w)) :=
  eggAreaIntegral_eq_eggArea hw (shapeParam_pos ha hw) (shapeParam_sq_mul_lt ha hw hne)

/-- For a non-degenerate Hügelschäffer curve (`a, b, w > 0`, `w ≠ a`), the planar Lebesgue area
`MeasureTheory.volume.real` of `eggRegion` equals `eggArea` at `q = shapeParam a w` and
`k = eggModulus a w q`. -/
theorem volume_real_eggRegion_eq_eggArea {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hne : w ≠ a) :
    MeasureTheory.volume.real (eggRegion a b w (shapeParam a w)) =
      eggArea a b (shapeParam a w) (eggModulus a w (shapeParam a w)) := by
  rw [volume_real_eggRegion hb hw (shapeParam_pos ha hw) (shapeParam_sq_mul_lt ha hw hne),
    eggAreaIntegral_shapeParam_eq_eggArea ha hw hne]

/-- For a non-degenerate Hügelschäffer curve (`a, w > 0`, `w ≠ a`), the Green's-theorem signed area
`TauCeti.signedArea` of `eggComplexCurve` over `[0, 2π]` equals `eggArea` at `q = shapeParam a w`
and `k = eggModulus a w q`. -/
theorem signedArea_eggComplexCurve_eq_eggArea {a b w : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    TauCeti.signedArea (eggComplexCurve a b w (shapeParam a w)) 0 (2 * π) =
      eggArea a b (shapeParam a w) (eggModulus a w (shapeParam a w)) := by
  rw [signedArea_eggComplexCurve (mul_nonneg (sq_nonneg _) hw.le) (shapeParam_sq_mul_lt ha hw hne),
    eggAreaIntegral_shapeParam_eq_eggArea ha hw hne]

/-- Degenerate `k = 0` (`w = 0`) case: the unified cubic reduces to the ellipse polynomial
`q^2 b^2 x^2 + a^2 y^2 - a^2 b^2 q^2`. -/
theorem unifiedCubicPoly_of_zero_dist (a b q : ℝ) (p : ℝ × ℝ) :
    unifiedCubicPoly a b 0 q p =
      q ^ 2 * b ^ 2 * p.1 ^ 2 + a ^ 2 * p.2 ^ 2 - a ^ 2 * b ^ 2 * q ^ 2 := by
  rw [unifiedCubicPoly_def]; ring

/-- Degenerate `k = 1` (`q^2 w = a`) case: the unified cubic factors into the vertical line `x = -a`
and the parabola `2 a y^2 = q^2 b^2 (a - x)`. -/
theorem unifiedCubicPoly_of_sq_mul_eq {a b w q : ℝ} (hqwa : q ^ 2 * w = a) (p : ℝ × ℝ) :
    unifiedCubicPoly a b w q p =
      (p.1 + a) * (2 * a * p.2 ^ 2 - q ^ 2 * b ^ 2 * (a - p.1)) := by
  rw [unifiedCubicPoly_def]
  linear_combination (2 * p.1 * p.2 ^ 2 + (a + q ^ 2 * w) * p.2 ^ 2) * hqwa

/-! ### 3. First and second Taylor approximations for `eggArea` and monotonicity chain -/

/-- The first Taylor polynomial of degree `n` at `0` for the egg-curve area function `eggArea`:
`a b q π - a b q π ∑_{i=1}^{⌊n/2⌋} 1/((2i - 1)(i + 1)) ((2i - 1)‼ / (2i)‼)^2 k^{2i}`. -/
def taylorPolyArea (a b q : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  a * b * q * π - a * b * q * π * ∑ i ∈ Finset.Icc 1 (n / 2),
    (1 / ((2 * (i : ℝ) - 1) * ((i : ℝ) + 1))) *
      ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * k ^ (2 * i)

/-- Defining equation for `taylorPolyArea`. -/
theorem taylorPolyArea_def (a b q : ℝ) (n : ℕ) (k : ℝ) :
    taylorPolyArea a b q n k =
      a * b * q * π - a * b * q * π * ∑ i ∈ Finset.Icc 1 (n / 2),
        (1 / ((2 * (i : ℝ) - 1) * ((i : ℝ) + 1))) *
          ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * k ^ (2 * i) := (rfl)

private lemma sum_eggAreaSeriesCoeff_eq (a b q : ℝ) (m : ℕ) (k : ℝ) :
    a * b * q * π - a * b * q * π * ∑ i ∈ Finset.Icc 1 m,
        (1 / ((2 * (i : ℝ) - 1) * ((i : ℝ) + 1))) *
          ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * k ^ (2 * i) =
      ∑ i ∈ Finset.range (m + 1), eggAreaSeriesCoeff a b q i * k ^ (2 * i) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j), mul_add, sub_add_eq_sub_sub, ih,
      Finset.sum_range_succ _ (j + 1), eggAreaSeriesCoeff_succ, oddDoubleFactorial_succ,
      show 2 * (j + 1) = 2 * j + 2 by ring]
    push_cast
    rw [show 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 by ring,
      show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
    ring

/-- `taylorPolyArea a b q n k` agrees with `DoubleSidedTaylor.rightTaylorPoly` of `eggArea a b q`
at `0`. -/
theorem taylorPolyArea_eq_rightTaylorPoly (a b q : ℝ) (n : ℕ) (k : ℝ) :
    taylorPolyArea a b q n k = DoubleSidedTaylor.rightTaylorPoly (eggArea a b q) 0 n k := by
  rw [DoubleSidedTaylor.rightTaylorPoly_zero_of_hasSum_even
      (fun _ ht ↦ hasSum_eggArea_even a b q (Ioo_subset_Icc_self ht)),
    taylorPolyArea_def, sum_eggAreaSeriesCoeff_eq]

/-- The second Taylor approximation of degree `n` at `0` relative to `β` for `eggArea a b q`. -/
def secondTaylorPolyArea (a b q β : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  match n with
  | 0 => eggArea a b q β
  | m + 1 =>
    taylorPolyArea a b q m k +
      k ^ (m + 1) / β ^ (m + 1) * (eggArea a b q β - taylorPolyArea a b q m β)

/-- Defining equation for `secondTaylorPolyArea`. -/
theorem secondTaylorPolyArea_def (a b q β : ℝ) (n : ℕ) (k : ℝ) :
    secondTaylorPolyArea a b q β n k =
      match n with
      | 0 => eggArea a b q β
      | m + 1 =>
        taylorPolyArea a b q m k +
          k ^ (m + 1) / β ^ (m + 1) * (eggArea a b q β - taylorPolyArea a b q m β) := (rfl)

@[simp, grind =]
theorem secondTaylorPolyArea_zero (a b q β k : ℝ) :
    secondTaylorPolyArea a b q β 0 k = eggArea a b q β := (rfl)

/-- Explicit formula for `secondTaylorPolyArea` at positive degree `m + 1`. -/
theorem secondTaylorPolyArea_succ (a b q β : ℝ) (m : ℕ) (k : ℝ) :
    secondTaylorPolyArea a b q β (m + 1) k =
      taylorPolyArea a b q m k +
        k ^ (m + 1) / β ^ (m + 1) * (eggArea a b q β - taylorPolyArea a b q m β) := (rfl)

private lemma eggAreaSeriesCoeff_nonpos_of_one_le {a b q : ℝ} (habq : 0 ≤ a * b * q)
    {i : ℕ} (hi : 1 ≤ i) : eggAreaSeriesCoeff a b q i ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [eggAreaSeriesCoeff_succ]
  have hpos : 0 ≤ a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
      (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 := by positivity
  linarith

private lemma hasSum_eggAreaSeriesCoeff_Icc (a b q : ℝ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ∀ k ∈ Icc (-β) β, HasSum (fun i : ℕ ↦ eggAreaSeriesCoeff a b q i * k ^ (2 * i))
      (eggArea a b q k) :=
  fun _ hk ↦ hasSum_eggArea_even a b q ⟨by linarith [hk.1, hβ.2], by linarith [hk.2, hβ.2]⟩

/-- For `0 ≤ a * b * q` and `β ∈ (0, 1]` (including `β = 1`), `secondTaylorPolyArea a b q β n k`
agrees with `DoubleSidedTaylor.secondRightTaylorPoly` of `eggArea a b q` on `(0, β)`. -/
theorem secondTaylorPolyArea_eq_secondRightTaylorPoly {a b q β : ℝ} (habq : 0 ≤ a * b * q)
    (hβ : β ∈ Ioc (0 : ℝ) 1) (n : ℕ) (k : ℝ) :
    secondTaylorPolyArea a b q β n k =
      DoubleSidedTaylor.secondRightTaylorPoly (eggArea a b q) 0 β n k := by
  cases n with
  | zero =>
    rw [secondTaylorPolyArea_zero,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_zero_of_hasSum_even_nonpos hβ.1
        (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
        (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi)]
  | succ m =>
    rw [secondTaylorPolyArea_succ,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_succ_of_hasSum_even_nonpos hβ.1
        (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
        (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi),
      div_pow, taylorPolyArea_eq_rightTaylorPoly, taylorPolyArea_eq_rightTaylorPoly]

/-- Pairwise equality `taylorPolyArea a b q (2 * i) k = taylorPolyArea a b q (2 * i + 1) k` of
adjacent even and odd degree first Taylor polynomials of `eggArea`. -/
theorem taylorPolyArea_two_mul_eq_succ (a b q : ℝ) (i : ℕ) (k : ℝ) :
    taylorPolyArea a b q (2 * i) k = taylorPolyArea a b q (2 * i + 1) k := by
  rw [taylorPolyArea_def, taylorPolyArea_def, show 2 * i / 2 = i by omega,
    show (2 * i + 1) / 2 = i by omega]

/-- When `0 ≤ a * b * q`, `taylorPolyArea a b q n k` is antitone in the degree `n`. -/
theorem antitone_taylorPolyArea {a b q : ℝ} (habq : 0 ≤ a * b * q) (k : ℝ) :
    Antitone (fun n ↦ taylorPolyArea a b q n k) := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  simpa only [← taylorPolyArea_eq_rightTaylorPoly] using
    DoubleSidedTaylor.antitone_rightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
      (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
      (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) k

/-- Upper bound `eggArea a b q k ≤ taylorPolyArea a b q n k` across `k ∈ [-1, 1]` when
`0 ≤ a * b * q`. -/
theorem eggArea_le_taylorPolyArea {a b q : ℝ} (habq : 0 ≤ a * b * q) (n : ℕ)
    {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    eggArea a b q k ≤ taylorPolyArea a b q n k := by
  have hβ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  rw [taylorPolyArea_eq_rightTaylorPoly]
  exact DoubleSidedTaylor.le_rightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
    (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
    (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) n hk

/-- For `0 ≤ a * b * q`, `β ∈ (0, 1]`, and `k ∈ [0, β]`, `secondTaylorPolyArea a b q β j k` is
monotone nondecreasing across all degrees `j : ℕ`. -/
theorem monotone_secondTaylorPolyArea {a b q β : ℝ} (habq : 0 ≤ a * b * q)
    (hβ : β ∈ Ioc (0 : ℝ) 1) {k : ℝ} (hk : k ∈ Icc 0 β) :
    Monotone (fun j ↦ secondTaylorPolyArea a b q β j k) := by
  simpa only [← secondTaylorPolyArea_eq_secondRightTaylorPoly habq hβ] using
    DoubleSidedTaylor.monotone_secondRightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
      (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
      (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) hk

/-- Lower bound `secondTaylorPolyArea a b q β j k ≤ eggArea a b q k` across all degrees `j : ℕ` on
`[0, β]` for `0 ≤ a * b * q` and `β ∈ (0, 1]`. -/
theorem secondTaylorPolyArea_le_eggArea {a b q β : ℝ} (habq : 0 ≤ a * b * q)
    (hβ : β ∈ Ioc (0 : ℝ) 1) (j : ℕ) {k : ℝ} (hk : k ∈ Icc 0 β) :
    secondTaylorPolyArea a b q β j k ≤ eggArea a b q k := by
  rw [secondTaylorPolyArea_eq_secondRightTaylorPoly habq hβ]
  exact DoubleSidedTaylor.secondRightTaylorPoly_zero_le_of_hasSum_even_nonpos hβ.1
    (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
    (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) j hk

/-- Even-degree monotonicity of `secondTaylorPolyArea a b q β (2 * m) k` on the full symmetric
interval `[-β, β]` for `0 ≤ a * b * q` and `β ∈ (0, 1]`. -/
theorem monotone_secondTaylorPolyArea_two_mul {a b q β : ℝ} (habq : 0 ≤ a * b * q)
    (hβ : β ∈ Ioc (0 : ℝ) 1) {k : ℝ} (hk : k ∈ Icc (-β) β) :
    Monotone (fun m ↦ secondTaylorPolyArea a b q β (2 * m) k) := by
  simpa only [← secondTaylorPolyArea_eq_secondRightTaylorPoly habq hβ] using
    DoubleSidedTaylor.monotone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonpos hβ.1
      (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
      (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) hk

/-- Even-degree lower bound `secondTaylorPolyArea a b q β (2 * m) k ≤ eggArea a b q k` on `[-β, β]`
for `0 ≤ a * b * q` and `β ∈ (0, 1]`. -/
theorem secondTaylorPolyArea_two_mul_le_eggArea {a b q β : ℝ} (habq : 0 ≤ a * b * q)
    (hβ : β ∈ Ioc (0 : ℝ) 1) (m : ℕ) {k : ℝ} (hk : k ∈ Icc (-β) β) :
    secondTaylorPolyArea a b q β (2 * m) k ≤ eggArea a b q k := by
  rw [secondTaylorPolyArea_eq_secondRightTaylorPoly habq hβ]
  exact DoubleSidedTaylor.secondRightTaylorPoly_zero_two_mul_le_of_hasSum_even_nonpos hβ.1
    (hasSum_eggAreaSeriesCoeff_Icc a b q hβ)
    (fun _ hi ↦ eggAreaSeriesCoeff_nonpos_of_one_le habq hi) m hk

/-! ### 4. Explicit Taylor polynomials for `eggArea` up to degree `10` (Table 4) -/

private lemma cbh_three_area : Real.centralBinomHalf 3 = 5 / 16 := by
  rw [Real.centralBinomHalf_succ 2, Real.centralBinomHalf_two]; norm_num

private lemma cbh_four_area : Real.centralBinomHalf 4 = 35 / 128 := by
  rw [Real.centralBinomHalf_succ 3, cbh_three_area]; norm_num

private lemma cbh_five_area : Real.centralBinomHalf 5 = 63 / 256 := by
  rw [Real.centralBinomHalf_succ 4, cbh_four_area]; norm_num

private lemma taylorPolyArea_step {n m : ℕ} (hn : n = 2 * (m + 1)) (a b q k : ℝ) :
    taylorPolyArea a b q n k =
      taylorPolyArea a b q (2 * m) k -
        a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
          Real.centralBinomHalf (m + 1) ^ 2 * k ^ n := by
  subst hn
  rw [taylorPolyArea_def, taylorPolyArea_def, show 2 * (m + 1) / 2 = m + 1 by omega,
    show 2 * m / 2 = m by omega, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add,
    sub_add_eq_sub_sub, oddDoubleFactorial_div_evenDoubleFactorial]
  push_cast
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring,
    show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  ring

private lemma secondArea_one_step {a b q k p r : ℝ} (m : ℕ)
    (hp : taylorPolyArea a b q m 1 = p)
    (hr : k ^ (m + 1) / 1 ^ (m + 1) * (8 / 3 * a * b * q - p) = r) :
    secondTaylorPolyArea a b q 1 (m + 1) k = taylorPolyArea a b q m k + r := by
  rw [secondTaylorPolyArea_succ, eggArea_one, hp, hr]

/-- Explicit degree-`0` first Taylor polynomial of `eggArea` at `0`. -/
@[simp, grind =]
theorem taylorPolyArea_zero (a b q k : ℝ) : taylorPolyArea a b q 0 k = a * b * q * π := by
  simp [taylorPolyArea_def]

/-- Explicit degree-`1` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_one (a b q k : ℝ) : taylorPolyArea a b q 1 k = a * b * q * π :=
  (taylorPolyArea_two_mul_eq_succ a b q 0 k).symm.trans (taylorPolyArea_zero a b q k)

/-- Explicit degree-`2` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_two (a b q k : ℝ) :
    taylorPolyArea a b q 2 k = a * b * q * π * (1 - 1 / 8 * k ^ 2) := by
  rw [taylorPolyArea_step (m := 0) rfl, Nat.mul_zero, taylorPolyArea_zero,
    Real.centralBinomHalf_one]
  field_simp; ring

/-- Explicit degree-`3` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_three (a b q k : ℝ) :
    taylorPolyArea a b q 3 k = a * b * q * π * (1 - 1 / 8 * k ^ 2) :=
  (taylorPolyArea_two_mul_eq_succ a b q 1 k).symm.trans (taylorPolyArea_two a b q k)

/-- Explicit degree-`4` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_four (a b q k : ℝ) :
    taylorPolyArea a b q 4 k = a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4) := by
  rw [taylorPolyArea_step (m := 1) rfl, taylorPolyArea_two, Real.centralBinomHalf_two]
  field_simp; ring

/-- Explicit degree-`5` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_five (a b q k : ℝ) :
    taylorPolyArea a b q 5 k = a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4) :=
  (taylorPolyArea_two_mul_eq_succ a b q 2 k).symm.trans (taylorPolyArea_four a b q k)

/-- Explicit degree-`6` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_six (a b q k : ℝ) :
    taylorPolyArea a b q 6 k =
      a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6) := by
  rw [taylorPolyArea_step (m := 2) rfl, taylorPolyArea_four, cbh_three_area]
  field_simp; ring

/-- Explicit degree-`7` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_seven (a b q k : ℝ) :
    taylorPolyArea a b q 7 k =
      a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6) :=
  (taylorPolyArea_two_mul_eq_succ a b q 3 k).symm.trans (taylorPolyArea_six a b q k)

/-- Explicit degree-`8` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_eight (a b q k : ℝ) :
    taylorPolyArea a b q 8 k =
      a * b * q * π *
        (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6 - 35 / 16384 * k ^ 8) := by
  rw [taylorPolyArea_step (m := 3) rfl, taylorPolyArea_six, cbh_four_area]
  field_simp; ring

/-- Explicit degree-`9` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_nine (a b q k : ℝ) :
    taylorPolyArea a b q 9 k =
      a * b * q * π *
        (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6 - 35 / 16384 * k ^ 8) :=
  (taylorPolyArea_two_mul_eq_succ a b q 4 k).symm.trans (taylorPolyArea_eight a b q k)

/-- Explicit degree-`10` first Taylor polynomial of `eggArea` at `0`. -/
theorem taylorPolyArea_ten (a b q k : ℝ) :
    taylorPolyArea a b q 10 k =
      a * b * q * π * (1 - 1 / 8 * k ^ 2 - 1 / 64 * k ^ 4 - 5 / 1024 * k ^ 6 -
        35 / 16384 * k ^ 8 - 147 / 131072 * k ^ 10) := by
  rw [taylorPolyArea_step (m := 4) rfl, taylorPolyArea_eight, cbh_five_area]
  field_simp; ring

/-- Explicit degree-`0` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_zero (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 0 k = 8 / 3 * a * b * q :=
  (secondTaylorPolyArea_zero a b q 1 k).trans (eggArea_one a b q)

/-- Explicit degree-`1` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_one (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 1 k =
      taylorPolyArea a b q 0 k + a * b * q * (8 / 3 - π) * k :=
  secondArea_one_step 0 (taylorPolyArea_zero a b q 1) (by ring)

/-- Explicit degree-`2` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_two (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 2 k =
      taylorPolyArea a b q 1 k + a * b * q * (8 / 3 - π) * k ^ 2 :=
  secondArea_one_step 1 (taylorPolyArea_one a b q 1) (by ring)

/-- Explicit degree-`3` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_three (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 3 k =
      taylorPolyArea a b q 2 k + a * b * q * (8 / 3 - 7 / 8 * π) * k ^ 3 :=
  secondArea_one_step 2 (taylorPolyArea_two a b q 1) (by ring)

/-- Explicit degree-`4` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_four (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 4 k =
      taylorPolyArea a b q 3 k + a * b * q * (8 / 3 - 7 / 8 * π) * k ^ 4 :=
  secondArea_one_step 3 (taylorPolyArea_three a b q 1) (by ring)

/-- Explicit degree-`5` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_five (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 5 k =
      taylorPolyArea a b q 4 k + a * b * q * (8 / 3 - 55 / 64 * π) * k ^ 5 :=
  secondArea_one_step 4 (taylorPolyArea_four a b q 1) (by ring)

/-- Explicit degree-`6` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_six (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 6 k =
      taylorPolyArea a b q 5 k + a * b * q * (8 / 3 - 55 / 64 * π) * k ^ 6 :=
  secondArea_one_step 5 (taylorPolyArea_five a b q 1) (by ring)

/-- Explicit degree-`7` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_seven (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 7 k =
      taylorPolyArea a b q 6 k + a * b * q * (8 / 3 - 875 / 1024 * π) * k ^ 7 :=
  secondArea_one_step 6 (taylorPolyArea_six a b q 1) (by ring)

/-- Explicit degree-`8` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_eight (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 8 k =
      taylorPolyArea a b q 7 k + a * b * q * (8 / 3 - 875 / 1024 * π) * k ^ 8 :=
  secondArea_one_step 7 (taylorPolyArea_seven a b q 1) (by ring)

/-- Explicit degree-`9` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_nine (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 9 k =
      taylorPolyArea a b q 8 k + a * b * q * (8 / 3 - 13965 / 16384 * π) * k ^ 9 :=
  secondArea_one_step 8 (taylorPolyArea_eight a b q 1) (by ring)

/-- Explicit degree-`10` second Taylor polynomial of `eggArea` at `0` for `β = 1`. -/
theorem secondTaylorPolyArea_one_ten (a b q k : ℝ) :
    secondTaylorPolyArea a b q 1 10 k =
      taylorPolyArea a b q 9 k + a * b * q * (8 / 3 - 13965 / 16384 * π) * k ^ 10 :=
  secondArea_one_step 9 (taylorPolyArea_nine a b q 1) (by ring)

end

end Papers.arxiv_2403_04944.HugelschafferCurve
