module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalMonodromy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Slit-Product Sheet Permutation and Local Monodromy at Infinity

This module defines the cumulative slit-crossing sheet permutation `slitProd` and the local
monodromy permutation `inftyMonodromy` around `∞` for a conjugation-equivariant finite holomorphic
cover `Φ : RealHolomorphicCover`, and proves `inftyMonodromy_spec` (`arXiv:2409.01651v1`,
Section 3), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_01651.RealHolomorphicCover.slitProd`: cumulative product
  `slitGluePerm 0 * ... * slitGluePerm (numSlits - 1)` across all upper slits.
* `Papers.arxiv_2409_01651.RealHolomorphicCover.inftyMonodromy`: local monodromy permutation on
  `Φ.Sheet` counterclockwise around `∞`.
* `Papers.arxiv_2409_01651.RealHolomorphicCover.inftyMonodromy_spec`: bijection between cycles of
  `inftyMonodromy` and `Φ.map ⁻¹' {∞}` with radial convergence along `(-∞, y_0)` and `(y_{K-1}, ∞)`.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Polynomial Set Topology TauCeti
open TauCeti.RiemannSurface
open scoped Manifold

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Cumulative Slit Product and Local Monodromy at Infinity -/

/-- Product `slitGluePerm 0 * slitGluePerm 1 * ... * slitGluePerm (numSlits - 1)` across all upper
slits from left to right. -/
def slitProd : Perm Φ.Sheet :=
  (List.finRange Φ.numSlits).foldr (fun i acc ↦ Φ.slitGluePerm i * acc) 1

theorem slitProd_def :
    Φ.slitProd = (List.finRange Φ.numSlits).foldr (fun i acc ↦ Φ.slitGluePerm i * acc) 1 := by
  rfl

theorem inUpperSheet_slitProd (s : Φ.Sheet) :
    Φ.inUpperSheet (Φ.slitProd s) = Φ.inUpperSheet s := by
  rw [Φ.slitProd_def]
  generalize List.finRange Φ.numSlits = L
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, Perm.mul_apply, Φ.inUpperSheet_slitGluePerm, ih]

theorem inUpperSheet_slitProd_inv (s : Φ.Sheet) :
    Φ.inUpperSheet (Φ.slitProd⁻¹ s) = Φ.inUpperSheet s :=
  (Φ.inUpperSheet_slitProd (Φ.slitProd⁻¹ s)).symm.trans (by
    rw [Perm.inv_def, Equiv.apply_symm_apply])

/-- Local monodromy permutation on `Φ.Sheet` counterclockwise around `∞` (starting in
`realIntervalSet 0 = (-∞, y_0)`). -/
def inftyMonodromy : Perm Φ.Sheet :=
  Φ.realGluePerm 0 * Φ.slitProd *
    Φ.realGluePerm ⟨Φ.numRealVals, lt_add_one _⟩ * Φ.slitProd⁻¹

theorem inftyMonodromy_def :
    Φ.inftyMonodromy =
      Φ.realGluePerm 0 * Φ.slitProd *
        Φ.realGluePerm ⟨Φ.numRealVals, lt_add_one _⟩ * Φ.slitProd⁻¹ := by
  rfl

private def slitPrefixInv : ℕ → Perm Φ.Sheet
  | 0 => 1
  | k + 1 =>
    if hk : k < Φ.numSlits then (Φ.slitGluePerm ⟨k, hk⟩)⁻¹ * slitPrefixInv k
    else slitPrefixInv k

private theorem slitPrefixInv_zero : Φ.slitPrefixInv 0 = 1 := by rfl

private theorem slitPrefixInv_succ (k : ℕ) :
    Φ.slitPrefixInv (k + 1) =
      if hk : k < Φ.numSlits then (Φ.slitGluePerm ⟨k, hk⟩)⁻¹ * Φ.slitPrefixInv k
      else Φ.slitPrefixInv k := by rfl

private def slitSuf (k : ℕ) : Perm Φ.Sheet :=
  ((List.finRange Φ.numSlits).drop k).foldr (fun i acc ↦ Φ.slitGluePerm i * acc) 1

private theorem slitPrefixInv_numSlits : Φ.slitPrefixInv Φ.numSlits = Φ.slitProd⁻¹ := by
  have hinv : ∀ k ≤ Φ.numSlits, (Φ.slitPrefixInv k)⁻¹ * Φ.slitSuf k = Φ.slitProd := by
    intro k hk
    induction k with
    | zero => simp [slitPrefixInv_zero, slitSuf, slitProd_def]
    | succ k ih =>
      have hk_lt : k < Φ.numSlits := Nat.lt_of_succ_le hk
      have hdrop : (List.finRange Φ.numSlits).drop k =
          ⟨k, hk_lt⟩ :: (List.finRange Φ.numSlits).drop (k + 1) := by
        rw [← List.getElem_cons_drop (by simp [hk_lt]), List.getElem_finRange]
        rfl
      have hsuf : Φ.slitSuf k = Φ.slitGluePerm ⟨k, hk_lt⟩ * Φ.slitSuf (k + 1) := by
        dsimp only [slitSuf]; rw [hdrop, List.foldr_cons]
      have hpref : Φ.slitPrefixInv (k + 1) =
          (Φ.slitGluePerm ⟨k, hk_lt⟩)⁻¹ * Φ.slitPrefixInv k := by
        rw [slitPrefixInv_succ, dite_eq_left hk_lt]
      rw [hpref, mul_inv_rev, inv_inv, mul_assoc, ← hsuf]
      exact ih hk_lt.le
  have hN := hinv Φ.numSlits le_rfl
  have hsufN : Φ.slitSuf Φ.numSlits = 1 := by
    dsimp only [slitSuf]
    rw [List.drop_eq_nil_of_le (by simp), List.foldr_nil]
  rw [hsufN, mul_one] at hN
  exact inv_eq_iff_eq_inv.mp hN

/-! ### 2. Modular Bounds and Circle Lifting Helpers for `∞` -/

private theorem exists_cover_bound :
    ∃ B : ℝ, 1 ≤ B ∧ |Φ.baseRe| < B ∧ Φ.baseIm < B ∧
      (∀ k : Fin Φ.numRealVals, |(Φ.realVal k).1| < B) ∧
      (∀ i : Fin Φ.numSlits,
        (Φ.upperVal i).im < B ∧ |Φ.raySlope (Φ.upperVal i)| + Φ.slitSlopeGap i < B) := by
  let sR := ∑ k : Fin Φ.numRealVals, |(Φ.realVal k).1|
  let sS := ∑ i : Fin Φ.numSlits,
    ((Φ.upperVal i).im + |Φ.raySlope (Φ.upperVal i)| + Φ.slitSlopeGap i)
  have hsR : 0 ≤ sR := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsS : 0 ≤ sS := Finset.sum_nonneg fun i _ ↦ by
    linarith [Φ.baseIm_pos, Φ.baseIm_lt_of_mem (Φ.upperVal_mem i),
      abs_nonneg (Φ.raySlope (Φ.upperVal i)), Φ.slitSlopeGap_pos i]
  refine ⟨1 + |Φ.baseRe| + Φ.baseIm + sR + sS, by linarith [abs_nonneg Φ.baseRe, Φ.baseIm_pos],
    by linarith [Φ.baseIm_pos], by linarith [abs_nonneg Φ.baseRe], fun k ↦ ?_, fun i ↦ ?_⟩
  · have hk : |(Φ.realVal k).1| ≤ sR :=
      Finset.single_le_sum (f := fun j : Fin Φ.numRealVals ↦ |(Φ.realVal j).1|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith [abs_nonneg Φ.baseRe, Φ.baseIm_pos]
  · have hi : (Φ.upperVal i).im + |Φ.raySlope (Φ.upperVal i)| + Φ.slitSlopeGap i ≤ sS :=
      Finset.single_le_sum (f := fun j : Fin Φ.numSlits ↦
          (Φ.upperVal j).im + |Φ.raySlope (Φ.upperVal j)| + Φ.slitSlopeGap j)
        (fun j _ ↦ by
          linarith [Φ.baseIm_pos, Φ.baseIm_lt_of_mem (Φ.upperVal_mem j),
            abs_nonneg (Φ.raySlope (Φ.upperVal j)), Φ.slitSlopeGap_pos j])
        (Finset.mem_univ i)
    have him_i : 0 < (Φ.upperVal i).im :=
      Φ.baseIm_pos.trans (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))
    exact ⟨by linarith [abs_nonneg Φ.baseRe, Φ.baseIm_pos,
        abs_nonneg (Φ.raySlope (Φ.upperVal i)), Φ.slitSlopeGap_pos i],
      by linarith [abs_nonneg Φ.baseRe, Φ.baseIm_pos]⟩

private def zInf (R t : ℝ) : ℂ := -(R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)

private theorem continuous_zInf (R : ℝ) : Continuous (zInf R) :=
  continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_neg).mul
      continuous_const))

private theorem zInf_re (R t : ℝ) : (zInf R t).re = -R * Real.cos t := by
  dsimp only [zInf]
  rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

private theorem zInf_im (R t : ℝ) : (zInf R t).im = R * Real.sin t := by
  dsimp only [zInf]
  rw [neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

private theorem zInf_zero (R : ℝ) : zInf R 0 = ((-R : ℝ) : ℂ) := by
  simp [zInf]

private theorem zInf_pi (R : ℝ) : zInf R Real.pi = ((R : ℝ) : ℂ) := by
  dsimp only [zInf]
  rw [Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem conj_zInf (R t : ℝ) :
    starRingEnd ℂ (zInf R (2 * Real.pi - t)) = zInf R t := by
  dsimp only [zInf]
  rw [map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]
  congr 1; rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨1, ?_⟩; push_cast; ring

private theorem targetCircle_infty_pi (Φ : RealHolomorphicCover)
    (F : Φ.PowerChartFamily ∞ invChart) {R ρ : ℝ} (hρ0 : 0 < ρ) (hR_inv : ρ⁻¹ = R) (t : ℝ) :
    Φ.targetCircle F ρ Real.pi t = (zInf R t : OnePoint ℂ) := by
  rw [Φ.targetCircle_def, invChart_infty, zero_add]
  have hne : (ρ : ℂ) * Complex.exp ((((Real.pi + t) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
  rw [invChart_symm_of_ne_zero hne]; congr 1
  rw [mul_inv, ← Complex.ofReal_inv, hR_inv, ← Complex.exp_neg, Complex.ofReal_add, add_mul,
    neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  dsimp only [zInf]; push_cast; ring_nf

private theorem mem_realIntervalSet_zero_of_lt {B x : ℝ}
    (hB_real : ∀ k : Fin Φ.numRealVals, |(Φ.realVal k).1| < B) (hx : x < -B) :
    x ∈ Φ.realIntervalSet 0 := by
  rw [Φ.realIntervalSet_def]
  have h0 : (0 : Fin (Φ.numRealVals + 1)).1 = 0 := rfl
  rw [dite_eq_left h0, Set.mem_Iio]
  linarith [(abs_lt.mp (hB_real ⟨0, by have := Φ.two_le_numRealVals; omega⟩)).1]

private theorem mem_realIntervalSet_last_of_gt {B x : ℝ}
    (hB_real : ∀ k : Fin Φ.numRealVals, |(Φ.realVal k).1| < B) (hx : B < x) :
    x ∈ Φ.realIntervalSet ⟨Φ.numRealVals, lt_add_one _⟩ := by
  rw [Φ.realIntervalSet_def]
  have hne0 : Φ.numRealVals ≠ 0 := by have := Φ.two_le_numRealVals; omega
  rw [dite_eq_right hne0, dite_eq_right (lt_irrefl Φ.numRealVals), Set.mem_Ioi]
  linarith [(abs_lt.mp (hB_real ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩)).2]

private theorem zInf_strictMonoOn_raySlope {B R δ₂ : ℝ}
    (hB1 : 1 ≤ B) (hB_re : |Φ.baseRe| < B) (hB_im : Φ.baseIm < B)
    (hR_pos : 0 < R) (hR_gt : 16 * (B + 1) ^ 2 < R)
    (hδ₂_pos : 0 < δ₂) (hδ₂_lt_half : δ₂ < 1 / 2) (hRδ₂ : R * δ₂ = 2 * (B + 1)) :
    (∀ t ∈ Set.Icc δ₂ (Real.pi - δ₂), B + 1 < (zInf R t).im) ∧
      StrictMonoOn (fun t : ℝ ↦ Φ.raySlope (zInf R t)) (Set.Icc δ₂ (Real.pi - δ₂)) ∧
      Φ.raySlope (zInf R δ₂) < -B ∧
      B < Φ.raySlope (zInf R (Real.pi - δ₂)) := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ δ₂) : 1 / 2 ≤ Real.cos t := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hsin_δ₂ : B + 1 < R * Real.sin δ₂ := by
    have hs := Real.sin_gt_sub_cube hδ₂_pos
    have hδ₂_sq : δ₂ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg δ₂, hδ₂_pos, hδ₂_lt_half]
    have hcube : δ₂ ^ 3 ≤ δ₂ / 4 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left (show δ₂ / 2 < Real.sin δ₂ by linarith) hR_pos
    linarith
  have him_mid {t : ℝ} (ht : t ∈ Set.Icc δ₂ (Real.pi - δ₂)) : B + 1 < (zInf R t).im := by
    rw [zInf_im]
    by_cases hle : t ≤ Real.pi / 2
    · have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (x := δ₂) (y := t)
        (by linarith [hδ₂_pos, hpi_gt]) hle ht.1
      nlinarith
    · have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (x := δ₂) (y := Real.pi - t)
        (by linarith [hδ₂_pos, hpi_gt]) (by linarith) (by linarith [ht.2])
      rw [← Real.sin_pi_sub t]
      nlinarith
  let g_sl (t : ℝ) : ℝ := Φ.raySlope (zInf R t)
  have hg_eq (t : ℝ) : g_sl t = (-R * Real.cos t - Φ.baseRe) / (R * Real.sin t - Φ.baseIm) := by
    dsimp only [g_sl]; rw [Φ.raySlope_def, zInf_re, zInf_im]
  have hden_mid {t : ℝ} (ht : t ∈ Set.Icc δ₂ (Real.pi - δ₂)) :
      1 < R * Real.sin t - Φ.baseIm := by
    have := him_mid ht; rw [zInf_im] at this; linarith
  have hg_cont : ContinuousOn g_sl (Set.Icc δ₂ (Real.pi - δ₂)) := by
    rw [show g_sl = fun t ↦ (-R * Real.cos t - Φ.baseRe) / (R * Real.sin t - Φ.baseIm) from
      funext hg_eq]
    exact (((Real.continuous_cos.const_mul (-R)).sub continuous_const).continuousOn).div
      (((Real.continuous_sin.const_mul R).sub continuous_const).continuousOn)
      fun t ht ↦ (zero_lt_one.trans (hden_mid ht)).ne'
  have hg_mono : StrictMonoOn g_sl (Set.Icc δ₂ (Real.pi - δ₂)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc δ₂ (Real.pi - δ₂) := interior_subset ht
    have hden_ne : R * Real.sin t - Φ.baseIm ≠ 0 := (zero_lt_one.trans (hden_mid ht_mem)).ne'
    have hd_num : HasDerivAt (fun x ↦ -R * Real.cos x - Φ.baseRe) (R * Real.sin t) t := by
      simpa using ((Real.hasDerivAt_cos t).const_mul (-R)).sub_const Φ.baseRe
    have hd_den : HasDerivAt (fun x ↦ R * Real.sin x - Φ.baseIm) (R * Real.cos t) t := by
      simpa using ((Real.hasDerivAt_sin t).const_mul R).sub_const Φ.baseIm
    have hd_div : HasDerivAt g_sl
        ((R * Real.sin t * (R * Real.sin t - Φ.baseIm) -
          (-R * Real.cos t - Φ.baseRe) * (R * Real.cos t)) /
          (R * Real.sin t - Φ.baseIm) ^ 2) t :=
      (hd_num.div hd_den hden_ne).congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)
    rw [hd_div.deriv]
    refine div_pos ?_ (sq_pos_of_ne_zero hden_ne)
    have hsq := Real.sin_sq_add_cos_sq t
    have hid : R * Real.sin t * (R * Real.sin t - Φ.baseIm) -
        (-R * Real.cos t - Φ.baseRe) * (R * Real.cos t) =
        R * (R * (Real.sin t ^ 2 + Real.cos t ^ 2) - Φ.baseIm * Real.sin t +
          Φ.baseRe * Real.cos t) := by ring
    rw [hid, hsq, mul_one]
    have hs_bd : |Φ.baseIm * Real.sin t| ≤ Φ.baseIm := by
      rw [abs_mul, abs_of_pos Φ.baseIm_pos]
      exact mul_le_of_le_one_right Φ.baseIm_pos.le (Real.abs_sin_le_one t)
    have hc_bd : |Φ.baseRe * Real.cos t| ≤ |Φ.baseRe| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
    exact mul_pos hR_pos (by nlinarith [(abs_le.mp hs_bd).2, (abs_le.mp hc_bd).1])
  have hg_left : g_sl δ₂ < -B := by
    have him_le : R * Real.sin δ₂ ≤ 2 * (B + 1) := by
      linarith [mul_le_mul_of_nonneg_left (Real.sin_le hδ₂_pos.le) hR_pos.le]
    have hc := hcos_ge hδ₂_pos.le le_rfl
    have hden_pos : 0 < R * Real.sin δ₂ - Φ.baseIm :=
      zero_lt_one.trans (hden_mid ⟨le_rfl, by linarith⟩)
    rw [hg_eq, div_lt_iff₀ hden_pos]
    nlinarith [(abs_lt.mp hB_re).1, Φ.baseIm_pos]
  have hg_right : B < g_sl (Real.pi - δ₂) := by
    have him_le : R * Real.sin (Real.pi - δ₂) ≤ 2 * (B + 1) := by
      rw [Real.sin_pi_sub]
      linarith [mul_le_mul_of_nonneg_left (Real.sin_le hδ₂_pos.le) hR_pos.le]
    have hc := hcos_ge hδ₂_pos.le le_rfl
    have hden_pos : 0 < R * Real.sin (Real.pi - δ₂) - Φ.baseIm :=
      zero_lt_one.trans (hden_mid ⟨by linarith, le_rfl⟩)
    have hcos_pi : -R * Real.cos (Real.pi - δ₂) = R * Real.cos δ₂ := by
      rw [Real.cos_pi_sub]; ring
    rw [hg_eq, hcos_pi, lt_div_iff₀ hden_pos]
    nlinarith [(abs_lt.mp hB_re).2, Φ.baseIm_pos]
  exact ⟨fun _ ht ↦ him_mid ht, hg_mono, hg_left, hg_right⟩

private theorem zInf_shoulder_left {B R δ₁ δ₂ t : ℝ} (hB1 : 1 ≤ B)
    (hB_re : |Φ.baseRe| < B) (hB_slit : ∀ i : Fin Φ.numSlits,
      (Φ.upperVal i).im < B ∧ |Φ.raySlope (Φ.upperVal i)| + Φ.slitSlopeGap i < B)
    (hR_pos : 0 < R) (hR_gt : 16 * (B + 1) ^ 2 < R)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt_δ₂ : δ₁ < δ₂) (hδ₂_lt_half : δ₂ < 1 / 2)
    (hRδ₂ : R * δ₂ = 2 * (B + 1)) (ht : t ∈ Set.Icc δ₁ δ₂) :
    zInf R t ∈ Φ.slitUpperSet := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (hδ₁_pos.trans_le ht.1)
      (by linarith [ht.2, hδ₂_lt_half, hpi_gt])
  have hc : 1 / 2 ≤ Real.cos t := by
    have ht0 : 0 ≤ t := hδ₁_pos.le.trans ht.1
    have ht1 : t ≤ 1 / 2 := ht.2.trans hδ₂_lt_half.le
    have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg t]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have him_le : (zInf R t).im ≤ 2 * (B + 1) := by
    rw [zInf_im]
    linarith [mul_le_mul_of_nonneg_left
      ((Real.sin_le (hδ₁_pos.le.trans ht.1)).trans ht.2) hR_pos.le]
  refine ⟨show 0 < (zInf R t).im by rw [zInf_im]; exact mul_pos hR_pos hsin, fun hm ↦ ?_⟩
  rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
  obtain ⟨him_gt, _⟩ := Φ.raySlope_of_mem_slitRay hi
  have hden_pos : 0 < (zInf R t).im - Φ.baseIm := sub_pos.mpr him_gt
  have hnum_lt : (zInf R t).re - Φ.baseRe < -B * ((zInf R t).im - Φ.baseIm) := by
    rw [zInf_re]; nlinarith [(abs_lt.mp hB_re).1, Φ.baseIm_pos]
  have hsl_lt : Φ.raySlope (zInf R t) < -B := by
    rw [Φ.raySlope_def, div_lt_iff₀ hden_pos]; linarith
  have hbi : -B < Φ.raySlope (Φ.upperVal i) := by
    linarith [neg_abs_le (Φ.raySlope (Φ.upperVal i)), (hB_slit i).2, Φ.slitSlopeGap_pos i]
  linarith [(Φ.raySlope_of_mem_slitRay hi).2]

private theorem zInf_shoulder_right {B R δ₁ δ₂ t : ℝ} (hB1 : 1 ≤ B)
    (hB_re : |Φ.baseRe| < B) (hB_slit : ∀ i : Fin Φ.numSlits,
      (Φ.upperVal i).im < B ∧ |Φ.raySlope (Φ.upperVal i)| + Φ.slitSlopeGap i < B)
    (hR_pos : 0 < R) (hR_gt : 16 * (B + 1) ^ 2 < R)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt_δ₂ : δ₁ < δ₂) (hδ₂_lt_half : δ₂ < 1 / 2)
    (hRδ₂ : R * δ₂ = 2 * (B + 1)) (ht : t ∈ Set.Icc (Real.pi - δ₂) (Real.pi - δ₁)) :
    zInf R t ∈ Φ.slitUpperSet := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs_mem : Real.pi - t ∈ Set.Icc δ₁ δ₂ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hδ₂_lt_half, hpi_gt])
      (by linarith [ht.2, hδ₁_pos])
  have hc : 1 / 2 ≤ Real.cos (Real.pi - t) := by
    have hs0 : 0 ≤ Real.pi - t := hδ₁_pos.le.trans hs_mem.1
    have hs1 : Real.pi - t ≤ 1 / 2 := hs_mem.2.trans hδ₂_lt_half.le
    have hsq : (Real.pi - t) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (Real.pi - t)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi - t)]
  have him_le : (zInf R t).im ≤ 2 * (B + 1) := by
    rw [zInf_im, ← Real.sin_pi_sub]
    linarith [mul_le_mul_of_nonneg_left
      ((Real.sin_le (hδ₁_pos.le.trans hs_mem.1)).trans hs_mem.2) hR_pos.le]
  refine ⟨show 0 < (zInf R t).im by rw [zInf_im]; exact mul_pos hR_pos hsin, fun hm ↦ ?_⟩
  rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
  obtain ⟨him_gt, _⟩ := Φ.raySlope_of_mem_slitRay hi
  have hden_pos : 0 < (zInf R t).im - Φ.baseIm := sub_pos.mpr him_gt
  have hre_eq : (zInf R t).re = R * Real.cos (Real.pi - t) := by
    rw [zInf_re, Real.cos_pi_sub]; ring
  have hnum_gt : B * ((zInf R t).im - Φ.baseIm) < (zInf R t).re - Φ.baseRe := by
    rw [hre_eq]; nlinarith [(abs_lt.mp hB_re).2, Φ.baseIm_pos]
  have hsl_gt : B < Φ.raySlope (zInf R t) := by
    rw [Φ.raySlope_def, lt_div_iff₀ hden_pos]; linarith
  have hbi : Φ.raySlope (Φ.upperVal i) < B := by
    linarith [le_abs_self (Φ.raySlope (Φ.upperVal i)), (hB_slit i).2, Φ.slitSlopeGap_pos i]
  linarith [(Φ.raySlope_of_mem_slitRay hi).2]

/-! ### 3. Local Monodromy Specification at Infinity -/

theorem inftyMonodromy_spec :
    let jK : Fin (Φ.numRealVals + 1) := ⟨Φ.numRealVals, lt_add_one _⟩
    ∃ orig : Φ.Sheet → {p : OnePoint ℂ // Φ.map p = ∞},
      orbitCount Φ.inftyMonodromy = (Φ.map ⁻¹' {∞}).ncard ∧
      Function.Surjective orig ∧
      (∀ s₁ s₂ : Φ.Sheet, Φ.inftyMonodromy.SameCycle s₁ s₂ ↔ orig s₁ = orig s₂) ∧
      (∀ s : Φ.Sheet,
        Function.minimalPeriod Φ.inftyMonodromy s = localMultiplicity Φ.map (orig s).1) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : -r⁻¹ ∈ Φ.realIntervalSet 0,
          g r = Φ.liftRealStrip 0 s ⟨((-r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig s).1)) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : r⁻¹ ∈ Φ.realIntervalSet jK,
          g r = Φ.liftRealStrip jK s ⟨((r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig (Φ.slitProd s)).1)) := by
  intro jK
  obtain ⟨F⟩ := Φ.nonempty_powerChartFamily ∞
    (IsManifold.subset_maximalAtlas (Or.inr rfl)) (by simp)
  obtain ⟨B, hB1, hB_re, hB_im, hB_real, hB_slit⟩ := Φ.exists_cover_bound
  obtain ⟨R, ρ, hR_pos, hρ0, hρ, hR_inv, hR_gt⟩ :
      ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < F.δ ∧ ρ⁻¹ = R ∧ 16 * (B + 1) ^ 2 < R := by
    let R₀ : ℝ := 16 * (B + 1) ^ 2 + 2 / F.δ
    have hR₀ : 0 < R₀ := by have := F.hδ; dsimp only [R₀]; positivity
    refine ⟨R₀, R₀⁻¹, hR₀, inv_pos.mpr hR₀, ?_, inv_inv R₀,
      by dsimp only [R₀]; linarith [div_pos zero_lt_two F.hδ]⟩
    rw [inv_lt_comm₀ hR₀ F.hδ]
    have h1 : 0 < 16 * (B + 1) ^ 2 := by positivity
    have h2 : F.δ⁻¹ < 2 / F.δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr F.hδ]
    dsimp only [R₀]; linarith
  have hmem0 {x : ℝ} (hx : x < -B) : x ∈ Φ.realIntervalSet 0 :=
    Φ.mem_realIntervalSet_zero_of_lt hB_real hx
  have hmemK {x : ℝ} (hx : B < x) : x ∈ Φ.realIntervalSet jK :=
    Φ.mem_realIntervalSet_last_of_gt hB_real hx
  let z_inf := zInf R
  have hz_cont : Continuous z_inf := continuous_zInf R
  have htc (t : ℝ) : Φ.targetCircle F ρ Real.pi t = (z_inf t : OnePoint ℂ) :=
    Φ.targetCircle_infty_pi F hρ0 hR_inv t
  obtain ⟨δ₁, δ₂, hδ₁_pos, hδ₁_lt_δ₂, hδ₂_lt_half, hRδ₁, hRδ₂⟩ :
      ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧ δ₂ < 1 / 2 ∧
        R * δ₁ = Φ.baseIm / 2 ∧ R * δ₂ = 2 * (B + 1) := by
    refine ⟨Φ.baseIm / (2 * R), 2 * (B + 1) / R, div_pos Φ.baseIm_pos (by positivity), ?_, ?_,
      by field_simp [hR_pos.ne'], by field_simp [hR_pos.ne']⟩
    · rw [div_lt_div_iff₀ (by positivity) hR_pos]; nlinarith [Φ.baseIm_pos]
    · rw [div_lt_iff₀ hR_pos]; nlinarith
  have hδ₂_pos : 0 < δ₂ := hδ₁_pos.trans hδ₁_lt_δ₂
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ δ₂) : 1 / 2 ≤ Real.cos t := by
    have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg t, hδ₂_lt_half]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  obtain ⟨hz_im_mid, hg_mono, hg_left, hg_right⟩ :=
    Φ.zInf_strictMonoOn_raySlope hB1 hB_re hB_im hR_pos hR_gt hδ₂_pos hδ₂_lt_half hRδ₂
  let g_sl (t : ℝ) : ℝ := Φ.raySlope (z_inf t)
  have hg_cont : ContinuousOn g_sl (Set.Icc δ₂ (Real.pi - δ₂)) := by
    have hEq : g_sl = fun t ↦ (-R * Real.cos t - Φ.baseRe) / (R * Real.sin t - Φ.baseIm) :=
      funext fun t ↦ by dsimp only [g_sl]; rw [Φ.raySlope_def, zInf_re, zInf_im]
    rw [hEq]
    refine (((Real.continuous_cos.const_mul (-R)).sub continuous_const).continuousOn).div
      (((Real.continuous_sin.const_mul R).sub continuous_const).continuousOn) fun t ht ↦ ?_
    have := hz_im_mid t ht; rw [zInf_im] at this; linarith
  have hz_strip0 {t : ℝ} (ht : t ∈ Set.Icc 0 δ₁) : z_inf t ∈ Φ.realStrip 0 := by
    have hc := hcos_ge ht.1 (ht.2.trans hδ₁_lt_δ₂.le)
    have him0 : 0 ≤ (z_inf t).im := by
      dsimp only [z_inf]; rw [zInf_im]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp
      · exact mul_nonneg hR_pos.le
          (Real.sin_pos_of_pos_of_lt_pi hpos
            (by linarith [ht.2, hδ₁_lt_δ₂, hδ₂_lt_half, hpi_gt])).le
    have him_le : (z_inf t).im ≤ Φ.baseIm / 2 := by
      dsimp only [z_inf]; rw [zInf_im]
      linarith [mul_le_mul_of_nonneg_left ((Real.sin_le ht.1).trans ht.2) hR_pos.le]
    exact ⟨hmem0 (by dsimp only [z_inf]; rw [zInf_re]; nlinarith),
      abs_lt.mpr ⟨by linarith [Φ.baseIm_pos], by linarith [Φ.baseIm_pos]⟩⟩
  have hz_stripK {t : ℝ} (ht : t ∈ Set.Icc (Real.pi - δ₁) Real.pi) :
      z_inf t ∈ Φ.realStrip jK := by
    have hs_mem : Real.pi - t ∈ Set.Icc 0 δ₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hc := hcos_ge hs_mem.1 (hs_mem.2.trans hδ₁_lt_δ₂.le)
    have hre_eq : (z_inf t).re = R * Real.cos (Real.pi - t) := by
      dsimp only [z_inf]; rw [zInf_re, Real.cos_pi_sub]; ring
    have him_eq : (z_inf t).im = R * Real.sin (Real.pi - t) := by
      dsimp only [z_inf]; rw [zInf_im, Real.sin_pi_sub]
    have him0 : 0 ≤ (z_inf t).im := by
      rw [him_eq]; rcases eq_or_lt_of_le hs_mem.1 with heq | hpos
      · rw [← heq]; simp
      · exact mul_nonneg hR_pos.le (Real.sin_pos_of_pos_of_lt_pi hpos
          (by linarith [hs_mem.2, hδ₁_lt_δ₂, hδ₂_lt_half, hpi_gt])).le
    have him_le : (z_inf t).im ≤ Φ.baseIm / 2 := by
      rw [him_eq]
      linarith [mul_le_mul_of_nonneg_left ((Real.sin_le hs_mem.1).trans hs_mem.2) hR_pos.le]
    exact ⟨hmemK (by rw [hre_eq]; nlinarith),
      abs_lt.mpr ⟨by linarith [Φ.baseIm_pos], by linarith [Φ.baseIm_pos]⟩⟩
  have hz_shoulderL {t : ℝ} (ht : t ∈ Set.Icc δ₁ δ₂) : z_inf t ∈ Φ.slitUpperSet :=
    Φ.zInf_shoulder_left hB1 hB_re hB_slit hR_pos hR_gt hδ₁_pos hδ₁_lt_δ₂ hδ₂_lt_half hRδ₂ ht
  have hz_shoulderR {t : ℝ} (ht : t ∈ Set.Icc (Real.pi - δ₂) (Real.pi - δ₁)) :
      z_inf t ∈ Φ.slitUpperSet :=
    Φ.zInf_shoulder_right hB1 hB_re hB_slit hR_pos hR_gt hδ₁_pos hδ₁_lt_δ₂ hδ₂_lt_half hRδ₂ ht
  have hmid_notMem {t : ℝ} (ht : t ∈ Set.Icc δ₂ (Real.pi - δ₂)) :
      (z_inf t : OnePoint ℂ) ∉ Φ.map.branchValues := by
    intro hbv
    have hall := Φ.branchValues_subset_allCritSet hbv
    have him_t : B + 1 < (z_inf t).im := hz_im_mid t ht
    rcases hall with ((hinf | ⟨y, _, hy⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩
    · exact OnePoint.coe_ne_infty _ hinf
    · have := congrArg Complex.im (OnePoint.coe_injective hy); simp at this; linarith
    · have hb_val : b = z_inf t := OnePoint.coe_injective hb_eq
      have hbu : b ∈ Finset.univ.image Φ.upperVal := by rwa [Φ.image_upperVal_eq]
      rcases Finset.mem_image.mp hbu with ⟨i, _, hi⟩
      linarith [hb_val ▸ hi ▸ (hB_slit i).1]
    · have := congrArg Complex.im (OnePoint.coe_injective hb_eq); simp at this
      linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1]
  have hReg_up (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) :
      Φ.targetCircle F ρ Real.pi t ∉ Φ.map.branchValues := by
    rw [htc]
    by_cases h1 : t ≤ δ₁
    · exact Φ.realStrip_notMem_branchValues (hz_strip0 ⟨ht.1, h1⟩)
    · by_cases h2 : t ≤ δ₂
      · exact Φ.slitUpperSet_notMem_branchValues (hz_shoulderL ⟨(not_le.mp h1).le, h2⟩)
      · by_cases h3 : t ≤ Real.pi - δ₂
        · exact hmid_notMem ⟨(not_le.mp h2).le, h3⟩
        · by_cases h4 : t ≤ Real.pi - δ₁
          · exact Φ.slitUpperSet_notMem_branchValues (hz_shoulderR ⟨(not_le.mp h3).le, h4⟩)
          · exact Φ.realStrip_notMem_branchValues (hz_stripK ⟨(not_le.mp h4).le, ht.2⟩)
  have hz0_eq : z_inf 0 = ((-R : ℝ) : ℂ) := zInf_zero R
  have hzpi_eq : z_inf Real.pi = ((R : ℝ) : ℂ) := zInf_pi R
  have hz0_mem : z_inf 0 ∈ Φ.realStrip 0 := hz_strip0 ⟨le_rfl, hδ₁_pos.le⟩
  have hReg0 : Φ.targetCircle F ρ Real.pi 0 ∉ Φ.map.branchValues :=
    hReg_up 0 ⟨le_rfl, Real.pi_pos.le⟩
  let E₀ : Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ Real.pi 0} :=
    (Φ.realStripEquiv 0 ⟨z_inf 0, hz0_mem⟩).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [htc 0])
  let u_of (s : Φ.Sheet) : Φ.LoopIdx ∞ :=
    (Φ.loopStartEquiv F hρ0 hρ Real.pi hReg0).symm (E₀ s)
  have hu0 (s : Φ.Sheet) :
      Φ.liftCircle F ρ Real.pi (u_of s) 0 = Φ.liftRealStrip 0 s ⟨z_inf 0, hz0_mem⟩ := by
    have hv := congrArg Subtype.val
      ((Φ.loopStartEquiv F hρ0 hρ Real.pi hReg0).apply_symm_apply (E₀ s))
    rw [Φ.loopStartEquiv_apply_val] at hv
    exact hv.trans (Φ.realStripEquiv_apply_val 0 ⟨z_inf 0, hz0_mem⟩ s)
  have hg_left' : g_sl δ₂ < -B := hg_left
  have hg_right' : B < g_sl (Real.pi - δ₂) := hg_right
  have hex_tL (i : Fin Φ.numSlits) :
      ∃ t ∈ Set.Icc δ₂ (Real.pi - δ₂),
        g_sl t = Φ.raySlope (Φ.upperVal i) - Φ.slitSlopeGap i / 2 := by
    have hbd := (hB_slit i).2
    have hle := abs_lt.mp
      (show |Φ.raySlope (Φ.upperVal i)| < B - Φ.slitSlopeGap i by linarith)
    exact intermediate_value_Icc (by linarith) hg_cont
      ⟨by linarith [hg_left', hle.1, Φ.slitSlopeGap_pos i],
        by linarith [hg_right', hle.2, Φ.slitSlopeGap_pos i]⟩
  have hex_tR (i : Fin Φ.numSlits) :
      ∃ t ∈ Set.Icc δ₂ (Real.pi - δ₂),
        g_sl t = Φ.raySlope (Φ.upperVal i) + Φ.slitSlopeGap i / 2 := by
    have hbd := (hB_slit i).2
    have hle := abs_lt.mp
      (show |Φ.raySlope (Φ.upperVal i)| < B - Φ.slitSlopeGap i by linarith)
    exact intermediate_value_Icc (by linarith) hg_cont
      ⟨by linarith [hg_left', hle.1, Φ.slitSlopeGap_pos i],
        by linarith [hg_right', hle.2, Φ.slitSlopeGap_pos i]⟩
  let tL (i : Fin Φ.numSlits) : ℝ := (hex_tL i).choose
  have htL_mem (i : Fin Φ.numSlits) : tL i ∈ Set.Icc δ₂ (Real.pi - δ₂) :=
    (hex_tL i).choose_spec.1
  have htL_eq (i : Fin Φ.numSlits) :
      g_sl (tL i) = Φ.raySlope (Φ.upperVal i) - Φ.slitSlopeGap i / 2 :=
    (hex_tL i).choose_spec.2
  let tR (i : Fin Φ.numSlits) : ℝ := (hex_tR i).choose
  have htR_mem (i : Fin Φ.numSlits) : tR i ∈ Set.Icc δ₂ (Real.pi - δ₂) :=
    (hex_tR i).choose_spec.1
  have htR_eq (i : Fin Φ.numSlits) :
      g_sl (tR i) = Φ.raySlope (Φ.upperVal i) + Φ.slitSlopeGap i / 2 :=
    (hex_tR i).choose_spec.2
  have htL_lt_tR (i : Fin Φ.numSlits) : tL i < tR i :=
    (hg_mono.lt_iff_lt (htL_mem i) (htR_mem i)).mp
      (by change g_sl (tL i) < g_sl (tR i); rw [htL_eq, htR_eq]; linarith [Φ.slitSlopeGap_pos i])
  have htR_lt_tL {i j : Fin Φ.numSlits} (hij : i < j) : tR i < tL j := by
    rw [← hg_mono.lt_iff_lt (htR_mem i) (htL_mem j)]
    change g_sl (tR i) < g_sl (tL j); rw [htR_eq, htL_eq]
    have hlt_sl : Φ.raySlope (Φ.upperVal i) < Φ.raySlope (Φ.upperVal j) :=
      Φ.strictMono_raySlope_upperVal hij
    have hg1 := Φ.slitSlopeGap_lt_abs_sub hij.ne'
    have hg2 := Φ.slitSlopeGap_lt_abs_sub hij.ne
    rw [abs_of_pos (sub_pos.mpr hlt_sl)] at hg1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_sl)] at hg2
    linarith
  let ckpt (k : ℕ) : ℝ := if hk : 0 < k ∧ k ≤ Φ.numSlits then tR ⟨k - 1, by omega⟩ else δ₂
  have hckpt_mem (k : ℕ) (hk : k ≤ Φ.numSlits) : ckpt k ∈ Set.Icc δ₂ (Real.pi - δ₂) := by
    dsimp only [ckpt]; split_ifs with h
    · exact htR_mem _
    · exact ⟨le_rfl, by linarith⟩
  have hmid_upper {t : ℝ} (ht : t ∈ Set.Icc δ₂ (Real.pi - δ₂))
      (hne : ∀ j : Fin Φ.numSlits, g_sl t ≠ Φ.raySlope (Φ.upperVal j)) :
      z_inf t ∈ Φ.slitUpperSet := by
    refine ⟨show 0 < (z_inf t).im by
      have him := hz_im_mid t ht; change B + 1 < (z_inf t).im at him; linarith [hB1],
      fun hm ↦ ?_⟩
    rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
    exact hne j (Φ.raySlope_of_mem_slitRay hj).2
  have hpi_val (s : Φ.Sheet) :
      Φ.liftCircle F ρ Real.pi (u_of s) Real.pi =
        Φ.liftRealStrip jK (Φ.slitProd⁻¹ s)
          ⟨((R : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemK (by nlinarith))⟩ := by
    have hs1 := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s) (a := 0) (b := δ₁) hδ₁_pos.le
      (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz)
      (Φ.liftRealStrip 0 s) (Φ.map_liftRealStrip 0 s) hz_cont htc
      (fun _ ht ↦ hz_strip0 ht) (hu0 s)
    have him_δ₁ : 0 < (z_inf δ₁).im := by
      dsimp only [z_inf]; rw [zInf_im]
      exact mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hδ₁_pos (by linarith))
    have hs2 := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s) (a := δ₁) (b := δ₂)
      hδ₁_lt_δ₂.le (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz)
      (Φ.secUpper s) (Φ.map_secUpper s) hz_cont htc (fun _ ht ↦ hz_shoulderL ht)
      (hs1.trans (Φ.liftRealStrip_eq_secUpper 0 s _ him_δ₁))
    have hind : ∀ k ≤ Φ.numSlits,
        ∃ hmem_up : z_inf (ckpt k) ∈ Φ.slitUpperSet,
          Φ.liftCircle F ρ Real.pi (u_of s) (ckpt k) =
            Φ.secUpper (Φ.slitPrefixInv k s) ⟨z_inf (ckpt k), hmem_up⟩ := by
      intro k hk
      induction k with
      | zero =>
        have hc0 : ckpt 0 = δ₂ := by simp [ckpt]
        have hz0 : z_inf (ckpt 0) ∈ Φ.slitUpperSet := by
          rw [hc0]; exact hz_shoulderL ⟨hδ₁_lt_δ₂.le, le_rfl⟩
        refine ⟨hz0, ?_⟩
        rw [slitPrefixInv_zero, Perm.one_apply]
        exact (congrArg (Φ.liftCircle F ρ Real.pi (u_of s)) hc0).trans
          (hs2.trans (congrArg (fun x ↦ Φ.secUpper s x) (Subtype.ext (congrArg z_inf hc0.symm))))
      | succ k ih =>
        have hk_lt : k < Φ.numSlits := Nat.lt_of_succ_le hk
        let i : Fin Φ.numSlits := ⟨k, hk_lt⟩
        obtain ⟨hm_k, hval_k⟩ := ih hk_lt.le
        have hck_le : ckpt k ≤ tL i := by
          dsimp only [ckpt]; split_ifs with h
          · exact (htR_lt_tL (Fin.mk_lt_mk.mpr (by omega))).le
          · exact (htL_mem i).1
        have hno_ray {t : ℝ} (ht : t ∈ Set.Icc (ckpt k) (tL i)) (j : Fin Φ.numSlits) :
            g_sl t ≠ Φ.raySlope (Φ.upperVal j) := by
          have ht_mid : t ∈ Set.Icc δ₂ (Real.pi - δ₂) :=
            ⟨(hckpt_mem k hk_lt.le).1.trans ht.1, ht.2.trans (htL_mem i).2⟩
          by_cases hjk : j.1 < k
          · have hck_eq : ckpt k = tR ⟨k - 1, by omega⟩ := by
              have hcond : 0 < k ∧ k ≤ Φ.numSlits := ⟨by omega, hk_lt.le⟩
              dsimp only [ckpt]; exact dite_eq_left hcond
            have hj_le : tR j ≤ tR ⟨k - 1, by omega⟩ := by
              rcases eq_or_lt_of_le (show j.1 ≤ k - 1 by omega) with heq | hlt
              · exact le_of_eq (congrArg tR (Fin.ext heq))
              · exact (htR_lt_tL (Fin.mk_lt_mk.mpr hlt)).le.trans (htL_lt_tR _).le
            have hge : g_sl (tR j) ≤ g_sl t :=
              hg_mono.monotoneOn (htR_mem j) ht_mid (hj_le.trans (hck_eq ▸ ht.1))
            rw [htR_eq] at hge; linarith [Φ.slitSlopeGap_pos j]
          · have hij : i ≤ j := Fin.mk_le_mk.mpr (not_lt.mp hjk)
            have hle_tL : tL i ≤ tL j := by
              rcases eq_or_lt_of_le hij with rfl | hlt
              · exact le_rfl
              · exact (htL_lt_tR i).le.trans (htR_lt_tL hlt).le
            have hle_g : g_sl t ≤ g_sl (tL j) :=
              hg_mono.monotoneOn ht_mid (htL_mem j) (ht.2.trans hle_tL)
            rw [htL_eq] at hle_g; linarith [Φ.slitSlopeGap_pos j]
        have hs_to_tL := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s)
          (a := ckpt k) (b := tL i) hck_le
          (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz)
          (Φ.secUpper (Φ.slitPrefixInv k s)) (Φ.map_secUpper _) hz_cont htc
          (fun t ht ↦ hmid_upper ⟨(hckpt_mem k hk_lt.le).1.trans ht.1,
            ht.2.trans (htL_mem i).2⟩ (hno_ray ht)) hval_k
        have hwedge_mem {t : ℝ} (ht : t ∈ Set.Icc (tL i) (tR i)) :
            z_inf t ∈ Φ.slitWedge i := by
          have ht_mid : t ∈ Set.Icc δ₂ (Real.pi - δ₂) :=
            ⟨(htL_mem i).1.trans ht.1, ht.2.trans (htR_mem i).2⟩
          rw [Φ.mem_slitWedge_iff]
          refine ⟨(hB_slit i).1.trans (by linarith [hz_im_mid t ht_mid]), abs_lt.mpr ⟨?_, ?_⟩⟩
          · have hge : g_sl (tL i) ≤ g_sl t := hg_mono.monotoneOn (htL_mem i) ht_mid ht.1
            rw [htL_eq] at hge; dsimp only [g_sl] at hge; linarith [Φ.slitSlopeGap_pos i]
          · have hle : g_sl t ≤ g_sl (tR i) := hg_mono.monotoneOn ht_mid (htR_mem i) ht.2
            rw [htR_eq] at hle; dsimp only [g_sl] at hle; linarith [Φ.slitSlopeGap_pos i]
        let s_next := (Φ.slitGluePerm i)⁻¹ (Φ.slitPrefixInv k s)
        have hsl_L : Φ.raySlope (z_inf (tL i)) < Φ.raySlope (Φ.upperVal i) := by
          change g_sl (tL i) < _; rw [htL_eq]; linarith [Φ.slitSlopeGap_pos i]
        have hsl_R : Φ.raySlope (Φ.upperVal i) < Φ.raySlope (z_inf (tR i)) := by
          change _ < g_sl (tR i); rw [htR_eq]; linarith [Φ.slitSlopeGap_pos i]
        have hs_cross := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s)
          (a := tL i) (b := tR i) (htL_lt_tR i).le
          (fun _ hz ↦ Φ.slitWedge_notMem_branchValues hz)
          (Φ.liftSlitWedge i s_next) (Φ.map_liftSlitWedge i s_next) hz_cont htc
          (fun _ ht ↦ hwedge_mem ht)
          (by
            rw [hs_to_tL]
            have hleft := Φ.liftSlitWedge_left_eq_secUpper i s_next
              (hwedge_mem ⟨le_rfl, (htL_lt_tR i).le⟩) hsl_L
            dsimp only [s_next] at hleft
            rw [Perm.inv_def, Equiv.apply_symm_apply] at hleft
            exact hleft.symm)
        have hck_succ : ckpt (k + 1) = tR i := by
          have hcond : 0 < k + 1 ∧ k + 1 ≤ Φ.numSlits := ⟨Nat.succ_pos k, hk⟩
          dsimp only [ckpt]; exact dite_eq_left hcond
        have hpref_succ : Φ.slitPrefixInv (k + 1) s = s_next := by
          rw [slitPrefixInv_succ, dite_eq_left hk_lt]; rfl
        have hright := Φ.liftSlitWedge_right_eq_secUpper i s_next
          (hwedge_mem ⟨(htL_lt_tR i).le, le_rfl⟩) hsl_R
        have hmem_succ : z_inf (ckpt (k + 1)) ∈ Φ.slitUpperSet := by
          rw [hck_succ]
          exact Φ.slitWedge_side_mem_slitUpperSet (hwedge_mem ⟨(htL_lt_tR i).le, le_rfl⟩)
            hsl_R.ne'
        refine ⟨hmem_succ, ?_⟩
        rw [hpref_succ]
        exact (congrArg (Φ.liftCircle F ρ Real.pi (u_of s)) hck_succ).trans
          ((hs_cross.trans hright).trans
            (congrArg (fun x ↦ Φ.secUpper s_next x) (Subtype.ext (congrArg z_inf hck_succ.symm))))
    obtain ⟨hm_N, hval_N⟩ := hind Φ.numSlits le_rfl
    rw [Φ.slitPrefixInv_numSlits] at hval_N
    have hckN_le : ckpt Φ.numSlits ≤ Real.pi - δ₂ := (hckpt_mem Φ.numSlits le_rfl).2
    have hno_ray_end {t : ℝ} (ht : t ∈ Set.Icc (ckpt Φ.numSlits) (Real.pi - δ₂))
        (j : Fin Φ.numSlits) : g_sl t ≠ Φ.raySlope (Φ.upperVal j) := by
      have ht_mid : t ∈ Set.Icc δ₂ (Real.pi - δ₂) :=
        ⟨(hckpt_mem Φ.numSlits le_rfl).1.trans ht.1, ht.2⟩
      have hpos_N : 0 < Φ.numSlits ∧ Φ.numSlits ≤ Φ.numSlits := ⟨Nat.zero_lt_of_lt j.2, le_rfl⟩
      have hck_eq : ckpt Φ.numSlits = tR ⟨Φ.numSlits - 1, by omega⟩ := by
        dsimp only [ckpt]; exact dite_eq_left hpos_N
      have hj_le : tR j ≤ tR ⟨Φ.numSlits - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show j.1 ≤ Φ.numSlits - 1 by omega) with heq | hlt
        · rw [show j = ⟨Φ.numSlits - 1, by omega⟩ from Fin.ext heq]
        · exact (htR_lt_tL (Fin.mk_lt_mk.mpr hlt)).le.trans (htL_lt_tR _).le
      have hge : g_sl (tR j) ≤ g_sl t :=
        hg_mono.monotoneOn (htR_mem j) ht_mid (hj_le.trans (hck_eq ▸ ht.1))
      rw [htR_eq] at hge; linarith [Φ.slitSlopeGap_pos j]
    have hs3 := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s)
      (a := ckpt Φ.numSlits) (b := Real.pi - δ₂) hckN_le
      (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz)
      (Φ.secUpper (Φ.slitProd⁻¹ s)) (Φ.map_secUpper _) hz_cont htc
      (fun t ht ↦ hmid_upper ⟨(hckpt_mem Φ.numSlits le_rfl).1.trans ht.1, ht.2⟩
        (hno_ray_end ht)) hval_N
    have hs4 := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s)
      (a := Real.pi - δ₂) (b := Real.pi - δ₁) (by linarith)
      (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz)
      (Φ.secUpper (Φ.slitProd⁻¹ s)) (Φ.map_secUpper _) hz_cont htc
      (fun _ ht ↦ hz_shoulderR ht) hs3
    have him_R : 0 < (z_inf (Real.pi - δ₁)).im := by
      dsimp only [z_inf]; rw [zInf_im]
      exact mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hs5 := Φ.liftCircle_step_chart F hρ0 hρ Real.pi (u_of s)
      (a := Real.pi - δ₁) (b := Real.pi) (by linarith)
      (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz)
      (Φ.liftRealStrip jK (Φ.slitProd⁻¹ s)) (Φ.map_liftRealStrip jK _) hz_cont htc
      (fun _ ht ↦ hz_stripK ht)
      (hs4.trans (Φ.liftRealStrip_eq_secUpper jK (Φ.slitProd⁻¹ s) _ him_R).symm)
    exact hs5.trans (congrArg (Φ.liftRealStrip jK (Φ.slitProd⁻¹ s)) (Subtype.ext hzpi_eq))
  have hconj_tc (t : ℝ) :
      RealDessin.conjProj (Φ.targetCircle F ρ Real.pi (2 * Real.pi - t)) =
        Φ.targetCircle F ρ Real.pi t := by
    rw [htc, htc, RealDessin.conjProj_coe]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (conj_zInf R t)
  have hloop (s : Φ.Sheet) :
      Φ.liftCircle F ρ Real.pi (u_of s) (2 * Real.pi) = (E₀ (Φ.inftyMonodromy s)).1 := by
    let s₁ := Φ.slitProd (Φ.realGluePerm jK (Φ.slitProd⁻¹ s))
    have h2pi := Φ.liftCircle_two_pi_of_conj_pi F hρ0 hρ Real.pi hReg_up hconj_tc
      (u_of s) (u_of s₁)
      (by
        rw [hpi_val, hpi_val]
        dsimp only [s₁]; rw [Perm.inv_def, Equiv.symm_apply_apply]
        simpa using Φ.conjProj_liftRealStrip jK (Φ.slitProd⁻¹ s)
          ⟨((R : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemK (by nlinarith))⟩)
    rw [h2pi, hu0]
    have hc0 := Φ.conjProj_liftRealStrip 0 (Φ.realGluePerm 0 s₁) ⟨z_inf 0, hz0_mem⟩
    rw [Φ.realGluePerm_apply_apply] at hc0
    have hz0_conj : (⟨starRingEnd ℂ (z_inf 0), Φ.conj_mem_realStrip hz0_mem⟩ : Φ.realStrip 0) =
        ⟨z_inf 0, hz0_mem⟩ := Subtype.ext (by simp [hz0_eq])
    rw [hz0_conj] at hc0
    exact hc0.symm ▸ (Φ.realStripEquiv_apply_val 0 ⟨z_inf 0, hz0_mem⟩ (Φ.inftyMonodromy s)).symm
  obtain ⟨_, horb, hsurj, hsc, hmp⟩ :=
    Φ.monodromy_package F hρ0 hρ Real.pi hReg0 E₀ Φ.inftyMonodromy hloop
  refine ⟨fun s ↦ (u_of s).1, horb, hsurj, hsc, hmp, fun s g hg ↦ ?_, fun s g hg ↦ ?_⟩
  · have hx_mem {r : ℝ} (hr : r ∈ Set.Ioc 0 ρ) : -r⁻¹ ∈ Φ.realIntervalSet 0 := by
      refine hmem0 ?_
      have hle : R ≤ r⁻¹ := by rw [← hR_inv]; exact (inv_le_inv₀ hρ0 hr.1).mpr hr.2
      nlinarith
    let g₀ (r : ℝ) : OnePoint ℂ :=
      if hr : r ∈ Set.Ioc 0 ρ then
        Φ.liftRealStrip 0 s ⟨((-r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hx_mem hr)⟩
      else ∞
    have hg₀_cont : ContinuousOn g₀ (Set.Ioc 0 ρ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hinv_cont : Continuous fun r : Set.Ioc 0 ρ ↦ -r.1⁻¹ :=
        (Continuous.inv₀ continuous_subtype_val fun r ↦ r.2.1.ne').neg
      exact ((Φ.liftRealStrip 0 s).continuous.comp
        (Continuous.subtype_mk (Complex.continuous_ofReal.comp hinv_cont) _)).congr
        (fun r ↦ by
          dsimp only [Function.comp_apply, Set.domRestrict_apply, g₀]
          rw [dite_eq_left r.2])
    have htar_eq {r : ℝ} (hr : r ∈ Set.Ioc 0 ρ) :
        invChart.symm (invChart ∞ +
          (r : ℂ) * Complex.exp ((((Real.pi + 0) : ℝ) : ℂ) * Complex.I)) =
          (((-r⁻¹ : ℝ) : ℂ) : OnePoint ℂ) := by
      rw [invChart_infty, zero_add, add_zero, Complex.exp_pi_mul_I, mul_neg_one,
        invChart_symm_of_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.1.ne'))]
      congr 1; push_cast; rw [inv_neg]
    have htend₀ := Φ.tendsto_radial_of_liftCircle F hρ0 hρ Real.pi 0 (u_of s) hg₀_cont
      (fun r hr ↦ by
        rw [htar_eq hr]
        exact Φ.realStrip_notMem_branchValues (Φ.coe_mem_realStrip_of_mem (hx_mem hr)))
      (fun r hr ↦ by simp only [g₀, hr, ↓reduceDIte, Φ.map_liftRealStrip, htar_eq hr])
      (by
        simp only [g₀, Set.mem_Ioc, hρ0, le_rfl, and_self, ↓reduceDIte, hu0 s]
        exact congrArg (Φ.liftRealStrip 0 s)
          (Subtype.ext (show ((-ρ⁻¹ : ℝ) : ℂ) = z_inf 0 by rw [hz0_eq, hR_inv])))
    refine htend₀.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hρ0, hg] with r hr ⟨_, hgr⟩
    simp only [g₀, hr, ↓reduceDIte, hgr]
  · let s₁ := Φ.slitProd s
    have hx_mem {r : ℝ} (hr : r ∈ Set.Ioc 0 ρ) : r⁻¹ ∈ Φ.realIntervalSet jK := by
      refine hmemK ?_
      have hle : R ≤ r⁻¹ := by rw [← hR_inv]; exact (inv_le_inv₀ hρ0 hr.1).mpr hr.2
      nlinarith
    let g₀ (r : ℝ) : OnePoint ℂ :=
      if hr : r ∈ Set.Ioc 0 ρ then
        Φ.liftRealStrip jK s ⟨((r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hx_mem hr)⟩
      else ∞
    have hg₀_cont : ContinuousOn g₀ (Set.Ioc 0 ρ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hinv_cont : Continuous fun r : Set.Ioc 0 ρ ↦ r.1⁻¹ :=
        Continuous.inv₀ continuous_subtype_val fun r ↦ r.2.1.ne'
      exact ((Φ.liftRealStrip jK s).continuous.comp
        (Continuous.subtype_mk (Complex.continuous_ofReal.comp hinv_cont) _)).congr
        (fun r ↦ by
          dsimp only [Function.comp_apply, Set.domRestrict_apply, g₀]
          rw [dite_eq_left r.2])
    have htar_eq {r : ℝ} (hr : r ∈ Set.Ioc 0 ρ) :
        invChart.symm (invChart ∞ +
          (r : ℂ) * Complex.exp ((((Real.pi + Real.pi) : ℝ) : ℂ) * Complex.I)) =
          (((r⁻¹ : ℝ) : ℂ) : OnePoint ℂ) := by
      have hexp : Complex.exp ((((Real.pi + Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
          push_cast; ring, Complex.exp_two_pi_mul_I]
      rw [invChart_infty, zero_add, hexp, mul_one,
        invChart_symm_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne')]
      congr 1; simp
    have htend₀ := Φ.tendsto_radial_of_liftCircle F hρ0 hρ Real.pi Real.pi (u_of s₁) hg₀_cont
      (fun r hr ↦ by
        rw [htar_eq hr]
        exact Φ.realStrip_notMem_branchValues (Φ.coe_mem_realStrip_of_mem (hx_mem hr)))
      (fun r hr ↦ by simp only [g₀, hr, ↓reduceDIte, Φ.map_liftRealStrip, htar_eq hr])
      (by
        simp only [g₀, Set.mem_Ioc, hρ0, le_rfl, and_self, ↓reduceDIte]
        have hp := hpi_val s₁
        dsimp only [s₁] at hp; rw [Perm.inv_def, Equiv.symm_apply_apply] at hp
        exact (congrArg (Φ.liftRealStrip jK s)
          (Subtype.ext (congrArg ((↑) : ℝ → ℂ) hR_inv))).trans hp.symm)
    refine htend₀.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hρ0, hg] with r hr ⟨_, hgr⟩
    simp only [g₀, hr, ↓reduceDIte, hgr]

end RealHolomorphicCover

end Papers.arxiv_2409_01651
