module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Subrepresentation
import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Localized Bourgain–Brezis–Mironescu Fractional Poincaré–Sobolev Inequalities on Balls

This module formalizes normalized Lorentz averages (`normalizedELorentzNorm`), the localized
`(1, 1)` Bourgain–Brezis–Mironescu (BBM) fractional Poincaré inequalities on bounded convex sets,
balls, and open cubes, and the gradient upper bound on the localized fractional BBM seminorm from
`arXiv:2406.13772v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_13772.normalizedELorentzNorm`
* `Papers.arxiv_2406_13772.normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator`
* `Papers.arxiv_2406_13772.normalizedELorentzNorm_ball_sub_left`
* `Papers.arxiv_2406_13772.setLIntegral_convex_prod_enorm_sub_le_bbm`
* `Papers.arxiv_2406_13772.exists_setLAverage_ball_sub_setAverage_le_bbm`
* `Papers.arxiv_2406_13772.exists_setLAverage_openCube_sub_setAverage_le_bbm`
* `Papers.arxiv_2406_13772.exists_bbm_seminorm_ball_le_setLAverage_gradient`

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 533–570) and Section 3
(lines 750–758):

* Normalized Lorentz average (line 563): `normalizedELorentzNorm`,
  `normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator`, `normalizedELorentzNorm_ball_sub_left`.
* Equation (6) (`\label{PS-BBMspecial}`, line 543): `exists_setLAverage_ball_sub_setAverage_le_bbm`,
  `exists_setLAverage_openCube_sub_setAverage_le_bbm`, `setLIntegral_convex_prod_enorm_sub_le_bbm`.
* Gradient bound on the fractional seminorm (line 548):
  `exists_bbm_seminorm_ball_le_setLAverage_gradient`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal Gradient NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

/-! ### 1. Normalized Lorentz Averages on Subsets and Balls -/

/-- The normalized Lorentz functional `‖f‖_{L^{p,q}(Q)} := ‖f‖_{L^{p,q}(Q, dx / |Q|)}` associated
with a subset `Q ⊆ ℝⁿ`, evaluated with respect to the normalized restricted Lebesgue measure
`(volume Q)⁻¹ • volume.restrict Q`. -/
def normalizedELorentzNorm {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  MeasureTheory.eLorentzNorm f p q ((volume Q)⁻¹ • volume.restrict Q)

/-- Definitional unfolding of `normalizedELorentzNorm`. -/
theorem normalizedELorentzNorm_def {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q f p q =
      MeasureTheory.eLorentzNorm f p q ((volume Q)⁻¹ • volume.restrict Q) :=
  rfl

/-- Pointwise evaluation formula for `normalizedELorentzNorm` in terms of `eLorentzNorm`. -/
theorem normalizedELorentzNorm_apply {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q f p q =
      MeasureTheory.eLorentzNorm f p q ((volume Q)⁻¹ • volume.restrict Q) :=
  rfl

/-- The normalized Lorentz functional vanishes on the zero function. -/
@[simp, grind =]
theorem normalizedELorentzNorm_zero {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q 0 p q = 0 :=
  MeasureTheory.eLorentzNorm_zero p q _

/-- Negation invariance of `normalizedELorentzNorm`. -/
@[simp, grind =]
theorem normalizedELorentzNorm_neg {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q (-f) p q = normalizedELorentzNorm Q f p q :=
  MeasureTheory.eLorentzNorm_neg f p q _

/-- Scalar homogeneity of `normalizedELorentzNorm`. -/
theorem normalizedELorentzNorm_const_smul {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q (c • f) p q = ‖c‖ₑ * normalizedELorentzNorm Q f p q :=
  MeasureTheory.eLorentzNorm_const_smul c f p q _

/-- Almost-everywhere congruence of `normalizedELorentzNorm` on `Q`. -/
theorem normalizedELorentzNorm_congr_ae {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : f₁ =ᵐ[volume.restrict Q] f₂) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q f₁ p q = normalizedELorentzNorm Q f₂ p q := by
  refine MeasureTheory.eLorentzNorm_congr_ae ?_ p q
  rw [EventuallyEq, ae_iff] at h ⊢
  rw [smul_apply, h, smul_zero]

private lemma decreasingRearrangement_smul_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ≥0∞) {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ∞) (s : ℝ) :
    (a • μ).decreasingRearrangement g s = μ.decreasingRearrangement g (s / a.toReal) := by
  set r : ℝ := a.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos ha0 hatop
  have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal hatop).symm
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
    smul_apply, smul_eq_mul]
  have hs_eq : ENNReal.ofReal s = a * ENNReal.ofReal (s / r) := by
    rw [ha_eq, ← ENNReal.ofReal_mul hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
  rw [hs_eq]
  exact ENNReal.mul_lt_mul_iff_right ha0 hatop

private lemma equimeasurableENorm_restrict_indicator {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : MeasurableSet Q)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MeasureTheory.EquimeasurableENorm f (volume.restrict Q) (Q.indicator f) volume := by
  rw [MeasureTheory.equimeasurableENorm_iff]
  intro c
  rw [Measure.restrict_apply' hQ]
  congr 1
  ext x
  by_cases hx : x ∈ Q <;> simp [hx]

/-- Scaling law for the normalized Lorentz functional: on any measurable set `Q ⊆ ℝⁿ` of finite
nonzero Lebesgue measure, `‖f‖_{L^{p,q}(Q)} = |Q| ^ (-1/p) * ‖Q.indicator f‖_{L^{p,q}(ℝⁿ)}`. -/
theorem normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0)
    (hQtop : volume Q ≠ ∞) (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm Q f p q =
      (volume Q) ^ (-(p⁻¹).toReal) * MeasureTheory.eLorentzNorm (Q.indicator f) p q volume := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [normalizedELorentzNorm]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [normalizedELorentzNorm]
  have ha0 : (volume Q)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hQtop
  have hatop : (volume Q)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hQ0
  set v : ℝ := volume.real Q
  have hv_pos : 0 < v := ENNReal.toReal_pos hQ0 hQtop
  have hQ_eq : volume Q = ENNReal.ofReal v := (ofReal_measureReal hQtop).symm
  have ha_toReal : ((volume Q)⁻¹).toReal = v⁻¹ := by
    rw [ENNReal.toReal_inv]; rfl
  have hrearr : ∀ s : ℝ,
      ((volume Q)⁻¹ • volume.restrict Q).decreasingRearrangement (‖f ·‖ₑ) s =
        volume.decreasingRearrangement (‖Q.indicator f ·‖ₑ) (v * s) := fun s ↦ by
    rw [decreasingRearrangement_smul_measure _ _ ha0 hatop s, ha_toReal, div_inv_eq_mul,
      mul_comm s v, (equimeasurableENorm_restrict_indicator hQ f).decreasingRearrangement_enorm_eq]
  have hs_scale : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal s ^ (p⁻¹).toReal =
        (volume Q) ^ (-(p⁻¹).toReal) * ENNReal.ofReal (v * s) ^ (p⁻¹).toReal := fun s hs ↦ by
    have hvs : 0 < v * s := mul_pos hv_pos hs
    rw [hQ_eq, ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos hv_pos,
      ENNReal.ofReal_rpow_of_pos hvs, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hv_pos.le hs.le, ← mul_assoc, ← Real.rpow_add hv_pos, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [normalizedELorentzNorm]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [MeasureTheory.eLorentzNorm_top_right _ hp0, MeasureTheory.eLorentzNorm_top_right _ hp0]
    refine le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ ?_) ?_
    · rw [hrearr s, hs_scale s hs, mul_assoc]
      exact mul_le_mul_right (le_biSup
        (fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal *
          volume.decreasingRearrangement (‖Q.indicator f ·‖ₑ) u) (mul_pos hv_pos hs)) _
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun u : ℝ ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun (hu : 0 < u) ↦ ?_
      have hs : 0 < v⁻¹ * u := mul_pos (inv_pos.2 hv_pos) hu
      refine le_trans ?_ (le_biSup
        (fun s ↦ ENNReal.ofReal s ^ (p⁻¹).toReal *
          ((volume Q)⁻¹ • volume.restrict Q).decreasingRearrangement (‖f ·‖ₑ) s) hs)
      rw [hrearr (v⁻¹ * u), hs_scale (v⁻¹ * u) hs, mul_inv_cancel_left₀ hv_pos.ne', mul_assoc]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop,
      MeasureTheory.eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop]
    set G : ℝ → ℝ≥0∞ := fun u ↦
      (ENNReal.ofReal u ^ (p⁻¹).toReal *
        volume.decreasingRearrangement (‖Q.indicator f ·‖ₑ) u) ^ q.toReal
    have hG_meas : Measurable fun s : ℝ ↦ G (v * s) * (ENNReal.ofReal s)⁻¹ :=
      ((((ENNReal.measurable_ofReal.comp (measurable_id.const_mul v)).pow_const _).mul
        ((volume.measurable_decreasingRearrangement _).comp
          (measurable_id.const_mul v))).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
    have hint : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal *
          ((volume Q)⁻¹ • volume.restrict Q).decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹ =
        ((volume Q) ^ (-(p⁻¹).toReal)) ^ q.toReal *
          ∫⁻ u in Ioi (0 : ℝ), G u * (ENNReal.ofReal u)⁻¹ := by
      rw [← MeasureTheory.setLIntegral_Ioi_comp_mul_left_mul_inv G hv_pos,
        ← lintegral_const_mul _ hG_meas]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [hrearr s, hs_scale s hs, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        mul_assoc]
    rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q⁻¹)),
      ← ENNReal.rpow_mul, ENNReal.toReal_inv q, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]

private lemma measurePreserving_equiv_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (S : Set β) :
    μ (e ⁻¹' S) = ν S := by
  rw [← he.map_eq, e.measurableEmbedding.map_apply]

/-- Reflection-shift invariance of `normalizedELorentzNorm`: the normalized Lorentz functional of
`y ↦ f (x₀ - y)` on `ball 0 R` equals that of `f` on `ball x₀ R`. -/
theorem normalizedELorentzNorm_ball_sub_left {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm (Metric.ball 0 R) (fun y ↦ f (x₀ - y)) p q =
      normalizedELorentzNorm (Metric.ball x₀ R) f p q := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin n))).trans (MeasurableEquiv.addLeft x₀)
  have he_apply : ∀ y, e y = x₀ - y := fun y ↦ by simp [e, sub_eq_add_neg]
  have he_mp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg volume).trans (measurePreserving_add_left volume x₀)
  have hball_pre : e ⁻¹' Metric.ball x₀ R = Metric.ball 0 R := by
    ext y; simp [he_apply, mem_ball, dist_eq_norm]
  have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      volume (Metric.ball x₀ R) := by
    rw [← hball_pre, he_mp.measure_preimage measurableSet_ball.nullMeasurableSet]
  have hmp_rest : MeasurePreserving e (volume.restrict (Metric.ball 0 R))
      (volume.restrict (Metric.ball x₀ R)) := by
    refine ⟨e.measurable, ?_⟩
    ext S hS
    rw [Measure.map_apply e.measurable hS, Measure.restrict_apply (e.measurable hS),
      Measure.restrict_apply hS, ← hball_pre, ← preimage_inter,
      he_mp.measure_preimage (hS.inter measurableSet_ball).nullMeasurableSet]
  refine MeasureTheory.EquimeasurableENorm.eLorentzNorm_eq ?_ p q
  rw [MeasureTheory.equimeasurableENorm_iff]
  intro c
  rw [smul_apply, smul_apply, hvol_eq, smul_eq_mul, smul_eq_mul]
  congr 1
  have hset : {x | c < ‖f (x₀ - x)‖ₑ} = e ⁻¹' {y | c < ‖f y‖ₑ} := by ext y; simp [he_apply]
  rw [hset, measurePreserving_equiv_preimage e hmp_rest]

/-- Reflection-shift invariance of `normalizedELorentzNorm` with constant subtraction:
`‖f (x₀ - ·) - c‖_{L^{p,q}(ball 0 R)} = ‖f - c‖_{L^{p,q}(ball x₀ R)}`. -/
theorem normalizedELorentzNorm_ball_sub_left_sub_const {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (R c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm (Metric.ball 0 R) (fun y ↦ f (x₀ - y) - c) p q =
      normalizedELorentzNorm (Metric.ball x₀ R) (fun y ↦ f y - c) p q :=
  normalizedELorentzNorm_ball_sub_left x₀ R (fun y ↦ f y - c) p q

/-- Translation invariance of `normalizedELorentzNorm`: the normalized Lorentz functional of
`y ↦ f (x₀ + y)` on `ball 0 R` equals that of `f` on `ball x₀ R`. -/
theorem normalizedELorentzNorm_ball_add_left {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ≥0∞) :
    normalizedELorentzNorm (Metric.ball 0 R) (fun y ↦ f (x₀ + y)) p q =
      normalizedELorentzNorm (Metric.ball x₀ R) f p q := by
  let e := MeasurableEquiv.neg (EuclideanSpace ℝ (Fin n))
  have he_mp : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hball_pre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R = Metric.ball 0 R := by
    ext y; simp [e]
  have hmp_rest : MeasurePreserving e (volume.restrict (Metric.ball 0 R))
      (volume.restrict (Metric.ball 0 R)) := by
    refine ⟨e.measurable, ?_⟩
    ext S hS
    have hinter : e ⁻¹' S ∩ Metric.ball 0 R = e ⁻¹' (S ∩ Metric.ball 0 R) := by
      rw [preimage_inter, hball_pre]
    rw [Measure.map_apply e.measurable hS, Measure.restrict_apply (e.measurable hS),
      Measure.restrict_apply hS, hinter,
      he_mp.measure_preimage (hS.inter measurableSet_ball).nullMeasurableSet]
  rw [← normalizedELorentzNorm_ball_sub_left x₀ R f p q]
  refine MeasureTheory.EquimeasurableENorm.eLorentzNorm_eq ?_ p q
  rw [MeasureTheory.equimeasurableENorm_iff]
  intro c
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  have hset : {y | c < ‖f (x₀ + y)‖ₑ} = e ⁻¹' {y | c < ‖f (x₀ - y)‖ₑ} := by
    ext y; simp [e, sub_neg_eq_add]
  rw [hset, measurePreserving_equiv_preimage e hmp_rest]

/-- Hölder conjugacy between `n / α` and `n / (n - α)` for `1 ≤ n` and `0 < α < 1`, identifying
`q = n / (n - α)` with the conjugate exponent `(n / α)'`. -/
theorem holderConjugate_div_alpha {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.HolderConjugate ((n : ℝ) / α) ((n : ℝ) / ((n : ℝ) - α)) := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  rw [Real.holderConjugate_iff]
  refine ⟨(one_lt_div hα0).2 (by linarith), ?_⟩
  field_simp [hn_pos.ne', hα0.ne', hna_pos.ne']
  ring

/-! ### 2. Equation (6): The `(1, 1)` BBM Fractional Poincaré Inequality on Balls -/

section BBM11

private lemma ofReal_abs_sub_div_rpow_eq {a b d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s) :
    ENNReal.ofReal (|a - b| / d ^ s) = ‖a - b‖ₑ * ENNReal.ofReal (d ^ (-s)) := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · rw [Real.zero_rpow hs.ne', div_zero, ENNReal.ofReal_zero,
      Real.zero_rpow (neg_ne_zero.2 hs.ne'), ENNReal.ofReal_zero, mul_zero]
  · rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, ENNReal.ofReal_mul (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs]

private def ballDiffIntegral {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ x, B.indicator (fun x ↦ B.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + z)) x ∂volume

private lemma measurable_ballDiffLayer {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (z : EuclideanSpace ℝ (Fin n)) :
    Measurable fun x ↦ B.indicator (fun x ↦ B.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + z)) x := by
  have hset : MeasurableSet {x | x ∈ B ∧ x + z ∈ B} :=
    hB.inter (hB.preimage (measurable_id.add_const z))
  have heq : (fun x ↦ B.indicator (fun x ↦ B.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + z)) x) =
      {x | x ∈ B ∧ x + z ∈ B}.indicator (fun x ↦ ‖f (x + z) - f x‖ₑ) := by
    ext x; by_cases hx : x ∈ B <;> by_cases hxz : x + z ∈ B <;> simp [hx, hxz]
  rw [heq]
  exact ((hf.comp (measurable_id.add_const z)).sub hf).eNorm.indicator hset

private lemma measurable_ballDiffIntegral {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Measurable (ballDiffIntegral B f) := by
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖f (p.2 + p.1) - f p.2‖ₑ :=
    ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)).eNorm
  have hset : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.2 ∈ B ∧ p.2 + p.1 ∈ B} :=
    (hB.preimage measurable_snd).inter (hB.preimage (measurable_snd.add measurable_fst))
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      B.indicator (fun x ↦ B.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + p.1)) p.2) =
      {p | p.2 ∈ B ∧ p.2 + p.1 ∈ B}.indicator (fun p ↦ ‖f (p.2 + p.1) - f p.2‖ₑ) := by
    ext p; by_cases hx : p.2 ∈ B <;> by_cases hxz : p.2 + p.1 ∈ B <;> simp [hx, hxz]
  have h2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      B.indicator (fun x ↦ B.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + p.1)) p.2 := by
    rw [heq]; exact h1.indicator hset
  exact h2.lintegral_prod_right'

private lemma ballDiffIntegral_eq_zero_of_two_mul_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < 2 * R) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : 2 * R ≤ ‖z‖) :
    ballDiffIntegral U f z = 0 := by
  rw [ballDiffIntegral]
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  by_cases hx : x ∈ U
  · have hnot : x + z ∉ U := fun hxz ↦ by
      have hlt := hdiam (x + z) hxz x hx
      rw [add_sub_cancel_left] at hlt
      linarith
    simp [hx, hnot]
  · simp [hx]

private lemma setLIntegral_convex_prod_eq_ballDiffIntegral {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUm : MeasurableSet U) {R : ℝ}
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < 2 * R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x in U, ∫⁻ y in U, ‖f x - f y‖ₑ * w ‖x - y‖ ∂volume ∂volume =
      ∫⁻ z in Metric.ball 0 (2 * R), ballDiffIntegral U f z * w ‖z‖ ∂volume := by
  have hJoint : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + p.2)) p.1 * w ‖p.2‖ := by
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ U ∧ p.1 + p.2 ∈ U} :=
      (hUm.preimage measurable_fst).inter
        (hUm.preimage (measurable_fst.add measurable_snd))
    have hbase : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖f (p.1 + p.2) - f p.1‖ₑ :=
      ((hf.comp (measurable_fst.add measurable_snd)).sub (hf.comp measurable_fst)).eNorm
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + p.2)) p.1 * w ‖p.2‖) =
        fun p ↦ {p | p.1 ∈ U ∧ p.1 + p.2 ∈ U}.indicator
          (fun p ↦ ‖f (p.1 + p.2) - f p.1‖ₑ) p * w ‖p.2‖ := by
      ext p; by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.1 + p.2 ∈ U <;> simp [h1, h2]
    rw [heq]
    exact (hbase.indicator hset).mul (hw.comp measurable_snd.norm)
  calc ∫⁻ x in U, ∫⁻ y in U, ‖f x - f y‖ₑ * w ‖x - y‖ ∂volume ∂volume
      = ∫⁻ x, ∫⁻ y, U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ * w ‖x - y‖) y) x
          ∂volume ∂volume := by
        rw [← lintegral_indicator hUm]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, ← lintegral_indicator hUm]
          refine lintegral_congr fun y ↦ ?_
          rw [indicator_of_mem hx]
          by_cases hy : y ∈ U
          · rw [indicator_of_mem hy, indicator_of_mem hy, eNorm_sub_rev]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        · simp [hx]
    _ = ∫⁻ x, ∫⁻ z, U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + z)) x * w ‖z‖
          ∂volume ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_add_left_eq_self _ x]
        refine lintegral_congr fun z ↦ ?_
        have hnorm : ‖x - (x + z)‖ = ‖z‖ := by rw [sub_add_cancel_left, norm_neg]
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          by_cases hxz : x + z ∈ U
          · rw [indicator_of_mem hxz, indicator_of_mem hxz, hnorm]
          · rw [indicator_of_notMem hxz, indicator_of_notMem hxz, zero_mul]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    _ = ∫⁻ z, ballDiffIntegral U f z * w ‖z‖ ∂volume := by
        rw [lintegral_lintegral_swap hJoint.aemeasurable]
        exact lintegral_congr fun z ↦ lintegral_mul_const _ (measurable_ballDiffLayer hUm hf z)
    _ = ∫⁻ z in Metric.ball 0 (2 * R), ballDiffIntegral U f z * w ‖z‖ ∂volume := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz]
          have hle : 2 * R ≤ ‖z‖ := not_lt.1 (by simpa [mem_ball, dist_zero_right] using hz)
          rw [ballDiffIntegral_eq_zero_of_two_mul_le hdiam f hle, zero_mul]

private lemma ballDiffIntegral_smul_add_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUm : MeasurableSet U) (hUconv : Convex ℝ U)
    (v : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ballDiffIntegral U f ((a + b) • v) ≤
      ballDiffIntegral U f (a • v) + ballDiffIntegral U f (b • v) := by
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + a • v)) x
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + b • v)) (x + a • v)
  have hg₁m : Measurable g₁ := measurable_ballDiffLayer hUm hf (a • v)
  have hpt : ∀ x, U.indicator (fun x ↦ U.indicator (fun y ↦ ‖f y - f x‖ₑ) (x + (a + b) • v)) x ≤
      g₁ x + g₂ x := fun x ↦ by
    by_cases hx : x ∈ U
    · by_cases hxab : x + (a + b) • v ∈ U
      · have hab_pos : 0 < a + b := add_pos ha hb
        have hmid : x + a • v ∈ U := by
          have hconv := hUconv hx hxab (div_nonneg hb.le hab_pos.le)
            (div_nonneg ha.le hab_pos.le) (by field_simp [hab_pos.ne']; ring)
          have heq : (b / (a + b)) • x + (a / (a + b)) • (x + (a + b) • v) = x + a • v := by
            rw [smul_add, smul_smul, div_mul_cancel₀ _ hab_pos.ne', ← add_assoc, ← add_smul,
              show b / (a + b) + a / (a + b) = 1 by field_simp [hab_pos.ne']; ring, one_smul]
          rwa [heq] at hconv
        have hadd : (x + a • v) + b • v = x + (a + b) • v := by rw [add_assoc, ← add_smul]
        simp only [g₁, g₂, hx, hxab, hmid, hadd, indicator_of_mem]
        calc ‖f (x + (a + b) • v) - f x‖ₑ
            = ‖(f (x + a • v) - f x) + (f (x + (a + b) • v) - f (x + a • v))‖ₑ := by
              congr 1; ring
          _ ≤ ‖f (x + a • v) - f x‖ₑ + ‖f (x + (a + b) • v) - f (x + a • v)‖ₑ :=
              eNorm_add_le _ _
      · rw [indicator_of_mem hx, indicator_of_notMem hxab]; exact zero_le
    · rw [indicator_of_notMem hx]; exact zero_le
  calc ballDiffIntegral U f ((a + b) • v)
      ≤ ∫⁻ x, (g₁ x + g₂ x) ∂volume := lintegral_mono hpt
    _ = ∫⁻ x, g₁ x ∂volume + ∫⁻ x, g₂ x ∂volume := lintegral_add_left hg₁m _
    _ = ballDiffIntegral U f (a • v) + ballDiffIntegral U f (b • v) := by
        dsimp only [g₁, g₂, ballDiffIntegral]
        rw [lintegral_add_right_eq_self (fun z ↦
          U.indicator (fun z ↦ U.indicator (fun y ↦ ‖f y - f z‖ₑ) (z + b • v)) z) (a • v)]

private lemma subadditive_pos_nat_mul_le {ψ : ℝ → ℝ≥0∞}
    (hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {s : ℝ}, 0 < s → ψ ((m : ℝ) * s) ≤ (m : ℝ≥0∞) * ψ s
  | 0, hm, _, _ => by omega
  | 1, _, s, _ => by simp
  | m + 2, _, s, hs => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [show ((m + 2 : ℕ) : ℝ) * s = ((m + 1 : ℕ) : ℝ) * s + s by push_cast; ring]
    calc ψ (((m + 1 : ℕ) : ℝ) * s + s)
        ≤ ψ (((m + 1 : ℕ) : ℝ) * s) + ψ s := hadd (by positivity) hs
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ψ s + ψ s :=
          add_le_add_left (subadditive_pos_nat_mul_le hadd hm1 hs) _
      _ = ((m + 2 : ℕ) : ℝ≥0∞) * ψ s := by push_cast; ring

private lemma harmonic_intervals_ae_eq_Ioo {t : ℝ} (ht : 0 < t) :
    (⋃ m : ℕ, Ioo (t / ((m : ℝ) + 2)) (t / ((m : ℝ) + 1))) =ᵐ[volume] Ioo 0 t := by
  let J : ℕ → Set ℝ := fun m ↦ Ioo (t / ((m : ℝ) + 2)) (t / ((m : ℝ) + 1))
  have hsub : (⋃ m : ℕ, J m) ⊆ Ioo 0 t := iUnion_subset fun m s hs ↦
    ⟨(by positivity : 0 < t / ((m : ℝ) + 2)).trans hs.1,
      hs.2.trans_le (div_le_self ht.le (by linarith))⟩
  have hdiff2 : Ioo 0 t \ (⋃ m : ℕ, J m) ⊆ range (fun m : ℕ ↦ t / ((m : ℝ) + 1)) := by
    rintro s ⟨⟨hs0, hst⟩, hs_not⟩
    have hfl_ge : 1 ≤ ⌊t / s⌋₊ := Nat.one_le_iff_ne_zero.2
      (Nat.floor_pos.2 ((one_lt_div hs0).2 hst).le).ne'
    let m : ℕ := ⌊t / s⌋₊ - 1
    have hm_eq : ⌊t / s⌋₊ = m + 1 := (Nat.sub_add_cancel hfl_ge).symm
    have hlo : (m : ℝ) + 1 ≤ t / s := by
      have := Nat.floor_le (div_pos ht hs0).le; rwa [hm_eq, Nat.cast_add, Nat.cast_one] at this
    have hhi : t / s < (m : ℝ) + 2 := by
      have := Nat.lt_floor_add_one (t / s); rw [hm_eq] at this; exact_mod_cast this
    have hs_gt : t / ((m : ℝ) + 2) < s :=
      (div_lt_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hs0).1 hhi])
    have hs_le : s ≤ t / ((m : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).2 (by linarith [(le_div_iff₀ hs0).1 hlo])
    rcases eq_or_lt_of_le hs_le with h_eq | hs_lt
    · exact ⟨m, h_eq.symm⟩
    · exact (hs_not (mem_iUnion.2 ⟨m, hs_gt, hs_lt⟩)).elim
  exact ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty],
    measure_mono_null hdiff2 ((countable_range _).measure_zero volume)⟩

private lemma pairwiseDisjoint_harmonic_intervals {t : ℝ} (ht : 0 < t) :
    Pairwise (Disjoint on fun m : ℕ ↦ Ioo (t / ((m : ℝ) + 2)) (t / ((m : ℝ) + 1))) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (Nat.lt_of_le_of_ne (not_lt.1 hlt) hne.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]
  rintro s ⟨hs₁, hs₂⟩
  have hle : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) + 1 := by
    have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have hdiv : t / ((m₂ : ℝ) + 1) ≤ t / ((m₁ : ℝ) + 2) :=
    div_le_div_of_nonneg_left ht.le (by positivity) hle
  linarith [hs₁.1, hs₂.2]

private lemma tsum_rpow_div_le_four_mul_rpow {α X : ℝ} (hα_lo : 1 / 2 ≤ α) (hα1 : α < 1)
    (hX : 0 < X) :
    (∑' m : ℕ, if (m : ℝ) + 2 < X then ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0) ≤
      ENNReal.ofReal (4 * X ^ α) := by
  have hα0 : 0 < α := by linarith
  have hterm : ∀ m : ℕ, ((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) ≤
      4 * (((m : ℝ) + 2) ^ α - ((m : ℝ) + 1) ^ α) := fun m ↦ by
    set y : ℝ := (m : ℝ) + 1
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hmvt : α * (y + 1) ^ (α - 1) ≤ (y + 1) ^ α - y ^ α := by
      have hf_cont : ContinuousOn (fun r : ℝ ↦ -(r ^ α)) (Icc y (y + 1)) :=
        (continuousOn_id.rpow_const fun r (hr : r ∈ Icc y (y + 1)) ↦
          Or.inl (hy_pos.trans_le hr.1).ne').neg
      have hf_der : ∀ r ∈ Ico y (y + 1),
          HasDerivWithinAt (fun r : ℝ ↦ -(r ^ α)) (-(α * r ^ (α - 1))) (Ici r) r := fun r hr ↦
        (Real.hasDerivAt_rpow_const (p := α)
          (Or.inl (hy_pos.trans_le hr.1).ne')).neg.hasDerivWithinAt
      let B_lin : ℝ → ℝ := fun r ↦ -(y ^ α) - α * (y + 1) ^ (α - 1) * (r - y)
      have hB_cont : ContinuousOn B_lin (Icc y (y + 1)) := by fun_prop
      have hB_der : ∀ r ∈ Ico y (y + 1),
          HasDerivWithinAt B_lin (-(α * (y + 1) ^ (α - 1))) (Ici r) r := fun r _ ↦ by
        have hd : HasDerivAt B_lin (0 - α * (y + 1) ^ (α - 1) * 1) r :=
          (hasDerivAt_const r (-(y ^ α))).sub
            (((hasDerivAt_id r).sub_const y).const_mul (α * (y + 1) ^ (α - 1)))
        simpa using hd.hasDerivWithinAt
      have hbd : ∀ r ∈ Ico y (y + 1), -(α * r ^ (α - 1)) ≤ -(α * (y + 1) ^ (α - 1)) :=
        fun r hr ↦ neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hy_pos.trans_le hr.1) hr.2.le (by linarith)) hα0.le)
      have hle := image_le_of_deriv_right_le_deriv_boundary hf_cont hf_der (by simp [B_lin])
        hB_cont hB_der hbd (right_mem_Icc.2 (by linarith))
      dsimp [B_lin] at hle; linarith
    have hy1 : 1 ≤ y := by dsimp [y]; linarith
    have hdiv_le : (y + 1) ^ α / y ≤ 2 * (y + 1) ^ (α - 1) := by
      have hy2 : (y + 1) / y ≤ 2 := (div_le_iff₀ hy_pos).2 (by linarith)
      calc (y + 1) ^ α / y = ((y + 1) / y) * ((y + 1) ^ α / (y + 1)) := by field_simp
        _ ≤ 2 * ((y + 1) ^ α / (y + 1)) := mul_le_mul_of_nonneg_right hy2 (by positivity)
        _ = 2 * (y + 1) ^ (α - 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one,
              ← Real.rpow_add (by positivity), sub_eq_add_neg]
    have hstep : 2 * (y + 1) ^ (α - 1) ≤ 4 * ((y + 1) ^ α - y ^ α) := by
      calc 2 * (y + 1) ^ (α - 1) = (2 / α) * (α * (y + 1) ^ (α - 1)) := by field_simp [hα0.ne']
        _ ≤ 4 * ((y + 1) ^ α - y ^ α) :=
            mul_le_mul ((div_le_iff₀ hα0).2 (by linarith)) hmvt (by positivity) (by norm_num)
    simpa [y, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using hdiv_le.trans hstep
  set M : ℕ := ⌊X⌋₊
  by_cases hM2 : M < 2
  · have hzero : ∀ m : ℕ, ¬ ((m : ℝ) + 2 < X) := fun m hm ↦ by
      have hfl : m + 2 ≤ M := Nat.le_floor (by exact_mod_cast hm.le); omega
    simp [hzero]
  · push Not at hM2
    have hsupp : ∀ m ∉ Finset.range (M - 1),
        (if (m : ℝ) + 2 < X then ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0) = 0 :=
      fun m hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        refine ite_eq_right_iff.2 fun hlt ↦ ?_
        have hfl : m + 2 ≤ M := Nat.le_floor (by exact_mod_cast hlt.le); omega
    rw [tsum_eq_sum hsupp]
    calc ∑ m ∈ Finset.range (M - 1),
            (if (m : ℝ) + 2 < X then ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0)
        ≤ ∑ m ∈ Finset.range (M - 1),
            ENNReal.ofReal (4 * (((m : ℝ) + 2) ^ α - ((m : ℝ) + 1) ^ α)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          split_ifs
          · exact ENNReal.ofReal_le_ofReal (hterm m)
          · exact zero_le
      _ = ENNReal.ofReal (∑ m ∈ Finset.range (M - 1),
            4 * (((m : ℝ) + 2) ^ α - ((m : ℝ) + 1) ^ α)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro m _; have := hterm m; have hpos : 0 ≤ ((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) := by
            positivity
          linarith
      _ ≤ ENNReal.ofReal (4 * X ^ α) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have htel : ∑ m ∈ Finset.range (M - 1), (((m : ℝ) + 2) ^ α - ((m : ℝ) + 1) ^ α) =
              ((M : ℝ) ^ α - 1) := by
            have h1 := Finset.sum_range_sub (fun m : ℕ ↦ ((m : ℝ) + 1) ^ α) (M - 1)
            have hM_sub : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ M)
            have hcongr : ∑ m ∈ Finset.range (M - 1), (((m : ℝ) + 2) ^ α - ((m : ℝ) + 1) ^ α) =
                ∑ m ∈ Finset.range (M - 1),
                  ((((m + 1 : ℕ) : ℝ) + 1) ^ α - ((m : ℝ) + 1) ^ α) :=
              Finset.sum_congr rfl fun m _ ↦ by congr 2; push_cast; ring
            rw [hcongr, h1, hM_sub]; simp
          rw [htel]
          have hrpow_le : (M : ℝ) ^ α ≤ X ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.floor_le hX.le) hα0.le
          linarith

private lemma oneDimSubadditiveProfile_le {ψ : ℝ → ℝ≥0∞} (hψm : Measurable ψ)
    (hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b)
    {α L t : ℝ} (hα_lo : 1 / 2 ≤ α) (hα1 : α < 1) (ht0 : 0 < t) (htL : t < L) :
    ψ t ≤ ENNReal.ofReal (5 * (1 - α) * L ^ α) *
      ∫⁻ s in Ioo 0 L, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume := by
  have hα0 : 0 < α := by linarith
  let J : ℕ → Set ℝ := fun m ↦ Ioo (t / ((m : ℝ) + 2)) (t / ((m : ℝ) + 1))
  have hJ_meas : ∀ m, MeasurableSet (J m) := fun _ ↦ measurableSet_Ioo
  have hJ_ae : (⋃ m : ℕ, J m) =ᵐ[volume] Ioo 0 t := harmonic_intervals_ae_eq_Ioo ht0
  have hJ_disj : Pairwise (Disjoint on J) := pairwiseDisjoint_harmonic_intervals ht0
  have hlhs : ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ψ t =
      ∑' m : ℕ, ∫⁻ s in J m, ψ t * ENNReal.ofReal (s ^ (-α)) ∂volume := by
    rw [← lintegral_iUnion hJ_meas hJ_disj, setLIntegral_congr hJ_ae,
      lintegral_const_mul (ψ t) (by fun_prop),
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < -α) ht0.le,
      show -α + 1 = 1 - α by ring, mul_comm]
  have hpiece : ∀ m : ℕ, ∫⁻ s in J m, ψ t * ENNReal.ofReal (s ^ (-α)) ∂volume ≤
      (∫⁻ s in J m, ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) ∂volume) +
        ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
          ∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume := fun m ↦ by
    set k : ℝ := (m : ℝ) + 1
    have hk_pos : 0 < k := by positivity
    have hk1_pos : 0 < k + 1 := by positivity
    have hpt : ∀ s ∈ J m, ψ t * ENNReal.ofReal (s ^ (-α)) ≤
        ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) +
          ENNReal.ofReal ((k + 1) ^ α * t ^ (-α)) * ψ (t - k * s) := fun s hs ↦ by
      have hs_gt : t / (k + 1) < s := by
        simpa [J, k, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using hs.1
      have hs_lt : s < t / k := hs.2
      have hs_pos : 0 < s := (div_pos ht0 hk1_pos).trans hs_gt
      have hks_lt : k * s < t := by have := (lt_div_iff₀ hk_pos).1 hs_lt; linarith
      have ht_split : t = ((m + 1 : ℕ) : ℝ) * s + (t - k * s) := by push_cast; dsimp [k]; ring
      have hsub : ψ t ≤ ENNReal.ofReal (t / s) * ψ s + ψ (t - k * s) := by
        calc ψ t = ψ (((m + 1 : ℕ) : ℝ) * s + (t - k * s)) := by rw [← ht_split]
          _ ≤ ψ (((m + 1 : ℕ) : ℝ) * s) + ψ (t - k * s) := hadd (by positivity) (sub_pos.2 hks_lt)
          _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ψ s + ψ (t - k * s) :=
              add_le_add_left (subadditive_pos_nat_mul_le hadd (Nat.succ_pos m) hs_pos) _
          _ ≤ ENNReal.ofReal (t / s) * ψ s + ψ (t - k * s) := by
              have hk_le : ((m + 1 : ℕ) : ℝ) ≤ t / s := by
                push_cast; exact ((lt_div_iff₀ hs_pos).2 hks_lt).le
              have henn : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (t / s) :=
                (ENNReal.ofReal_natCast (m + 1)) ▸ ENNReal.ofReal_le_ofReal hk_le
              exact add_le_add (mul_le_mul' henn le_rfl) le_rfl
      calc ψ t * ENNReal.ofReal (s ^ (-α))
          ≤ (ENNReal.ofReal (t / s) * ψ s + ψ (t - k * s)) * ENNReal.ofReal (s ^ (-α)) :=
            mul_le_mul_left hsub _
        _ = ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) +
              ENNReal.ofReal (s ^ (-α)) * ψ (t - k * s) := by
            rw [add_mul, mul_right_comm (ENNReal.ofReal (t / s)),
              ← ENNReal.ofReal_mul (div_pos ht0 hs_pos).le, div_eq_mul_inv, mul_assoc t,
              ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos, show -1 + -α = -1 - α by ring,
              ENNReal.ofReal_mul ht0.le, mul_assoc, mul_comm (ψ s), mul_comm (ψ (t - k * s))]
        _ ≤ ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) +
              ENNReal.ofReal ((k + 1) ^ α * t ^ (-α)) * ψ (t - k * s) := by
            have hrpow_le : s ^ (-α) ≤ (k + 1) ^ α * t ^ (-α) := by
              calc s ^ (-α) ≤ (t / (k + 1)) ^ (-α) :=
                    Real.rpow_le_rpow_of_nonpos (div_pos ht0 hk1_pos) hs_gt.le
                      (neg_nonpos.2 hα0.le)
                _ = ((k + 1) / t) ^ α := by
                    rw [Real.rpow_neg (div_nonneg ht0.le hk1_pos.le),
                      ← Real.inv_rpow (div_nonneg ht0.le hk1_pos.le), inv_div]
                _ = (k + 1) ^ α * t ^ (-α) := by
                    rw [Real.div_rpow hk1_pos.le ht0.le, div_eq_mul_inv, Real.rpow_neg ht0.le]
            exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hrpow_le) le_rfl)
    have h1m : Measurable fun s : ℝ ↦ ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) :=
      (hψm.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))).const_mul _
    calc ∫⁻ s in J m, ψ t * ENNReal.ofReal (s ^ (-α)) ∂volume
        ≤ ∫⁻ s in J m, (ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) +
            ENNReal.ofReal ((k + 1) ^ α * t ^ (-α)) * ψ (t - k * s)) ∂volume :=
          setLIntegral_mono' (hJ_meas m) hpt
      _ = (∫⁻ s in J m, ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) ∂volume) +
            ENNReal.ofReal ((k + 1) ^ α * t ^ (-α)) * ∫⁻ s in J m, ψ (t - k * s) ∂volume := by
          rw [lintegral_add_left h1m]
          congr 1; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = (∫⁻ s in J m, ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) ∂volume) +
            ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
              ∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume := by
          congr 1
          let H : ℝ → ℝ≥0∞ := (Ioo 0 (t / (k + 1))).indicator ψ
          have hchange : ∫⁻ s in J m, ψ (t - k * s) ∂volume =
              ENNReal.ofReal k⁻¹ * ∫⁻ u in Ioo 0 (t / (k + 1)), ψ u ∂volume := by
            have hind_eq : ∫⁻ s in J m, ψ (t - k * s) ∂volume = ∫⁻ s, H (t - k * s) ∂volume := by
              rw [← lintegral_indicator (hJ_meas m)]
              refine lintegral_congr fun s ↦ ?_
              have hiff : s ∈ J m ↔ t - k * s ∈ Ioo 0 (t / (k + 1)) := by
                simp only [J, mem_Ioo, show (m : ℝ) + 2 = k + 1 by dsimp [k]; ring,
                  show (m : ℝ) + 1 = k from rfl]
                constructor
                · rintro ⟨h1, h2⟩
                  have hks_lt : k * s < t := by have := (lt_div_iff₀ hk_pos).1 h2; linarith
                  have hmul1 : t < s * (k + 1) := (div_lt_iff₀ hk1_pos).1 h1
                  refine ⟨by linarith, (lt_div_iff₀ hk1_pos).2 (by nlinarith)⟩
                · rintro ⟨h1, h2⟩
                  have hmul2 : (t - k * s) * (k + 1) < t := (lt_div_iff₀ hk1_pos).1 h2
                  refine ⟨(div_lt_iff₀ hk1_pos).2 (by nlinarith),
                    (lt_div_iff₀ hk_pos).2 (by linarith)⟩
              by_cases hs : s ∈ J m
              · simp [H, hs, hiff.1 hs]
              · have hnot : t - k * s ∉ Ioo 0 (t / (k + 1)) := fun h ↦ hs (hiff.2 h)
                simp [H, hs, hnot]
            have hsmul := Measure.lintegral_comp_smul (μ := (volume : Measure ℝ))
              (fun y ↦ H (t - y)) hk_pos.ne'
            simp only [smul_eq_mul, Module.finrank_self, pow_one,
              abs_of_pos (inv_pos.2 hk_pos)] at hsmul
            rw [hind_eq, hsmul, lintegral_sub_left_eq_self, lintegral_indicator measurableSet_Ioo]
          rw [hchange, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          · dsimp [k]; rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; ring
          · dsimp [k]; ring_nf
  have hsum1 : ∑' m : ℕ, ∫⁻ s in J m,
        ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) ∂volume =
      ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume := by
    rw [← lintegral_iUnion hJ_meas hJ_disj, setLIntegral_congr hJ_ae,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum2 : ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
        (∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume) ≤
      ENNReal.ofReal (4 * t) * ∫⁻ u in Ioo 0 t, ψ u * ENNReal.ofReal (u ^ (-1 - α)) ∂volume := by
    let F : ℕ → ℝ → ℝ≥0∞ := fun m u ↦
      (Ioo 0 (t / ((m : ℝ) + 2))).indicator
        (fun u ↦ ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) * ψ u) u
    have hFm : ∀ m, AEMeasurable (F m) (volume.restrict (Ioo 0 t)) := fun m ↦
      ((hψm.const_mul _).indicator measurableSet_Ioo).aemeasurable
    have hterm_eq : ∀ m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
          (∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume) =
        ∫⁻ u in Ioo 0 t, F m u ∂volume := fun m ↦ by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsub : Ioo 0 (t / ((m : ℝ) + 2)) ⊆ Ioo 0 t := fun u hu ↦
        ⟨hu.1, hu.2.trans_le (div_le_self ht0.le hm_ge)⟩
      dsimp [F]
      rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hterm_eq]
    rw [← lintegral_tsum hFm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun u ⟨hu0, hut⟩ ↦ ?_
    have hpt_sum : ∑' m : ℕ, F m u = ψ u * (ENNReal.ofReal (t ^ (-α)) *
        ∑' m : ℕ, if (m : ℝ) + 2 < t / u then
          ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0) := by
      have hF_rw : ∀ m : ℕ, F m u = (ψ u * ENNReal.ofReal (t ^ (-α))) *
          (if (m : ℝ) + 2 < t / u then
            ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0) := fun m ↦ by
        dsimp [F]
        have hiff : u ∈ Ioo 0 (t / ((m : ℝ) + 2)) ↔ (m : ℝ) + 2 < t / u := by
          rw [mem_Ioo, and_iff_right hu0, lt_div_iff₀ (by positivity), lt_div_iff₀ hu0, mul_comm]
        by_cases hm : u ∈ Ioo 0 (t / ((m : ℝ) + 2))
        · simp only [hm, indicator_of_mem, hiff.1 hm, ↓reduceIte,
            ENNReal.ofReal_mul (by positivity : 0 ≤ ((m : ℝ) + 2) ^ α / ((m : ℝ) + 1))]; ring
        · have hnot : ¬ ((m : ℝ) + 2 < t / u) := fun h ↦ hm (hiff.2 h)
          simp [hm, hnot]
      simp_rw [hF_rw, ENNReal.tsum_mul_left, mul_assoc]
    rw [hpt_sum, mul_left_comm (ENNReal.ofReal (4 * t))]
    refine mul_le_mul_right ?_ (ψ u)
    calc ENNReal.ofReal (t ^ (-α)) *
            (∑' m : ℕ, if (m : ℝ) + 2 < t / u then
              ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1)) else 0)
        ≤ ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (4 * (t / u) ^ α) :=
          mul_le_mul_right (tsum_rpow_div_le_four_mul_rpow hα_lo hα1 (div_pos ht0 hu0)) _
      _ = ENNReal.ofReal (4 * u ^ (-α)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow ht0.le hu0.le]
          congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg hu0.le, Real.rpow_neg ht0.le]
          have ht_pow : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht0 α).ne'
          field_simp [ht_pow]
      _ ≤ ENNReal.ofReal (4 * t) * ENNReal.ofReal (u ^ (-1 - α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hut_div : 1 ≤ t * u⁻¹ := (one_le_div hu0).2 hut.le
          have hu_rpow : u⁻¹ * u ^ (-α) = u ^ (-1 - α) := by
            rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0, show -1 + -α = -1 - α by ring]
          calc 4 * u ^ (-α) ≤ 4 * ((t * u⁻¹) * u ^ (-α)) :=
                mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (Real.rpow_nonneg hu0.le _) hut_div) (by norm_num)
            _ = 4 * t * u ^ (-1 - α) := by rw [← hu_rpow]; ring
  have hcomb : ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ψ t ≤
      ENNReal.ofReal (5 * t) * ∫⁻ s in Ioo 0 t, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume := by
    calc ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ψ t
        ≤ ∑' m : ℕ,
            ((∫⁻ s in J m, ENNReal.ofReal t * (ψ s * ENNReal.ofReal (s ^ (-1 - α))) ∂volume) +
              ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
                ∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume) :=
          hlhs.trans_le (tsum_le_tsum hpiece)
      _ = ENNReal.ofReal t * (∫⁻ s in Ioo 0 t, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume) +
            ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ α / ((m : ℝ) + 1) * t ^ (-α)) *
              ∫⁻ u in Ioo 0 (t / ((m : ℝ) + 2)), ψ u ∂volume := by rw [tsum_add, hsum1]
      _ ≤ (ENNReal.ofReal t + ENNReal.ofReal (4 * t)) *
            ∫⁻ s in Ioo 0 t, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume := by
          rw [add_mul]; exact add_le_add_right hsum2 _
      _ = ENNReal.ofReal (5 * t) *
            ∫⁻ s in Ioo 0 t, ψ s * ENNReal.ofReal (s ^ (-1 - α)) ∂volume := by
          rw [← ENNReal.ofReal_add ht0.le (by positivity)]; congr 2; ring
  have h1a : 0 < 1 - α := by linarith
  have hinv : ENNReal.ofReal ((1 - α) * t ^ (α - 1)) *
      ENNReal.ofReal (t ^ (1 - α) / (1 - α)) = 1 := by
    rw [← ENNReal.ofReal_mul (mul_nonneg h1a.le (Real.rpow_nonneg ht0.le _))]
    have hprod : t ^ (α - 1) * t ^ (1 - α) = 1 := by
      rw [← Real.rpow_add ht0, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
    rw [show (1 - α) * t ^ (α - 1) * (t ^ (1 - α) / (1 - α)) =
      (t ^ (α - 1) * t ^ (1 - α)) * ((1 - α) / (1 - α)) by ring,
      hprod, div_self h1a.ne', one_mul, ENNReal.ofReal_one]
  have hmul := mul_le_mul_right hcomb (ENNReal.ofReal ((1 - α) * t ^ (α - 1)))
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg h1a.le (Real.rpow_nonneg ht0.le _))] at hmul
  refine hmul.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (lintegral_mono_set (Ioo_subset_Ioo_right htL.le)))
  have ht_rpow : t ^ (α - 1) * t = t ^ α := by
    rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
  calc (1 - α) * t ^ (α - 1) * (5 * t) = 5 * (1 - α) * (t ^ (α - 1) * t) := by ring
    _ = 5 * (1 - α) * t ^ α := by rw [ht_rpow]
    _ ≤ 5 * (1 - α) * L ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le htL.le hα0.le) (by linarith)

/-- Polar coordinate representation of lower Lebesgue integrals on `ball 0 L` (`1 ≤ n`). -/
private lemma setLIntegral_ball_zero_polar {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) L, G z ∂volume =
      ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ t in Ioo (0 : ℝ) L, ENNReal.ofReal (t ^ (n - 1)) * G (t • ω.1) ∂volume)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 (by omega)
  let H : E → ℝ≥0∞ := (Metric.ball (0 : E) L).indicator G
  have hHm : Measurable H := hGm.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hHm, hdim]
  refine lintegral_congr fun ω ↦ ?_
  have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht0 : 0 < t
  · have hmem_ball : t • ω.1 ∈ Metric.ball (0 : E) L ↔ t < L := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le, hω, mul_one]
    by_cases htL : t < L
    · have hIoo : t ∈ Ioo 0 L := ⟨ht0, htL⟩
      simp [H, ht0, hIoo, hmem_ball.2 htL]
    · have hnotIoo : t ∉ Ioo 0 L := fun h ↦ htL h.2
      have hnotB : t • ω.1 ∉ Metric.ball (0 : E) L := fun h ↦ htL (hmem_ball.1 h)
      simp [H, ht0, hnotIoo, hnotB]
  · have hnotIoo : t ∉ Ioo 0 L := fun h ↦ ht0 h.1
    simp [ht0, hnotIoo]

/-- **Double-integral Bourgain–Brezis–Mironescu bound on bounded convex sets.** For `1 ≤ n`,
`0 < α < 1`, any measurable convex set `U ⊆ ℝⁿ` satisfying `∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < 2 * R`
(`0 < R`), and any Borel measurable `f : ℝⁿ → ℝ`, `∫_U ∫_U |f x - f y| dy dx` is at most
`5 * 2^(n + 1) * (1 - α) * R^(n + α)` times `∫_U ∫_U |f x - f y| / |x - y|^(n + α) dy dx`. -/
theorem setLIntegral_convex_prod_enorm_sub_le_bbm {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUm : MeasurableSet U) (hUconv : Convex ℝ U) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < 2 * R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) :
    ∫⁻ x in U, ∫⁻ y in U, ‖f x - f y‖ₑ ∂volume ∂volume ≤
      ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  let Φ := ballDiffIntegral U f
  have hΦm : Measurable Φ := measurable_ballDiffIntegral hUm hf
  have hna_pos : 0 < (n : ℝ) + α := by positivity
  have hlhs_eq : ∫⁻ x in U, ∫⁻ y in U, ‖f x - f y‖ₑ ∂volume ∂volume =
      ∫⁻ z in Metric.ball 0 (2 * R), Φ z ∂volume := by
    simpa using setLIntegral_convex_prod_eq_ballDiffIntegral hUm hdiam hf
      (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞))
  have hrhs_eq : ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
      ∫⁻ z in Metric.ball 0 (2 * R), Φ z * ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + α))) ∂volume := by
    have hcongr : ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
        ∫⁻ x in U, ∫⁻ y in U,
          ‖f x - f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) + α))) ∂volume ∂volume :=
      setLIntegral_congr_fun hUm fun x _ ↦
        setLIntegral_congr_fun hUm fun y _ ↦ ofReal_abs_sub_div_rpow_eq (norm_nonneg _) hna_pos
    exact hcongr.trans (setLIntegral_convex_prod_eq_ballDiffIntegral hUm hdiam hf
      (w := fun d : ℝ ↦ ENNReal.ofReal (d ^ (-((n : ℝ) + α))))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)))
  rw [hlhs_eq, hrhs_eq]
  have hΦ_mul_m : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      Φ z * ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + α))) :=
    hΦm.mul (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _))
  rcases lt_or_ge α (1 / 2) with hα_sm | hα_lg
  · rw [← lintegral_const_mul _ hΦ_mul_m]
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · have hΦ0 : Φ 0 = 0 := by
        dsimp [Φ, ballDiffIntegral]
        refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
        by_cases hx : x ∈ U <;> simp [hx]
      simp [hΦ0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hz_lt : ‖z‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hz
      have h1a_pos : 0 < 1 - α := by linarith
      have h1_le : (1 : ℝ) ≤ 5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α) *
          ‖z‖ ^ (-((n : ℝ) + α)) := by
        have h1a : 1 ≤ 2 * (1 - α) := by linarith
        have hz_le : 1 ≤ (2 * R) ^ ((n : ℝ) + α) * ‖z‖ ^ (-((n : ℝ) + α)) := by
          have := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hz_pos.le hz_lt.le hna_pos.le)
            (Real.rpow_nonneg hz_pos.le (-((n : ℝ) + α)))
          rwa [← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero] at this
        have h2R_le : (2 * R) ^ ((n : ℝ) + α) ≤ (2 : ℝ) ^ (n + 1) * R ^ ((n : ℝ) + α) := by
          rw [Real.mul_rpow two_pos.le hR.le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
          rw [← Real.rpow_natCast 2 (n + 1), Nat.cast_add, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        calc (1 : ℝ) ≤ (2 * (1 - α)) * ((2 * R) ^ ((n : ℝ) + α) * ‖z‖ ^ (-((n : ℝ) + α))) :=
              one_le_mul_of_one_le_of_one_le h1a hz_le
          _ ≤ (5 * (1 - α)) *
                (((2 : ℝ) ^ (n + 1) * R ^ ((n : ℝ) + α)) * ‖z‖ ^ (-((n : ℝ) + α))) := by
              gcongr; linarith
          _ = 5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α) * ‖z‖ ^ (-((n : ℝ) + α)) := by ring
      have hc_nn : 0 ≤ 5 * (2 : ℝ) ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) h1a_pos.le)
          (Real.rpow_nonneg hR.le _)
      calc Φ z = 1 * Φ z := (one_mul _).symm
        _ ≤ ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α) *
              ‖z‖ ^ (-((n : ℝ) + α))) * Φ z :=
            mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h1_le) _
        _ = ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) *
              (Φ z * ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + α)))) := by
            rw [ENNReal.ofReal_mul hc_nn]; ring
  · have h2R : 0 < 2 * R := by positivity
    rw [setLIntegral_ball_zero_polar hn (2 * R) hΦm,
      setLIntegral_ball_zero_polar hn (2 * R) hΦ_mul_m]
    have hsphere_m : Measurable fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫⁻ t in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (t ^ (n - 1)) *
          (Φ (t • ω.1) * ENNReal.ofReal (‖t • ω.1‖ ^ (-((n : ℝ) + α)))) ∂volume := by
      have hm : Measurable fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          ENNReal.ofReal (p.2 ^ (n - 1)) *
            (Φ (p.2 • p.1.1) * ENNReal.ofReal (‖p.2 • p.1.1‖ ^ (-((n : ℝ) + α)))) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
          ((hΦm.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))).mul
            (ENNReal.measurable_ofReal.comp
              (((measurable_snd.smul
                (measurable_subtype_coe.comp measurable_fst)).norm).pow_const _)))
      exact hm.lintegral_prod_right'
    rw [← lintegral_const_mul _ hsphere_m]
    refine lintegral_mono fun ω ↦ ?_
    have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
    have hψm : Measurable fun t : ℝ ↦ Φ (t • ω.1) :=
      hΦm.comp (measurable_id.smul_const ω.1)
    have hψ_add : ∀ {a b : ℝ}, 0 < a → 0 < b → Φ ((a + b) • ω.1) ≤ Φ (a • ω.1) + Φ (b • ω.1) :=
      fun ha hb ↦ ballDiffIntegral_smul_add_le hUm hUconv ω.1 hf ha hb
    set I_ω : ℝ≥0∞ := ∫⁻ s in Ioo 0 (2 * R),
      Φ (s • ω.1) * ENNReal.ofReal (s ^ (-1 - α)) ∂volume
    have hI_eq : ∫⁻ t in Ioo 0 (2 * R),
        ENNReal.ofReal (t ^ (n - 1)) *
          (Φ (t • ω.1) * ENNReal.ofReal (‖t • ω.1‖ ^ (-((n : ℝ) + α)))) ∂volume = I_ω :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, _⟩ ↦ by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hω, mul_one, mul_left_comm,
          ← ENNReal.ofReal_mul (pow_nonneg ht0.le _), ← Real.rpow_natCast t (n - 1),
          ← Real.rpow_add ht0]
        congr 3; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hI_eq]
    calc ∫⁻ t in Ioo 0 (2 * R), ENNReal.ofReal (t ^ (n - 1)) * Φ (t • ω.1) ∂volume
        ≤ ∫⁻ t in Ioo 0 (2 * R), ENNReal.ofReal (t ^ (n - 1)) *
            (ENNReal.ofReal (5 * (1 - α) * (2 * R) ^ α) * I_ω) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun t ⟨ht0, ht2R⟩ ↦
            mul_le_mul_right (oneDimSubadditiveProfile_le hψm hψ_add hα_lg hα1 ht0 ht2R) _
      _ = (∫⁻ t in Ioo 0 (2 * R), ENNReal.ofReal (t ^ (n - 1)) ∂volume) *
            (ENNReal.ofReal (5 * (1 - α) * (2 * R) ^ α) * I_ω) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      _ ≤ ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) * I_ω := by
          have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
          rw [TauCeti.lintegral_ofReal_pow_Ioo (n - 1) h2R.le, Nat.sub_add_cancel hn,
            hn_sub, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) I_ω
          have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hpow_eq : (2 * R) ^ n * (2 * R) ^ α =
              (2 : ℝ) ^ ((n : ℝ) + α) * R ^ ((n : ℝ) + α) := by
            rw [← Real.rpow_natCast (2 * R) n, ← Real.rpow_add h2R, Real.mul_rpow two_pos.le hR.le]
          have h2_le : (2 : ℝ) ^ ((n : ℝ) + α) ≤ (2 : ℝ) ^ (n + 1) := by
            rw [← Real.rpow_natCast 2 (n + 1), Nat.cast_add, Nat.cast_one]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          calc (2 * R) ^ n / (n : ℝ) * (5 * (1 - α) * (2 * R) ^ α)
              ≤ (2 * R) ^ n / 1 * (5 * (1 - α) * (2 * R) ^ α) := by gcongr
            _ = 5 * (1 - α) * ((2 * R) ^ n * (2 * R) ^ α) := by ring
            _ = 5 * (1 - α) * ((2 : ℝ) ^ ((n : ℝ) + α) * R ^ ((n : ℝ) + α)) := by rw [hpow_eq]
            _ ≤ 5 * (1 - α) * ((2 : ℝ) ^ (n + 1) * R ^ ((n : ℝ) + α)) := by gcongr
            _ = 5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α) := by ring

private lemma setLAverage_convex_sub_setAverage_le_of_bbm {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUm : MeasurableSet U) (hUconv : Convex ℝ U) (hU0 : volume U ≠ 0)
    {R : ℝ} (hR : 0 < R) (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < 2 * R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f U volume) :
    ⨍⁻ x in U, ‖f x - ⨍ y in U, f y ∂volume‖ₑ ∂volume ≤
      (volume U)⁻¹ * ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) *
        ⨍⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  have hf_ind : AEStronglyMeasurable (U.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hUm).2 hf.1
  let g : EuclideanSpace ℝ (Fin n) → ℝ := hf_ind.mk (U.indicator f)
  have hgm : Measurable g := hf_ind.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[volume.restrict U] g := by
    have h1 : (U.indicator f) =ᵐ[volume.restrict U] g := ae_restrict_of_ae hf_ind.ae_eq_mk
    have h0 : f =ᵐ[volume.restrict U] U.indicator f :=
      (ae_restrict_mem hUm).mono fun x hx ↦ (indicator_of_mem hx f).symm
    exact h0.trans h1
  have havg_eq : ⨍ y in U, f y ∂volume = ⨍ y in U, g y ∂volume := average_congr hfg_ae
  have hlhs_congr : ⨍⁻ x in U, ‖f x - ⨍ y in U, f y ∂volume‖ₑ ∂volume =
      ⨍⁻ x in U, ‖g x - ⨍ y in U, g y ∂volume‖ₑ ∂volume := by
    rw [havg_eq]; exact laverage_congr (hfg_ae.mono fun x hx ↦ by dsimp; rw [hx])
  have hrhs_congr : ⨍⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
      ⨍⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume :=
    laverage_congr (hfg_ae.mono fun x hx ↦ lintegral_congr_ae
      (hfg_ae.mono fun y hy ↦ by dsimp; rw [hx, hy]))
  rw [hlhs_congr, hrhs_congr]
  have hstep1 := TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
    (μ := volume) (s := U) hgm.aestronglyMeasurable
  calc ⨍⁻ x in U, ‖g x - ⨍ y in U, g y ∂volume‖ₑ ∂volume
      ≤ ⨍⁻ x in U, ⨍⁻ y in U, ‖g x - g y‖ₑ ∂volume ∂volume := hstep1
    _ = (volume U)⁻¹ * ((volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U, ‖g x - g y‖ₑ ∂volume ∂volume) := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
        congr 1; rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hU0)]
        refine setLIntegral_congr_fun hUm fun x _ ↦ by rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    _ ≤ (volume U)⁻¹ * ((volume U)⁻¹ *
          (ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) *
            ∫⁻ x in U, ∫⁻ y in U,
              ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume)) := by
        gcongr; exact setLIntegral_convex_prod_enorm_sub_le_bbm hn hα0 hα1 hUm hUconv hR hdiam hgm
    _ = (volume U)⁻¹ * ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) *
          ⨍⁻ x in U, ∫⁻ y in U,
            ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul]; ring

private def bbm11Const (n : ℕ) : ℝ :=
  5 * 2 ^ (n + 1) / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

private lemma bbm11Const_pos (n : ℕ) : 0 < bbm11Const n := by
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact div_pos (by positivity) hω

private lemma setLAverage_ball_sub_setAverage_le_bbm11Const {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (Metric.ball x₀ R) volume) :
    ⨍⁻ x in Metric.ball x₀ R, ‖f x - ⨍ y in Metric.ball x₀ R, f y ∂volume‖ₑ ∂volume ≤
      ENNReal.ofReal (bbm11Const n * (1 - α) * R ^ α) *
        ⨍⁻ x in Metric.ball x₀ R, ∫⁻ y in Metric.ball x₀ R,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin_pos : 0 < finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 hfin_pos
  let B := Metric.ball x₀ R
  have hdiam : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ < 2 * R := fun x hx y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hx hy
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ < 2 * R := by linarith
  have hcore := setLAverage_convex_sub_setAverage_le_of_bbm hn hα0 hα1 measurableSet_ball
    (convex_ball x₀ R) (measure_ball_pos volume x₀ hR).ne' hR hdiam hf
  set ω_n : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hvolB : volume B = ENNReal.ofReal (ω_n * R ^ n) := by
    rw [Measure.addHaar_ball volume x₀ hR.le, finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hconst : (volume B)⁻¹ * ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) =
      ENNReal.ofReal (bbm11Const n * (1 - α) * R ^ α) := by
    rw [hvolB, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change (ω_n * R ^ n)⁻¹ * (5 * 2 ^ (n + 1) * (1 - α) * R ^ ((n : ℝ) + α)) =
      (5 * 2 ^ (n + 1) / ω_n) * (1 - α) * R ^ α
    rw [Real.rpow_add hR, Real.rpow_natCast]
    have hRn : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
    field_simp [hω_pos.ne', hRn]
  rwa [hconst] at hcore

/-- **Localized `(1, 1)` Bourgain–Brezis–Mironescu fractional Poincaré inequality on Euclidean
balls.** For `1 ≤ n`, there exists a purely dimensional constant `c_n > 0` such that for all
`0 < α < 1`, every ball `ball x₀ R` (`0 < R`), and every integrable function `f` on `ball x₀ R`,
the `L¹` mean oscillation of `f` on `ball x₀ R` is bounded by `c_n * (1 - α) * R ^ α` times the
localized fractional seminorm on `ball x₀ R`. -/
theorem exists_setLAverage_ball_sub_setAverage_le_bbm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (Metric.ball x₀ R) volume →
        ⨍⁻ x in Metric.ball x₀ R, ‖f x - ⨍ y in Metric.ball x₀ R, f y ∂volume‖ₑ ∂volume ≤
          ENNReal.ofReal (c_n * (1 - α) * R ^ α) *
            ⨍⁻ x in Metric.ball x₀ R, ∫⁻ y in Metric.ball x₀ R,
              ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume :=
  ⟨bbm11Const n, bbm11Const_pos n, fun _ hα0 hα1 x₀ _ hR _ hf ↦
    setLAverage_ball_sub_setAverage_le_bbm11Const hn hα0 hα1 x₀ hR hf⟩

/-- **Localized `(1, 1)` Bourgain–Brezis–Mironescu fractional Poincaré inequality on Euclidean open
cubes.** For `1 ≤ n`, there exists a purely dimensional constant `c_n > 0` such that for all
`0 < α < 1`, every open cube `openCube c R` (`0 < R`, side length `2 * R`), and every integrable
function `f` on `openCube c R`, the `L¹` mean oscillation of `f` on `openCube c R` is bounded by
`c_n * (1 - α) * (2 * R) ^ α` times the localized fractional seminorm on `openCube c R`. -/
theorem exists_setLAverage_openCube_sub_setAverage_le_bbm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (c : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (MeasureTheory.openCube c R : Set (EuclideanSpace ℝ (Fin n))) volume →
        ⨍⁻ x in (MeasureTheory.openCube c R : Set _),
            ‖f x - ⨍ y in (MeasureTheory.openCube c R : Set _), f y ∂volume‖ₑ ∂volume ≤
          ENNReal.ofReal (c_n * (1 - α) * (2 * R) ^ α) *
            ⨍⁻ x in (MeasureTheory.openCube c R : Set _),
              ∫⁻ y in (MeasureTheory.openCube c R : Set _),
                ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨5 * 2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1), by positivity, fun α hα0 hα1 c R hR f hf ↦ ?_⟩
  let Q : Set (EuclideanSpace ℝ (Fin n)) := MeasureTheory.openCube c R
  have hQ0 : volume Q ≠ 0 := by
    dsimp [Q]; rw [MeasureTheory.volume_openCube c hR]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hdiam : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ < 2 * (Real.sqrt n * R) := fun x hx y hy ↦ by
    simpa only [dist_eq_norm, mul_assoc] using MeasureTheory.dist_lt_of_mem_openCube hx hy
  have hcore := setLAverage_convex_sub_setAverage_le_of_bbm hn hα0 hα1
    (MeasureTheory.openCube c R).isOpen.measurableSet (MeasureTheory.convex_openCube c R)
    hQ0 (mul_pos (Real.sqrt_pos.2 (by positivity)) hR) hdiam hf
  refine hcore.trans (mul_le_mul' ?_ le_rfl)
  rw [MeasureTheory.volume_openCube c hR, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn_ge : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hsqrt_le : (Real.sqrt n) ^ ((n : ℝ) + α) ≤ (Real.sqrt n) ^ (n + 1) := by
    rw [← Real.rpow_natCast (Real.sqrt n) (n + 1), Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge (by linarith)
  have h2R_eq : (2 * R) ^ (n : ℝ) * (2 * R) ^ α = (2 * R) ^ ((n : ℝ) + α) := by
    rw [← Real.rpow_add (by positivity)]
  calc ((2 * R) ^ n)⁻¹ * (5 * 2 ^ (n + 1) * (1 - α) * (Real.sqrt n * R) ^ ((n : ℝ) + α))
      = ((2 * R) ^ n)⁻¹ *
          (5 * 2 ^ (n + 1) * (1 - α) * ((Real.sqrt n) ^ ((n : ℝ) + α) * R ^ ((n : ℝ) + α))) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg n) hR.le]
    _ ≤ ((2 * R) ^ n)⁻¹ *
          (5 * 2 ^ (n + 1) * (1 - α) * ((Real.sqrt n) ^ (n + 1) * (2 * R) ^ ((n : ℝ) + α))) := by
        have hR_le : R ^ ((n : ℝ) + α) ≤ (2 * R) ^ ((n : ℝ) + α) :=
          Real.rpow_le_rpow hR.le (by linarith) (by positivity)
        gcongr
    _ = 5 * 2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * (1 - α) * (2 * R) ^ α := by
        rw [← h2R_eq, ← Real.rpow_natCast (2 * R) n]
        have h2Rn : (2 * R) ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp [h2Rn]

end BBM11

/-! ### 3. Gradient Upper Bound on the Localized Fractional BBM Seminorm -/

section GradientBound

/-- **Gradient domination of the localized Bourgain–Brezis–Mironescu fractional seminorm.** For
`1 ≤ n`, there exists a purely dimensional constant `c_n > 0` such that for every `0 < α < 1`,
every ball `ball x₀ R` (`0 < R`), and every `C¹` function `f : ℝⁿ → ℝ`, `(1 - α) * R ^ α` times the
localized fractional seminorm on `ball x₀ R` is bounded by `c_n * R` times the ball average of
`‖gradient f‖ₑ`. -/
theorem exists_bbm_seminorm_ball_le_setLAverage_gradient {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ 1 f →
        ENNReal.ofReal ((1 - α) * R ^ α) *
            ⨍⁻ x in Metric.ball x₀ R, ∫⁻ y in Metric.ball x₀ R,
              ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume ≤
          ENNReal.ofReal (c_n * R) *
            ⨍⁻ x in Metric.ball x₀ R, ‖gradient f x‖ₑ ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin_pos : 0 < finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 hfin_pos
  set ω_n : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨2 * (n : ℝ) * ω_n, by positivity, fun α hα0 hα1 x₀ R hR f hf ↦ ?_⟩
  let B := Metric.ball x₀ R
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgm : Measurable (fun u : E ↦ ‖gradient f u‖ₑ) :=
    (TauCeti.measurable_gradient (f := f)).eNorm
  have hna_pos : 0 < (n : ℝ) + α := by positivity
  have hinc : ∀ x y : E, x ≠ y →
      ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ≤
        (∫⁻ s in Ioo (1 / 2 : ℝ) 1,
            ‖gradient f (y + s • (x - y))‖ₑ *
              ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ) - α)) ∂volume) +
          (∫⁻ t in Ioo (1 / 2 : ℝ) 1,
            ‖gradient f (x + t • (y - x))‖ₑ *
              ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ) - α)) ∂volume) := fun x y hxy ↦ by
    have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hseg := TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply (u := f) x (y - x)
      (fun t _ ↦ hdiff (x + t • (y - x)))
    rw [add_sub_cancel, eNorm_sub_rev] at hseg
    have hpt_grad : ∀ t : ℝ, ‖fderiv ℝ f (x + t • (y - x)) (y - x)‖ₑ ≤
        ‖gradient f (x + t • (y - x))‖ₑ * ‖x - y‖ₑ := fun t ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        TauCeti.norm_gradient_eq_norm_fderiv, norm_sub_rev]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
    have hm_xy : Measurable fun t : ℝ ↦ ‖gradient f (x + t • (y - x))‖ₑ :=
      hgm.comp (measurable_const.add (measurable_id.smul_const _))
    have hm_yx : Measurable fun s : ℝ ↦ ‖gradient f (y + s • (x - y))‖ₑ :=
      hgm.comp (measurable_const.add (measurable_id.smul_const _))
    have hseg2 : ‖f x - f y‖ₑ ≤ ‖x - y‖ₑ *
        ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient f (x + t • (y - x))‖ₑ ∂volume := by
      calc ‖f x - f y‖ₑ
          ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖gradient f (x + t • (y - x))‖ₑ * ‖x - y‖ₑ ∂volume :=
            hseg.trans (setLIntegral_mono' measurableSet_Icc fun t _ ↦ hpt_grad t)
        _ = ‖x - y‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient f (x + t • (y - x))‖ₑ ∂volume := by
            rw [setLIntegral_congr Ioo_ae_eq_Icc.symm, lintegral_mul_const _ hm_xy, mul_comm]
    have hsplit_Ioo : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
      have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 ⊆ Ioo 0 1 := by
        rintro t (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd2 : Ioo (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) ⊆ {1 / 2} := by
        rintro t ⟨⟨ht0, ht1⟩, hnot⟩
        rw [mem_union, mem_Ioo, mem_Ioo, not_or] at hnot
        rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
        · exact (hnot.1 ⟨ht0, hlt⟩).elim
        · exact mem_singleton _
        · exact (hnot.2 ⟨hgt, ht1⟩).elim
      exact ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty],
        measure_mono_null hd2 (measure_singleton _)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
      Set.disjoint_iff.2 fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    have hhalf_swap : ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ‖gradient f (x + t • (y - x))‖ₑ ∂volume =
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ‖gradient f (y + s • (x - y))‖ₑ ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_sub_left_eq_self _ (1 : ℝ)]
      refine lintegral_congr fun s ↦ ?_
      have hiff : 1 - s ∈ Ioo (0 : ℝ) (1 / 2) ↔ s ∈ Ioo (1 / 2) 1 := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hpt_eq : x + (1 - s) • (y - x) = y + s • (x - y) := by module
      by_cases hs : s ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem (hiff.2 hs), indicator_of_mem hs, hpt_eq]
      · rw [indicator_of_notMem (fun h ↦ hs (hiff.1 h)), indicator_of_notMem hs]
    rw [ofReal_abs_sub_div_rpow_eq hd_pos.le hna_pos]
    have hmul_ker : ‖x - y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) + α))) =
        ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ) - α)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hd_pos.le]
      congr 1
      have h1 : (‖x - y‖ : ℝ) = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc ‖x - y‖ * ‖x - y‖ ^ (-((n : ℝ) + α))
          = ‖x - y‖ ^ (1 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + α)) := by rw [← h1]
        _ = ‖x - y‖ ^ (1 - (n : ℝ) - α) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc ‖f x - f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) + α)))
        ≤ (‖x - y‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient f (x + t • (y - x))‖ₑ ∂volume) *
            ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) + α))) := mul_le_mul_left hseg2 _
      _ = ((∫⁻ s in Ioo (1 / 2 : ℝ) 1, ‖gradient f (y + s • (x - y))‖ₑ ∂volume) +
            (∫⁻ t in Ioo (1 / 2 : ℝ) 1, ‖gradient f (x + t • (y - x))‖ₑ ∂volume)) *
            ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ) - α)) := by
          rw [mul_right_comm, hmul_ker, ← setLIntegral_congr hsplit_Ioo,
            lintegral_union measurableSet_Ioo hdisj, hhalf_swap, mul_comm]
      _ = _ := by rw [add_mul, lintegral_mul_const _ hm_yx, lintegral_mul_const _ hm_xy]
  let H_half : ℝ → E → E → ℝ≥0∞ := fun t x y ↦
    if x = y then 0
    else ‖gradient f (x + t • (y - x))‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ) - α))
  have hH_meas : Measurable fun p : ℝ × E × E ↦ H_half p.1 p.2.1 p.2.2 := by
    have hdiag : MeasurableSet {p : ℝ × E × E | p.2.1 = p.2.2} :=
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet
    refine Measurable.ite hdiag measurable_const ?_
    exact (hgm.comp ((measurable_fst.comp measurable_snd).add
      (measurable_fst.smul ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd))))).mul
      (ENNReal.measurable_ofReal.comp (((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)).norm.pow_const _))
  have hdouble_le : ∫⁻ x in B, ∫⁻ y in B,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume ≤
      2 * ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
        ∫⁻ x in B, ∫⁻ y in B, H_half t x y ∂volume ∂volume ∂volume := by
    have hpt_xy : ∀ x ∈ B, ∀ y ∈ B,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ≤
          (∫⁻ s in Ioo (1 / 2 : ℝ) 1, H_half s y x ∂volume) +
            (∫⁻ t in Ioo (1 / 2 : ℝ) 1, H_half t x y ∂volume) := fun x _ y _ ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · refine (hinc x y hxy).trans_eq ?_
        congr 1
        · exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            simp [H_half, hxy.symm, norm_sub_rev]
        · exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [H_half, hxy]
    have hm1 : ∀ x, Measurable fun y ↦ ∫⁻ s in Ioo (1 / 2 : ℝ) 1, H_half s y x ∂volume := fun x ↦
      (hH_meas.comp (measurable_fst.prodMk
        (measurable_snd.prodMk (measurable_const (a := x))))).lintegral_prod_left'
    have hm2 : Measurable fun x ↦
        ∫⁻ y in B, ∫⁻ s in Ioo (1 / 2 : ℝ) 1, H_half s y x ∂volume ∂volume :=
      ((hH_meas.comp (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_snd)))).lintegral_prod_left').lintegral_prod_right'
    have hswap_xy : ∫⁻ x in B, ∫⁻ y in B,
          (∫⁻ s in Ioo (1 / 2 : ℝ) 1, H_half s y x ∂volume) ∂volume ∂volume =
        ∫⁻ x in B, ∫⁻ y in B,
          (∫⁻ t in Ioo (1 / 2 : ℝ) 1, H_half t x y ∂volume) ∂volume ∂volume :=
      lintegral_lintegral_swap
        ((hH_meas.comp (measurable_fst.prodMk
          ((measurable_snd.comp measurable_snd).prodMk
            (measurable_fst.comp measurable_snd)))).lintegral_prod_left').aemeasurable
    have hswap_t : ∫⁻ x in B, ∫⁻ y in B,
          (∫⁻ t in Ioo (1 / 2 : ℝ) 1, H_half t x y ∂volume) ∂volume ∂volume =
        ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
          ∫⁻ x in B, ∫⁻ y in B, H_half t x y ∂volume ∂volume ∂volume := by
      calc ∫⁻ x in B, ∫⁻ y in B,
              (∫⁻ t in Ioo (1 / 2 : ℝ) 1, H_half t x y ∂volume) ∂volume ∂volume
          = ∫⁻ x in B, ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
              ∫⁻ y in B, H_half t x y ∂volume ∂volume ∂volume :=
            setLIntegral_congr_fun measurableSet_ball fun x _ ↦
              lintegral_lintegral_swap (hH_meas.comp (measurable_snd.prodMk
                ((measurable_const (a := x)).prodMk measurable_fst))).aemeasurable
        _ = _ := lintegral_lintegral_swap
            ((hH_meas.comp ((measurable_snd.comp measurable_fst).prodMk
              ((measurable_fst.comp measurable_fst).prodMk
                measurable_snd))).lintegral_prod_right').aemeasurable
    calc ∫⁻ x in B, ∫⁻ y in B,
            ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume
        ≤ ∫⁻ x in B, ((∫⁻ y in B, ∫⁻ s in Ioo (1 / 2 : ℝ) 1, H_half s y x ∂volume ∂volume) +
            (∫⁻ y in B, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, H_half t x y ∂volume ∂volume)) ∂volume :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦
            (setLIntegral_mono' measurableSet_ball (hpt_xy x hx)).trans_eq
              (lintegral_add_left (hm1 x) _)
      _ = 2 * ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
            ∫⁻ x in B, ∫⁻ y in B, H_half t x y ∂volume ∂volume ∂volume := by
          rw [lintegral_add_left hm2, hswap_xy, hswap_t, two_mul]
  have hslice : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      ∫⁻ x in B, ∫⁻ y in B, H_half t x y ∂volume ∂volume ≤
        ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
          ∫⁻ u in B, ‖gradient f u‖ₑ ∂volume := fun t ⟨ht_lo, ht1⟩ ↦ by
    have ht0 : 0 < t := by linarith
    have hinner : ∀ x ∈ B, ∫⁻ y in B, H_half t x y ∂volume ≤
        ENNReal.ofReal 2 * ∫⁻ u in B,
          ‖gradient f u‖ₑ * ‖x - u‖ₑ ^ (1 - (n : ℝ) - α) ∂volume := fun x hx ↦ by
      let G_x : E → ℝ≥0∞ := B.indicator fun u ↦
        if x = u then 0 else ‖gradient f u‖ₑ * ENNReal.ofReal (‖x - u‖ ^ (1 - (n : ℝ) - α))
      have hhom_le : ∫⁻ y in B, H_half t x y ∂volume ≤
          ENNReal.ofReal (t ^ ((n : ℝ) + α - 1)) *
            ∫⁻ y, G_x (AffineMap.homothety x t y) ∂volume := by
        rw [← lintegral_indicator measurableSet_ball,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ B
        · by_cases hxy : x = y
          · subst hxy; simp [H_half, G_x, hy]
          · have huB : AffineMap.homothety x t y ∈ B := by
              have hconv := convex_ball x₀ R hx hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
              have heq : (1 - t) • x + t • y = AffineMap.homothety x t y := by
                simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
              rwa [heq] at hconv
            have hhom_eq : AffineMap.homothety x t y = x + t • (y - x) := by
              simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
            have hx_ne_u : x ≠ AffineMap.homothety x t y := fun heq ↦ hxy <| by
              have hsub : t • (y - x) = 0 := by
                rw [hhom_eq, eq_comm] at heq; exact (add_eq_left.1 heq)
              exact (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_left ht0.ne')).symm
            have hnorm_u : ‖x - AffineMap.homothety x t y‖ = t * ‖x - y‖ := by
              rw [hhom_eq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le,
                norm_sub_rev]
            have hrpow_u : ‖x - y‖ ^ (1 - (n : ℝ) - α) =
                t ^ ((n : ℝ) + α - 1) * ‖x - AffineMap.homothety x t y‖ ^ (1 - (n : ℝ) - α) := by
              rw [hnorm_u, Real.mul_rpow ht0.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add ht0,
                show (n : ℝ) + α - 1 + (1 - (n : ℝ) - α) = 0 by ring, Real.rpow_zero, one_mul]
            rw [indicator_of_mem hy]
            dsimp only [H_half, G_x]
            rw [indicator_of_mem huB, ite_eq_right hxy, ite_eq_right hx_ne_u,
              hrpow_u, hhom_eq, ENNReal.ofReal_mul (by positivity)]
            exact le_of_eq (by ring)
        · rw [indicator_of_notMem hy]; exact zero_le
      rw [Measure.lintegral_comp_homothety volume G_x x ht0.ne', finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.2 (pow_pos ht0 n)), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)] at hhom_le
      have ht_bound : t ^ ((n : ℝ) + α - 1) * (t ^ n)⁻¹ ≤ 2 := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0,
          show (n : ℝ) + α - 1 + -(n : ℝ) = α - 1 by ring]
        calc t ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) ht_lo.le (by linarith)
          _ = 2 ^ (1 - α) := by
              rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub]
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      refine hhom_le.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht_bound) ?_)
      rw [lintegral_indicator measurableSet_ball]
      have hnull : (B \ {x} : Set E) =ᵐ[volume] B := by
        rw [ae_eq_set]
        refine ⟨by simp, ?_⟩
        refine measure_mono_null (fun z hz ↦ ?_) (measure_singleton x)
        by_contra hzx
        exact hz.2 ⟨hz.1, hzx⟩
      rw [← setLIntegral_congr hnull, ← setLIntegral_congr hnull]
      refine setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton x))
        fun u ⟨_, hux⟩ ↦ ?_
      have hne : x ≠ u := fun h ↦ hux (mem_singleton_iff.2 h.symm)
      have hnorm_pos : 0 < ‖x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      simp only [hne, ↓reduceIte]
      rw [← ofReal_norm (x - u), ENNReal.ofReal_rpow_of_pos hnorm_pos]
    set κ : ℝ := (1 - α) / (n : ℝ)
    have hκ0 : 0 < κ := div_pos (by linarith) hn_pos
    have hκ1 : κ ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_one hn_pos).2 (by linarith)
    have hexp : (finrank ℝ E : ℝ) * (κ - 1) = 1 - (n : ℝ) - α := by
      rw [finrank_euclideanSpace_fin]; dsimp [κ]; field_simp [hn_pos.ne']; ring
    have hker : ∀ u : E, ∫⁻ x in B, ‖x - u‖ₑ ^ (1 - (n : ℝ) - α) ∂volume ≤
        ENNReal.ofReal (((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) := fun u ↦ by
      have h1 := TauCeti.setLIntegral_enorm_sub_rpow_le (μ := volume) (Ω := B)
        hκ0 hκ1 measurableSet_ball u
      rw [hexp, show B = Metric.ball x₀ R from rfl, Measure.addHaar_ball volume x₀ hR.le,
        finrank_euclideanSpace_fin, ← ofReal_measureReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)] at h1
      have hcongr : ∫⁻ x in B, ‖x - u‖ₑ ^ (1 - (n : ℝ) - α) ∂volume =
          ∫⁻ x in B, ‖u - x‖ₑ ^ (1 - (n : ℝ) - α) ∂volume :=
        setLIntegral_congr_fun measurableSet_ball fun x _ ↦ by rw [eNorm_sub_rev]
      rw [hcongr]
      refine h1.trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hκ0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change κ⁻¹ * ω_n ^ (1 - κ) * (R ^ n * ω_n) ^ κ = (n : ℝ) / (1 - α) * ω_n * R ^ (1 - α)
      rw [Real.mul_rpow (pow_nonneg hR.le n) hω_pos.le, ← Real.rpow_natCast R n,
        ← Real.rpow_mul hR.le]
      have hω_comb : ω_n ^ (1 - κ) * ω_n ^ κ = ω_n := by
        rw [← Real.rpow_add hω_pos, sub_add_cancel, Real.rpow_one]
      have hn_mul : (n : ℝ) * κ = 1 - α := by dsimp [κ]; field_simp [hn_pos.ne']
      have hκ_inv : κ⁻¹ = (n : ℝ) / (1 - α) := by dsimp [κ]; rw [inv_div]
      rw [hn_mul, hκ_inv]
      calc (n : ℝ) / (1 - α) * ω_n ^ (1 - κ) * (R ^ (1 - α) * ω_n ^ κ)
          = (n : ℝ) / (1 - α) * (ω_n ^ (1 - κ) * ω_n ^ κ) * R ^ (1 - α) := by ring
        _ = (n : ℝ) / (1 - α) * ω_n * R ^ (1 - α) := by rw [hω_comb]
    have hprod_meas : Measurable fun p : E × E ↦
        ‖gradient f p.2‖ₑ * ‖p.1 - p.2‖ₑ ^ (1 - (n : ℝ) - α) :=
      (hgm.comp measurable_snd).mul (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
    calc ∫⁻ x in B, ∫⁻ y in B, H_half t x y ∂volume ∂volume
        ≤ ∫⁻ x in B, ENNReal.ofReal 2 *
            (∫⁻ u in B, ‖gradient f u‖ₑ * ‖x - u‖ₑ ^ (1 - (n : ℝ) - α) ∂volume) ∂volume :=
          setLIntegral_mono' measurableSet_ball hinner
      _ = ENNReal.ofReal 2 * ∫⁻ u in B, ‖gradient f u‖ₑ *
            (∫⁻ x in B, ‖x - u‖ₑ ^ (1 - (n : ℝ) - α) ∂volume) ∂volume := by
          rw [lintegral_const_mul _ hprod_meas.lintegral_prod_right',
            lintegral_lintegral_swap hprod_meas.aemeasurable]
          congr 1; refine setLIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
          dsimp only
          exact lintegral_const_mul (‖gradient f u‖ₑ)
            (((measurable_id.sub_const u).eNorm).pow_const (1 - (n : ℝ) - α))
      _ ≤ ENNReal.ofReal 2 * ∫⁻ u in B, ‖gradient f u‖ₑ *
            ENNReal.ofReal (((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) ∂volume := by
          gcongr with u; exact hker u
      _ = ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
            ∫⁻ u in B, ‖gradient f u‖ₑ ∂volume := by
          rw [lintegral_mul_const _ hgm, ← mul_assoc,
            mul_comm (ENNReal.ofReal 2) (∫⁻ u in B, ‖gradient f u‖ₑ ∂volume),
            mul_assoc (∫⁻ u in B, ‖gradient f u‖ₑ ∂volume),
            mul_comm (∫⁻ u in B, ‖gradient f u‖ₑ ∂volume),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  have htot : ∫⁻ x in B, ∫⁻ y in B,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume ≤
      ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
        ∫⁻ u in B, ‖gradient f u‖ₑ ∂volume := by
    calc ∫⁻ x in B, ∫⁻ y in B,
            ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume
        ≤ 2 * ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
            ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
              (∫⁻ u in B, ‖gradient f u‖ₑ ∂volume) ∂volume :=
          hdouble_le.trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hslice) 2)
      _ = 2 * (volume (Ioo (1 / 2 : ℝ) 1) *
            (ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
              ∫⁻ u in B, ‖gradient f u‖ₑ ∂volume)) := by
          rw [setLIntegral_const, mul_comm _ (volume _)]
      _ = ENNReal.ofReal (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α)) *
            ∫⁻ u in B, ‖gradient f u‖ₑ ∂volume := by
          rw [Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← mul_assoc]
          have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
          rw [htwo, one_mul]
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_left_comm _ (volume B)⁻¹, mul_left_comm _ (volume B)⁻¹]
  refine mul_le_mul_right ?_ _
  refine (mul_le_mul_right htot _).trans_eq ?_
  have h1a : 0 < 1 - α := by linarith
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hR_comb : R ^ α * R ^ (1 - α) = R := by
    rw [← Real.rpow_add hR, add_sub_cancel, Real.rpow_one]
  calc (1 - α) * R ^ α * (2 * ((n : ℝ) / (1 - α)) * ω_n * R ^ (1 - α))
      = 2 * ((1 - α) * ((n : ℝ) / (1 - α))) * ω_n * (R ^ α * R ^ (1 - α)) := by ring
    _ = 2 * (n : ℝ) * ω_n * R := by rw [mul_div_cancel₀ _ h1a.ne', hR_comb]

end GradientBound

end Papers.arxiv_2406_13772
