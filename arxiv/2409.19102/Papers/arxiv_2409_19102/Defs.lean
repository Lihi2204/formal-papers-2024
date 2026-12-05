module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Yong, "Weighted Orlicz-Poincaré
   inequalities in product spaces", arXiv:2409.19102v2, https://arxiv.org/abs/2409.19102v2, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129680. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.MixedOrlicz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Preliminaries for Weighted Orlicz–Poincaré Inequalities in Product Spaces

This module formalizes the foundational objects and Section 2 preliminaries of Lucas Yong,
*"Weighted Orlicz-Poincaré inequalities in product spaces"* (`arXiv:2409.19102`,
`main.tex`), stated directly on the canonical `PaperLib`
Orlicz and mixed-Orlicz carriers:

* `Papers.«arxiv-2409.19102».boxSet`, `Papers.«arxiv-2409.19102».rectAverage`: closed product
  rectangles `I × J = [a, b] × [c, d]` and product-measure averages `(ν(I × J))⁻¹ ∫_{I × J} f`.
* `Papers.«arxiv-2409.19102».isYoungFunction_of_even_real_convex`: equivalence between the even
  real-valued Young function definition and `MeasureTheory.IsYoungFunction`.
* `Papers.«arxiv-2409.19102».generalized_minkowski_two_mul`,
  `Papers.«arxiv-2409.19102».generalized_minkowski_sharp`: factor-2 and sharp constant-1
  generalized Minkowski integral inequalities on `eLuxemburgNorm`.
* `Papers.«arxiv-2409.19102».repeated_norm_lp_eq`,
  `Papers.«arxiv-2409.19102».repeated_norm_lp_phi_eq`,
  `Papers.«arxiv-2409.19102».repeated_norm_swap_lp_eq`: iterated `L^{(p₁, p₂)}`, `L^{(p₁, Φ)}`,
  and swapped `L^{(\widehat{s₁, p₂})}` norm identities.
* `Papers.«arxiv-2409.19102».partialDerivX1`, `Papers.«arxiv-2409.19102».partialDerivX2`:
  coordinate partial derivatives and product-measure `AEStronglyMeasurable` lemmas for
  functions Lipschitz on `I × J`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.19102`, Section 2):
* L139–146 (Young function): `MeasureTheory.IsYoungFunction`,
  `Papers.«arxiv-2409.19102».isYoungFunction_of_even_real_convex`.
* L147–159 (Luxemburg gauge norm & Orlicz space): `MeasureTheory.eLuxemburgNorm`,
  `MeasureTheory.MemOrlicz`, `Papers.«arxiv-2409.19102».memOrlicz_box_iff`.
* `\label{lemma:gen_minkowski}` (L163–170):
  `Papers.«arxiv-2409.19102».generalized_minkowski_two_mul`,
  `Papers.«arxiv-2409.19102».generalized_minkowski_sharp`.
* `\label{def:repeated_norm}`, `\label{remark:repeatednorms}`, `\label{def:repeated_norm2}`
  (L174–214): `Papers.«arxiv-2409.19102».repeated_norm_lp_eq`,
  `Papers.«arxiv-2409.19102».repeated_norm_lp_phi_eq`,
  `Papers.«arxiv-2409.19102».repeated_norm_swap_lp_eq`.
-/

public noncomputable section

namespace Papers.arxiv_2409_19102

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section BoxesAndAverages

/-- Closed product rectangle `I × J = [a, b] × [c, d]` in `ℝ × ℝ`. -/
def boxSet (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ Icc c d

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».boxSet`. -/
theorem boxSet_def (a b c d : ℝ) : boxSet a b c d = Icc a b ×ˢ Icc c d := (rfl)

/-- Membership equivalence for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet {a b c d : ℝ} {p : ℝ × ℝ} :
    p ∈ boxSet a b c d ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 ≤ d := by
  simp only [boxSet_def, mem_prod, mem_Icc, and_assoc]

/-- Measurability of `boxSet a b c d`. -/
@[measurability]
theorem measurableSet_boxSet (a b c d : ℝ) : MeasurableSet (boxSet a b c d) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Product of restricted measures equals restriction of the product measure to `boxSet`. -/
theorem prod_restrict_boxSet (ν₁ ν₂ : Measure ℝ) [SFinite ν₁] [SFinite ν₂] (a b c d : ℝ) :
    (ν₁.restrict (Icc a b)).prod (ν₂.restrict (Icc c d)) =
      (ν₁.prod ν₂).restrict (boxSet a b c d) := by
  rw [boxSet_def, Measure.prod_restrict]

/-- Rectangle average `(ν₁(I) * ν₂(J))⁻¹ ∫_{I × J} f(y₁, y₂) d(ν₁ × ν₂)` of `f : ℝ × ℝ → ℝ` on
`boxSet a b c d`. -/
def rectAverage (ν₁ ν₂ : Measure ℝ) (a b c d : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (ν₁.real (Icc a b) * ν₂.real (Icc c d))⁻¹ * ∫ p in boxSet a b c d, f p ∂(ν₁.prod ν₂)

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».rectAverage`. -/
theorem rectAverage_def (ν₁ ν₂ : Measure ℝ) (a b c d : ℝ) (f : ℝ × ℝ → ℝ) :
    rectAverage ν₁ ν₂ a b c d f =
      (ν₁.real (Icc a b) * ν₂.real (Icc c d))⁻¹ *
        ∫ p in boxSet a b c d, f p ∂(ν₁.prod ν₂) := (rfl)

/-- Iterated-integral form of `rectAverage`: `(ν₁[I])⁻¹ ∫_I (ν₂[J])⁻¹ ∫_J f(y₁, y₂) dν₂ dν₁`. -/
theorem rectAverage_eq_iterated {ν₁ ν₂ : Measure ℝ} [SFinite ν₁] [SFinite ν₂] {a b c d : ℝ}
    (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂ : ν₂ (Icc c d) ≠ ⊤) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (boxSet a b c d) (ν₁.prod ν₂)) :
    rectAverage ν₁ ν₂ a b c d f =
      (ν₁.real (Icc a b))⁻¹ *
        ∫ y₁ in Icc a b, (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (y₁, y₂) ∂ν₂ ∂ν₁ := by
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  rw [rectAverage_def, boxSet_def, ← Measure.prod_restrict]
  rw [boxSet_def, IntegrableOn, ← Measure.prod_restrict] at hf
  rw [integral_prod _ hf, mul_inv, mul_assoc]
  congr 1
  simp_rw [← integral_const_mul]

/-- If `f (x₁, x₂) = g x₂` depends only on `x₂`, `rectAverage` reduces to the `J`-average of `g`
whenever `0 < ν₁ (Icc a b) < ∞` and `ν₂ (Icc c d) < ∞`. -/
theorem rectAverage_snd_only {ν₁ ν₂ : Measure ℝ} [SFinite ν₁] [SFinite ν₂] {a b c d : ℝ}
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc c d) ν₂) :
    rectAverage ν₁ ν₂ a b c d (fun p ↦ g p.2) =
      (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, g y₂ ∂ν₂ := by
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2) (boxSet a b c d) (ν₁.prod ν₂) := by
    rw [boxSet_def, IntegrableOn, ← Measure.prod_restrict]
    exact hg.comp_snd (μ := ν₁.restrict (Icc a b))
  rw [rectAverage_eq_iterated hν₁ hν₂ hprod_int]
  have hν₁_pos : 0 < ν₁.real (Icc a b) := ENNReal.toReal_pos hν₁0.ne' hν₁
  simp only [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [← mul_assoc, inv_mul_cancel₀ (by simpa [measureReal_def] using hν₁_pos.ne'), one_mul]

/-- If `f (x₁, x₂) = g x₁` depends only on `x₁`, `rectAverage` reduces to the `I`-average of `g`
whenever `0 < ν₂ (Icc c d) < ∞` and `ν₁ (Icc a b) < ∞`. -/
theorem rectAverage_fst_only {ν₁ ν₂ : Measure ℝ} [SFinite ν₁] [SFinite ν₂] {a b c d : ℝ}
    (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b) ν₁) :
    rectAverage ν₁ ν₂ a b c d (fun p ↦ g p.1) =
      (ν₁.real (Icc a b))⁻¹ * ∫ y₁ in Icc a b, g y₁ ∂ν₁ := by
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1) (boxSet a b c d) (ν₁.prod ν₂) := by
    rw [boxSet_def, IntegrableOn, ← Measure.prod_restrict]
    exact hg.comp_fst (ν := ν₂.restrict (Icc c d))
  rw [rectAverage_eq_iterated hν₁ hν₂ hprod_int]
  have hν₂_pos : 0 < ν₂.real (Icc c d) := ENNReal.toReal_pos hν₂0.ne' hν₂
  have hinner : ∀ y₁, (ν₂.real (Icc c d))⁻¹ * ∫ _ in Icc c d, g y₁ ∂ν₂ = g y₁ := fun y₁ ↦ by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hν₂_pos.ne', one_mul]
  simp_rw [hinner]

end BoxesAndAverages

section YoungAndMixedNorms

/-- A convex, coercive function `Φ : ℝ → ℝ` with `Φ 0 = 0` and `0 ≤ Φ t` defines a canonical
`MeasureTheory.IsYoungFunction` on `ℝ≥0`. -/
theorem isYoungFunction_of_even_real_convex {Φ : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hΦ_nonneg : ∀ t : ℝ, 0 ≤ Φ t)
    (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_top : Tendsto Φ atTop atTop) :
    IsYoungFunction (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) := by
  refine isYoungFunction_iff.2
    ⟨by simp [hΦ0], ?_, ?_, ⟨⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩, ?_⟩⟩
  · intro a b t₁ t₂ ht
    have ht_R : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by
      simpa [NNReal.coe_add] using congrArg ((↑) : ℝ≥0 → ℝ) ht
    have hconv := hΦ_conv.2 (mem_univ (a : ℝ)) (mem_univ (b : ℝ))
      t₁.coe_nonneg t₂.coe_nonneg ht_R
    rw [smul_eq_mul, smul_eq_mul] at hconv
    calc ENNReal.ofReal (Φ ((t₁ * a + t₂ * b : ℝ≥0) : ℝ))
        ≤ ENNReal.ofReal ((t₁ : ℝ) * Φ a + (t₂ : ℝ) * Φ b) := by
          push_cast; exact ENNReal.ofReal_le_ofReal hconv
      _ = (t₁ : ℝ≥0∞) * ENNReal.ofReal (Φ a) + (t₂ : ℝ≥0∞) * ENNReal.ofReal (Φ b) := by
          rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hΦ_nonneg _))
              (mul_nonneg t₂.coe_nonneg (hΦ_nonneg _)),
            ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · intro x
    have hcont_R : Continuous Φ := continuous_iff_continuousAt.2 fun y ↦
      hΦ_conv.continuousOn_interior.continuousAt (by simp)
    exact (ENNReal.continuous_ofReal.comp (hcont_R.comp NNReal.continuous_coe)).continuousWithinAt
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (hΦ_top.eventually_gt_atTop 0)
    refine ⟨Real.toNNReal (max R 1), ?_⟩
    rw [ENNReal.ofReal_pos, Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))]
    exact hR _ (le_max_left _ _)

/-- Membership equivalence for the Orlicz space `L^Φ_{μ₁ × μ₂}(I × J)` on `boxSet a b c d`. -/
theorem memOrlicz_box_iff {Φ : ℝ≥0 → ℝ≥0∞} {μ₁ μ₂ : Measure ℝ} {a b c d : ℝ}
    {f : ℝ × ℝ → ℝ} :
    MemOrlicz Φ f ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ↔
      AEStronglyMeasurable f ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ∧
        eLuxemburgNorm Φ f ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) < ⊤ :=
  memOrlicz_iff

/-- **Factor-2 generalized Minkowski integral inequality** (`[KMY24, Lemma 2.8]`). -/
theorem generalized_minkowski_two_mul {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ (fun x ↦ ∫ y, F (x, y) ∂ν) μ ≤
      2 * ∫⁻ y, eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ ∂ν :=
  eLuxemburgNorm_integral_le_two_mul hΦ hF

/-- **Sharp constant-1 generalized Minkowski integral inequality**. -/
theorem generalized_minkowski_sharp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ (fun x ↦ ∫ y, F (x, y) ∂ν) μ ≤
      ∫⁻ y, eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ ∂ν :=
  eLuxemburgNorm_integral_le hΦ hF

/-- Iterated `L^{(p₁, p₂)}` mixed norm identity on `(μ₁, μ₂)` for `1 ≤ p₁, p₂`. -/
theorem repeated_norm_lp_eq {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F (μ₁.prod μ₂)) :
    eMixedOrliczNorm (powerYoung p₁) (powerYoung p₂) F μ₁ μ₂ =
      (∫⁻ y, (eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p₁) μ₁) ^ p₂ ∂μ₂) ^ (1 / p₂) := by
  rw [eMixedOrliczNorm_powerYoung_left hp₁ _ hF]
  have hm : AEMeasurable (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p₁) μ₁) μ₂ := by
    have hm1 := aemeasurable_eLuxemburgNorm_prod_left (isYoungFunction_powerYoung hp₁) hF
    refine hm1.congr ?_
    filter_upwards [hF.prodMk_right] with y hFy
    exact eLuxemburgNorm_powerYoung hp₁ hFy
  exact eLuxemburgNormENN_powerYoung hp₂ hm

/-- Iterated `L^{(p₁, Φ)}` mixed norm identity on `(μ₁, μ₂)` for `1 ≤ p₁`. -/
theorem repeated_norm_lp_phi_eq {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {p₁ : ℝ} (hp₁ : 1 ≤ p₁) (Φ : ℝ≥0 → ℝ≥0∞) {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F (μ₁.prod μ₂)) :
    eMixedOrliczNorm (powerYoung p₁) Φ F μ₁ μ₂ =
      eLuxemburgNormENN Φ (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p₁) μ₁) μ₂ :=
  eMixedOrliczNorm_powerYoung_left hp₁ Φ hF

/-- Swapped-order iterated `L^{(\widehat{s₁, p₂})}` mixed norm identity on `(μ₁, μ₂)` for
`1 ≤ s₁, p₂`. -/
theorem repeated_norm_swap_lp_eq {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {s₁ p₂ : ℝ} (hs₁ : 1 ≤ s₁) (hp₂ : 1 ≤ p₂) {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F (μ₁.prod μ₂)) :
    eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) F μ₁ μ₂ =
      (∫⁻ x, (eLpNorm (fun y ↦ F (x, y)) (ENNReal.ofReal p₂) μ₂) ^ s₁ ∂μ₁) ^ (1 / s₁) := by
  rw [eMixedOrliczNormSwap_def]
  exact repeated_norm_lp_eq hp₂ hs₁ hF.prod_swap

end YoungAndMixedNorms

section PartialDerivatives

/-- Coordinate partial derivative `∂f/∂x₁` at `(x₁, x₂) ∈ ℝ × ℝ`. -/
def partialDerivX1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (t, p.2)) p.1

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».partialDerivX1`. -/
theorem partialDerivX1_def (f : ℝ × ℝ → ℝ) :
    partialDerivX1 f = fun p : ℝ × ℝ ↦ deriv (fun t ↦ f (t, p.2)) p.1 := (rfl)

/-- Pointwise evaluation of `partialDerivX1`. -/
@[simp, grind =]
theorem partialDerivX1_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX1 f p = deriv (fun t ↦ f (t, p.2)) p.1 := (rfl)

/-- Coordinate partial derivative `∂f/∂x₂` at `(x₁, x₂) ∈ ℝ × ℝ`. -/
def partialDerivX2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (p.1, t)) p.2

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».partialDerivX2`. -/
theorem partialDerivX2_def (f : ℝ × ℝ → ℝ) :
    partialDerivX2 f = fun p : ℝ × ℝ ↦ deriv (fun t ↦ f (p.1, t)) p.2 := (rfl)

/-- Pointwise evaluation of `partialDerivX2`. -/
@[simp, grind =]
theorem partialDerivX2_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX2 f p = deriv (fun t ↦ f (p.1, t)) p.2 := (rfl)

/-- If `f` depends only on `x₂`, then `partialDerivX1 f = 0` everywhere. -/
theorem partialDerivX1_snd_only (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX1 (fun q : ℝ × ℝ ↦ g q.2) p = 0 := by
  simp [partialDerivX1_apply]

/-- If `f` depends only on `x₁`, then `partialDerivX2 f = 0` everywhere. -/
theorem partialDerivX2_fst_only (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX2 (fun q : ℝ × ℝ ↦ g q.1) p = 0 := by
  simp [partialDerivX2_apply]

private def clampBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  f ((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ))

private lemma continuous_clampBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {K : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzOnWith K f (boxSet a b c d)) :
    Continuous (clampBox hab hcd f) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ ((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ)))
      univ (boxSet a b c d) := fun p _ ↦
    ⟨(projIcc a b hab p.1).2, (projIcc c d hcd p.2).2⟩
  have hcont_proj : Continuous
      (fun p : ℝ × ℝ ↦ ((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ))) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  rw [← continuousOn_univ]
  exact hf.continuousOn.comp hcont_proj.continuousOn hmaps

/-- Product-measure `AEStronglyMeasurable` for `partialDerivX1 f` when `f` is Lipschitz on
`boxSet a b c d` and the first factor measure is `((volume.restrict (Ioo a b)).withDensity w₁)`. -/
theorem aestronglyMeasurable_partialDerivX1_of_lipschitzOn
    {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) {K : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith K f (boxSet a b c d)) (w₁ : ℝ → ℝ≥0∞) (μ₂ : Measure ℝ)
    [SFinite μ₂] :
    AEStronglyMeasurable (partialDerivX1 f)
      (((volume.restrict (Ioo a b)).withDensity w₁).prod (μ₂.restrict (Icc c d))) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ lineDeriv ℝ (clampBox hab.le hcd f) p (1, 0)) :=
    measurable_lineDeriv (continuous_clampBox hab.le hcd hf)
  refine hmeas.aestronglyMeasurable.congr ?_
  set ρ₁ := (volume.restrict (Ioo a b)).withDensity w₁
  set ρ₂ := μ₂.restrict (Icc c d)
  have h1 : ∀ᵐ x₁ ∂ρ₁, x₁ ∈ Ioo a b :=
    (withDensity_absolutelyContinuous (volume.restrict (Ioo a b)) w₁).ae_le
      (ae_restrict_mem measurableSet_Ioo)
  have h2 : ∀ᵐ x₂ ∂ρ₂, x₂ ∈ Icc c d := ae_restrict_mem measurableSet_Icc
  have hprod : ∀ᵐ p ∂(ρ₁.prod ρ₂), p.1 ∈ Ioo a b ∧ p.2 ∈ Icc c d :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).2 <|
      h1.mono fun x₁ hx₁ ↦ h2.mono fun x₂ hx₂ ↦ ⟨hx₁, hx₂⟩
  refine hprod.mono fun p ⟨hx₁, hx₂⟩ ↦ ?_
  have hev : (fun t : ℝ ↦ clampBox hab.le hcd f (p + t • ((1 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ f (p.1 + t, p.2) := by
    have hnhds : {t : ℝ | p.1 + t ∈ Ioo a b} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx₁)
    filter_upwards [hnhds] with t ht
    simp only [clampBox, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.fst_add, Prod.snd_add, add_zero]
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self ht), projIcc_of_mem hcd hx₂]
  have hderiv_shift :
      deriv (fun t : ℝ ↦ f (p.1 + t, p.2)) 0 = deriv (fun t : ℝ ↦ f (t, p.2)) p.1 := by
    rw [deriv_comp_const_add (fun u ↦ f (u, p.2)) p.1 0, add_zero]
  change lineDeriv ℝ (clampBox hab.le hcd f) p (1, 0) = partialDerivX1 f p
  rw [lineDeriv, hev.deriv_eq, hderiv_shift, partialDerivX1_apply]

/-- Product-measure `AEStronglyMeasurable` for `partialDerivX2 f` when `f` is Lipschitz on
`boxSet a b c d` and the second factor measure is `((volume.restrict (Ioo c d)).withDensity w₂)`. -/
theorem aestronglyMeasurable_partialDerivX2_of_lipschitzOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d) {K : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith K f (boxSet a b c d)) (ν₁ : Measure ℝ) (w₂ : ℝ → ℝ≥0∞) :
    AEStronglyMeasurable (partialDerivX2 f)
      ((ν₁.restrict (Icc a b)).prod ((volume.restrict (Ioo c d)).withDensity w₂)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ lineDeriv ℝ (clampBox hab hcd.le f) p (0, 1)) :=
    measurable_lineDeriv (continuous_clampBox hab hcd.le hf)
  refine hmeas.aestronglyMeasurable.congr ?_
  set ρ₁ := ν₁.restrict (Icc a b)
  set ρ₂ := (volume.restrict (Ioo c d)).withDensity w₂
  have h1 : ∀ᵐ x₁ ∂ρ₁, x₁ ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ x₂ ∂ρ₂, x₂ ∈ Ioo c d :=
    (withDensity_absolutelyContinuous (volume.restrict (Ioo c d)) w₂).ae_le
      (ae_restrict_mem measurableSet_Ioo)
  have hprod : ∀ᵐ p ∂(ρ₁.prod ρ₂), p.1 ∈ Icc a b ∧ p.2 ∈ Ioo c d :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Ioo)).2 <|
      h1.mono fun x₁ hx₁ ↦ h2.mono fun x₂ hx₂ ↦ ⟨hx₁, hx₂⟩
  refine hprod.mono fun p ⟨hx₁, hx₂⟩ ↦ ?_
  have hev : (fun t : ℝ ↦ clampBox hab hcd.le f (p + t • ((0 : ℝ), (1 : ℝ)))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ f (p.1, p.2 + t) := by
    have hnhds : {t : ℝ | p.2 + t ∈ Ioo c d} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx₂)
    filter_upwards [hnhds] with t ht
    simp only [clampBox, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.fst_add, Prod.snd_add, add_zero]
    rw [projIcc_of_mem hab hx₁, projIcc_of_mem hcd.le (Ioo_subset_Icc_self ht)]
  have hderiv_shift :
      deriv (fun t : ℝ ↦ f (p.1, p.2 + t)) 0 = deriv (fun t : ℝ ↦ f (p.1, t)) p.2 := by
    rw [deriv_comp_const_add (fun u ↦ f (p.1, u)) p.2 0, add_zero]
  change lineDeriv ℝ (clampBox hab hcd.le f) p (0, 1) = partialDerivX2 f p
  rw [lineDeriv, hev.deriv_eq, hderiv_shift, partialDerivX2_apply]

end PartialDerivatives

end Papers.arxiv_2409_19102
