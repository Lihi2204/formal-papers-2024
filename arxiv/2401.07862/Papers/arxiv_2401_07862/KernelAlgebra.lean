module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Backstepping Kernel Algebra and Adjoint Convolution on $[0, 1]$

This module formalizes the spatial convolution algebra on $[0, 1]$, the adjoint convolution
operator `adjConv01` appearing in parameter update laws, and the Volterra backstepping kernel
operators ($\mathcal{B}, \mathcal{K}, \mathcal{W}, \mathcal{K}_1$) together with Appendix A
Lemmas 5–8 of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter intervalIntegral

/-! ### 1. Spatial Convolution Algebra and Adjoint Convolution on `[0, 1]` -/

section MeasurabilityHelpers

private noncomputable def clamp01 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma continuous_clamp01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (clamp01 f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

private lemma clamp01_eqOn {f : ℝ → ℝ} : EqOn (clamp01 f) f (Icc 0 1) := fun t ht ↦ by
  simp [clamp01, Set.projIcc_of_mem zero_le_one ht]

private lemma ae_eq_sub_left_Icc {g₁ g₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (fun y ↦ g₁ (x - y)) =ᵐ[volume.restrict (Icc (0 : ℝ) x)] (fun y ↦ g₂ (x - y)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left x).restrict_preimage
    measurableSet_Icc (s := Icc (0 : ℝ) x)
  have hpre : (fun y : ℝ ↦ x - y) ⁻¹' Icc (0 : ℝ) x = Icc (0 : ℝ) x := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  exact hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hg)

private lemma ae_eq_sub_right_Ioc {k₁ k₂ : ℝ → ℝ}
    (hk : k₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] k₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (fun y ↦ k₁ (y - x)) =ᵐ[volume.restrict (Ioc x 1)] (fun y ↦ k₂ (y - x)) := by
  have hmp := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) x).restrict_preimage
    measurableSet_Ioc (s := Ioc (0 : ℝ) (1 - x))
  have hpre : (fun y : ℝ ↦ y - x) ⁻¹' Ioc (0 : ℝ) (1 - x) = Ioc x 1 := by
    ext y; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  have hsub : Ioc (0 : ℝ) (1 - x) ⊆ Icc (0 : ℝ) 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (sub_le_self 1 hx.1))
  exact hmp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hsub hk)

private lemma aesm_sub_left_Icc {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1))) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y ↦ g (x - y)) (volume.restrict (Icc (0 : ℝ) x)) :=
  ⟨fun y ↦ hg.mk g (x - y),
    hg.stronglyMeasurable_mk.comp_measurable (measurable_const.sub measurable_id),
    ae_eq_sub_left_Icc hg.ae_eq_mk hx⟩

private noncomputable def rep01 (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (hf.mk f)

private lemma measurable_rep01 {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) : Measurable (rep01 f hf) :=
  hf.stronglyMeasurable_mk.measurable.indicator measurableSet_Icc

private lemma ae_eq_rep01 {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] rep01 f hf := by
  filter_upwards [hf.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with x hx hmem
  simp [rep01, Set.indicator_of_mem hmem, hx]

private noncomputable def rep01Bdd (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) (C : ℝ) (x : ℝ) : ℝ :=
  max (-C) (min C (rep01 f hf x))

private lemma measurable_rep01Bdd {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) (C : ℝ) :
    Measurable (rep01Bdd f hf C) :=
  measurable_const.max (measurable_const.min (measurable_rep01 hf))

private lemma abs_rep01Bdd_le {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ} (hC : 0 ≤ C)
    (x : ℝ) : |rep01Bdd f hf C x| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩

private lemma ae_eq_rep01Bdd {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ}
    (hfb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) :
    f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] rep01Bdd f hf C := by
  filter_upwards [ae_eq_rep01 hf, ae_restrict_mem measurableSet_Icc] with x hx hmem
  have hbd := abs_le.mp (hfb x hmem)
  simp [rep01Bdd, ← hx, min_eq_right hbd.2, max_eq_right hbd.1]

private lemma halfLineConv_eq_of_ae_eq {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f₁ g₁ x = halfLineConv f₂ g₂ x := by
  simp only [halfLineConv_apply]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  rw [← ae_restrict_iff' measurableSet_Icc]
  have hf_x := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hf
  filter_upwards [hf_x, ae_eq_sub_left_Icc hg hx] with y hy1 hy2
  rw [hy1, hy2]

end MeasurabilityHelpers

section ConvolutionOn01

/-- Congruence of `MeasureTheory.halfLineConv` on `[0, 1]`. -/
theorem halfLineConv_congr_Icc {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) (hg : EqOn g₁ g₂ (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f₁ g₁ x = halfLineConv f₂ g₂ x := by
  simp only [halfLineConv_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [hf ⟨hy.1, hy.2.trans hx.2⟩, hg ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩]

/-- Integrability of `y ↦ f y * g (x - y)` on `[0, x]` for bounded `AEStronglyMeasurable`
functions on `[0, 1]`. -/
theorem integrableOn_mul_sub_of_aestronglyMeasurable_bdd {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    {Cf Cg : ℝ} (hfb : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf)
    (hgb : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun y ↦ f y * g (x - y)) (Icc (0 : ℝ) x) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ f y * g (x - y)) (volume.restrict (Icc (0 : ℝ) x)) :=
    (hf.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)).mul
      (aesm_sub_left_Icc hg hx)
  refine Integrable.mono' (integrableOn_const (C := max (Cf * Cg) 0)
    (hs := isCompact_Icc.measure_lt_top.ne)) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with y hy
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
  have hxy01 : x - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hfb y hy01) (hgb (x - y) hxy01) (abs_nonneg _)
    ((abs_nonneg (f y)).trans (hfb y hy01))).trans (le_max_left _ _)

/-- Integrability of `y ↦ f y * g (x - y)` on `[0, x]` for continuous functions on `[0, 1]`. -/
theorem integrableOn_mul_sub_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun y ↦ f y * g (x - y)) (Icc (0 : ℝ) x) := by
  obtain ⟨Cf, hfb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Cg, hgb⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact integrableOn_mul_sub_of_aestronglyMeasurable_bdd
    (hf.aestronglyMeasurable measurableSet_Icc) (hg.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hfb y hy)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hgb y hy) hx

/-- `AEStronglyMeasurable` preservation on `[0, 1]` for `halfLineConv`. -/
theorem aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (halfLineConv f g) (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨halfLineConv (rep01 f hf) (rep01 g hg),
    (measurable_halfLineConv (measurable_rep01 hf) (measurable_rep01 hg)).stronglyMeasurable, ?_⟩
  change ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), _
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with x hx
  exact halfLineConv_eq_of_ae_eq (ae_eq_rep01 hf) (ae_eq_rep01 hg) hx

/-- Left additivity of `halfLineConv` on `[0, 1]` for bounded `AEStronglyMeasurable` functions. -/
theorem halfLineConv_add_left_of_bdd {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    {C₁ C₂ Cg : ℝ} (hb₁ : ∀ y ∈ Icc (0 : ℝ) 1, |f₁ y| ≤ C₁)
    (hb₂ : ∀ y ∈ Icc (0 : ℝ) 1, |f₂ y| ≤ C₂)
    (hbg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (f₁ + f₂) g x = halfLineConv f₁ g x + halfLineConv f₂ g x :=
  halfLineConv_add_left (integrableOn_mul_sub_of_aestronglyMeasurable_bdd hf₁ hg hb₁ hbg hx)
    (integrableOn_mul_sub_of_aestronglyMeasurable_bdd hf₂ hg hb₂ hbg hx)

/-- Right additivity of `halfLineConv` on `[0, 1]` for bounded `AEStronglyMeasurable` functions. -/
theorem halfLineConv_add_right_of_bdd {f g₁ g₂ : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₂ : AEStronglyMeasurable g₂ (volume.restrict (Icc (0 : ℝ) 1)))
    {Cf C₁ C₂ : ℝ} (hbf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf)
    (hb₁ : ∀ y ∈ Icc (0 : ℝ) 1, |g₁ y| ≤ C₁)
    (hb₂ : ∀ y ∈ Icc (0 : ℝ) 1, |g₂ y| ≤ C₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f (g₁ + g₂) x = halfLineConv f g₁ x + halfLineConv f g₂ x :=
  halfLineConv_add_right (integrableOn_mul_sub_of_aestronglyMeasurable_bdd hf hg₁ hbf hb₁ hx)
    (integrableOn_mul_sub_of_aestronglyMeasurable_bdd hf hg₂ hbf hb₂ hx)

/-- Left additivity of `halfLineConv` on `[0, 1]` for continuous functions. -/
theorem halfLineConv_add_left_of_continuousOn {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1)) (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (f₁ + f₂) g x = halfLineConv f₁ g x + halfLineConv f₂ g x :=
  halfLineConv_add_left (integrableOn_mul_sub_of_continuousOn hf₁ hg hx)
    (integrableOn_mul_sub_of_continuousOn hf₂ hg hx)

/-- Right additivity of `halfLineConv` on `[0, 1]` for continuous functions. -/
theorem halfLineConv_add_right_of_continuousOn {f g₁ g₂ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg₁ : ContinuousOn g₁ (Icc (0 : ℝ) 1))
    (hg₂ : ContinuousOn g₂ (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f (g₁ + g₂) x = halfLineConv f g₁ x + halfLineConv f g₂ x :=
  halfLineConv_add_right (integrableOn_mul_sub_of_continuousOn hf hg₁ hx)
    (integrableOn_mul_sub_of_continuousOn hf hg₂ hx)

/-- Left negation of `halfLineConv`. -/
theorem halfLineConv_neg_left (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv (-f) g x = -halfLineConv f g x := by
  simpa [neg_one_mul] using halfLineConv_const_mul (-1) f g x

/-- Right negation of `halfLineConv`. -/
theorem halfLineConv_neg_right (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv f (-g) x = -halfLineConv f g x := by
  simpa [neg_one_mul] using halfLineConv_mul_const (-1) f g x

/-- Left subtraction compatibility of `halfLineConv` on `[0, 1]` for continuous functions. -/
theorem halfLineConv_sub_left_of_continuousOn {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1)) (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (f₁ - f₂) g x = halfLineConv f₁ g x - halfLineConv f₂ g x := by
  rw [sub_eq_add_neg, halfLineConv_add_left_of_continuousOn hf₁ hf₂.neg hg hx,
    halfLineConv_neg_left, sub_eq_add_neg]

/-- Right subtraction compatibility of `halfLineConv` on `[0, 1]` for continuous functions. -/
theorem halfLineConv_sub_right_of_continuousOn {f g₁ g₂ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg₁ : ContinuousOn g₁ (Icc (0 : ℝ) 1))
    (hg₂ : ContinuousOn g₂ (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f (g₁ - g₂) x = halfLineConv f g₁ x - halfLineConv f g₂ x := by
  rw [sub_eq_add_neg, halfLineConv_add_right_of_continuousOn hf hg₁ hg₂.neg hx,
    halfLineConv_neg_right, sub_eq_add_neg]

/-- Left subtraction compatibility of `halfLineConv` on `[0, 1]` for bounded
`AEStronglyMeasurable` functions. -/
theorem halfLineConv_sub_left_of_bdd {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    {C₁ C₂ Cg : ℝ} (hb₁ : ∀ y ∈ Icc (0 : ℝ) 1, |f₁ y| ≤ C₁)
    (hb₂ : ∀ y ∈ Icc (0 : ℝ) 1, |f₂ y| ≤ C₂)
    (hbg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (f₁ - f₂) g x = halfLineConv f₁ g x - halfLineConv f₂ g x := by
  rw [sub_eq_add_neg, halfLineConv_add_left_of_bdd hf₁ hf₂.neg hg hb₁
    (fun y hy ↦ by simpa using hb₂ y hy) hbg hx, halfLineConv_neg_left, sub_eq_add_neg]

/-- Right subtraction compatibility of `halfLineConv` on `[0, 1]` for bounded
`AEStronglyMeasurable` functions. -/
theorem halfLineConv_sub_right_of_bdd {f g₁ g₂ : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₂ : AEStronglyMeasurable g₂ (volume.restrict (Icc (0 : ℝ) 1)))
    {Cf C₁ C₂ : ℝ} (hbf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf)
    (hb₁ : ∀ y ∈ Icc (0 : ℝ) 1, |g₁ y| ≤ C₁)
    (hb₂ : ∀ y ∈ Icc (0 : ℝ) 1, |g₂ y| ≤ C₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f (g₁ - g₂) x = halfLineConv f g₁ x - halfLineConv f g₂ x := by
  rw [sub_eq_add_neg, halfLineConv_add_right_of_bdd hf hg₁ hg₂.neg hbf hb₁
    (fun y hy ↦ by simpa using hb₂ y hy) hx, halfLineConv_neg_right, sub_eq_add_neg]

/-- Continuity of `halfLineConv a b` on `[0, 1]` when `a, b` are continuous on `[0, 1]`. -/
theorem continuousOn_halfLineConv {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1)) :
    ContinuousOn (halfLineConv a b) (Icc (0 : ℝ) 1) := by
  let G : ℝ → ℝ → ℝ := fun x y ↦ clamp01 a y * clamp01 b (x - y)
  have hG : Continuous G.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦ clamp01 a p.2 * clamp01 b (p.1 - p.2)
    exact ((continuous_clamp01 ha).comp continuous_snd).mul
      ((continuous_clamp01 hb).comp (continuous_fst.sub continuous_snd))
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hG continuous_id).continuousOn.congr fun x hx ↦ ?_
  rw [halfLineConv_eq_intervalIntegral a b hx.1]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  simp [G, clamp01_eqOn ⟨hy.1, hy.2.trans hx.2⟩,
    clamp01_eqOn ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩]

private lemma halfLineConv_assoc_measurable_bdd {a b c : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    {Ca Cb Cc : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc)
    (hba : ∀ y, |a y| ≤ Ca) (hbb : ∀ y, |b y| ≤ Cb) (hbc : ∀ y, |c y| ≤ Cc)
    {x : ℝ} (_hx : 0 ≤ x) :
    halfLineConv (halfLineConv a b) c x = halfLineConv a (halfLineConv b c) x := by
  let μ := volume.restrict (Icc (0 : ℝ) x)
  let F : ℝ → ℝ → ℝ := fun y z ↦ if z ≤ y then a z * b (y - z) * c (x - y) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    (((ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))).mul
      (hc.comp (measurable_const.sub measurable_fst))).ite
      (measurableSet_le measurable_snd measurable_fst) measurable_const
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    refine Integrable.mono' (integrableOn_const (C := Ca * Cb * Cc)
      (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)) hF_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ⟨y, z⟩ ↦ ?_
    dsimp [F, Function.uncurry]
    split_ifs
    · simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hba z) (hbb (y - z)) (abs_nonneg _) hCa) (hbc (x - y))
        (abs_nonneg _) (mul_nonneg hCa hCb)
    · simpa [Real.norm_eq_abs] using mul_nonneg (mul_nonneg hCa hCb) hCc
  have hLHS : (∫ y in Icc (0 : ℝ) x, ∫ z in Icc (0 : ℝ) x, F y z) =
      halfLineConv (halfLineConv a b) c x := by
    rw [halfLineConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [halfLineConv_apply, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Icc (0 : ℝ) y
    · have hz_x : z ∈ Icc (0 : ℝ) x := ⟨hz.1, hz.2.trans hy.2⟩
      simp [F, Set.indicator_of_mem hz, Set.indicator_of_mem hz_x, hz.2]
    · by_cases hz_x : z ∈ Icc (0 : ℝ) x
      · have hnot : ¬ z ≤ y := fun hle ↦ hz ⟨hz_x.1, hle⟩
        simp [F, Set.indicator_of_mem hz_x, hnot]
      · simp [F, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz_x]
  have hRHS : (∫ z in Icc (0 : ℝ) x, ∫ y in Icc (0 : ℝ) x, F y z) =
      halfLineConv a (halfLineConv b c) x := by
    rw [halfLineConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    have h1 : (∫ y in Icc (0 : ℝ) x, F y z) = ∫ y in z..x, a z * (b (y - z) * c (x - y)) := by
      rw [intervalIntegral.integral_of_le hz.2, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Icc z x
      · have hy_x : y ∈ Icc (0 : ℝ) x := ⟨hz.1.trans hy.1, hy.2⟩
        simp [F, Set.indicator_of_mem hy, Set.indicator_of_mem hy_x, hy.1, mul_assoc]
      · by_cases hy_x : y ∈ Icc (0 : ℝ) x
        · have hnot : ¬ z ≤ y := fun hle ↦ hy ⟨hle, hy_x.2⟩
          simp [F, Set.indicator_of_mem hy_x, hnot]
        · simp [F, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy_x]
    have hcomp : ∫ w in (0 : ℝ)..(x - z), a z * (b (w + z - z) * c (x - (w + z))) =
        ∫ y in z..x, a z * (b (y - z) * c (x - y)) := by
      simpa [zero_add, sub_add_cancel] using
        intervalIntegral.integral_comp_add_right
          (fun y ↦ a z * (b (y - z) * c (x - y))) z (a := 0) (b := x - z)
    rw [h1, ← hcomp]
    calc
      ∫ w in (0 : ℝ)..(x - z), a z * (b (w + z - z) * c (x - (w + z)))
        = ∫ w in (0 : ℝ)..(x - z), a z * (b w * c (x - z - w)) :=
          intervalIntegral.integral_congr fun w _ ↦ by rw [add_sub_cancel_right]; ring
      _ = a z * ∫ w in (0 : ℝ)..(x - z), b w * c (x - z - w) :=
          intervalIntegral.integral_const_mul _ _
      _ = a z * halfLineConv b c (x - z) := by
          rw [halfLineConv_eq_intervalIntegral b c (sub_nonneg.mpr hz.2)]
  rw [← hLHS, ← hRHS, integral_integral_swap hF_int]

/-- Associativity of `halfLineConv` on `[0, 1]` for bounded `AEStronglyMeasurable` functions. -/
theorem halfLineConv_assoc_of_aestronglyMeasurable_bdd {a b c : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Icc (0 : ℝ) 1)))
    (hb : AEStronglyMeasurable b (volume.restrict (Icc (0 : ℝ) 1)))
    (hc : AEStronglyMeasurable c (volume.restrict (Icc (0 : ℝ) 1)))
    {Ca Cb Cc : ℝ} (hba : ∀ y ∈ Icc (0 : ℝ) 1, |a y| ≤ Ca)
    (hbb : ∀ y ∈ Icc (0 : ℝ) 1, |b y| ≤ Cb)
    (hbc : ∀ y ∈ Icc (0 : ℝ) 1, |c y| ≤ Cc) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (halfLineConv a b) c x = halfLineConv a (halfLineConv b c) x := by
  have h0a : 0 ≤ Ca := (abs_nonneg (a 0)).trans (hba 0 ⟨le_rfl, zero_le_one⟩)
  have h0b : 0 ≤ Cb := (abs_nonneg (b 0)).trans (hbb 0 ⟨le_rfl, zero_le_one⟩)
  have h0c : 0 ≤ Cc := (abs_nonneg (c 0)).trans (hbc 0 ⟨le_rfl, zero_le_one⟩)
  let a' := rep01Bdd a ha Ca
  let b' := rep01Bdd b hb Cb
  let c' := rep01Bdd c hc Cc
  have ha_eq := ae_eq_rep01Bdd ha hba
  have hb_eq := ae_eq_rep01Bdd hb hbb
  have hc_eq := ae_eq_rep01Bdd hc hbc
  have hab_eq : halfLineConv a b =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] halfLineConv a' b' := by
    change ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with y hy
    exact halfLineConv_eq_of_ae_eq ha_eq hb_eq hy
  have hbc_eq : halfLineConv b c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] halfLineConv b' c' := by
    change ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with y hy
    exact halfLineConv_eq_of_ae_eq hb_eq hc_eq hy
  rw [halfLineConv_eq_of_ae_eq hab_eq hc_eq hx, halfLineConv_eq_of_ae_eq ha_eq hbc_eq hx]
  exact halfLineConv_assoc_measurable_bdd (measurable_rep01Bdd ha Ca) (measurable_rep01Bdd hb Cb)
    (measurable_rep01Bdd hc Cc) h0a h0b h0c (abs_rep01Bdd_le ha h0a)
    (abs_rep01Bdd_le hb h0b) (abs_rep01Bdd_le hc h0c) hx.1

/-- Associativity of `halfLineConv` on `[0, 1]` for continuous functions. -/
theorem halfLineConv_assoc_of_continuousOn {a b c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (halfLineConv a b) c x = halfLineConv a (halfLineConv b c) x := by
  obtain ⟨Ca, hCa⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact halfLineConv_assoc_of_aestronglyMeasurable_bdd
    (ha.aestronglyMeasurable measurableSet_Icc) (hb.aestronglyMeasurable measurableSet_Icc)
    (hc.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hCa y hy)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hCb y hy)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hCc y hy) hx

/-- Adjoint convolution operator on `[0, 1]`:
`adjConv01 k f x = ∫ y in x..1, k (y - x) * f y`. -/
noncomputable def adjConv01 (k f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in x..1, k (y - x) * f y

/-- Function-level definitional equation for `adjConv01`. -/
theorem adjConv01_def (k f : ℝ → ℝ) :
    adjConv01 k f = fun x ↦ ∫ y in x..1, k (y - x) * f y := by rfl

/-- Pointwise evaluation equation for `adjConv01`. -/
@[simp] theorem adjConv01_apply (k f : ℝ → ℝ) (x : ℝ) :
    adjConv01 k f x = ∫ y in x..1, k (y - x) * f y := by rfl

/-- Congruence of `adjConv01` on `[0, 1]`. -/
theorem adjConv01_congr_Icc {k₁ k₂ f₁ f₂ : ℝ → ℝ}
    (hk : EqOn k₁ k₂ (Icc (0 : ℝ) 1)) (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    adjConv01 k₁ f₁ x = adjConv01 k₂ f₂ x := by
  simp only [adjConv01_apply]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.2] at hy
  rw [hk ⟨sub_nonneg.mpr hy.1, (sub_le_self y hx.1).trans hy.2⟩, hf ⟨hx.1.trans hy.1, hy.2⟩]

private lemma adjConv01_eq_of_ae_eq {k₁ k₂ f₁ f₂ : ℝ → ℝ}
    (hk : k₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] k₂)
    (hf : f₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    adjConv01 k₁ f₁ x = adjConv01 k₂ f₂ x := by
  simp only [adjConv01_apply, intervalIntegral.integral_of_le hx.2]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  have hf_x := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hx.1)) hf
  filter_upwards [ae_eq_sub_right_Ioc hk hx, hf_x] with y hy1 hy2
  rw [hy1, hy2]

/-- `AEStronglyMeasurable` preservation on `[0, 1]` for `adjConv01`. -/
theorem aestronglyMeasurable_adjConv01_of_aestronglyMeasurable {k f : ℝ → ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (Icc (0 : ℝ) 1)))
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (adjConv01 k f) (volume.restrict (Icc (0 : ℝ) 1)) := by
  let k' := rep01 k hk
  let f' := rep01 f hf
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ 1}
  let K : ℝ × ℝ → ℝ := T.indicator fun q ↦ k' (q.2 - q.1) * f' q.2
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hK : Measurable K :=
    (((measurable_rep01 hk).comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_rep01 hf).comp measurable_snd)).indicator hT
  refine ⟨fun x ↦ ∫ y, K (x, y), hK.stronglyMeasurable.integral_prod_right', ?_⟩
  change ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), _
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with x hx
  rw [adjConv01_eq_of_ae_eq (ae_eq_rep01 hk) (ae_eq_rep01 hf) hx, adjConv01_apply,
    intervalIntegral.integral_of_le hx.2, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : x < y ∧ y ≤ 1 <;> simp [k', f', K, T, Set.indicator, hy]

/-- Continuity of `adjConv01 k f` on `[0, 1]` when `k, f` are continuous on `[0, 1]`. -/
theorem continuousOn_adjConv01 {k f : ℝ → ℝ}
    (hk : ContinuousOn k (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn (adjConv01 k f) (Icc (0 : ℝ) 1) := by
  let G : ℝ → ℝ → ℝ := fun x y ↦ clamp01 k (y - x) * clamp01 f y
  have hG : Continuous G.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦ clamp01 k (p.2 - p.1) * clamp01 f p.2
    exact ((continuous_clamp01 hk).comp (continuous_snd.sub continuous_fst)).mul
      ((continuous_clamp01 hf).comp continuous_snd)
  have hcont : Continuous fun x : ℝ ↦ ∫ y in x..1, G x y := by
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hG 0 1
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hG continuous_id
    have heq : (fun x : ℝ ↦ ∫ y in x..1, G x y) =
        fun x ↦ (∫ y in (0 : ℝ)..1, G x y) - ∫ y in (0 : ℝ)..x, G x y := funext fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hG.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 x)
        ((hG.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) x 1)
      change (∫ y in (0 : ℝ)..x, G x y) + (∫ y in x..1, G x y) = ∫ y in (0 : ℝ)..1, G x y at hadj
      linarith
    exact heq ▸ h1.sub h2
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  rw [adjConv01_apply]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.2] at hy
  simp [G, clamp01_eqOn ⟨hx.1.trans hy.1, hy.2⟩,
    clamp01_eqOn ⟨sub_nonneg.mpr hy.1, (sub_le_self y hx.1).trans hy.2⟩]

private lemma integral_mul_halfLineConv_eq_adjConv01_measurable_bdd {f k g : ℝ → ℝ}
    (hf : Measurable f) (hk : Measurable k) (hg : Measurable g)
    {Cf Ck Cg : ℝ} (hCf : 0 ≤ Cf) (hCk : 0 ≤ Ck) (hCg : 0 ≤ Cg)
    (hbf : ∀ x, |f x| ≤ Cf) (hbk : ∀ x, |k x| ≤ Ck) (hbg : ∀ x, |g x| ≤ Cg) :
    ∫ x in (0 : ℝ)..1, f x * halfLineConv k g x = ∫ y in (0 : ℝ)..1, adjConv01 k f y * g y := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then f x * (g y * k (x - y)) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    ((hf.comp measurable_fst).mul
      ((hg.comp measurable_snd).mul (hk.comp (measurable_fst.sub measurable_snd)))).ite
      (measurableSet_le measurable_snd measurable_fst) measurable_const
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    refine Integrable.mono' (integrableOn_const (C := Cf * (Cg * Ck))
      (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)) hF_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ⟨x, y⟩ ↦ ?_
    dsimp [F, Function.uncurry]
    split_ifs
    · simp only [abs_mul]
      exact mul_le_mul (hbf x) (mul_le_mul (hbg y) (hbk (x - y)) (abs_nonneg _) hCg)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCf
    · simpa [Real.norm_eq_abs] using mul_nonneg hCf (mul_nonneg hCg hCk)
  have hLHS : (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, F x y) =
      ∫ x in (0 : ℝ)..1, f x * halfLineConv k g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [halfLineConv_comm, halfLineConv_apply, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Icc (0 : ℝ) x
    · have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      simp [F, Set.indicator_of_mem hy, Set.indicator_of_mem hy01, hy.2]
    · by_cases hy01 : y ∈ Icc (0 : ℝ) 1
      · have hnot : ¬ y ≤ x := fun hle ↦ hy ⟨hy01.1, hle⟩
        simp [F, Set.indicator_of_mem hy01, hnot]
      · simp [F, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy01]
  have hRHS : (∫ y in Icc (0 : ℝ) 1, ∫ x in Icc (0 : ℝ) 1, F x y) =
      ∫ y in (0 : ℝ)..1, adjConv01 k f y * g y := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [adjConv01_apply, intervalIntegral.integral_of_le hy.2,
      setIntegral_congr_set Ioc_ae_eq_Icc, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc y 1
    · have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hy.1.trans hx.1, hx.2⟩
      simp [F, Set.indicator_of_mem hx, Set.indicator_of_mem hx01, hx.1]
      ring
    · by_cases hx01 : x ∈ Icc (0 : ℝ) 1
      · have hnot : ¬ y ≤ x := fun hle ↦ hx ⟨hle, hx01.2⟩
        simp [F, Set.indicator_of_mem hx01, hnot]
      · simp [F, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx01]
  rw [← hLHS, ← hRHS, integral_integral_swap hF_int]

/-- Fubini adjoint identity for `halfLineConv` and `adjConv01` on `[0, 1]` for bounded
`AEStronglyMeasurable` functions. -/
theorem integral_mul_halfLineConv_eq_adjConv01_of_bdd {f k g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hk : AEStronglyMeasurable k (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    {Cf Ck Cg : ℝ} (hbf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ Cf)
    (hbk : ∀ x ∈ Icc (0 : ℝ) 1, |k x| ≤ Ck) (hbg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Cg) :
    ∫ x in (0 : ℝ)..1, f x * halfLineConv k g x = ∫ y in (0 : ℝ)..1, adjConv01 k f y * g y := by
  have h0f : 0 ≤ Cf := (abs_nonneg (f 0)).trans (hbf 0 ⟨le_rfl, zero_le_one⟩)
  have h0k : 0 ≤ Ck := (abs_nonneg (k 0)).trans (hbk 0 ⟨le_rfl, zero_le_one⟩)
  have h0g : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hbg 0 ⟨le_rfl, zero_le_one⟩)
  let f' := rep01Bdd f hf Cf
  let k' := rep01Bdd k hk Ck
  let g' := rep01Bdd g hg Cg
  have hf_eq := ae_eq_rep01Bdd hf hbf
  have hk_eq := ae_eq_rep01Bdd hk hbk
  have hg_eq := ae_eq_rep01Bdd hg hbg
  have hL : ∫ x in (0 : ℝ)..1, f x * halfLineConv k g x =
      ∫ x in (0 : ℝ)..1, f' x * halfLineConv k' g' x := by
    simp only [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf_eq, ae_restrict_mem measurableSet_Icc] with x hfx hx
    rw [hfx, halfLineConv_eq_of_ae_eq hk_eq hg_eq hx]
  have hR : ∫ y in (0 : ℝ)..1, adjConv01 k f y * g y =
      ∫ y in (0 : ℝ)..1, adjConv01 k' f' y * g' y := by
    simp only [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg_eq, ae_restrict_mem measurableSet_Icc] with y hgy hy
    rw [hgy, adjConv01_eq_of_ae_eq hk_eq hf_eq hy]
  rw [hL, hR]
  exact integral_mul_halfLineConv_eq_adjConv01_measurable_bdd (measurable_rep01Bdd hf Cf)
    (measurable_rep01Bdd hk Ck) (measurable_rep01Bdd hg Cg) h0f h0k h0g
    (abs_rep01Bdd_le hf h0f) (abs_rep01Bdd_le hk h0k) (abs_rep01Bdd_le hg h0g)

/-- Fubini adjoint identity for `halfLineConv` and `adjConv01` on `[0, 1]` for continuous
functions. -/
theorem integral_mul_halfLineConv_eq_adjConv01 {f k g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hk : ContinuousOn k (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, f x * halfLineConv k g x = ∫ y in (0 : ℝ)..1, adjConv01 k f y * g y := by
  obtain ⟨Cf, hbf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Ck, hbk⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  obtain ⟨Cg, hbg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact integral_mul_halfLineConv_eq_adjConv01_of_bdd
    (hf.aestronglyMeasurable measurableSet_Icc) (hk.aestronglyMeasurable measurableSet_Icc)
    (hg.aestronglyMeasurable measurableSet_Icc)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbf x hx)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbk x hx)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbg x hx)

end ConvolutionOn01

/-! ### 2. Backstepping Operators $\mathcal{B}, \mathcal{K}, \mathcal{W}, \mathcal{K}_1$
and Appendix A Lemmas 5–8 -/

section BacksteppingOperators

/-- Backstepping transformation operator $\mathcal{B}(\xi, \eta)(x) := \xi(x) - (\eta * \xi)(x)$
(eq. 1270). -/
noncomputable def backsteppingOp (ξ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ξ x - MeasureTheory.halfLineConv η ξ x

/-- Function-level definitional equation for `backsteppingOp`. -/
theorem backsteppingOp_def (ξ η : ℝ → ℝ) :
    backsteppingOp ξ η = fun x ↦ ξ x - MeasureTheory.halfLineConv η ξ x := by rfl

/-- Pointwise evaluation equation for `backsteppingOp`. -/
@[simp] theorem backsteppingOp_apply (ξ η : ℝ → ℝ) (x : ℝ) :
    backsteppingOp ξ η x = ξ x - MeasureTheory.halfLineConv η ξ x := by rfl

/-- Convolution Volterra kernel `(t, s) ↦ ContinuousLinearMap.mul ℝ ℝ (η (t - s))`. -/
noncomputable def convKernelCLM (η : ℝ → ℝ) (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ (η (t - s))

/-- Function-level definitional equation for `convKernelCLM`. -/
theorem convKernelCLM_def (η : ℝ → ℝ) :
    convKernelCLM η = fun t s ↦ ContinuousLinearMap.mul ℝ ℝ (η (t - s)) := by rfl

/-- Pointwise evaluation equation for `convKernelCLM`. -/
@[simp] theorem convKernelCLM_apply (η : ℝ → ℝ) (t s : ℝ) :
    convKernelCLM η t s = ContinuousLinearMap.mul ℝ ℝ (η (t - s)) := by rfl

/-- Exact backstepping kernel operator $\mathcal{K}(\eta) := \mathcal{W}(-\eta, \eta)$
(eq. 1295), defined via the Volterra Neumann series. -/
noncomputable def exactKernelOp (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 (-η) x

/-- Function-level definitional equation for `exactKernelOp`. -/
theorem exactKernelOp_def (η : ℝ → ℝ) :
    exactKernelOp η = MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 (-η) := by rfl

/-- Pointwise evaluation equation for `exactKernelOp`. -/
theorem exactKernelOp_apply (η : ℝ → ℝ) (x : ℝ) :
    exactKernelOp η x = MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 (-η) x := by rfl

/-- Inverse Volterra operator $\mathcal{W}(\zeta, \eta)$ (eq. 1279), solving
$\mathcal{B}(\xi, \eta) = \zeta$ for $\xi$. -/
noncomputable def volterraInvOp (ζ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 ζ x

/-- Function-level definitional equation for `volterraInvOp`. -/
theorem volterraInvOp_def (ζ η : ℝ → ℝ) :
    volterraInvOp ζ η = MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 ζ := by rfl

/-- Pointwise evaluation equation for `volterraInvOp`. -/
theorem volterraInvOp_apply (ζ η : ℝ → ℝ) (x : ℝ) :
    volterraInvOp ζ η x = MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 ζ x := by rfl

/-- Kernel derivative operator $\mathcal{K}_1(\beta_0, \beta_1)$ (eq. 1386). -/
noncomputable def kernelDerivOp (β₀ β₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -β₁ x + 2 * MeasureTheory.halfLineConv β₁ (exactKernelOp β₀) x -
    MeasureTheory.halfLineConv (MeasureTheory.halfLineConv β₁ (exactKernelOp β₀))
      (exactKernelOp β₀) x

/-- Function-level definitional equation for `kernelDerivOp`. -/
theorem kernelDerivOp_def (β₀ β₁ : ℝ → ℝ) :
    kernelDerivOp β₀ β₁ = fun x ↦
      -β₁ x + 2 * MeasureTheory.halfLineConv β₁ (exactKernelOp β₀) x -
        MeasureTheory.halfLineConv (MeasureTheory.halfLineConv β₁ (exactKernelOp β₀))
          (exactKernelOp β₀) x := by rfl

/-- Pointwise evaluation equation for `kernelDerivOp`. -/
theorem kernelDerivOp_apply (β₀ β₁ : ℝ → ℝ) (x : ℝ) :
    kernelDerivOp β₀ β₁ x =
      -β₁ x + 2 * MeasureTheory.halfLineConv β₁ (exactKernelOp β₀) x -
        MeasureTheory.halfLineConv (MeasureTheory.halfLineConv β₁ (exactKernelOp β₀))
          (exactKernelOp β₀) x := by rfl

/-- Congruence of `backsteppingOp` on `[0, 1]`. -/
theorem backsteppingOp_congr_Icc {ξ₁ ξ₂ η₁ η₂ : ℝ → ℝ}
    (hξ : EqOn ξ₁ ξ₂ (Icc (0 : ℝ) 1)) (hη : EqOn η₁ η₂ (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    backsteppingOp ξ₁ η₁ x = backsteppingOp ξ₂ η₂ x := by
  simp only [backsteppingOp_apply]
  rw [hξ hx, halfLineConv_congr_Icc hη hξ hx]

/-- Continuity of `backsteppingOp ξ η` on `[0, 1]`. -/
theorem continuousOn_backsteppingOp {ξ η : ℝ → ℝ}
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    ContinuousOn (backsteppingOp ξ η) (Icc (0 : ℝ) 1) :=
  hξ.sub (continuousOn_halfLineConv hη hξ)

/-- Agreement of `volterraOp (convKernelCLM η) 0 u x` and `halfLineConv η u x` for `0 ≤ x`. -/
theorem volterraOp_convKernelCLM_eq_halfLineConv (η u : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.volterraOp (convKernelCLM η) 0 u x = MeasureTheory.halfLineConv η u x := by
  rw [volterraOp_apply, halfLineConv_comm, halfLineConv_eq_intervalIntegral u η hx]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp [convKernelCLM_apply, mul_comm]

private lemma continuousOn_convKernelCLM_clamp01 {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    ContinuousOn (convKernelCLM (clamp01 η)).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hmul : Continuous (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.continuous _
  exact (hmul.comp ((continuous_clamp01 hη).comp (continuous_fst.sub continuous_snd))).continuousOn

private lemma iteratedVolterraOp_convKernelCLM_eq_clamp01 (η f : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    MeasureTheory.iteratedVolterraOp (convKernelCLM η) 0 n f x =
      MeasureTheory.iteratedVolterraOp (convKernelCLM (clamp01 η)) 0 n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedVolterraOp_succ, iteratedVolterraOp_succ,
      volterraOp_convKernelCLM_eq_halfLineConv η _ hx.1,
      volterraOp_convKernelCLM_eq_halfLineConv (clamp01 η) _ hx.1]
    exact halfLineConv_congr_Icc clamp01_eqOn.symm (fun y hy ↦ ih hy) hx

private lemma volterraNeumannSolution_convKernelCLM_eq_clamp01 (η f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    MeasureTheory.volterraNeumannSolution (convKernelCLM η) 0 f x =
      MeasureTheory.volterraNeumannSolution (convKernelCLM (clamp01 η)) 0 f x := by
  simp only [volterraNeumannSolution_apply]
  exact tsum_congr fun n ↦ iteratedVolterraOp_convKernelCLM_eq_clamp01 η f n hx

/-- Characterization of `IsVolterraSecondKindSolutionOn (convKernelCLM η) 0 1 f u` via
`halfLineConv`. -/
theorem isVolterraSecondKindSolutionOn_convKernelCLM_iff {η f u : ℝ → ℝ} :
    MeasureTheory.IsVolterraSecondKindSolutionOn (convKernelCLM η) 0 1 f u ↔
      ContinuousOn u (Icc (0 : ℝ) 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, u x - halfLineConv η u x = f x := by
  rw [isVolterraSecondKindSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [volterraOp_convKernelCLM_eq_halfLineConv η u hx.1]

/-- Continuity of `volterraInvOp ζ η` on `[0, 1]`. -/
theorem continuousOn_volterraInvOp {ζ η : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    ContinuousOn (volterraInvOp ζ η) (Icc (0 : ℝ) 1) :=
  (continuousOn_volterraNeumannSolution zero_le_one
    (continuousOn_convKernelCLM_clamp01 hη) hζ).congr fun _ hx ↦
    volterraNeumannSolution_convKernelCLM_eq_clamp01 η ζ hx

/-- `volterraInvOp ζ η` solves the second-kind Volterra equation `u - η * u = ζ` on `[0, 1]`. -/
theorem isVolterraSecondKindSolutionOn_volterraInvOp {ζ η : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    MeasureTheory.IsVolterraSecondKindSolutionOn (convKernelCLM η) 0 1 ζ (volterraInvOp ζ η) := by
  have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (continuousOn_convKernelCLM_clamp01 hη) hζ
  rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff] at hsol ⊢
  refine ⟨continuousOn_volterraInvOp hζ hη, fun x hx ↦ ?_⟩
  have heq : EqOn (volterraInvOp ζ η)
      (volterraNeumannSolution (convKernelCLM (clamp01 η)) 0 ζ) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ volterraNeumannSolution_convKernelCLM_eq_clamp01 η ζ hy
  rw [heq hx, halfLineConv_congr_Icc clamp01_eqOn.symm heq hx]
  exact hsol.2 x hx

/-- Pointwise backstepping equation `backsteppingOp (volterraInvOp ζ η) η x = ζ x` on `[0, 1]`. -/
theorem backsteppingOp_volterraInvOp {ζ η : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    backsteppingOp (volterraInvOp ζ η) η x = ζ x := by
  have hsol := isVolterraSecondKindSolutionOn_volterraInvOp hζ hη
  rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff] at hsol
  exact hsol.2 x hx

/-- Uniqueness for `volterraInvOp ζ η` on `[0, 1]`. -/
theorem eqOn_volterraInvOp_of_backsteppingOp_eq {ξ ζ η : ℝ → ℝ}
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    (heq : EqOn (backsteppingOp ξ η) ζ (Icc (0 : ℝ) 1)) :
    EqOn ξ (volterraInvOp ζ η) (Icc (0 : ℝ) 1) := by
  have hζ : ContinuousOn ζ (Icc (0 : ℝ) 1) :=
    (continuousOn_backsteppingOp hξ hη).congr fun x hx ↦ (heq hx).symm
  have h1 : IsVolterraSecondKindSolutionOn (convKernelCLM (clamp01 η)) 0 1 ζ ξ := by
    rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff]
    refine ⟨hξ, fun x hx ↦ ?_⟩
    rw [halfLineConv_congr_Icc clamp01_eqOn (fun _ _ ↦ rfl) hx]
    exact heq hx
  have h2 : IsVolterraSecondKindSolutionOn (convKernelCLM (clamp01 η)) 0 1 ζ
      (volterraInvOp ζ η) := by
    rw [isVolterraSecondKindSolutionOn_convKernelCLM_iff]
    refine ⟨continuousOn_volterraInvOp hζ hη, fun x hx ↦ ?_⟩
    rw [halfLineConv_congr_Icc clamp01_eqOn (fun _ _ ↦ rfl) hx]
    exact backsteppingOp_volterraInvOp hζ hη hx
  exact h1.eqOn (continuousOn_convKernelCLM_clamp01 hη) h2

/-- Congruence of `volterraInvOp` on `[0, 1]`. -/
theorem volterraInvOp_congr_Icc {ζ₁ ζ₂ η₁ η₂ : ℝ → ℝ}
    (hζ₁ : ContinuousOn ζ₁ (Icc (0 : ℝ) 1)) (hη₁ : ContinuousOn η₁ (Icc (0 : ℝ) 1))
    (hζ : EqOn ζ₁ ζ₂ (Icc (0 : ℝ) 1)) (hη : EqOn η₁ η₂ (Icc (0 : ℝ) 1)) :
    EqOn (volterraInvOp ζ₁ η₁) (volterraInvOp ζ₂ η₂) (Icc (0 : ℝ) 1) := by
  have hη₂ : ContinuousOn η₂ (Icc (0 : ℝ) 1) := hη₁.congr fun _ hx ↦ (hη hx).symm
  refine eqOn_volterraInvOp_of_backsteppingOp_eq (continuousOn_volterraInvOp hζ₁ hη₁) hη₂ ?_
  intro x hx
  rw [backsteppingOp_congr_Icc (fun _ _ ↦ rfl) hη.symm hx, backsteppingOp_volterraInvOp hζ₁ hη₁ hx,
    hζ hx]

/-- Continuity of `exactKernelOp η` on `[0, 1]`. -/
theorem continuousOn_exactKernelOp {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    ContinuousOn (exactKernelOp η) (Icc (0 : ℝ) 1) :=
  continuousOn_volterraInvOp hη.neg hη

/-- Kernel integral equation (eq. 1300):
`exactKernelOp η x - halfLineConv η (exactKernelOp η) x + η x = 0` on `[0, 1]`. -/
theorem exactKernelOp_eq {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exactKernelOp η x - halfLineConv η (exactKernelOp η) x + η x = 0 := by
  have h := backsteppingOp_volterraInvOp hη.neg hη hx
  rw [backsteppingOp_apply] at h
  change exactKernelOp η x - halfLineConv η (exactKernelOp η) x = -η x at h
  linarith

/-- Uniqueness for the kernel integral equation `k - η * k + η = 0` on `[0, 1]`. -/
theorem eqOn_exactKernelOp_of_eq {η k : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (0 : ℝ) 1)) (hk : ContinuousOn k (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, k x - halfLineConv η k x + η x = 0) :
    EqOn k (exactKernelOp η) (Icc (0 : ℝ) 1) := by
  refine eqOn_volterraInvOp_of_backsteppingOp_eq hk hη fun x hx ↦ ?_
  rw [backsteppingOp_apply]
  simp only [Pi.neg_apply]
  linarith [heq x hx]

/-- Congruence of `exactKernelOp` on `[0, 1]`. -/
theorem exactKernelOp_congr_Icc {η₁ η₂ : ℝ → ℝ}
    (hη₁ : ContinuousOn η₁ (Icc (0 : ℝ) 1)) (hη : EqOn η₁ η₂ (Icc (0 : ℝ) 1)) :
    EqOn (exactKernelOp η₁) (exactKernelOp η₂) (Icc (0 : ℝ) 1) :=
  volterraInvOp_congr_Icc hη₁.neg hη₁ (fun x hx ↦ by simp [hη hx]) hη

/-- **Appendix A Lemma 5 (`lem-invol`)**: $\mathcal{K}$ is an involution on $C^0([0, 1])$:
$\mathcal{K}(\mathcal{K}(\eta)) = \eta$ on $[0, 1]$. -/
theorem exactKernelOp_involution {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exactKernelOp (exactKernelOp η) x = η x := by
  have hk := continuousOn_exactKernelOp hη
  have heq : ∀ y ∈ Icc (0 : ℝ) 1,
      η y - halfLineConv (exactKernelOp η) η y + exactKernelOp η y = 0 := by
    intro y hy
    rw [halfLineConv_comm]
    linarith [exactKernelOp_eq hη hy]
  exact (eqOn_exactKernelOp_of_eq hk hη heq hx).symm

/-- `EqOn` form of Appendix A Lemma 5 (`lem-invol`). -/
theorem exactKernelOp_involution_eqOn {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    EqOn (exactKernelOp (exactKernelOp η)) η (Icc (0 : ℝ) 1) :=
  fun _ hx ↦ exactKernelOp_involution hη hx

/-- **Appendix A Lemma 6 (`lem-W`)**:
$\mathcal{W}(\zeta, \eta) = \mathcal{B}(\zeta, \mathcal{K}(\eta))$ on $[0, 1]$. -/
theorem volterraInvOp_eq_backsteppingOp {ζ η : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraInvOp ζ η x = backsteppingOp ζ (exactKernelOp η) x := by
  have hk := continuousOn_exactKernelOp hη
  have hu := continuousOn_backsteppingOp hζ hk
  have heq : EqOn (backsteppingOp (backsteppingOp ζ (exactKernelOp η)) η) ζ (Icc (0 : ℝ) 1) := by
    intro y hy
    have h1 : halfLineConv η (backsteppingOp ζ (exactKernelOp η)) y =
        halfLineConv η ζ y - halfLineConv η (halfLineConv (exactKernelOp η) ζ) y :=
      halfLineConv_sub_right_of_continuousOn hη hζ (continuousOn_halfLineConv hk hζ) hy
    have h2 : halfLineConv η (halfLineConv (exactKernelOp η) ζ) y =
        halfLineConv (halfLineConv η (exactKernelOp η)) ζ y :=
      (halfLineConv_assoc_of_continuousOn hη hk hζ hy).symm
    have hker : EqOn (halfLineConv η (exactKernelOp η)) (exactKernelOp η + η) (Icc (0 : ℝ) 1) :=
      fun z hz ↦ by simp only [Pi.add_apply]; linarith [exactKernelOp_eq hη hz]
    have h3 : halfLineConv (halfLineConv η (exactKernelOp η)) ζ y =
        halfLineConv (exactKernelOp η) ζ y + halfLineConv η ζ y := by
      rw [halfLineConv_congr_Icc hker (fun _ _ ↦ rfl) hy]
      exact halfLineConv_add_left_of_continuousOn hk hη hζ hy
    rw [backsteppingOp_apply, h1, h2, h3, backsteppingOp_apply]
    ring
  exact (eqOn_volterraInvOp_of_backsteppingOp_eq hu hη heq hx).symm

/-- Equivalence form of Appendix A Lemma 6 (eq. 1341):
$\mathcal{B}(\xi, \eta) = \zeta \iff \xi = \mathcal{B}(\zeta, \mathcal{K}(\eta))$ on $[0, 1]$. -/
theorem backsteppingOp_eq_iff {ξ ζ η : ℝ → ℝ}
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1)) (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1))
    (hη : ContinuousOn η (Icc (0 : ℝ) 1)) :
    EqOn (backsteppingOp ξ η) ζ (Icc (0 : ℝ) 1) ↔
      EqOn ξ (backsteppingOp ζ (exactKernelOp η)) (Icc (0 : ℝ) 1) := by
  constructor
  · intro h y hy
    rw [eqOn_volterraInvOp_of_backsteppingOp_eq hξ hη h hy,
      volterraInvOp_eq_backsteppingOp hζ hη hy]
  · intro h y hy
    have hW : EqOn (backsteppingOp ζ (exactKernelOp η)) (volterraInvOp ζ η) (Icc (0 : ℝ) 1) :=
      fun z hz ↦ (volterraInvOp_eq_backsteppingOp hζ hη hz).symm
    rw [backsteppingOp_congr_Icc h (fun _ _ ↦ rfl) hy,
      backsteppingOp_congr_Icc hW (fun _ _ ↦ rfl) hy]
    exact backsteppingOp_volterraInvOp hζ hη hy

/-- **Appendix A Lemma 7 (line 1350)**: The pair $(\eta, \zeta) \mapsto
(\mathcal{K}(\eta), \mathcal{B}(\zeta, \eta))$ is an involution on $C^0([0, 1])^2$. -/
theorem kernelBackstepping_pair_involution {η ζ : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (0 : ℝ) 1)) (hζ : ContinuousOn ζ (Icc (0 : ℝ) 1)) :
    EqOn (exactKernelOp (exactKernelOp η)) η (Icc (0 : ℝ) 1) ∧
      EqOn (backsteppingOp (backsteppingOp ζ η) (exactKernelOp η)) ζ (Icc (0 : ℝ) 1) := by
  refine ⟨exactKernelOp_involution_eqOn hη, ?_⟩
  refine (backsteppingOp_eq_iff (continuousOn_backsteppingOp hζ hη) hζ
    (continuousOn_exactKernelOp hη)).mpr fun x hx ↦ ?_
  exact backsteppingOp_congr_Icc (fun _ _ ↦ rfl) (exactKernelOp_involution_eqOn hη).symm hx

/-- Representation of `kernelDerivOp` via `backsteppingOp` (eq. 384). -/
theorem kernelDerivOp_eq_backsteppingOp {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelDerivOp β₀ β₁ x =
      backsteppingOp (fun y ↦ -β₁ y + halfLineConv β₁ (exactKernelOp β₀) y)
        (exactKernelOp β₀) x := by
  have hk₀ := continuousOn_exactKernelOp hβ₀
  have hconv := continuousOn_halfLineConv hβ₁ hk₀
  have hsub : halfLineConv (exactKernelOp β₀)
      (fun y ↦ -β₁ y + halfLineConv β₁ (exactKernelOp β₀) y) x =
      -halfLineConv β₁ (exactKernelOp β₀) x +
        halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x := by
    have hsplit := halfLineConv_add_right_of_continuousOn hk₀ hβ₁.neg hconv hx
    rw [show (fun y ↦ -β₁ y + halfLineConv β₁ (exactKernelOp β₀) y) =
        -β₁ + halfLineConv β₁ (exactKernelOp β₀) from rfl, hsplit, halfLineConv_neg_right,
      halfLineConv_comm (exactKernelOp β₀) β₁,
      halfLineConv_comm (exactKernelOp β₀) (halfLineConv β₁ (exactKernelOp β₀))]
  rw [backsteppingOp_apply, hsub, kernelDerivOp_apply]
  ring

/-- Continuity of `kernelDerivOp β₀ β₁` on `[0, 1]`. -/
theorem continuousOn_kernelDerivOp {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1)) :
    ContinuousOn (kernelDerivOp β₀ β₁) (Icc (0 : ℝ) 1) := by
  have hk₀ := continuousOn_exactKernelOp hβ₀
  have hconv := continuousOn_halfLineConv hβ₁ hk₀
  exact (hβ₁.neg.add (continuousOn_const.mul hconv)).sub (continuousOn_halfLineConv hconv hk₀)

/-- Congruence of `kernelDerivOp` on `[0, 1]`. -/
theorem kernelDerivOp_congr_Icc {β₀ β₀' β₁ β₁' : ℝ → ℝ}
    (hβ₀_cont : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₀ : EqOn β₀ β₀' (Icc (0 : ℝ) 1)) (hβ₁ : EqOn β₁ β₁' (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelDerivOp β₀ β₁ x = kernelDerivOp β₀' β₁' x := by
  have hk₀ := exactKernelOp_congr_Icc hβ₀_cont hβ₀
  simp only [kernelDerivOp_apply]
  have hconv : EqOn (halfLineConv β₁ (exactKernelOp β₀))
      (halfLineConv β₁' (exactKernelOp β₀')) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ halfLineConv_congr_Icc hβ₁ hk₀ hy
  rw [hβ₁ hx, hconv hx, halfLineConv_congr_Icc hconv hk₀ hx]

/-- Converse to Appendix A Lemma 8: `kernelDerivOp β₀ β₁` solves the differentiated kernel
Volterra equation (eq. 1381) on `[0, 1]`. -/
theorem kernelDerivOp_volterra_eq {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelDerivOp β₀ β₁ x - halfLineConv β₀ (kernelDerivOp β₀ β₁) x + β₁ x -
      halfLineConv β₁ (exactKernelOp β₀) x = 0 := by
  let ζ₁ : ℝ → ℝ := fun y ↦ -β₁ y + halfLineConv β₁ (exactKernelOp β₀) y
  have hζ₁ : ContinuousOn ζ₁ (Icc (0 : ℝ) 1) :=
    hβ₁.neg.add (continuousOn_halfLineConv hβ₁ (continuousOn_exactKernelOp hβ₀))
  have hback : backsteppingOp (kernelDerivOp β₀ β₁) β₀ x = ζ₁ x :=
    ((backsteppingOp_eq_iff (continuousOn_kernelDerivOp hβ₀ hβ₁) hζ₁ hβ₀).mpr
      fun y hy ↦ kernelDerivOp_eq_backsteppingOp hβ₀ hβ₁ hy) hx
  rw [backsteppingOp_apply] at hback
  dsimp [ζ₁] at hback
  linarith

/-- **Appendix A Lemma 8 (`lem-k0k1`)**: Any continuous solution `k₁` of
`k₁ - β₀ * k₁ + β₁ - β₁ * K(β₀) = 0` on `[0, 1]` agrees with `kernelDerivOp β₀ β₁`. -/
theorem kernelDerivOp_eq_of_volterra {β₀ β₁ k₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hk₁ : ContinuousOn k₁ (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1,
      k₁ x - halfLineConv β₀ k₁ x + β₁ x - halfLineConv β₁ (exactKernelOp β₀) x = 0) :
    EqOn k₁ (kernelDerivOp β₀ β₁) (Icc (0 : ℝ) 1) := by
  let ζ₁ : ℝ → ℝ := fun y ↦ -β₁ y + halfLineConv β₁ (exactKernelOp β₀) y
  have hζ₁ : ContinuousOn ζ₁ (Icc (0 : ℝ) 1) :=
    hβ₁.neg.add (continuousOn_halfLineConv hβ₁ (continuousOn_exactKernelOp hβ₀))
  have hback : EqOn (backsteppingOp k₁ β₀) ζ₁ (Icc (0 : ℝ) 1) := fun x hx ↦ by
    rw [backsteppingOp_apply]; dsimp [ζ₁]; linarith [heq x hx]
  have hsol := (backsteppingOp_eq_iff hk₁ hζ₁ hβ₀).mp hback
  intro x hx
  rw [hsol hx, ← kernelDerivOp_eq_backsteppingOp hβ₀ hβ₁ hx]

/-- Variant of Appendix A Lemma 8 accepting an explicit `k₀` equal to `exactKernelOp β₀`
on `[0, 1]`. -/
theorem kernelDerivOp_eq_of_volterra_eqOn {β₀ β₁ k₀ k₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hk₁ : ContinuousOn k₁ (Icc (0 : ℝ) 1))
    (hk₀ : EqOn k₀ (exactKernelOp β₀) (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1,
      k₁ x - halfLineConv β₀ k₁ x + β₁ x - halfLineConv β₁ k₀ x = 0) :
    EqOn k₁ (kernelDerivOp β₀ β₁) (Icc (0 : ℝ) 1) := by
  refine kernelDerivOp_eq_of_volterra hβ₀ hβ₁ hk₁ fun x hx ↦ ?_
  rw [← halfLineConv_congr_Icc (fun _ _ ↦ rfl) hk₀ hx]
  exact heq x hx

end BacksteppingOperators

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Convolution of constant `1` with `-exp` on `[0, 1]`. -/
theorem halfLineConv_const_one_neg_exp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (fun _ ↦ (1 : ℝ)) (fun y ↦ -Real.exp y) x = 1 - Real.exp x := by
  rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hx.1]
  simp only [mul_one, intervalIntegral.integral_neg, integral_exp, Real.exp_zero]
  ring

/-- Concrete evaluation of `exactKernelOp` on constant `η = 1`:
`exactKernelOp (fun _ ↦ 1) x = -Real.exp x` on `[0, 1]`. -/
theorem exactKernelOp_const_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exactKernelOp (fun _ ↦ (1 : ℝ)) x = -Real.exp x := by
  have h1 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) := continuousOn_const
  have hexp : ContinuousOn (fun y : ℝ ↦ -Real.exp y) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.neg).continuousOn
  have heq : ∀ y ∈ Icc (0 : ℝ) 1,
      (-Real.exp y) - halfLineConv (fun _ ↦ (1 : ℝ)) (fun z ↦ -Real.exp z) y + 1 = 0 := by
    intro y hy
    rw [halfLineConv_const_one_neg_exp hy]
    ring
  exact (eqOn_exactKernelOp_of_eq h1 hexp heq hx).symm

/-- Concrete involution witness on `[0, 1]`:
`exactKernelOp (fun y ↦ -Real.exp y) x = 1`. -/
theorem exactKernelOp_neg_exp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exactKernelOp (fun y ↦ -Real.exp y) x = 1 := by
  have h1 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) := continuousOn_const
  have hcongr : EqOn (exactKernelOp (fun _ : ℝ ↦ (1 : ℝ))) (fun y ↦ -Real.exp y) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ exactKernelOp_const_one hy
  rw [← exactKernelOp_congr_Icc (continuousOn_exactKernelOp h1) hcongr hx]
  exact exactKernelOp_involution h1 hx

end ConcreteWitnesses

end Papers.arxiv_2401_07862
