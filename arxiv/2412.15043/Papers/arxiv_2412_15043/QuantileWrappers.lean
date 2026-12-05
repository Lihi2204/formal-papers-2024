/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import PaperLib.Probability.SakhanenkoQuantile.CondQuantile
public import Papers.arxiv_2412_15043.Defs

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Quantile and Conditional Quantile Coupling Wrappers

Formalization of Section 4 of Grama and Nussbaum, wrapping the 1D and
conditional Sakhanenko quantile deviation inequalities and the two-sum conditional quantile
reconstruction on arbitrary probability spaces `(Ω', P')` and `(Ω, P)`.

## Main declarations

* `Papers.arxiv_2412_15043.quantileCoupling`, `*_def`, `measurable_quantileCoupling`,
  `hasLaw_quantileCoupling_of_pos`, `hasLaw_quantileCoupling`, `integral_sq_eq_of_hasLaw`,
  `integral_sq_eq_finsetSumLaw`, and `Papers.arxiv_2412_15043.lemma_L_Q1`: 1D quantile coupling.
* `Papers.arxiv_2412_15043.condQuantileDiff`, `condReconstructLeft`, `condReconstructRight`,
  `*_def`, measurability lemmas, and `Papers.arxiv_2412_15043.prop_R_Q1`: repaired conditional
  quantile reconstruction.
* `Papers.arxiv_2412_15043.prop_R_Q1_raw_counterexample`: counterexamples to both literal typos in
  Proposition `\label{R Q1}` (variance ratio and wrong sign in `X̃₂`).
* `Papers.arxiv_2412_15043.lemma_L_Q2`: Sakhanenko conditional quantile deviation wrapper.

## Source correspondence

* `main.tex`: Section 4 (`\label{sec:QT}`, lines 595–747): Lemma
  `\label{L Q1}` (642–672), Proposition `\label{R Q1}` (674–730), Lemma `\label{L Q2}` (735–746).

## Formalization Notes

* `main.tex:684–685` writes `Bᵢ = E' Xᵢ²` (giving variance ratios `v₁ / v₂`, `v₂ / v₁`) instead of
  `√(E' Xᵢ²)` (`prop_R_Q1_raw_counterexample`, part 1).
* `main.tex:701–703` prints `T₀` for `T̃₀` and `X̃₂ = α₀⁻¹ (T̃₀ - α₂ X̃₀)` instead of
  `α₀⁻¹ (α₂ X̃₀ - T̃₀)` (`prop_R_Q1_raw_counterexample`, part 2).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Second-Moment Identity and 1D Quantile Coupling -/

section QuantileCoupling

/-- Second-moment equality for a real random variable `X` having law `ν` under `P'`. -/
lemma integral_sq_eq_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ν : Measure ℝ} {X : Ω' → ℝ} (hX : HasLaw X ν P') :
    ∫ ω', X ω' ^ 2 ∂P' = ∫ x, x ^ 2 ∂ν := by
  rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]

/-- Second-moment equality between `X` under `P'` and `finsetSumLaw μ`. -/
lemma integral_sq_eq_finsetSumLaw {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {n : ℕ} {μ : Fin n → Measure ℝ} {X : Ω' → ℝ} (hX : HasLaw X (finsetSumLaw μ) P') :
    ∫ ω', X ω' ^ 2 ∂P' = ∫ x, x ^ 2 ∂finsetSumLaw μ :=
  integral_sq_eq_of_hasLaw hX

/-- Quantile coupling transporting centered Gaussian `N` of variance `Bsq` to `P'.map X`. -/
noncomputable def quantileCoupling {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') (X : Ω' → ℝ) (N : Ω → ℝ) (Bsq : ℝ) (ω : Ω) : ℝ :=
  (P'.map X).quantile (cdf (gaussianReal 0 Bsq.toNNReal) (N ω))

/-- Unfolding identity for `quantileCoupling`. -/
lemma quantileCoupling_def {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') (X : Ω' → ℝ) (N : Ω → ℝ) (Bsq : ℝ) (ω : Ω) :
    quantileCoupling P' X N Bsq ω =
      (P'.map X).quantile (cdf (gaussianReal 0 Bsq.toNNReal) (N ω)) := by rfl

/-- Measurability of `quantileCoupling P' X N Bsq` when `N` is measurable. -/
@[fun_prop]
lemma measurable_quantileCoupling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (X : Ω' → ℝ) {N : Ω → ℝ} (hN : Measurable N) (Bsq : ℝ) :
    Measurable (quantileCoupling P' X N Bsq) := by
  rw [show quantileCoupling P' X N Bsq =
      (P'.map X).quantile ∘ cdf (gaussianReal 0 Bsq.toNNReal) ∘ N from
    funext fun ω ↦ quantileCoupling_def P' X N Bsq ω]
  exact (Measure.measurable_quantile _).comp
    (((cdf (gaussianReal 0 Bsq.toNNReal)).mono.measurable).comp hN)

/-- Law preservation for `quantileCoupling` when `0 < Bsq` and `N ~ gaussianReal 0 Bsq.toNNReal`. -/
theorem hasLaw_quantileCoupling_of_pos
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω' → ℝ} (hX_aem : AEMeasurable X P') {N : Ω → ℝ} {Bsq : ℝ} (hBsq_pos : 0 < Bsq)
    (hN : HasLaw N (gaussianReal 0 Bsq.toNNReal) P) :
    HasLaw (quantileCoupling P' X N Bsq) (P'.map X) P := by
  have _ : IsProbabilityMeasure (P'.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
  let f : ℝ → ℝ := fun y ↦ (P'.map X).quantile (cdf (gaussianReal 0 Bsq.toNNReal) y)
  have hf_m : Measurable f :=
    (Measure.measurable_quantile _).comp (cdf (gaussianReal 0 Bsq.toNNReal)).mono.measurable
  rw [show quantileCoupling P' X N Bsq = f ∘ N from
    funext fun ω ↦ quantileCoupling_def P' X N Bsq ω]
  exact HasLaw.comp ⟨hf_m.aemeasurable,
    map_quantile_cdf_gaussianReal (P'.map X) (Real.toNNReal_pos.mpr hBsq_pos).ne'⟩ hN

/-- Law preservation for `quantileCoupling` when `X` is a smooth Sakhanenko sum. -/
theorem hasLaw_quantileCoupling
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ} (hs : IsSmoothSakhanenkoSum μ lam mu)
    {X : Ω' → ℝ} (hX_m : Measurable X) (hX : HasLaw X (finsetSumLaw μ) P')
    {N : Ω → ℝ} {Bsq : ℝ} (hBsq : Bsq = ∫ ω', X ω' ^ 2 ∂P')
    (hN : HasLaw N (gaussianReal 0 Bsq.toNNReal) P) :
    HasLaw (quantileCoupling P' X N Bsq) (P'.map X) P := by
  have hBsq_pos : 0 < Bsq := by
    rw [hBsq, integral_sq_eq_finsetSumLaw hX]; exact hs.1.integral_sq_finsetSumLaw_pos
  exact hasLaw_quantileCoupling_of_pos hX_m.aemeasurable hBsq_pos hN

/-- Wrapper for the Sakhanenko 1D quantile coupling inequality on arbitrary
spaces `(Ω', P')` and `Ω`. -/
theorem lemma_L_Q1 :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
        {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ},
        IsSmoothSakhanenkoSum μ lam mu →
        ∀ {X : Ω' → ℝ}, HasLaw X (finsetSumLaw μ) P' → ∀ (N : Ω → ℝ),
          let Bsq : ℝ := ∫ ω', X ω' ^ 2 ∂P'
          let B : ℝ := Real.sqrt Bsq
          c₃ ≤ lam * B → ∀ ω : Ω,
            let q : ℝ := quantileCoupling P' X N Bsq ω
            |q| ≤ c₂ * lam * Bsq → |q - N ω| ≤ c₁ / lam * (1 + q ^ 2 / Bsq) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev⟩ := sakhanenko_quantile_dev_le
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  intro Ω Ω' _ P' n μ lam mu hs X hX N Bsq B hc₃_le ω q hq
  have hBsq_eq : Bsq = ∫ x, x ^ 2 ∂finsetSumLaw μ := integral_sq_eq_finsetSumLaw hX
  have hq_eq : q = (finsetSumLaw μ).quantile (cdf (gaussianReal 0 Bsq.toNNReal) (N ω)) := by
    dsimp only [q]; rw [quantileCoupling_def, hX.map_eq]
  have hres := (hdev hs (by rwa [← hBsq_eq]) (N ω)).1
  rw [← hBsq_eq, ← hq_eq] at hres
  exact hres hq

end QuantileCoupling

/-! ### Repaired Two-Sum Conditional Quantile Reconstruction -/

section CondQuantileReconstruct

/-- Ratio of square roots equals square root of ratio for nonnegative `v₁`. -/
lemma sqrt_div_sqrt_eq_sqrt_div {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) :
    Real.sqrt v₁ / Real.sqrt v₂ = Real.sqrt (v₁ / v₂) :=
  (Real.sqrt_div hv₁ v₂).symm

/-- Repaired conditional quantile difference `T̃₀` transporting `α₂ * N₁ - α₁ * N₂` given `X̃₀`
using standard-deviation ratios `α₁ = √v₁ / √v₂` and `α₂ = √v₂ / √v₁`. -/
noncomputable def condQuantileDiff {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  let v₁ := ∫ ω', X₁ ω' ^ 2 ∂P'; let v₂ := ∫ ω', X₂ ω' ^ 2 ∂P'
  let α₁ := Real.sqrt v₁ / Real.sqrt v₂; let α₂ := Real.sqrt v₂ / Real.sqrt v₁
  condQuantileMap
    (condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
    (v₁ + v₂).toNNReal (Xtilde0 ω) (α₂ * N₁ ω - α₁ * N₂ ω)

/-- Unfolding identity for `condQuantileDiff`. -/
lemma condQuantileDiff_def {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) :
    condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω =
      let v₁ := ∫ ω', X₁ ω' ^ 2 ∂P'; let v₂ := ∫ ω', X₂ ω' ^ 2 ∂P'
      let α₁ := Real.sqrt v₁ / Real.sqrt v₂; let α₂ := Real.sqrt v₂ / Real.sqrt v₁
      condQuantileMap
        (condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
        (v₁ + v₂).toNNReal (Xtilde0 ω) (α₂ * N₁ ω - α₁ * N₂ ω) := by rfl

/-- Left linear reconstruction `X̃₁ = (α₁ + α₂)⁻¹ * (T̃₀ + α₁ * X̃₀)`. -/
noncomputable def condReconstructLeft {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  let α₁ := Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P')
  let α₂ := Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P')
  linearReconstructLeft α₁ α₂ (Xtilde0 ω) (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω)

/-- Unfolding identity for `condReconstructLeft`. -/
lemma condReconstructLeft_def {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) :
    condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂ ω =
      let α₁ := Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P')
      let α₂ := Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P')
      linearReconstructLeft α₁ α₂ (Xtilde0 ω)
        (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω) := by rfl

/-- Right linear reconstruction `X̃₂ = (α₁ + α₂)⁻¹ * (α₂ * X̃₀ - T̃₀)`. -/
noncomputable def condReconstructRight {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  let α₁ := Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P')
  let α₂ := Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P')
  linearReconstructRight α₁ α₂ (Xtilde0 ω) (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω)

/-- Unfolding identity for `condReconstructRight`. -/
lemma condReconstructRight_def {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ)
    (Xtilde0 N₁ N₂ : Ω → ℝ) (ω : Ω) :
    condReconstructRight P' X₁ X₂ Xtilde0 N₁ N₂ ω =
      let α₁ := Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P')
      let α₂ := Real.sqrt (∫ ω', X₂ ω' ^ 2 ∂P') / Real.sqrt (∫ ω', X₁ ω' ^ 2 ∂P')
      linearReconstructRight α₁ α₂ (Xtilde0 ω)
        (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω) := by rfl

/-- Measurability of `condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂`. -/
lemma measurable_condQuantileDiff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ) {Xtilde0 N₁ N₂ : Ω → ℝ}
    (hv : 0 < ∫ ω', X₁ ω' ^ 2 ∂P' + ∫ ω', X₂ ω' ^ 2 ∂P')
    (hX0 : Measurable Xtilde0) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) :
    Measurable (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂) := by
  let v₁ := ∫ ω', X₁ ω' ^ 2 ∂P'; let v₂ := ∫ ω', X₂ ω' ^ 2 ∂P'
  let α₁ := Real.sqrt v₁ / Real.sqrt v₂; let α₂ := Real.sqrt v₂ / Real.sqrt v₁
  rw [show condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ = fun ω ↦ condQuantileMap
      (condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
      (v₁ + v₂).toNNReal (Xtilde0 ω) (α₂ * N₁ ω - α₁ * N₂ ω) from
    funext fun ω ↦ condQuantileDiff_def P' X₁ X₂ Xtilde0 N₁ N₂ ω]
  exact (measurable_condQuantileMap _ (Real.toNNReal_pos.mpr hv).ne').comp
    (hX0.prodMk ((measurable_const.mul hN₁).sub (measurable_const.mul hN₂)))

/-- Measurability of `condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂`. -/
lemma measurable_condReconstructLeft {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ) {Xtilde0 N₁ N₂ : Ω → ℝ}
    (hv : 0 < ∫ ω', X₁ ω' ^ 2 ∂P' + ∫ ω', X₂ ω' ^ 2 ∂P')
    (hX0 : Measurable Xtilde0) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) :
    Measurable (condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂) := by
  rw [show condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂ =
      fun ω ↦ linearReconstructLeft _ _ (Xtilde0 ω) (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω)
    from funext fun ω ↦ condReconstructLeft_def P' X₁ X₂ Xtilde0 N₁ N₂ ω]
  exact (measurable_linearReconstructLeft _ _).comp
    (hX0.prodMk (measurable_condQuantileDiff P' X₁ X₂ hv hX0 hN₁ hN₂))

/-- Measurability of `condReconstructRight P' X₁ X₂ Xtilde0 N₁ N₂`. -/
lemma measurable_condReconstructRight {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (X₁ X₂ : Ω' → ℝ) {Xtilde0 N₁ N₂ : Ω → ℝ}
    (hv : 0 < ∫ ω', X₁ ω' ^ 2 ∂P' + ∫ ω', X₂ ω' ^ 2 ∂P')
    (hX0 : Measurable Xtilde0) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) :
    Measurable (condReconstructRight P' X₁ X₂ Xtilde0 N₁ N₂) := by
  rw [show condReconstructRight P' X₁ X₂ Xtilde0 N₁ N₂ =
      fun ω ↦ linearReconstructRight _ _ (Xtilde0 ω) (condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂ ω)
    from funext fun ω ↦ condReconstructRight_def P' X₁ X₂ Xtilde0 N₁ N₂ ω]
  exact (measurable_linearReconstructRight _ _).comp
    (hX0.prodMk (measurable_condQuantileDiff P' X₁ X₂ hv hX0 hN₁ hN₂))

/-- Repaired conditional quantile decomposition: given independent `X₁, X₂` with
positive second moments `(v₁, v₂)`, independent centered Gaussians `(N₁, N₂)` independent of `W`,
and `X̃₀ =ᵐ[P] g (N₁ + N₂, W)` with law `P'.map (X₁ + X₂)`, the reconstructions `(X̃₁, X̃₂)`
satisfy `X̃₁ + X̃₂ = X̃₀`, `α₂ X̃₁ - α₁ X̃₂ = T̃₀`, `IndepFun X̃₁ X̃₂ P`, matching marginal laws,
and joint Borel measurability in `(X̃₀, N₁, N₂)`. -/
theorem prop_R_Q1
    {Ω Ω' γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₁ X₂ : Ω' → ℝ} (hX₁_m : Measurable X₁) (hX₂_m : Measurable X₂) (hindX : IndepFun X₁ X₂ P')
    (hv₁ : 0 < ∫ ω', X₁ ω' ^ 2 ∂P') (hv₂ : 0 < ∫ ω', X₂ ω' ^ 2 ∂P')
    {N₁ N₂ : Ω → ℝ}
    (hN₁_law : HasLaw N₁ (gaussianReal 0 (∫ ω', X₁ ω' ^ 2 ∂P').toNNReal) P)
    (hN₂_law : HasLaw N₂ (gaussianReal 0 (∫ ω', X₂ ω' ^ 2 ∂P').toNNReal) P)
    (hindN : IndepFun N₁ N₂ P) {W : Ω → γ} (hW_meas : AEMeasurable W P)
    (hindNW : IndepFun (fun ω ↦ (N₁ ω, N₂ ω)) W P) {g : ℝ × γ → ℝ} (hg_meas : Measurable g)
    {Xtilde0 : Ω → ℝ} (hX0_eq : Xtilde0 =ᵐ[P] fun ω ↦ g (N₁ ω + N₂ ω, W ω))
    (hX0_law : HasLaw Xtilde0 (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P) :
    let v₁ := ∫ ω', X₁ ω' ^ 2 ∂P'; let v₂ := ∫ ω', X₂ ω' ^ 2 ∂P'
    let α₁ := Real.sqrt v₁ / Real.sqrt v₂; let α₂ := Real.sqrt v₂ / Real.sqrt v₁
    let Ttilde0 := condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂
    let Xtilde1 := condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂
    let Xtilde2 := condReconstructRight P' X₁ X₂ Xtilde0 N₁ N₂
    (∀ ω, Xtilde1 ω + Xtilde2 ω = Xtilde0 ω) ∧
      (∀ ω, α₂ * Xtilde1 ω - α₁ * Xtilde2 ω = Ttilde0 ω) ∧
      IndepFun Xtilde1 Xtilde2 P ∧
      HasLaw Xtilde1 (P'.map X₁) P ∧ HasLaw Xtilde2 (P'.map X₂) P ∧
      ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ, Measurable Φ ∧
        ∀ ω, (Xtilde1 ω, Xtilde2 ω) = Φ (Xtilde0 ω, N₁ ω, N₂ ω) := by
  intro v₁ v₂ α₁ α₂ Ttilde0 Xtilde1 Xtilde2
  have hα₁_pos : 0 < α₁ := div_pos (Real.sqrt_pos.mpr hv₁) (Real.sqrt_pos.mpr hv₂)
  have hα₂_pos : 0 < α₂ := div_pos (Real.sqrt_pos.mpr hv₂) (Real.sqrt_pos.mpr hv₁)
  have hv_ne : (v₁ + v₂).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (add_pos hv₁ hv₂)).ne'
  obtain ⟨_, hV₀_law, _, h_pair_indep⟩ :=
    indepFun_sum_weightedDiff_gaussian (γ := γ) hv₁ hv₂ hN₁_law hN₂_law hindN
  rw [← sqrt_div_sqrt_eq_sqrt_div hv₁.le,
    ← sqrt_div_sqrt_eq_sqrt_div hv₂.le] at hV₀_law h_pair_indep
  have hind_X0_V0 : IndepFun Xtilde0 (fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω) P :=
    ((h_pair_indep hW_meas hindNW).comp hg_meas measurable_id).congr
      hX0_eq.symm EventuallyEq.rfl
  have hκ_dis := compProd_map_condDistrib (μ := P') (hX₁_m.add hX₂_m).aemeasurable
    ((hX₁_m.const_mul α₂).sub (hX₂_m.const_mul α₁)).aemeasurable
  obtain ⟨hsum, hdiff, _, hind_rec, hlaw1, hlaw2, hΦ⟩ := condQuantile_linearReconstruct
    hX₁_m.aemeasurable hX₂_m.aemeasurable hindX hα₁_pos hα₂_pos hκ_dis hv_ne
    hX0_law hV₀_law hind_X0_V0
  rw [show Xtilde1 = fun ω ↦ linearReconstructLeft α₁ α₂ (Xtilde0 ω) (Ttilde0 ω) from
      funext fun ω ↦ condReconstructLeft_def P' X₁ X₂ Xtilde0 N₁ N₂ ω,
    show Xtilde2 = fun ω ↦ linearReconstructRight α₁ α₂ (Xtilde0 ω) (Ttilde0 ω) from
      funext fun ω ↦ condReconstructRight_def P' X₁ X₂ Xtilde0 N₁ N₂ ω,
    show Ttilde0 = fun ω ↦ condQuantileMap
        (condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
        (v₁ + v₂).toNNReal (Xtilde0 ω) (α₂ * N₁ ω - α₁ * N₂ ω) from
      funext fun ω ↦ condQuantileDiff_def P' X₁ X₂ Xtilde0 N₁ N₂ ω]
  exact ⟨hsum, hdiff, hind_rec, hlaw1, hlaw2, hΦ⟩

end CondQuantileReconstruct

/-! ### Concrete Counterexamples to Literal Typos in Conditional Quantile Reconstruction -/

section Counterexample

private lemma integral_bool_two_point (f : Bool → ℝ) :
    let ν : Measure Bool :=
      (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
    ∫ b : Bool, f b ∂ν = (1 / 3 : ℝ) * f true + (2 / 3 : ℝ) * f false := by
  intro ν
  have h1 : Integrable f ((1 / 3 : ℝ≥0) • Measure.dirac true) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((2 / 3 : ℝ≥0) • Measure.dirac false) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  dsimp only [ν]
  rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def]
  norm_num

/-- Concrete counterexample refuting both literal typos in Section 4:
1. Variance ratio weights `α₁ = 1/4`, `α₂ = 4` for `(v₁, v₂) = (1, 4)` give covariance `3 ≠ 0`.
2. Wrong sign `X̃₂_raw = α₀⁻¹ * (T̃₀ - α₂ X̃₀)` on asymmetric `{2, -1}` summands gives `-X̃₂` with
   the wrong law and violates `X̃₁ + X̃₂_raw = X̃₀`. -/
theorem prop_R_Q1_raw_counterexample :
    (let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 4)
     let N₁ : ℝ × ℝ → ℝ := Prod.fst; let N₂ : ℝ × ℝ → ℝ := Prod.snd
     let N₀ : ℝ × ℝ → ℝ := fun ω ↦ N₁ ω + N₂ ω
     let V₀_raw : ℝ × ℝ → ℝ := fun ω ↦ 4 * N₁ ω - (1 / 4 : ℝ) * N₂ ω
     HasLaw N₁ (gaussianReal 0 1) P ∧ HasLaw N₂ (gaussianReal 0 4) P ∧ IndepFun N₁ N₂ P ∧
       ∫ ω, N₀ ω ∂P = 0 ∧ ∫ ω, V₀_raw ω ∂P = 0 ∧
       ∫ ω, N₀ ω * V₀_raw ω ∂P = 3 ∧ ∫ ω, N₀ ω * V₀_raw ω ∂P ≠ 0 ∧
       ¬ IndepFun N₀ V₀_raw P) ∧
    (let ν : Measure Bool :=
       (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
     let P' : Measure (Bool × Bool) := ν.prod ν
     let X₁ : Bool × Bool → ℝ := fun ω' ↦ if ω'.1 then 2 else -1
     let X₂ : Bool × Bool → ℝ := fun ω' ↦ if ω'.2 then 2 else -1
     let P : Measure (ℝ × ℝ) := (gaussianReal 0 2).prod (gaussianReal 0 2)
     let N₁ : ℝ × ℝ → ℝ := Prod.fst; let N₂ : ℝ × ℝ → ℝ := Prod.snd
     let Xtilde0 := quantileCoupling P' (fun ω' ↦ X₁ ω' + X₂ ω') (fun ω ↦ N₁ ω + N₂ ω) 4
     let Ttilde0 := condQuantileDiff P' X₁ X₂ Xtilde0 N₁ N₂
     let Xtilde1 := condReconstructLeft P' X₁ X₂ Xtilde0 N₁ N₂
     let Xtilde2_raw : ℝ × ℝ → ℝ := fun ω ↦ (2 : ℝ)⁻¹ * (Ttilde0 ω - Xtilde0 ω)
     IsProbabilityMeasure ν ∧ IsProbabilityMeasure P' ∧ IndepFun X₁ X₂ P' ∧
       ∫ ω', X₁ ω' ∂P' = 0 ∧ ∫ ω', X₂ ω' ∂P' = 0 ∧
       ∫ ω', X₁ ω' ^ 2 ∂P' = 2 ∧ ∫ ω', X₂ ω' ^ 2 ∂P' = 2 ∧
       HasLaw Xtilde0 (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P ∧
       (P.map Xtilde2_raw) {(1 : ℝ)} = (2 / 3 : ℝ≥0∞) ∧ (P'.map X₂) {(1 : ℝ)} = 0 ∧
       ¬ HasLaw Xtilde2_raw (P'.map X₂) P ∧
       ¬ (∀ᵐ ω ∂P, Xtilde1 ω + Xtilde2_raw ω = Xtilde0 ω)) := by
  refine ⟨?_, ?_⟩
  · intro P N₁ N₂ N₀ V₀_raw
    have hN₁ : HasLaw N₁ (gaussianReal 0 1) P := measurePreserving_fst.hasLaw
    have hN₂ : HasLaw N₂ (gaussianReal 0 4) P := measurePreserving_snd.hasLaw
    have hindN : IndepFun N₁ N₂ P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, hN₁.map_eq, hN₂.map_eq]
      exact Measure.map_id
    have hint1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
      simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
    have hint4 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 4) := by
      simpa using TauCeti.integrable_pow_gaussianReal 0 4 1
    have hf1 : Integrable N₁ P := hint1.comp_fst (gaussianReal 0 4)
    have hf2 : Integrable N₂ P := hint4.comp_snd (gaussianReal 0 1)
    have hf1_sq : Integrable (fun ω : ℝ × ℝ ↦ ω.1 ^ 2) P :=
      (TauCeti.integrable_pow_gaussianReal 0 1 2).comp_fst (gaussianReal 0 4)
    have hf2_sq : Integrable (fun ω : ℝ × ℝ ↦ ω.2 ^ 2) P :=
      (TauCeti.integrable_pow_gaussianReal 0 4 2).comp_snd (gaussianReal 0 1)
    have hf_mul : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) P := hint1.mul_prod hint4
    have hI1 : ∫ ω, N₁ ω ∂P = 0 := by
      change ∫ ω : ℝ × ℝ, id ω.1 ∂P = 0
      rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id, hN₁.map_eq]
      exact integral_id_gaussianReal
    have hI2 : ∫ ω, N₂ ω ∂P = 0 := by
      change ∫ ω : ℝ × ℝ, id ω.2 ∂P = 0
      rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id, hN₂.map_eq]
      exact integral_id_gaussianReal
    let sq : ℝ → ℝ := fun x ↦ x ^ 2
    have hsq_m : ∀ v : ℝ≥0, AEStronglyMeasurable sq (P.map Prod.fst) := fun _ ↦ by fun_prop
    have hsq_m2 : AEStronglyMeasurable sq (P.map Prod.snd) := by fun_prop
    have hI1_sq : ∫ ω, ω.1 ^ 2 ∂P = 1 := by
      change ∫ ω : ℝ × ℝ, sq ω.1 ∂P = 1
      rw [← integral_map measurable_fst.aemeasurable (hsq_m 1), hN₁.map_eq,
        TauCeti.Probability.integral_sq_gaussianReal]; norm_num
    have hI2_sq : ∫ ω, ω.2 ^ 2 ∂P = 4 := by
      change ∫ ω : ℝ × ℝ, sq ω.2 ∂P = 4
      rw [← integral_map measurable_snd.aemeasurable hsq_m2, hN₂.map_eq,
        TauCeti.Probability.integral_sq_gaussianReal]; norm_num
    have hI_mul : ∫ ω, ω.1 * ω.2 ∂P = 0 := by
      rw [integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 4)
        (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal, zero_mul]
    have hIN₀ : ∫ ω, N₀ ω ∂P = 0 := by
      change ∫ ω, N₁ ω + N₂ ω ∂P = 0; rw [integral_add hf1 hf2, hI1, hI2, add_zero]
    have hIV₀ : ∫ ω, V₀_raw ω ∂P = 0 := by
      change ∫ ω, 4 * N₁ ω - (1 / 4 : ℝ) * N₂ ω ∂P = 0
      rw [integral_sub (hf1.const_mul 4) (hf2.const_mul (1 / 4)), integral_const_mul,
        integral_const_mul, hI1, hI2, mul_zero, mul_zero, sub_zero]
    have hprod_eq : (fun ω : ℝ × ℝ ↦ N₀ ω * V₀_raw ω) = fun ω : ℝ × ℝ ↦
        4 * ω.1 ^ 2 + (15 / 4 : ℝ) * (ω.1 * ω.2) - (1 / 4 : ℝ) * ω.2 ^ 2 := by
      ext ω; dsimp only [N₀, V₀_raw, N₁, N₂]; ring
    have hf_sum : Integrable (fun ω : ℝ × ℝ ↦ 4 * ω.1 ^ 2 + (15 / 4 : ℝ) * (ω.1 * ω.2)) P :=
      (hf1_sq.const_mul 4).add (hf_mul.const_mul (15 / 4))
    have hI_prod : ∫ ω, N₀ ω * V₀_raw ω ∂P = 3 := by
      rw [hprod_eq, integral_sub hf_sum (hf2_sq.const_mul (1 / 4)),
        integral_add (hf1_sq.const_mul 4) (hf_mul.const_mul (15 / 4)),
        integral_const_mul, integral_const_mul, integral_const_mul, hI1_sq, hI_mul, hI2_sq]
      norm_num
    have h_not_ind : ¬ IndepFun N₀ V₀_raw P := by
      intro h_ind
      have hmul := h_ind.integral_mul_eq_mul_integral
        (measurable_fst.add measurable_snd).aestronglyMeasurable
        ((measurable_const.mul measurable_fst).sub
          (measurable_const.mul measurable_snd)).aestronglyMeasurable
      change ∫ ω, N₀ ω * V₀_raw ω ∂P = (∫ ω, N₀ ω ∂P) * (∫ ω, V₀_raw ω ∂P) at hmul
      rw [hI_prod, hIN₀, hIV₀, mul_zero] at hmul; exact absurd hmul (by norm_num)
    exact ⟨hN₁, hN₂, hindN, hIN₀, hIV₀, hI_prod, by rw [hI_prod]; norm_num, h_not_ind⟩
  · intro ν P' X₁ X₂ P N₁ N₂ Xtilde0 Ttilde0 Xtilde1 Xtilde2_raw
    have hν_univ : ν univ = 1 := by
      dsimp only [ν]
      rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_apply,
        measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      norm_cast; norm_num
    have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
    have _ : IsProbabilityMeasure P' := inferInstance
    have hP'_fst : P'.map Prod.fst = ν := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hP'_snd : P'.map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
    let phi : Bool → ℝ := fun b ↦ if b then 2 else -1
    let phi2 : Bool → ℝ := fun b ↦ phi b ^ 2
    have hphi_m : Measurable phi := Measurable.of_discrete
    have hphi2_m : Measurable phi2 := Measurable.of_discrete
    have hX₁_m : Measurable X₁ := hphi_m.comp measurable_fst
    have hX₂_m : Measurable X₂ := hphi_m.comp measurable_snd
    have hindX : IndepFun X₁ X₂ P' := by
      have hind_coord : IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd P' := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable, hP'_fst, hP'_snd]
        exact Measure.map_id
      exact hind_coord.comp hphi_m hphi_m
    have hEX₁ : ∫ ω', X₁ ω' ∂P' = 0 := by
      change ∫ ω' : Bool × Bool, phi ω'.1 ∂P' = 0
      rw [← integral_map measurable_fst.aemeasurable hphi_m.aestronglyMeasurable, hP'_fst,
        integral_bool_two_point]; dsimp only [phi]; norm_num
    have hEX₂ : ∫ ω', X₂ ω' ∂P' = 0 := by
      change ∫ ω' : Bool × Bool, phi ω'.2 ∂P' = 0
      rw [← integral_map measurable_snd.aemeasurable hphi_m.aestronglyMeasurable, hP'_snd,
        integral_bool_two_point]; dsimp only [phi]; norm_num
    have hVX₁ : ∫ ω', X₁ ω' ^ 2 ∂P' = 2 := by
      change ∫ ω' : Bool × Bool, phi2 ω'.1 ∂P' = 2
      rw [← integral_map measurable_fst.aemeasurable hphi2_m.aestronglyMeasurable, hP'_fst,
        integral_bool_two_point]; dsimp only [phi2, phi]; norm_num
    have hVX₂ : ∫ ω', X₂ ω' ^ 2 ∂P' = 2 := by
      change ∫ ω' : Bool × Bool, phi2 ω'.2 ∂P' = 2
      rw [← integral_map measurable_snd.aemeasurable hphi2_m.aestronglyMeasurable, hP'_snd,
        integral_bool_two_point]; dsimp only [phi2, phi]; norm_num
    have hN₁ : HasLaw N₁ (gaussianReal 0 2) P := measurePreserving_fst.hasLaw
    have hN₂ : HasLaw N₂ (gaussianReal 0 2) P := measurePreserving_snd.hasLaw
    have hindN : IndepFun N₁ N₂ P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, hN₁.map_eq, hN₂.map_eq]
      exact Measure.map_id
    have hN₀ : HasLaw (fun ω ↦ N₁ ω + N₂ ω) (gaussianReal 0 4) P := by
      refine ⟨(measurable_fst.add measurable_snd).aemeasurable, ?_⟩
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hindN hN₁ hN₂
      rwa [zero_add, show (2 : ℝ≥0) + 2 = 4 by norm_num] at hadd
    have hX0_law : HasLaw Xtilde0 (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P := by
      refine hasLaw_quantileCoupling_of_pos (hX₁_m.add hX₂_m).aemeasurable
        (by norm_num : (0 : ℝ) < 4) ?_
      simpa only [show (4 : ℝ).toNNReal = 4 by norm_num] using hN₀
    have hv₁_nn : (2 : ℝ).toNNReal = 2 := by norm_num
    obtain ⟨_, hV₀_law, hind_sum_diff, _⟩ := indepFun_sum_weightedDiff_gaussian (γ := Unit)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (by rwa [hv₁_nn]) (by rwa [hv₁_nn]) hindN
    have h2div2 : Real.sqrt ((2 : ℝ) / 2) = 1 := by simp
    have h2add2 : ((2 : ℝ) + 2).toNNReal = 4 := by norm_num
    simp only [h2div2, one_mul, h2add2] at hV₀_law hind_sum_diff
    let f₀ : ℝ → ℝ := fun y ↦
      (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')).quantile (cdf (gaussianReal 0 4) y)
    have hXtilde0_eq : Xtilde0 = f₀ ∘ fun ω ↦ N₁ ω + N₂ ω := by
      ext ω; dsimp only [Xtilde0, f₀, Function.comp_apply]
      rw [quantileCoupling_def, show (4 : ℝ).toNNReal = 4 by norm_num]
    have hind_X0_V0 : IndepFun Xtilde0 (fun ω ↦ N₁ ω - N₂ ω) P := by
      rw [hXtilde0_eq]
      exact hind_sum_diff.comp
        ((Measure.measurable_quantile _).comp (cdf (gaussianReal 0 4)).mono.measurable)
        measurable_id
    have hpair_aux := hasLaw_pair_condQuantileMap_condDistrib
      (hX₁_m.add hX₂_m).aemeasurable (hX₁_m.sub hX₂_m).aemeasurable
      (by norm_num : (4 : ℝ≥0) ≠ 0) hX0_law hV₀_law hind_X0_V0
    have hdiv : Real.sqrt 2 / Real.sqrt 2 = 1 :=
      div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hTtilde0_eq : Ttilde0 = fun ω ↦ condQuantileMap
        (condDistrib (fun ω' ↦ X₁ ω' - X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
        4 (Xtilde0 ω) (N₁ ω - N₂ ω) := by
      ext ω; dsimp only [Ttilde0]; rw [condQuantileDiff_def, hVX₁, hVX₂]
      simp only [hdiv, one_mul, h2add2]
    have hpair : HasLaw (fun ω ↦ (Xtilde0 ω, Ttilde0 ω))
        (P'.map (fun ω' ↦ (X₁ ω' + X₂ ω', X₁ ω' - X₂ ω'))) P := by
      rw [hTtilde0_eq]; exact hpair_aux
    let g_raw : ℝ × ℝ → ℝ := fun q ↦ (2 : ℝ)⁻¹ * (q.2 - q.1)
    have hg_raw_m : Measurable g_raw := measurable_const.mul (measurable_snd.sub measurable_fst)
    have hmap_X2_raw : P.map Xtilde2_raw = P'.map (fun ω' ↦ -X₂ ω') := by
      have hp_m : Measurable (fun ω' ↦ (X₁ ω' + X₂ ω', X₁ ω' - X₂ ω')) :=
        (hX₁_m.add hX₂_m).prodMk (hX₁_m.sub hX₂_m)
      rw [show Xtilde2_raw = g_raw ∘ fun ω ↦ (Xtilde0 ω, Ttilde0 ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hg_raw_m.aemeasurable hpair.aemeasurable,
        hpair.map_eq, Measure.map_map hg_raw_m hp_m]
      congr 1; ext ω'; dsimp only [Function.comp_apply, g_raw]; ring
    have hmap_raw_one : (P.map Xtilde2_raw) {(1 : ℝ)} = (2 / 3 : ℝ≥0∞) := by
      rw [hmap_X2_raw]
      have hcomp : (fun ω' : Bool × Bool ↦ -X₂ ω') = (fun b : Bool ↦ -phi b) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_snd, hP'_snd,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1),
        show (fun b : Bool ↦ -phi b) ⁻¹' {(1 : ℝ)} = {false} by
          ext b; cases b <;> simp [phi]; norm_num]
      dsimp only [ν]; simp
    have hmap_X2_one : (P'.map X₂) {(1 : ℝ)} = 0 := by
      rw [show X₂ = phi ∘ Prod.snd from rfl, ← Measure.map_map hphi_m measurable_snd, hP'_snd,
        Measure.map_apply hphi_m (measurableSet_singleton 1),
        show phi ⁻¹' {(1 : ℝ)} = ∅ by ext b; cases b <;> simp [phi]; norm_num, measure_empty]
    have h_not_law : ¬ HasLaw Xtilde2_raw (P'.map X₂) P := by
      intro hlaw
      have h1 : (P.map Xtilde2_raw) {(1 : ℝ)} = (P'.map X₂) {(1 : ℝ)} := by rw [hlaw.map_eq]
      rw [hmap_raw_one, hmap_X2_one] at h1; exact (by norm_num : (2 / 3 : ℝ≥0∞) ≠ 0) h1
    have h_not_sum : ¬ (∀ᵐ ω ∂P, Xtilde1 ω + Xtilde2_raw ω = Xtilde0 ω) := by
      intro hae
      have h_sum_T : ∀ ω, Xtilde1 ω + Xtilde2_raw ω = Ttilde0 ω := fun ω ↦ by
        have hL : Xtilde1 ω = (2 : ℝ)⁻¹ * (Ttilde0 ω + Xtilde0 ω) := by
          dsimp only [Xtilde1]
          rw [condReconstructLeft_def, hVX₁, hVX₂, hdiv, linearReconstructLeft_def]; ring
        dsimp only [Xtilde2_raw]; rw [hL]; ring
      have h_zero_ae : ∀ᵐ ω ∂P, Xtilde2_raw ω = 0 := by
        filter_upwards [hae] with ω hω
        have hTX : Ttilde0 ω = Xtilde0 ω := by rw [← h_sum_T ω, hω]
        dsimp only [Xtilde2_raw]; rw [hTX, sub_self, mul_zero]
      have hsub : Xtilde2_raw ⁻¹' {(1 : ℝ)} ⊆ {ω | Xtilde2_raw ω ≠ 0} := fun ω hω ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hω; simp [hω]
      have hX0_m : Measurable Xtilde0 :=
        measurable_quantileCoupling P' _ (measurable_fst.add measurable_snd) 4
      have hT0_m : Measurable Ttilde0 := by
        refine measurable_condQuantileDiff P' X₁ X₂ ?_ hX0_m measurable_fst measurable_snd
        rw [hVX₁, hVX₂]; norm_num
      have hX2_raw_m : Measurable Xtilde2_raw := measurable_const.mul (hT0_m.sub hX0_m)
      have h1 : (P.map Xtilde2_raw) {(1 : ℝ)} = 0 := by
        rw [Measure.map_apply hX2_raw_m (measurableSet_singleton 1),
          measure_mono_null hsub (ae_iff.mp h_zero_ae)]
      rw [hmap_raw_one] at h1; exact (by norm_num : (2 / 3 : ℝ≥0∞) ≠ 0) h1
    exact ⟨‹_›, ‹_›, hindX, hEX₁, hEX₂, hVX₁, hVX₂, hX0_law, hmap_raw_one, hmap_X2_one,
      h_not_law, h_not_sum⟩

end Counterexample

/-! ### Sakhanenko Conditional Quantile Inequality Wrapper -/

section CondQuantileInequality

/-- Wrapper for the Sakhanenko conditional quantile coupling inequality on
arbitrary probability spaces `(Ω', P')` and `(Ω, P)`. -/
theorem lemma_L_Q2 {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
        {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ} {μ₂ : Fin n₂ → Measure ℝ} {lam : ℝ},
        IsSmoothSakhanenkoSum μ₁ lam mu → IsSmoothSakhanenkoSum μ₂ lam mu →
        ∀ {X₁ X₂ : Ω' → ℝ},
          HasLaw X₁ (finsetSumLaw μ₁) P' → HasLaw X₂ (finsetSumLaw μ₂) P' →
          IndepFun X₁ X₂ P' →
          ∀ {Y₀ : Ω → ℝ} (V₀ : Ω → ℝ),
            HasLaw Y₀ (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P →
            let B₁sq := ∫ ω', X₁ ω' ^ 2 ∂P'; let B₂sq := ∫ ω', X₂ ω' ^ 2 ∂P'
            let B₀sq := B₁sq + B₂sq; let Bsq := B₁sq * B₂sq / B₀sq
            let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
            let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
            let X₀ : Ω' → ℝ := fun ω' ↦ X₁ ω' + X₂ ω'
            let T₀ : Ω' → ℝ := fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω'
            ∀ᵐ ω ∂P,
              let q := condQuantileMap (condDistrib T₀ X₀ P') B₀sq.toNNReal (Y₀ ω) (V₀ ω)
              c₃ ≤ lam * B → |Y₀ ω| ≤ c₂ * lam * Bsq → |q| ≤ c₂ * lam * Bsq →
              |q - V₀ ω| ≤ c₁ / lam * (B₀ / B) * (1 + q ^ 2 / Bsq + Y₀ ω ^ 2 / Bsq) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev⟩ := sakhanenko_condQuantile_dev_le hmu
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  intro Ω Ω' _ _ P P' _ n₁ n₂ μ₁ μ₂ lam hsm₁ hsm₂ X₁ X₂ hX₁ hX₂ hindX Y₀ V₀ hY₀
    B₁sq B₂sq B₀sq Bsq B B₀ α₁ α₂ X₀ T₀
  have hB₁_eq : B₁sq = ∫ x, x ^ 2 ∂finsetSumLaw μ₁ := integral_sq_eq_finsetSumLaw hX₁
  have hB₂_eq : B₂sq = ∫ x, x ^ 2 ∂finsetSumLaw μ₂ := integral_sq_eq_finsetSumLaw hX₂
  have hB₁_pos : 0 < B₁sq := by rw [hB₁_eq]; exact hsm₁.1.integral_sq_finsetSumLaw_pos
  have hB₂_pos : 0 < B₂sq := by rw [hB₂_eq]; exact hsm₂.1.integral_sq_finsetSumLaw_pos
  have hα_pos : 0 < α₁ + α₂ :=
    add_pos (Real.sqrt_pos.mpr (div_pos hB₁_pos hB₂_pos))
      (Real.sqrt_pos.mpr (div_pos hB₂_pos hB₁_pos))
  have hae := condQuantileMap_condDistrib_ae_eq_smoothCondKernel hX₁ hX₂ hindX
    hsm₁.integrable_charFun_finsetSumLaw hsm₂.integrable_charFun_finsetSumLaw
    hα_pos hY₀ B₀sq.toNNReal V₀
  filter_upwards [hae] with ω hω
  intro q hc₃_le hY₀_bd hq_bd
  have hdev_ω := hdev hsm₁ hsm₂
  dsimp only at hdev_ω
  rw [← hB₁_eq, ← hB₂_eq] at hdev_ω
  have hres := (hdev_ω hc₃_le (Y₀ ω) (V₀ ω) hY₀_bd).1
  have hq_eq : q = condQuantileMap (smoothCondKernel (finsetSumLaw μ₁) (finsetSumLaw μ₂) α₁ α₂)
      B₀sq.toNNReal (Y₀ ω) (V₀ ω) := hω
  rw [← hq_eq] at hres
  exact hres hq_bd

end CondQuantileInequality

end Papers.arxiv_2412_15043
