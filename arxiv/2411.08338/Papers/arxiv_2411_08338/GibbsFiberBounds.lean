module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2411_08338.GibbsKernel
public import Papers.arxiv_2411_08338.MixtureGibbs

import Mathlib.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.TruncatedNormal.Measurability

/-!
# Augmented Gibbs State Space, Coordinate Splittings, and Fiber Integrability Bounds

This module defines the full data-augmented state space `GibbsState n` of Algorithm 1 in
Yuto Miyatake, Kaoru Irie, and Takeru Matsuda, *"Quantifying uncertainty in the numerical
integration of evolution equations based on Bayesian isotonic regression"* (`arXiv:2411.08338v1`,
`Bayes_v1.tex`, Section 2.3.2), together with:

1. The product reference measure `gibbsRefMeasure n`, the unnormalized augmented posterior
   density `augmentedPosteriorDensity γSq z` supported on the open positivity cone
   `ShrinkageLatent.IsPos`, and the joint posterior measure `augmentedPosteriorMeasure γSq z`.
2. Measure-preserving coordinate splittings `sCoordEquiv`, `ηCoordEquiv`, `νCoordEquiv`,
   `τCoordEquiv`, `ξCoordEquiv`, and `lamCoordEquiv` isolating each block updated in Algorithm 1.
3. Almost-everywhere finiteness of the one-dimensional fiber normalizing constants
   (`ae_lintegral_ηCoord_ne_top`, `ae_lintegral_νCoord_ne_top`, `ae_lintegral_τCoord_ne_top`,
   `ae_lintegral_ξCoord_ne_top`, and `ae_lintegral_lamCoord_ne_top`), supplying the finiteness
   hypotheses required for single-coordinate detailed balance and posterior invariance.
-/

public section

namespace Papers.arxiv_2411_08338

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section AugmentedPosteriorDefs

/-- Full augmented state $(s, \eta, \nu, \tau, \xi, \lambda)$ of Algorithm 1 (`Bayes_v1.tex`). -/
abbrev GibbsState (n : ℕ) :=
  (Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ

/-- Mixture component indicator vector $s \in \{0, \dots, 9\}^n$ of `GibbsState n`. -/
@[expose] def GibbsState.s {n : ℕ} (x : GibbsState n) : Fin n → Fin 10 := x.1
/-- Log-variance increment vector $\eta \in \mathbb{R}^n$ of `GibbsState n`. -/
@[expose] def GibbsState.η {n : ℕ} (x : GibbsState n) : Fin n → ℝ := x.2.1
/-- Local latent rate vector $\nu \in \mathbb{R}^n$ of `GibbsState n`. -/
@[expose] def GibbsState.ν {n : ℕ} (x : GibbsState n) : Fin n → ℝ := x.2.2.1
/-- Local shrinkage scale vector $\tau \in \mathbb{R}^n$ of `GibbsState n`. -/
@[expose] def GibbsState.τ {n : ℕ} (x : GibbsState n) : Fin n → ℝ := x.2.2.2.1
/-- Global latent rate parameter $\xi \in \mathbb{R}$ of `GibbsState n`. -/
@[expose] def GibbsState.ξ {n : ℕ} (x : GibbsState n) : ℝ := x.2.2.2.2.1
/-- Global shrinkage scale parameter $\lambda \in \mathbb{R}$ of `GibbsState n`. -/
@[expose] def GibbsState.lam {n : ℕ} (x : GibbsState n) : ℝ := x.2.2.2.2.2

/-- Projection of `GibbsState n` onto `ShrinkageLatent n`. -/
@[expose] def GibbsState.toLatent {n : ℕ} (x : GibbsState n) : ShrinkageLatent n where
  ν := x.ν; τ := x.τ; ξ := x.ξ; lam := x.lam

@[simp] theorem GibbsState.s_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.s ((s, η, ν, τ, ξ, lam) : GibbsState n) = s := rfl

@[simp] theorem GibbsState.η_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.η ((s, η, ν, τ, ξ, lam) : GibbsState n) = η := rfl

@[simp] theorem GibbsState.ν_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.ν ((s, η, ν, τ, ξ, lam) : GibbsState n) = ν := rfl

@[simp] theorem GibbsState.τ_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.τ ((s, η, ν, τ, ξ, lam) : GibbsState n) = τ := rfl

@[simp] theorem GibbsState.ξ_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.ξ ((s, η, ν, τ, ξ, lam) : GibbsState n) = ξ := rfl

@[simp] theorem GibbsState.lam_mk {n : ℕ} (s : Fin n → Fin 10) (η ν τ : Fin n → ℝ) (ξ lam : ℝ) :
    GibbsState.lam ((s, η, ν, τ, ξ, lam) : GibbsState n) = lam := rfl

@[simp] theorem GibbsState.toLatent_ν {n : ℕ} (x : GibbsState n) : x.toLatent.ν = x.ν := rfl
@[simp] theorem GibbsState.toLatent_τ {n : ℕ} (x : GibbsState n) : x.toLatent.τ = x.τ := rfl
@[simp] theorem GibbsState.toLatent_ξ {n : ℕ} (x : GibbsState n) : x.toLatent.ξ = x.ξ := rfl
@[simp] theorem GibbsState.toLatent_lam {n : ℕ} (x : GibbsState n) : x.toLatent.lam = x.lam := rfl

/-- Variance trajectory readout $\Sigma^{(t)} = [\sigma_1^2, \dots, \sigma_n^2]$ (`Algorithm 1`). -/
noncomputable def gibbsVarianceReadout {n : ℕ} (x : GibbsState n) : Fin n → ℝ :=
  etaToVariance x.η

theorem gibbsVarianceReadout_apply {n : ℕ} (x : GibbsState n) (i : Fin n) :
    gibbsVarianceReadout x i = Real.exp (∑ j ∈ Finset.Iic i, x.η j) := by
  rw [gibbsVarianceReadout, etaToVariance_apply]

/-- When $\eta_1 \ge \log \gamma^2$ and $\eta_j \ge 0$ ($j \ge 2$), `gibbsVarianceReadout x`
is monotone nondecreasing and bounded below by $\gamma^2$ (`Bayes_v1.tex`, line 596). -/
theorem monotone_gibbsVarianceReadout_of_nonneg {n : ℕ} [NeZero n] (x : GibbsState n)
    {γSq : ℝ} (hγ : 0 < γSq) (hη0 : Real.log γSq ≤ x.η 0)
    (hη : ∀ j : Fin n, 0 < j.val → 0 ≤ x.η j) :
    (∀ i : Fin n, γSq ≤ gibbsVarianceReadout x i) ∧ Monotone (gibbsVarianceReadout x) :=
  (monotone_etaToVariance_iff hγ x.η).mpr ⟨hη0, hη⟩

/-- Product reference measure $\mathrm{count}^{\otimes n} \otimes \mathrm{Leb}^{\otimes (3n + 2)}$
on `GibbsState n`. -/
noncomputable def gibbsRefMeasure (n : ℕ) : Measure (GibbsState n) :=
  (Measure.pi fun _ : Fin n ↦ Measure.count).prod
    ((Measure.pi fun _ : Fin n ↦ volume).prod
      ((Measure.pi fun _ : Fin n ↦ volume).prod
        ((Measure.pi fun _ : Fin n ↦ volume).prod (volume.prod volume))))

/-- Joint unnormalized augmented posterior density on `GibbsState n`, supported on the open
positivity cone $(\nu, \tau, \xi, \lambda) \in (0, \infty)^n \times (0, \infty)^n \times
(0, \infty) \times (0, \infty)$ (`Bayes_v1.tex`, Section 2.3). -/
noncomputable def augmentedPosteriorDensity {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ)
    (x : GibbsState n) : ℝ≥0∞ :=
  @ite _ x.toLatent.IsPos (Classical.propDecidable _)
    (ENNReal.ofReal (augmentedMixturePosteriorKernel γSq z x.s x.η x.toLatent)) 0

theorem augmentedPosteriorDensity_of_isPos {n : ℕ} {γSq : ℝ} {z : Fin n → ℝ}
    {x : GibbsState n} (hx : x.toLatent.IsPos) :
    augmentedPosteriorDensity γSq z x =
      ENNReal.ofReal (augmentedMixturePosteriorKernel γSq z x.s x.η x.toLatent) := by
  rw [augmentedPosteriorDensity, ite_eq_left hx]

theorem augmentedPosteriorDensity_of_not_isPos {n : ℕ} {γSq : ℝ} {z : Fin n → ℝ}
    {x : GibbsState n} (hx : ¬ x.toLatent.IsPos) :
    augmentedPosteriorDensity γSq z x = 0 := by
  rw [augmentedPosteriorDensity, ite_eq_right hx]

/-- Joint unnormalized augmented posterior measure on `GibbsState n`. -/
noncomputable def augmentedPosteriorMeasure {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    Measure (GibbsState n) :=
  (gibbsRefMeasure n).withDensity (augmentedPosteriorDensity γSq z)

theorem augmentedPosteriorMeasure_def {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    augmentedPosteriorMeasure γSq z =
      (gibbsRefMeasure n).withDensity (augmentedPosteriorDensity γSq z) := by
  rw [augmentedPosteriorMeasure]

end AugmentedPosteriorDefs

section CoordinateSplittings

private lemma measurable_truncatedNormalPDFReal_apply {X : Type*} [MeasurableSpace X]
    {m : X → ℝ} {v : X → ℝ≥0} {y : X → ℝ} (hm : Measurable m) (hv : Measurable v)
    (hy : Measurable y) (s : Set ℝ) (hs : MeasurableSet s) :
    Measurable (fun x : X ↦ TauCeti.Probability.truncatedNormalPDFReal (m x) (v x) s (y x)) :=
  (TauCeti.Probability.measurable_uncurry_truncatedNormalPDFReal
    (α := X) (m := m) (v := v) (s := fun _ ↦ s) hm hv (measurable_snd hs)).comp
    (measurable_id.prodMk hy)

private lemma measurable_gammaPDFReal_apply {X : Type*} [MeasurableSpace X] (a : ℝ)
    {r y : X → ℝ} (hr : Measurable r) (hy : Measurable y) :
    Measurable (fun x : X ↦ gammaPDFReal a (r x) (y x)) := by
  unfold gammaPDFReal
  exact Measurable.ite (measurableSet_le measurable_const hy) (by fun_prop) measurable_const

/-- Measurability of the unnormalized augmented posterior density
`augmentedPosteriorDensity γSq z`. -/
theorem measurable_augmentedPosteriorDensity {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    Measurable (augmentedPosteriorDensity γSq z) := by
  have hpos_set : MeasurableSet {x : GibbsState n | x.toLatent.IsPos} := by
    have heq : {x : GibbsState n | x.toLatent.IsPos} =
        (⋂ i : Fin n, {x : GibbsState n | 0 < x.2.2.1 i}) ∩
        ((⋂ i : Fin n, {x : GibbsState n | 0 < x.2.2.2.1 i}) ∩
        ({x : GibbsState n | 0 < x.2.2.2.2.1} ∩ {x : GibbsState n | 0 < x.2.2.2.2.2})) := by
      ext x
      simp only [ShrinkageLatent.isPos_iff, GibbsState.toLatent, GibbsState.ν, GibbsState.τ,
        GibbsState.ξ, GibbsState.lam, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    exact (MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)).inter
      ((MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt measurable_const (by fun_prop))))
  unfold augmentedPosteriorDensity
  refine Measurable.ite hpos_set ?_ measurable_const
  simp_rw [augmentedMixturePosteriorKernel_def, augmentedMixtureLikelihood_def,
    shrinkagePriorPDFReal_def, shrinkageStepPriorPDFReal_def, GibbsState.toLatent,
    GibbsState.s, GibbsState.η, GibbsState.ν, GibbsState.τ, GibbsState.ξ, GibbsState.lam]
  have hm_w : Measurable omoriWeight := Measurable.of_discrete
  have hm_m : Measurable omoriMean := Measurable.of_discrete
  have hm_v : Measurable omoriVar := Measurable.of_discrete
  have hm_step : ∀ j : Fin n, Measurable (fun x : GibbsState n ↦
      if (j : ℕ) = 0 then
        TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (x.2.2.2.1 j).toNNReal
          (Set.Ici (Real.log γSq)) (x.2.1 j) *
          gammaPDFReal 1 (x.2.2.1 j) (x.2.2.2.1 j) *
          gammaPDFReal (1 / 2) 1 (x.2.2.1 j)
      else
        TauCeti.Probability.truncatedNormalPDFReal 0 (x.2.2.2.2.2 * x.2.2.2.1 j).toNNReal
          (Set.Ici 0) (x.2.1 j) *
          gammaPDFReal (1 / 2) (x.2.2.1 j) (x.2.2.2.1 j) *
          gammaPDFReal (1 / 2) 1 (x.2.2.1 j)) := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ↓reduceIte]
      have htn := measurable_truncatedNormalPDFReal_apply (X := GibbsState n)
        (m := fun _ ↦ Real.log γSq) (v := fun x ↦ (x.2.2.2.1 j).toNNReal)
        (y := fun x ↦ x.2.1 j) measurable_const (by fun_prop) (by fun_prop)
        (Set.Ici (Real.log γSq)) measurableSet_Ici
      have hg1 := measurable_gammaPDFReal_apply (X := GibbsState n) 1
        (r := fun x ↦ x.2.2.1 j) (y := fun x ↦ x.2.2.2.1 j) (by fun_prop) (by fun_prop)
      have hg2 := measurable_gammaPDFReal_apply (X := GibbsState n) (1 / 2)
        (r := fun _ ↦ (1 : ℝ)) (y := fun x ↦ x.2.2.1 j) measurable_const (by fun_prop)
      fun_prop
    · simp only [hj, ↓reduceIte]
      have htn := measurable_truncatedNormalPDFReal_apply (X := GibbsState n)
        (m := fun _ ↦ 0) (v := fun x ↦ (x.2.2.2.2.2 * x.2.2.2.1 j).toNNReal)
        (y := fun x ↦ x.2.1 j) measurable_const (by fun_prop) (by fun_prop)
        (Set.Ici 0) measurableSet_Ici
      have hg1 := measurable_gammaPDFReal_apply (X := GibbsState n) (1 / 2)
        (r := fun x ↦ x.2.2.1 j) (y := fun x ↦ x.2.2.2.1 j) (by fun_prop) (by fun_prop)
      have hg2 := measurable_gammaPDFReal_apply (X := GibbsState n) (1 / 2)
        (r := fun _ ↦ (1 : ℝ)) (y := fun x ↦ x.2.2.1 j) measurable_const (by fun_prop)
      fun_prop
  have hg_xi1 := measurable_gammaPDFReal_apply (X := GibbsState n) (1 / 2)
    (r := fun x ↦ x.2.2.2.2.1) (y := fun x ↦ x.2.2.2.2.2) (by fun_prop) (by fun_prop)
  have hg_xi2 := measurable_gammaPDFReal_apply (X := GibbsState n) (1 / 2)
    (r := fun _ ↦ (1 : ℝ)) (y := fun x ↦ x.2.2.2.2.1) measurable_const (by fun_prop)
  fun_prop

private lemma measurePreserving_prodComm_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB] :
    MeasurePreserving (MeasurableEquiv.prodComm : A × B ≃ᵐ B × A) (μA.prod μB) (μB.prod μA) where
  measurable := MeasurableEquiv.prodComm.measurable
  map_eq := Measure.measurePreserving_swap.map_eq

/-- Helper measurable equivalence pulling a factor `(A × β) × B` to `(A × B) × β`. -/
private def pullFactorRight (A β B : Type*) [MeasurableSpace A] [MeasurableSpace β]
    [MeasurableSpace B] : (A × β) × B ≃ᵐ (A × B) × β :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm)).trans
    MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_pullFactorRight {A β B : Type*} [MeasurableSpace A]
    [MeasurableSpace β] [MeasurableSpace B] (μA : Measure A) (μβ : Measure β) (μB : Measure B)
    [SigmaFinite μA] [SigmaFinite μβ] [SigmaFinite μB] :
    MeasurePreserving (pullFactorRight A β B) ((μA.prod μβ).prod μB) ((μA.prod μB).prod μβ) := by
  unfold pullFactorRight
  exact (measurePreserving_prodAssoc μA μB μβ).symm.comp
    ((MeasurePreserving.id μA |>.prod (measurePreserving_prodComm_meas μβ μB)).comp
      (measurePreserving_prodAssoc μA μβ μB))

/-- Coordinate equivalence isolating component indicator $s_i$ (`Algorithm 1`, line 587). -/
noncomputable def sCoordEquiv (n : ℕ) (i : Fin n) :
    GibbsState n ≃ᵐ
      (({k : Fin n // k ≠ i} → Fin 10) ×
        ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ)) × Fin 10 :=
  ((piCoordEquiv (Fin 10) i).prodCongr (MeasurableEquiv.refl _)).trans
    (pullFactorRight _ _ _)

/-- Coordinate equivalence isolating log-variance increment $\eta_j$
(`Algorithm 1`, lines 588–589). -/
noncomputable def ηCoordEquiv (n : ℕ) (j : Fin n) :
    GibbsState n ≃ᵐ
      ((Fin n → Fin 10) × ({k : Fin n // k ≠ j} → ℝ) ×
        (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.refl _).prodCongr
    ((piCoordEquiv ℝ j).prodCongr (MeasurableEquiv.refl _))).trans
    (((MeasurableEquiv.refl _).prodCongr (pullFactorRight _ _ _)).trans
      MeasurableEquiv.prodAssoc.symm)

/-- Coordinate equivalence isolating local auxiliary variable $\nu_j$
(`Algorithm 1`, lines 590 & 592). -/
noncomputable def νCoordEquiv (n : ℕ) (j : Fin n) :
    GibbsState n ≃ᵐ
      ((Fin n → Fin 10) × (Fin n → ℝ) × ({k : Fin n // k ≠ j} → ℝ) ×
        (Fin n → ℝ) × ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.refl _).prodCongr
      ((piCoordEquiv ℝ j).prodCongr (MeasurableEquiv.refl _)))).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr (pullFactorRight _ _ _))).trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm).trans
        MeasurableEquiv.prodAssoc.symm))

/-- Coordinate equivalence isolating local variance parameter $\tau_j$
(`Algorithm 1`, lines 591 & 593). -/
noncomputable def τCoordEquiv (n : ℕ) (j : Fin n) :
    GibbsState n ≃ᵐ
      ((Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × ({k : Fin n // k ≠ j} → ℝ) ×
        ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr
        ((piCoordEquiv ℝ j).prodCongr (MeasurableEquiv.refl _))))).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.refl _).prodCongr (pullFactorRight _ _ _)))).trans
      (((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm)).trans
        (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm).trans
          MeasurableEquiv.prodAssoc.symm)))

/-- Coordinate equivalence isolating global auxiliary variable $\xi$ (`Algorithm 1`, line 594). -/
noncomputable def ξCoordEquiv (n : ℕ) :
    GibbsState n ≃ᵐ
      ((Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ) × ℝ :=
  ((MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)))).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm))).trans
      (((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm)).trans
        (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm).trans
          MeasurableEquiv.prodAssoc.symm)))

/-- Coordinate equivalence isolating global shrinkage parameter $\lambda$
(`Algorithm 1`, line 595). -/
noncomputable def lamCoordEquiv (n : ℕ) :
    GibbsState n ≃ᵐ
      ((Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ) × ℝ :=
  ((MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm))).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm)).trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm).trans
        MeasurableEquiv.prodAssoc.symm))

/-- Reference measure on the complementary coordinates when updating $s_i$. -/
noncomputable def sRestMeasure (n : ℕ) (i : Fin n) :
    Measure (({k : Fin n // k ≠ i} → Fin 10) ×
      ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ)) :=
  (Measure.pi fun _ : {k : Fin n // k ≠ i} ↦ Measure.count).prod
    ((Measure.pi fun _ : Fin n ↦ volume).prod
      ((Measure.pi fun _ : Fin n ↦ volume).prod
        ((Measure.pi fun _ : Fin n ↦ volume).prod (volume.prod volume))))

/-- Reference measure on the complementary coordinates when updating $\eta_j$. -/
noncomputable def ηRestMeasure (n : ℕ) (j : Fin n) :
    Measure ((Fin n → Fin 10) × ({k : Fin n // k ≠ j} → ℝ) ×
      (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) :=
  (Measure.pi fun _ : Fin n ↦ Measure.count).prod
    ((Measure.pi fun _ : {k : Fin n // k ≠ j} ↦ volume).prod
      ((Measure.pi fun _ : Fin n ↦ volume).prod
        ((Measure.pi fun _ : Fin n ↦ volume).prod (volume.prod volume))))

/-- Reference measure on the complementary coordinates when updating $\nu_j$. -/
noncomputable def νRestMeasure (n : ℕ) (j : Fin n) :
    Measure ((Fin n → Fin 10) × (Fin n → ℝ) × ({k : Fin n // k ≠ j} → ℝ) ×
      (Fin n → ℝ) × ℝ × ℝ) :=
  (Measure.pi fun _ : Fin n ↦ Measure.count).prod
    ((Measure.pi fun _ : Fin n ↦ volume).prod
      ((Measure.pi fun _ : {k : Fin n // k ≠ j} ↦ volume).prod
        ((Measure.pi fun _ : Fin n ↦ volume).prod (volume.prod volume))))

/-- Reference measure on the complementary coordinates when updating $\tau_j$. -/
noncomputable def τRestMeasure (n : ℕ) (j : Fin n) :
    Measure ((Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × ({k : Fin n // k ≠ j} → ℝ) ×
      ℝ × ℝ) :=
  (Measure.pi fun _ : Fin n ↦ Measure.count).prod
    ((Measure.pi fun _ : Fin n ↦ volume).prod
      ((Measure.pi fun _ : Fin n ↦ volume).prod
        ((Measure.pi fun _ : {k : Fin n // k ≠ j} ↦ volume).prod (volume.prod volume))))

/-- Reference measure on the complementary coordinates when updating $\xi$ or $\lambda$. -/
noncomputable def ξRestMeasure (n : ℕ) :
    Measure ((Fin n → Fin 10) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ) :=
  (Measure.pi fun _ : Fin n ↦ Measure.count).prod
    ((Measure.pi fun _ : Fin n ↦ volume).prod
      ((Measure.pi fun _ : Fin n ↦ volume).prod
        ((Measure.pi fun _ : Fin n ↦ volume).prod volume)))

theorem sigmaFinite_gibbsRefMeasure (n : ℕ) : SigmaFinite (gibbsRefMeasure n) := by
  unfold gibbsRefMeasure; infer_instance

theorem sigmaFinite_sRestMeasure (n : ℕ) (i : Fin n) : SigmaFinite (sRestMeasure n i) := by
  unfold sRestMeasure; infer_instance

theorem sigmaFinite_ηRestMeasure (n : ℕ) (j : Fin n) : SigmaFinite (ηRestMeasure n j) := by
  unfold ηRestMeasure; infer_instance

theorem sigmaFinite_νRestMeasure (n : ℕ) (j : Fin n) : SigmaFinite (νRestMeasure n j) := by
  unfold νRestMeasure; infer_instance

theorem sigmaFinite_τRestMeasure (n : ℕ) (j : Fin n) : SigmaFinite (τRestMeasure n j) := by
  unfold τRestMeasure; infer_instance

theorem sigmaFinite_ξRestMeasure (n : ℕ) : SigmaFinite (ξRestMeasure n) := by
  unfold ξRestMeasure; infer_instance

private lemma mp_assoc₁ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SigmaFinite μ₂] [SigmaFinite μ₃] :
    MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (μ₁.prod (μ₂.prod μ₃)) ((μ₁.prod μ₂).prod μ₃) :=
  MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _)

private lemma mp_assoc₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SigmaFinite μ₃] [SigmaFinite μ₄] :
    MeasurePreserving ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc.symm)
      (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) (μ₁.prod ((μ₂.prod μ₃).prod μ₄)) :=
  (MeasurePreserving.id _).prod (mp_assoc₁ _ _ _)

private lemma mp_assoc₃ {α β γ δ ε : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ) (μ₅ : Measure ε)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SigmaFinite μ₄] [SigmaFinite μ₅] :
    MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr
        ((MeasurableEquiv.refl β).prodCongr MeasurableEquiv.prodAssoc.symm))
      (μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod μ₅))))
      (μ₁.prod (μ₂.prod ((μ₃.prod μ₄).prod μ₅))) :=
  (MeasurePreserving.id _).prod (mp_assoc₂ _ _ _ _)

private lemma mp_assoc₄ {α β γ δ ε ζ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε] [MeasurableSpace ζ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    (μ₅ : Measure ε) (μ₆ : Measure ζ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] [SigmaFinite μ₅] [SigmaFinite μ₆] :
    MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr
        ((MeasurableEquiv.refl β).prodCongr
          ((MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodAssoc.symm)))
      (μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod (μ₅.prod μ₆)))))
      (μ₁.prod (μ₂.prod (μ₃.prod ((μ₄.prod μ₅).prod μ₆)))) :=
  (MeasurePreserving.id _).prod (mp_assoc₃ _ _ _ _ _)

theorem measurePreserving_sCoordEquiv (n : ℕ) (i : Fin n) :
    MeasurePreserving (sCoordEquiv n i) (gibbsRefMeasure n)
      ((sRestMeasure n i).prod Measure.count) :=
  (measurePreserving_pullFactorRight _ _ _).comp
    ((measurePreserving_piCoordEquiv Measure.count i).prod (MeasurePreserving.id _))

theorem measurePreserving_ηCoordEquiv (n : ℕ) (j : Fin n) :
    MeasurePreserving (ηCoordEquiv n j) (gibbsRefMeasure n) ((ηRestMeasure n j).prod volume) :=
  (mp_assoc₁ _ _ _).comp
    (((MeasurePreserving.id _).prod (measurePreserving_pullFactorRight _ _ _)).comp
      ((MeasurePreserving.id _).prod
        ((measurePreserving_piCoordEquiv volume j).prod (MeasurePreserving.id _))))

theorem measurePreserving_νCoordEquiv (n : ℕ) (j : Fin n) :
    MeasurePreserving (νCoordEquiv n j) (gibbsRefMeasure n) ((νRestMeasure n j).prod volume) :=
  (mp_assoc₁ _ _ _).comp ((mp_assoc₂ _ _ _ _).comp
    (((MeasurePreserving.id _).prod
        ((MeasurePreserving.id _).prod (measurePreserving_pullFactorRight _ _ _))).comp
      ((MeasurePreserving.id _).prod
        ((MeasurePreserving.id _).prod
          ((measurePreserving_piCoordEquiv volume j).prod (MeasurePreserving.id _))))))

theorem measurePreserving_τCoordEquiv (n : ℕ) (j : Fin n) :
    MeasurePreserving (τCoordEquiv n j) (gibbsRefMeasure n) ((τRestMeasure n j).prod volume) :=
  (mp_assoc₁ _ _ _).comp ((mp_assoc₂ _ _ _ _).comp ((mp_assoc₃ _ _ _ _ _).comp
    (((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        ((MeasurePreserving.id _).prod (measurePreserving_pullFactorRight _ _ _)))).comp
      ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        ((measurePreserving_piCoordEquiv volume j).prod (MeasurePreserving.id _))))))))

theorem measurePreserving_ξCoordEquiv (n : ℕ) :
    MeasurePreserving (ξCoordEquiv n) (gibbsRefMeasure n) ((ξRestMeasure n).prod volume) :=
  (mp_assoc₁ _ _ _).comp ((mp_assoc₂ _ _ _ _).comp ((mp_assoc₃ _ _ _ _ _).comp
    ((mp_assoc₄ _ _ _ _ _ _).comp
      ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        ((MeasurePreserving.id _).prod (measurePreserving_prodComm_meas _ _))))))))

theorem measurePreserving_lamCoordEquiv (n : ℕ) :
    MeasurePreserving (lamCoordEquiv n) (gibbsRefMeasure n) ((ξRestMeasure n).prod volume) :=
  (mp_assoc₁ _ _ _).comp ((mp_assoc₂ _ _ _ _).comp
    ((mp_assoc₃ _ _ _ _ _).comp (mp_assoc₄ _ _ _ _ _ _)))

end CoordinateSplittings

section FiberFinitenessBounds

private lemma gammaPDFReal_of_neg {a r x : ℝ} (hx : x < 0) : gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]

private lemma augmentedMixtureLikelihood_nonneg {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (s : Fin n → Fin 10) : 0 ≤ augmentedMixtureLikelihood η z s :=
  Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (omoriWeight_pos _).le (gaussianPDFReal_nonneg _ _ _)

private lemma shrinkageStepPriorPDFReal_nonneg {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) (j : Fin n) (hνj : 0 < u.ν j) :
    0 ≤ shrinkageStepPriorPDFReal γSq η u j := by
  rw [shrinkageStepPriorPDFReal_def]
  split_ifs
  · exact mul_nonneg
      (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
        (gammaPDFReal_nonneg zero_lt_one hνj (u.τ j)))
      (gammaPDFReal_nonneg (by norm_num) zero_lt_one (u.ν j))
  · exact mul_nonneg
      (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
        (gammaPDFReal_nonneg (by norm_num) hνj (u.τ j)))
      (gammaPDFReal_nonneg (by norm_num) zero_lt_one (u.ν j))

private lemma shrinkageStepPriorPDFReal_nonneg_of_pos {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ)
    {u : ShrinkageLatent n} (hu : u.IsPos) (j : Fin n) :
    0 ≤ shrinkageStepPriorPDFReal γSq η u j :=
  shrinkageStepPriorPDFReal_nonneg γSq η u j (hu.1 j)

private lemma lintegral_le_of_le_integrable {p : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hpg : ∀ x, p x ≤ ENNReal.ofReal (g x)) :
    (∫⁻ x, p x) ≠ ⊤ := by
  have hfin : (∫⁻ x, ENNReal.ofReal (g x)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin (lintegral_mono hpg)

private lemma integrable_truncatedNormalPDFReal_Ici (μ : ℝ) (v : ℝ≥0) :
    Integrable (TauCeti.Probability.truncatedNormalPDFReal μ v (Set.Ici μ)) := by
  by_cases hv : v = 0
  · subst hv
    rw [TauCeti.Probability.truncatedNormalPDFReal_zero_var]
    exact integrable_zero _ _ _
  · have heq : TauCeti.Probability.truncatedNormalPDFReal μ v (Set.Ici μ) =
        (Set.Ici μ).indicator (fun x ↦ 2 * gaussianPDFReal μ v x) := by
      ext x
      rw [truncatedNormalPDFReal_Ici_self μ hv x, Set.indicator_apply]
      simp [Set.mem_Ici]
    rw [heq]
    exact ((integrable_gaussianPDFReal μ v).const_mul 2).indicator measurableSet_Ici

private lemma integrable_pos_one_add_mul_exp_neg :
    Integrable (fun y : ℝ ↦ if 0 < y then (1 + y) * Real.exp (-y) else 0) := by
  have hae : (fun y : ℝ ↦ Real.Gamma 1 * gammaPDFReal 1 1 y + Real.Gamma 2 * gammaPDFReal 2 1 y)
      =ᵐ[volume] fun y : ℝ ↦ if 0 < y then (1 + y) * Real.exp (-y) else 0 := by
    have hne : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    refine hne.mono fun y hy0 ↦ ?_
    dsimp only
    by_cases hy : 0 < y
    · rw [ite_eq_left hy, TauCeti.Probability.gammaPDFReal_of_nonneg hy.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hy.le]
      norm_num [Real.Gamma_one, Real.Gamma_two]
      ring
    · have hneg : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
      rw [ite_eq_right hy, gammaPDFReal_of_neg hneg, gammaPDFReal_of_neg hneg, mul_zero, mul_zero,
        add_zero]
  exact ((TauCeti.Probability.integrable_gammaPDFReal zero_lt_one zero_lt_one).const_mul
      (Real.Gamma 1) |>.add
    ((TauCeti.Probability.integrable_gammaPDFReal (by norm_num : (0 : ℝ) < 2)
      zero_lt_one).const_mul (Real.Gamma 2))).congr hae

private lemma rpow_sub_half_le_one_add {a y : ℝ} (ha : a = 1 ∨ a = 1 / 2) (hy : 0 < y) :
    y ^ a * y ^ (-(1 / 2 : ℝ)) ≤ 1 + y := by
  rw [← Real.rpow_add hy]
  rcases ha with rfl | rfl
  · have h1 : y ^ ((1 : ℝ) + -(1 / 2 : ℝ)) = y ^ (1 / 2 : ℝ) := by norm_num
    rw [h1]
    by_cases hy1 : 1 ≤ y
    · calc y ^ (1 / 2 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
        _ = y := Real.rpow_one y
        _ ≤ 1 + y := by linarith
    · calc y ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hy.le (le_of_not_ge hy1) (by norm_num)
        _ ≤ 1 + y := by linarith
  · have h2 : y ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2]
    linarith

/-- Almost-everywhere finiteness of the $\eta_j$-fiber normalizing constant. -/
theorem ae_lintegral_ηCoord_ne_top {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    ∀ᵐ a ∂(ηRestMeasure n j),
      ∫⁻ y : ℝ, augmentedPosteriorDensity γSq z ((ηCoordEquiv n j).symm (a, y)) ≠ ⊤ := by
  refine ae_of_all _ fun a ↦ ?_
  set x₀ : GibbsState n := (ηCoordEquiv n j).symm (a, 0)
  have hs_eq : ∀ y : ℝ, ((ηCoordEquiv n j).symm (a, y)).s = x₀.s := fun _ ↦ rfl
  have hlat_eq : ∀ y : ℝ, ((ηCoordEquiv n j).symm (a, y)).toLatent = x₀.toLatent := fun _ ↦ rfl
  by_cases hpos : x₀.toLatent.IsPos
  · obtain ⟨hν_pos, hτ_pos, hξ_pos, hlam_pos⟩ := hpos
    have hη_self : ∀ y : ℝ, ((ηCoordEquiv n j).symm (a, y)).η j = y := fun y ↦ by
      change (piCoordEquiv ℝ j).symm (a.2.1, y) j = y
      exact piCoordEquiv_symm_self j _ y
    have hη_ne : ∀ (y : ℝ) {k : Fin n} (hk : k ≠ j),
        ((ηCoordEquiv n j).symm (a, y)).η k = x₀.η k := fun y {k} hk ↦ by
      change (piCoordEquiv ℝ j).symm (a.2.1, y) k = (piCoordEquiv ℝ j).symm (a.2.1, 0) k
      rw [piCoordEquiv_symm_of_ne _ _ _ hk, piCoordEquiv_symm_of_ne _ _ _ hk]
    let C_like : ℝ :=
      ∏ i : Fin n, omoriWeight (x₀.s i) * (Real.sqrt (2 * Real.pi * omoriVar (x₀.s i)))⁻¹
    let C_prior : ℝ :=
      (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k) *
        (gammaPDFReal (if (j : ℕ) = 0 then 1 else 1 / 2) (x₀.ν j) (x₀.τ j) *
          gammaPDFReal (1 / 2) 1 (x₀.ν j)) *
        (gammaPDFReal (1 / 2) x₀.ξ x₀.lam * gammaPDFReal (1 / 2) 1 x₀.ξ)
    have hC_like_nonneg : 0 ≤ C_like :=
      Finset.prod_nonneg fun _ _ ↦ mul_nonneg (omoriWeight_pos _).le (by positivity)
    have hC_prior_nonneg : 0 ≤ C_prior :=
      mul_nonneg
        (mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦
            shrinkageStepPriorPDFReal_nonneg_of_pos _ _ ⟨hν_pos, hτ_pos, hξ_pos, hlam_pos⟩ _)
          (mul_nonneg
            (gammaPDFReal_nonneg (by split_ifs <;> norm_num) (hν_pos j) (x₀.τ j))
            (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν j))))
        (mul_nonneg
          (gammaPDFReal_nonneg (by norm_num) hξ_pos x₀.lam)
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one x₀.ξ))
    let μ_j : ℝ := if (j : ℕ) = 0 then Real.log γSq else 0
    let v_j : ℝ≥0 :=
      if (j : ℕ) = 0 then (x₀.τ j).toNNReal else (x₀.lam * x₀.τ j).toNNReal
    refine lintegral_le_of_le_integrable
      ((integrable_truncatedNormalPDFReal_Ici μ_j v_j).const_mul (C_like * C_prior))
      (fun y ↦ mul_nonneg (mul_nonneg hC_like_nonneg hC_prior_nonneg)
        (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _))
      fun y ↦ ?_
    have hpos_y : ((ηCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
      rw [hlat_eq y]; exact ⟨hν_pos, hτ_pos, hξ_pos, hlam_pos⟩
    rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [augmentedMixturePosteriorKernel_def, hs_eq y, hlat_eq y]
    have hlike_le :
        augmentedMixtureLikelihood ((ηCoordEquiv n j).symm (a, y)).η z x₀.s ≤ C_like := by
      rw [augmentedMixtureLikelihood_def]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (omoriWeight_pos _).le
        (gaussianPDFReal_nonneg _ _ _)) fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (omoriWeight_pos _).le
      rw [gaussianPDFReal_def]
      dsimp only
      rw [Real.coe_toNNReal _ (omoriVar_pos _).le]
      have hexp_le : Real.exp (-(z i - ∑ l ∈ Finset.Iic i,
          ((ηCoordEquiv n j).symm (a, y)).η l - omoriMean (x₀.s i)) ^ 2 /
          (2 * omoriVar (x₀.s i))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (mul_nonneg zero_le_two (omoriVar_pos _).le)
      have hsqrt_nn : 0 ≤ (Real.sqrt (2 * Real.pi * omoriVar (x₀.s i)))⁻¹ := by positivity
      calc (Real.sqrt (2 * Real.pi * omoriVar (x₀.s i)))⁻¹ * _
        _ ≤ (Real.sqrt (2 * Real.pi * omoriVar (x₀.s i)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le hsqrt_nn
        _ = (Real.sqrt (2 * Real.pi * omoriVar (x₀.s i)))⁻¹ := mul_one _
    have hprior_eq : shrinkagePriorPDFReal γSq ((ηCoordEquiv n j).symm (a, y)).η x₀.toLatent =
        C_prior * TauCeti.Probability.truncatedNormalPDFReal μ_j v_j (Set.Ici μ_j) y := by
      rw [shrinkagePriorPDFReal_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have herase : (∏ k ∈ Finset.univ.erase j,
          shrinkageStepPriorPDFReal γSq ((ηCoordEquiv n j).symm (a, y)).η x₀.toLatent k) =
          ∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [shrinkageStepPriorPDFReal_def, hη_ne y (Finset.ne_of_mem_erase hk)]
      rw [herase]
      by_cases hj : (j : ℕ) = 0
      · simp only [C_prior, μ_j, v_j, hj, ↓reduceIte, shrinkageStepPriorPDFReal_def,
          GibbsState.toLatent]
        rw [hη_self y]
        ring
      · simp only [C_prior, μ_j, v_j, hj, ↓reduceIte, shrinkageStepPriorPDFReal_def,
          GibbsState.toLatent]
        rw [hη_self y]
        ring
    rw [hprior_eq]
    calc augmentedMixtureLikelihood ((ηCoordEquiv n j).symm (a, y)).η z x₀.s *
          (C_prior * TauCeti.Probability.truncatedNormalPDFReal μ_j v_j (Set.Ici μ_j) y)
      _ ≤ C_like * (C_prior * TauCeti.Probability.truncatedNormalPDFReal μ_j v_j (Set.Ici μ_j) y) :=
        mul_le_mul_of_nonneg_right hlike_le
          (mul_nonneg hC_prior_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _))
      _ = C_like * C_prior *
          TauCeti.Probability.truncatedNormalPDFReal μ_j v_j (Set.Ici μ_j) y := by ring
  · have hzero : ∀ y : ℝ, augmentedPosteriorDensity γSq z ((ηCoordEquiv n j).symm (a, y)) = 0 := by
      intro y
      have hnot_y : ¬ ((ηCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
        rw [hlat_eq y]; exact hpos
      rw [augmentedPosteriorDensity, ite_eq_right hnot_y]
    simp_rw [hzero, lintegral_zero]
    exact ENNReal.zero_ne_top

/-- Almost-everywhere finiteness of the $\nu_j$-fiber normalizing constant. -/
theorem ae_lintegral_νCoord_ne_top {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    ∀ᵐ a ∂(νRestMeasure n j),
      ∫⁻ y : ℝ, augmentedPosteriorDensity γSq z ((νCoordEquiv n j).symm (a, y)) ≠ ⊤ := by
  refine ae_of_all _ fun a ↦ ?_
  set x₀ : GibbsState n := (νCoordEquiv n j).symm (a, 0)
  have hs_eq : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).s = x₀.s := fun _ ↦ rfl
  have hη_eq : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).η = x₀.η := fun _ ↦ rfl
  have hτ_eq : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).τ = x₀.τ := fun _ ↦ rfl
  have hξ_eq : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).ξ = x₀.ξ := fun _ ↦ rfl
  have hlam_eq : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).lam = x₀.lam := fun _ ↦ rfl
  have hν_self : ∀ y : ℝ, ((νCoordEquiv n j).symm (a, y)).ν j = y := fun y ↦ by
    change (piCoordEquiv ℝ j).symm (a.2.2.1, y) j = y
    exact piCoordEquiv_symm_self j _ y
  have hν_ne : ∀ (y : ℝ) {k : Fin n} (hk : k ≠ j),
      ((νCoordEquiv n j).symm (a, y)).ν k = x₀.ν k := fun y {k} hk ↦ by
    change (piCoordEquiv ℝ j).symm (a.2.2.1, y) k = (piCoordEquiv ℝ j).symm (a.2.2.1, 0) k
    rw [piCoordEquiv_symm_of_ne _ _ _ hk, piCoordEquiv_symm_of_ne _ _ _ hk]
  by_cases hrest : (∀ k, k ≠ j → 0 < x₀.ν k) ∧ (∀ k, 0 < x₀.τ k) ∧ 0 < x₀.ξ ∧ 0 < x₀.lam
  · obtain ⟨hν_ne_pos, hτ_pos, hξ_pos, hlam_pos⟩ := hrest
    let a_j : ℝ := if (j : ℕ) = 0 then 1 else 1 / 2
    let μ_j : ℝ := if (j : ℕ) = 0 then Real.log γSq else 0
    let v_j : ℝ≥0 :=
      if (j : ℕ) = 0 then (x₀.τ j).toNNReal else (x₀.lam * x₀.τ j).toNNReal
    let C_rest : ℝ :=
      augmentedMixtureLikelihood x₀.η z x₀.s *
        (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k) *
        TauCeti.Probability.truncatedNormalPDFReal μ_j v_j (Set.Ici μ_j) (x₀.η j) *
        (gammaPDFReal (1 / 2) x₀.ξ x₀.lam * gammaPDFReal (1 / 2) 1 x₀.ξ)
    let C_gamma : ℝ :=
      (Real.Gamma a_j)⁻¹ * (x₀.τ j) ^ (a_j - 1) * (Real.Gamma (1 / 2))⁻¹
    have ha_j_or : a_j = 1 ∨ a_j = 1 / 2 := by
      dsimp only [a_j]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have ha_j_pos : 0 < a_j := by rcases ha_j_or with h | h <;> rw [h] <;> norm_num
    have hC_rest_nonneg : 0 ≤ C_rest := by
      dsimp only [C_rest]
      exact mul_nonneg (mul_nonneg (mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _)
        (Finset.prod_nonneg fun k hk ↦
          shrinkageStepPriorPDFReal_nonneg _ _ _ k (hν_ne_pos k (Finset.ne_of_mem_erase hk))))
        (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _))
        (mul_nonneg (gammaPDFReal_nonneg (by norm_num) hξ_pos x₀.lam)
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one x₀.ξ))
    have hC_gamma_nonneg : 0 ≤ C_gamma := by
      dsimp only [C_gamma]; have hτj := hτ_pos j; positivity
    refine lintegral_le_of_le_integrable
      (integrable_pos_one_add_mul_exp_neg.const_mul (C_rest * C_gamma))
      (fun y ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg hC_rest_nonneg hC_gamma_nonneg) (by positivity)
        · exact mul_nonneg (mul_nonneg hC_rest_nonneg hC_gamma_nonneg) le_rfl)
      fun y ↦ ?_
    by_cases hy : 0 < y
    · have hpos_y : ((νCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, hξ_pos, hlam_pos⟩
        · by_cases hkj : k = j
          · subst hkj; simpa [GibbsState.toLatent, hν_self y] using hy
          · simpa [GibbsState.toLatent, hν_ne y hkj] using hν_ne_pos k hkj
        · simpa [GibbsState.toLatent, hτ_eq y] using hτ_pos k
      rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkernel_eq : augmentedMixturePosteriorKernel γSq z
          ((νCoordEquiv n j).symm (a, y)).s ((νCoordEquiv n j).symm (a, y)).η
          ((νCoordEquiv n j).symm (a, y)).toLatent =
          C_rest * (gammaPDFReal a_j y (x₀.τ j) * gammaPDFReal (1 / 2) 1 y) := by
        rw [augmentedMixturePosteriorKernel_def, hs_eq y, hη_eq y, shrinkagePriorPDFReal_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : (∏ k ∈ Finset.univ.erase j,
            shrinkageStepPriorPDFReal γSq x₀.η ((νCoordEquiv n j).symm (a, y)).toLatent k) =
            ∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k :=
          Finset.prod_congr rfl fun k hk ↦ by
            simp [shrinkageStepPriorPDFReal_def, GibbsState.toLatent,
              hν_ne y (Finset.ne_of_mem_erase hk), hτ_eq y, hlam_eq y]
        rw [herase]
        by_cases hj : (j : ℕ) = 0
        · simp only [C_rest, a_j, μ_j, v_j, hj, ↓reduceIte, shrinkageStepPriorPDFReal_def,
            GibbsState.toLatent, hν_self y, hτ_eq y, hξ_eq y, hlam_eq y]
          ring
        · simp only [C_rest, a_j, μ_j, v_j, hj, ↓reduceIte, shrinkageStepPriorPDFReal_def,
            GibbsState.toLatent, hν_self y, hτ_eq y, hξ_eq y, hlam_eq y]
          ring
      rw [hkernel_eq, ite_eq_left hy]
      have hg2 : gammaPDFReal (1 / 2) 1 y =
          (Real.Gamma (1 / 2))⁻¹ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-y) := by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le]
        norm_num
      have hg1 : gammaPDFReal a_j y (x₀.τ j) ≤
          (Real.Gamma a_j)⁻¹ * y ^ a_j * (x₀.τ j) ^ (a_j - 1) := by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hτ_pos j).le, div_eq_mul_inv,
          mul_comm (y ^ a_j)]
        have hexp : Real.exp (-(y * x₀.τ j)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hτ_pos j]
        have hτj := hτ_pos j
        calc (Real.Gamma a_j)⁻¹ * y ^ a_j * (x₀.τ j) ^ (a_j - 1) * Real.exp (-(y * x₀.τ j))
          _ ≤ (Real.Gamma a_j)⁻¹ * y ^ a_j * (x₀.τ j) ^ (a_j - 1) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (Real.Gamma a_j)⁻¹ * y ^ a_j * (x₀.τ j) ^ (a_j - 1) := mul_one _
      have hrpow := rpow_sub_half_le_one_add ha_j_or hy
      have hτj := hτ_pos j
      calc C_rest * (gammaPDFReal a_j y (x₀.τ j) * gammaPDFReal (1 / 2) 1 y)
        _ ≤ C_rest * (((Real.Gamma a_j)⁻¹ * y ^ a_j * (x₀.τ j) ^ (a_j - 1)) *
              ((Real.Gamma (1 / 2))⁻¹ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-y))) := by
            rw [hg2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hg1 (by positivity)) hC_rest_nonneg
        _ = C_rest * (((Real.Gamma a_j)⁻¹ * (x₀.τ j) ^ (a_j - 1) * (Real.Gamma (1 / 2))⁻¹) *
              (y ^ a_j * y ^ (-(1 / 2 : ℝ))) * Real.exp (-y)) := by ring
        _ ≤ C_rest * (((Real.Gamma a_j)⁻¹ * (x₀.τ j) ^ (a_j - 1) * (Real.Gamma (1 / 2))⁻¹) *
              (1 + y) * Real.exp (-y)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.exp_pos _).le)
              hC_rest_nonneg
        _ = C_rest * C_gamma * ((1 + y) * Real.exp (-y)) := by dsimp only [C_gamma]; ring
    · have hnot_pos : ¬ ((νCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
        intro hp; have := hp.1 j; simp only [GibbsState.toLatent, hν_self y] at this; exact hy this
      rw [augmentedPosteriorDensity, ite_eq_right hnot_pos]
      exact bot_le
  · have hzero : ∀ y : ℝ, augmentedPosteriorDensity γSq z ((νCoordEquiv n j).symm (a, y)) = 0 := by
      intro y
      rw [augmentedPosteriorDensity, ite_eq_right]
      intro hp
      apply hrest
      refine ⟨fun k hne ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
      · simpa [GibbsState.toLatent, hν_ne y hne] using hp.1 k
      · simpa [GibbsState.toLatent, hτ_eq y] using hp.2.1 k
      · simpa [GibbsState.toLatent, hξ_eq y] using hp.2.2.1
      · simpa [GibbsState.toLatent, hlam_eq y] using hp.2.2.2
    simp_rw [hzero, lintegral_zero]
    exact ENNReal.zero_ne_top

/-- Almost-everywhere finiteness of the $\xi$-fiber normalizing constant. -/
theorem ae_lintegral_ξCoord_ne_top {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    ∀ᵐ a ∂(ξRestMeasure n),
      ∫⁻ y : ℝ, augmentedPosteriorDensity γSq z ((ξCoordEquiv n).symm (a, y)) ≠ ⊤ := by
  refine ae_of_all _ fun a ↦ ?_
  set x₀ : GibbsState n := (ξCoordEquiv n).symm (a, 0)
  have hs_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).s = x₀.s := fun _ ↦ rfl
  have hη_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).η = x₀.η := fun _ ↦ rfl
  have hν_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).ν = x₀.ν := fun _ ↦ rfl
  have hτ_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).τ = x₀.τ := fun _ ↦ rfl
  have hlam_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).lam = x₀.lam := fun _ ↦ rfl
  have hξ_eq : ∀ y : ℝ, ((ξCoordEquiv n).symm (a, y)).ξ = y := fun _ ↦ rfl
  by_cases hrest : (∀ k, 0 < x₀.ν k) ∧ (∀ k, 0 < x₀.τ k) ∧ 0 < x₀.lam
  · obtain ⟨hν_pos, hτ_pos, hlam_pos⟩ := hrest
    let C_rest : ℝ :=
      augmentedMixtureLikelihood x₀.η z x₀.s *
        ∏ j : Fin n, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent j
    let C_gamma : ℝ :=
      (Real.Gamma (1 / 2))⁻¹ * x₀.lam ^ (-(1 / 2 : ℝ)) * (Real.Gamma (1 / 2))⁻¹
    have hC_rest_nonneg : 0 ≤ C_rest := by
      refine mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _) (Finset.prod_nonneg fun k _ ↦ ?_)
      rw [shrinkageStepPriorPDFReal_def]
      split_ifs
      · exact mul_nonneg (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
          (gammaPDFReal_nonneg zero_lt_one (hν_pos k) (x₀.τ k)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν k))
      · exact mul_nonneg (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
          (gammaPDFReal_nonneg (by norm_num) (hν_pos k) (x₀.τ k)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν k))
    have hC_gamma_nonneg : 0 ≤ C_gamma := by dsimp only [C_gamma]; positivity
    refine lintegral_le_of_le_integrable
      (integrable_pos_one_add_mul_exp_neg.const_mul (C_rest * C_gamma))
      (fun y ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg hC_rest_nonneg hC_gamma_nonneg) (by positivity)
        · exact mul_nonneg (mul_nonneg hC_rest_nonneg hC_gamma_nonneg) le_rfl)
      fun y ↦ ?_
    by_cases hy : 0 < y
    · have hpos_y : ((ξCoordEquiv n).symm (a, y)).toLatent.IsPos :=
        ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hν_pos k,
         fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hτ_pos k,
         by simpa [GibbsState.toLatent, hξ_eq y] using hy,
         by simpa [GibbsState.toLatent, hlam_eq y] using hlam_pos⟩
      rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkernel_eq : augmentedMixturePosteriorKernel γSq z
          ((ξCoordEquiv n).symm (a, y)).s ((ξCoordEquiv n).symm (a, y)).η
          ((ξCoordEquiv n).symm (a, y)).toLatent =
          C_rest * (gammaPDFReal (1 / 2) y x₀.lam * gammaPDFReal (1 / 2) 1 y) := by
        rw [augmentedMixturePosteriorKernel_def, hs_eq y, hη_eq y, shrinkagePriorPDFReal_def]
        have htoLat : ((ξCoordEquiv n).symm (a, y)).toLatent =
            { ν := x₀.ν, τ := x₀.τ, ξ := y, lam := x₀.lam } := rfl
        rw [htoLat]
        have hprod : (∏ j : Fin n,
            shrinkageStepPriorPDFReal γSq x₀.η { ν := x₀.ν, τ := x₀.τ, ξ := y, lam := x₀.lam } j) =
            ∏ j : Fin n, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent j :=
          Finset.prod_congr rfl fun j _ ↦ by
            by_cases hj : (j : ℕ) = 0 <;>
              simp [shrinkageStepPriorPDFReal_def, hj, GibbsState.toLatent]
        rw [hprod]
        dsimp only [C_rest]
        ring
      rw [hkernel_eq, ite_eq_left hy]
      have hg2 : gammaPDFReal (1 / 2) 1 y =
          (Real.Gamma (1 / 2))⁻¹ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-y) := by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le]
        norm_num
      have hg1 : gammaPDFReal (1 / 2) y x₀.lam ≤
          (Real.Gamma (1 / 2))⁻¹ * y ^ (1 / 2 : ℝ) * x₀.lam ^ (-(1 / 2 : ℝ)) := by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam_pos.le, div_eq_mul_inv,
          mul_comm (y ^ (1 / 2 : ℝ))]
        have hexp : Real.exp (-(y * x₀.lam)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
        have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hsub]
        calc (Real.Gamma (1 / 2))⁻¹ * y ^ (1 / 2 : ℝ) * x₀.lam ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(y * x₀.lam))
          _ ≤ (Real.Gamma (1 / 2))⁻¹ * y ^ (1 / 2 : ℝ) * x₀.lam ^ (-(1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (Real.Gamma (1 / 2))⁻¹ * y ^ (1 / 2 : ℝ) * x₀.lam ^ (-(1 / 2 : ℝ)) := mul_one _
      have hrpow := rpow_sub_half_le_one_add (Or.inr rfl) hy
      calc C_rest * (gammaPDFReal (1 / 2) y x₀.lam * gammaPDFReal (1 / 2) 1 y)
        _ ≤ C_rest * (((Real.Gamma (1 / 2))⁻¹ * y ^ (1 / 2 : ℝ) * x₀.lam ^ (-(1 / 2 : ℝ))) *
              ((Real.Gamma (1 / 2))⁻¹ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-y))) := by
            rw [hg2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hg1 (by positivity)) hC_rest_nonneg
        _ = C_rest * (((Real.Gamma (1 / 2))⁻¹ * x₀.lam ^ (-(1 / 2 : ℝ)) * (Real.Gamma (1 / 2))⁻¹) *
              (y ^ (1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ))) * Real.exp (-y)) := by ring
        _ ≤ C_rest * (((Real.Gamma (1 / 2))⁻¹ * x₀.lam ^ (-(1 / 2 : ℝ)) * (Real.Gamma (1 / 2))⁻¹) *
              (1 + y) * Real.exp (-y)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.exp_pos _).le)
              hC_rest_nonneg
        _ = C_rest * C_gamma * ((1 + y) * Real.exp (-y)) := by dsimp only [C_gamma]; ring
    · have hnot_pos : ¬ ((ξCoordEquiv n).symm (a, y)).toLatent.IsPos := by
        intro hp; have := hp.2.2.1; simp only [GibbsState.toLatent, hξ_eq y] at this; exact hy this
      rw [augmentedPosteriorDensity, ite_eq_right hnot_pos]
      exact bot_le
  · have hzero : ∀ y : ℝ, augmentedPosteriorDensity γSq z ((ξCoordEquiv n).symm (a, y)) = 0 := by
      intro y
      rw [augmentedPosteriorDensity, ite_eq_right]
      intro hp
      apply hrest
      exact ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hp.1 k,
             fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hp.2.1 k,
             by simpa [GibbsState.toLatent, hlam_eq y] using hp.2.2.2⟩
    simp_rw [hzero, lintegral_zero]
    exact ENNReal.zero_ne_top

private lemma rpow_neg_half_mul_exp_neg_div_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    y ^ (-(1 / 2 : ℝ)) * Real.exp (-c / y) ≤ 1 + c⁻¹ := by
  by_cases hy1 : 1 ≤ y
  · have hr : y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
    have he : Real.exp (-c / y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
    calc y ^ (-(1 / 2 : ℝ)) * Real.exp (-c / y) ≤ 1 * 1 :=
          mul_le_mul hr he (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
      _ ≤ 1 + c⁻¹ := by linarith [inv_nonneg.mpr hc.le]
  · have hy1' : y ≤ 1 := le_of_not_ge hy1
    have hexp_le : Real.exp (-c / y) ≤ y / c := by
      rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have hadd := Real.add_one_le_exp (c / y)
      linarith
    have hr_mul : y ^ (-(1 / 2 : ℝ)) * y = y ^ (1 / 2 : ℝ) := by
      calc y ^ (-(1 / 2 : ℝ)) * y = y ^ (-(1 / 2 : ℝ)) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hy _ _).symm
        _ = y ^ (1 / 2 : ℝ) := by norm_num
    have hr_le : y ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hy.le hy1' (by norm_num)
    calc y ^ (-(1 / 2 : ℝ)) * Real.exp (-c / y)
      _ ≤ y ^ (-(1 / 2 : ℝ)) * (y / c) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hy.le _)
      _ = (y ^ (-(1 / 2 : ℝ)) * y) * c⁻¹ := by ring
      _ = y ^ (1 / 2 : ℝ) * c⁻¹ := by rw [hr_mul]
      _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ ≤ 1 + c⁻¹ := by linarith

private lemma truncatedNormalPDFReal_scale_le {μ x scale y : ℝ} (hx : x ≠ μ)
    (hscale : 0 < scale) (hy : 0 < y) :
    TauCeti.Probability.truncatedNormalPDFReal μ (scale * y).toNNReal (Set.Ici μ) x ≤
      2 * (Real.sqrt (2 * Real.pi * scale))⁻¹ * (1 + ((x - μ) ^ 2 / (2 * scale))⁻¹) := by
  by_cases hmem : μ ≤ x
  · have hv_ne : (scale * y).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hscale hy)).ne'
    rw [truncatedNormalPDFReal_Ici_self μ hv_ne x, ite_eq_left hmem, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ (mul_pos hscale hy).le]
    have hsqrt : Real.sqrt (2 * Real.pi * (scale * y)) =
        Real.sqrt (2 * Real.pi * scale) * Real.sqrt y := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    have hrpow_sqrt : (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
    have harg : -(x - μ) ^ 2 / (2 * (scale * y)) = -((x - μ) ^ 2 / (2 * scale)) / y := by
      ring
    have hc_pos : 0 < (x - μ) ^ 2 / (2 * scale) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
    rw [hsqrt, mul_inv, hrpow_sqrt, harg]
    calc 2 * ((Real.sqrt (2 * Real.pi * scale))⁻¹ * y ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((x - μ) ^ 2 / (2 * scale)) / y))
      _ = 2 * (Real.sqrt (2 * Real.pi * scale))⁻¹ *
            (y ^ (-(1 / 2 : ℝ)) * Real.exp (-((x - μ) ^ 2 / (2 * scale)) / y)) := by ring
      _ ≤ 2 * (Real.sqrt (2 * Real.pi * scale))⁻¹ *
            (1 + ((x - μ) ^ 2 / (2 * scale))⁻¹) :=
        mul_le_mul_of_nonneg_left (rpow_neg_half_mul_exp_neg_div_le hc_pos hy) (by positivity)
  · rw [TauCeti.Probability.truncatedNormalPDFReal_of_notMem hmem]
    positivity

private lemma truncatedNormalPDFReal_zero_mul_le {x τ y : ℝ} (hτ : 0 < τ) (hy : 0 < y) :
    TauCeti.Probability.truncatedNormalPDFReal 0 (y * τ).toNNReal (Set.Ici 0) x ≤
      2 * (Real.sqrt (2 * Real.pi * τ))⁻¹ * ((1 + y⁻¹) * Real.exp (-(x ^ 2 / (2 * τ)) / y)) := by
  by_cases hx : 0 ≤ x
  · have hv : (y * τ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hy hτ)).ne'
    rw [truncatedNormalPDFReal_Ici_self 0 hv x, ite_eq_left hx, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ (mul_pos hy hτ).le]
    have hsqrt : Real.sqrt (2 * Real.pi * (y * τ)) = Real.sqrt (2 * Real.pi * τ) * Real.sqrt y := by
      have : 2 * Real.pi * (y * τ) = (2 * Real.pi * τ) * y := by ring
      rw [this, Real.sqrt_mul (by positivity)]
    have hrpow_sqrt : (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
    have harg : -(x - 0) ^ 2 / (2 * (y * τ)) = -(x ^ 2 / (2 * τ)) / y := by ring
    rw [hsqrt, mul_inv, hrpow_sqrt, harg]
    have hr1 : y ^ (-(1 / 2 : ℝ)) ≤ 1 + y⁻¹ := by
      by_cases hy1 : 1 ≤ y
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)).trans
          (by linarith [inv_nonneg.mpr hy.le])
      · have hmul : y ^ (-(1 / 2 : ℝ)) * y ≤ 1 := by
          calc y ^ (-(1 / 2 : ℝ)) * y = y ^ (-(1 / 2 : ℝ)) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = y ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hy _ _).symm
            _ = y ^ (1 / 2 : ℝ) := by norm_num
            _ ≤ 1 := Real.rpow_le_one hy.le (le_of_not_ge hy1) (by norm_num)
        calc y ^ (-(1 / 2 : ℝ)) = (y ^ (-(1 / 2 : ℝ)) * y) * y⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
          _ ≤ 1 * y⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ ≤ 1 + y⁻¹ := by linarith
    calc 2 * ((Real.sqrt (2 * Real.pi * τ))⁻¹ * y ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2 / (2 * τ)) / y))
      _ = 2 * (Real.sqrt (2 * Real.pi * τ))⁻¹ *
            (y ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2 / (2 * τ)) / y)) := by ring
      _ ≤ 2 * (Real.sqrt (2 * Real.pi * τ))⁻¹ *
            ((1 + y⁻¹) * Real.exp (-(x ^ 2 / (2 * τ)) / y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1 (Real.exp_pos _).le)
          (by positivity)
  · rw [TauCeti.Probability.truncatedNormalPDFReal_of_notMem hx]
    have h1y : 0 ≤ 1 + y⁻¹ := by positivity
    positivity

private lemma ae_pi_eval_ne {n : ℕ} (j : Fin n) (c : ℝ) :
    ∀ᵐ η ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)), η j ≠ c := by
  have hmp := measurePreserving_piCoordEquiv (volume : Measure ℝ) j
  have hmeas : MeasurableSet {η : Fin n → ℝ | ¬ η j ≠ c} := by
    simpa only [ne_eq, not_not] using measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  rw [ae_iff, ← hmp.symm.map_eq, Measure.map_apply (piCoordEquiv ℝ j).symm.measurable hmeas]
  have hpre : (piCoordEquiv ℝ j).symm ⁻¹' {η : Fin n → ℝ | ¬ η j ≠ c} =
      Set.univ ×ˢ ({c} : Set ℝ) := by
    ext ⟨rest, y⟩
    simp [piCoordEquiv_symm_self]
  rw [hpre, Measure.prod_prod, measure_singleton, mul_zero]

private lemma ae_τRest_η_ne {n : ℕ} (j : Fin n) (c : ℝ) :
    ∀ᵐ a ∂(τRestMeasure n j), ((τCoordEquiv n j).symm (a, 0)).η j ≠ c := by
  have hae := ae_pi_eval_ne j c
  rw [ae_iff] at hae ⊢
  let S : Set (Fin n → ℝ) := {η : Fin n → ℝ | ¬ η j ≠ c}
  have hsub : {a | ¬ ((τCoordEquiv n j).symm (a, 0)).η j ≠ c} ⊆
      Set.univ ×ˢ (S ×ˢ Set.univ) := by
    intro a ha
    refine ⟨trivial, ?_, trivial⟩
    dsimp only [S, Set.mem_ofPred_eq] at ha ⊢
    simp only [GibbsState.η, τCoordEquiv, pullFactorRight] at ha
    exact ha
  refine measure_mono_null hsub ?_
  unfold τRestMeasure
  rw [Measure.prod_prod, Measure.prod_prod, hae, zero_mul, mul_zero]

private lemma ae_lamRest_η_ne {n : ℕ} (j : Fin n) (c : ℝ) :
    ∀ᵐ a ∂(ξRestMeasure n), ((lamCoordEquiv n).symm (a, 0)).η j ≠ c := by
  have hae := ae_pi_eval_ne j c
  rw [ae_iff] at hae ⊢
  let S : Set (Fin n → ℝ) := {η : Fin n → ℝ | ¬ η j ≠ c}
  have hsub : {a | ¬ ((lamCoordEquiv n).symm (a, 0)).η j ≠ c} ⊆
      Set.univ ×ˢ (S ×ˢ Set.univ) := by
    intro a ha
    refine ⟨trivial, ?_, trivial⟩
    dsimp only [S, Set.mem_ofPred_eq] at ha ⊢
    simp only [GibbsState.η, lamCoordEquiv] at ha
    exact ha
  refine measure_mono_null hsub ?_
  unfold ξRestMeasure
  rw [Measure.prod_prod, Measure.prod_prod, hae, zero_mul, mul_zero]

/-- Almost-everywhere finiteness of the $\tau_j$-fiber normalizing constant. -/
theorem ae_lintegral_τCoord_ne_top {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    ∀ᵐ a ∂(τRestMeasure n j),
      ∫⁻ y : ℝ, augmentedPosteriorDensity γSq z ((τCoordEquiv n j).symm (a, y)) ≠ ⊤ := by
  let target : ℝ := if (j : ℕ) = 0 then Real.log γSq else 0
  refine (ae_τRest_η_ne j target).mono fun a ha_ne ↦ ?_
  set x₀ : GibbsState n := (τCoordEquiv n j).symm (a, 0)
  have hs_eq : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).s = x₀.s := fun _ ↦ rfl
  have hη_eq : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).η = x₀.η := fun _ ↦ rfl
  have hν_eq : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).ν = x₀.ν := fun _ ↦ rfl
  have hξ_eq : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).ξ = x₀.ξ := fun _ ↦ rfl
  have hlam_eq : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).lam = x₀.lam := fun _ ↦ rfl
  have hτ_self : ∀ y : ℝ, ((τCoordEquiv n j).symm (a, y)).τ j = y := fun y ↦ by
    change (piCoordEquiv ℝ j).symm (a.2.2.2.1, y) j = y
    exact piCoordEquiv_symm_self j _ y
  have hτ_ne : ∀ (y : ℝ) {k : Fin n} (hk : k ≠ j),
      ((τCoordEquiv n j).symm (a, y)).τ k = x₀.τ k := fun y {k} hk ↦ by
    change (piCoordEquiv ℝ j).symm (a.2.2.2.1, y) k = (piCoordEquiv ℝ j).symm (a.2.2.2.1, 0) k
    rw [piCoordEquiv_symm_of_ne _ _ _ hk, piCoordEquiv_symm_of_ne _ _ _ hk]
  by_cases hrest : (∀ k, 0 < x₀.ν k) ∧ (∀ k, k ≠ j → 0 < x₀.τ k) ∧ 0 < x₀.ξ ∧ 0 < x₀.lam
  · obtain ⟨hν_pos, hτ_ne_pos, hξ_pos, hlam_pos⟩ := hrest
    let a_j : ℝ := if (j : ℕ) = 0 then 1 else 1 / 2
    let scale : ℝ := if (j : ℕ) = 0 then 1 else x₀.lam
    let C_rest : ℝ :=
      augmentedMixtureLikelihood x₀.η z x₀.s *
        (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k) *
        gammaPDFReal (1 / 2) 1 (x₀.ν j) *
        (gammaPDFReal (1 / 2) x₀.ξ x₀.lam * gammaPDFReal (1 / 2) 1 x₀.ξ)
    let C_tn : ℝ :=
      2 * (Real.sqrt (2 * Real.pi * scale))⁻¹ * (1 + ((x₀.η j - target) ^ 2 / (2 * scale))⁻¹)
    have ha_j_pos : 0 < a_j := by dsimp only [a_j]; split_ifs <;> norm_num
    have hscale_pos : 0 < scale := by
      dsimp only [scale]; split_ifs <;> [exact zero_lt_one; exact hlam_pos]
    have hC_rest_nonneg : 0 ≤ C_rest := by
      dsimp only [C_rest]
      refine mul_nonneg (mul_nonneg (mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _)
        (Finset.prod_nonneg fun k hk ↦ ?_))
        (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν j)))
        (mul_nonneg (gammaPDFReal_nonneg (by norm_num) hξ_pos x₀.lam)
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ξ)))
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      rw [shrinkageStepPriorPDFReal_def]
      split_ifs
      · exact mul_nonneg (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
          (gammaPDFReal_nonneg zero_lt_one (hν_pos k) (x₀.τ k)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν k))
      · exact mul_nonneg (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
          (gammaPDFReal_nonneg (by norm_num) (hν_pos k) (x₀.τ k)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν k))
    have hC_tn_nonneg : 0 ≤ C_tn := by dsimp only [C_tn]; positivity
    refine lintegral_le_of_le_integrable
      ((TauCeti.Probability.integrable_gammaPDFReal ha_j_pos (hν_pos j)).const_mul
        (C_rest * C_tn))
      (fun y ↦ mul_nonneg (mul_nonneg hC_rest_nonneg hC_tn_nonneg)
        (gammaPDFReal_nonneg ha_j_pos (hν_pos j) y))
      fun y ↦ ?_
    by_cases hy : 0 < y
    · have hpos_y : ((τCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
        refine ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hν_pos k,
                fun k ↦ ?_, hξ_pos, hlam_pos⟩
        by_cases hkj : k = j
        · subst hkj; simpa [GibbsState.toLatent, hτ_self y] using hy
        · simpa [GibbsState.toLatent, hτ_ne y hkj] using hτ_ne_pos k hkj
      rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkernel_eq : augmentedMixturePosteriorKernel γSq z
          ((τCoordEquiv n j).symm (a, y)).s ((τCoordEquiv n j).symm (a, y)).η
          ((τCoordEquiv n j).symm (a, y)).toLatent =
          C_rest * (TauCeti.Probability.truncatedNormalPDFReal target (scale * y).toNNReal
            (Set.Ici target) (x₀.η j) * gammaPDFReal a_j (x₀.ν j) y) := by
        rw [augmentedMixturePosteriorKernel_def, hs_eq y, hη_eq y, shrinkagePriorPDFReal_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : (∏ k ∈ Finset.univ.erase j,
            shrinkageStepPriorPDFReal γSq x₀.η ((τCoordEquiv n j).symm (a, y)).toLatent k) =
            ∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent k :=
          Finset.prod_congr rfl fun k hk ↦ by
            simp [shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hν_eq y,
              hτ_ne y (Finset.ne_of_mem_erase hk), hlam_eq y]
        rw [herase]
        by_cases hj : (j : ℕ) = 0
        · simp only [C_rest, target, scale, a_j, hj, ↓reduceIte, one_mul,
            shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hν_eq y, hτ_self y, hξ_eq y,
            hlam_eq y]
          ring
        · simp only [C_rest, target, scale, a_j, hj, ↓reduceIte,
            shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hν_eq y, hτ_self y, hξ_eq y,
            hlam_eq y]
          ring
      rw [hkernel_eq]
      have htn_le := truncatedNormalPDFReal_scale_le ha_ne hscale_pos hy
      calc C_rest * (TauCeti.Probability.truncatedNormalPDFReal target (scale * y).toNNReal
            (Set.Ici target) (x₀.η j) * gammaPDFReal a_j (x₀.ν j) y)
        _ ≤ C_rest * (C_tn * gammaPDFReal a_j (x₀.ν j) y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htn_le (gammaPDFReal_nonneg ha_j_pos (hν_pos j) y))
            hC_rest_nonneg
        _ = C_rest * C_tn * gammaPDFReal a_j (x₀.ν j) y := by ring
    · have hnot_pos : ¬ ((τCoordEquiv n j).symm (a, y)).toLatent.IsPos := by
        intro hp
        have := hp.2.1 j
        simp only [GibbsState.toLatent, hτ_self y] at this
        exact hy this
      rw [augmentedPosteriorDensity, ite_eq_right hnot_pos]
      exact bot_le
  · have hzero : ∀ y : ℝ, augmentedPosteriorDensity γSq z ((τCoordEquiv n j).symm (a, y)) = 0 := by
      intro y
      rw [augmentedPosteriorDensity, ite_eq_right]
      intro hp
      apply hrest
      exact ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hp.1 k,
             fun k hne ↦ by simpa [GibbsState.toLatent, hτ_ne y hne] using hp.2.1 k,
             by simpa [GibbsState.toLatent, hξ_eq y] using hp.2.2.1,
             by simpa [GibbsState.toLatent, hlam_eq y] using hp.2.2.2⟩
    simp_rw [hzero, lintegral_zero]
    exact ENNReal.zero_ne_top

private lemma one_add_inv_pow_mul_exp_neg_div_le (k : ℕ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (1 + y⁻¹) ^ k * Real.exp (-c / y) ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) := by
  by_cases hy1 : 1 ≤ y
  · have hinv : 1 + y⁻¹ ≤ 2 := by have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1; linarith
    have hexp : Real.exp (-c / y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le)
    calc (1 + y⁻¹) ^ k * Real.exp (-c / y) ≤ (2 : ℝ) ^ k * 1 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hinv k)
            hexp (Real.exp_pos _).le (by positivity)
      _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) :=
        mul_le_mul_of_nonneg_left
          (by linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / c ^ k by positivity]) (by positivity)
  · have hy1' : y ≤ 1 := le_of_not_ge hy1
    have hinv : 1 + y⁻¹ ≤ 2 * y⁻¹ := by have : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1'; linarith
    have hsum := Real.sum_le_exp_of_nonneg (x := c / y) (by positivity) (k + 1)
    have hterm : (c / y) ^ k / (k.factorial : ℝ) ≤ Real.exp (c / y) :=
      le_trans (Finset.single_le_sum (f := fun m ↦ (c / y) ^ m / (m.factorial : ℝ))
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))) hsum
    have hexp_le : Real.exp (-c / y) ≤ (k.factorial : ℝ) / c ^ k * y ^ k := by
      rw [neg_div, Real.exp_neg]
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul]
        exact (inv_le_one_iff₀).mpr (Or.inr (Real.one_le_exp (by positivity)))
      · have hpos_t : 0 < (c / y) ^ k / (k.factorial : ℝ) := by positivity
        have hinv_eq : ((c / y) ^ k / (k.factorial : ℝ))⁻¹ = (k.factorial : ℝ) / c ^ k * y ^ k := by
          rw [inv_div, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
        rw [← hinv_eq]
        exact inv_anti₀ hpos_t hterm
    calc (1 + y⁻¹) ^ k * Real.exp (-c / y)
      _ ≤ (2 * y⁻¹) ^ k * ((k.factorial : ℝ) / c ^ k * y ^ k) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hinv k)
          hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ k * ((k.factorial : ℝ) / c ^ k) * ((y⁻¹) ^ k * y ^ k) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ k * ((k.factorial : ℝ) / c ^ k) := by
        rw [← mul_pow, inv_mul_cancel₀ hy.ne', one_pow, mul_one]
      _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Almost-everywhere finiteness of the $\lambda$-fiber normalizing constant. -/
theorem ae_lintegral_lamCoord_ne_top {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) :
    ∀ᵐ a ∂(ξRestMeasure n),
      ∫⁻ y : ℝ, augmentedPosteriorDensity γSq z ((lamCoordEquiv n).symm (a, y)) ≠ ⊤ := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ae_of_all _ fun a ↦ ?_
    set x₀ : GibbsState 1 := (lamCoordEquiv 1).symm (a, 0)
    have hs_eq : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).s = x₀.s := fun _ ↦ rfl
    have hη_eq : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).η = x₀.η := fun _ ↦ rfl
    have hν_eq : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).ν = x₀.ν := fun _ ↦ rfl
    have hτ_eq : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).τ = x₀.τ := fun _ ↦ rfl
    have hξ_eq : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).ξ = x₀.ξ := fun _ ↦ rfl
    have hlam_self : ∀ y : ℝ, ((lamCoordEquiv 1).symm (a, y)).lam = y := fun _ ↦ rfl
    by_cases hrest : (∀ k, 0 < x₀.ν k) ∧ (∀ k, 0 < x₀.τ k) ∧ 0 < x₀.ξ
    · obtain ⟨hν_pos, hτ_pos, hξ_pos⟩ := hrest
      let C_rest : ℝ :=
        augmentedMixtureLikelihood x₀.η z x₀.s *
          (∏ j : Fin 1, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent j) *
          gammaPDFReal (1 / 2) 1 x₀.ξ
      have hC_rest_nonneg : 0 ≤ C_rest :=
        mul_nonneg (mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ ↦ shrinkageStepPriorPDFReal_nonneg _ _ _ j (hν_pos j)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one x₀.ξ)
      refine lintegral_le_of_le_integrable
        ((TauCeti.Probability.integrable_gammaPDFReal (by norm_num : (0 : ℝ) < 1 / 2)
          hξ_pos).const_mul C_rest)
        (fun y ↦ mul_nonneg hC_rest_nonneg (gammaPDFReal_nonneg (by norm_num) hξ_pos y)) fun y ↦ ?_
      by_cases hy : 0 < y
      · have hpos_y : ((lamCoordEquiv 1).symm (a, y)).toLatent.IsPos :=
          ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hν_pos k,
           fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hτ_pos k,
           by simpa [GibbsState.toLatent, hξ_eq y] using hξ_pos,
           by simpa [GibbsState.toLatent, hlam_self y] using hy⟩
        rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [augmentedMixturePosteriorKernel_def, hs_eq y, hη_eq y, shrinkagePriorPDFReal_def]
        have hprod : (∏ j : Fin 1,
            shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv 1).symm (a, y)).toLatent j) =
            ∏ j : Fin 1, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent j := by
          rw [Fin.prod_univ_one, Fin.prod_univ_one]
          simp [shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hν_eq y, hτ_eq y]
        rw [hprod]
        dsimp only [GibbsState.toLatent]
        rw [hξ_eq y, hlam_self y]
        change _ ≤ (augmentedMixtureLikelihood x₀.η z x₀.s *
          (∏ j : Fin 1, shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent j) *
          gammaPDFReal (1 / 2) 1 x₀.ξ) * gammaPDFReal (1 / 2) x₀.ξ y
        exact le_of_eq (by dsimp only [GibbsState.toLatent]; ring)
      · have hnot_pos : ¬ ((lamCoordEquiv 1).symm (a, y)).toLatent.IsPos := by
          intro hp; have := hp.2.2.2
          simp only [GibbsState.toLatent, hlam_self y] at this; exact hy this
        rw [augmentedPosteriorDensity, ite_eq_right hnot_pos]; exact bot_le
    · have hzero : ∀ y : ℝ,
          augmentedPosteriorDensity γSq z ((lamCoordEquiv 1).symm (a, y)) = 0 := by
        intro y; rw [augmentedPosteriorDensity, ite_eq_right]; intro hp; apply hrest
        exact ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hp.1 k,
               fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hp.2.1 k,
               by simpa [GibbsState.toLatent, hξ_eq y] using hp.2.2.1⟩
      simp_rw [hzero, lintegral_zero]; exact ENNReal.zero_ne_top
  · have hn2 : 2 ≤ n := by have := NeZero.ne n; omega
    let j₁ : Fin n := ⟨1, by omega⟩
    refine (ae_lamRest_η_ne j₁ 0).mono fun a ha_ne ↦ ?_
    set x₀ : GibbsState n := (lamCoordEquiv n).symm (a, 0)
    have hs_eq : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).s = x₀.s := fun _ ↦ rfl
    have hη_eq : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).η = x₀.η := fun _ ↦ rfl
    have hν_eq : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).ν = x₀.ν := fun _ ↦ rfl
    have hτ_eq : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).τ = x₀.τ := fun _ ↦ rfl
    have hξ_eq : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).ξ = x₀.ξ := fun _ ↦ rfl
    have hlam_self : ∀ y : ℝ, ((lamCoordEquiv n).symm (a, y)).lam = y := fun _ ↦ rfl
    by_cases hrest : (∀ k, 0 < x₀.ν k) ∧ (∀ k, 0 < x₀.τ k) ∧ 0 < x₀.ξ
    · obtain ⟨hν_pos, hτ_pos, hξ_pos⟩ := hrest
      let posSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 0 < (j : ℕ))
      let C_pre : ℝ :=
        augmentedMixtureLikelihood x₀.η z x₀.s * shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
          (∏ j ∈ posSet, (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
            (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
          gammaPDFReal (1 / 2) 1 x₀.ξ
      let c₁ : ℝ := (x₀.η j₁) ^ 2 / (2 * x₀.τ j₁)
      have hc₁_pos : 0 < c₁ := div_pos (sq_pos_of_ne_zero ha_ne) (by have := hτ_pos j₁; positivity)
      let C_bound : ℝ := C_pre * ((2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c₁ ^ n))
      have hC_pre_nonneg : 0 ≤ C_pre := by
        dsimp only [C_pre]
        refine mul_nonneg (mul_nonneg (mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _) ?_)
          (Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity)
            (mul_nonneg (gammaPDFReal_nonneg (by norm_num) (hν_pos j) (x₀.τ j))
              (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν j)))))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one x₀.ξ)
        rw [shrinkageStepPriorPDFReal_def]
        simp only [Fin.val_zero, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
          (gammaPDFReal_nonneg zero_lt_one (hν_pos 0) (x₀.τ 0)))
          (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν 0))
      have hC_bound_nonneg : 0 ≤ C_bound := mul_nonneg hC_pre_nonneg (by positivity)
      refine lintegral_le_of_le_integrable
        ((TauCeti.Probability.integrable_gammaPDFReal (by norm_num : (0 : ℝ) < 1 / 2)
          hξ_pos).const_mul C_bound)
        (fun y ↦ mul_nonneg hC_bound_nonneg (gammaPDFReal_nonneg (by norm_num) hξ_pos y)) fun y ↦ ?_
      by_cases hy : 0 < y
      · have hpos_y : ((lamCoordEquiv n).symm (a, y)).toLatent.IsPos :=
          ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hν_pos k,
           fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hτ_pos k,
           by simpa [GibbsState.toLatent, hξ_eq y] using hξ_pos,
           by simpa [GibbsState.toLatent, hlam_self y] using hy⟩
        rw [augmentedPosteriorDensity, ite_eq_left hpos_y]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [augmentedMixturePosteriorKernel_def, hs_eq y, hη_eq y, shrinkagePriorPDFReal_def]
        have hsplit0 : (∏ j : Fin n,
            shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j) =
            shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
              ∏ j ∈ posSet,
                shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
          refine congrArg₂ (· * ·) ?_ (Finset.prod_congr ?_ fun _ _ ↦ rfl)
          · simp [shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hν_eq y, hτ_eq y]
          · ext j
            simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, posSet,
              Finset.mem_filter, true_and, Fin.ext_iff, Fin.val_zero]
            exact Nat.pos_iff_ne_zero.symm
        have hj₁_mem : j₁ ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j₁]⟩
        have h1y_ge1 : 1 ≤ 1 + y⁻¹ := by linarith [inv_nonneg.mpr hy.le]
        have h1y : 0 ≤ 1 + y⁻¹ := zero_le_one.trans h1y_ge1
        have hprod_erase_nonneg : 0 ≤ ∏ j ∈ posSet.erase j₁,
            (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
              (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j)) :=
          Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity)
            (mul_nonneg (gammaPDFReal_nonneg (by norm_num) (hν_pos j) (x₀.τ j))
              (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν j)))
        have hpos_le : (∏ j ∈ posSet,
            shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j) ≤
            (∏ j ∈ posSet, (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
              (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
              ((1 + y⁻¹) ^ n * Real.exp (-c₁ / y)) := by
          rw [← Finset.mul_prod_erase posSet _ hj₁_mem, ← Finset.mul_prod_erase posSet _ hj₁_mem]
          have hj₁_ne0 : (j₁ : ℕ) ≠ 0 := by simp [j₁]
          have hτ1 : 0 < x₀.τ j₁ := hτ_pos j₁
          have hv1 : (y * x₀.τ j₁).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hy hτ1)).ne'
          have hj₁_bound :
              shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j₁ ≤
                ((2 * (Real.sqrt (2 * Real.pi * x₀.τ j₁))⁻¹) *
                  (gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁))) *
                  ((1 + y⁻¹) * Real.exp (-c₁ / y)) := by
            simp only [shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hj₁_ne0, ↓reduceIte,
              hν_eq y, hτ_eq y, hlam_self y]
            have htn := truncatedNormalPDFReal_zero_mul_le (x := x₀.η j₁) (hτ_pos j₁) hy
            have hν1 := hν_pos j₁
            have hgp1 := gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hν1 (x₀.τ j₁)
            have hgp2 := gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (x₀.ν j₁)
            calc TauCeti.Probability.truncatedNormalPDFReal 0 (y * x₀.τ j₁).toNNReal
                  (Set.Ici 0) (x₀.η j₁) *
                  gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁)
              _ ≤ (2 * (Real.sqrt (2 * Real.pi * x₀.τ j₁))⁻¹ *
                    ((1 + y⁻¹) * Real.exp (-c₁ / y))) *
                    gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htn hgp1) hgp2
              _ = _ := by ring
          have herase_bound : (∏ j ∈ posSet.erase j₁,
              shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j) ≤
              (∏ j ∈ posSet.erase j₁,
                (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
                  (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
                (1 + y⁻¹) ^ (posSet.erase j₁).card := by
            rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod₀
              (fun _ _ ↦ shrinkageStepPriorPDFReal_nonneg_of_pos _ _ hpos_y _) fun j hj_mem ↦ ?_
            have hj_pos : 0 < (j : ℕ) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj_mem)).2
            have hj_ne0 : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj_pos
            simp only [shrinkageStepPriorPDFReal_def, GibbsState.toLatent, hj_ne0, ↓reduceIte,
              hν_eq y, hτ_eq y, hlam_self y]
            have htn := truncatedNormalPDFReal_zero_mul_le (x := x₀.η j) (hτ_pos j) hy
            have hexp1 : Real.exp (-((x₀.η j) ^ 2 / (2 * x₀.τ j)) / y) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have hτj := hτ_pos j
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hy.le
            have hνj := hν_pos j
            have hgp1 := gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hνj (x₀.τ j)
            have hgp2 := gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (x₀.ν j)
            calc TauCeti.Probability.truncatedNormalPDFReal 0 (y * x₀.τ j).toNNReal
                  (Set.Ici 0) (x₀.η j) *
                  gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j)
              _ ≤ (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹ * ((1 + y⁻¹) * 1)) *
                    gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hgp1) hgp2
                exact htn.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp1 h1y) (by positivity))
              _ = _ := by ring
          have hcard_le : (posSet.erase j₁).card + 1 ≤ n := by
            have hcard_pos : posSet.card ≤ n := le_trans (Finset.card_le_univ posSet) (by simp)
            have her := Finset.card_erase_add_one hj₁_mem
            omega
          have hpow_le : (1 + y⁻¹) * ((1 + y⁻¹) ^ (posSet.erase j₁).card) ≤ (1 + y⁻¹) ^ n := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ h1y_ge1 hcard_le
          have hν1 := hν_pos j₁
          have hτ1_nn : 0 ≤ (2 * (Real.sqrt (2 * Real.pi * x₀.τ j₁))⁻¹) *
              (gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁)) :=
            mul_nonneg (by positivity) (mul_nonneg (gammaPDFReal_nonneg (by norm_num) hν1 (x₀.τ j₁))
              (gammaPDFReal_nonneg (by norm_num) zero_lt_one (x₀.ν j₁)))
          calc shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j₁ *
                ∏ j ∈ posSet.erase j₁,
                  shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j
            _ ≤ (((2 * (Real.sqrt (2 * Real.pi * x₀.τ j₁))⁻¹) *
                  (gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁))) *
                  ((1 + y⁻¹) * Real.exp (-c₁ / y))) *
                ((∏ j ∈ posSet.erase j₁,
                  (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
                    (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
                  (1 + y⁻¹) ^ (posSet.erase j₁).card) :=
              mul_le_mul hj₁_bound herase_bound
                (Finset.prod_nonneg fun _ _ ↦
                  shrinkageStepPriorPDFReal_nonneg_of_pos _ _ hpos_y _)
                (mul_nonneg hτ1_nn (mul_nonneg h1y (Real.exp_pos _).le))
            _ = _ := by ring
            _ ≤ ((2 * (Real.sqrt (2 * Real.pi * x₀.τ j₁))⁻¹) *
                  (gammaPDFReal (1 / 2) (x₀.ν j₁) (x₀.τ j₁) * gammaPDFReal (1 / 2) 1 (x₀.ν j₁)) *
                  ∏ j ∈ posSet.erase j₁,
                    (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
                      (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
                ((1 + y⁻¹) ^ n * Real.exp (-c₁ / y)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
                (mul_nonneg hτ1_nn hprod_erase_nonneg)
        have hexp_bound := one_add_inv_pow_mul_exp_neg_div_le n hc₁_pos hy
        have htail_eq :
            gammaPDFReal (1 / 2) ((lamCoordEquiv n).symm (a, y)).toLatent.ξ
                ((lamCoordEquiv n).symm (a, y)).toLatent.lam *
              gammaPDFReal (1 / 2) 1 ((lamCoordEquiv n).symm (a, y)).toLatent.ξ =
              gammaPDFReal (1 / 2) x₀.ξ y * gammaPDFReal (1 / 2) 1 x₀.ξ := by
          dsimp only [GibbsState.toLatent]; rw [hξ_eq y, hlam_self y]
        rw [hsplit0, htail_eq]
        have hfront_nn : 0 ≤ augmentedMixtureLikelihood x₀.η z x₀.s *
            shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
            gammaPDFReal (1 / 2) 1 x₀.ξ :=
          mul_nonneg (mul_nonneg (augmentedMixtureLikelihood_nonneg _ _ _)
            (shrinkageStepPriorPDFReal_nonneg _ _ _ 0 (hν_pos 0)))
            (gammaPDFReal_nonneg (by norm_num) zero_lt_one x₀.ξ)
        calc augmentedMixtureLikelihood x₀.η z x₀.s *
              ((shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
                ∏ j ∈ posSet,
                  shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j) *
              (gammaPDFReal (1 / 2) x₀.ξ y * gammaPDFReal (1 / 2) 1 x₀.ξ))
          _ = (augmentedMixtureLikelihood x₀.η z x₀.s *
                shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
                gammaPDFReal (1 / 2) 1 x₀.ξ) *
              (∏ j ∈ posSet,
                shrinkageStepPriorPDFReal γSq x₀.η ((lamCoordEquiv n).symm (a, y)).toLatent j) *
              gammaPDFReal (1 / 2) x₀.ξ y := by ring
          _ ≤ (augmentedMixtureLikelihood x₀.η z x₀.s *
                shrinkageStepPriorPDFReal γSq x₀.η x₀.toLatent 0 *
                gammaPDFReal (1 / 2) 1 x₀.ξ) *
              ((∏ j ∈ posSet,
                (2 * (Real.sqrt (2 * Real.pi * x₀.τ j))⁻¹) *
                  (gammaPDFReal (1 / 2) (x₀.ν j) (x₀.τ j) * gammaPDFReal (1 / 2) 1 (x₀.ν j))) *
                ((1 + y⁻¹) ^ n * Real.exp (-c₁ / y))) *
              gammaPDFReal (1 / 2) x₀.ξ y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpos_le hfront_nn)
              (gammaPDFReal_nonneg (by norm_num) hξ_pos y)
          _ = C_pre * ((1 + y⁻¹) ^ n * Real.exp (-c₁ / y)) * gammaPDFReal (1 / 2) x₀.ξ y := by
            dsimp only [C_pre]; ring
          _ ≤ C_bound * gammaPDFReal (1 / 2) x₀.ξ y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_bound hC_pre_nonneg)
              (gammaPDFReal_nonneg (by norm_num) hξ_pos y)
      · have hnot_pos : ¬ ((lamCoordEquiv n).symm (a, y)).toLatent.IsPos := by
          intro hp; have := hp.2.2.2
          simp only [GibbsState.toLatent, hlam_self y] at this; exact hy this
        rw [augmentedPosteriorDensity, ite_eq_right hnot_pos]; exact bot_le
    · have hzero : ∀ y : ℝ,
          augmentedPosteriorDensity γSq z ((lamCoordEquiv n).symm (a, y)) = 0 := by
        intro y; rw [augmentedPosteriorDensity, ite_eq_right]; intro hp; apply hrest
        exact ⟨fun k ↦ by simpa [GibbsState.toLatent, hν_eq y] using hp.1 k,
               fun k ↦ by simpa [GibbsState.toLatent, hτ_eq y] using hp.2.1 k,
               by simpa [GibbsState.toLatent, hξ_eq y] using hp.2.2.1⟩
      simp_rw [hzero, lintegral_zero]; exact ENNReal.zero_ne_top

end FiberFinitenessBounds

end Papers.arxiv_2411_08338

end
