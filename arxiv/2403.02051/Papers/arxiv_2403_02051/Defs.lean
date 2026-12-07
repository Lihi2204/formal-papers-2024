/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v2), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions and Stable Noise Distributions for Heavy-Tailed (S)GD Privacy

This module sets up total variation, `(ε, δ)`-differential privacy equivalence, $V$-uniform
ergodicity, and the normalized rotationally invariant $\alpha$-stable noise law for
`arXiv:2403.02051v2` ("Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees without
Gradient Clipping").

## Main declarations

* `Papers.«arxiv-2403.02051».paperTV`, `Papers.«arxiv-2403.02051».prop_tv_dp`,
  `Papers.«arxiv-2403.02051».paperTV_eq_iSup_abs_measureReal_sub`,
  `Papers.«arxiv-2403.02051».paperTV_eq_half_weightedTVDist_one`,
  `Papers.«arxiv-2403.02051».paperTV_le_half_weightedTVDist`: paper-normalized total variation
  distance and its equivalence with `(0, δ)`-differential privacy.
* `Papers.«arxiv-2403.02051».IsVUniformlyErgodic`: $V$-uniform ergodicity of a Markov kernel.
* `Papers.«arxiv-2403.02051».isotropicStableDensity`,
  `Papers.«arxiv-2403.02051».isotropicStableLaw`,
  `Papers.«arxiv-2403.02051».isotropicStableLaw_eq_bind_subordinator`,
  `Papers.«arxiv-2403.02051».scaledNoiseLaw`: rotationally invariant $\alpha$-stable density,
  normalized probability law with $\widehat{\xi}(u) = \exp(-\|u\|^\alpha)$ ($\alpha \in (0, 2]$),
  subordination representation, and $\sigma$-rescaled step noise.

## Source correspondence

`main.tex` (`arXiv:2403.02051v2`):
* Definition 1 (Eq. (4)), Definition 2 (Eq. (5)), Proposition 3: `paperTV`,
  `paperTV_eq_iSup_abs_measureReal_sub`, `paperTV_eq_half_weightedTVDist_one`, `prop_tv_dp`,
  `paperTV_le_half_weightedTVDist`.
* Definition 5: `IsVUniformlyErgodic`.
* Eq. (10): `isotropicStableDensity`, `isotropicStableLaw`,
  `isotropicStableLaw_two`, `isotropicStableLaw_eq_bind_subordinator`, `scaledNoiseLaw`.

## Formalization notes

None in the declarations of this module (see `Papers/arxiv-2403.02051/Assumptions.lean` and
`Papers/arxiv-2403.02051/README.md`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_02051

/-! ### 1. Differential Privacy, Total Variation, and V-Uniform Ergodicity -/

section TVAndPrivacy

variable {Y : Type*} [MeasurableSpace Y]

/-- Paper-normalized total variation distance
$\mathrm{TV}(\mu, \nu) = \frac{1}{2} \|\mu - \nu\|_{\mathrm{TV}}$ matching Definition 2
(Eq. (5)) of `arXiv:2403.02051v2`. -/
def paperTV (μ ν : Measure Y) : ℝ :=
  2⁻¹ * MeasureTheory.tvDist μ ν

/-- Definitional unfolding for `paperTV`. -/
theorem paperTV_def (μ ν : Measure Y) :
    paperTV μ ν = 2⁻¹ * MeasureTheory.tvDist μ ν := by rfl

/-- Nonnegativity of `paperTV`. -/
@[simp]
theorem paperTV_nonneg (μ ν : Measure Y) : 0 ≤ paperTV μ ν :=
  mul_nonneg (by positivity) tvDist_nonneg

/-- Symmetry of `paperTV`. -/
theorem paperTV_symm (μ ν : Measure Y) : paperTV μ ν = paperTV ν μ := by
  rw [paperTV_def, paperTV_def, tvDist_comm]

/-- For probability measures $\mu, \nu$, `paperTV μ ν` equals $\frac{1}{2} \|\mu - \nu\|_1$ in terms
of `ProbabilityTheory.weightedTVDist`. -/
theorem paperTV_eq_half_weightedTVDist_one (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTV μ ν = 2⁻¹ * weightedTVDist (fun _ : Y ↦ (1 : ℝ)) μ ν := by
  rw [paperTV_def, weightedTVDist_one]

/-- Whenever a measurable weight $V$ satisfies $1 \le V$ pointwise and is integrable against
probability measures $\mu$ and $\nu$, $\mathrm{TV}(\mu, \nu) \le \frac{1}{2} \|\mu - \nu\|_V$. -/
theorem paperTV_le_half_weightedTVDist {V : Y → ℝ} {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hV1 : ∀ y, 1 ≤ V y) (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    paperTV μ ν ≤ 2⁻¹ * weightedTVDist V μ ν := by
  rw [paperTV_def]
  exact mul_le_mul_of_nonneg_left (tvDist_le_weightedTVDist hV1 hVμ hVν) (by positivity)

/-- Eventwise supremum representation of `paperTV` for probability measures
(Definition 2, Eq. (5)). -/
theorem paperTV_eq_iSup_abs_measureReal_sub (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTV μ ν = sSup {r : ℝ | ∃ E : Set Y, MeasurableSet E ∧ r = |μ.real E - ν.real E|} := by
  let S : Set ℝ := {r : ℝ | ∃ E : Set Y, MeasurableSet E ∧ r = |μ.real E - ν.real E|}
  have hS_bdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro r ⟨E, _, rfl⟩
    have h1 : |μ.real E - ν.real E| ≤ |μ.real E| + |ν.real E| := abs_sub _ _
    have hμ : |μ.real E| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hν : |ν.real E| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    linarith
  have hbound : ∀ E : Set Y, MeasurableSet E → |μ.real E - ν.real E| ≤ paperTV μ ν := by
    intro E hE
    have h2 : etvDist μ ν ≤ 2 * ENNReal.ofReal (paperTV μ ν) := by
      rw [paperTV_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul, ofReal_tvDist]
    have hle1 : μ E ≤ ν E + ENNReal.ofReal (paperTV μ ν) :=
      (etvDist_le_two_mul_iff (by simp)).mp h2 E hE
    have hle2 : μ Eᶜ ≤ ν Eᶜ + ENNReal.ofReal (paperTV μ ν) :=
      (etvDist_le_two_mul_iff (by simp)).mp h2 Eᶜ hE.compl
    have hr1 : μ.real E ≤ ν.real E + paperTV μ ν := by
      have := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν E, ENNReal.ofReal_ne_top⟩) hle1
      simpa [Measure.real, ENNReal.toReal_add (measure_ne_top ν E) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (paperTV_nonneg μ ν)] using this
    have hr2 : μ.real Eᶜ ≤ ν.real Eᶜ + paperTV μ ν := by
      have := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν Eᶜ, ENNReal.ofReal_ne_top⟩) hle2
      simpa [Measure.real, ENNReal.toReal_add (measure_ne_top ν Eᶜ) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (paperTV_nonneg μ ν)] using this
    rw [measureReal_compl hE, measureReal_compl hE, probReal_univ, probReal_univ] at hr2
    rw [abs_le]
    constructor <;> linarith
  refine le_antisymm ?_ (Real.sSup_le (fun r ⟨E, hE, hr⟩ ↦ hr ▸ hbound E hE) (paperTV_nonneg μ ν))
  have hsSup_nn : 0 ≤ sSup S := le_csSup hS_bdd ⟨∅, MeasurableSet.empty, by simp⟩
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (sSup S) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun E hE ↦ ?_
    have hE_le : |μ.real E - ν.real E| ≤ sSup S := le_csSup hS_bdd ⟨E, hE, rfl⟩
    have hreal : μ.real E ≤ ν.real E + sSup S := by linarith [(le_abs_self _).trans hE_le]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hsSup_nn,
      ofReal_measureReal] at hof
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hsSup_nn, ← tvDist] at hto
  rw [paperTV_def]
  linarith

/-- Characterization of $(0, \delta)$-differential privacy in terms of total variation stability
(Proposition 3 of `arXiv:2403.02051v2`). -/
theorem prop_tv_dp {X : Type*} {n : ℕ} (A : (Fin n → X) → Measure Y)
    [∀ S, IsProbabilityMeasure (A S)] {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ S S' : Fin n → X, AdjacentDatasets S S' → paperTV (A S) (A S') ≤ δ) ↔
      IsDifferentiallyPrivate A 0 δ := by
  rw [isDifferentiallyPrivate_iff]
  constructor
  · intro hTV S S' hAdj
    rw [isApproxIndistinguishable_iff]
    refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun E hE ↦ ?_⟩
    have hE_bound : |(A S).real E - (A S').real E| ≤ δ := by
      have hsup := hTV S S' hAdj
      rw [paperTV_eq_iSup_abs_measureReal_sub] at hsup
      have hmem : |(A S).real E - (A S').real E| ≤
          sSup {r : ℝ | ∃ E : Set Y, MeasurableSet E ∧ r = |(A S).real E - (A S').real E|} := by
        refine le_csSup ⟨2, ?_⟩ ⟨E, hE, rfl⟩
        rintro r ⟨F, _, rfl⟩
        have h1 : (A S).real F ≤ 1 :=
          (measureReal_mono (Set.subset_univ F)).trans_eq probReal_univ
        have h2 : (A S').real F ≤ 1 :=
          (measureReal_mono (Set.subset_univ F)).trans_eq probReal_univ
        have h3 : 0 ≤ (A S).real F := measureReal_nonneg
        have h4 : 0 ≤ (A S').real F := measureReal_nonneg
        rw [abs_le]
        constructor <;> linarith
      exact hmem.trans hsup
    rw [approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
    rw [abs_le] at hE_bound
    exact ⟨by linarith, by linarith⟩
  · intro hDP S S' hAdj
    have hInd := hDP S S' hAdj
    have hetv : etvDist (A S) (A S') ≤ 2 * ENNReal.ofReal δ := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun E hE ↦ ?_
      have hle := (hInd.approxIndistinguishableReal hE).1
      rw [Real.exp_zero, one_mul] at hle
      have hof := ENNReal.ofReal_le_ofReal hle
      rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hδ, ofReal_measureReal] at hof
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hδ, ← tvDist] at hto
    rw [paperTV_def]
    linarith

/-- Definition of $V$-uniform ergodicity (Definition 5): a Markov kernel $\kappa$ with
invariant probability measure $\pi$ satisfies
$\| \kappa^k(\theta, \cdot) - \pi \|_V \le c V(\theta) \rho^k$ for constants $c > 0$,
$\rho \in [0, 1)$, all states $\theta$, and all steps $k \in \mathbb{N}$, where $V \ge 1$ is
measurable and integrable under $\pi$ and every $\kappa^k(\theta, \cdot)$. -/
def IsVUniformlyErgodic {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (π : Measure S) (V : S → ℝ) (c ρ : ℝ) : Prop :=
  IsProbabilityMeasure π ∧ κ.Invariant π ∧
    Measurable V ∧ (∀ x, 1 ≤ V x) ∧ Integrable V π ∧
    (∀ x (k : ℕ), Integrable V ((κ ^ k) x)) ∧
    0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (x : S) (k : ℕ), weightedTVDist V ((κ ^ k) x) π ≤ c * V x * ρ ^ k

/-- Unfolding characterization of `IsVUniformlyErgodic`. -/
@[simp, grind =]
theorem isVUniformlyErgodic_iff {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (π : Measure S) (V : S → ℝ) (c ρ : ℝ) :
    IsVUniformlyErgodic κ π V c ρ ↔
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
        Measurable V ∧ (∀ x, 1 ≤ V x) ∧ Integrable V π ∧
        (∀ x (k : ℕ), Integrable V ((κ ^ k) x)) ∧
        0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (x : S) (k : ℕ), weightedTVDist V ((κ ^ k) x) π ≤ c * V x * ρ ^ k :=
  Iff.rfl

/-- Ergodic bound projection from `IsVUniformlyErgodic`. -/
theorem IsVUniformlyErgodic.weightedTVDist_pow_le {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {π : Measure S} {V : S → ℝ} {c ρ : ℝ}
    (h : IsVUniformlyErgodic κ π V c ρ) (x : S) (k : ℕ) :
    weightedTVDist V ((κ ^ k) x) π ≤ c * V x * ρ ^ k :=
  h.2.2.2.2.2.2.2.2.2 x k

end TVAndPrivacy

/-! ### 2. Isotropic α-Stable Noise Distribution -/

section StableNoise

/-- Density of the rotationally invariant $\alpha$-stable law on $\mathbb{R}^d$ at time $t > 0$
with characteristic function $\exp(-t \|u\|^\alpha)$ (Eq. (10)): equals
`gaussianWholeSpaceKernel (2 * t) 0` at $\alpha = 2$ (covariance $2 t I_d$) and
`isotropicStableKernel d α t 0` for $0 < \alpha < 2$. -/
def isotropicStableDensity (d : ℕ) (α t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if α = 2 then gaussianWholeSpaceKernel (2 * t) 0 y else isotropicStableKernel d α t 0 y

/-- Definitional unfolding for `isotropicStableDensity`. -/
theorem isotropicStableDensity_def (d : ℕ) (α t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableDensity d α t y =
      if α = 2 then gaussianWholeSpaceKernel (2 * t) 0 y
      else isotropicStableKernel d α t 0 y := by rfl

/-- Evaluation of `isotropicStableDensity` at $\alpha = 2$. -/
@[simp]
theorem isotropicStableDensity_two (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableDensity d 2 t y = gaussianWholeSpaceKernel (2 * t) 0 y := by
  rw [isotropicStableDensity_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Evaluation of `isotropicStableDensity` for $\alpha < 2$. -/
theorem isotropicStableDensity_of_lt_two {d : ℕ} {α : ℝ} (hα2 : α < 2) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableDensity d α t y = isotropicStableKernel d α t 0 y := by
  rw [isotropicStableDensity_def]
  split_ifs with h
  · exact absurd h hα2.ne
  · rfl

/-- Nonnegativity of `isotropicStableDensity`. -/
theorem isotropicStableDensity_nonneg (d : ℕ) (α t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isotropicStableDensity d α t y := by
  rw [isotropicStableDensity_def]
  split_ifs
  · exact gaussianWholeSpaceKernel_nonneg _ _ _
  · exact isotropicStableKernel_nonneg _ _ _ _

/-- Measurability of `isotropicStableDensity` in $y$. -/
theorem measurable_isotropicStableDensity {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Measurable (isotropicStableDensity d α t) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · have heq : isotropicStableDensity d 2 t = fun y ↦ isotropicStableKernel d 2 (2 * t) 0 y :=
      funext fun y ↦ by rw [isotropicStableDensity_two, isotropicStableKernel_two]
    rw [heq]
    exact (measurable_isotropicStableKernel (d := d) zero_lt_two le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  · have heq : isotropicStableDensity d α t = fun y ↦ isotropicStableKernel d α t 0 y :=
      funext fun y ↦ isotropicStableDensity_of_lt_two hαlt t y
    rw [heq]
    exact (measurable_isotropicStableKernel (d := d) hα0 hα2).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Integrability of `isotropicStableDensity` for $0 < \alpha \le 2$ and $t > 0$. -/
theorem integrable_isotropicStableDensity {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) :
    Integrable (isotropicStableDensity d α t) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · have heq : isotropicStableDensity d 2 t = fun y ↦ isotropicStableKernel d 2 (2 * t) 0 y :=
      funext fun y ↦ by rw [isotropicStableDensity_two, isotropicStableKernel_two]
    rw [heq]
    exact integrable_isotropicStableKernel (d := d) zero_lt_two le_rfl (by positivity) 0
  · have heq : isotropicStableDensity d α t = fun y ↦ isotropicStableKernel d α t 0 y :=
      funext fun y ↦ isotropicStableDensity_of_lt_two hαlt t y
    rw [heq]
    exact integrable_isotropicStableKernel (d := d) hα0 hα2 ht 0

/-- Total mass one of `isotropicStableDensity` for $0 < \alpha \le 2$ and $t > 0$. -/
theorem integral_isotropicStableDensity_eq_one {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) :
    ∫ y, isotropicStableDensity d α t y = 1 := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · have heq : isotropicStableDensity d 2 t = fun y ↦ gaussianWholeSpaceKernel (2 * t) 0 y :=
      funext fun y ↦ isotropicStableDensity_two d t y
    rw [heq]
    exact integral_gaussianWholeSpaceKernel_eq_one (by positivity) 0
  · have heq : isotropicStableDensity d α t = fun y ↦ isotropicStableKernel d α t 0 y :=
      funext fun y ↦ isotropicStableDensity_of_lt_two hαlt t y
    rw [heq]
    exact integral_isotropicStableKernel_eq_one hα0 hα2 ht 0

/-- Probability measure of the rotationally invariant $\alpha$-stable distribution on
$\mathbb{R}^d$ at time $t > 0$ (Eq. (10)), defaulting to $\delta_0$ outside
$(0, 2] \times (0, \infty)$. -/
def isotropicStableLaw (d : ℕ) (α t : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if 0 < α ∧ α ≤ 2 ∧ 0 < t then
    volume.withDensity (fun y ↦ ENNReal.ofReal (isotropicStableDensity d α t y))
  else Measure.dirac 0

/-- Definitional unfolding for `isotropicStableLaw`. -/
theorem isotropicStableLaw_def (d : ℕ) (α t : ℝ) :
    isotropicStableLaw d α t =
      if 0 < α ∧ α ≤ 2 ∧ 0 < t then
        volume.withDensity (fun y ↦ ENNReal.ofReal (isotropicStableDensity d α t y))
      else Measure.dirac 0 := by rfl

/-- Evaluation of `isotropicStableLaw` in the active regime $0 < \alpha \le 2$, $t > 0$. -/
theorem isotropicStableLaw_of_pos {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t) :
    isotropicStableLaw d α t =
      volume.withDensity (fun y ↦ ENNReal.ofReal (isotropicStableDensity d α t y)) := by
  rw [isotropicStableLaw_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hα0, hα2, ht⟩ h

/-- `isotropicStableLaw d α t` is always a probability measure. -/
instance instIsProbabilityMeasureIsotropicStableLaw (d : ℕ) (α t : ℝ) :
    IsProbabilityMeasure (isotropicStableLaw d α t) := by
  rw [isotropicStableLaw_def]
  split_ifs with h
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicStableDensity h.1 h.2.1 h.2.2)
        (ae_of_all _ (isotropicStableDensity_nonneg d α t)),
      integral_isotropicStableDensity_eq_one h.1 h.2.1 h.2.2, ENNReal.ofReal_one]
  · exact Measure.dirac.isProbabilityMeasure

/-- Integration against `isotropicStableLaw` reduces to Lebesgue integration against
`isotropicStableDensity`. -/
theorem integral_isotropicStableLaw {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y, f y ∂(isotropicStableLaw d α t) = ∫ y, isotropicStableDensity d α t y • f y := by
  rw [isotropicStableLaw_of_pos hα0 hα2 ht,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_isotropicStableDensity hα0 hα2).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (isotropicStableDensity_nonneg d α t y)]

/-- Integrability equivalence against `isotropicStableLaw`. -/
theorem integrable_isotropicStableLaw_iff {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable f (isotropicStableLaw d α t) ↔
      Integrable (fun y ↦ isotropicStableDensity d α t y • f y) := by
  rw [isotropicStableLaw_of_pos hα0 hα2 ht,
    integrable_withDensity_iff_integrable_smul'
      (measurable_isotropicStableDensity hα0 hα2).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (isotropicStableDensity_nonneg d α t y)]

/-- Identification of the Gaussian kernel density `gaussianWholeSpaceKernel (2 * s) 0` with
`TauCeti.Probability.multivariateGaussianPDFReal 0 ((2 * s) • 1)`. -/
private theorem gaussianWholeSpaceKernel_two_mul_eq_mvnPDF {d : ℕ} {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel (2 * s) 0 y =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d))
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) y := by
  rw [gaussianWholeSpaceKernel_of_pos (by positivity), TauCeti.heatKernel_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def, finrank_euclideanSpace_fin]
  simp only [zero_sub, norm_neg, sub_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one]
  have hs2 : 0 < 2 * s := by positivity
  have hinv_mat : ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (2 * s)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs2.ne', one_smul,
      Matrix.mul_one]
  have h1y : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by
    ext i
    simp
  have hquad : ⟪y, ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin y⟫ =
      (2 * s)⁻¹ * ‖y‖ ^ 2 := by
    rw [hinv_mat, map_smul, LinearMap.smul_apply, real_inner_smul_right, h1y,
      real_inner_self_eq_norm_sq]
  have hpow : ((2 * s) ^ d) ^ (-(1 : ℝ) / 2) = (2 * s) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 * s) d, ← Real.rpow_mul hs2.le]
    congr 1; ring
  have h4pi : (4 * Real.pi * (2 * s / 2)) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * s) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * s / 2) = (2 * Real.pi) * (2 * s) by ring,
      Real.mul_rpow (by positivity) hs2.le]
  have hexp_arg : -‖y‖ ^ 2 / (4 * (2 * s / 2)) = -((2 * s)⁻¹ * ‖y‖ ^ 2) / 2 := by ring
  rw [hquad, hpow, h4pi, hexp_arg]

/-- For $s > 0$, weighting Lebesgue measure by `gaussianWholeSpaceKernel (2 * s) 0` yields the
isotropic multivariate Gaussian measure $\mathcal{N}(0, 2 s I_d)$. -/
theorem withDensity_gaussianWholeSpaceKernel_eq_multivariateGaussian {d : ℕ} {s : ℝ} (hs : 0 < s) :
    volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) 0 y)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hS : ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    gaussianWholeSpaceKernel_two_mul_eq_mvnPDF hs]

/-- At $\alpha = 2$ and $t > 0$, `isotropicStableLaw d 2 t` is $\mathcal{N}(0, 2 t I_d)$. -/
theorem isotropicStableLaw_two {d : ℕ} {t : ℝ} (ht : 0 < t) :
    isotropicStableLaw d 2 t =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isotropicStableLaw_of_pos zero_lt_two le_rfl ht]
  simp only [isotropicStableDensity_two]
  exact withDensity_gaussianWholeSpaceKernel_eq_multivariateGaussian ht

private lemma integrableOn_gaussian_mul_stableSubDensity_zero {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun s : ℝ ↦ gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s)
      (Ioi 0) volume := by
  have hm_g : Measurable (fun s : ℝ ↦ gaussianWholeSpaceKernel (2 * s) 0 y) := by
    refine Measurable.ite (measurableSet_Ioi.preimage (measurable_const.mul measurable_id)) ?_
      measurable_const
    simp_rw [TauCeti.heatKernel_apply]
    fun_prop
  have hm : Measurable (fun s : ℝ ↦
      gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s) :=
    hm_g.mul (measurable_stableSubDensity α t)
  have hbd : ∀ s > 0, gaussianWholeSpaceKernel (2 * s) 0 y ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := fun s hs ↦ by
    calc gaussianWholeSpaceKernel (2 * s) 0 y
        ≤ gaussianWholeSpaceKernel (2 * s) 0 0 := gaussianWholeSpaceKernel_le_onDiag (2 * s) 0 y
      _ = (4 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
            rw [gaussianWholeSpaceKernel_of_pos (by positivity), TauCeti.heatKernel_apply,
              sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
              mul_one, finrank_euclideanSpace_fin]
            congr 1; ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) :=
            Real.mul_rpow (by positivity) hs.le
  by_cases hd0 : d = 0
  · subst hd0
    refine ((integrableOn_stableSubDensity α t).const_mul 1).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) 0 y)
      (stableSubDensity_nonneg α t s)
    rw [Real.norm_of_nonneg hnn]
    have hle := hbd s hs
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at hle
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle (stableSubDensity_nonneg α t s)
  · have hdpos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      linarith
    refine ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 ht hdpos).const_mul
      ((4 * Real.pi) ^ (-(d : ℝ) / 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) 0 y)
      (stableSubDensity_nonneg α t s)
    rw [Real.norm_of_nonneg hnn, ← mul_assoc, ← neg_div]
    exact mul_le_mul_of_nonneg_right (hbd s hs) (stableSubDensity_nonneg α t s)

/-- Subordination representation of `isotropicStableLaw d α t` for $0 < \alpha < 2$ and $t > 0$:
it equals `(stableSubMeasure α t).bind (fun s ↦ multivariateGaussian 0 ((2 * s) • 1))`. -/
theorem isotropicStableLaw_eq_bind_subordinator {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    isotropicStableLaw d α t =
      (stableSubMeasure α t).bind
        (fun s ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hsub_meas : Measurable (fun s : ℝ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
  have hm_g : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) := by
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    simp_rw [TauCeti.heatKernel_apply]
    fun_prop
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun s ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)), hsub_meas⟩
  ext A hA
  have hk_meas : Measurable (fun s : ℝ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) A) := κ.measurable_coe hA
  rw [isotropicStableLaw_of_pos hα0 hα2.le ht,
    withDensity_apply _ hA, Measure.bind_apply hA hsub_meas.aemeasurable,
    stableSubMeasure_eq_withDensity hα0 hα2 ht,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_stableSubDensity α t).ennreal_ofReal
      hk_meas]
  have hstep_y : ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (isotropicStableDensity d α t y) =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s) := by
    intro y
    rw [isotropicStableDensity_of_lt_two hα2, isotropicStableKernel_of_lt_two hα2 ht,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_gaussian_mul_stableSubDensity_zero hα0 hα2 ht y)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α t s))]
  have hm_pair : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * p.2) 0 p.1 *
        stableSubDensity α t p.2)) :=
    ((hm_g.comp ((measurable_const.mul measurable_snd).prodMk
      (measurable_const.prodMk measurable_fst))).mul
      ((measurable_stableSubDensity α t).comp measurable_snd)).ennreal_ofReal
  simp_rw [hstep_y]
  rw [lintegral_lintegral_swap hm_pair.aemeasurable]
  have hrhs_Ioi : (∫⁻ s : ℝ, ENNReal.ofReal (stableSubDensity α t s) *
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) A) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (stableSubDensity α t s) *
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) A := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 < s
    · simp [hs]
    · simp [hs, stableSubDensity_of_nonpos_right hα0 hα2 t (not_lt.mp hs)]
  simp only [Pi.mul_apply]
  rw [hrhs_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : 0 < s := hs
  have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) 0 y)) :=
    (hm_g.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hmul : ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s) =
        ENNReal.ofReal (stableSubDensity α t s) *
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) 0 y) := fun y ↦ by
    rw [mul_comm, ENNReal.ofReal_mul (stableSubDensity_nonneg α t s)]
  simp_rw [hmul]
  rw [lintegral_const_mul _ hm_y, ← withDensity_apply _ hA,
    withDensity_gaussianWholeSpaceKernel_eq_multivariateGaussian hs']

/-- Step noise distribution $\mathrm{Law}(\sigma \xi_1)$ on `EuclideanSpace ℝ (Fin d)` when
$\xi_1$ has the normalized isotropic $\alpha$-stable law `isotropicStableLaw d α 1`. -/
def scaledNoiseLaw (d : ℕ) (α σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (isotropicStableLaw d α 1).map (fun ξ ↦ σ • ξ)

/-- Definitional unfolding for `scaledNoiseLaw`. -/
theorem scaledNoiseLaw_def (d : ℕ) (α σ : ℝ) :
    scaledNoiseLaw d α σ = (isotropicStableLaw d α 1).map (fun ξ ↦ σ • ξ) := by rfl

/-- `scaledNoiseLaw d α σ` is always a probability measure. -/
instance instIsProbabilityMeasureScaledNoiseLaw (d : ℕ) (α σ : ℝ) :
    IsProbabilityMeasure (scaledNoiseLaw d α σ) := by
  rw [scaledNoiseLaw_def]
  infer_instance

/-- Expectation of a function against `scaledNoiseLaw d α σ` shifts the scaling into the
integrand. -/
theorem integral_scaledNoiseLaw (d : ℕ) (α σ : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : AEStronglyMeasurable f (scaledNoiseLaw d α σ)) :
    ∫ ξ, f ξ ∂(scaledNoiseLaw d α σ) = ∫ ξ, f (σ • ξ) ∂(isotropicStableLaw d α 1) := by
  rw [scaledNoiseLaw_def]
  exact integral_map (by fun_prop) hf

/-- Integrability equivalence against `scaledNoiseLaw d α σ`. -/
theorem integrable_scaledNoiseLaw_iff (d : ℕ) (α σ : ℝ)
    {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : AEStronglyMeasurable f (scaledNoiseLaw d α σ)) :
    Integrable f (scaledNoiseLaw d α σ) ↔
      Integrable (fun ξ ↦ f (σ • ξ)) (isotropicStableLaw d α 1) := by
  rw [scaledNoiseLaw_def]
  exact integrable_map_measure hf (by fun_prop)

/-- At $\alpha = 2$, the scaled noise law $\sigma \xi_1$ equals $\mathcal{N}(0, 2 \sigma^2 I_d)$. -/
theorem scaledNoiseLaw_two (d : ℕ) (σ : ℝ) :
    scaledNoiseLaw d 2 σ =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have h1 : ((2 * 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (by positivity)
  have h2 : ((2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (by positivity)
  rw [scaledNoiseLaw_def, isotropicStableLaw_two one_pos, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have hinner : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (((⟪σ • ξ, u⟫ : ℝ) : ℂ) * Complex.I)) =
      fun ξ ↦ Complex.exp (((⟪ξ, σ • u⟫ : ℝ) : ℂ) * Complex.I) := by
    ext ξ
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hinner, ← charFun_apply, charFun_multivariateGaussian h1 (σ • u),
    charFun_multivariateGaussian h2 u]
  have hq : (σ • u).ofLp ⬝ᵥ ((2 * 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (σ • u).ofLp =
      u.ofLp ⬝ᵥ ((2 * σ ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec u.ofLp := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq]

end StableNoise

end Papers.arxiv_2403_02051

end

