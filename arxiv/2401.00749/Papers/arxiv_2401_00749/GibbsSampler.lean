module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v3), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2401_00749.Basic
public import Papers.arxiv_2401_00749.InverseGaussianMixture

import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Data-Augmented GIG Gibbs Sampler Kernels, Algorithm 1, and Stationarity

Formalization of the data-augmented composition Gibbs sampler kernels on `(0, ∞)` and
`(0, ∞) × (0, ∞)`, Algorithm 1 (`alg:gibbs`), and stationary invariance for `p < -1 / 2` and
`-1 / 2 < p` from Peña and Jauch (`arXiv:2401.00749v3`), Section 2 (`prop:geo`), Appendix A.1,
and Appendix A.2 (`alg:gibbs`), under standard Lean axioms.

## Main declarations

* `measurableEmbedding_Ioi`, `integrable_comap_Ioi`, `integral_comap_Ioi`: canonical
  measurable embedding of `(0, ∞)` into `ℝ` and Bochner integral transfer along `Measure.comap`.
* `gigIoiMeasure`, `mixtNegIoiMeasure`, `mixtPosIoiMeasure`: probability restrictions of the
  GIG and auxiliary mixing measures onto `(0, ∞)`.
* `tvDist_map_le_of_prob`, `tvDist_map_coe_le`: total-variation contraction under measurable
  pushforwards and `(0, ∞) → ℝ` coercion.
* `gibbsNegXCondY`, `gibbsNegYCondX`, `gibbsNegYKernel`, `gibbsNegXKernel`, `gibbsNegLiftKernel`,
  `gibbsNegJointKernel`: conditional, lifting, and full-cycle Gibbs kernels on `(0, ∞)` and
  `(0, ∞) × (0, ∞)` for `p < -1 / 2`.
* `gibbsPosXCondY`, `gibbsPosYCondX`, `gibbsPosYKernel`, `gibbsPosXKernel`, `gibbsPosLiftKernel`,
  `gibbsPosJointKernel`: conditional, lifting, and full-cycle Gibbs kernels on `(0, ∞)` and
  `(0, ∞) × (0, ∞)` for `-1 / 2 < p`.
* `algGibbsInitY`, `algGibbsLaw`, `algGibbs_neg_one_half_erratum`: repaired Algorithm 1
  initialization, `n`-step `X`-marginal law for all `p : ℝ`, and `p = -1 / 2` erratum witness.
* `gibbsNegYKernel_invariant`, `gibbsNegXKernel_invariant`, `gibbsNegJointKernel_invariant`,
  `gibbsPosYKernel_invariant`, `gibbsPosXKernel_invariant`, `gibbsPosJointKernel_invariant`:
  stationarity of the mixing, GIG, and joint laws.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v3`):
  - Section 2 (`prop:geo`, lines 138--141) and Appendix A.1 (lines 412--435).
  - Appendix A.2 (`alg:gibbs`, lines 598--622).

## Formalization notes

* In Appendix A.2 (`alg:gibbs`, line 611), the `p = -1 / 2` branch writes
  `InvGauss(√(b / a), a)` instead of `InvGauss(√(b / a), b)` (`algGibbs_neg_one_half_erratum`).
  `algGibbsLaw` uses the repaired shape `b`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00749

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-- Canonical measurable embedding of `(0, ∞)` into `ℝ`. -/
theorem measurableEmbedding_Ioi :
    MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

/-! ### Positive half-line measures and total-variation contraction -/

/-- The `GIG(p, a, b)` measure restricted to `(0, ∞)`. -/
@[expose] def gigIoiMeasure (p a b : ℝ) : Measure (Ioi (0 : ℝ)) :=
  (gigMeasure p a b).comap Subtype.val

/-- Unfolds `gigIoiMeasure`. -/
theorem gigIoiMeasure_def (p a b : ℝ) :
    gigIoiMeasure p a b = (gigMeasure p a b).comap Subtype.val := rfl

/-- The auxiliary mixing measure for `p < -1 / 2` restricted to `(0, ∞)`. -/
@[expose] def mixtNegIoiMeasure (p a b : ℝ) : Measure (Ioi (0 : ℝ)) :=
  (mixtNegMeasure p a b).comap Subtype.val

/-- Unfolds `mixtNegIoiMeasure`. -/
theorem mixtNegIoiMeasure_def (p a b : ℝ) :
    mixtNegIoiMeasure p a b = (mixtNegMeasure p a b).comap Subtype.val := rfl

/-- The auxiliary mixing measure for `-1 / 2 < p` restricted to `(0, ∞)`. -/
@[expose] def mixtPosIoiMeasure (p a b : ℝ) : Measure (Ioi (0 : ℝ)) :=
  (mixtPosMeasure p a b).comap Subtype.val

/-- Unfolds `mixtPosIoiMeasure`. -/
theorem mixtPosIoiMeasure_def (p a b : ℝ) :
    mixtPosIoiMeasure p a b = (mixtPosMeasure p a b).comap Subtype.val := rfl

/-- Samples from `mixtNegMeasure p a b` are almost surely strictly positive. -/
theorem ae_pos_mixtNegMeasure (p a b : ℝ) : ∀ᵐ y ∂mixtNegMeasure p a b, 0 < y := by
  rw [ae_iff, mixtNegMeasure_eq_withDensity, withDensity_apply _ (by measurability)]
  have hs : {y : ℝ | ¬0 < y} = Iic 0 := by ext y; simp
  rw [hs, setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
    rw [mixtNegPDF_eq_ofReal, mixtNegPDFReal_of_nonpos p a b hy, ENNReal.ofReal_zero],
    lintegral_zero]

/-- Samples from `mixtPosMeasure p a b` are almost surely strictly positive. -/
theorem ae_pos_mixtPosMeasure (p a b : ℝ) : ∀ᵐ y ∂mixtPosMeasure p a b, 0 < y := by
  rw [ae_iff, mixtPosMeasure_eq_withDensity, withDensity_apply _ (by measurability)]
  have hs : {y : ℝ | ¬0 < y} = Iic 0 := by ext y; simp
  rw [hs, setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
    rw [mixtPosPDF_eq_ofReal, mixtPosPDFReal_of_nonpos p a b hy, ENNReal.ofReal_zero],
    lintegral_zero]

/-- `gigIoiMeasure p a b` is a probability measure for `0 < a` and `0 < b`. -/
theorem isProbabilityMeasure_gigIoiMeasure (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gigIoiMeasure p a b) := by
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have hae : ∀ᵐ x ∂gigMeasure p a b, x ∈ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
    simpa only [Subtype.range_coe, mem_Ioi] using ae_pos_gigMeasure p a b
  exact measurableEmbedding_Ioi.isProbabilityMeasure_comap hae

/-- `mixtNegIoiMeasure p a b` is a probability measure for `0 < a`, `0 < b`, `p < -1 / 2`. -/
theorem isProbabilityMeasure_mixtNegIoiMeasure {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p < -1 / 2) : IsProbabilityMeasure (mixtNegIoiMeasure p a b) := by
  have _ := isProbabilityMeasure_mixtNegMeasure ha hb hp
  have hae : ∀ᵐ y ∂mixtNegMeasure p a b, y ∈ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
    simpa only [Subtype.range_coe, mem_Ioi] using ae_pos_mixtNegMeasure p a b
  exact measurableEmbedding_Ioi.isProbabilityMeasure_comap hae

/-- `mixtPosIoiMeasure p a b` is a probability measure for `0 < a`, `0 < b`, `-1 / 2 < p`. -/
theorem isProbabilityMeasure_mixtPosIoiMeasure {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : -1 / 2 < p) : IsProbabilityMeasure (mixtPosIoiMeasure p a b) := by
  have _ := isProbabilityMeasure_mixtPosMeasure ha hb hp
  have hae : ∀ᵐ y ∂mixtPosMeasure p a b, y ∈ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
    simpa only [Subtype.range_coe, mem_Ioi] using ae_pos_mixtPosMeasure p a b
  exact measurableEmbedding_Ioi.isProbabilityMeasure_comap hae

/-- Pushing `gigIoiMeasure p a b` to `ℝ` recovers `gigMeasure p a b`. -/
@[simp]
theorem map_val_gigIoiMeasure (p a b : ℝ) :
    (gigIoiMeasure p a b).map Subtype.val = gigMeasure p a b := by
  rw [gigIoiMeasure_def, measurableEmbedding_Ioi.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_pos_gigMeasure p a b)

/-- Pushing `mixtNegIoiMeasure p a b` to `ℝ` recovers `mixtNegMeasure p a b`. -/
@[simp]
theorem map_val_mixtNegIoiMeasure (p a b : ℝ) :
    (mixtNegIoiMeasure p a b).map Subtype.val = mixtNegMeasure p a b := by
  rw [mixtNegIoiMeasure_def, measurableEmbedding_Ioi.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_pos_mixtNegMeasure p a b)

/-- Pushing `mixtPosIoiMeasure p a b` to `ℝ` recovers `mixtPosMeasure p a b`. -/
@[simp]
theorem map_val_mixtPosIoiMeasure (p a b : ℝ) :
    (mixtPosIoiMeasure p a b).map Subtype.val = mixtPosMeasure p a b := by
  rw [mixtPosIoiMeasure_def, measurableEmbedding_Ioi.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_pos_mixtPosMeasure p a b)

/-- Measurable pushforward of probability measures contracts total variation distance. -/
theorem tvDist_map_le_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have h1 : (μ.map f) univ = (ν.map f) univ := by simp [Measure.map_apply hf .univ]
  have h2 : tvDist (μ.map f) (ν.map f) / 2 ≤ tvDist μ ν / 2 := by
    rw [tvDist_div_two_le_iff h1 (div_nonneg tvDist_nonneg zero_le_two)]
    intro A hA
    rw [Measure.real, Measure.real, Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact abs_measureReal_sub_le_tvDist_div_two (by simp) (hf hA)
  linarith

/-- Total variation distance is contracted by pushing measures from `(0, ∞)` to `ℝ`. -/
theorem tvDist_map_coe_le (μ ν : Measure (Ioi (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map Subtype.val) (ν.map Subtype.val) ≤ tvDist μ ν :=
  tvDist_map_le_of_prob measurable_subtype_coe μ ν

/-! ### Gibbs kernels on `(0, ∞)` and `(0, ∞) × (0, ∞)` and Algorithm 1 -/

/-- Conditional kernel `Y ⇝ X` on `(0, ∞)` for `p < -1 / 2`. -/
def gibbsNegXCondY (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  ((mixtNegCondXKernel p a b).comap Subtype.val measurable_subtype_coe).comapRight
    measurableEmbedding_Ioi

@[simp]
theorem gibbsNegXCondY_apply (p a b : ℝ) (y : Ioi (0 : ℝ)) :
    gibbsNegXCondY p a b y =
      (inverseGaussianMeasure (Real.sqrt (b / (a + 2 * (y : ℝ)))) b).comap Subtype.val := by
  rw [gibbsNegXCondY, Kernel.comapRight_apply, Kernel.comap_apply, mixtNegCondXKernel_apply]

/-- Conditional kernel `X ⇝ Y` on `(0, ∞)` for `p < -1 / 2`. -/
def gibbsNegYCondX (p : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  ((mixtNegCondYKernel p).comap Subtype.val measurable_subtype_coe).comapRight
    measurableEmbedding_Ioi

@[simp]
theorem gibbsNegYCondX_apply (p : ℝ) (x : Ioi (0 : ℝ)) :
    gibbsNegYCondX p x = (gammaMeasure (-(p + 1 / 2)) (x : ℝ)).comap Subtype.val := by
  rw [gibbsNegYCondX, Kernel.comapRight_apply, Kernel.comap_apply, mixtNegCondYKernel_apply]

/-- Full-cycle `Y`-marginal Gibbs kernel `y ↦ X ~ IG ↦ Y' ~ Gamma` for `p < -1 / 2`. -/
@[expose] def gibbsNegYKernel (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  gibbsNegYCondX p ∘ₖ gibbsNegXCondY p a b

/-- Unfolds `gibbsNegYKernel`. -/
theorem gibbsNegYKernel_def (p a b : ℝ) :
    gibbsNegYKernel p a b = gibbsNegYCondX p ∘ₖ gibbsNegXCondY p a b := rfl

/-- Full-cycle `X`-marginal Gibbs kernel `x ↦ Y ~ Gamma ↦ X' ~ IG` for `p < -1 / 2`. -/
@[expose] def gibbsNegXKernel (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  gibbsNegXCondY p a b ∘ₖ gibbsNegYCondX p

/-- Unfolds `gibbsNegXKernel`. -/
theorem gibbsNegXKernel_def (p a b : ℝ) :
    gibbsNegXKernel p a b = gibbsNegXCondY p a b ∘ₖ gibbsNegYCondX p := rfl

/-- One-step lifting kernel `Y ⇝ (X', Y')` for `p < -1 / 2`. -/
@[expose] def gibbsNegLiftKernel (p a b : ℝ) :
    Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
  gibbsNegXCondY p a b ⊗ₖ ((gibbsNegYCondX p).comap Prod.snd measurable_snd)

/-- Unfolds `gibbsNegLiftKernel`. -/
theorem gibbsNegLiftKernel_def (p a b : ℝ) :
    gibbsNegLiftKernel p a b =
      gibbsNegXCondY p a b ⊗ₖ ((gibbsNegYCondX p).comap Prod.snd measurable_snd) := rfl

/-- Joint composition Gibbs kernel `(x, y) ↦ (X', Y')` for `p < -1 / 2`. -/
@[expose] def gibbsNegJointKernel (p a b : ℝ) :
    Kernel (Ioi (0 : ℝ) × Ioi (0 : ℝ)) (Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
  (gibbsNegLiftKernel p a b).comap Prod.snd measurable_snd

/-- Unfolds `gibbsNegJointKernel`. -/
theorem gibbsNegJointKernel_def (p a b : ℝ) :
    gibbsNegJointKernel p a b =
      (gibbsNegLiftKernel p a b).comap Prod.snd measurable_snd := rfl

/-- Conditional kernel `Y ⇝ X` on `(0, ∞)` for `-1 / 2 < p`. -/
def gibbsPosXCondY (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  ((mixtPosCondXKernel p a b).comap Subtype.val measurable_subtype_coe).comapRight
    measurableEmbedding_Ioi

@[simp]
theorem gibbsPosXCondY_apply (p a b : ℝ) (y : Ioi (0 : ℝ)) :
    gibbsPosXCondY p a b y =
      (inverseGaussianMeasure (Real.sqrt ((b + 2 * (y : ℝ)) / a))
        (b + 2 * (y : ℝ))).comap Subtype.val := by
  rw [gibbsPosXCondY, Kernel.comapRight_apply, Kernel.comap_apply, mixtPosCondXKernel_apply]

/-- Conditional kernel `X ⇝ Y` on `(0, ∞)` for `-1 / 2 < p`. -/
def gibbsPosYCondX (p : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  ((mixtPosCondYKernel p).comap Subtype.val measurable_subtype_coe).comapRight
    measurableEmbedding_Ioi

@[simp]
theorem gibbsPosYCondX_apply (p : ℝ) (x : Ioi (0 : ℝ)) :
    gibbsPosYCondX p x = (gammaMeasure (p + 1 / 2) (x : ℝ)⁻¹).comap Subtype.val := by
  rw [gibbsPosYCondX, Kernel.comapRight_apply, Kernel.comap_apply, mixtPosCondYKernel_apply]

/-- Full-cycle `Y`-marginal Gibbs kernel `y ↦ X ~ IG ↦ Y' ~ Gamma` for `-1 / 2 < p`. -/
@[expose] def gibbsPosYKernel (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  gibbsPosYCondX p ∘ₖ gibbsPosXCondY p a b

/-- Unfolds `gibbsPosYKernel`. -/
theorem gibbsPosYKernel_def (p a b : ℝ) :
    gibbsPosYKernel p a b = gibbsPosYCondX p ∘ₖ gibbsPosXCondY p a b := rfl

/-- Full-cycle `X`-marginal Gibbs kernel `x ↦ Y ~ Gamma ↦ X' ~ IG` for `-1 / 2 < p`. -/
@[expose] def gibbsPosXKernel (p a b : ℝ) : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) :=
  gibbsPosXCondY p a b ∘ₖ gibbsPosYCondX p

/-- Unfolds `gibbsPosXKernel`. -/
theorem gibbsPosXKernel_def (p a b : ℝ) :
    gibbsPosXKernel p a b = gibbsPosXCondY p a b ∘ₖ gibbsPosYCondX p := rfl

/-- One-step lifting kernel `Y ⇝ (X', Y')` for `-1 / 2 < p`. -/
@[expose] def gibbsPosLiftKernel (p a b : ℝ) :
    Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
  gibbsPosXCondY p a b ⊗ₖ ((gibbsPosYCondX p).comap Prod.snd measurable_snd)

/-- Unfolds `gibbsPosLiftKernel`. -/
theorem gibbsPosLiftKernel_def (p a b : ℝ) :
    gibbsPosLiftKernel p a b =
      gibbsPosXCondY p a b ⊗ₖ ((gibbsPosYCondX p).comap Prod.snd measurable_snd) := rfl

/-- Joint composition Gibbs kernel `(x, y) ↦ (X', Y')` for `-1 / 2 < p`. -/
@[expose] def gibbsPosJointKernel (p a b : ℝ) :
    Kernel (Ioi (0 : ℝ) × Ioi (0 : ℝ)) (Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
  (gibbsPosLiftKernel p a b).comap Prod.snd measurable_snd

/-- Unfolds `gibbsPosJointKernel`. -/
theorem gibbsPosJointKernel_def (p a b : ℝ) :
    gibbsPosJointKernel p a b =
      (gibbsPosLiftKernel p a b).comap Prod.snd measurable_snd := rfl

private lemma isMarkovKernel_comapRight_Ioi (κ : Kernel (Ioi (0 : ℝ)) ℝ) [IsMarkovKernel κ]
    (hpos : ∀ x, ∀ᵐ z ∂(κ x), 0 < z) :
    IsMarkovKernel (κ.comapRight measurableEmbedding_Ioi) :=
  Kernel.IsMarkovKernel.comapRight κ measurableEmbedding_Ioi fun x ↦ by
    have hae : ∀ᵐ z ∂(κ x), z ∈ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
      simpa only [Subtype.range_coe, mem_Ioi] using hpos x
    rw [← prob_compl_eq_zero_iff (by simpa only [Subtype.range_coe] using measurableSet_Ioi)]
    exact ae_iff.mp hae

/-- `gibbsNegXCondY p a b` is a Markov kernel on `(0, ∞)` for `0 < a` and `0 < b`. -/
theorem isMarkovKernel_gibbsNegXCondY {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel (gibbsNegXCondY p a b) := by
  have _ := isMarkovKernel_mixtNegCondXKernel_Ioi (p := p) ha hb
  exact isMarkovKernel_comapRight_Ioi _ fun y ↦ by
    rw [Kernel.comap_apply, mixtNegCondXKernel_apply]; exact ae_pos_inverseGaussianMeasure _ _

/-- `gibbsNegYCondX p` is a Markov kernel on `(0, ∞)` for `p < -1 / 2`. -/
theorem isMarkovKernel_gibbsNegYCondX {p : ℝ} (hp : p < -1 / 2) :
    IsMarkovKernel (gibbsNegYCondX p) := by
  have _ := isMarkovKernel_mixtNegCondYKernel_Ioi hp
  exact isMarkovKernel_comapRight_Ioi _ fun x ↦ by
    rw [Kernel.comap_apply, mixtNegCondYKernel_apply]; exact ae_pos_gammaMeasure _ _

/-- `gibbsNegYKernel p a b` is a Markov kernel on `(0, ∞)` for `0 < a`, `0 < b`, `p < -1 / 2`. -/
theorem isMarkovKernel_gibbsNegYKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    IsMarkovKernel (gibbsNegYKernel p a b) := by
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  rw [gibbsNegYKernel_def]; infer_instance

/-- `gibbsNegXKernel p a b` is a Markov kernel on `(0, ∞)` for `0 < a`, `0 < b`, `p < -1 / 2`. -/
theorem isMarkovKernel_gibbsNegXKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    IsMarkovKernel (gibbsNegXKernel p a b) := by
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  rw [gibbsNegXKernel_def]; infer_instance

private lemma isMarkovKernel_gibbsNegLiftKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p < -1 / 2) : IsMarkovKernel (gibbsNegLiftKernel p a b) := by
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  rw [gibbsNegLiftKernel]; infer_instance

/-- `gibbsNegJointKernel p a b` is a Markov kernel for `0 < a`, `0 < b`, `p < -1 / 2`. -/
theorem isMarkovKernel_gibbsNegJointKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p < -1 / 2) : IsMarkovKernel (gibbsNegJointKernel p a b) := by
  have _ := isMarkovKernel_gibbsNegLiftKernel (p := p) ha hb hp
  rw [gibbsNegJointKernel]; infer_instance

/-- `gibbsPosXCondY p a b` is a Markov kernel on `(0, ∞)` for `0 < a` and `0 < b`. -/
theorem isMarkovKernel_gibbsPosXCondY {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel (gibbsPosXCondY p a b) := by
  have _ := isMarkovKernel_mixtPosCondXKernel_Ioi (p := p) ha hb
  exact isMarkovKernel_comapRight_Ioi _ fun y ↦ by
    rw [Kernel.comap_apply, mixtPosCondXKernel_apply]; exact ae_pos_inverseGaussianMeasure _ _

/-- `gibbsPosYCondX p` is a Markov kernel on `(0, ∞)` for `-1 / 2 < p`. -/
theorem isMarkovKernel_gibbsPosYCondX {p : ℝ} (hp : -1 / 2 < p) :
    IsMarkovKernel (gibbsPosYCondX p) := by
  have _ := isMarkovKernel_mixtPosCondYKernel_Ioi hp
  exact isMarkovKernel_comapRight_Ioi _ fun x ↦ by
    rw [Kernel.comap_apply, mixtPosCondYKernel_apply]; exact ae_pos_gammaMeasure _ _

/-- `gibbsPosYKernel p a b` is a Markov kernel on `(0, ∞)` for `0 < a`, `0 < b`, `-1 / 2 < p`. -/
theorem isMarkovKernel_gibbsPosYKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    IsMarkovKernel (gibbsPosYKernel p a b) := by
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  rw [gibbsPosYKernel_def]; infer_instance

/-- `gibbsPosXKernel p a b` is a Markov kernel on `(0, ∞)` for `0 < a`, `0 < b`, `-1 / 2 < p`. -/
theorem isMarkovKernel_gibbsPosXKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    IsMarkovKernel (gibbsPosXKernel p a b) := by
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  rw [gibbsPosXKernel_def]; infer_instance

private lemma isMarkovKernel_gibbsPosLiftKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : -1 / 2 < p) : IsMarkovKernel (gibbsPosLiftKernel p a b) := by
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  rw [gibbsPosLiftKernel]; infer_instance

/-- `gibbsPosJointKernel p a b` is a Markov kernel for `0 < a`, `0 < b`, `-1 / 2 < p`. -/
theorem isMarkovKernel_gibbsPosJointKernel {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : -1 / 2 < p) : IsMarkovKernel (gibbsPosJointKernel p a b) := by
  have _ := isMarkovKernel_gibbsPosLiftKernel (p := p) ha hb hp
  rw [gibbsPosJointKernel]; infer_instance

/-- Algorithm 1 initial value `y₀ = |p + 1 / 2| * √(b / a)` for `p ≠ -1 / 2`. -/
@[expose] def algGibbsInitY (p a b : ℝ) : ℝ := |p + 1 / 2| * Real.sqrt (b / a)

/-- Unfolds `algGibbsInitY`. -/
theorem algGibbsInitY_def (p a b : ℝ) :
    algGibbsInitY p a b = |p + 1 / 2| * Real.sqrt (b / a) := rfl

/-- Strict positivity of `algGibbsInitY p a b` for `0 < a`, `0 < b`, and `p ≠ -1 / 2`. -/
theorem algGibbsInitY_pos {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p ≠ -1 / 2) :
    0 < algGibbsInitY p a b := by
  have hne : p + 1 / 2 ≠ 0 := by intro h; apply hp; linarith
  exact mul_pos (abs_pos.mpr hne) (Real.sqrt_pos.mpr (div_pos hb ha))

/-- The `n`-th draw law of repaired Algorithm 1 (`alg:gibbs`, with shape `b` in the
`p = -1 / 2` branch). Note `n = 0` gives the initial first draw `X₁` (`(n + 1)`-th draw after `n`
full `Y`-cycles). -/
def algGibbsLaw (p a b : ℝ) (n : ℕ) : Measure ℝ :=
  if hlt : p < -1 / 2 then
    if h0 : 0 < a ∧ 0 < b then
      let y₀ : Ioi (0 : ℝ) := ⟨algGibbsInitY p a b, algGibbsInitY_pos h0.1 h0.2 hlt.ne⟩
      ((gibbsNegXCondY p a b ∘ₘ ((gibbsNegYKernel p a b ^ n) y₀))).map Subtype.val
    else 0
  else if hgt : -1 / 2 < p then
    if h0 : 0 < a ∧ 0 < b then
      let y₀ : Ioi (0 : ℝ) := ⟨algGibbsInitY p a b, algGibbsInitY_pos h0.1 h0.2 hgt.ne'⟩
      ((gibbsPosXCondY p a b ∘ₘ ((gibbsPosYKernel p a b ^ n) y₀))).map Subtype.val
    else 0
  else
    inverseGaussianMeasure (Real.sqrt (b / a)) b

/-- Equation lemma for `algGibbsLaw` when `p < -1 / 2`, `0 < a`, and `0 < b`. -/
theorem algGibbsLaw_of_lt {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) (n : ℕ) :
    algGibbsLaw p a b n =
      ((gibbsNegXCondY p a b ∘ₘ ((gibbsNegYKernel p a b ^ n)
        ⟨algGibbsInitY p a b, algGibbsInitY_pos ha hb hp.ne⟩))).map Subtype.val := by
  simp [algGibbsLaw, hp, ha, hb]

/-- Equation lemma for `algGibbsLaw` at `p = -1 / 2`. -/
theorem algGibbsLaw_neg_one_half (a b : ℝ) (n : ℕ) :
    algGibbsLaw (-1 / 2) a b n = inverseGaussianMeasure (Real.sqrt (b / a)) b := by
  simp [algGibbsLaw]

/-- Equation lemma for `algGibbsLaw` when `-1 / 2 < p`, `0 < a`, and `0 < b`. -/
theorem algGibbsLaw_of_gt {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) (n : ℕ) :
    algGibbsLaw p a b n =
      ((gibbsPosXCondY p a b ∘ₘ ((gibbsPosYKernel p a b ^ n)
        ⟨algGibbsInitY p a b, algGibbsInitY_pos ha hb hp.ne'⟩))).map Subtype.val := by
  have hnot : ¬ p < -1 / 2 := not_lt.mpr hp.le
  simp [algGibbsLaw, hnot, hp, ha, hb]

/-- Erratum witness for Algorithm 1 (`alg:gibbs`, line 611): using shape `a` instead of `b` at
`p = -1 / 2` gives the wrong distribution whenever `a ≠ b` (witnessed at `a = 1`, `b = 2`). -/
theorem algGibbs_neg_one_half_erratum :
    inverseGaussianMeasure (Real.sqrt (2 / 1)) 1 ≠ gigMeasure (-1 / 2) 1 2 := by
  intro heq
  have h1 : variance id (inverseGaussianMeasure (Real.sqrt (2 / 1)) 1) =
      (Real.sqrt (2 / 1)) ^ 3 / 1 :=
    variance_id_inverseGaussianMeasure (Real.sqrt_pos.mpr (by norm_num)) one_pos
  have h2 : variance id (gigMeasure (-1 / 2) 1 2) = (Real.sqrt (2 / 1)) ^ 3 / 2 := by
    rw [gigMeasure_neg_one_half one_pos two_pos]
    exact variance_id_inverseGaussianMeasure (Real.sqrt_pos.mpr (by norm_num)) two_pos
  rw [heq, h2] at h1
  have hsq : 0 < (Real.sqrt (2 / 1)) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by norm_num)) 3
  linarith

/-! ### Invariance theorems and positive half-line integral helpers -/

private lemma fst_compProd_of_ae_prob {μ : Measure ℝ} {κ : Kernel ℝ ℝ}
    [IsProbabilityMeasure μ] [IsSFiniteKernel κ]
    (hκ : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) : (μ ⊗ₘ κ).fst = μ := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.compProd_apply (measurable_fst hs)]
  have hae : (fun x ↦ κ x (Prod.mk x ⁻¹' (Prod.fst ⁻¹' s))) =ᵐ[μ] s.indicator 1 := by
    filter_upwards [hκ] with x hx
    by_cases hxs : x ∈ s
    · have hp : (Prod.mk x ⁻¹' (Prod.fst ⁻¹' s) : Set ℝ) = univ := by ext; simp [hxs]
      rw [hp, hx.measure_univ, indicator_of_mem hxs, Pi.one_apply]
    · have hp : (Prod.mk x ⁻¹' (Prod.fst ⁻¹' s) : Set ℝ) = ∅ := by ext; simp [hxs]
      rw [hp, measure_empty, indicator_of_notMem hxs]
  rw [lintegral_congr_ae hae, lintegral_indicator_one hs]

private lemma map_val_cond_eq_comap {κ : Kernel ℝ ℝ} (hpos : ∀ x ∈ Ioi (0 : ℝ), ∀ᵐ z ∂(κ x), 0 < z)
    (x : Ioi (0 : ℝ)) :
    (((κ.comap Subtype.val measurable_subtype_coe).comapRight measurableEmbedding_Ioi) x).map
      Subtype.val = κ (x : ℝ) := by
  rw [Kernel.comapRight_apply, Kernel.comap_apply, measurableEmbedding_Ioi.map_comap,
    Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (hpos x x.2)

private lemma comp_Ioi_eq_of_ambient {μ ν : Measure ℝ} {κ : Kernel ℝ ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ z ∂ν, 0 < z)
    (hκ : ∀ x ∈ Ioi (0 : ℝ), ∀ᵐ z ∂(κ x), 0 < z)
    (hcomp : κ ∘ₘ μ = ν) :
    (((κ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe).comapRight
      measurableEmbedding_Ioi) ∘ₘ (μ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) =
      ν.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
  refine measurableEmbedding_Ioi.map_injective ?_
  rw [Measure.map_comp _ _ measurable_subtype_coe, measurableEmbedding_Ioi.map_comap,
    Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hν]
  have hmap_k : (((κ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe).comapRight
      measurableEmbedding_Ioi).map Subtype.val) =
      κ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe := by
    ext1 x; rw [Kernel.map_apply _ measurable_subtype_coe]
    exact map_val_cond_eq_comap hκ x
  rw [hmap_k, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, measurableEmbedding_Ioi.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hμ, hcomp]

/-- `gibbsNegXCondY` pushes `mixtNegIoiMeasure` to `gigIoiMeasure`. -/
theorem gibbsNegXCondY_comp_mixtNegIoi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    gibbsNegXCondY p a b ∘ₘ mixtNegIoiMeasure p a b = gigIoiMeasure p a b := by
  have _ := isProbabilityMeasure_mixtNegMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have hswap := congrArg Measure.fst (mixtNeg_compProd_swap_eq ha hb hp)
  rw [Measure.fst_map_swap, Measure.snd_compProd, fst_compProd_of_ae_prob] at hswap
  · exact comp_Ioi_eq_of_ambient (ae_pos_mixtNegMeasure p a b) (ae_pos_gigMeasure p a b)
      (fun x _ ↦ by rw [mixtNegCondXKernel_apply]; exact ae_pos_inverseGaussianMeasure _ _) hswap
  · filter_upwards [ae_pos_gigMeasure p a b] with x hx
    rw [mixtNegCondYKernel_apply]
    exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) hx

/-- `gibbsNegYCondX` pushes `gigIoiMeasure` to `mixtNegIoiMeasure`. -/
theorem gibbsNegYCondX_comp_gigIoi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    gibbsNegYCondX p ∘ₘ gigIoiMeasure p a b = mixtNegIoiMeasure p a b := by
  have _ := isProbabilityMeasure_mixtNegMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have hswap := congrArg Measure.snd (mixtNeg_compProd_swap_eq ha hb hp)
  rw [Measure.snd_map_swap, Measure.snd_compProd, fst_compProd_of_ae_prob] at hswap
  · exact comp_Ioi_eq_of_ambient (ae_pos_gigMeasure p a b) (ae_pos_mixtNegMeasure p a b)
      (fun x _ ↦ by rw [mixtNegCondYKernel_apply]; exact ae_pos_gammaMeasure _ _) hswap.symm
  · filter_upwards [ae_pos_mixtNegMeasure p a b] with y (hy : 0 < y)
    rw [mixtNegCondXKernel_apply]
    exact isProbabilityMeasure_inverseGaussianMeasure
      (Real.sqrt_pos.mpr (div_pos hb (by linarith))) hb

/-- `gibbsPosXCondY` pushes `mixtPosIoiMeasure` to `gigIoiMeasure`. -/
theorem gibbsPosXCondY_comp_mixtPosIoi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    gibbsPosXCondY p a b ∘ₘ mixtPosIoiMeasure p a b = gigIoiMeasure p a b := by
  have _ := isProbabilityMeasure_mixtPosMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have hswap := congrArg Measure.fst (mixtPos_compProd_swap_eq ha hb hp)
  rw [Measure.fst_map_swap, Measure.snd_compProd, fst_compProd_of_ae_prob] at hswap
  · exact comp_Ioi_eq_of_ambient (ae_pos_mixtPosMeasure p a b) (ae_pos_gigMeasure p a b)
      (fun x _ ↦ by rw [mixtPosCondXKernel_apply]; exact ae_pos_inverseGaussianMeasure _ _) hswap
  · filter_upwards [ae_pos_gigMeasure p a b] with x (hx : 0 < x)
    rw [mixtPosCondYKernel_apply]
    exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) (inv_pos.mpr hx)

/-- `gibbsPosYCondX` pushes `gigIoiMeasure` to `mixtPosIoiMeasure`. -/
theorem gibbsPosYCondX_comp_gigIoi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    gibbsPosYCondX p ∘ₘ gigIoiMeasure p a b = mixtPosIoiMeasure p a b := by
  have _ := isProbabilityMeasure_mixtPosMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have hswap := congrArg Measure.snd (mixtPos_compProd_swap_eq ha hb hp)
  rw [Measure.snd_map_swap, Measure.snd_compProd, fst_compProd_of_ae_prob] at hswap
  · exact comp_Ioi_eq_of_ambient (ae_pos_gigMeasure p a b) (ae_pos_mixtPosMeasure p a b)
      (fun x _ ↦ by rw [mixtPosCondYKernel_apply]; exact ae_pos_gammaMeasure _ _) hswap.symm
  · filter_upwards [ae_pos_mixtPosMeasure p a b] with y (hy : 0 < y)
    rw [mixtPosCondXKernel_apply]
    exact isProbabilityMeasure_inverseGaussianMeasure
      (Real.sqrt_pos.mpr (div_pos (by linarith) ha)) (by linarith)

/-- `mixtNegIoiMeasure p a b` is invariant for `gibbsNegYKernel p a b`. -/
theorem gibbsNegYKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    (gibbsNegYKernel p a b).Invariant (mixtNegIoiMeasure p a b) := by
  rw [Kernel.Invariant, gibbsNegYKernel_def, ← Measure.comp_assoc,
    gibbsNegXCondY_comp_mixtNegIoi ha hb hp, gibbsNegYCondX_comp_gigIoi ha hb hp]

/-- `gigIoiMeasure p a b` is invariant for `gibbsNegXKernel p a b`. -/
theorem gibbsNegXKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    (gibbsNegXKernel p a b).Invariant (gigIoiMeasure p a b) := by
  rw [Kernel.Invariant, gibbsNegXKernel_def, ← Measure.comp_assoc,
    gibbsNegYCondX_comp_gigIoi ha hb hp, gibbsNegXCondY_comp_mixtNegIoi ha hb hp]

/-- `mixtPosIoiMeasure p a b` is invariant for `gibbsPosYKernel p a b`. -/
theorem gibbsPosYKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    (gibbsPosYKernel p a b).Invariant (mixtPosIoiMeasure p a b) := by
  rw [Kernel.Invariant, gibbsPosYKernel_def, ← Measure.comp_assoc,
    gibbsPosXCondY_comp_mixtPosIoi ha hb hp, gibbsPosYCondX_comp_gigIoi ha hb hp]

/-- `gigIoiMeasure p a b` is invariant for `gibbsPosXKernel p a b`. -/
theorem gibbsPosXKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    (gibbsPosXKernel p a b).Invariant (gigIoiMeasure p a b) := by
  rw [Kernel.Invariant, gibbsPosXKernel_def, ← Measure.comp_assoc,
    gibbsPosYCondX_comp_gigIoi ha hb hp, gibbsPosXCondY_comp_mixtPosIoi ha hb hp]

/-- Second marginal of a one-step two-stage Gibbs lift equals the `Y`-marginal composition kernel.
-/
theorem lift_comp_snd_eq {E : Type*} [MeasurableSpace E]
    (κX κY : Kernel E E) [IsMarkovKernel κX] [IsMarkovKernel κY] (y : E) :
    ((κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) y).snd = (κY ∘ₖ κX) y := by
  ext B hB
  rw [Measure.snd_apply hB, Kernel.compProd_apply (measurable_snd hB),
    Kernel.comp_apply' _ _ _ hB]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comap_apply]
  rfl

/-- Pushing a measure `πY` through a two-stage Gibbs lift produces the `compProd` joint measure. -/
theorem lift_comp_measure_eq_compProd {E : Type*} [MeasurableSpace E]
    (κX κY : Kernel E E) [IsMarkovKernel κX] [IsMarkovKernel κY]
    (πY : Measure E) [SFinite (κX ∘ₘ πY)] :
    (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) ∘ₘ πY = (κX ∘ₘ πY) ⊗ₘ κY := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.compProd_apply hs]
  simp_rw [Kernel.compProd_apply hs, Kernel.comap_apply]
  rw [← Measure.lintegral_bind κX.aemeasurable
    (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]

/-- `gigIoiMeasure p a b ⊗ₘ gibbsNegYCondX p` is invariant for `gibbsNegJointKernel p a b`. -/
theorem gibbsNegJointKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    (gibbsNegJointKernel p a b).Invariant (gigIoiMeasure p a b ⊗ₘ gibbsNegYCondX p) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtNegIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  have _ := isMarkovKernel_gibbsNegLiftKernel (p := p) ha hb hp
  rw [Kernel.Invariant, gibbsNegJointKernel, ← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ← Measure.snd,
    Measure.snd_compProd, gibbsNegYCondX_comp_gigIoi ha hb hp,
    gibbsNegLiftKernel, lift_comp_measure_eq_compProd, gibbsNegXCondY_comp_mixtNegIoi ha hb hp]

/-- `gigIoiMeasure p a b ⊗ₘ gibbsPosYCondX p` is invariant for `gibbsPosJointKernel p a b`. -/
theorem gibbsPosJointKernel_invariant {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    (gibbsPosJointKernel p a b).Invariant (gigIoiMeasure p a b ⊗ₘ gibbsPosYCondX p) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtPosIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  have _ := isMarkovKernel_gibbsPosLiftKernel (p := p) ha hb hp
  rw [Kernel.Invariant, gibbsPosJointKernel, ← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ← Measure.snd,
    Measure.snd_compProd, gibbsPosYCondX_comp_gigIoi ha hb hp,
    gibbsPosLiftKernel, lift_comp_measure_eq_compProd, gibbsPosXCondY_comp_mixtPosIoi ha hb hp]

/-- Integrability transfer from `ℝ` to `(0, ∞)` under `Measure.comap Subtype.val`. -/
theorem integrable_comap_Ioi {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    Integrable (fun x : Ioi (0 : ℝ) ↦ f (x : ℝ)) (μ.comap Subtype.val) := by
  have hmap : (μ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).map Subtype.val = μ := by
    rw [measurableEmbedding_Ioi.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hpos
  refine (integrable_map_measure hf_meas.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).mp ?_
  rwa [hmap]

/-- Integral transfer from `(0, ∞)` under `Measure.comap Subtype.val` to `ℝ`. -/
theorem integral_comap_Ioi {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x)
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ x : Ioi (0 : ℝ), f (x : ℝ) ∂(μ.comap Subtype.val) = ∫ x, f x ∂μ := by
  have hmap : (μ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).map Subtype.val = μ := by
    rw [measurableEmbedding_Ioi.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hpos
  conv_rhs => rw [← hmap]
  rw [integral_map measurable_subtype_coe.aemeasurable hf_meas.aestronglyMeasurable]

end Papers.arxiv_2401_00749
