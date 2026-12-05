module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373 (v1), https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Distortion
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Monotone Distortion Functions, Choquet Expectation, and Distorted Integrability

This module develops the foundational distortion-operator and Choquet-expectation theory used in
Sections 2–3 of Prakasa Rao (`arXiv:2406.16373v1`):

1. **Monotone distortion functions and distorted probability**: `IsMonotoneDistortion`, its bridge
   from `ProbabilityTheory.IsDistortionFun`, closure under `ProbabilityTheory.dualDistortion`, and
   the distorted probability `distortedProb`.
2. **Choquet distorted expectation and Lebesgue–Stieltjes representation**: `distortedExpectation`,
   `IsDistortedIntegrable`, bounded-variation constructors `bv_comp_cdf`, `bv_comp_one_sub_cdf`,
   and shifted/reflected variants, the Lebesgue–Stieltjes identities
   `distortedExpectation_eq_stieltjes_of_memLp_top` and
   `distortedExpectation_eq_stieltjes_of_isDistortionFun`, the undistorted identity
   `distortedExpectation_id_eq_integral`, and affine/reflection/monotonicity calculus.

## Main declarations

* `Papers.«arxiv-2406.16373».IsMonotoneDistortion`, `Papers.«arxiv-2406.16373».distortedProb`
* `Papers.«arxiv-2406.16373».distortedExpectation`,
  `Papers.«arxiv-2406.16373».IsDistortedIntegrable`,
  `Papers.«arxiv-2406.16373».distortedExpectation_eq_stieltjes_of_memLp_top`,
  `Papers.«arxiv-2406.16373».distortedExpectation_eq_stieltjes_of_isDistortionFun`,
  `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_eq_dualDistortion`

## Source correspondence

* Section 2 (`arXiv:2406.16373v1`, lines 226–250): `IsMonotoneDistortion`, `distortedProb`,
  `distortedExpectation`, and affine/dual Choquet properties.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_16373

/-! ### 1. Monotone distortion functions and distorted probability -/

section MonotoneDistortion

/-- Predicate class for distortion functions `f : ℝ → ℝ` that are nondecreasing on `[0, 1]` with
boundary normalization `f 0 = 0` and `f 1 = 1` (without requiring continuity at the endpoints). -/
class IsMonotoneDistortion (f : ℝ → ℝ) : Prop where
  /-- Every monotone distortion function is nondecreasing on `[0, 1]`. -/
  monotoneOn : MonotoneOn f (Set.Icc 0 1)
  /-- Every monotone distortion function vanishes at `0`. -/
  map_zero : f 0 = 0
  /-- Every monotone distortion function takes the value `1` at `1`. -/
  map_one : f 1 = 1

/-- Characterization of `IsMonotoneDistortion`. -/
@[simp, grind =]
theorem isMonotoneDistortion_iff {f : ℝ → ℝ} :
    IsMonotoneDistortion f ↔ MonotoneOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 :=
  ⟨fun h ↦ ⟨h.monotoneOn, h.map_zero, h.map_one⟩, fun ⟨hm, h0, h1⟩ ↦ ⟨hm, h0, h1⟩⟩

/-- Nonnegativity of a monotone distortion function on `[0, 1]`. -/
theorem IsMonotoneDistortion.nonneg {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f u :=
  hf.map_zero ▸ hf.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1

/-- Upper bound `f u ≤ 1` for a monotone distortion function on `[0, 1]`. -/
theorem IsMonotoneDistortion.le_one {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : f u ≤ 1 :=
  hf.map_one ▸ hf.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2

/-- Range containment `f u ∈ [0, 1]` for a monotone distortion function on `[0, 1]`. -/
theorem IsMonotoneDistortion.mem_Icc {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : f u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hf.nonneg hu, hf.le_one hu⟩

/-- Mapping property `Set.MapsTo f [0, 1] [0, 1]` for a monotone distortion function. -/
theorem IsMonotoneDistortion.mapsTo_Icc {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) :
    Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) :=
  fun _ hu ↦ hf.mem_Icc hu

/-- The identity function `id : ℝ → ℝ` is a monotone distortion function. -/
instance instIsMonotoneDistortionId : IsMonotoneDistortion id where
  monotoneOn := monotone_id.monotoneOn _
  map_zero := rfl
  map_one := rfl

/-- Every continuous distortion function (`ProbabilityTheory.IsDistortionFun`) satisfies
`IsMonotoneDistortion`. -/
theorem IsMonotoneDistortion.of_isDistortionFun {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) : IsMonotoneDistortion f where
  monotoneOn := hf.monotoneOn
  map_zero := hf.map_zero
  map_one := hf.map_one

/-- Closure of `IsMonotoneDistortion` under the dual distortion `u ↦ 1 - f (1 - u)`. -/
theorem IsMonotoneDistortion.dualDistortion {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) :
    IsMonotoneDistortion (ProbabilityTheory.dualDistortion f) where
  monotoneOn u hu v hv huv := by
    simp only [ProbabilityTheory.dualDistortion_apply]
    linarith [hf.monotoneOn (Set.Icc.one_sub_mem hv) (Set.Icc.one_sub_mem hu)
      (sub_le_sub_left huv 1)]
  map_zero := by simp [ProbabilityTheory.dualDistortion_apply, hf.map_one]
  map_one := by simp [ProbabilityTheory.dualDistortion_apply, hf.map_zero]

/-- Distorted probability `P^*(A) = f (P(A))` associated with distortion `f` and measure `P`. -/
noncomputable def distortedProb {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (A : Set Ω) : ℝ :=
  f (P.real A)

/-- Function-level unfolding of `distortedProb`. -/
theorem distortedProb_def {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω) :
    distortedProb f P = fun A ↦ f (P.real A) :=
  rfl

/-- Pointwise evaluation of `distortedProb`. -/
@[simp, grind =]
theorem distortedProb_apply {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (A : Set Ω) : distortedProb f P A = f (P.real A) :=
  rfl

/-- Distorted probability of the empty set vanishes. -/
theorem distortedProb_empty {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) : distortedProb f P ∅ = 0 := by
  simp [distortedProb_apply, hf.map_zero]

/-- Distorted probability of the full sample space is `1` for a probability measure. -/
theorem distortedProb_univ {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] :
    distortedProb f P Set.univ = 1 := by
  simp [distortedProb_apply, hf.map_one]

/-- Monotonicity of distorted probability with respect to set inclusion. -/
theorem distortedProb_mono {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hAB : A ⊆ B) : distortedProb f P A ≤ distortedProb f P B :=
  hf.monotoneOn ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
    (measureReal_mono hAB)

/-- Distorted probability takes values in `[0, 1]` for a probability measure. -/
theorem distortedProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) :
    distortedProb f P A ∈ Set.Icc (0 : ℝ) 1 :=
  hf.mem_Icc ⟨measureReal_nonneg, measureReal_le_one⟩

end MonotoneDistortion

/-! ### 2. Choquet distorted expectation, bounded variation, and Lebesgue–Stieltjes bridge -/

section ChoquetExpectation

/-- Choquet distorted expectation
`E_f[X] = ∫_0^∞ (1 - f(P(X ≤ x))) dx - ∫_{-∞}^0 f(P(X ≤ x)) dx`. -/
noncomputable def distortedExpectation {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ)
    (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | X ω ≤ x}))) -
    ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | X ω ≤ x})

/-- Function-level unfolding of `distortedExpectation`. -/
theorem distortedExpectation_def {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω) :
    distortedExpectation f P = fun X ↦
      (∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | X ω ≤ x}))) -
        ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | X ω ≤ x}) :=
  rfl

/-- Pointwise evaluation of `distortedExpectation`. -/
theorem distortedExpectation_apply {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → ℝ) :
    distortedExpectation f P X =
      (∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | X ω ≤ x}))) -
        ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | X ω ≤ x}) :=
  rfl

/-- Tail integrability condition ensuring both improper Choquet integrals of `X` under `f`
converge. -/
def IsDistortedIntegrable {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → ℝ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ 1 - f (P.real {ω | X ω ≤ x})) (Set.Ioi 0) ∧
    IntegrableOn (fun x : ℝ ↦ f (P.real {ω | X ω ≤ x})) (Set.Iic 0)

/-- Unfolding of `IsDistortedIntegrable`. -/
theorem isDistortedIntegrable_def {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → ℝ) :
    IsDistortedIntegrable f P X ↔
      IntegrableOn (fun x : ℝ ↦ 1 - f (P.real {ω | X ω ≤ x})) (Set.Ioi 0) ∧
        IntegrableOn (fun x : ℝ ↦ f (P.real {ω | X ω ≤ x})) (Set.Iic 0) :=
  Iff.rfl

/-- Equivalence characterization of `IsDistortedIntegrable`. -/
@[simp, grind =]
theorem isDistortedIntegrable_iff {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ} {P : Measure Ω}
    {X : Ω → ℝ} :
    IsDistortedIntegrable f P X ↔
      IntegrableOn (fun x : ℝ ↦ 1 - f (P.real {ω | X ω ≤ x})) (Set.Ioi 0) ∧
        IntegrableOn (fun x : ℝ ↦ f (P.real {ω | X ω ≤ x})) (Set.Iic 0) :=
  Iff.rfl

private lemma cdf_map_eq_measureReal_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    cdf (P.map X) x = P.real {ω | X ω ≤ x} :=
  Measure.cdf_map P X hX x

/-- Expressing `distortedExpectation` in terms of the pushforward CDF `cdf (P.map X)`. -/
theorem distortedExpectation_eq_cdf {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    distortedExpectation f P X =
      (∫ x in Set.Ioi (0 : ℝ), (1 - f (cdf (P.map X) x))) -
        ∫ x in Set.Iic (0 : ℝ), f (cdf (P.map X) x) := by
  simp only [distortedExpectation_apply, cdf_map_eq_measureReal_le P hX]

private lemma isDistortedIntegrable_iff_cdf {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsDistortedIntegrable f P X ↔
      IntegrableOn (fun x : ℝ ↦ 1 - f (cdf (P.map X) x)) (Set.Ioi 0) ∧
        IntegrableOn (fun x : ℝ ↦ f (cdf (P.map X) x)) (Set.Iic 0) := by
  simp only [isDistortedIntegrable_iff, cdf_map_eq_measureReal_le P hX]

private lemma monotone_distorted_tail {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    Monotone (fun x : ℝ ↦ f (P.real {ω | X ω ≤ x})) := by
  intro x y hxy
  exact hf.monotoneOn ⟨measureReal_nonneg, measureReal_le_one⟩
    ⟨measureReal_nonneg, measureReal_le_one⟩ (measureReal_mono fun _ h ↦ le_trans h hxy)

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c := by
  simp [ae_iff, measure_singleton]

private lemma integrableOn_of_monotone_Icc_Ioi {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {M : ℝ} (hM : ∀ x > M, g x = 1) :
    IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ 1 - g x) (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub hg.measurable).aestronglyMeasurable
  by_cases hM0 : M ≤ 0
  · refine (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [hM x (hM0.trans_lt hx)]
  · have hM_pos : 0 < M := lt_of_not_ge hM0
    have hfin : volume (Set.Ioc (0 : ℝ) M) < ⊤ :=
      (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    have hIoc : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioc 0 M) := by
      refine IntegrableOn.of_bound hfin (hmeas.mono_set Set.Ioc_subset_Ioi_self) 1
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hg1 x))]
      linarith [hg0 x]
    have hIoi : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi M) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi M)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      simp [hM x hx]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_pos.le]
    exact hIoc.union hIoi

private lemma integrableOn_of_monotone_Icc_Iic {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {M : ℝ} (hM : ∀ x < -M, g x = 0) :
    IntegrableOn g (Set.Iic 0) := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Iic 0)) :=
    hg.measurable.aestronglyMeasurable
  by_cases hM0 : M ≤ 0
  · refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae (ae_ne_volume 0)] with
      x hx hne
    exact (hM x (lt_of_lt_of_le (lt_of_le_of_ne hx hne) (neg_nonneg.mpr hM0))).symm
  · have hIcc : IntegrableOn g (Set.Icc (-M) 0) := by
      refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        (hmeas.mono_set Set.Icc_subset_Iic_self) 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hg0 x)]
      exact hg1 x
    have hIio : IntegrableOn g (Set.Iio (-M)) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iio (-M))).congr_fun ?_ measurableSet_Iio
      intro x hx
      exact (hM x hx).symm
    have hIic_eq : Set.Iic (0 : ℝ) = Set.Iio (-M) ∪ Set.Icc (-M) 0 := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro hx; exact (lt_or_ge x (-M)).imp id fun h ↦ ⟨h, hx⟩
      · rintro (hx | hx)
        · exact hx.le.trans (by linarith)
        · exact hx.2
    rw [hIic_eq]
    exact hIio.union hIcc

private lemma ae_norm_le_of_memLp_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : MemLp X ⊤ P) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, |X ω| ≤ M := by
  refine ⟨(eLpNormEssSup X P).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNormEssSup X P < ⊤ := by
    have h := hX.eLpNorm_lt_top
    simpa [MemLp, eLpNorm, hX.aestronglyMeasurable] using h
  filter_upwards [ae_le_eLpNormEssSup (f := X) (μ := P)] with ω hω
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne,
    ← Real.norm_eq_abs, ofReal_norm]
  exact hω

/-- Every essentially bounded random variable (`MemLp X ⊤ P`) is distorted-integrable with respect
to any monotone distortion function. -/
theorem IsMonotoneDistortion.isDistortedIntegrable_of_memLp_top {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X ⊤ P) : IsDistortedIntegrable f P X := by
  obtain ⟨M, _, hM⟩ := ae_norm_le_of_memLp_top hX
  let g : ℝ → ℝ := fun x ↦ f (P.real {ω | X ω ≤ x})
  have hg_mono : Monotone g := monotone_distorted_tail hf P X
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ hf.nonneg ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg1 : ∀ x, g x ≤ 1 := fun x ↦ hf.le_one ⟨measureReal_nonneg, measureReal_le_one⟩
  have h_right : ∀ x > M, g x = 1 := by
    intro x hx
    have hcompl : P {ω | X ω ≤ x}ᶜ = 0 := by
      refine measure_mono_null (fun ω (hω : ¬ X ω ≤ x) ↦ ?_) (ae_iff.mp hM)
      intro hle
      exact hω ((le_abs_self (X ω)).trans (hle.trans hx.le))
    have h1 : P.real {ω | X ω ≤ x} = 1 := by
      rw [measureReal_def, measure_of_measure_compl_eq_zero hcompl, measure_univ,
        ENNReal.toReal_one]
    simp [g, h1, hf.map_one]
  have h_left : ∀ x < -M, g x = 0 := by
    intro x hx
    have hnull : P {ω | X ω ≤ x} = 0 := by
      refine measure_mono_null (fun ω (hω : X ω ≤ x) ↦ ?_) (ae_iff.mp hM)
      intro hle
      have : -M ≤ X ω := by linarith [(neg_le_abs (X ω)).trans hle]
      linarith
    have h0 : P.real {ω | X ω ≤ x} = 0 := by simp [measureReal_def, hnull]
    simp [g, h0, hf.map_zero]
  exact ⟨integrableOn_of_monotone_Icc_Ioi hg_mono hg0 hg1 h_right,
    integrableOn_of_monotone_Icc_Iic hg_mono hg0 hg1 h_left⟩

private lemma bv_of_monotone_bdd {g : ℝ → ℝ} (hg : Monotone g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) : BoundedVariationOn g Set.univ :=
  (hg.monotoneOn Set.univ).boundedVariationOn (C := 1) fun x _ ↦
    abs_le.mpr ⟨by linarith [hg0 x], hg1 x⟩

private lemma bv_of_antitone_bdd {g : ℝ → ℝ} (hg : Antitone g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) : BoundedVariationOn g Set.univ := by
  have hneg : BoundedVariationOn (fun x ↦ -g x) Set.univ :=
    (hg.neg.monotoneOn Set.univ).boundedVariationOn (C := 1) fun x _ ↦
      abs_le.mpr ⟨by linarith [hg1 x], by linarith [hg0 x]⟩
  have heq : eVariationOn g Set.univ = eVariationOn (fun x ↦ -g x) Set.univ := by
    refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eNorm_sub_rev]
    congr 1
    ring
  simpa [BoundedVariationOn, heq] using hneg

/-- Bounded variation of `x ↦ f (cdf ν x)` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_cdf {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ) :
    BoundedVariationOn (fun x ↦ f (cdf ν x)) Set.univ :=
  bv_of_monotone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ (monotone_cdf ν hxy))
    (fun _ ↦ hf.nonneg ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (fun _ ↦ hf.le_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)

/-- Bounded variation of `x ↦ f (1 - cdf ν x)` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_one_sub_cdf {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ) :
    BoundedVariationOn (fun x ↦ f (1 - cdf ν x)) Set.univ :=
  bv_of_antitone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (sub_le_sub_left (monotone_cdf ν hxy) 1))
    (fun _ ↦ hf.nonneg (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))
    (fun _ ↦ hf.le_one (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))

/-- Bounded variation of `x ↦ f (cdf ν (K + x))` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_cdf_add {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ) (K : ℝ) :
    BoundedVariationOn (fun x ↦ f (cdf ν (K + x))) Set.univ :=
  bv_of_monotone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ (monotone_cdf ν (add_le_add_right hxy K)))
    (fun _ ↦ hf.nonneg ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (fun _ ↦ hf.le_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)

/-- Bounded variation of `x ↦ f (cdf ν (K - x))` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_cdf_sub {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ) (K : ℝ) :
    BoundedVariationOn (fun x ↦ f (cdf ν (K - x))) Set.univ :=
  bv_of_antitone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ (monotone_cdf ν (sub_le_sub_left hxy K)))
    (fun _ ↦ hf.nonneg ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (fun _ ↦ hf.le_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)

/-- Bounded variation of `x ↦ f (1 - cdf ν (K + x))` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_one_sub_cdf_add {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ)
    (K : ℝ) : BoundedVariationOn (fun x ↦ f (1 - cdf ν (K + x))) Set.univ :=
  bv_of_antitone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (sub_le_sub_left (monotone_cdf ν (add_le_add_right hxy K)) 1))
    (fun _ ↦ hf.nonneg (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))
    (fun _ ↦ hf.le_one (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))

/-- Bounded variation of `x ↦ f (1 - cdf ν (K - x))` on `ℝ` for any monotone distortion `f`. -/
theorem bv_comp_one_sub_cdf_sub {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) (ν : Measure ℝ)
    (K : ℝ) : BoundedVariationOn (fun x ↦ f (1 - cdf ν (K - x))) Set.univ :=
  bv_of_monotone_bdd
    (fun _ _ hxy ↦ hf.monotoneOn (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (sub_le_sub_left (monotone_cdf ν (sub_le_sub_left hxy K)) 1))
    (fun _ ↦ hf.nonneg (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))
    (fun _ ↦ hf.le_one (Set.Icc.one_sub_mem ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))

private lemma stieltjesFunction_tendsto_atBot {g : ℝ → ℝ} (hg : Monotone g)
    (hg_bot : Tendsto g atBot (𝓝 0)) : Tendsto hg.stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg_bot
    (hg_bot.comp (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)) ?_ ?_
  · intro x; exact hg.le_rightLim le_rfl
  · intro x; exact hg.rightLim_le (lt_add_one x)

private lemma stieltjesFunction_tendsto_atTop {g : ℝ → ℝ} (hg : Monotone g)
    (hg_top : Tendsto g atTop (𝓝 1)) : Tendsto hg.stieltjesFunction atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg_top
    (hg_top.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)) ?_ ?_
  · intro x; exact hg.le_rightLim le_rfl
  · intro x; exact hg.rightLim_le (lt_add_one x)

private lemma stieltjesFunction_isProbabilityMeasure {g : ℝ → ℝ} (hg : Monotone g)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 1)) :
    IsProbabilityMeasure hg.stieltjesFunction.measure :=
  ⟨by
    rw [hg.stieltjesFunction.measure_univ (stieltjesFunction_tendsto_atBot hg hg_bot)
      (stieltjesFunction_tendsto_atTop hg hg_top), sub_zero, ENNReal.ofReal_one]⟩

private lemma vectorMeasure_monotone_eq_toSignedMeasure {g : ℝ → ℝ} (hg : Monotone g)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 1))
    (hg_bv : BoundedVariationOn g Set.univ) :
    hg_bv.vectorMeasure =
      let _ : IsProbabilityMeasure hg.stieltjesFunction.measure :=
        stieltjesFunction_isProbabilityMeasure hg hg_bot hg_top
      hg.stieltjesFunction.measure.toSignedMeasure := by
  have hprob : IsProbabilityMeasure hg.stieltjesFunction.measure :=
    stieltjesFunction_isProbabilityMeasure hg hg_bot hg_top
  have hfin : IsFiniteMeasure hg.stieltjesFunction.measure :=
    ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  rw [hg_bv.vectorMeasure_Icc hab,
    @Measure.toSignedMeasure_apply_measurable _ _ _ hfin _ measurableSet_Icc,
    measureReal_def, hg.stieltjesFunction.measure_Icc, ENNReal.toReal_ofReal]
  · change g.rightLim b - g.leftLim a = (g.rightLim) b - (g.rightLim).leftLim a
    rw [leftLim_rightLim (hg_bv.tendsto_leftLim a)]
  · exact sub_nonneg.mpr (hg.stieltjesFunction.mono.leftLim_le hab)

private lemma monotone_rightLim_ae_eq {g : ℝ → ℝ} (hg : Monotone g) :
    (fun x ↦ g.rightLim x) =ᵐ[volume] g := by
  filter_upwards [ae_iff.mpr (hg.countable_not_continuousAt.measure_zero volume)] with x hx
  have hcont : ContinuousAt g x := by simpa using hx
  exact hcont.continuousWithinAt.rightLim_eq

private lemma measureReal_Iio_neg_ae_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hcdf : (cdf μ : ℝ → ℝ) =ᵐ[volume] g) :
    (fun t : ℝ ↦ μ.real (Set.Iio (-t))) =ᵐ[volume] fun t ↦ g (-t) := by
  have h1 : (fun t : ℝ ↦ μ.real (Set.Iio (-t))) =ᵐ[volume] fun t ↦ μ.real (Set.Iic (-t)) := by
    have hcount : {t : ℝ | μ (Set.Iio (-t)) ≠ μ (Set.Iic (-t))}.Countable := by
      refine (countable_meas_le_ne_meas_lt μ (fun x : ℝ ↦ -x)).preimage_of_injOn
        (fun a _ b _ h ↦ by linarith) |>.mono ?_
      intro t ht
      change μ {a | t ≤ -a} ≠ μ {a | t < -a}
      have hA : {a : ℝ | t ≤ -a} = Set.Iic (-t) := by ext a; simp [le_neg]
      have hB : {a : ℝ | t < -a} = Set.Iio (-t) := by ext a; simp [lt_neg]
      rw [hA, hB]
      exact fun h ↦ ht h.symm
    filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with t ht
    have hmeq : μ (Set.Iio (-t)) = μ (Set.Iic (-t)) := by simpa using ht
    rw [measureReal_def, measureReal_def, hmeq]
  have h2 : (fun t : ℝ ↦ cdf μ (-t)) =ᵐ[volume] fun t ↦ g (-t) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hcdf
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ← cdf_eq_real, ht2]

private lemma integrable_posPart_of_monotone {g : ℝ → ℝ} (hg : Monotone g)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 1))
    (hint1 : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi 0)) :
    Integrable (fun x : ℝ ↦ max x 0) hg.stieltjesFunction.measure := by
  let μ := hg.stieltjesFunction.measure
  have : IsProbabilityMeasure μ := stieltjesFunction_isProbabilityMeasure hg hg_bot hg_top
  have hcdf : (cdf μ : ℝ → ℝ) =ᵐ[volume] g := by
    rw [cdf_measure_stieltjesFunction _ (stieltjesFunction_tendsto_atBot hg hg_bot)
      (stieltjesFunction_tendsto_atTop hg hg_top)]
    exact monotone_rightLim_ae_eq hg
  have hlt : ∫⁻ x, ENNReal.ofReal (max x 0) ∂μ < ⊤ := by
    have hkey := lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max x 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      (measurable_id.max measurable_const).aemeasurable
    rw [hkey]
    have hcongr : (fun t : ℝ ↦ μ {a : ℝ | t < max a 0}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t ↦ ENNReal.ofReal (1 - g t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae hcdf] with t (ht : 0 < t) hct
      have hset : {a : ℝ | t < max a 0} = (Set.Iic t)ᶜ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, lt_max_iff, not_le]
        exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
      rw [hset, ← ofReal_measureReal, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        hct]
    rw [lintegral_congr_ae hcongr]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ 1 - g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact sub_nonneg.mpr (hg.ge_of_tendsto hg_top t)
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hint1.hasFiniteIntegral
  refine ⟨(continuous_id.max continuous_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine (lintegral_mono fun x ↦ ?_).trans_lt hlt
  simp [Real.norm_of_nonneg (le_max_right x 0)]

private lemma integral_sub_integral_eq_vectorMeasure_of_monotone {g : ℝ → ℝ}
    (hg : Monotone g) (hg0 : ∀ x, 0 ≤ g x)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 1))
    (hg_bv : BoundedVariationOn g Set.univ)
    (hint1 : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi 0))
    (hint2 : IntegrableOn g (Set.Iic 0)) :
    (∫ x in Set.Ioi (0 : ℝ), (1 - g x)) - (∫ x in Set.Iic (0 : ℝ), g x) =
      ∫ᵛ x, x ∂<•hg_bv.vectorMeasure := by
  let μ := hg.stieltjesFunction.measure
  have : IsProbabilityMeasure μ := stieltjesFunction_isProbabilityMeasure hg hg_bot hg_top
  have hcdf : (cdf μ : ℝ → ℝ) =ᵐ[volume] g := by
    rw [cdf_measure_stieltjesFunction _ (stieltjesFunction_tendsto_atBot hg hg_bot)
      (stieltjesFunction_tendsto_atTop hg hg_top)]
    exact monotone_rightLim_ae_eq hg
  have hpos_int : Integrable (fun x : ℝ ↦ max x 0) μ :=
    integrable_posPart_of_monotone hg hg_bot hg_top hint1
  have hneg_int : Integrable (fun x : ℝ ↦ max (-x) 0) μ := by
    have hlt : ∫⁻ x, ENNReal.ofReal (max (-x) 0) ∂μ < ⊤ := by
      have hkey := lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max (-x) 0)
        (ae_of_all _ fun _ ↦ le_max_right _ _)
        (measurable_neg.max measurable_const).aemeasurable
      rw [hkey]
      have hcongr : (fun t : ℝ ↦ μ {a : ℝ | t < max (-a) 0}) =ᵐ[volume.restrict (Set.Ioi 0)]
          fun t ↦ ENNReal.ofReal (g (-t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (measureReal_Iio_neg_ae_eq hcdf)] with t (ht : 0 < t) hmt
        have hset : {a : ℝ | t < max (-a) 0} = Set.Iio (-t) := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_Iio, lt_max_iff, lt_neg]
          exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
        rw [hset, ← ofReal_measureReal, hmt]
      rw [lintegral_congr_ae hcongr]
      have hint2_neg : IntegrableOn (fun t ↦ g (-t)) (Set.Ioi 0) := by
        have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
          Measure.measurePreserving_neg volume
        have hme : MeasurableEmbedding fun t : ℝ ↦ -t :=
          (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
        have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext t; simp
        have h' : IntegrableOn (g ∘ fun t : ℝ ↦ -t) ((fun t : ℝ ↦ -t) ⁻¹' Set.Iic 0) volume :=
          (hmp.integrableOn_comp_preimage hme (f := g) (s := Set.Iic 0)).mpr hint2
        rw [hpre] at h'
        exact h'.mono_set Set.Ioi_subset_Ici_self
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ hg0 (-t))).mp
        hint2_neg.hasFiniteIntegral
    refine ⟨(continuous_neg.max continuous_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hlt
    simp [Real.norm_of_nonneg (le_max_right (-x) 0)]
  have h_pos_eq : ∫ x, max x 0 ∂μ = ∫ x in Set.Ioi (0 : ℝ), (1 - g x) := by
    rw [hpos_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcdf] with t (ht : 0 < t)
      hct
    have hset : {a : ℝ | t < max a 0} = (Set.Iic t)ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, lt_max_iff, not_le]
      exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hct]
  have h_neg_eq : ∫ x, max (-x) 0 ∂μ = ∫ x in Set.Iic (0 : ℝ), g x := by
    rw [hneg_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (measureReal_Iio_neg_ae_eq hcdf)] with t (ht : 0 < t) hmt
    have hset : {a : ℝ | t < max (-a) 0} = Set.Iio (-t) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, lt_max_iff, lt_neg]
      exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
    rw [hset, hmt]
  have hid_eq : (fun x : ℝ ↦ max x 0 - max (-x) 0) = id := by
    ext x
    rcases le_or_gt 0 x with hx | hx <;> simp [hx]
  calc
    (∫ x in Set.Ioi (0 : ℝ), (1 - g x)) - (∫ x in Set.Iic (0 : ℝ), g x)
        = (∫ x, max x 0 ∂μ) - ∫ x, max (-x) 0 ∂μ := by rw [h_pos_eq, h_neg_eq]
    _ = ∫ x, (max x 0 - max (-x) 0) ∂μ := (integral_sub hpos_int hneg_int).symm
    _ = ∫ x, x ∂μ := by rw [hid_eq]; rfl
    _ = ∫ᵛ x, x ∂<•hg_bv.vectorMeasure := by
        rw [vectorMeasure_monotone_eq_toSignedMeasure hg hg_bot hg_top hg_bv]
        exact (VectorMeasure.integral_toSignedMeasure (μ := μ) (f := fun x : ℝ ↦ x)).symm

/-- Lebesgue–Stieltjes representation of `distortedExpectation` for bounded random variables
(`MemLp X ⊤ P`) and arbitrary monotone distortions `f`. -/
theorem distortedExpectation_eq_stieltjes_of_memLp_top {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X ⊤ P) :
    distortedExpectation f P X =
      ∫ᵛ x, x ∂<•(bv_comp_cdf hf (P.map X)).vectorMeasure := by
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  obtain ⟨M, _, hM⟩ := ae_norm_le_of_memLp_top hX
  let g : ℝ → ℝ := fun x ↦ f (cdf (P.map X) x)
  have hg_mono : Monotone g := fun _ _ hxy ↦
    hf.monotoneOn ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      (monotone_cdf _ hxy)
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq (eventually_atBot.mpr ⟨-M - 1, fun x hx ↦ ?_⟩)
    have hnull : P {ω | X ω ≤ x} = 0 := by
      refine measure_mono_null (fun ω (hω : X ω ≤ x) ↦ ?_) (ae_iff.mp hM)
      intro hle
      have : -M ≤ X ω := by linarith [(neg_le_abs (X ω)).trans hle]
      linarith
    have h0 : cdf (P.map X) x = 0 := by
      rw [cdf_map_eq_measureReal_le P hX_meas x, measureReal_def, hnull, ENNReal.toReal_zero]
    simp [g, h0, hf.map_zero]
  have hg_top : Tendsto g atTop (𝓝 1) := by
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨M + 1, fun x hx ↦ ?_⟩)
    have hcompl : P {ω | X ω ≤ x}ᶜ = 0 := by
      refine measure_mono_null (fun ω (hω : ¬ X ω ≤ x) ↦ ?_) (ae_iff.mp hM)
      intro hle
      exact hω ((le_abs_self (X ω)).trans (hle.trans (by linarith)))
    have h1 : cdf (P.map X) x = 1 := by
      rw [cdf_map_eq_measureReal_le P hX_meas x, measureReal_def,
        measure_of_measure_compl_eq_zero hcompl, measure_univ, ENNReal.toReal_one]
    simp [g, h1, hf.map_one]
  have hint := hf.isDistortedIntegrable_of_memLp_top hX
  rw [isDistortedIntegrable_iff_cdf hX_meas] at hint
  rw [distortedExpectation_eq_cdf f P hX_meas]
  exact integral_sub_integral_eq_vectorMeasure_of_monotone hg_mono
    (fun x ↦ hf.nonneg ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    hg_bot hg_top (bv_comp_cdf hf (P.map X)) hint.1 hint.2

/-- Lebesgue–Stieltjes representation of `distortedExpectation` for continuous distortion functions
(`ProbabilityTheory.IsDistortionFun`) and distorted-integrable random variables. -/
theorem distortedExpectation_eq_stieltjes_of_isDistortionFun {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hint : IsDistortedIntegrable f P X) :
    distortedExpectation f P X =
      ∫ᵛ x, x ∂<•(bv_comp_cdf (.of_isDistortionFun hf) (P.map X)).vectorMeasure := by
  have hcdf : ProbabilityTheory.IsCdf (fun x ↦ f (cdf (P.map X) x)) :=
    (ProbabilityTheory.isCdf_cdf (P.map X)).comp_isDistortionFun hf
  rw [isDistortedIntegrable_iff_cdf hX] at hint
  rw [distortedExpectation_eq_cdf f P hX]
  exact integral_sub_integral_eq_vectorMeasure_of_monotone hcdf.monotone
    (fun x ↦ hcdf.nonneg x) hcdf.tendsto_atBot hcdf.tendsto_atTop
    (bv_comp_cdf (.of_isDistortionFun hf) (P.map X)) hint.1 hint.2

/-- Identification of `(bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure` with the signed
measure of the distorted Stieltjes probability measure. -/
theorem isCdf_vectorMeasure_eq_bv {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f)
    (ν : Measure ℝ) :
    (bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure =
      let _ : IsProbabilityMeasure ((ProbabilityTheory.isCdf_cdf ν).comp_isDistortionFun
        hf).toStieltjesFunction.measure :=
        ((ProbabilityTheory.isCdf_cdf ν).comp_isDistortionFun hf).isProbabilityMeasure_measure
      ((ProbabilityTheory.isCdf_cdf ν).comp_isDistortionFun
        hf).toStieltjesFunction.measure.toSignedMeasure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf ν).comp_isDistortionFun hf
  have hprob : IsProbabilityMeasure hCdf.toStieltjesFunction.measure :=
    hCdf.isProbabilityMeasure_measure
  have hfin : IsFiniteMeasure hCdf.toStieltjesFunction.measure :=
    ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  rw [(bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure_Icc hab,
    @Measure.toSignedMeasure_apply_measurable _ _ _ hfin _ measurableSet_Icc, measureReal_def,
    hCdf.toStieltjesFunction.measure_Icc, ENNReal.toReal_ofReal]
  · change (fun x ↦ f (cdf ν x)).rightLim b - (fun x ↦ f (cdf ν x)).leftLim a =
      hCdf.toStieltjesFunction b - Function.leftLim (hCdf.toStieltjesFunction : ℝ → ℝ) a
    have hr : (fun x ↦ f (cdf ν x)).rightLim b = hCdf.toStieltjesFunction b := by
      have hrc := hCdf.continuousWithinAt_Ici b
      change ContinuousWithinAt (fun x ↦ f (cdf ν x)) (Set.Ici b) b at hrc
      rw [hCdf.coe_toStieltjesFunction]
      exact hrc.rightLim_eq
    have hl : (fun x ↦ f (cdf ν x)).leftLim a =
        Function.leftLim (hCdf.toStieltjesFunction : ℝ → ℝ) a := by
      congr 1
      exact (hCdf.coe_toStieltjesFunction).symm
    rw [hr, hl]
  · exact sub_nonneg.mpr (hCdf.toStieltjesFunction.mono.leftLim_le hab)

/-- Bridge identifying the Stieltjes vector-measure integral with the Bochner integral against the
induced probability measure `(IsCdf.comp_isDistortionFun ...).toStieltjesFunction.measure`. -/
theorem distortedExpectation_eq_integral_stieltjesFunction {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hint : IsDistortedIntegrable f P X) :
    distortedExpectation f P X =
      ∫ x, x ∂((ProbabilityTheory.isCdf_cdf (P.map X)).comp_isDistortionFun
        hf).toStieltjesFunction.measure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map X)).comp_isDistortionFun hf
  have hprob : IsProbabilityMeasure hCdf.toStieltjesFunction.measure :=
    hCdf.isProbabilityMeasure_measure
  rw [distortedExpectation_eq_stieltjes_of_isDistortionFun hf hX hint,
    isCdf_vectorMeasure_eq_bv hf (P.map X)]
  exact VectorMeasure.integral_toSignedMeasure (μ := hCdf.toStieltjesFunction.measure)
    (f := fun x : ℝ ↦ x)

/-- Undistorted Choquet expectation (`f = id`) recovers the Bochner integral `∫ ω, X ω ∂P`. -/
theorem distortedExpectation_id_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    distortedExpectation id P X = ∫ ω, X ω ∂P := by
  have hpos : Integrable (fun ω ↦ max (X ω) 0) P := hX.pos_part
  have hneg : Integrable (fun ω ↦ max (-X ω) 0) P := hX.neg_part
  have h_pos_eq : ∫ ω, max (X ω) 0 ∂P = ∫ x in Set.Ioi (0 : ℝ), (1 - P.real {ω | X ω ≤ x}) := by
    rw [hpos.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hset : {ω | x < max (X ω) 0} = (X ⁻¹' Set.Iic x)ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic,
        lt_max_iff, not_le]
      exact ⟨fun h ↦ h.resolve_right hx.not_gt, fun h ↦ Or.inl h⟩
    rw [hset, probReal_compl_eq_one_sub₀ (hX.aemeasurable.nullMeasurable measurableSet_Iic)]
    rfl
  have h_neg_eq : ∫ ω, max (-X ω) 0 ∂P = ∫ x in Set.Iic (0 : ℝ), P.real {ω | X ω ≤ x} := by
    rw [hneg.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ P.real {ω | X ω ≤ x})
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    have hcount : {t : ℝ | P {ω | -X ω ≥ t} ≠ P {ω | -X ω > t}}.Countable :=
      countable_meas_le_ne_meas_lt P (fun ω ↦ -X ω)
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with t ht (htpos : 0 < t)
    have hset1 : {ω | t < max (-X ω) 0} = {ω | t < -X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, lt_max_iff]
      exact ⟨fun h ↦ h.resolve_right htpos.not_gt, fun h ↦ Or.inl h⟩
    have hset2 : {ω | t ≤ -X ω} = {ω | X ω ≤ -t} := by ext ω; simp [le_neg]
    have hmeq : P {ω | t ≤ -X ω} = P {ω | t < -X ω} := by simpa using ht
    rw [hset1, measureReal_def, ← hmeq, ← measureReal_def, hset2]
  have hid_eq : (fun ω ↦ max (X ω) 0 - max (-X ω) 0) = X := by
    ext ω
    rcases le_or_gt 0 (X ω) with h | h <;> simp [h]
  calc
    distortedExpectation id P X
        = (∫ ω, max (X ω) 0 ∂P) - ∫ ω, max (-X ω) 0 ∂P := by
            simp only [distortedExpectation_apply, id_eq, h_pos_eq, h_neg_eq]
    _ = ∫ ω, (max (X ω) 0 - max (-X ω) 0) ∂P := (integral_sub hpos hneg).symm
    _ = ∫ ω, X ω ∂P := by simp_rw [hid_eq]

/-- Corollary of `distortedExpectation_id_eq_integral` for essentially bounded random
variables. -/
theorem distortedExpectation_id_eq_integral_of_memLp_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X ⊤ P) :
    distortedExpectation id P X = ∫ ω, X ω ∂P :=
  distortedExpectation_id_eq_integral (hX.integrable le_top)

/-- `IsDistortedIntegrable id P X` for any `P`-integrable random variable. -/
theorem isDistortedIntegrable_id_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    IsDistortedIntegrable id P X := by
  have hpos : ∫⁻ x, ENNReal.ofReal (max (X x) 0) ∂P < ⊤ := hX.pos_part.lintegral_lt_top
  have hneg : ∫⁻ x, ENNReal.ofReal (max (-X x) 0) ∂P < ⊤ := hX.neg_part.lintegral_lt_top
  have hpos_lc := lintegral_eq_lintegral_meas_lt P (f := fun x ↦ max (X x) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (hX.aemeasurable.max aemeasurable_const)
  have hneg_lc := lintegral_eq_lintegral_meas_lt P (f := fun x ↦ max (-X x) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (hX.aemeasurable.neg.max aemeasurable_const)
  rw [hpos_lc] at hpos
  rw [hneg_lc] at hneg
  have h1 : IntegrableOn (fun x : ℝ ↦ 1 - P.real {ω | X ω ≤ x}) (Set.Ioi 0) := by
    refine ⟨(measurable_const.sub (monotone_distorted_tail instIsMonotoneDistortionId P
      X).measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun x : ℝ ↦ ENNReal.ofReal ‖1 - P.real {ω | X ω ≤ x}‖) =ᵐ[volume.restrict
        (Set.Ioi 0)] fun x ↦ P {ω | x < max (X ω) 0} := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hset : {ω | x < max (X ω) 0} = (X ⁻¹' Set.Iic x)ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic,
          lt_max_iff, not_le]
        exact ⟨fun h ↦ h.resolve_right hx.not_gt, fun h ↦ Or.inl h⟩
      have hsub : 1 - P.real {ω | X ω ≤ x} = P.real (X ⁻¹' Set.Iic x)ᶜ := by
        rw [probReal_compl_eq_one_sub₀ (hX.aemeasurable.nullMeasurable measurableSet_Iic)]
        rfl
      rw [hset, ← ofReal_measureReal, hsub, Real.norm_of_nonneg measureReal_nonneg]
    exact (lintegral_congr_ae heq).trans_lt hpos
  have h2 : IntegrableOn (fun x : ℝ ↦ P.real {ω | X ω ≤ x}) (Set.Iic 0) := by
    have hme : MeasurableEmbedding fun t : ℝ ↦ -t :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hcount : {t : ℝ | P {ω | -X ω ≥ t} ≠ P {ω | -X ω > t}}.Countable :=
      countable_meas_le_ne_meas_lt P (fun ω ↦ -X ω)
    have heq : (fun t : ℝ ↦ P {ω | t < max (-X ω) 0}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t ↦ ENNReal.ofReal (P.real {ω | X ω ≤ -t}) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (ae_iff.mpr (hcount.measure_zero volume))] with t (htpos : 0 < t) ht
      have hset1 : {ω | t < max (-X ω) 0} = {ω | t < -X ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, lt_max_iff]
        exact ⟨fun h ↦ h.resolve_right htpos.not_gt, fun h ↦ Or.inl h⟩
      have hset2 : {ω | t ≤ -X ω} = {ω | X ω ≤ -t} := by ext ω; simp [le_neg]
      have hmeq : P {ω | t ≤ -X ω} = P {ω | t < -X ω} := by simpa using ht
      rw [hset1, ← hmeq, hset2, ofReal_measureReal]
    have hlt : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | X ω ≤ -t}) < ⊤ :=
      (lintegral_congr_ae heq.symm).trans_lt hneg
    have hmeas_neg : AEStronglyMeasurable (fun t : ℝ ↦ P.real {ω | X ω ≤ -t})
        (volume.restrict (Set.Ioi 0)) :=
      ((monotone_distorted_tail instIsMonotoneDistortionId P X).measurable.comp
        measurable_neg).aestronglyMeasurable
    have hint_neg : IntegrableOn (fun t : ℝ ↦ P.real {ω | X ω ≤ -t}) (Set.Ioi 0) := by
      refine ⟨hmeas_neg, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have heq_norm : (fun t : ℝ ↦ ENNReal.ofReal ‖P.real {ω | X ω ≤ -t}‖) =
          fun t ↦ ENNReal.ofReal (P.real {ω | X ω ≤ -t}) := by
        ext t; rw [Real.norm_of_nonneg measureReal_nonneg]
      rwa [heq_norm]
    have hint_Ici : IntegrableOn (fun t : ℝ ↦ P.real {ω | X ω ≤ -t}) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_neg
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext t; simp
    have hmap : IntegrableOn (fun x : ℝ ↦ P.real {ω | X ω ≤ x}) (Set.Iic 0)
        (volume.map (fun t : ℝ ↦ -t)) := by
      rw [hme.integrableOn_map_iff, hpre]
      exact hint_Ici
    rwa [Measure.map_neg_eq_self] at hmap
  exact ⟨h1, h2⟩

/-- Choquet distorted expectation of a constant random variable `c` is `c`. -/
theorem distortedExpectation_const {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    distortedExpectation f P (fun _ ↦ c) = c := by
  have hlt : ∀ x < c, f (P.real {ω : Ω | c ≤ x}) = 0 := fun x hx ↦ by
    have hE : {ω : Ω | c ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hx.not_ge h
    simp [hE, hf.map_zero]
  have hge : ∀ x ≥ c, f (P.real {ω : Ω | c ≤ x}) = 1 := fun x hx ↦ by
    have hU : {ω : Ω | c ≤ x} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hx
    simp [hU, hf.map_one]
  rw [distortedExpectation_apply]
  rcases le_or_gt 0 c with hc | hc
  · have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω : Ω | c ≤ x})) =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc 0 c).indicator (fun _ ↦ (1 : ℝ)) x := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [ae_ne_volume c] with x hxne (hx0 : 0 < x)
      by_cases hxc : x ≤ c
      · have hxlt : x < c := lt_of_le_of_ne hxc hxne
        simp [hx0, hxc, hlt x hxlt]
      · have hcx : c ≤ x := le_of_not_ge hxc
        simp [hxc, hge x hcx]
    have h2 : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω : Ω | c ≤ x}) = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_ne_volume c] with x hxne (hx0 : x ≤ 0)
      exact hlt x (lt_of_le_of_ne (hx0.trans hc) hxne)
    rw [h1, h2, sub_zero, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hc, sub_zero]
  · have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω : Ω | c ≤ x})) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx0 : 0 < x) ↦ ?_
      rw [hge x (hc.le.trans hx0.le), sub_self]
    have h2 : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω : Ω | c ≤ x}) =
        ∫ x in Set.Iic (0 : ℝ), (Set.Ioc c 0).indicator (fun _ ↦ (1 : ℝ)) x := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [ae_ne_volume c] with x hxne (hx0 : x ≤ 0)
      by_cases hcx : c < x
      · simp [hcx, hx0, hge x hcx.le]
      · have hxc : x < c := lt_of_le_of_ne (le_of_not_gt hcx) hxne
        simp [hcx, hlt x hxc]
    rw [h1, h2, zero_sub, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hc.le, zero_sub, neg_neg]

private lemma integrableOn_sub_const_Ioi_iff (g : ℝ → ℝ) (c : ℝ) :
    IntegrableOn (fun x ↦ 1 - g (x - c)) (Set.Ioi 0) ↔
      IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi (-c)) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (-c)) volume volume :=
    measurePreserving_add_right volume (-c)
  have hme : MeasurableEmbedding fun x : ℝ ↦ x + (-c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + (-c)) ⁻¹' Set.Ioi (-c) = Set.Ioi 0 := by ext x; simp
  have heq := (hmp.integrableOn_comp_preimage hme (f := fun u ↦ 1 - g u) (s := Set.Ioi (-c))).symm
  rw [hpre] at heq
  simpa only [Function.comp_def, ← sub_eq_add_neg] using heq.symm

private lemma integrableOn_sub_const_Iic_iff (g : ℝ → ℝ) (c : ℝ) :
    IntegrableOn (fun x ↦ g (x - c)) (Set.Iic 0) ↔
      IntegrableOn g (Set.Iic (-c)) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (-c)) volume volume :=
    measurePreserving_add_right volume (-c)
  have hme : MeasurableEmbedding fun x : ℝ ↦ x + (-c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + (-c)) ⁻¹' Set.Iic (-c) = Set.Iic 0 := by ext x; simp
  have heq := (hmp.integrableOn_comp_preimage hme (f := g) (s := Set.Iic (-c))).symm
  rw [hpre] at heq
  simpa only [Function.comp_def, ← sub_eq_add_neg] using heq.symm

private lemma setIntegral_sub_const_Ioi (g : ℝ → ℝ) (c : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g (x - c)) = ∫ u in Set.Ioi (-c), (1 - g u) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (-c)) volume volume :=
    measurePreserving_add_right volume (-c)
  have hme : MeasurableEmbedding fun x : ℝ ↦ x + (-c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + (-c)) ⁻¹' Set.Ioi (-c) = Set.Ioi 0 := by ext x; simp
  have heq := hmp.setIntegral_preimage_emb hme (fun u ↦ 1 - g u) (Set.Ioi (-c))
  rw [hpre] at heq
  simpa only [← sub_eq_add_neg] using heq

private lemma setIntegral_sub_const_Iic (g : ℝ → ℝ) (c : ℝ) :
    ∫ x in Set.Iic (0 : ℝ), g (x - c) = ∫ u in Set.Iic (-c), g u := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (-c)) volume volume :=
    measurePreserving_add_right volume (-c)
  have hme : MeasurableEmbedding fun x : ℝ ↦ x + (-c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + (-c)) ⁻¹' Set.Iic (-c) = Set.Iic 0 := by ext x; simp
  have heq := hmp.setIntegral_preimage_emb hme g (Set.Iic (-c))
  rw [hpre] at heq
  simpa only [← sub_eq_add_neg] using heq

/-- Integrability of a bounded monotone function on `(a, b]`. -/
theorem integrableOn_monotone_bdd_Ioc {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (a b : ℝ) :
    IntegrableOn g (Set.Ioc a b) := by
  have hfin : volume (Set.Ioc a b) < ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  refine IntegrableOn.of_bound hfin hg.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hg0 x)]
  exact hg1 x

/-- Integrability of `1 - g` for a bounded monotone function `g` on `(a, b]`. -/
theorem integrableOn_one_sub_monotone_bdd_Ioc {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (a b : ℝ) :
    IntegrableOn (fun x ↦ 1 - g x) (Set.Ioc a b) := by
  have hfin : volume (Set.Ioc a b) < ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  refine IntegrableOn.of_bound hfin (measurable_const.sub hg.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hg1 x))]
  linarith [hg0 x]

/-- Translation invariance of `IsDistortedIntegrable` under adding a constant. -/
theorem isDistortedIntegrable_add_const {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (c : ℝ) : IsDistortedIntegrable f P (fun ω ↦ X ω + c) ↔ IsDistortedIntegrable f P X := by
  let g : ℝ → ℝ := fun x ↦ f (P.real {ω | X ω ≤ x})
  have hg : Monotone g := monotone_distorted_tail hf P X
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ hf.nonneg ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg1 : ∀ x, g x ≤ 1 := fun _ ↦ hf.le_one ⟨measureReal_nonneg, measureReal_le_one⟩
  have hset : ∀ x : ℝ, {ω | X ω + c ≤ x} = {ω | X ω ≤ x - c} := by
    intro x; ext ω; simp [le_sub_iff_add_le]
  simp only [isDistortedIntegrable_iff, hset]
  have hIoi_sub : IntegrableOn (fun x ↦ 1 - g (x - c)) (Set.Ioi 0) ↔
      IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi (-c)) := integrableOn_sub_const_Ioi_iff g c
  have hIic_sub : IntegrableOn (fun x ↦ g (x - c)) (Set.Iic 0) ↔
      IntegrableOn g (Set.Iic (-c)) := integrableOn_sub_const_Iic_iff g c
  change (IntegrableOn (fun x ↦ 1 - g (x - c)) (Set.Ioi 0) ∧
      IntegrableOn (fun x ↦ g (x - c)) (Set.Iic 0)) ↔
    (IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi 0) ∧ IntegrableOn g (Set.Iic 0))
  rw [hIoi_sub, hIic_sub]
  rcases le_or_gt 0 c with hc | hc
  · have hc0 : -c ≤ 0 := neg_nonpos.mpr hc
    have hIoi : IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi (-c)) ↔
        IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hc0, integrableOn_union]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 (-c) 0, h⟩⟩
    have hIic : IntegrableOn g (Set.Iic (-c)) ↔ IntegrableOn g (Set.Iic 0) := by
      have h' := (integrableOn_union (s := Set.Iic (-c)) (t := Set.Ioc (-c) 0)
        (f := g) (μ := volume)).symm
      rw [Set.Iic_union_Ioc_eq_Iic hc0] at h'
      rw [← h']
      exact ⟨fun h ↦ ⟨h, integrableOn_monotone_bdd_Ioc hg hg0 hg1 (-c) 0⟩, fun h ↦ h.1⟩
    rw [hIoi, hIic]
  · have hc0 : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hIoi : IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi (-c)) ↔
        IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi 0) := by
      have h' := integrableOn_union (s := Set.Ioc 0 (-c)) (t := Set.Ioi (-c))
        (f := fun u ↦ 1 - g u) (μ := volume)
      rw [Set.Ioc_union_Ioi_eq_Ioi hc0] at h'
      rw [h']
      exact ⟨fun h ↦ ⟨integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 0 (-c), h⟩, fun h ↦ h.2⟩
    have hIic : IntegrableOn g (Set.Iic (-c)) ↔ IntegrableOn g (Set.Iic 0) := by
      rw [← Set.Iic_union_Ioc_eq_Iic hc0, integrableOn_union]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, integrableOn_monotone_bdd_Ioc hg hg0 hg1 0 (-c)⟩⟩
    rw [hIoi, hIic]

/-- Translation invariance of `IsDistortedIntegrable` under subtracting a constant. -/
theorem isDistortedIntegrable_sub_const {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (c : ℝ) : IsDistortedIntegrable f P (fun ω ↦ X ω - c) ↔ IsDistortedIntegrable f P X := by
  simpa only [sub_eq_add_neg] using isDistortedIntegrable_add_const hf P X (-c)

/-- Translation equivariance `E_f[X + c] = E_f[X] + c`. -/
theorem distortedExpectation_add_const {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hint : IsDistortedIntegrable f P X) (c : ℝ) :
    distortedExpectation f P (fun ω ↦ X ω + c) = distortedExpectation f P X + c := by
  let g : ℝ → ℝ := fun x ↦ f (P.real {ω | X ω ≤ x})
  have hg : Monotone g := monotone_distorted_tail hf P X
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ hf.nonneg ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg1 : ∀ x, g x ≤ 1 := fun _ ↦ hf.le_one ⟨measureReal_nonneg, measureReal_le_one⟩
  have hset : ∀ x : ℝ, {ω | X ω + c ≤ x} = {ω | X ω ≤ x - c} := by
    intro x; ext ω; simp [le_sub_iff_add_le]
  rw [distortedExpectation_apply, distortedExpectation_apply]
  simp_rw [hset]
  rw [setIntegral_sub_const_Ioi g c, setIntegral_sub_const_Iic g c]
  have h1 : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi 0) := hint.1
  have h2 : IntegrableOn g (Set.Iic 0) := hint.2
  rcases le_or_gt 0 c with hc | hc
  · have hc0 : -c ≤ 0 := neg_nonpos.mpr hc
    have hIoc1 := integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 (-c) 0
    have hIoc2 := integrableOn_monotone_bdd_Ioc hg hg0 hg1 (-c) 0
    have hIic_sub : IntegrableOn g (Set.Iic (-c)) :=
      h2.mono_set (Set.Iic_subset_Iic.mpr hc0)
    have hsplit1 : ∫ u in Set.Ioi (-c), (1 - g u) =
        (∫ u in Set.Ioc (-c) 0, (1 - g u)) + ∫ u in Set.Ioi 0, (1 - g u) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hc0]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc1 h1
    have hsplit2 : ∫ u in Set.Iic 0, g u =
        (∫ u in Set.Iic (-c), g u) + ∫ u in Set.Ioc (-c) 0, g u := by
      rw [← Set.Iic_union_Ioc_eq_Iic hc0]
      exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hIic_sub hIoc2
    have hsum : (∫ u in Set.Ioc (-c) 0, (1 - g u)) + ∫ u in Set.Ioc (-c) 0, g u = c := by
      rw [← integral_add hIoc1 hIoc2]
      simp only [sub_add_cancel, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hc0, sub_neg_eq_add, zero_add]
    linarith
  · have hc0 : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hIoc1 := integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 0 (-c)
    have hIoc2 := integrableOn_monotone_bdd_Ioc hg hg0 hg1 0 (-c)
    have hIoi_sub : IntegrableOn (fun u ↦ 1 - g u) (Set.Ioi (-c)) :=
      h1.mono_set (Set.Ioi_subset_Ioi hc0)
    have hsplit1 : ∫ u in Set.Ioi 0, (1 - g u) =
        (∫ u in Set.Ioc 0 (-c), (1 - g u)) + ∫ u in Set.Ioi (-c), (1 - g u) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hc0]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc1 hIoi_sub
    have hsplit2 : ∫ u in Set.Iic (-c), g u =
        (∫ u in Set.Iic 0, g u) + ∫ u in Set.Ioc 0 (-c), g u := by
      rw [← Set.Iic_union_Ioc_eq_Iic hc0]
      exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h2 hIoc2
    have hsum : (∫ u in Set.Ioc 0 (-c), (1 - g u)) + ∫ u in Set.Ioc 0 (-c), g u = -c := by
      rw [← integral_add hIoc1 hIoc2]
      simp only [sub_add_cancel, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hc0, sub_zero]
    linarith

/-- Translation equivariance `E_f[X - c] = E_f[X] - c`. -/
theorem distortedExpectation_sub_const {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hint : IsDistortedIntegrable f P X) (c : ℝ) :
    distortedExpectation f P (fun ω ↦ X ω - c) = distortedExpectation f P X - c := by
  simpa only [sub_eq_add_neg] using distortedExpectation_add_const hf P hint (-c)

/-- Positive homogeneity of `IsDistortedIntegrable` under scaling by `c ≥ 0`. -/
theorem isDistortedIntegrable_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hint : IsDistortedIntegrable f P X) {c : ℝ} (hc : 0 ≤ c) :
    IsDistortedIntegrable f P (fun ω ↦ c * X ω) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using hf.isDistortedIntegrable_of_memLp_top (MemLp.zero (p := ⊤) (μ := P))
  have hme : MeasurableEmbedding (fun u : ℝ ↦ c * u) :=
    (Homeomorph.mulLeft₀ c hc_pos.ne').isClosedEmbedding.measurableEmbedding
  have hpre1 : (fun u : ℝ ↦ c * u) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp [mul_pos_iff_of_pos_left hc_pos]
  have hpre2 : (fun u : ℝ ↦ c * u) ⁻¹' Set.Iic 0 = Set.Iic 0 := by
    ext u; simp [mul_nonpos_iff, hc_pos.not_ge, hc_pos.le]
  have hset : ∀ x : ℝ, {ω | c * X ω ≤ x} = {ω | X ω ≤ x / c} := by
    intro x; ext ω; simp [le_div_iff₀ hc_pos, mul_comm]
  have h1 : IntegrableOn (fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c})) (Set.Ioi 0) := by
    have hmap := hme.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c})) (s := Set.Ioi 0)
    rw [Real.map_volume_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos), hpre1] at hmap
    have h1' : IntegrableOn (fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c})) (Set.Ioi 0)
        (ENNReal.ofReal c⁻¹ • volume) := by
      refine hmap.mpr ?_
      have hcongr : (fun u ↦ 1 - f (P.real {ω | X ω ≤ (c * u) / c})) =
          fun u ↦ 1 - f (P.real {ω | X ω ≤ u}) := by
        ext u; simp [mul_div_cancel_left₀ u hc_pos.ne']
      change Integrable (fun u ↦ 1 - f (P.real {ω | X ω ≤ (c * u) / c}))
        (volume.restrict (Set.Ioi 0))
      rw [hcongr]
      exact hint.1
    change Integrable (fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c})) (volume.restrict (Set.Ioi 0))
    have h1'' : Integrable (fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c}))
        (ENNReal.ofReal c • ((ENNReal.ofReal c⁻¹ • volume).restrict (Set.Ioi 0))) :=
      h1'.smul_measure ENNReal.ofReal_ne_top
    rwa [← Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul] at h1''
  have h2 : IntegrableOn (fun x ↦ f (P.real {ω | X ω ≤ x / c})) (Set.Iic 0) := by
    have hmap := hme.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ f (P.real {ω | X ω ≤ x / c})) (s := Set.Iic 0)
    rw [Real.map_volume_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos), hpre2] at hmap
    have h2' : IntegrableOn (fun x ↦ f (P.real {ω | X ω ≤ x / c})) (Set.Iic 0)
        (ENNReal.ofReal c⁻¹ • volume) := by
      refine hmap.mpr ?_
      have hcongr : (fun u ↦ f (P.real {ω | X ω ≤ (c * u) / c})) =
          fun u ↦ f (P.real {ω | X ω ≤ u}) := by
        ext u; simp [mul_div_cancel_left₀ u hc_pos.ne']
      change Integrable (fun u ↦ f (P.real {ω | X ω ≤ (c * u) / c}))
        (volume.restrict (Set.Iic 0))
      rw [hcongr]
      exact hint.2
    change Integrable (fun x ↦ f (P.real {ω | X ω ≤ x / c})) (volume.restrict (Set.Iic 0))
    have h2'' : Integrable (fun x ↦ f (P.real {ω | X ω ≤ x / c}))
        (ENNReal.ofReal c • ((ENNReal.ofReal c⁻¹ • volume).restrict (Set.Iic 0))) :=
      h2'.smul_measure ENNReal.ofReal_ne_top
    rwa [← Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul] at h2''
  refine ⟨?_, ?_⟩ <;> simpa only [hset] using ‹_›

/-- Positive homogeneity `E_f[c * X] = c * E_f[X]` for `c ≥ 0`. -/
theorem distortedExpectation_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (c : ℝ) (hc : 0 ≤ c) :
    distortedExpectation f P (fun ω ↦ c * X ω) = c * distortedExpectation f P X := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [distortedExpectation_const hf P 0]
  have hme : MeasurableEmbedding (fun u : ℝ ↦ c * u) :=
    (Homeomorph.mulLeft₀ c hc_pos.ne').isClosedEmbedding.measurableEmbedding
  have hpre1 : (fun u : ℝ ↦ c * u) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp [mul_pos_iff_of_pos_left hc_pos]
  have hpre2 : (fun u : ℝ ↦ c * u) ⁻¹' Set.Iic 0 = Set.Iic 0 := by
    ext u; simp [mul_nonpos_iff, hc_pos.not_ge, hc_pos.le]
  have hset : ∀ x : ℝ, {ω | c * X ω ≤ x} = {ω | X ω ≤ x / c} := by
    intro x; ext ω; simp [le_div_iff₀ hc_pos, mul_comm]
  have h_pos : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | X ω ≤ x / c})) =
      c * ∫ u in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | X ω ≤ u})) := by
    have hm := hme.setIntegral_map (μ := volume) (fun x ↦ 1 - f (P.real {ω | X ω ≤ x / c}))
      (Set.Ioi 0)
    rw [Real.map_volume_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos), hpre1,
      Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le)] at hm
    have heq : (fun u ↦ 1 - f (P.real {ω | X ω ≤ (c * u) / c})) =
        fun u ↦ 1 - f (P.real {ω | X ω ≤ u}) := by
      ext u; simp [mul_div_cancel_left₀ u hc_pos.ne']
    simp_rw [heq, smul_eq_mul] at hm
    have hm' := congrArg (c * ·) hm
    simpa only [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] using hm'
  have h_neg : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | X ω ≤ x / c}) =
      c * ∫ u in Set.Iic (0 : ℝ), f (P.real {ω | X ω ≤ u}) := by
    have hm := hme.setIntegral_map (μ := volume) (fun x ↦ f (P.real {ω | X ω ≤ x / c}))
      (Set.Iic 0)
    rw [Real.map_volume_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos), hpre2,
      Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le)] at hm
    have heq : (fun u ↦ f (P.real {ω | X ω ≤ (c * u) / c})) =
        fun u ↦ f (P.real {ω | X ω ≤ u}) := by
      ext u; simp [mul_div_cancel_left₀ u hc_pos.ne']
    simp_rw [heq, smul_eq_mul] at hm
    have hm' := congrArg (c * ·) hm
    simpa only [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] using hm'
  rw [distortedExpectation_apply, distortedExpectation_apply]
  simp_rw [hset]
  rw [h_pos, h_neg, mul_sub]

private lemma ae_measureReal_lt_eq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} : ∀ᵐ u ∂volume, P.real {ω | X ω < u} = P.real {ω | X ω ≤ u} := by
  have hcount : {u : ℝ | P {ω | -u ≤ -X ω} ≠ P {ω | -u < -X ω}}.Countable := by
    refine (countable_meas_le_ne_meas_lt P (fun ω ↦ -X ω)).preimage_of_injOn
      (fun a _ b _ h ↦ by linarith)
  filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with u hu
  have hset1 : {ω | -u ≤ -X ω} = {ω | X ω ≤ u} := by ext ω; simp
  have hset2 : {ω | -u < -X ω} = {ω | X ω < u} := by ext ω; simp
  have heq : P {ω | X ω ≤ u} = P {ω | X ω < u} := by simpa [hset1, hset2] using hu
  rw [measureReal_def, measureReal_def, heq]

private lemma ae_neg_le_prob_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    ∀ᵐ u ∂volume, P.real {ω | -X ω ≤ -u} = 1 - P.real {ω | X ω ≤ u} := by
  filter_upwards [ae_measureReal_lt_eq_le P] with u hu
  have hset : {ω | -X ω ≤ -u} = (X ⁻¹' Set.Iio u)ᶜ := by
    ext ω; simp [Set.mem_preimage, Set.mem_Iio]
  rw [hset, probReal_compl_eq_one_sub₀ (hX.nullMeasurable measurableSet_Iio)]
  change 1 - P.real {ω | X ω < u} = 1 - P.real {ω | X ω ≤ u}
  rw [hu]

/-- Equivalence of `IsDistortedIntegrable` under negation and dual distortion. -/
theorem isDistortedIntegrable_neg_iff_dualDistortion {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsDistortedIntegrable f P (-X) ↔
      IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P X := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hme : MeasurableEmbedding fun u : ℝ ↦ -u :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre1 : (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext u; simp
  have hpre2 : (fun u : ℝ ↦ -u) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext u; simp
  have h1 : IntegrableOn (fun x ↦ 1 - f (P.real {ω | (-X) ω ≤ x})) (Set.Ioi 0) ↔
      IntegrableOn (fun u ↦ ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u}))
        (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio'
      (μ := volume) (f := fun u ↦ ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u}))
      (b := (0 : ℝ)) (by rw [measure_singleton]; exact ENNReal.zero_ne_top)]
    have hcomp := (hmp.integrableOn_comp_preimage hme (s := Set.Ioi 0)
      (f := fun x ↦ 1 - f (P.real {ω | (-X) ω ≤ x}))).symm
    rw [hpre1] at hcomp
    rw [hcomp]
    refine integrableOn_congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio,
      ae_restrict_of_ae (ae_neg_le_prob_eq_one_sub P hX)] with u _ hu
    simp only [Function.comp_apply, Pi.neg_apply, ProbabilityTheory.dualDistortion_apply, hu]
  have h2 : IntegrableOn (fun x ↦ f (P.real {ω | (-X) ω ≤ x})) (Set.Iic 0) ↔
      IntegrableOn (fun u ↦ 1 - ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u}))
        (Set.Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi'
      (μ := volume) (f := fun u ↦ 1 - ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u}))
      (b := (0 : ℝ)) (by rw [measure_singleton]; exact ENNReal.zero_ne_top)]
    have hcomp := (hmp.integrableOn_comp_preimage hme (s := Set.Iic 0)
      (f := fun x ↦ f (P.real {ω | (-X) ω ≤ x}))).symm
    rw [hpre2] at hcomp
    rw [hcomp]
    refine integrableOn_congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae (ae_neg_le_prob_eq_one_sub P hX)] with u _ hu
    simp only [Function.comp_apply, Pi.neg_apply, ProbabilityTheory.dualDistortion_apply, hu,
      sub_sub_cancel]
  rw [isDistortedIntegrable_iff, isDistortedIntegrable_iff, h1, h2, and_comm]

/-- Reflection / dual-distortion identity `-E_f[-X] = E_{\hat f}[X]`. -/
theorem neg_distortedExpectation_neg_eq_dualDistortion {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    -distortedExpectation f P (-X) =
      distortedExpectation (ProbabilityTheory.dualDistortion f) P X := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | (-X) ω ≤ x})) =
      ∫ u in Set.Iic (0 : ℝ), ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u}) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ 1 - f (P.real {ω | (-X) ω ≤ x}))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [ae_neg_le_prob_eq_one_sub P hX] with u hu _
    change 1 - f (P.real {ω | -X ω ≤ -u}) =
      ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u})
    simp only [ProbabilityTheory.dualDistortion_apply, hu]
  have h2 : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | (-X) ω ≤ x}) =
      ∫ u in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u})) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ f (P.real {ω | (-X) ω ≤ x}))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [ae_neg_le_prob_eq_one_sub P hX] with u hu _
    change f (P.real {ω | -X ω ≤ -u}) =
      1 - ProbabilityTheory.dualDistortion f (P.real {ω | X ω ≤ u})
    simp only [ProbabilityTheory.dualDistortion_apply, hu, sub_sub_cancel]
  rw [distortedExpectation_apply, distortedExpectation_apply, h1, h2]
  ring

/-- Antitonicity of `distortedExpectation` in the distortion function: if `f₁ ≤ f₂` on `[0, 1]`,
then `E_{f₂}[X] ≤ E_{f₁}[X]`. -/
theorem distortedExpectation_le_of_le_on_Icc {Ω : Type*} [MeasurableSpace Ω]
    {f₁ f₂ : ℝ → ℝ} (h_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, f₁ u ≤ f₂ u) (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hint₁ : IsDistortedIntegrable f₁ P X)
    (hint₂ : IsDistortedIntegrable f₂ P X) :
    distortedExpectation f₂ P X ≤ distortedExpectation f₁ P X := by
  have h_pos : ∫ x in Set.Ioi (0 : ℝ), (1 - f₂ (P.real {ω | X ω ≤ x})) ≤
      ∫ x in Set.Ioi (0 : ℝ), (1 - f₁ (P.real {ω | X ω ≤ x})) :=
    setIntegral_mono_on hint₂.1 hint₁.1 measurableSet_Ioi fun x _ ↦
      sub_le_sub_left (h_le _ ⟨measureReal_nonneg, measureReal_le_one⟩) 1
  have h_neg : ∫ x in Set.Iic (0 : ℝ), f₁ (P.real {ω | X ω ≤ x}) ≤
      ∫ x in Set.Iic (0 : ℝ), f₂ (P.real {ω | X ω ≤ x}) :=
    setIntegral_mono_on hint₁.2 hint₂.2 measurableSet_Iic fun x _ ↦
      h_le _ ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [distortedExpectation_apply, distortedExpectation_apply]
  linarith

end ChoquetExpectation

end Papers.arxiv_2406_16373
