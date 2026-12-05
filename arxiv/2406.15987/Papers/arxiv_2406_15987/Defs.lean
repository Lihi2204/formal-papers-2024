module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Topology.MetricSpace.Isometry

/-!
# Generalized Measures of Population Synchrony: Core Definitions

Core definitions from Section 2 (`\label{sec:defining}`, Definition 1 `\label{def:asynchrony}`) of
Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of
Population Synchrony* (`arXiv:2406.15987v1`).

## Main declarations

- `Papers.arxiv_2406_15987.frechetVariance`: the Fréchet (generalized) variance
  $\mathrm{Var}_{(M, d)}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2\, d\pi(x)$.
- `Papers.arxiv_2406_15987.syncNormConst`: the synchrony normalization constant
  $\nu_{(M, d)} = \sup_{\pi' \in \mathcal{P}(M)} \mathrm{Var}_{(M, d)}(\pi')^{1/2}$
  (Eq. `\eqref{eq:norm_const}`).
- `Papers.arxiv_2406_15987.populationSynchrony`: the population synchrony functional
  $F_{(M, d)}(\pi) = 1 - \mathrm{Var}_{(M, d)}(\pi)^{1/2} / \nu_{(M, d)}$ for spaces with at least
  two points, and $F_{(\{x\}, 0)}(\pi) = 1$ on singletons (Eq. `\eqref{eq:synchrony}`).
- `Papers.arxiv_2406_15987.populationAsynchrony`: the population asynchrony
  $1 - F_{(M, d)}(\pi)$.
- Equivalence with the Wasserstein-2 distance to Dirac masses
  (`frechetVariance_eq_iInf_wassersteinEDist_sq`,
  `populationSynchrony_eq_one_sub_iInf_wassersteinEDist`), existence of Fréchet barycenters on
  compact metric spaces (`exists_frechetBarycenter`), positivity of $\nu_{(M, d)}$ on nontrivial
  compact metric spaces (`syncNormConst_pos_of_nontrivial`), and invariance under surjective
  isometries (`populationSynchrony_map_isometryEquiv`).

## Source correspondence

- Definition 1:
  `frechetVariance`, `syncNormConst`, `populationSynchrony`, `populationAsynchrony`.
- Section 2 remarks (lines 267–276): `syncNormConst_pos_of_nontrivial`,
  `populationSynchrony_eq_one_of_subsingleton`, `exists_frechetBarycenter`,
  `isFrechetBarycenter_two_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_15987

section Variance

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- The Fréchet (or generalized) variance of a measure `μ` on a pseudometric space `(M, d)`:
$$\mathrm{Var}_{(M, d)}(\mu) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2\, d\mu(x).$$ -/
def frechetVariance (μ : Measure M) : ℝ :=
  ⨅ α : M, ∫ x, dist x α ^ 2 ∂μ

/-- Definitional unfolding of `frechetVariance`. -/
theorem frechetVariance_def (μ : Measure M) :
    frechetVariance μ = ⨅ α : M, ∫ x, dist x α ^ 2 ∂μ := by
  rfl

/-- The Fréchet variance is always nonnegative. -/
theorem frechetVariance_nonneg (μ : Measure M) : 0 ≤ frechetVariance μ :=
  Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The Fréchet variance is bounded above by the squared-distance integral about any point `α`. -/
theorem frechetVariance_le_integral (μ : Measure M) (α : M) :
    frechetVariance μ ≤ ∫ x, dist x α ^ 2 ∂μ :=
  have : Nonempty M := ⟨α⟩
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩ α

/-- On a compact pseudometric space, `x ↦ dist x α ^ 2` is integrable against every finite
Borel measure. -/
theorem integrable_dist_sq [CompactSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (α : M) :
    Integrable (fun x ↦ dist x α ^ 2) μ := by
  have hcont : Continuous fun x : M ↦ dist x α ^ 2 :=
    (continuous_id.dist continuous_const).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- On a compact pseudometric space, the expected squared distance `α ↦ ∫ x, dist x α ^ 2 ∂μ`
is continuous in the center `α`. -/
theorem continuous_integral_dist_sq [CompactSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] :
    Continuous fun α : M ↦ ∫ x, dist x α ^ 2 ∂μ := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact continuous_iff_continuousAt.2 fun x ↦ False.elim (hE.false x)
  · rw [Metric.continuous_iff]
    intro α ε hε
    let D := Metric.diam (Set.univ : Set M)
    have hD : 0 ≤ D := Metric.diam_nonneg
    let C := 2 * D + 1
    have hC : 0 < C := by positivity
    refine ⟨ε / (C * ((μ Set.univ).toReal + 1)), div_pos hε (by positivity), fun β hβα ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (integrable_dist_sq μ β) (integrable_dist_sq μ α)]
    have hpt : ∀ x : M, |dist x β ^ 2 - dist x α ^ 2| ≤ C * dist β α := fun x ↦ by
      have h1 : |dist x β - dist x α| ≤ dist β α := by
        simpa [dist_comm] using abs_dist_sub_le β α x
      have h2 : dist x β + dist x α ≤ 2 * D := by
        have hb : dist x β ≤ D := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
          (Set.mem_univ x) (Set.mem_univ β)
        have ha : dist x α ≤ D := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
          (Set.mem_univ x) (Set.mem_univ α)
        linarith
      have hnn : 0 ≤ dist x β + dist x α := add_nonneg dist_nonneg dist_nonneg
      calc |dist x β ^ 2 - dist x α ^ 2|
          = (dist x β + dist x α) * |dist x β - dist x α| := by
            rw [sq_sub_sq, abs_mul, abs_of_nonneg hnn]
        _ ≤ (2 * D) * dist β α := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ ≤ C * dist β α := by nlinarith [dist_nonneg (x := β) (y := α)]
    calc |∫ x, (dist x β ^ 2 - dist x α ^ 2) ∂μ|
        ≤ ∫ x, |dist x β ^ 2 - dist x α ^ 2| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, C * dist β α ∂μ := by
          refine integral_mono ((integrable_dist_sq μ β).sub (integrable_dist_sq μ α)).norm
            (integrable_const _) hpt
      _ = (C * dist β α) * (μ Set.univ).toReal := by
          simp [Measure.real, mul_comm]
      _ ≤ (C * (ε / (C * ((μ Set.univ).toReal + 1)))) * (μ Set.univ).toReal := by
          have hμpos : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
          have hmul : C * dist β α ≤ C * (ε / (C * ((μ Set.univ).toReal + 1))) :=
            mul_le_mul_of_nonneg_left hβα.le hC.le
          exact mul_le_mul_of_nonneg_right hmul hμpos
      _ < ε := by
          have hμpos : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
          have hden : 0 < C * ((μ Set.univ).toReal + 1) := by positivity
          rw [mul_comm C _, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
          have hfrac : C * (μ Set.univ).toReal / (C * ((μ Set.univ).toReal + 1)) < 1 := by
            rw [div_lt_one hden]
            nlinarith
          nlinarith

/-- On a nonempty compact pseudometric space, every finite Borel measure admits a Fréchet
barycenter achieving the infimum in `frechetVariance`. -/
theorem exists_frechetBarycenter [CompactSpace M] [Nonempty M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] :
    ∃ α : M, frechetVariance μ = ∫ x, dist x α ^ 2 ∂μ := by
  obtain ⟨α, -, hα⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_integral_dist_sq μ).continuousOn
  refine ⟨α, le_antisymm (frechetVariance_le_integral μ α) ?_⟩
  exact le_ciInf fun β ↦ hα (Set.mem_univ β)

/-- On a compact pseudometric space, `frechetVariance` is bounded above by the squared diameter
of the space for any probability measure. -/
theorem frechetVariance_le_diam_sq [CompactSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] :
    frechetVariance μ ≤ Metric.diam (Set.univ : Set M) ^ 2 := by
  have hne : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨α, hα⟩ := exists_frechetBarycenter μ
  rw [hα]
  calc ∫ x, dist x α ^ 2 ∂μ
      ≤ ∫ _, Metric.diam (Set.univ : Set M) ^ 2 ∂μ := by
        refine integral_mono (integrable_dist_sq μ α) (integrable_const _) fun x ↦ ?_
        have hd : dist x α ≤ Metric.diam (Set.univ : Set M) :=
          Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
            (Set.mem_univ x) (Set.mem_univ α)
        exact pow_le_pow_left₀ dist_nonneg hd 2
    _ = Metric.diam (Set.univ : Set M) ^ 2 := by simp

end Variance

section WassersteinBridge

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

/-- The squared `2`-Wasserstein distance between a probability measure `μ` and a Dirac mass
`δ_α` equals the expected squared distance `∫ x, dist x α ^ 2 ∂μ` whenever the latter is
integrable. -/
theorem wassersteinEDist_two_dirac_sq (μ : Measure M) [IsProbabilityMeasure μ] (α : M)
    (hInt : Integrable (fun x ↦ dist x α ^ 2) μ) :
    TauCeti.wassersteinEDist 2 μ (Measure.dirac α) ^ 2 =
      ENNReal.ofReal (∫ x, dist x α ^ 2 ∂μ) := by
  have hsec : Measurable fun x : M ↦ edist x α :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist, ← ENNReal.rpow_two,
    ← ENNReal.toReal_ofNat (n := 2),
    TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.coe_ne_top hsec.aemeasurable,
    ENNReal.toReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]

/-- The real-valued `2`-Wasserstein distance between `μ` and `δ_α` equals the square root of
`∫ x, dist x α ^ 2 ∂μ`. -/
theorem toReal_wassersteinEDist_two_dirac (μ : Measure M) [IsProbabilityMeasure μ] (α : M)
    (hInt : Integrable (fun x ↦ dist x α ^ 2) μ) :
    (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal =
      Real.sqrt (∫ x, dist x α ^ 2 ∂μ) := by
  have h := wassersteinEDist_two_dirac_sq μ α hInt
  have hfin : TauCeti.wassersteinEDist 2 μ (Measure.dirac α) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_pow two_ne_zero] at h
    exact ENNReal.top_ne_ofReal h
  have hsq : (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal ^ 2 =
      ∫ x, dist x α ^ 2 ∂μ := by
    rw [← ENNReal.toReal_pow, h, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- On a compact Borel pseudometric space, the Fréchet variance equals the infimum of squared
`2`-Wasserstein distances to Dirac masses (Eq. `\eqref{eq:synchrony}`). -/
theorem frechetVariance_eq_iInf_wassersteinEDist_sq [CompactSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] :
    frechetVariance μ = ⨅ α : M, (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal ^ 2 := by
  rw [frechetVariance_def]
  refine iInf_congr fun α ↦ ?_
  rw [toReal_wassersteinEDist_two_dirac μ α (integrable_dist_sq μ α),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- On a compact Borel pseudometric space, the square root of the Fréchet variance equals the
infimum of `2`-Wasserstein distances to Dirac masses. -/
theorem sqrt_frechetVariance_eq_iInf_wassersteinEDist [CompactSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] :
    Real.sqrt (frechetVariance μ) =
      ⨅ α : M, (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal := by
  have hne : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨α₀, hα₀⟩ := exists_frechetBarycenter μ
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun α ↦ ?_
    rw [toReal_wassersteinEDist_two_dirac μ α (integrable_dist_sq μ α)]
    exact Real.sqrt_le_sqrt (frechetVariance_le_integral μ α)
  · rw [hα₀, ← toReal_wassersteinEDist_two_dirac μ α₀ (integrable_dist_sq μ α₀)]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ ENNReal.toReal_nonneg⟩ α₀

/-- On a compact Borel pseudometric space, `TauCeti.IsFrechetBarycenter 2 μ α` holds if and only
if `α` minimizes `∫ x, dist x α ^ 2 ∂μ`. -/
theorem isFrechetBarycenter_two_iff [CompactSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] (α : M) :
    TauCeti.IsFrechetBarycenter 2 μ α ↔ frechetVariance μ = ∫ x, dist x α ^ 2 ∂μ := by
  have hm : ∀ z : M, AEMeasurable (fun y : M ↦ edist z y) μ := fun z ↦
    (measurable_edist.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hrad (z : M) :
      TauCeti.frechetRadius 2 μ z = TauCeti.wassersteinEDist 2 μ (Measure.dirac z) := by
    rw [TauCeti.frechetRadius_def, TauCeti.wassersteinEDist_dirac_right measurable_edist]
    exact eLpNorm_congr_ae (.of_forall fun y ↦ edist_comm z y)
  have hfin (z : M) : TauCeti.frechetRadius 2 μ z ≠ ⊤ := by
    rw [hrad z]
    intro htop
    have h := wassersteinEDist_two_dirac_sq μ z (integrable_dist_sq μ z)
    rw [htop, ENNReal.top_pow two_ne_zero] at h
    exact ENNReal.top_ne_ofReal h
  have hpow (z : M) : TauCeti.frechetPower 2 μ z = ENNReal.ofReal (∫ x, dist x z ^ 2 ∂μ) := by
    rw [← TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.coe_ne_top (hm z),
      hrad z, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact wassersteinEDist_two_dirac_sq μ z (integrable_dist_sq μ z)
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.coe_ne_top hm]
  simp only [hpow]
  have hne : Nonempty M := ⟨α⟩
  constructor
  · rintro ⟨_, h⟩
    refine le_antisymm (frechetVariance_le_integral μ α) (le_ciInf fun β ↦ ?_)
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 (h β)
  · intro h
    refine ⟨hfin α, fun β ↦ ?_⟩
    exact ENNReal.ofReal_le_ofReal (h ▸ frechetVariance_le_integral μ β)

end WassersteinBridge

section NormalizationAndSynchrony

variable (M : Type*) [PseudoMetricSpace M] [MeasurableSpace M]

/-- The synchrony normalization constant of a pseudometric space `(M, d)`:
$$\nu_{(M, d)} = \sup_{\pi' \in \mathcal{P}(M)} \mathrm{Var}_{(M, d)}(\pi')^{1/2}$$
(Eq. `\eqref{eq:norm_const}`). -/
def syncNormConst : ℝ :=
  ⨆ π : ProbabilityMeasure M, Real.sqrt (frechetVariance (π : Measure M))

variable {M}

/-- Definitional unfolding of `syncNormConst`. -/
theorem syncNormConst_def :
    syncNormConst M = ⨆ π : ProbabilityMeasure M, Real.sqrt (frechetVariance (π : Measure M)) := by
  rfl

/-- The synchrony normalization constant is always nonnegative. -/
theorem syncNormConst_nonneg : 0 ≤ syncNormConst M :=
  Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- On a compact pseudometric space, the set of square-root Fréchet variances of probability
measures is bounded above by the diameter of the space. -/
theorem bddAbove_sqrt_frechetVariance [CompactSpace M] [OpensMeasurableSpace M] :
    BddAbove
      (Set.range fun π : ProbabilityMeasure M ↦ Real.sqrt (frechetVariance (π : Measure M))) := by
  refine ⟨Metric.diam (Set.univ : Set M), Set.forall_mem_range.2 fun π ↦ ?_⟩
  exact Real.sqrt_le_iff.2 ⟨Metric.diam_nonneg, frechetVariance_le_diam_sq (π : Measure M)⟩

/-- On a compact pseudometric space, `Real.sqrt (frechetVariance π) ≤ syncNormConst M` for every
probability measure `π`. -/
theorem sqrt_frechetVariance_le_syncNormConst [CompactSpace M] [OpensMeasurableSpace M]
    (π : ProbabilityMeasure M) :
    Real.sqrt (frechetVariance (π : Measure M)) ≤ syncNormConst M :=
  le_ciSup bddAbove_sqrt_frechetVariance π

/-- On a compact pseudometric space, `frechetVariance π ≤ syncNormConst M ^ 2` for every
probability measure `π`. -/
theorem frechetVariance_le_syncNormConst_sq [CompactSpace M] [OpensMeasurableSpace M]
    (π : ProbabilityMeasure M) :
    frechetVariance (π : Measure M) ≤ syncNormConst M ^ 2 := by
  have h := sqrt_frechetVariance_le_syncNormConst π
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (frechetVariance_nonneg (π : Measure M))] at hsq

/-- On a nonempty compact pseudometric space, `syncNormConst M ^ 2` equals the supremum of
`frechetVariance` over all probability measures. -/
theorem syncNormConst_sq_eq_iSup_frechetVariance [CompactSpace M] [Nonempty M]
    [OpensMeasurableSpace M] :
    syncNormConst M ^ 2 = ⨆ π : ProbabilityMeasure M, frechetVariance (π : Measure M) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hne : Nonempty (ProbabilityMeasure M) := ⟨⟨Measure.dirac x₀, inferInstance⟩⟩
  have hbdd :
      BddAbove (Set.range fun π : ProbabilityMeasure M ↦ frechetVariance (π : Measure M)) :=
    ⟨Metric.diam (Set.univ : Set M) ^ 2, Set.forall_mem_range.2 fun π ↦
      frechetVariance_le_diam_sq (π : Measure M)⟩
  refine le_antisymm ?_ ?_
  · have hsup : syncNormConst M ≤
        Real.sqrt (⨆ π : ProbabilityMeasure M, frechetVariance (π : Measure M)) :=
      ciSup_le fun π ↦ Real.sqrt_le_sqrt (le_ciSup hbdd π)
    have hsq := pow_le_pow_left₀ syncNormConst_nonneg hsup 2
    have hsq' : Real.sqrt (⨆ π : ProbabilityMeasure M, frechetVariance (π : Measure M)) ^ 2 =
        ⨆ π : ProbabilityMeasure M, frechetVariance (π : Measure M) :=
      Real.sq_sqrt (Real.iSup_nonneg fun π ↦ frechetVariance_nonneg (π : Measure M))
    exact hsq.trans_eq hsq'
  · exact ciSup_le fun π ↦ frechetVariance_le_syncNormConst_sq π

/-- On a subsingleton space, `syncNormConst M = 0`. -/
theorem syncNormConst_eq_zero_of_subsingleton [Subsingleton M] :
    syncNormConst M = 0 := by
  rw [syncNormConst_def]
  have hzero : ∀ π : ProbabilityMeasure M, Real.sqrt (frechetVariance (π : Measure M)) = 0 := by
    intro π
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (π : Measure M)
    have : Nonempty M := ⟨x₀⟩
    have heq : (fun x : M ↦ dist x x₀ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x
      rw [Subsingleton.elim x x₀, dist_self]
      norm_num
    have hvar : frechetVariance (π : Measure M) = 0 := by
      refine le_antisymm ?_ (frechetVariance_nonneg _)
      calc frechetVariance (π : Measure M)
          ≤ ∫ x, dist x x₀ ^ 2 ∂(π : Measure M) := frechetVariance_le_integral (π : Measure M) x₀
        _ = 0 := by simp [heq]
    simp [hvar]
  simp [hzero]

/-- On a compact metric space containing at least two points (`Nontrivial M`), the synchrony
normalization constant is strictly positive (`ν_{(M, d)} > 0`). -/
theorem syncNormConst_pos_of_nontrivial {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] [Nontrivial N] :
    0 < syncNormConst N := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne N
  have hd : 0 < dist x y := dist_pos.2 hxy
  let μ : Measure N := (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply', MeasurableSet.univ,
      Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let π : ProbabilityMeasure N := ⟨μ, hprob⟩
  have hvar : dist x y ^ 2 / 4 ≤ frechetVariance (π : Measure N) := by
    refine le_ciInf fun α ↦ ?_
    have hint :
        ∫ z, dist z α ^ 2 ∂μ = (1 / 2 : ℝ) * dist x α ^ 2 + (1 / 2 : ℝ) * dist y α ^ 2 := by
      have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := ⟨by simp⟩
      have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac y) := ⟨by simp⟩
      have hcont : Continuous fun z : N ↦ dist z α ^ 2 :=
        (continuous_id.dist continuous_const).pow 2
      have hi1 : Integrable (fun z : N ↦ dist z α ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun z : N ↦ dist z α ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac y) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ z, dist z α ^ 2 ∂
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y) = _
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      norm_num
    change dist x y ^ 2 / 4 ≤ ∫ z, dist z α ^ 2 ∂μ
    rw [hint]
    have htri : dist x y ≤ dist x α + dist y α := by
      simpa [dist_comm α y] using dist_triangle x α y
    have hsq : dist x y ^ 2 ≤ (dist x α + dist y α) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [sq_nonneg (dist x α - dist y α)]
  have hsqrt : dist x y / 2 ≤ Real.sqrt (frechetVariance (π : Measure N)) := by
    have h1 := Real.sqrt_le_sqrt hvar
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (dist x y ^ 2 / 4) = dist x y / 2 := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg, h4]
    linarith
  exact lt_of_lt_of_le (half_pos hd) (hsqrt.trans (sqrt_frechetVariance_le_syncNormConst π))

/-- On a compact metric space, `0 < syncNormConst N` if and only if `N` has at least two points
(`Nontrivial N`). -/
theorem syncNormConst_pos_iff {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] :
    0 < syncNormConst N ↔ Nontrivial N := by
  refine ⟨fun hpos ↦ ?_, fun _ ↦ syncNormConst_pos_of_nontrivial⟩
  rcases isEmpty_or_nonempty N with hE | hNE
  · have hemp : IsEmpty (ProbabilityMeasure N) :=
      ⟨fun π ↦ hE.false (nonempty_of_isProbabilityMeasure (π : Measure N)).some⟩
    rw [syncNormConst_def, iSup_of_empty'] at hpos
    simp at hpos
  · by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    linarith [syncNormConst_eq_zero_of_subsingleton (M := N)]

/-- On a compact metric space containing at least two points, `syncNormConst N ≠ 0`. -/
theorem syncNormConst_ne_zero_of_nontrivial {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] [Nontrivial N] :
    syncNormConst N ≠ 0 :=
  syncNormConst_pos_of_nontrivial.ne'

/-- The **population synchrony** of a measure `μ` on a pseudometric space `(M, d)`:
$$F_{(M, d)}(\mu) = 1 - \frac{\mathrm{Var}_{(M, d)}(\mu)^{1/2}}{\nu_{(M, d)}}$$
when $\nu_{(M, d)} > 0$, and $F_{(\{x\}, 0)}(\mu) = 1$ on singletons (Definition 1,
Eq. `\eqref{eq:synchrony}`). -/
def populationSynchrony (μ : Measure M) : ℝ :=
  if syncNormConst M = 0 then 1 else 1 - Real.sqrt (frechetVariance μ) / syncNormConst M

/-- Definitional unfolding of `populationSynchrony`. -/
theorem populationSynchrony_def (μ : Measure M) :
    populationSynchrony μ =
      if syncNormConst M = 0 then 1 else 1 - Real.sqrt (frechetVariance μ) / syncNormConst M := by
  rfl

/-- As a real number (using Lean's `x / 0 = 0`), `populationSynchrony μ` always satisfies
`1 - Real.sqrt (frechetVariance μ) / syncNormConst M`. -/
theorem populationSynchrony_eq_one_sub (μ : Measure M) :
    populationSynchrony μ = 1 - Real.sqrt (frechetVariance μ) / syncNormConst M := by
  rw [populationSynchrony_def]
  split_ifs with h0
  · simp [h0]
  · rfl

/-- On a singleton space, `populationSynchrony μ = 1` (Definition 1, line 268). -/
theorem populationSynchrony_eq_one_of_subsingleton [Subsingleton M] (μ : Measure M) :
    populationSynchrony μ = 1 := by
  simp [populationSynchrony_def, syncNormConst_eq_zero_of_subsingleton (M := M)]

/-- Wasserstein-2 representation of population synchrony on a compact Borel metric space
(Eq. `\eqref{eq:synchrony}`):
$$F_{(N, d)}(\mu) = 1 - \frac{1}{\nu_{(N, d)}} \inf_{\alpha \in N} W_2(\mu, \delta_\alpha).$$ -/
theorem populationSynchrony_eq_one_sub_iInf_wassersteinEDist {N : Type*} [MetricSpace N]
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsProbabilityMeasure μ] :
    populationSynchrony μ =
      1 - (⨅ α : N, (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal) /
        syncNormConst N := by
  rw [populationSynchrony_eq_one_sub, sqrt_frechetVariance_eq_iInf_wassersteinEDist]

/-- The **population asynchrony** of a measure `μ` on `(M, d)`:
$$1 - F_{(M, d)}(\mu) = \frac{\mathrm{Var}_{(M, d)}(\mu)^{1/2}}{\nu_{(M, d)}}$$
(Definition 1, line 270). -/
def populationAsynchrony (μ : Measure M) : ℝ :=
  1 - populationSynchrony μ

/-- Definitional unfolding of `populationAsynchrony`. -/
theorem populationAsynchrony_def (μ : Measure M) :
    populationAsynchrony μ = 1 - populationSynchrony μ := by
  rfl

/-- `populationAsynchrony μ` equals `Real.sqrt (frechetVariance μ) / syncNormConst M`. -/
theorem populationAsynchrony_eq_sqrt_div (μ : Measure M) :
    populationAsynchrony μ = Real.sqrt (frechetVariance μ) / syncNormConst M := by
  rw [populationAsynchrony_def, populationSynchrony_eq_one_sub]
  ring

/-- Wasserstein-2 formula for `populationAsynchrony` on a compact Borel metric space. -/
theorem populationAsynchrony_eq_iInf_wassersteinEDist_div {N : Type*} [MetricSpace N]
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsProbabilityMeasure μ] :
    populationAsynchrony μ =
      (⨅ α : N, (TauCeti.wassersteinEDist 2 μ (Measure.dirac α)).toReal) / syncNormConst N := by
  rw [populationAsynchrony_eq_sqrt_div, sqrt_frechetVariance_eq_iInf_wassersteinEDist]

end NormalizationAndSynchrony

section IsometryInvariance

variable {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Pushing forward a measure along a surjective isometry preserves `frechetVariance`. -/
theorem frechetVariance_map_isometryEquiv (e : M ≃ᵢ N) (μ : Measure M) :
    frechetVariance (μ.map e) = frechetVariance μ := by
  rw [frechetVariance_def, frechetVariance_def]
  rcases isEmpty_or_nonempty M with hEM | hNEM
  · have hEN : IsEmpty N := ⟨fun y ↦ hEM.false (e.symm y)⟩
    simp
  · have hNEN : Nonempty N := ⟨e hNEM.some⟩
    have hm : AEMeasurable e μ := e.continuous.measurable.aemeasurable
    have hmap (β : N) :
        ∫ x, dist x (e.symm β) ^ 2 ∂μ = ∫ y, dist y β ^ 2 ∂(μ.map e) := by
      symm
      rw [integral_map (f := fun y : N ↦ dist y β ^ 2) hm
        ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hsymm : e (e.symm β) = β := e.apply_symm_apply β
      conv_lhs => rw [← hsymm]
      dsimp only
      rw [e.dist_eq]
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun α ↦ ?_
      have heq : ∫ x, dist x α ^ 2 ∂μ = ∫ y, dist y (e α) ^ 2 ∂(μ.map e) := by
        have h := hmap (e α)
        rwa [e.symm_apply_apply] at h
      exact (frechetVariance_le_integral (μ.map e) (e α)).trans_eq heq.symm
    · refine le_ciInf fun β ↦ ?_
      exact (frechetVariance_le_integral μ (e.symm β)).trans_eq (hmap β)

/-- Surjectively isometric Borel pseudometric spaces have equal `syncNormConst`. -/
theorem syncNormConst_eq_of_isometryEquiv (e : M ≃ᵢ N) :
    syncNormConst M = syncNormConst N := by
  let mapProb : ProbabilityMeasure M ≃ ProbabilityMeasure N :=
    { toFun := fun π ↦
        ⟨(π : Measure M).map e, ⟨by
          rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ]
          simp⟩⟩
      invFun := fun ρ ↦
        ⟨(ρ : Measure N).map e.symm, ⟨by
          rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]
          simp⟩⟩
      left_inv := fun π ↦ Subtype.ext <| by
        change ((π : Measure M).map e).map e.symm = (π : Measure M)
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        have hcomp : (e.symm ∘ e) = id := funext e.left_inv
        rw [hcomp, Measure.map_id]
      right_inv := fun ρ ↦ Subtype.ext <| by
        change ((ρ : Measure N).map e.symm).map e = (ρ : Measure N)
        rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
        have hcomp : (e ∘ e.symm) = id := funext e.right_inv
        rw [hcomp, Measure.map_id] }
  rw [syncNormConst_def, syncNormConst_def, ← mapProb.iSup_comp]
  refine iSup_congr fun π ↦ ?_
  change Real.sqrt (frechetVariance (π : Measure M)) =
    Real.sqrt (frechetVariance ((π : Measure M).map e))
  rw [frechetVariance_map_isometryEquiv e]

/-- Pushing forward a measure along a surjective isometry preserves `populationSynchrony`. -/
theorem populationSynchrony_map_isometryEquiv (e : M ≃ᵢ N) (μ : Measure M) :
    populationSynchrony (μ.map e) = populationSynchrony μ := by
  rw [populationSynchrony_eq_one_sub, populationSynchrony_eq_one_sub,
    frechetVariance_map_isometryEquiv e, syncNormConst_eq_of_isometryEquiv e]

end IsometryInvariance

end Papers.arxiv_2406_15987

end
