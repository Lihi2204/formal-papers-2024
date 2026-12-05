module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.OrderedVariation
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2410_00472.OrderedAffinity

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Total Ordered Variation, Convergence Relations, and Completeness

This module formalizes Section 4 (`\label{s:tov}`, `tov4.tex` lines 834–1016) and the Appendix
proof of Theorem 4.4 (`\label{t:bkt}`, `tov4.tex` lines 2022–2106) of Kamihigashi and Stachurski
(`arXiv:2410.00472`), under standard Lean axioms:

1. **Total ordered variation (`γ`) and metric structure**: `totalOrderedVariation`
   (`\eqref{eq:dtovd}`), bridges to `ProbabilityTheory.totalOrderedVariation` and
   `ProbabilityTheory.kolmogorovOrderDist`, collapse to `MeasureTheory.tvDist` under the identity
   order, domination by `MeasureTheory.tvDist`, upper-set discrepancy and `IsMonoUnitBounded`
   representations (`\eqref{eq:tvsio}`, `\eqref{eq:nq}`), upper-set and lower-set probability
   discrepancy bounds (`\eqref{eq:idb}`), and the `MetricSpace` structure on
   `TotalOrderedVariationSpace S` (Lemma 4.1).
2. **Connections to Bhattacharya, Wasserstein, and weak convergence (Section 4.1)**:
   `bhattacharyaDist` (`\eqref{eq:bhm}`), Chakraborty `iH₀` vs `iH` scalar equivalence
   (`tov4.tex` lines 912–914), identity-order collapse, signed-measure bounds (`\eqref{eq:cfsi}`),
   Lipschitz metric equivalence with `totalOrderedVariation` (`\eqref{eq:em}`),
   `MetricSpace (BhattacharyaSpace S)`, the directed Wasserstein representation via
   `directedOrderCost`, and unconditional weak convergence of tight `totalOrderedVariation`
   convergent sequences on partially ordered Polish Borel spaces (`\label{p:iwc}`, Proposition
   4.2).
3. **Compact order intervals and completeness (Section 4.2)**: `HasCompactOrderIntervals`
   (`\label{a:c}`, Assumption 4.3) with instances for `EqualityOrder S`, compact order-closed
   spaces, `CompactIccSpace` spaces with order-bounded compacta (`ℝ` and `Fin n → ℝ`), completeness
   of `TotalOrderedVariationSpace S` (`\label{t:bkt}`, Theorem 4.4), and completeness of
   `BhattacharyaSpace S` (`\label{r:chak}`, Remark 4.5).

## Main declarations

All declarations below live in `Papers.arxiv_2410_00472`:

* `totalOrderedVariation`, `totalOrderedVariation_eq_probabilityTheory_totalOrderedVariation`,
  `two_mul_sSup_abs_isUpperSet_eq_kolmogorovOrderDist`,
  `kolmogorovOrderDist_div_two_le_totalOrderedVariation`,
  `totalOrderedVariation_eq_tvDist_of_le_iff_eq`,
  `totalOrderedVariation_map_equalityOrder`, `totalOrderedVariation_le_tvDist`,
  `totalOrderedVariation_eq_upperSetDiscrepancy_add`,
  `two_mul_totalOrderedVariation_eq_sSup_isMonoUnitBounded`
* `abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet`,
  `abs_measureReal_sub_le_totalOrderedVariation_of_isLowerSet`,
  `TotalOrderedVariationSpace`, `dist_totalOrderedVariationSpace`
* `bhattacharyaDist`, `bhattacharyaDist_eq_two_mul_sSup_isMonoUnitNonneg`,
  `totalOrderedVariation_le_bhattacharyaDist`,
  `bhattacharyaDist_le_two_mul_totalOrderedVariation`, `BhattacharyaSpace`,
  `dist_bhattacharyaSpace`, `directedOrderCost`,
  `totalOrderedVariation_eq_sInf_directedOrderCost`,
  `tendsto_probabilityMeasure_of_isTightMeasureSet_of_tendsto_totalOrderedVariation`
* `HasCompactOrderIntervals`, `exists_tendsto_of_cauchySeq_totalOrderedVariation`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* `\eqref{eq:dtovd}`, `\eqref{eq:tvsio}`, `\eqref{eq:nq}`, `\eqref{eq:idb}`, Lemma 4.1
  (lines 838–892): `totalOrderedVariation`,
  `totalOrderedVariation_eq_probabilityTheory_totalOrderedVariation`,
  `two_mul_sSup_abs_isUpperSet_eq_kolmogorovOrderDist`,
  `kolmogorovOrderDist_div_two_le_totalOrderedVariation`,
  `totalOrderedVariation_eq_tvDist_of_le_iff_eq`,
  `totalOrderedVariation_map_equalityOrder`, `totalOrderedVariation_le_tvDist`,
  `totalOrderedVariation_eq_upperSetDiscrepancy_add`,
  `two_mul_totalOrderedVariation_eq_sSup_isMonoUnitBounded`,
  `abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet`,
  `sSup_abs_isUpperSet_le_totalOrderedVariation`,
  `abs_measureReal_sub_le_totalOrderedVariation_of_isLowerSet`,
  `sSup_abs_isLowerSet_le_totalOrderedVariation`, `totalOrderedVariation_triangle`,
  `totalOrderedVariation_eq_zero_iff`, `TotalOrderedVariationSpace`.
* Section 4.1, `\eqref{eq:bhm}`, `\eqref{eq:cfsi}`, `\eqref{eq:em}` (lines 901–965):
  `bhattacharyaDist`, `bhattacharyaDist_eq_two_mul_sSup_isMonoUnitNonneg`,
  `bhattacharyaDist_eq_tvDist_of_le_iff_eq`,
  `bhattacharyaDist_map_equalityOrder`, `sSup_abs_isMonoUnitBounded_bounds`,
  `totalOrderedVariation_le_bhattacharyaDist`,
  `bhattacharyaDist_le_two_mul_totalOrderedVariation`, `BhattacharyaSpace`,
  `directedOrderCost`, `totalOrderedVariation_eq_sInf_directedOrderCost`.
* `\label{p:iwc}` (Proposition 4.2, lines 967–984):
  `tendsto_probabilityMeasure_of_isTightMeasureSet_of_tendsto_totalOrderedVariation` (proved
  unconditionally on partially ordered Polish Borel spaces via Prokhorov compactness, Portmanteau
  bounds on closed and open upper sets, and antisymmetry of stochastic dominance).
* `\label{a:c}`, `\label{r:chak}` (Section 4.2, lines 988–1015, and Appendix
  lines 2022–2106): `HasCompactOrderIntervals`, `HasCompactOrderIntervals.of_compactIccSpace`,
  `exists_tendsto_of_cauchySeq_totalOrderedVariation`,
  `CompleteSpace (TotalOrderedVariationSpace S)`, `CompleteSpace (BhattacharyaSpace S)`,
  `completeSpace_bhattacharyaSpace_fin_real`.

## Formalization Notes

None in this module. Note that Proposition 4.2 holds unconditionally on every
partially ordered Polish Borel space without ordered normality: its conclusion follows directly from
Prokhorov compactness, `\eqref{eq:idb}` + Portmanteau on closed and open upper sets, and the
unconditional closed-upper-set determination clause of Remark 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity totalOrderedVariation
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Total Ordered Variation (`γ`) and Metric Space Structure -/

section TotalOrderedVariationBasic

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- The **total ordered variation** distance `γ(μ, ν) = 2 - α_O(μ, ν) - α_O(ν, μ)` between two
measures on a preordered measurable space `S`. -/
def totalOrderedVariation (μ ν : Measure S) : ℝ :=
  2 - orderedAffinity μ ν - orderedAffinity ν μ

theorem totalOrderedVariation_def (μ ν : Measure S) :
    totalOrderedVariation μ ν = 2 - orderedAffinity μ ν - orderedAffinity ν μ := by rfl

@[simp]
theorem totalOrderedVariation_self (μ : Measure S) [IsProbabilityMeasure μ] :
    totalOrderedVariation μ μ = 0 := by
  rw [totalOrderedVariation_def, orderedAffinity_self, probReal_univ]
  ring

/-- `totalOrderedVariation` is symmetric in its two arguments. -/
theorem totalOrderedVariation_comm (μ ν : Measure S) :
    totalOrderedVariation μ ν = totalOrderedVariation ν μ := by
  rw [totalOrderedVariation_def, totalOrderedVariation_def]
  ring

/-- `totalOrderedVariation μ ν` is nonnegative for probability measures `μ` and `ν`. -/
theorem totalOrderedVariation_nonneg (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ totalOrderedVariation μ ν := by
  have h1 := orderedAffinity_le_one μ ν
  have h2 := orderedAffinity_le_one ν μ
  rw [totalOrderedVariation_def]
  linarith

/-- `totalOrderedVariation μ ν ≤ 2` for finite measures `μ` and `ν`. -/
theorem totalOrderedVariation_le_two (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalOrderedVariation μ ν ≤ 2 := by
  have h1 := orderedAffinity_nonneg μ ν
  have h2 := orderedAffinity_nonneg ν μ
  rw [totalOrderedVariation_def]
  linarith

/-- On Borel probability measures, `totalOrderedVariation (μ : Measure S) (ν : Measure S)`
coincides with the upstream canonical `ProbabilityTheory.totalOrderedVariation μ ν`. -/
theorem totalOrderedVariation_eq_probabilityTheory_totalOrderedVariation
    (μ ν : ProbabilityMeasure S) :
    totalOrderedVariation (μ : Measure S) (ν : Measure S) =
      ProbabilityTheory.totalOrderedVariation μ ν := by
  rw [totalOrderedVariation_def, ProbabilityTheory.totalOrderedVariation_def,
    orderedAffinity_eq_probabilityTheory_orderedAffinity μ ν,
    orderedAffinity_eq_probabilityTheory_orderedAffinity ν μ]

/-- Bridge connecting the paper's upper-set discrepancy supremum to
`ProbabilityTheory.kolmogorovOrderDist`. -/
theorem two_mul_sSup_abs_isUpperSet_eq_kolmogorovOrderDist (μ ν : ProbabilityMeasure S) :
    2 * sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧
        r = |(μ : Measure S).real I - (ν : Measure S).real I|} =
      ProbabilityTheory.kolmogorovOrderDist μ ν := by
  rw [ProbabilityTheory.kolmogorovOrderDist_def]
  congr 2; ext r
  exact ⟨fun ⟨I, hI, hUp, hr⟩ ↦ ⟨I, hI, hUp, hr.symm⟩,
    fun ⟨I, hI, hUp, hr⟩ ↦ ⟨I, hI, hUp, hr.symm⟩⟩

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), `totalOrderedVariation` on probability
measures reduces to `MeasureTheory.tvDist`. -/
theorem totalOrderedVariation_eq_tvDist_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν = MeasureTheory.tvDist μ ν := by
  rw [totalOrderedVariation_def, orderedAffinity_eq_affinity_of_le_iff_eq h_id μ ν,
    orderedAffinity_eq_affinity_of_le_iff_eq h_id ν μ, affinity_comm ν μ,
    tvDist_eq_two_mul_one_sub_affinity]
  ring

/-- Pushing probability measures to `EqualityOrder T` identifies `totalOrderedVariation` with
`MeasureTheory.tvDist`. -/
theorem totalOrderedVariation_map_equalityOrder {T : Type*} [MeasurableSpace T]
    (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation (μ.map (EqualityOrder.measurableEquiv T).symm)
      (ν.map (EqualityOrder.measurableEquiv T).symm) = MeasureTheory.tvDist μ ν := by
  rw [totalOrderedVariation_def, orderedAffinity_map_equalityOrder,
    orderedAffinity_map_equalityOrder, affinity_comm ν μ, tvDist_eq_two_mul_one_sub_affinity]
  ring

/-- Total ordered variation is dominated by classical total variation distance on probability
measures. -/
theorem totalOrderedVariation_le_tvDist (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν ≤ MeasureTheory.tvDist μ ν := by
  have h1 := (affinity_le_orderedAffinity μ ν).2
  have h2 := (affinity_le_orderedAffinity ν μ).2
  rw [affinity_comm ν μ] at h2
  rw [totalOrderedVariation_def, tvDist_eq_two_mul_one_sub_affinity]
  linarith

private lemma measureReal_sub_le_one_sub_orderedAffinity {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {I : Set S}
    (hI : MeasurableSet I) (hUp : IsUpperSet I) :
    μ.real I - ν.real I ≤ 1 - orderedAffinity μ ν := by
  suffices orderedAffinity μ ν ≤ 1 - (μ.real I - ν.real I) by linarith
  rw [orderedAffinity_def]
  refine csSup_le ⟨0, 0, 0, isOrderedComponentPair_zero μ ν, by simp⟩ ?_
  rintro _ ⟨μ', ν', hpair, rfl⟩
  let _ : IsFiniteMeasure μ' := hpair.isFiniteMeasure_left
  let _ : IsFiniteMeasure ν' := hpair.isFiniteMeasure_right
  have h1 : μ'.real Set.univ = μ'.real I + μ'.real Iᶜ :=
    (measureReal_add_measureReal_compl hI).symm
  have h2 : μ'.real Iᶜ ≤ μ.real Iᶜ :=
    ENNReal.toReal_mono (measure_ne_top μ Iᶜ) (Measure.measure_mono_left hpair.le_left Iᶜ)
  have h3 : μ.real I + μ.real Iᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hI, probReal_univ]
  have h4 : μ'.real I ≤ ν'.real I :=
    ENNReal.toReal_mono (measure_ne_top ν' I)
      (hpair.isStochasticallyDominated.measure_upperSet_le hI hUp)
  have h5 : ν'.real I ≤ ν.real I :=
    ENNReal.toReal_mono (measure_ne_top ν I) (Measure.measure_mono_left hpair.le_right I)
  linarith

/-- For probability measures `μ` and `ν` and any measurable upper set `I`,
`|μ.real I - ν.real I| ≤ totalOrderedVariation μ ν`. -/
theorem abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {I : Set S}
    (hI : MeasurableSet I) (hUp : IsUpperSet I) :
    |μ.real I - ν.real I| ≤ totalOrderedVariation μ ν := by
  have h1 := measureReal_sub_le_one_sub_orderedAffinity (μ := μ) (ν := ν) hI hUp
  have h2 := measureReal_sub_le_one_sub_orderedAffinity (μ := ν) (ν := μ) hI hUp
  have h3 := orderedAffinity_le_one μ ν
  have h4 := orderedAffinity_le_one ν μ
  rw [totalOrderedVariation_def, abs_le]
  constructor <;> linarith

/-- Supremum form of the upper-set probability bound against `totalOrderedVariation`. -/
theorem sSup_abs_isUpperSet_le_totalOrderedVariation (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = |μ.real I - ν.real I|} ≤
      totalOrderedVariation μ ν := by
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI, hUp, rfl⟩
  exact abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet hI hUp

/-- Upper bound relating `ProbabilityTheory.kolmogorovOrderDist μ ν / 2` to
`totalOrderedVariation`. -/
theorem kolmogorovOrderDist_div_two_le_totalOrderedVariation (μ ν : ProbabilityMeasure S) :
    ProbabilityTheory.kolmogorovOrderDist μ ν / 2 ≤
      totalOrderedVariation (μ : Measure S) (ν : Measure S) := by
  have hle := sSup_abs_isUpperSet_le_totalOrderedVariation (μ : Measure S) (ν : Measure S)
  rw [← two_mul_sSup_abs_isUpperSet_eq_kolmogorovOrderDist μ ν]
  linarith

/-- For probability measures `μ` and `ν` and any measurable lower set `D`,
`|μ.real D - ν.real D| ≤ totalOrderedVariation μ ν`. -/
theorem abs_measureReal_sub_le_totalOrderedVariation_of_isLowerSet {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : Set S}
    (hD : MeasurableSet D) (hLow : IsLowerSet D) :
    |μ.real D - ν.real D| ≤ totalOrderedVariation μ ν := by
  have hcompl : μ.real D - ν.real D = -(μ.real Dᶜ - ν.real Dᶜ) := by
    rw [probReal_compl_eq_one_sub hD, probReal_compl_eq_one_sub hD]
    ring
  rw [hcompl, abs_neg]
  exact abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet hD.compl hLow.compl

/-- Supremum form of the lower-set probability bound against `totalOrderedVariation`. -/
theorem sSup_abs_isLowerSet_le_totalOrderedVariation (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sSup {r : ℝ | ∃ D : Set S, MeasurableSet D ∧ IsLowerSet D ∧ r = |μ.real D - ν.real D|} ≤
      totalOrderedVariation μ ν := by
  refine csSup_le ⟨0, ∅, .empty, isLowerSet_empty, by simp⟩ ?_
  rintro _ ⟨D, hD, hLow, rfl⟩
  exact abs_measureReal_sub_le_totalOrderedVariation_of_isLowerSet hD hLow

private lemma upperSetDiscrepancy_triangle_local (μ ν ρ : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    upperSetDiscrepancy μ ρ ≤ upperSetDiscrepancy μ ν + upperSetDiscrepancy ν ρ := by
  rw [upperSetDiscrepancy_def]
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI, hUp, rfl⟩
  have h1 := measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) hI hUp
  have h2 := measureReal_sub_le_upperSetDiscrepancy (μ := ν) (ν := ρ) hI hUp
  linarith

end TotalOrderedVariationBasic

section TotalOrderedVariationPolish

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

section PreorderPolish

variable [Preorder S] [OrderClosedTopology S]

/-- On a preordered Polish Borel space with an order-closed topology, `totalOrderedVariation μ ν`
equals `upperSetDiscrepancy μ ν + upperSetDiscrepancy ν μ` for probability measures `μ` and `ν`. -/
theorem totalOrderedVariation_eq_upperSetDiscrepancy_add (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν = upperSetDiscrepancy μ ν + upperSetDiscrepancy ν μ := by
  rw [totalOrderedVariation_def, orderedAffinity_eq_one_sub_upperSetDiscrepancy μ ν,
    orderedAffinity_eq_one_sub_upperSetDiscrepancy ν μ]
  ring

/-- Test-function representation of `2 * totalOrderedVariation μ ν` over `IsMonoUnitBounded`. -/
theorem two_mul_totalOrderedVariation_eq_sSup_isMonoUnitBounded (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * totalOrderedVariation μ ν =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = ∫ x, h x ∂μ - ∫ x, h x ∂ν} +
        sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = ∫ x, h x ∂ν - ∫ x, h x ∂μ} := by
  rw [totalOrderedVariation_eq_upperSetDiscrepancy_add, mul_add,
    two_mul_upperSetDiscrepancy_eq_sSup_isMonoUnitBounded μ ν (by simp),
    two_mul_upperSetDiscrepancy_eq_sSup_isMonoUnitBounded ν μ (by simp)]

/-- Triangle inequality for `totalOrderedVariation` on probability measures over a preordered Polish
Borel space with an order-closed topology. -/
theorem totalOrderedVariation_triangle (μ ν ρ : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    totalOrderedVariation μ ρ ≤ totalOrderedVariation μ ν + totalOrderedVariation ν ρ := by
  rw [totalOrderedVariation_eq_upperSetDiscrepancy_add μ ρ,
    totalOrderedVariation_eq_upperSetDiscrepancy_add μ ν,
    totalOrderedVariation_eq_upperSetDiscrepancy_add ν ρ]
  linarith [upperSetDiscrepancy_triangle_local μ ν ρ, upperSetDiscrepancy_triangle_local ρ ν μ]

end PreorderPolish

/-- On a partially ordered Polish Borel space with an order-closed topology, probability measures
`μ` and `ν` satisfy `totalOrderedVariation μ ν = 0` if and only if `μ = ν`. -/
theorem totalOrderedVariation_eq_zero_iff [PartialOrder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ totalOrderedVariation_self μ⟩
  have h1 := orderedAffinity_le_one μ ν
  have h2 := orderedAffinity_le_one ν μ
  rw [totalOrderedVariation_def] at h0
  have ha₁ : orderedAffinity μ ν = 1 := by linarith
  have ha₂ : orderedAffinity ν μ = 1 := by linarith
  exact eq_of_isStochasticallyDominated_comm ((orderedAffinity_eq_one_iff μ ν).1 ha₁)
    ((orderedAffinity_eq_one_iff ν μ).1 ha₂)

end TotalOrderedVariationPolish

section TotalOrderedVariationSpaceDef

/-- Type wrapper equipping `ProbabilityMeasure S` with the `totalOrderedVariation` metric. -/
@[ext]
structure TotalOrderedVariationSpace (S : Type*) [MeasurableSpace S] where
  /-- Underlying Borel probability measure on `S`. -/
  toProbabilityMeasure : ProbabilityMeasure S

/-- Projection formula for `TotalOrderedVariationSpace.mk`. -/
theorem TotalOrderedVariationSpace.toProbabilityMeasure_mk {S : Type*} [MeasurableSpace S]
    (μ : ProbabilityMeasure S) :
    (⟨μ⟩ : TotalOrderedVariationSpace S).toProbabilityMeasure = μ := by rfl

@[simp]
theorem TotalOrderedVariationSpace.mk_toProbabilityMeasure {S : Type*} [MeasurableSpace S]
    (μ : TotalOrderedVariationSpace S) :
    (⟨μ.toProbabilityMeasure⟩ : TotalOrderedVariationSpace S) = μ := by rfl

/-- Canonical equivalence `TotalOrderedVariationSpace S ≃ ProbabilityMeasure S`. -/
def TotalOrderedVariationSpace.equiv (S : Type*) [MeasurableSpace S] :
    TotalOrderedVariationSpace S ≃ ProbabilityMeasure S where
  toFun := TotalOrderedVariationSpace.toProbabilityMeasure
  invFun := TotalOrderedVariationSpace.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp]
theorem TotalOrderedVariationSpace.equiv_apply {S : Type*} [MeasurableSpace S]
    (μ : TotalOrderedVariationSpace S) :
    TotalOrderedVariationSpace.equiv S μ = μ.toProbabilityMeasure := by rfl

@[simp]
theorem TotalOrderedVariationSpace.equiv_symm_apply {S : Type*} [MeasurableSpace S]
    (μ : ProbabilityMeasure S) :
    (TotalOrderedVariationSpace.equiv S).symm μ = ⟨μ⟩ := by rfl

instance {S : Type*} [MeasurableSpace S] :
    CoeOut (TotalOrderedVariationSpace S) (ProbabilityMeasure S) :=
  ⟨TotalOrderedVariationSpace.toProbabilityMeasure⟩

instance {S : Type*} [MeasurableSpace S] [h : Nonempty S] :
    Nonempty (TotalOrderedVariationSpace S) := by
  obtain ⟨x⟩ := h
  exact ⟨⟨⟨Measure.dirac x, inferInstance⟩⟩⟩

/-- Metric space structure on `TotalOrderedVariationSpace S` induced by `totalOrderedVariation`. -/
instance {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] :
    MetricSpace (TotalOrderedVariationSpace S) where
  dist μ ν := totalOrderedVariation (μ.toProbabilityMeasure : Measure S)
    (ν.toProbabilityMeasure : Measure S)
  dist_self μ := totalOrderedVariation_self _
  dist_comm μ ν := totalOrderedVariation_comm _ _
  dist_triangle μ ν ρ := totalOrderedVariation_triangle _ _ _
  eq_of_dist_eq_zero {μ ν} h := TotalOrderedVariationSpace.ext <|
    ProbabilityMeasure.toMeasure_injective <| (totalOrderedVariation_eq_zero_iff _ _).1 h

@[simp]
theorem dist_totalOrderedVariationSpace {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [PartialOrder S] [OrderClosedTopology S]
    (μ ν : TotalOrderedVariationSpace S) :
    dist μ ν = totalOrderedVariation (μ.toProbabilityMeasure : Measure S)
      (ν.toProbabilityMeasure : Measure S) := by rfl

end TotalOrderedVariationSpaceDef

/-! ### Connections to Bhattacharya, Wasserstein, and Weak Convergence -/

section BhattacharyaMetric

section GeneralPreorder

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- The **Bhattacharya metric** `β(μ, ν) = sup_{h ∈ iH} |∫ h ∂μ - ∫ h ∂ν|` between two measures on
a preordered measurable space `S`. -/
def bhattacharyaDist (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

theorem bhattacharyaDist_def (μ ν : Measure S) :
    bhattacharyaDist μ ν =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by rfl

@[simp]
theorem bhattacharyaDist_self (μ : Measure S) : bhattacharyaDist μ μ = 0 := by
  rw [bhattacharyaDist_def]
  have hset : {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂μ|} =
      {0} := by
    ext r; constructor
    · rintro ⟨_, _, rfl⟩; simp
    · rintro rfl; exact ⟨0, isMonoUnitBounded_zero, by simp⟩
  rw [hset, csSup_singleton]

/-- `bhattacharyaDist` is symmetric in its two measure arguments. -/
theorem bhattacharyaDist_comm (μ ν : Measure S) :
    bhattacharyaDist μ ν = bhattacharyaDist ν μ := by
  rw [bhattacharyaDist_def, bhattacharyaDist_def]
  congr 1; ext r; exact ⟨fun ⟨h, hh, hr⟩ ↦ ⟨h, hh, hr.trans (abs_sub_comm _ _)⟩,
    fun ⟨h, hh, hr⟩ ↦ ⟨h, hh, hr.trans (abs_sub_comm _ _)⟩⟩

/-- Expression of `bhattacharyaDist` via `signedIntegral` for finite measures `μ` and `ν`. -/
theorem bhattacharyaDist_eq_sSup_signedIntegral (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    bhattacharyaDist μ ν = sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧
      r = |signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) h|} := by
  rw [bhattacharyaDist_def]
  congr 1; ext r; constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_u⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, by rw [signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_u).1
      (isUnitBounded_iff_abs.1 hh_u).2]⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_u⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, by rw [signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_u).1
      (isUnitBounded_iff_abs.1 hh_u).2]⟩

private lemma bddAbove_bhattacharya_set (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hb := (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2
  have hμ : |∫ x, h x ∂μ| ≤ μ.real Set.univ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := 1)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hν : |∫ x, h x ∂ν| ≤ ν.real Set.univ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := h) (C := 1)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  exact (abs_sub _ _).trans (add_le_add hμ hν)

/-- `bhattacharyaDist μ ν` is nonnegative for finite measures `μ` and `ν`. -/
theorem bhattacharyaDist_nonneg (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ bhattacharyaDist μ ν :=
  le_csSup (bddAbove_bhattacharya_set μ ν) ⟨0, isMonoUnitBounded_zero, by simp⟩

/-- Triangle inequality for `bhattacharyaDist` on finite measures. -/
theorem bhattacharyaDist_triangle (μ ν ρ : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    bhattacharyaDist μ ρ ≤ bhattacharyaDist μ ν + bhattacharyaDist ν ρ := by
  rw [bhattacharyaDist_def]
  refine csSup_le ⟨0, 0, isMonoUnitBounded_zero, by simp⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  have h1 : |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ bhattacharyaDist μ ν :=
    le_csSup (bddAbove_bhattacharya_set μ ν) ⟨h, hh, rfl⟩
  have h2 : |∫ x, h x ∂ν - ∫ x, h x ∂ρ| ≤ bhattacharyaDist ν ρ :=
    le_csSup (bddAbove_bhattacharya_set ν ρ) ⟨h, hh, rfl⟩
  have htri : |∫ x, h x ∂μ - ∫ x, h x ∂ρ| ≤
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| + |∫ x, h x ∂ν - ∫ x, h x ∂ρ| :=
    abs_sub_le (∫ x, h x ∂μ) (∫ x, h x ∂ν) (∫ x, h x ∂ρ)
  linarith

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), `bhattacharyaDist` on finite measures
reduces to `MeasureTheory.tvDist`. -/
theorem bhattacharyaDist_eq_tvDist_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    bhattacharyaDist μ ν = MeasureTheory.tvDist μ ν := by
  rw [bhattacharyaDist_eq_sSup_signedIntegral, ← signedTVNorm_toSignedMeasure_sub, signedTVNorm_def]
  congr 1; ext r; exact ⟨fun ⟨h, hh, hr⟩ ↦ ⟨h, (isMonoUnitBounded_iff.1 hh).2, hr⟩,
    fun ⟨h, hh, hr⟩ ↦ ⟨h, isMonoUnitBounded_iff.2 ⟨monotone_of_le_iff_eq h_id h, hh⟩, hr⟩⟩

/-- Chakraborty (1998) `iH₀` equivalence (`tov4.tex` lines 912–914): for equal-mass finite measures
`μ` and `ν` (in particular, probability measures), defining the Bhattacharya metric over monotone
`[0, 1]` functions (`IsMonoUnitNonneg`) differs from `bhattacharyaDist` only by a factor of `2`.
-/
theorem bhattacharyaDist_eq_two_mul_sSup_isMonoUnitNonneg (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    bhattacharyaDist μ ν =
      2 * sSup {r : ℝ | ∃ g : S → ℝ, IsMonoUnitNonneg g ∧ r = |∫ x, g x ∂μ - ∫ x, g x ∂ν|} := by
  set B : Set ℝ :=
    {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}
  set C : Set ℝ :=
    {r : ℝ | ∃ g : S → ℝ, IsMonoUnitNonneg g ∧ r = |∫ x, g x ∂μ - ∫ x, g x ∂ν|}
  have hB_ne : B.Nonempty := ⟨0, 0, isMonoUnitBounded_zero, by simp⟩
  have hC_ne : C.Nonempty := ⟨0, 0, isMonoUnitNonneg_zero, by simp⟩
  have hB_bdd : BddAbove B := bddAbove_bhattacharya_set μ ν
  have hC_sub : C ⊆ B := fun _ ⟨g, hg, hr⟩ ↦ ⟨g, hg.isMonoUnitBounded, hr⟩
  have hC_bdd : BddAbove C := hB_bdd.mono hC_sub
  have hmass_real : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal hmass
  rw [bhattacharyaDist_def]
  apply le_antisymm
  · refine csSup_le hB_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
    obtain ⟨hh_meas, hh_bds⟩ := isUnitBounded_iff.1 hh_unit
    let g : S → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (h x + 1)
    have hg : IsMonoUnitNonneg g := isMonoUnitNonneg_iff.2
      ⟨fun x y hxy ↦ by have := hh_mono hxy; dsimp [g]; linarith,
        isUnitNonneg_iff.2 ⟨(hh_meas.add measurable_const).const_mul _, fun x ↦ by
          have := hh_bds x; dsimp [g]; constructor <;> linarith⟩⟩
    have hdiff : ∫ x, h x ∂μ - ∫ x, h x ∂ν = 2 * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
      have hμ : ∫ x, g x ∂μ = (2 : ℝ)⁻¹ * (∫ x, h x ∂μ + μ.real Set.univ) := by
        dsimp [g]
        rw [integral_const_mul, integral_add (hh_unit.integrable μ) (integrable_const 1),
          integral_const, smul_eq_mul, mul_one]
      have hν : ∫ x, g x ∂ν = (2 : ℝ)⁻¹ * (∫ x, h x ∂ν + ν.real Set.univ) := by
        dsimp [g]
        rw [integral_const_mul, integral_add (hh_unit.integrable ν) (integrable_const 1),
          integral_const, smul_eq_mul, mul_one]
      rw [hμ, hν, hmass_real]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (le_csSup hC_bdd ⟨g, hg, rfl⟩) zero_le_two
  · have hhalf : sSup C ≤ sSup B / 2 := by
      refine csSup_le hC_ne ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨hg_mono, hg_unit⟩ := isMonoUnitNonneg_iff.1 hg
      obtain ⟨hg_meas, hg_bds⟩ := isUnitNonneg_iff.1 hg_unit
      let h : S → ℝ := fun x ↦ 2 * g x - 1
      have hh : IsMonoUnitBounded h := isMonoUnitBounded_iff.2
        ⟨fun x y hxy ↦ by have := hg_mono hxy; dsimp [h]; linarith,
          isUnitBounded_iff.2 ⟨(hg_meas.const_mul 2).sub measurable_const, fun x ↦ by
            have := hg_bds x; dsimp [h]; constructor <;> linarith⟩⟩
      have hdiff : ∫ x, h x ∂μ - ∫ x, h x ∂ν = 2 * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
        have hμ : ∫ x, h x ∂μ = 2 * ∫ x, g x ∂μ - μ.real Set.univ := by
          dsimp [h]
          rw [integral_sub ((hg_unit.integrable μ).const_mul 2) (integrable_const 1),
            integral_const_mul, integral_const, smul_eq_mul, mul_one]
        have hν : ∫ x, h x ∂ν = 2 * ∫ x, g x ∂ν - ν.real Set.univ := by
          dsimp [h]
          rw [integral_sub ((hg_unit.integrable ν).const_mul 2) (integrable_const 1),
            integral_const_mul, integral_const, smul_eq_mul, mul_one]
        rw [hμ, hν, hmass_real]
        ring
      have hle : 2 * |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ sSup B := by
        rw [← abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), ← abs_mul, ← hdiff]
        exact le_csSup hB_bdd ⟨h, hh, rfl⟩
      linarith
    linarith

/-- Two-sided sandwich for `sup_{h ∈ iH} |signedIntegral l h|` in terms of one-sided suprema. -/
theorem sSup_abs_isMonoUnitBounded_bounds (l : SignedMeasure S) :
    (1 / 2 : ℝ) *
        (sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h} +
          sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral (-l) h}) ≤
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |signedIntegral l h|} ∧
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |signedIntegral l h|} ≤
        sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h} +
          sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral (-l) h} := by
  rw [sSup_abs_isMonoUnitBounded_eq_max]
  set B₁ : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h}
  set B₂ : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral (-l) h}
  have hB₁_bdd : BddAbove B₁ := ⟨l.totalVariation.real Set.univ, fun _ ⟨h, hh, hr⟩ ↦ hr ▸
    (le_abs_self _).trans (abs_signedIntegral_le_totalVariation l
      (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2)⟩
  have hB₂_bdd : BddAbove B₂ := ⟨l.totalVariation.real Set.univ, fun _ ⟨h, hh, hr⟩ ↦ hr ▸ by
    rw [signedIntegral_neg_left]
    exact (neg_le_abs _).trans (abs_signedIntegral_le_totalVariation l
      (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2)⟩
  have hB₁_nn : 0 ≤ sSup B₁ := le_csSup hB₁_bdd ⟨0, isMonoUnitBounded_zero, by simp⟩
  have hB₂_nn : 0 ≤ sSup B₂ := le_csSup hB₂_bdd ⟨0, isMonoUnitBounded_zero, by simp⟩
  exact ⟨by linarith [le_max_left (sSup B₁) (sSup B₂), le_max_right (sSup B₁) (sSup B₂)],
    max_le (by linarith) (by linarith)⟩

private lemma sSup_signedIntegral_sub_eq (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧
        r = signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) h} =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = ∫ x, h x ∂μ - ∫ x, h x ∂ν} := by
  congr 1; ext r; constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_u⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_u).1
      (isUnitBounded_iff_abs.1 hh_u).2⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_u⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, (signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_u).1
      (isUnitBounded_iff_abs.1 hh_u).2).symm⟩

end GeneralPreorder

/-- Pushing finite measures to `EqualityOrder S` identifies `bhattacharyaDist` with
`MeasureTheory.tvDist`. -/
theorem bhattacharyaDist_map_equalityOrder {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    bhattacharyaDist (μ.map (EqualityOrder.measurableEquiv S).symm)
      (ν.map (EqualityOrder.measurableEquiv S).symm) = MeasureTheory.tvDist μ ν := by
  let e := EqualityOrder.measurableEquiv S
  have : IsFiniteMeasure (μ.map e.symm) :=
    ⟨by rw [Measure.map_apply e.symm.measurable .univ, Set.preimage_univ]
        exact measure_lt_top μ .univ⟩
  have : IsFiniteMeasure (ν.map e.symm) :=
    ⟨by rw [Measure.map_apply e.symm.measurable .univ, Set.preimage_univ]
        exact measure_lt_top ν .univ⟩
  rw [bhattacharyaDist_eq_tvDist_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq),
    tvDist_eq_add_sub_two_mul_affinity, tvDist_eq_add_sub_two_mul_affinity,
    ← orderedAffinity_eq_affinity_of_le_iff_eq (fun _ _ ↦ EqualityOrder.le_iff_eq),
    orderedAffinity_map_equalityOrder]
  simp only [measureReal_def]
  rw [Measure.map_apply e.symm.measurable .univ, Measure.map_apply e.symm.measurable .univ,
    Set.preimage_univ]

section PolishEquivalence

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- Lower metric-equivalence bound: `totalOrderedVariation μ ν ≤ bhattacharyaDist μ ν` for Borel
probability measures on a preordered Polish space with an order-closed topology. -/
theorem totalOrderedVariation_le_bhattacharyaDist (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν ≤ bhattacharyaDist μ ν := by
  set l := μ.toSignedMeasure - ν.toSignedMeasure
  have hb := (sSup_abs_isMonoUnitBounded_bounds l).1
  have hneg : -l = ν.toSignedMeasure - μ.toSignedMeasure := neg_sub _ _
  rw [bhattacharyaDist_eq_sSup_signedIntegral,
    show totalOrderedVariation μ ν = (1 / 2 : ℝ) * (2 * totalOrderedVariation μ ν) by ring,
    two_mul_totalOrderedVariation_eq_sSup_isMonoUnitBounded, ← sSup_signedIntegral_sub_eq μ ν,
    ← sSup_signedIntegral_sub_eq ν μ, ← hneg]
  exact hb

/-- Upper metric-equivalence bound: `bhattacharyaDist μ ν ≤ 2 * totalOrderedVariation μ ν` for
Borel probability measures on a preordered Polish space with an order-closed topology. -/
theorem bhattacharyaDist_le_two_mul_totalOrderedVariation (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bhattacharyaDist μ ν ≤ 2 * totalOrderedVariation μ ν := by
  set l := μ.toSignedMeasure - ν.toSignedMeasure
  have hb := (sSup_abs_isMonoUnitBounded_bounds l).2
  have hneg : -l = ν.toSignedMeasure - μ.toSignedMeasure := neg_sub _ _
  rw [bhattacharyaDist_eq_sSup_signedIntegral,
    two_mul_totalOrderedVariation_eq_sSup_isMonoUnitBounded, ← sSup_signedIntegral_sub_eq μ ν,
    ← sSup_signedIntegral_sub_eq ν μ, ← hneg]
  exact hb

end PolishEquivalence

/-- On a partially ordered Polish Borel space with an order-closed topology, probability measures
`μ` and `ν` satisfy `bhattacharyaDist μ ν = 0` if and only if `μ = ν`. -/
theorem bhattacharyaDist_eq_zero_iff {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [PartialOrder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bhattacharyaDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bhattacharyaDist_self μ⟩
  have hγ : totalOrderedVariation μ ν = 0 :=
    le_antisymm ((totalOrderedVariation_le_bhattacharyaDist μ ν).trans_eq h0)
      (totalOrderedVariation_nonneg μ ν)
  exact (totalOrderedVariation_eq_zero_iff μ ν).1 hγ

/-- Type wrapper equipping `ProbabilityMeasure S` with the Bhattacharya metric `bhattacharyaDist`.
-/
@[ext]
structure BhattacharyaSpace (S : Type*) [MeasurableSpace S] where
  /-- Underlying Borel probability measure on `S`. -/
  toProbabilityMeasure : ProbabilityMeasure S

/-- Projection formula for `BhattacharyaSpace.mk`. -/
theorem BhattacharyaSpace.toProbabilityMeasure_mk {S : Type*} [MeasurableSpace S]
    (μ : ProbabilityMeasure S) :
    (⟨μ⟩ : BhattacharyaSpace S).toProbabilityMeasure = μ := by rfl

@[simp]
theorem BhattacharyaSpace.mk_toProbabilityMeasure {S : Type*} [MeasurableSpace S]
    (μ : BhattacharyaSpace S) :
    (⟨μ.toProbabilityMeasure⟩ : BhattacharyaSpace S) = μ := by rfl

/-- Canonical equivalence `BhattacharyaSpace S ≃ ProbabilityMeasure S`. -/
def BhattacharyaSpace.equiv (S : Type*) [MeasurableSpace S] :
    BhattacharyaSpace S ≃ ProbabilityMeasure S where
  toFun := BhattacharyaSpace.toProbabilityMeasure
  invFun := BhattacharyaSpace.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp]
theorem BhattacharyaSpace.equiv_apply {S : Type*} [MeasurableSpace S] (μ : BhattacharyaSpace S) :
    BhattacharyaSpace.equiv S μ = μ.toProbabilityMeasure := by rfl

@[simp]
theorem BhattacharyaSpace.equiv_symm_apply {S : Type*} [MeasurableSpace S]
    (μ : ProbabilityMeasure S) :
    (BhattacharyaSpace.equiv S).symm μ = ⟨μ⟩ := by rfl

instance {S : Type*} [MeasurableSpace S] : CoeOut (BhattacharyaSpace S) (ProbabilityMeasure S) :=
  ⟨BhattacharyaSpace.toProbabilityMeasure⟩

instance {S : Type*} [MeasurableSpace S] [h : Nonempty S] : Nonempty (BhattacharyaSpace S) := by
  obtain ⟨x⟩ := h
  exact ⟨⟨⟨Measure.dirac x, inferInstance⟩⟩⟩

/-- Metric space structure on `BhattacharyaSpace S` induced by `bhattacharyaDist`. -/
instance {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] :
    MetricSpace (BhattacharyaSpace S) where
  dist μ ν := bhattacharyaDist (μ.toProbabilityMeasure : Measure S)
    (ν.toProbabilityMeasure : Measure S)
  dist_self μ := bhattacharyaDist_self _
  dist_comm μ ν := bhattacharyaDist_comm _ _
  dist_triangle μ ν ρ := bhattacharyaDist_triangle _ _ _
  eq_of_dist_eq_zero {μ ν} h := BhattacharyaSpace.ext <|
    ProbabilityMeasure.toMeasure_injective <| (bhattacharyaDist_eq_zero_iff _ _).1 h

@[simp]
theorem dist_bhattacharyaSpace {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [PartialOrder S] [OrderClosedTopology S]
    (μ ν : BhattacharyaSpace S) :
    dist μ ν = bhattacharyaDist (μ.toProbabilityMeasure : Measure S)
      (ν.toProbabilityMeasure : Measure S) := by rfl

end BhattacharyaMetric

section DirectedWasserstein

/-- Directed order-violation cost `1_{(orderGraph S)ᶜ}` on `S × S`, equal to `1` when `¬ p.1 ≤ p.2`
and `0` when `p.1 ≤ p.2`. -/
def directedOrderCost (S : Type*) [LE S] (p : S × S) : ℝ :=
  (orderGraph S)ᶜ.indicator (1 : S × S → ℝ) p

theorem directedOrderCost_def (S : Type*) [LE S] :
    directedOrderCost S = (orderGraph S)ᶜ.indicator (1 : S × S → ℝ) := by rfl

@[simp, grind =]
theorem directedOrderCost_apply (S : Type*) [LE S] (p : S × S) :
    directedOrderCost S p = (orderGraph S)ᶜ.indicator (1 : S × S → ℝ) p := by rfl

private lemma one_sub_orderedAffinity_eq_sInf_directedOrderCost {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 - orderedAffinity μ ν =
      sInf {r : ℝ | ∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧
        r = ∫ p, directedOrderCost S p ∂π} := by
  obtain ⟨⟨π₀, hπ₀_cpl, hπ₀_eq⟩, hmax⟩ := exists_isCoupling_orderGraph_eq_orderedAffinity μ ν
  have hint : ∀ (π : Measure (S × S)), TauCeti.IsCoupling π μ ν →
      ∫ p, directedOrderCost S p ∂π = 1 - π.real (orderGraph S) := fun π hπ ↦ by
    let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    rw [directedOrderCost_def, integral_indicator_one measurableSet_orderGraph.compl,
      probReal_compl_eq_one_sub measurableSet_orderGraph]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨1 - orderedAffinity μ ν, π₀, hπ₀_cpl, ?_⟩ ?_
    · rw [hint π₀ hπ₀_cpl, hπ₀_eq]
    · rintro _ ⟨π, hπ, rfl⟩
      rw [hint π hπ]
      linarith [hmax π hπ]
  · refine csInf_le ⟨0, ?_⟩ ⟨π₀, hπ₀_cpl, by rw [hint π₀ hπ₀_cpl, hπ₀_eq]⟩
    rintro _ ⟨π, hπ, rfl⟩
    let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    rw [hint π hπ]
    have hle : π.real (orderGraph S) ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := π) (subset_univ (orderGraph S))
    linarith

/-- Directed Wasserstein representation of `totalOrderedVariation` as the sum of the two directed
optimal-transport costs for `directedOrderCost` and its coordinate swap. -/
theorem totalOrderedVariation_eq_sInf_directedOrderCost {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalOrderedVariation μ ν =
      sInf {r : ℝ | ∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧
        r = ∫ p, directedOrderCost S p ∂π} +
      sInf {r : ℝ | ∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧
        r = ∫ p, directedOrderCost S p.swap ∂π} := by
  have hswap : {r : ℝ | ∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧
      r = ∫ p, directedOrderCost S p.swap ∂π} =
      {r : ℝ | ∃ π : Measure (S × S), TauCeti.IsCoupling π ν μ ∧
        r = ∫ p, directedOrderCost S p ∂π} := by
    have hmeas : Measurable (directedOrderCost S) :=
      measurable_const.indicator measurableSet_orderGraph.compl
    ext r; constructor
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨π.map Prod.swap, ?_, ?_⟩
      · exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap,
                    show Prod.fst ∘ Prod.swap = (Prod.snd : S × S → S) from rfl, ← Measure.snd,
                    hπ.snd_eq],
               by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap,
                    show Prod.snd ∘ Prod.swap = (Prod.fst : S × S → S) from rfl, ← Measure.fst,
                    hπ.fst_eq]⟩
      · exact (integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable).symm
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨π.map Prod.swap, ?_, ?_⟩
      · exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap,
                    show Prod.fst ∘ Prod.swap = (Prod.snd : S × S → S) from rfl, ← Measure.snd,
                    hπ.snd_eq],
               by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap,
                    show Prod.snd ∘ Prod.swap = (Prod.fst : S × S → S) from rfl, ← Measure.fst,
                    hπ.fst_eq]⟩
      · exact (integral_map measurable_swap.aemeasurable
          (f := fun p ↦ directedOrderCost S p.swap)
          (hmeas.comp measurable_swap).aestronglyMeasurable).symm
  rw [hswap, ← one_sub_orderedAffinity_eq_sInf_directedOrderCost μ ν,
    ← one_sub_orderedAffinity_eq_sInf_directedOrderCost ν μ, totalOrderedVariation_def]
  ring

end DirectedWasserstein

section WeakConvergence

private lemma exists_subseq_tendsto_probabilityMeasure {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → ProbabilityMeasure S}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure S))) :
    ∃ (ν : ProbabilityMeasure S) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ μs (φ k)) atTop (𝓝 ν) := by
  obtain ⟨ν₀, φ, hν₀_fin, hφ, -, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit (fun n ↦ (μs n : Measure S)) 1 (fun n ↦ by simp) hTight
  let _ : IsFiniteMeasure ν₀ := hν₀_fin
  have h1 := hweak 1
  have hfn : (fun k ↦ ∫ x, (1 : S →ᵇ ℝ) x ∂(μs (φ k) : Measure S)) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ by simp
  rw [hfn, show ∫ x, (1 : S →ᵇ ℝ) x ∂ν₀ = ν₀.real Set.univ by simp] at h1
  have hν₀_real : ν₀.real Set.univ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hprob : IsProbabilityMeasure ν₀ :=
    ⟨(ENNReal.toReal_eq_one_iff (ν₀ Set.univ)).1 hν₀_real⟩
  refine ⟨⟨ν₀, hprob⟩, φ, hφ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_⟩
  exact hweak g

private lemma tendsto_measure_of_tendsto_totalOrderedVariation_upperSet {S : Type*}
    [MeasurableSpace S] [Preorder S]
    {μs : ℕ → ProbabilityMeasure S} {μ₀ : ProbabilityMeasure S}
    (hγ : Tendsto (fun n ↦ totalOrderedVariation (μs n : Measure S) (μ₀ : Measure S))
      atTop (𝓝 0))
    {E : Set S} (hE : MeasurableSet E) (hUp : IsUpperSet E) :
    Tendsto (fun n ↦ (μs n : Measure S) E) atTop (𝓝 ((μ₀ : Measure S) E)) := by
  have hreal : Tendsto (fun n ↦ (μs n : Measure S).real E) atTop
      (𝓝 ((μ₀ : Measure S).real E)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hγ
    simpa only [Real.norm_eq_abs] using
      abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet hE hUp
  have hofReal := ENNReal.continuous_ofReal.tendsto _ |>.comp hreal
  simpa only [Function.comp_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ E)] using hofReal

/-- On any partially ordered Polish Borel space with an order-closed topology, if a sequence `μs`
of Borel probability measures is tight and `totalOrderedVariation (μs n) μ₀ → 0`, then `μs`
converges weakly to `μ₀`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_tendsto_totalOrderedVariation
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S]
    {μs : ℕ → ProbabilityMeasure S} {μ₀ : ProbabilityMeasure S}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure S)))
    (hγ : Tendsto (fun n ↦ totalOrderedVariation (μs n : Measure S) (μ₀ : Measure S))
      atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ₀) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hTight_sub : IsTightMeasureSet (Set.range fun k ↦ (μs (ns k) : Measure S)) :=
    hTight.subset <| by rintro _ ⟨k, rfl⟩; exact ⟨ns k, rfl⟩
  obtain ⟨ν, φ, hφ, hweak⟩ := exists_subseq_tendsto_probabilityMeasure hTight_sub
  have hγ_sub : Tendsto
      (fun j ↦ totalOrderedVariation (μs (ns (φ j)) : Measure S) (μ₀ : Measure S))
      atTop (𝓝 0) := hγ.comp (hns.comp hφ.tendsto_atTop)
  have hdom₁ : IsStochasticallyDominated (μ₀ : Measure S) (ν : Measure S) := by
    refine isStochasticallyDominated_iff_forall_isClosed_isUpperSet.2 ⟨by simp, fun C hC hUp ↦ ?_⟩
    have htend := tendsto_measure_of_tendsto_totalOrderedVariation_upperSet
      (μs := fun j ↦ μs (ns (φ j))) hγ_sub hC.measurableSet hUp
    exact htend.limsup_eq ▸ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hC
  have hdom₂ : IsStochasticallyDominated (ν : Measure S) (μ₀ : Measure S) := by
    refine isStochasticallyDominated_iff_forall_isOpen_isUpperSet.2 ⟨by simp, fun U hU hUp ↦ ?_⟩
    have htend := tendsto_measure_of_tendsto_totalOrderedVariation_upperSet
      (μs := fun j ↦ μs (ns (φ j))) hγ_sub hU.measurableSet hUp
    exact htend.liminf_eq ▸ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU
  have heq : ν = μ₀ :=
    ProbabilityMeasure.toMeasure_injective (eq_of_isStochasticallyDominated_comm hdom₂ hdom₁)
  exact ⟨φ, heq ▸ hweak⟩

end WeakConvergence

/-! ### Compact Order Intervals and Completeness -/

section Completeness

/-- Order-interval compactness condition: for every compact `K ⊆ S`, the order hull
`upperClosure K ∩ lowerClosure K` is compact. -/
class HasCompactOrderIntervals (S : Type*) [TopologicalSpace S] [Preorder S] : Prop where
  /-- Compactness of `upperClosure K ∩ lowerClosure K` for compact `K`. -/
  isCompact_upperClosure_inter_lowerClosure :
    ∀ ⦃K : Set S⦄, IsCompact K → IsCompact ((upperClosure K : Set S) ∩ (lowerClosure K : Set S))

/-- Unfolding equivalence for `HasCompactOrderIntervals`. -/
theorem hasCompactOrderIntervals_iff (S : Type*) [TopologicalSpace S] [Preorder S] :
    HasCompactOrderIntervals S ↔ ∀ ⦃K : Set S⦄, IsCompact K →
      IsCompact ((upperClosure K : Set S) ∩ (lowerClosure K : Set S)) :=
  ⟨fun h ↦ h.isCompact_upperClosure_inter_lowerClosure, fun h ↦ ⟨h⟩⟩

/-- Under `EqualityOrder S`, `upperClosure K ∩ lowerClosure K = K`, so `HasCompactOrderIntervals`
holds unconditionally. -/
instance {S : Type*} [TopologicalSpace S] : HasCompactOrderIntervals (EqualityOrder S) where
  isCompact_upperClosure_inter_lowerClosure K hK := by
    have heq : ((upperClosure K : Set (EqualityOrder S)) ∩
        (lowerClosure K : Set (EqualityOrder S))) = K := by
      ext x; simp [mem_upperClosure, mem_lowerClosure]
    rw [heq]
    exact hK

/-- Every compact preordered space with an order-closed topology satisfies
`HasCompactOrderIntervals`. -/
instance {S : Type*} [TopologicalSpace S] [Preorder S] [CompactSpace S] [OrderClosedTopology S] :
    HasCompactOrderIntervals S where
  isCompact_upperClosure_inter_lowerClosure _ hK :=
    (hK.isClosed_upperClosure_inter_lowerClosure hK).isCompact

/-- Sufficient criterion for `HasCompactOrderIntervals` in an order-closed `CompactIccSpace`: every
nonempty compact subset is contained in some closed order interval `Set.Icc a b`. -/
theorem HasCompactOrderIntervals.of_compactIccSpace {S : Type*} [TopologicalSpace S] [Preorder S]
    [OrderClosedTopology S] [CompactIccSpace S]
    (hBdd : ∀ ⦃K : Set S⦄, IsCompact K → K.Nonempty → ∃ a b : S, K ⊆ Set.Icc a b) :
    HasCompactOrderIntervals S where
  isCompact_upperClosure_inter_lowerClosure K hK := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨a, b, hKab⟩ := hBdd hK hne
      refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset
        (hK.isClosed_upperClosure_inter_lowerClosure hK) fun x hx ↦ ?_
      obtain ⟨k₁, hk₁, hk₁x⟩ := mem_upperClosure.1 hx.1
      obtain ⟨k₂, hk₂, hxk₂⟩ := mem_lowerClosure.1 hx.2
      exact ⟨(hKab hk₁).1.trans hk₁x, hxk₂.trans (hKab hk₂).2⟩

instance : HasCompactOrderIntervals ℝ :=
  HasCompactOrderIntervals.of_compactIccSpace fun _ hK _ ↦ by
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    exact ⟨a, b, fun x hx ↦ ⟨ha hx, hb hx⟩⟩

instance {n : ℕ} : HasCompactOrderIntervals (Fin n → ℝ) :=
  HasCompactOrderIntervals.of_compactIccSpace fun K hK _ ↦ by
    choose a ha using fun i : Fin n ↦ (hK.image (continuous_apply i)).bddBelow
    choose b hb using fun i : Fin n ↦ (hK.image (continuous_apply i)).bddAbove
    exact ⟨a, b, fun x hx ↦ ⟨fun i ↦ ha i ⟨x, hx, rfl⟩, fun i ↦ hb i ⟨x, hx, rfl⟩⟩⟩

section CompletenessProof

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [PartialOrder S] [OrderClosedTopology S]

private lemma isTightMeasureSet_of_cauchy_totalOrderedVariation [HasCompactOrderIntervals S]
    {μs : ℕ → ProbabilityMeasure S}
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      totalOrderedVariation (μs m : Measure S) (μs n : Measure S) < ε) :
    IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure S)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  rcases eq_or_ne δ ∞ with rfl | hδ_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
  set ε : ℝ := δ.toReal / 4 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hsingle : ∀ k : ℕ, ∃ K : Set S, IsCompact K ∧
      (μs k : Measure S) Kᶜ ≤ ENNReal.ofReal ε := fun k ↦ by
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μs k : Measure S)))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨K, hK, htail _ rfl⟩
  choose Ks hKs_comp hKs_tail using hsingle
  let K : Set S := ⋃ k ∈ Finset.range (N + 1), Ks k
  have hK_comp : IsCompact K := (Finset.range (N + 1)).isCompact_biUnion fun k _ ↦ hKs_comp k
  have hK_le : ∀ k ≤ N, (μs k : Measure S) Kᶜ ≤ ENNReal.ofReal ε := fun k hk ↦ by
    have hsub : Kᶜ ⊆ (Ks k)ᶜ := compl_subset_compl.2 <|
      subset_biUnion_of_mem (u := Ks) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact ((μs k : Measure S).mono hsub).trans (hKs_tail k)
  let Kbar : Set S := (upperClosure K : Set S) ∩ (lowerClosure K : Set S)
  have hKbar_comp : IsCompact Kbar :=
    HasCompactOrderIntervals.isCompact_upperClosure_inter_lowerClosure hK_comp
  have hK_sub_Kbar : K ⊆ Kbar := fun x hx ↦ ⟨subset_upperClosure hx, subset_lowerClosure hx⟩
  refine ⟨Kbar, hKbar_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_or_gt n N with hn | hn
  · calc (μs n : Measure S) Kbarᶜ
        ≤ (μs n : Measure S) Kᶜ := (μs n : Measure S).mono (compl_subset_compl.2 hK_sub_Kbar)
      _ ≤ ENNReal.ofReal ε := hK_le n hn
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (by linarith)
      _ = δ := ENNReal.ofReal_toReal hδ_top
  · have hγ : totalOrderedVariation (μs N : Measure S) (μs n : Measure S) < ε :=
      hN N n le_rfl hn.le
    have hμN_Kc : (μs N : Measure S).real Kᶜ ≤ ε := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_le N le_rfl)
      rwa [ENNReal.toReal_ofReal hε.le, ← measureReal_def] at hm
    have hup_cl : IsClosed (upperClosure K : Set S) := hK_comp.isClosed_upperClosure
    have hlow_cl : IsClosed (lowerClosure K : Set S) := hK_comp.isClosed_lowerClosure
    have h1 := abs_measureReal_sub_le_totalOrderedVariation_of_isLowerSet
      (μ := (μs n : Measure S)) (ν := (μs N : Measure S))
      hup_cl.measurableSet.compl (UpperSet.upper _).compl
    have h2 := abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet
      (μ := (μs n : Measure S)) (ν := (μs N : Measure S))
      hlow_cl.measurableSet.compl (LowerSet.lower _).compl
    rw [totalOrderedVariation_comm] at hγ
    have hN_up : (μs N : Measure S).real (upperClosure K : Set S)ᶜ ≤ ε :=
      (measureReal_mono (compl_subset_compl.2 subset_upperClosure)).trans hμN_Kc
    have hN_low : (μs N : Measure S).real (lowerClosure K : Set S)ᶜ ≤ ε :=
      (measureReal_mono (compl_subset_compl.2 subset_lowerClosure)).trans hμN_Kc
    have hcompl_eq : Kbarᶜ = (upperClosure K : Set S)ᶜ ∪ (lowerClosure K : Set S)ᶜ :=
      compl_inter _ _
    have hreal_le : (μs n : Measure S).real Kbarᶜ ≤ δ.toReal := by
      have hunion := measureReal_union_le (μ := (μs n : Measure S))
        (upperClosure K : Set S)ᶜ (lowerClosure K : Set S)ᶜ
      rw [← hcompl_eq] at hunion
      have hb₁ := (le_abs_self _).trans h1
      have hb₂ := (le_abs_self _).trans h2
      linarith
    have hm := ENNReal.ofReal_le_ofReal hreal_le
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal hδ_top] at hm

private lemma le_orderedAffinity_of_tendsto_probabilityMeasure
    {αs βs : ℕ → ProbabilityMeasure S} {α_lim β_lim : ProbabilityMeasure S}
    (hα_tight : IsTightMeasureSet (Set.range fun k ↦ (αs k : Measure S)))
    (hβ_tight : IsTightMeasureSet (Set.range fun k ↦ (βs k : Measure S)))
    (hα_lim : Tendsto αs atTop (𝓝 α_lim))
    (hβ_lim : Tendsto βs atTop (𝓝 β_lim))
    {c : ℝ} (hc : 0 ≤ c)
    (h_aff : ∀ k : ℕ, c < orderedAffinity (αs k : Measure S) (βs k : Measure S)) :
    c ≤ orderedAffinity (α_lim : Measure S) (β_lim : Measure S) := by
  have hex : ∀ k : ℕ, ∃ μ₀ ν₀ : Measure S,
      IsMaxOrderedComponentPair (αs k : Measure S) (βs k : Measure S) μ₀ ν₀ := fun k ↦
    exists_isMaxOrderedComponentPair (αs k : Measure S) (βs k : Measure S)
  choose μ₀s ν₀s hmax using hex
  have hpair₀ : ∀ k, IsOrderedComponentPair (αs k : Measure S) (βs k : Measure S)
      (μ₀s k) (ν₀s k) := fun k ↦ (hmax k).isOrderedComponentPair
  have hmass₀ : ∀ k, (μ₀s k).real Set.univ =
      orderedAffinity (αs k : Measure S) (βs k : Measure S) :=
    fun k ↦ (isMaxOrderedComponentPair_iff_eq_orderedAffinity.1 (hmax k)).2
  let rs : ℕ → ℝ := fun k ↦ c / (μ₀s k).real Set.univ
  let μ_t : ℕ → Measure S := fun k ↦ ENNReal.ofReal (rs k) • μ₀s k
  let ν_t : ℕ → Measure S := fun k ↦ ENNReal.ofReal (rs k) • ν₀s k
  have hrs_bounds : ∀ k, 0 ≤ rs k ∧ rs k ≤ 1 := fun k ↦ by
    have hgt : c < (μ₀s k).real Set.univ := hmass₀ k ▸ h_aff k
    have hpos : 0 < (μ₀s k).real Set.univ := lt_of_le_of_lt hc hgt
    exact ⟨div_nonneg hc hpos.le, div_le_one_of_le₀ hgt.le hpos.le⟩
  have hpair_t : ∀ k, IsOrderedComponentPair (αs k : Measure S) (βs k : Measure S)
      (μ_t k) (ν_t k) := fun k ↦ by
    have hsm := (hpair₀ k).smul (ENNReal.ofReal (rs k))
    have h1 : ENNReal.ofReal (rs k) ≤ 1 := ENNReal.ofReal_le_one.2 (hrs_bounds k).2
    refine isOrderedComponentPair_iff.2 ⟨Measure.le_iff.2 fun A _ ↦ ?_,
      Measure.le_iff.2 fun A _ ↦ ?_, hsm.isStochasticallyDominated⟩
    · calc (μ_t k) A = ENNReal.ofReal (rs k) * μ₀s k A := by simp [μ_t, smul_eq_mul]
        _ ≤ 1 * μ₀s k A := mul_le_mul_left h1 _
        _ ≤ (αs k : Measure S) A := by simpa using Measure.measure_mono_left (hpair₀ k).le_left A
    · calc (ν_t k) A = ENNReal.ofReal (rs k) * ν₀s k A := by simp [ν_t, smul_eq_mul]
        _ ≤ 1 * ν₀s k A := mul_le_mul_left h1 _
        _ ≤ (βs k : Measure S) A := by simpa using Measure.measure_mono_left (hpair₀ k).le_right A
  have hmass_t : ∀ k, (μ_t k).real Set.univ = c := fun k ↦ by
    have hgt : c < (μ₀s k).real Set.univ := hmass₀ k ▸ h_aff k
    have hpos : (μ₀s k).real Set.univ ≠ 0 := (lt_of_le_of_lt hc hgt).ne'
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hrs_bounds k).1, ← measureReal_def]
    exact div_mul_cancel₀ c hpos
  have hμ_tight : IsTightMeasureSet (Set.range μ_t) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, htail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hα_tight ε hε
    exact ⟨K, hK, fun _ ⟨k, hk⟩ ↦
      hk ▸ (Measure.measure_mono_left (hpair_t k).le_left Kᶜ).trans (htail _ ⟨k, rfl⟩)⟩
  obtain ⟨μ_star, φ₁, hμ_fin, hφ₁, -, hweak_μ⟩ := TauCeti.finite_measure_subseq_limit μ_t 1
    (fun k ↦ (Measure.measure_mono_left (hpair_t k).le_left .univ).trans_eq (by simp)) hμ_tight
  have hν_tight : IsTightMeasureSet (Set.range fun j ↦ ν_t (φ₁ j)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, htail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hβ_tight ε hε
    exact ⟨K, hK, fun _ ⟨j, hj⟩ ↦
      hj ▸ (Measure.measure_mono_left (hpair_t (φ₁ j)).le_right Kᶜ).trans (htail _ ⟨φ₁ j, rfl⟩)⟩
  obtain ⟨ν_star, φ₂, hν_fin, hφ₂, -, hweak_ν⟩ :=
    TauCeti.finite_measure_subseq_limit (fun j ↦ ν_t (φ₁ j)) 1
      (fun j ↦ (Measure.measure_mono_left (hpair_t (φ₁ j)).le_right .univ).trans_eq (by simp))
      hν_tight
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let μ_tf : ℕ → FiniteMeasure S := fun j ↦ ⟨μ_t (φ j), (hpair_t (φ j)).isFiniteMeasure_left⟩
  let ν_tf : ℕ → FiniteMeasure S := fun j ↦ ⟨ν_t (φ j), (hpair_t (φ j)).isFiniteMeasure_right⟩
  have hμ_tend : Tendsto μ_tf atTop (𝓝 ⟨μ_star, hμ_fin⟩) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ (hweak_μ g).comp hφ₂.tendsto_atTop
  have hν_tend : Tendsto ν_tf atTop (𝓝 ⟨ν_star, hν_fin⟩) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ hweak_ν g
  have hα_tend : Tendsto (fun j ↦ (αs (φ j)).toFiniteMeasure) atTop (𝓝 α_lim.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1
      (hα_lim.comp hφ.tendsto_atTop)
  have hβ_tend : Tendsto (fun j ↦ (βs (φ j)).toFiniteMeasure) atTop (𝓝 β_lim.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1
      (hβ_lim.comp hφ.tendsto_atTop)
  have hle_l : μ_star ≤ (α_lim : Measure S) :=
    le_of_tendsto_finiteMeasure_of_le hμ_tend hα_tend (.of_forall fun j ↦ (hpair_t (φ j)).le_left)
  have hle_r : ν_star ≤ (β_lim : Measure S) :=
    le_of_tendsto_finiteMeasure_of_le hν_tend hβ_tend (.of_forall fun j ↦ (hpair_t (φ j)).le_right)
  have hdom : IsStochasticallyDominated μ_star ν_star :=
    isStochasticallyDominated_of_tendsto_finiteMeasure hμ_tend hν_tend
      fun j ↦ (hpair_t (φ j)).isStochasticallyDominated
  let _ : IsFiniteMeasure μ_star := hμ_fin
  have hmass_eq : μ_star.real Set.univ = c := by
    have h1 : Tendsto (fun j ↦ ∫ x, (1 : S →ᵇ ℝ) x ∂μ_t (φ j)) atTop
        (𝓝 (∫ x, (1 : S →ᵇ ℝ) x ∂μ_star)) := (hweak_μ 1).comp hφ₂.tendsto_atTop
    have hfn : (fun j ↦ ∫ x, (1 : S →ᵇ ℝ) x ∂μ_t (φ j)) = fun _ ↦ c := funext fun j ↦ by
      let _ : IsFiniteMeasure (μ_t (φ j)) := (hpair_t (φ j)).isFiniteMeasure_left
      simpa using hmass_t (φ j)
    rw [hfn, show ∫ x, (1 : S →ᵇ ℝ) x ∂μ_star = μ_star.real Set.univ by simp] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact hmass_eq ▸ le_orderedAffinity_of_isOrderedComponentPair
    (isOrderedComponentPair_iff.2 ⟨hle_l, hle_r, hdom⟩)

/-- Every Cauchy sequence of Borel probability measures with respect to `totalOrderedVariation` on
a partially ordered Polish Borel space satisfying `HasCompactOrderIntervals` converges in
`totalOrderedVariation` to a Borel probability measure. -/
theorem exists_tendsto_of_cauchySeq_totalOrderedVariation [HasCompactOrderIntervals S]
    {μs : ℕ → ProbabilityMeasure S}
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      totalOrderedVariation (μs m : Measure S) (μs n : Measure S) < ε) :
    ∃ μ_star : ProbabilityMeasure S,
      Tendsto (fun n ↦ totalOrderedVariation (μs n : Measure S) (μ_star : Measure S))
        atTop (𝓝 0) := by
  have hTight := isTightMeasureSet_of_cauchy_totalOrderedVariation hcauchy
  obtain ⟨μ_star, ψ, hψ, hweak⟩ := exists_subseq_tendsto_probabilityMeasure hTight
  refine ⟨μ_star, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  set ε : ℝ := min (δ / 3) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h1_sub_ε : 0 ≤ 1 - ε := by linarith [min_le_right (δ / 3) (1 / 2)]
  obtain ⟨N, hN⟩ := hcauchy ε hε_pos
  refine ⟨N, fun m hm ↦ ?_⟩
  let αs : ℕ → ProbabilityMeasure S := fun k ↦ μs (ψ (k + N))
  let ν_const : ℕ → ProbabilityMeasure S := fun _ ↦ μs m
  have hα_lim : Tendsto αs atTop (𝓝 μ_star) :=
    hweak.comp (tendsto_add_atTop_nat N)
  have hα_tight : IsTightMeasureSet (Set.range fun k ↦ (αs k : Measure S)) :=
    hTight.subset <| by rintro _ ⟨k, rfl⟩; exact ⟨ψ (k + N), rfl⟩
  have hν_tight : IsTightMeasureSet (Set.range fun k ↦ (ν_const k : Measure S)) :=
    (isTightMeasureSet_singleton (μ := (μs m : Measure S))).subset <| by
      rintro _ ⟨_, rfl⟩; exact rfl
  have hN_le : ∀ k : ℕ, N ≤ ψ (k + N) := fun k ↦
    (Nat.le_add_left N k).trans (hψ.id_le (k + N))
  have h_aff₁ : ∀ k : ℕ, 1 - ε < orderedAffinity (αs k : Measure S) (μs m : Measure S) :=
    fun k ↦ by
      have hlt := hN (ψ (k + N)) m (hN_le k) hm
      have hle := orderedAffinity_le_one (μs m : Measure S) (αs k : Measure S)
      rw [totalOrderedVariation_def] at hlt
      linarith
  have h_aff₂ : ∀ k : ℕ, 1 - ε < orderedAffinity (μs m : Measure S) (αs k : Measure S) :=
    fun k ↦ by
      have hlt := hN m (ψ (k + N)) hm (hN_le k)
      have hle := orderedAffinity_le_one (αs k : Measure S) (μs m : Measure S)
      rw [totalOrderedVariation_def] at hlt
      linarith
  have hbound₁ : 1 - ε ≤ orderedAffinity (μ_star : Measure S) (μs m : Measure S) :=
    le_orderedAffinity_of_tendsto_probabilityMeasure hα_tight hν_tight hα_lim tendsto_const_nhds
      h1_sub_ε h_aff₁
  have hbound₂ : 1 - ε ≤ orderedAffinity (μs m : Measure S) (μ_star : Measure S) :=
    le_orderedAffinity_of_tendsto_probabilityMeasure hν_tight hα_tight tendsto_const_nhds hα_lim
      h1_sub_ε h_aff₂
  have hnn := totalOrderedVariation_nonneg (μs m : Measure S) (μ_star : Measure S)
  have h2ε : totalOrderedVariation (μs m : Measure S) (μ_star : Measure S) ≤ 2 * ε := by
    rw [totalOrderedVariation_def]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [min_le_left (δ / 3) (1 / 2)]

/-- Completeness of `TotalOrderedVariationSpace S` under `HasCompactOrderIntervals S`. -/
instance [HasCompactOrderIntervals S] : CompleteSpace (TotalOrderedVariationSpace S) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨μ_star, hlim⟩ := exists_tendsto_of_cauchySeq_totalOrderedVariation
      (μs := fun n ↦ (u n).toProbabilityMeasure) fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
        exact ⟨N, fun m n hm hn ↦ by
          simpa only [dist_totalOrderedVariationSpace] using hN m hm n hn⟩
    refine ⟨⟨μ_star⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnn := totalOrderedVariation_nonneg ((u n).toProbabilityMeasure : Measure S)
      (μ_star : Measure S)
    have hlt := hN n hn
    rw [dist_totalOrderedVariationSpace]
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt

/-- Completeness of `BhattacharyaSpace S` under `HasCompactOrderIntervals S`, deduced from
`CompleteSpace (TotalOrderedVariationSpace S)` via `γ ≤ β ≤ 2 γ`. -/
instance [HasCompactOrderIntervals S] : CompleteSpace (BhattacharyaSpace S) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    let v : ℕ → TotalOrderedVariationSpace S := fun n ↦ ⟨(u n).toProbabilityMeasure⟩
    have hv : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [dist_totalOrderedVariationSpace]
        have hlt := hN m hm n hn
        rw [dist_bhattacharyaSpace] at hlt
        exact (totalOrderedVariation_le_bhattacharyaDist _ _).trans_lt hlt⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
    refine ⟨⟨x.toProbabilityMeasure⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := bhattacharyaDist_le_two_mul_totalOrderedVariation
      ((u n).toProbabilityMeasure : Measure S) (x.toProbabilityMeasure : Measure S)
    have h2 : dist (v n) x < ε / 2 := hN n hn
    rw [dist_bhattacharyaSpace]
    rw [dist_totalOrderedVariationSpace] at h2
    linarith

end CompletenessProof

/-- Specialization of Bhattacharya completeness to Euclidean spaces `Fin n → ℝ` with the pointwise
partial order. -/
theorem completeSpace_bhattacharyaSpace_fin_real (n : ℕ) :
    CompleteSpace (BhattacharyaSpace (Fin n → ℝ)) :=
  inferInstance

end Completeness

/-! ### Non-Vacuity Sanity Checks -/

section SanityChecks

/-- For the shifted two-point laws `μ = (δ₁ + δ₂) / 2` and `ν = (δ₀ + δ₁) / 2` on `ℝ`,
`totalOrderedVariation μ ν = 1 / 2` whereas `MeasureTheory.tvDist μ ν = 1`, witnessing strict
inequality `totalOrderedVariation μ ν < MeasureTheory.tvDist μ ν` on a complete space satisfying
`HasCompactOrderIntervals ℝ`. -/
theorem totalOrderedVariation_bernoulli_example_lt_tvDist :
    let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    totalOrderedVariation μ ν = 1 / 2 ∧ totalOrderedVariation μ ν < MeasureTheory.tvDist μ ν := by
  intro μ ν
  obtain ⟨h₁, h₂⟩ := orderedAffinity_bernoulli_example_values
  have hγ : totalOrderedVariation μ ν = 1 / 2 := by
    rw [totalOrderedVariation_def, h₁, h₂]; ring
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨hγ, ?_⟩
  have hsub := sSup_abs_measureReal_sub_eq_tvDist_div_two μ ν
  have hbdd : BddAbove {r : ℝ | ∃ B : Set ℝ, MeasurableSet B ∧ r = |μ.real B - ν.real B|} :=
    ⟨1, by
      rintro _ ⟨B, _, rfl⟩
      have hμ_le : μ.real B ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ B)
      have hν_le : ν.real B ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := ν) (subset_univ B)
      rw [abs_le]
      constructor <;>
        linarith [measureReal_nonneg (μ := μ) (s := B), measureReal_nonneg (μ := ν) (s := B)]⟩
  have h2 : |(μ.real ({2} : Set ℝ)) - (ν.real ({2} : Set ℝ))| = 1 / 2 := by
    simp [μ, ν, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (2 : ℝ))]
  have hle : (1 / 2 : ℝ) ≤ MeasureTheory.tvDist μ ν / 2 := by
    rw [← hsub, ← h2]
    exact le_csSup hbdd ⟨{2}, measurableSet_singleton 2, rfl⟩
  linarith

end SanityChecks

end Papers.arxiv_2410_00472
