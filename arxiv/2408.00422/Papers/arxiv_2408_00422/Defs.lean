module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import PaperLib.Analysis.ConservationLaw.YoungMeasureCompactness
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.PosPart

/-!
# Core Definitions for Graphon Ginzburg--Landau Functionals

This module defines the reference measure space, step-interval embeddings of finite graphs and
graph functions, graph cuts, bridges to `TauCeti.DenseGraphLimits.{SymmKernel,Graphon}`, the
narrow-topology carriers `YoungMeasureSpace` and `BoundedYoungMeasure`, discrete and
continuum Ginzburg--Landau, Dirichlet, and total-variation functionals, and truncation
well-posedness estimates for *Ginzburg--Landau Functionals in the Large-Graph Limit*
(`arXiv:2408.00422v2`).

## Main declarations

- **Reference domain and probability measures**: `unitOpenInterval`, `unitMeasure`,
  `instIsProbabilityMeasureUnitMeasure`, `unitProdMeasure`,
  `instIsProbabilityMeasureUnitProdMeasure`, `unitMeasure_unitOpenInterval`,
  `ae_mem_unitOpenInterval`.
- **Step intervals, step graph functions, and step graphons**: `stepInterval`,
  `measurableSet_stepInterval`, `stepInterval_subset_unitOpenInterval`,
  `pairwise_disjoint_stepInterval`, `iUnion_stepInterval_eq_unitOpenInterval`,
  `volume_stepInterval`, `unitMeasure_real_stepInterval`, `stepGraphFunction`,
  `integral_comp_stepGraphFunction`, `isBoundedYoungMeasure_dirac_stepGraphFunction`,
  `stepGraphonFn`, `integral_stepGraphonFn_mul_comp`, `stepGraphonSymmKernel`, `graphonOfFunction`.
- **Graph cuts and Young measure spaces**: `graphCutSet`, `graphCut`, `IsBinaryGraphFn`,
  `graphCut_eq_graphCutSet`, `TendstoWeakStarLInf`, `TendstoNarrowly`, `YoungMeasureSpace`,
  `YoungMeasureSpace.tendsto_iff_tendstoNarrowly`, `BoundedYoungMeasure`,
  `BoundedYoungMeasure.tendsto_iff_tendstoNarrowly`.
- **Double-well potential and discrete / continuum functionals**: `doubleWell`, `graphDirichlet`,
  `graphGL`, `graphTV`, `graphDirichlet_eq_two_mul_graphTV_of_isBinary`,
  `graphDirichlet_eq_eight_div_sq_mul_graphCut`, `graphonFunctional`, `graphonDirichlet`,
  `graphonDoubleWell`, `graphonGL`, `IsBinaryYoungMeasure`, `graphonTV`,
  `graphonDirichlet_dirac_stepGraphFunction`, `graphonDoubleWell_dirac_stepGraphFunction`,
  `graphonGL_dirac_stepGraphFunction`, `graphonDirichlet_eq_graphonTV_of_isBinary`.
- **Truncation well-posedness**: `truncation`, `abs_truncation_le`, `abs_truncation_sub_le`,
  `sq_truncation_sub_le`, `doubleWell_truncation_le`, `graphonDirichlet_truncation_le`,
  `graphonDoubleWell_truncation_le`, `graphonGL_truncation_le`, `graphGL_truncation_le`,
  `abs_le_one_of_isMinOn_graphGL`, `ae_abs_le_one_of_isMinOn_graphonGL`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`):
- `\label{sec: graphons}`, `\label{eq: step graphon}`:
  `unitOpenInterval`, `unitMeasure`, `unitProdMeasure`, `stepInterval`, `stepGraphonFn`,
  `stepGraphonSymmKernel`, `graphonOfFunction`.
- `\label{eq: graph-cut dirichlet form}`, `\label{rmk: graph-cut equivalence}`:
  `graphCutSet`, `graphCut`, `graphCut_eq_graphCutSet`, `stepGraphFunction`, `IsBinaryGraphFn`,
  `doubleWell`, `graphDirichlet`, `graphGL`, `graphTV`,
  `graphDirichlet_eq_eight_div_sq_mul_graphCut`.
- `\label{def: ym}`, `\label{eq: graphon TV}`:
  `TendstoWeakStarLInf`, `TendstoNarrowly`, `YoungMeasureSpace`, `BoundedYoungMeasure`,
  `graphonFunctional`, `graphonDirichlet`, `graphonDoubleWell`, `graphonGL`,
  `IsBinaryYoungMeasure`, `graphonTV`, `graphonDirichlet_eq_graphonTV_of_isBinary`.
- `\label{sec: well-posedness}`: `truncation`, `doubleWell_truncation_le`,
  `graphonDirichlet_truncation_le`, `graphonDoubleWell_truncation_le`, `graphonGL_truncation_le`,
  `graphGL_truncation_le`, `abs_le_one_of_isMinOn_graphGL`, `ae_abs_le_one_of_isMinOn_graphonGL`.

## Formalization Notes

1. In `\label{rmk: graph-cut equivalence}`, on binary functions `u : Fin n → {-1, 1}`,
   `graphDirichlet n A u = (8 / n^2) * graphCut A u`
   (`graphDirichlet_eq_eight_div_sq_mul_graphCut`), differing from `graphCut A u` by `8 / n^2`.
2. In `\label{eq: graph TV discrete}`, the `1 / n^2` normalization is omitted in the first line
   while present via the step-graphon integral in `\label{eq: graph TV}`; `graphTV` uses the
   normalized `1 / n^2` scaling matching the step-graphon integral, while the continuum `TV^W` and
   the `Γ`-limit of `graphGL` carry an extra factor `2`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2408_00422

/-! ### 1. Reference Domain and Probability Measures -/

/-- The reference open unit interval `(0, 1) ⊆ ℝ`. -/
def unitOpenInterval : Set ℝ := Set.Ioo (0 : ℝ) 1

/-- Definitional characterization of `unitOpenInterval`. -/
theorem unitOpenInterval_def : unitOpenInterval = Set.Ioo (0 : ℝ) 1 := rfl

/-- Membership characterization for `unitOpenInterval`. -/
@[simp]
theorem mem_unitOpenInterval {x : ℝ} : x ∈ unitOpenInterval ↔ 0 < x ∧ x < 1 := Iff.rfl

/-- `unitOpenInterval` is measurable. -/
theorem measurableSet_unitOpenInterval : MeasurableSet unitOpenInterval := measurableSet_Ioo

/-- Lebesgue measure restricted to `(0, 1)`. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional characterization of `unitMeasure`. -/
theorem unitMeasure_def : unitMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- `unitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitMeasure : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Ioo]⟩

/-- The product Lebesgue measure on `(0, 1) × (0, 1)`. -/
noncomputable def unitProdMeasure : Measure (ℝ × ℝ) := unitMeasure.prod unitMeasure

/-- Definitional characterization of `unitProdMeasure`. -/
theorem unitProdMeasure_def : unitProdMeasure = unitMeasure.prod unitMeasure := rfl

/-- `unitProdMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureUnitProdMeasure : IsProbabilityMeasure unitProdMeasure := by
  unfold unitProdMeasure
  infer_instance

/-- The total mass of `unitOpenInterval` under `unitMeasure` is `1`. -/
@[simp]
theorem unitMeasure_unitOpenInterval : unitMeasure unitOpenInterval = 1 := by
  simp [unitMeasure, unitOpenInterval, Real.volume_Ioo]

/-- Points are almost everywhere in `unitOpenInterval` with respect to `unitMeasure`. -/
theorem ae_mem_unitOpenInterval : ∀ᵐ x ∂unitMeasure, x ∈ unitOpenInterval := by
  rw [unitMeasure_def, unitOpenInterval_def]
  exact ae_restrict_mem measurableSet_Ioo

/-! ### 2. Step Intervals, Step Graph Functions, and Step Graphons -/

/-- The `i`-th step interval partitioning `(0, 1)` into `n` subintervals of equal length `1 / n`:
`I_0 = (0, 1 / n)` and `I_i = [i / n, (i + 1) / n)` for `i > 0`. -/
noncomputable def stepInterval (n : ℕ) (i : Fin n) : Set ℝ :=
  if i.val = 0 then Set.Ioo (0 : ℝ) (1 / (n : ℝ))
  else Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))

/-- Definitional unfolding of `stepInterval`. -/
theorem stepInterval_def (n : ℕ) (i : Fin n) :
    stepInterval n i =
      if i.val = 0 then Set.Ioo (0 : ℝ) (1 / (n : ℝ))
      else Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ)) := rfl

/-- For `i = 0`, `stepInterval n i = (0, 1 / n)`. -/
@[simp]
theorem stepInterval_zero {n : ℕ} (i : Fin n) (hi : i.val = 0) :
    stepInterval n i = Set.Ioo (0 : ℝ) (1 / (n : ℝ)) := by
  simp [stepInterval, hi]

/-- For `i ≠ 0`, `stepInterval n i = [i / n, (i + 1) / n)`. -/
@[simp]
theorem stepInterval_of_ne_zero {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    stepInterval n i = Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ)) := by
  simp [stepInterval, hi]

/-- Every step interval is a Borel measurable set. -/
theorem measurableSet_stepInterval (n : ℕ) (i : Fin n) : MeasurableSet (stepInterval n i) := by
  unfold stepInterval
  split_ifs
  · exact measurableSet_Ioo
  · exact measurableSet_Ico

/-- Every step interval is contained in `unitOpenInterval = (0, 1)`. -/
theorem stepInterval_subset_unitOpenInterval (n : ℕ) (i : Fin n) :
    stepInterval n i ⊆ unitOpenInterval := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  intro x hx
  unfold stepInterval at hx
  split_ifs at hx with h0
  · refine ⟨hx.1, hx.2.trans_le ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast (Fin.pos i)
  · have hi_pos : (0 : ℝ) < (i.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hi_le : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    refine ⟨lt_of_lt_of_le (div_pos hi_pos hn_pos) hx.1, hx.2.trans_le ?_⟩
    rwa [div_le_one hn_pos]

/-- Distinct step intervals are pairwise disjoint. -/
theorem pairwise_disjoint_stepInterval (n : ℕ) : Pairwise (Disjoint on stepInterval n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hsub : ∀ k : Fin n, stepInterval n k ⊆
      Set.Ico ((k.val : ℝ) / (n : ℝ)) (((k.val : ℝ) + 1) / (n : ℝ)) := fun k ↦ by
    unfold stepInterval
    split_ifs with hk
    · simp only [hk, Nat.cast_zero, zero_div, zero_add]
      exact Set.Ioo_subset_Ico_self
    · exact Subset.rfl
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hxi' := hsub i hxi
  have hxj' := hsub j hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i.val : ℝ) + 1) / (n : ℝ) ≤ (j.val : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn_pos.le
    linarith [hxi'.2, hxj'.1]
  · have hle : ((j.val : ℝ) + 1) / (n : ℝ) ≤ (i.val : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hn_pos.le
    linarith [hxj'.2, hxi'.1]

/-- For `0 < n`, the step intervals partition `unitOpenInterval = (0, 1)`. -/
theorem iUnion_stepInterval_eq_unitOpenInterval {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, stepInterval n i) = unitOpenInterval := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (stepInterval_subset_unitOpenInterval n)
  · intro x hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnx_nonneg : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1.le hn_pos.le
    have hnx_lt : x * (n : ℝ) < (n : ℝ) := by
      simpa using mul_lt_mul_of_pos_right hx.2 hn_pos
    set k : ℕ := ⌊x * (n : ℝ)⌋₊
    have hk_lt : k < n := (Nat.floor_lt hnx_nonneg).mpr hnx_lt
    refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    have hfloor_le : (k : ℝ) ≤ x * (n : ℝ) := Nat.floor_le hnx_nonneg
    have hlt_floor : x * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (x * (n : ℝ))
    by_cases hk0 : k = 0
    · rw [stepInterval_zero ⟨k, hk_lt⟩ hk0]
      refine ⟨hx.1, ?_⟩
      rw [lt_div_iff₀ hn_pos]
      simpa [hk0] using hlt_floor
    · rw [stepInterval_of_ne_zero ⟨k, hk_lt⟩ hk0]
      exact ⟨(div_le_iff₀ hn_pos).mpr hfloor_le, (lt_div_iff₀ hn_pos).mpr hlt_floor⟩

/-- Each step interval has Lebesgue measure `1 / n` for `0 < n`. -/
theorem volume_stepInterval {n : ℕ} (hn : 0 < n) (i : Fin n) :
    volume (stepInterval n i) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold stepInterval
  split_ifs with h0
  · rw [Real.volume_Ioo, sub_zero]
  · rw [Real.volume_Ico]
    congr 1
    field_simp [hn_pos.ne']
    ring

/-- Each step interval has `unitMeasure.real` equal to `1 / n` for `0 < n`. -/
theorem unitMeasure_real_stepInterval {n : ℕ} (hn : 0 < n) (i : Fin n) :
    unitMeasure.real (stepInterval n i) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [measureReal_def, unitMeasure_def, Measure.restrict_apply (measurableSet_stepInterval n i),
    ← unitOpenInterval_def, Set.inter_eq_left.mpr (stepInterval_subset_unitOpenInterval n i),
    volume_stepInterval hn i, ENNReal.toReal_ofReal (by positivity)]

/-- The step function on `(0, 1)` associated with a discrete graph function `u : Fin n → ℝ`. -/
noncomputable def stepGraphFunction (n : ℕ) (u : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, (stepInterval n i).indicator (fun _ ↦ u i) x

/-- Definitional unfolding of `stepGraphFunction`. -/
theorem stepGraphFunction_def (n : ℕ) (u : Fin n → ℝ) (x : ℝ) :
    stepGraphFunction n u x = ∑ i : Fin n, (stepInterval n i).indicator (fun _ ↦ u i) x := rfl

/-- On `stepInterval n i`, `stepGraphFunction n u` takes the constant value `u i`. -/
theorem stepGraphFunction_apply_of_mem {n : ℕ} (u : Fin n → ℝ) {i : Fin n} {x : ℝ}
    (hx : x ∈ stepInterval n i) : stepGraphFunction n u x = u i := by
  unfold stepGraphFunction
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hji.symm) hx) _
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Outside `unitOpenInterval`, `stepGraphFunction n u` vanishes. -/
theorem stepGraphFunction_apply_of_notMem {n : ℕ} (u : Fin n → ℝ) {x : ℝ}
    (hx : x ∉ unitOpenInterval) : stepGraphFunction n u x = 0 := by
  unfold stepGraphFunction
  refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _
  exact fun hxi ↦ hx (stepInterval_subset_unitOpenInterval n i hxi)

/-- Every step graph function is Borel measurable. -/
theorem measurable_stepGraphFunction (n : ℕ) (u : Fin n → ℝ) :
    Measurable (stepGraphFunction n u) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_stepInterval n i)

/-- A uniform pointwise bound `|u i| ≤ R` (with `0 ≤ R`) transfers to `stepGraphFunction n u`. -/
theorem abs_stepGraphFunction_le {n : ℕ} {u : Fin n → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i, |u i| ≤ R) (x : ℝ) : |stepGraphFunction n u x| ≤ R := by
  by_cases hx : ∃ i : Fin n, x ∈ stepInterval n i
  · obtain ⟨i, hi⟩ := hx
    rw [stepGraphFunction_apply_of_mem u hi]
    exact hu i
  · push Not at hx
    have h0 : stepGraphFunction n u x = 0 := by
      unfold stepGraphFunction
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _
    simpa [h0] using hR

/-- Pointwise bound on `stepGraphFunction n u` by `∑ i, |u i|`. -/
theorem abs_stepGraphFunction_le_sum {n : ℕ} (u : Fin n → ℝ) (x : ℝ) :
    |stepGraphFunction n u x| ≤ ∑ i : Fin n, |u i| :=
  abs_stepGraphFunction_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun i ↦ Finset.single_le_sum (f := fun j ↦ |u j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)) x

/-- Helper: integrating any function over `unitMeasure` splits into the sum over the `n` step
intervals for `0 < n`. -/
private lemma integral_unitMeasure_eq_sum_stepInterval {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ∀ i : Fin n, IntegrableOn g (stepInterval n i) unitMeasure) :
    ∫ x, g x ∂unitMeasure = ∑ i : Fin n, ∫ x in stepInterval n i, g x ∂unitMeasure := by
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), stepInterval n i) = unitOpenInterval := by
    simpa using iUnion_stepInterval_eq_unitOpenInterval hn
  have h1 : ∫ x, g x ∂unitMeasure = ∫ x in unitOpenInterval, g x ∂unitMeasure := by
    rw [unitMeasure_def, unitOpenInterval_def, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_self]
  rw [h1, ← hunion]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_stepInterval n i)
    (fun i _ j _ hij ↦ pairwise_disjoint_stepInterval n hij) (fun i _ ↦ hg i)

/-- Integral of `Φ ∘ stepGraphFunction n u` over `unitMeasure` equals the normalized finite sum
`(1 / n) * ∑ i, Φ (u i)` for `0 < n`. -/
theorem integral_comp_stepGraphFunction {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (Φ : ℝ → ℝ) :
    ∫ x, Φ (stepGraphFunction n u x) ∂unitMeasure = (1 / (n : ℝ)) * ∑ i : Fin n, Φ (u i) := by
  have hconst : ∀ i : Fin n,
      (fun x ↦ Φ (stepGraphFunction n u x)) =ᵐ[unitMeasure.restrict (stepInterval n i)]
        fun _ ↦ Φ (u i) := fun i ↦
    (ae_restrict_mem (measurableSet_stepInterval n i)).mono fun x hx ↦ by
      simp [stepGraphFunction_apply_of_mem u hx]
  have hint : ∀ i : Fin n,
      IntegrableOn (fun x ↦ Φ (stepGraphFunction n u x)) (stepInterval n i) unitMeasure := fun i ↦
    (integrableOn_const (hs := measure_ne_top unitMeasure _)).congr_fun_ae (hconst i).symm
  rw [integral_unitMeasure_eq_sum_stepInterval hn hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_congr_ae (hconst i), setIntegral_const, smul_eq_mul,
    unitMeasure_real_stepInterval hn i]

/-- The Dirac Young measure generated by a step graph function `stepGraphFunction n u` is a bounded
Young measure of radius `R` whenever `0 ≤ R` and `∀ i, |u i| ≤ R`. -/
theorem isBoundedYoungMeasure_dirac_stepGraphFunction {n : ℕ} {u : Fin n → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ i, |u i| ≤ R) :
    IsBoundedYoungMeasure unitMeasure (fun x ↦ Measure.dirac (stepGraphFunction n u x)) R :=
  IsBoundedYoungMeasure.dirac hR (measurable_stepGraphFunction n u)
    (.of_forall (abs_stepGraphFunction_le hR hu))

/-- The step graphon on `(0, 1)^2` associated with an `n × n` adjacency matrix `A`. -/
noncomputable def stepGraphonFn (n : ℕ) (A : Fin n → Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((stepInterval n i) ×ˢ (stepInterval n j)).indicator (fun _ ↦ A i j) (x, y)

/-- Definitional unfolding of `stepGraphonFn`. -/
theorem stepGraphonFn_def (n : ℕ) (A : Fin n → Fin n → ℝ) (x y : ℝ) :
    stepGraphonFn n A x y =
      ∑ i : Fin n, ∑ j : Fin n,
        ((stepInterval n i) ×ˢ (stepInterval n j)).indicator (fun _ ↦ A i j) (x, y) := rfl

/-- On `stepInterval n i ×ˢ stepInterval n j`, `stepGraphonFn n A` takes the value `A i j`. -/
theorem stepGraphonFn_apply_of_mem {n : ℕ} (A : Fin n → Fin n → ℝ) {i j : Fin n} {x y : ℝ}
    (hx : x ∈ stepInterval n i) (hy : y ∈ stepInterval n j) :
    stepGraphonFn n A x y = A i j := by
  unfold stepGraphonFn
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (Set.mk_mem_prod hx hy) _
    · intro k _ hkj
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hkj.symm) hy hmem.2
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
    exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hki.symm) hx hmem.1
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Outside `unitOpenInterval ×ˢ unitOpenInterval`, `stepGraphonFn n A` vanishes. -/
theorem stepGraphonFn_apply_of_notMem {n : ℕ} (A : Fin n → Fin n → ℝ) {x y : ℝ}
    (hxy : (x, y) ∉ unitOpenInterval ×ˢ unitOpenInterval) :
    stepGraphonFn n A x y = 0 := by
  unfold stepGraphonFn
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (fun hmem ↦ hxy ?_) _
  exact ⟨stepInterval_subset_unitOpenInterval n i hmem.1,
    stepInterval_subset_unitOpenInterval n j hmem.2⟩

/-- Every step graphon is jointly Borel measurable on `ℝ × ℝ`. -/
theorem measurable_uncurry_stepGraphonFn (n : ℕ) (A : Fin n → Fin n → ℝ) :
    Measurable (Function.uncurry (stepGraphonFn n A)) := by
  have heq : Function.uncurry (stepGraphonFn n A) =
      fun p : ℝ × ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((stepInterval n i) ×ˢ (stepInterval n j)).indicator (fun _ ↦ A i j) p := rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator
        ((measurableSet_stepInterval n i).prod (measurableSet_stepInterval n j))

/-- A symmetric matrix induces a symmetric step graphon. -/
theorem stepGraphonFn_symm {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x y : ℝ) : stepGraphonFn n A x y = stepGraphonFn n A y x := by
  unfold stepGraphonFn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (x, y) ∈ (stepInterval n i) ×ˢ (stepInterval n j)
  · have h' : (y, x) ∈ (stepInterval n j) ×ˢ (stepInterval n i) := ⟨h.2, h.1⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h', hA i j]
  · have h' : (y, x) ∉ (stepInterval n j) ×ˢ (stepInterval n i) := fun hc ↦ h ⟨hc.2, hc.1⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- A uniform pointwise bound `|A i j| ≤ C` (with `0 ≤ C`) transfers to `stepGraphonFn n A`. -/
theorem abs_stepGraphonFn_le {n : ℕ} {A : Fin n → Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) (x y : ℝ) : |stepGraphonFn n A x y| ≤ C := by
  by_cases h : ∃ i j : Fin n, x ∈ stepInterval n i ∧ y ∈ stepInterval n j
  · obtain ⟨i, j, hi, hj⟩ := h
    rw [stepGraphonFn_apply_of_mem A hi hj]
    exact hA i j
  · push Not at h
    have h0 : stepGraphonFn n A x y = 0 := by
      unfold stepGraphonFn
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (fun (hm : (x, y) ∈ stepInterval n i ×ˢ stepInterval n j) ↦
          h i j hm.1 hm.2) _
    simpa [h0] using hC

/-- Every step graphon is uniformly bounded and therefore integrable on `unitProdMeasure`. -/
theorem integrable_uncurry_stepGraphonFn (n : ℕ) (A : Fin n → Fin n → ℝ) :
    Integrable (Function.uncurry (stepGraphonFn n A)) unitProdMeasure := by
  set C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : ∀ i j, |A i j| ≤ C := fun i j ↦
    (Finset.single_le_sum (f := fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l ↦ ∑ k, |A l k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  refine Integrable.of_bound (measurable_uncurry_stepGraphonFn n A).aestronglyMeasurable C
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
  exact abs_stepGraphonFn_le hC hA p.1 p.2

/-- Double-integral identity for a step graphon paired with a step graph function: for `0 < n`,
`∫ p, stepGraphonFn n A p.1 p.2 * f (stepGraphFunction n u p.1, stepGraphFunction n u p.2) =
 (1 / n^2) * ∑ i, ∑ j, A i j * f (u i, u j)`. -/
theorem integral_stepGraphonFn_mul_comp {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, stepGraphonFn n A p.1 p.2 *
        f (stepGraphFunction n u p.1, stepGraphFunction n u p.2) ∂unitProdMeasure =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * f (u i, u j) := by
  have hprod_meas : ∀ i j : Fin n,
      MeasurableSet ((stepInterval n i) ×ˢ (stepInterval n j)) := fun i j ↦
    (measurableSet_stepInterval n i).prod (measurableSet_stepInterval n j)
  have hprod_disj : Pairwise (Disjoint on fun p : Fin n × Fin n ↦
      (stepInterval n p.1) ×ˢ (stepInterval n p.2)) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun z hzp hzq ↦ ?_
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun hc ↦ hpq (Prod.ext h1 hc)
      exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval n h2) hzp.2 hzq.2
    · exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval n h1) hzp.1 hzq.1
  have hprod_union : (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (stepInterval n p.1) ×ˢ (stepInterval n p.2)) = unitOpenInterval ×ˢ unitOpenInterval := by
    ext ⟨x, y⟩
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_prod, Prod.exists,
      ← iUnion_stepInterval_eq_unitOpenInterval hn]
    exact ⟨fun ⟨i, j, hi, hj⟩ ↦ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨i, j, hi, hj⟩⟩
  set g : ℝ × ℝ → ℝ := fun p ↦
    stepGraphonFn n A p.1 p.2 * f (stepGraphFunction n u p.1, stepGraphFunction n u p.2)
  have hconst : ∀ p : Fin n × Fin n,
      g =ᵐ[unitProdMeasure.restrict ((stepInterval n p.1) ×ˢ (stepInterval n p.2))]
        fun _ ↦ A p.1 p.2 * f (u p.1, u p.2) := fun ⟨i, j⟩ ↦
    (ae_restrict_mem (hprod_meas i j)).mono fun z hz ↦ by
      simp only [g, stepGraphonFn_apply_of_mem A hz.1 hz.2,
        stepGraphFunction_apply_of_mem u hz.1, stepGraphFunction_apply_of_mem u hz.2]
  have hint : ∀ p : Fin n × Fin n,
      IntegrableOn g ((stepInterval n p.1) ×ˢ (stepInterval n p.2)) unitProdMeasure := fun p ↦
    (integrableOn_const (hs := measure_ne_top unitProdMeasure _)).congr_fun_ae (hconst p).symm
  have hrestrict : ∫ z, g z ∂unitProdMeasure =
      ∫ z in unitOpenInterval ×ˢ unitOpenInterval, g z ∂unitProdMeasure := by
    rw [unitProdMeasure_def, unitMeasure_def, unitOpenInterval_def,
      ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
  rw [hrestrict, ← hprod_union,
    integral_biUnion_finset Finset.univ (fun p _ ↦ hprod_meas p.1 p.2)
      (fun p _ q _ hpq ↦ hprod_disj hpq) (fun p _ ↦ hint p),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_congr_ae (hconst (i, j)), setIntegral_const, smul_eq_mul,
    unitProdMeasure_def, MeasureTheory.measureReal_prod_prod,
    unitMeasure_real_stepInterval hn i, unitMeasure_real_stepInterval hn j]
  ring

/-! ### 3. Graph Cuts and Narrow-Topology Young Measure Spaces -/

/-- The graph cut of a partition `{S, Sᶜ}` of `Fin n` with respect to adjacency matrix `A`. -/
def graphCutSet {n : ℕ} (A : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j

/-- Definitional unfolding of `graphCutSet`. -/
theorem graphCutSet_def {n : ℕ} (A : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    graphCutSet A S = ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j := rfl

/-- The Dirichlet-form graph cut `(1 / 8) * ∑ i, ∑ j, A i j * (u i - u j)^2`. -/
noncomputable def graphCut {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2

/-- Definitional unfolding of `graphCut`. -/
theorem graphCut_def {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    graphCut A u = (1 / 8 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 := rfl

/-- Predicate stating that a discrete graph function `u : Fin n → ℝ` takes values in `{-1, 1}`. -/
def IsBinaryGraphFn {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∀ i, u i = 1 ∨ u i = -1

/-- Definitional characterization of `IsBinaryGraphFn`. -/
@[simp]
theorem isBinaryGraphFn_iff {n : ℕ} {u : Fin n → ℝ} :
    IsBinaryGraphFn u ↔ ∀ i, u i = 1 ∨ u i = -1 := Iff.rfl

/-- For symmetric `A` and binary `u : Fin n → {-1, 1}`, the Dirichlet-form graph cut `graphCut A u`
equals the set cut `graphCutSet A {i | u i = 1}`. -/
theorem graphCut_eq_graphCutSet {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    {u : Fin n → ℝ} (hu : IsBinaryGraphFn u) :
    graphCut A u = graphCutSet A (Finset.univ.filter fun i ↦ u i = 1) := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 1
  have hS_mem : ∀ i, i ∈ S ↔ u i = 1 := fun i ↦ by simp [S]
  have hSc_mem : ∀ i, i ∈ Sᶜ ↔ u i = -1 := fun i ↦ by
    simp only [Finset.mem_compl, hS_mem]
    rcases hu i with h1 | hm1
    · rw [h1]; constructor <;> intro h <;> norm_num at h
    · rw [hm1]; constructor <;> intro <;> norm_num
  have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i :=
    fun f ↦ (Finset.sum_add_sum_compl S f).symm
  have hinner : ∀ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 =
      (∑ j ∈ S, A i j * (u i - u j) ^ 2) + ∑ j ∈ Sᶜ, A i j * (u i - u j) ^ 2 :=
    fun i ↦ hsplit _
  have hSS : ∑ i ∈ S, ∑ j ∈ S, A i j * (u i - u j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [(hS_mem i).mp hi, (hS_mem j).mp hj]; ring
  have hScSc : ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, A i j * (u i - u j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [(hSc_mem i).mp hi, (hSc_mem j).mp hj]; ring
  have hSSc : ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j * (u i - u j) ^ 2 = 4 * graphCutSet A S := by
    rw [graphCutSet_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hS_mem i).mp hi, (hSc_mem j).mp hj]; ring
  have hScS : ∑ i ∈ Sᶜ, ∑ j ∈ S, A i j * (u i - u j) ^ 2 = 4 * graphCutSet A S := by
    rw [Finset.sum_comm, graphCutSet_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hS_mem i).mp hi, (hSc_mem j).mp hj, hA j i]; ring
  rw [graphCut_def, hsplit]
  simp_rw [hinner, Finset.sum_add_distrib, hSS, hScSc, hSSc, hScS]
  ring

/-- Weak-$*$ convergence in `L^∞(μ)`: a sequence `v : ℕ → α → ℝ` converges weak-$*$ to `v₀` if
`∫ x, v n x * g x ∂μ → ∫ x, v₀ x * g x ∂μ` for every `μ`-integrable `g : α → ℝ`. -/
def TendstoWeakStarLInf {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : ℕ → α → ℝ) (v₀ : α → ℝ) : Prop :=
  ∀ g : α → ℝ, Integrable g μ →
    Tendsto (fun n ↦ ∫ x, v n x * g x ∂μ) atTop (𝓝 (∫ x, v₀ x * g x ∂μ))

/-- Narrow convergence of Young measures: `ν n` converges narrowly to `ν₀` with respect to `μ` if
for every bounded continuous test function `f : E →ᵇ ℝ`, the pairings
`x ↦ youngPairing (ν n x) f` converge weak-$*$ in `L^∞(μ)` to `x ↦ youngPairing (ν₀ x) f`. -/
def TendstoNarrowly {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure α) (ν : ℕ → α → Measure E) (ν₀ : α → Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, TendstoWeakStarLInf μ (fun n x ↦ youngPairing (ν n x) f)
    (fun x ↦ youngPairing (ν₀ x) f)

/-- The space of real-valued Young measures on `(α, μ)`, equipped with the narrow topology. -/
@[ext]
structure YoungMeasureSpace (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  /-- The underlying parameterized family of probability measures. -/
  toFun : α → Measure ℝ
  /-- Proof that `toFun` is a Young measure. -/
  isYoung : IsYoungMeasure toFun

/-- Pairing map defining the narrow topology on `YoungMeasureSpace α μ`. -/
noncomputable def youngMeasurePairingMap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ν : YoungMeasureSpace α μ) (p : (ℝ →ᵇ ℝ) × {g : α → ℝ // Integrable g μ}) : ℝ :=
  ∫ x, youngPairing (ν.toFun x) p.1 * p.2.1 x ∂μ

/-- The narrow topology on `YoungMeasureSpace α μ`, induced by the duality pairings
`ν ↦ ∫ x, youngPairing (ν.toFun x) f * g.1 x ∂μ` over `f : ℝ →ᵇ ℝ` and `g ∈ L¹(μ)`. -/
noncomputable instance instTopologicalSpaceYoungMeasureSpace {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : TopologicalSpace (YoungMeasureSpace α μ) :=
  TopologicalSpace.induced (youngMeasurePairingMap μ) Pi.topologicalSpace

/-- Convergence of a sequence in `YoungMeasureSpace α μ` with respect to the narrow topology is
equivalent to `TendstoNarrowly`. -/
theorem YoungMeasureSpace.tendsto_iff_tendstoNarrowly {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ν : ℕ → YoungMeasureSpace α μ} {ν₀ : YoungMeasureSpace α μ} :
    Tendsto ν atTop (𝓝 ν₀) ↔ TendstoNarrowly μ (fun n ↦ (ν n).toFun) ν₀.toFun := by
  have hind : Topology.IsInducing (youngMeasurePairingMap μ) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h f g hg ↦ h (f, ⟨g, hg⟩), fun h ⟨f, ⟨g, hg⟩⟩ ↦ h f g hg⟩

/-- The space of bounded real-valued Young measures on `(α, μ)` with support radius `R`, equipped
with the narrow topology. -/
@[ext]
structure BoundedYoungMeasure (α : Type*) [MeasurableSpace α] (μ : Measure α) (R : ℝ) where
  /-- The underlying parameterized family of probability measures. -/
  toFun : α → Measure ℝ
  /-- Proof that `toFun` is a bounded Young measure of radius `R`. -/
  isBounded : IsBoundedYoungMeasure μ toFun R

/-- Pairing map defining the narrow topology on `BoundedYoungMeasure α μ R`. -/
noncomputable def boundedYoungMeasurePairingMap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (R : ℝ) (ν : BoundedYoungMeasure α μ R)
    (p : (ℝ →ᵇ ℝ) × {g : α → ℝ // Integrable g μ}) : ℝ :=
  ∫ x, youngPairing (ν.toFun x) p.1 * p.2.1 x ∂μ

/-- The narrow topology on `BoundedYoungMeasure α μ R`, induced by the duality pairings
`ν ↦ ∫ x, youngPairing (ν.toFun x) f * g.1 x ∂μ` over `f : ℝ →ᵇ ℝ` and `g ∈ L¹(μ)`. -/
noncomputable instance instTopologicalSpaceBoundedYoungMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (R : ℝ) : TopologicalSpace (BoundedYoungMeasure α μ R) :=
  TopologicalSpace.induced (boundedYoungMeasurePairingMap μ R) Pi.topologicalSpace

/-- Convergence of a sequence in `BoundedYoungMeasure α μ R` with respect to the narrow topology
is equivalent to `TendstoNarrowly`. -/
theorem BoundedYoungMeasure.tendsto_iff_tendstoNarrowly {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {R : ℝ} {ν : ℕ → BoundedYoungMeasure α μ R}
    {ν₀ : BoundedYoungMeasure α μ R} :
    Tendsto ν atTop (𝓝 ν₀) ↔ TendstoNarrowly μ (fun n ↦ (ν n).toFun) ν₀.toFun := by
  have hind : Topology.IsInducing (boundedYoungMeasurePairingMap μ R) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h f g hg ↦ h (f, ⟨g, hg⟩), fun h ⟨f, ⟨g, hg⟩⟩ ↦ h f g hg⟩

/-- Embedding of `BoundedYoungMeasure α μ R` into `YoungMeasureSpace α μ`. -/
def BoundedYoungMeasure.toYoungMeasureSpace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {R : ℝ} (ν : BoundedYoungMeasure α μ R) : YoungMeasureSpace α μ :=
  ⟨ν.toFun, ν.isBounded.isYoungMeasure⟩

/-- The embedding `BoundedYoungMeasure.toYoungMeasureSpace` is continuous. -/
theorem BoundedYoungMeasure.continuous_toYoungMeasureSpace {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {R : ℝ} :
    Continuous (BoundedYoungMeasure.toYoungMeasureSpace :
      BoundedYoungMeasure α μ R → YoungMeasureSpace α μ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun p ↦ ?_)
  exact (continuous_apply p).comp (continuous_induced_dom (f := boundedYoungMeasurePairingMap μ R))

/-! ### 4. Double-Well Potential and Discrete / Continuum Functionals -/

/-- The standard quartic double-well potential `Φ(s) = (s^2 - 1)^2` with minima at `s = ±1`. -/
def doubleWell (s : ℝ) : ℝ := (s ^ 2 - 1) ^ 2

/-- Definitional formula for `doubleWell`. -/
theorem doubleWell_def (s : ℝ) : doubleWell s = (s ^ 2 - 1) ^ 2 := rfl

/-- The double-well potential is everywhere nonnegative. -/
@[simp]
theorem doubleWell_nonneg (s : ℝ) : 0 ≤ doubleWell s := sq_nonneg _

/-- `doubleWell 1 = 0`. -/
@[simp]
theorem doubleWell_one : doubleWell 1 = 0 := by norm_num [doubleWell]

/-- `doubleWell (-1) = 0`. -/
theorem doubleWell_neg_one : doubleWell (-1) = 0 := by norm_num [doubleWell]

/-- `doubleWell` is even. -/
@[simp]
theorem doubleWell_neg (s : ℝ) : doubleWell (-s) = doubleWell s := by
  simp [doubleWell]

/-- `doubleWell s = 0` if and only if `s = 1` or `s = -1`. -/
@[simp]
theorem doubleWell_eq_zero_iff {s : ℝ} : doubleWell s = 0 ↔ s = 1 ∨ s = -1 := by
  unfold doubleWell
  rw [sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]

/-- The double-well potential is continuous on `ℝ`. -/
theorem continuous_doubleWell : Continuous doubleWell :=
  ((continuous_id.pow 2).sub continuous_const).pow 2

/-- The discrete graph Dirichlet energy `(1 / n^2) * ∑ i, ∑ j, A i j * (u i - u j)^2`. -/
noncomputable def graphDirichlet (n : ℕ) (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2

/-- Definitional unfolding of `graphDirichlet`. -/
theorem graphDirichlet_def (n : ℕ) (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    graphDirichlet n A u =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 := rfl

/-- The discrete graph Ginzburg--Landau functional
`graphDirichlet n A u + (1 / (ε * n)) * ∑ i, doubleWell (u i)`. -/
noncomputable def graphGL (n : ℕ) (A : Fin n → Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) : ℝ :=
  graphDirichlet n A u + (1 / (ε * (n : ℝ))) * ∑ i : Fin n, doubleWell (u i)

/-- Definitional unfolding of `graphGL`. -/
theorem graphGL_def (n : ℕ) (A : Fin n → Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) :
    graphGL n A ε u =
      graphDirichlet n A u + (1 / (ε * (n : ℝ))) * ∑ i : Fin n, doubleWell (u i) := rfl

/-- The discrete graph total-variation functional taking finite value
`(1 / n^2) * ∑ i, ∑ j, A i j * |u i - u j|` on binary graph functions and `⊤` otherwise. -/
noncomputable def graphTV (n : ℕ) (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : EReal := by
  classical
  exact if IsBinaryGraphFn u then
    (((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * |u i - u j| : ℝ) : EReal)
  else ⊤

/-- Evaluation of `graphTV` on a binary graph function. -/
theorem graphTV_of_isBinary {n : ℕ} (A : Fin n → Fin n → ℝ) {u : Fin n → ℝ}
    (hu : IsBinaryGraphFn u) :
    graphTV n A u =
      (((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * |u i - u j| : ℝ) : EReal) := by
  unfold graphTV
  split_ifs
  rfl

/-- Evaluation of `graphTV` on a non-binary graph function yields `⊤`. -/
theorem graphTV_of_not_isBinary {n : ℕ} (A : Fin n → Fin n → ℝ) {u : Fin n → ℝ}
    (hu : ¬ IsBinaryGraphFn u) :
    graphTV n A u = ⊤ := by
  unfold graphTV
  split_ifs
  rfl

/-- On binary graph functions `u : Fin n → {-1, 1}`, `graphDirichlet n A u` equals
`(2 / n^2) * ∑ i, ∑ j, A i j * |u i - u j|`. -/
theorem graphDirichlet_eq_two_mul_graphTV_of_isBinary {n : ℕ} (A : Fin n → Fin n → ℝ)
    {u : Fin n → ℝ} (hu : IsBinaryGraphFn u) :
    graphDirichlet n A u =
      2 * ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * |u i - u j|) := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 =
      2 * ∑ i : Fin n, ∑ j : Fin n, A i j * |u i - u j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hu i with hi | hi <;> rcases hu j with hj | hj <;> simp [hi, hj] <;> norm_num <;> ring
  rw [graphDirichlet_def, hsum]
  ring

/-- Exact proportionality between `graphDirichlet` and `graphCut`:
`graphDirichlet n A u = (8 / n^2) * graphCut A u`. -/
theorem graphDirichlet_eq_eight_div_sq_mul_graphCut (n : ℕ) (A : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) :
    graphDirichlet n A u = (8 / (n : ℝ) ^ 2) * graphCut A u := by
  rw [graphDirichlet_def, graphCut_def]
  ring

/-- General nonlocal graphon functional
`I_W(f; ν) = ∫∫ W(x, y) (∫∫ f(λ, μ) dν_x(λ) dν_y(μ)) dx dy`. -/
noncomputable def graphonFunctional (W : ℝ → ℝ → ℝ) (f : ℝ × ℝ → ℝ) (ν : ℝ → Measure ℝ) : ℝ :=
  ∫ p, W p.1 p.2 * (∫ q, f q ∂((ν p.1).prod (ν p.2))) ∂unitProdMeasure

/-- Definitional unfolding of `graphonFunctional`. -/
theorem graphonFunctional_def (W : ℝ → ℝ → ℝ) (f : ℝ × ℝ → ℝ) (ν : ℝ → Measure ℝ) :
    graphonFunctional W f ν =
      ∫ p, W p.1 p.2 * (∫ q, f q ∂((ν p.1).prod (ν p.2))) ∂unitProdMeasure := rfl

/-- The continuum graphon Dirichlet energy `D^W(ν)`. -/
noncomputable def graphonDirichlet (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) : ℝ :=
  graphonFunctional W (fun q ↦ (q.1 - q.2) ^ 2) ν

/-- Definitional unfolding of `graphonDirichlet`. -/
theorem graphonDirichlet_def (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) :
    graphonDirichlet W ν = graphonFunctional W (fun q ↦ (q.1 - q.2) ^ 2) ν := rfl

/-- The continuum double-well energy `∫_0^1 ⟨ν_x, Φ⟩ dx`. -/
noncomputable def graphonDoubleWell (Φ : ℝ → ℝ) (ν : ℝ → Measure ℝ) : ℝ :=
  ∫ x, youngPairing (ν x) Φ ∂unitMeasure

/-- Definitional unfolding of `graphonDoubleWell`. -/
theorem graphonDoubleWell_def (Φ : ℝ → ℝ) (ν : ℝ → Measure ℝ) :
    graphonDoubleWell Φ ν = ∫ x, youngPairing (ν x) Φ ∂unitMeasure := rfl

/-- The continuum graphon Ginzburg--Landau functional `GL^W_ε(ν) = D^W(ν) + (1 / ε) ∫ ⟨ν_x, Φ⟩`. -/
noncomputable def graphonGL (W : ℝ → ℝ → ℝ) (ε : ℝ) (ν : ℝ → Measure ℝ) : ℝ :=
  graphonDirichlet W ν + (1 / ε) * graphonDoubleWell doubleWell ν

/-- Definitional unfolding of `graphonGL`. -/
theorem graphonGL_def (W : ℝ → ℝ → ℝ) (ε : ℝ) (ν : ℝ → Measure ℝ) :
    graphonGL W ε ν = graphonDirichlet W ν + (1 / ε) * graphonDoubleWell doubleWell ν := rfl

/-- Predicate stating that `ν` is a Young measure supported almost everywhere on `{-1, 1}`. -/
def IsBinaryYoungMeasure (ν : ℝ → Measure ℝ) : Prop :=
  IsYoungMeasure ν ∧ ∀ᵐ x ∂unitMeasure, ν x ({-1, 1} : Set ℝ)ᶜ = 0

/-- Definitional characterization of `IsBinaryYoungMeasure`. -/
@[simp]
theorem isBinaryYoungMeasure_iff {ν : ℝ → Measure ℝ} :
    IsBinaryYoungMeasure ν ↔
      IsYoungMeasure ν ∧ ∀ᵐ x ∂unitMeasure, ν x ({-1, 1} : Set ℝ)ᶜ = 0 := Iff.rfl

/-- Every binary Young measure is a bounded Young measure of radius `1`. -/
theorem IsBinaryYoungMeasure.isBoundedYoungMeasure {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) : IsBoundedYoungMeasure unitMeasure ν 1 := by
  refine ⟨hν.1, zero_le_one, hν.2.mono fun x hx ↦ ?_⟩
  refine measure_mono_null (Set.compl_subset_compl.mpr ?_) hx
  intro y hy
  rcases hy with rfl | rfl <;> simp

/-- A binary step graph function induces a binary Dirac Young measure for `0 < n`. -/
theorem isBinaryYoungMeasure_dirac_stepGraphFunction {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu : IsBinaryGraphFn u) :
    IsBinaryYoungMeasure (fun x ↦ Measure.dirac (stepGraphFunction n u x)) := by
  refine ⟨isYoungMeasure_dirac (measurable_stepGraphFunction n u), ?_⟩
  filter_upwards [ae_mem_unitOpenInterval] with x hx
  rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [stepGraphFunction_apply_of_mem u hi,
    Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
  refine Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ?_) _
  rcases hu i with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- The continuum graphon total-variation functional `TV^W(ν)`, equal to
`2 * graphonFunctional W (fun q ↦ |q.1 - q.2|) ν` on binary Young measures and `⊤` otherwise. -/
noncomputable def graphonTV (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) : EReal := by
  classical
  exact if IsBinaryYoungMeasure ν then
    ((2 * graphonFunctional W (fun q ↦ |q.1 - q.2|) ν : ℝ) : EReal)
  else ⊤

/-- Evaluation of `graphonTV` on a binary Young measure. -/
theorem graphonTV_of_isBinary {W : ℝ → ℝ → ℝ} {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) :
    graphonTV W ν = ((2 * graphonFunctional W (fun q ↦ |q.1 - q.2|) ν : ℝ) : EReal) := by
  unfold graphonTV
  split_ifs
  rfl

/-- Evaluation of `graphonTV` on a non-binary Young measure yields `⊤`. -/
theorem graphonTV_of_not_isBinary {W : ℝ → ℝ → ℝ} {ν : ℝ → Measure ℝ}
    (hν : ¬ IsBinaryYoungMeasure ν) :
    graphonTV W ν = ⊤ := by
  unfold graphonTV
  split_ifs
  rfl

/-- Evaluating `graphonFunctional` on a Dirac Young measure `x ↦ δ_{u x}` reduces to the double
integral `∫∫ W(x, y) f(u(x), u(y)) dx dy`. -/
theorem graphonFunctional_dirac (W : ℝ → ℝ → ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) :
    graphonFunctional W f (fun x ↦ Measure.dirac (u x)) =
      ∫ p, W p.1 p.2 * f (u p.1, u p.2) ∂unitProdMeasure := by
  rw [graphonFunctional_def]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Measure.dirac_prod_dirac, integral_dirac]

/-- Evaluating `graphonDirichlet` on a Dirac Young measure `x ↦ δ_{u x}` reduces to
`∫∫ W(x, y) (u(x) - u(y))^2 dx dy`. -/
theorem graphonDirichlet_dirac (W : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    graphonDirichlet W (fun x ↦ Measure.dirac (u x)) =
      ∫ p, W p.1 p.2 * (u p.1 - u p.2) ^ 2 ∂unitProdMeasure :=
  graphonFunctional_dirac W (fun q ↦ (q.1 - q.2) ^ 2) u

/-- Evaluating `graphonDoubleWell` on a Dirac Young measure `x ↦ δ_{u x}` reduces to
`∫ Φ(u(x)) dx`. -/
theorem graphonDoubleWell_dirac (Φ : ℝ → ℝ) (u : ℝ → ℝ) :
    graphonDoubleWell Φ (fun x ↦ Measure.dirac (u x)) = ∫ x, Φ (u x) ∂unitMeasure := by
  simp [graphonDoubleWell_def]

/-- For `0 < n`, `graphonDirichlet` on the step graphon `stepGraphonFn n A` and Dirac Young measure
of `stepGraphFunction n u` recovers `graphDirichlet n A u`. -/
theorem graphonDirichlet_dirac_stepGraphFunction {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) :
    graphonDirichlet (stepGraphonFn n A) (fun x ↦ Measure.dirac (stepGraphFunction n u x)) =
      graphDirichlet n A u := by
  rw [graphonDirichlet_dirac, graphDirichlet_def]
  exact integral_stepGraphonFn_mul_comp hn A u (fun q ↦ (q.1 - q.2) ^ 2)

/-- For `0 < n`, `graphonDoubleWell` on the Dirac Young measure of `stepGraphFunction n u` recovers
`(1 / n) * ∑ i, Φ (u i)`. -/
theorem graphonDoubleWell_dirac_stepGraphFunction {n : ℕ} (hn : 0 < n) (Φ : ℝ → ℝ)
    (u : Fin n → ℝ) :
    graphonDoubleWell Φ (fun x ↦ Measure.dirac (stepGraphFunction n u x)) =
      (1 / (n : ℝ)) * ∑ i : Fin n, Φ (u i) := by
  rw [graphonDoubleWell_dirac]
  exact integral_comp_stepGraphFunction hn u Φ

/-- For `0 < n`, `graphonGL` on `stepGraphonFn n A` and the Dirac Young measure of
`stepGraphFunction n u` recovers the discrete `graphGL n A ε u`. -/
theorem graphonGL_dirac_stepGraphFunction {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) (ε : ℝ)
    (u : Fin n → ℝ) :
    graphonGL (stepGraphonFn n A) ε (fun x ↦ Measure.dirac (stepGraphFunction n u x)) =
      graphGL n A ε u := by
  rw [graphonGL_def, graphGL_def, graphonDirichlet_dirac_stepGraphFunction hn A u,
    graphonDoubleWell_dirac_stepGraphFunction hn doubleWell u]
  ring

/-- On any binary Young measure `ν`, the graphon total-variation functional `graphonTV W ν`
coincides with `(graphonDirichlet W ν : EReal)` because `|λ - μ|^2 = 2 |λ - μ|` on `{-1, 1}^2`. -/
theorem graphonDirichlet_eq_graphonTV_of_isBinary (W : ℝ → ℝ → ℝ) {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) :
    graphonTV W ν = (graphonDirichlet W ν : EReal) := by
  rw [graphonTV_of_isBinary hν]
  congr 1
  rw [graphonDirichlet_def, graphonFunctional_def, graphonFunctional_def, ← integral_const_mul]
  have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
      ν p.1 ({-1, 1} : Set ℝ)ᶜ = 0 ∧ ν p.2 ({-1, 1} : Set ℝ)ᶜ = 0 := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure) |>.ae hν.2
    have h2 := Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure) |>.ae hν.2
    exact h1.and h2
  refine integral_congr_ae (hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
  dsimp only
  have := hν.1.isProbabilityMeasure p.1
  have := hν.1.isProbabilityMeasure p.2
  have hq : ∀ᵐ q : ℝ × ℝ ∂((ν p.1).prod (ν p.2)),
      2 * |q.1 - q.2| = (q.1 - q.2) ^ 2 := by
    have hq1 : ∀ᵐ s ∂(ν p.1), s = -1 ∨ s = 1 := by
      rw [ae_iff]
      convert hp1 using 2
      ext a
      simp [not_or]
    have hq2 : ∀ᵐ t ∂(ν p.2), t = -1 ∨ t = 1 := by
      rw [ae_iff]
      convert hp2 using 2
      ext a
      simp [not_or]
    have h1 := Measure.quasiMeasurePreserving_fst (μ := ν p.1) (ν := ν p.2) |>.ae hq1
    have h2 := Measure.quasiMeasurePreserving_snd (μ := ν p.1) (ν := ν p.2) |>.ae hq2
    filter_upwards [h1, h2] with q h1q h2q
    rcases h1q with h1q | h1q <;> rcases h2q with h2q | h2q <;>
      simp [h1q, h2q] <;> norm_num
  have hmul : 2 * (W p.1 p.2 * ∫ q, |q.1 - q.2| ∂((ν p.1).prod (ν p.2))) =
      W p.1 p.2 * ∫ q, (2 * |q.1 - q.2|) ∂((ν p.1).prod (ν p.2)) := by
    rw [← mul_assoc, mul_comm 2 (W p.1 p.2), mul_assoc, ← integral_const_mul]
  calc 2 * (W p.1 p.2 * ∫ q, |q.1 - q.2| ∂((ν p.1).prod (ν p.2)))
      = W p.1 p.2 * ∫ q, (2 * |q.1 - q.2|) ∂((ν p.1).prod (ν p.2)) := hmul
    _ = W p.1 p.2 * ∫ q, (q.1 - q.2) ^ 2 ∂((ν p.1).prod (ν p.2)) := by
        rw [integral_congr_ae hq]

/-! ### 5. Truncation and Well-Posedness Estimates -/

/-- The truncation of `u : ℝ → ℝ` at threshold `±M`: `u^M(x) = max (-M) (min M (u x))`. -/
def truncation (M : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := max (-M) (min M (u x))

/-- Definitional unfolding of `truncation`. -/
theorem truncation_def (M : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    truncation M u x = max (-M) (min M (u x)) := rfl

/-- Measurability of `truncation M u` for measurable `u`. -/
theorem measurable_truncation (M : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (truncation M u) :=
  measurable_const.max (measurable_const.min hu)

/-- For `0 ≤ M`, `|truncation M u x| ≤ M`. -/
theorem abs_truncation_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ → ℝ) (x : ℝ) :
    |truncation M u x| ≤ M := by
  unfold truncation
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For `0 ≤ M`, truncation is `1`-Lipschitz: `|u^M(x) - u^M(y)| ≤ |u(x) - u(y)|`. -/
theorem abs_truncation_sub_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ → ℝ) (x y : ℝ) :
    |truncation M u x - truncation M u y| ≤ |u x - u y| := by
  unfold truncation
  have hcl : ∀ a b : ℝ, max (-M) (min M a) - max (-M) (min M b) ≤ |a - b| := fun a b ↦ by
    have hle : a - b ≤ |a - b| := le_abs_self _
    have hnn : 0 ≤ |a - b| := abs_nonneg _
    rcases le_total (-M) (min M a) with ha | ha
    · rw [max_eq_right ha]
      rcases lt_or_ge (min M b) (-M) with hb | hb
      · rw [max_eq_left hb.le]
        have hb' : b < -M := by
          rcases le_total M b with hMb | hMb
          · rw [min_eq_left hMb] at hb; linarith
          · rwa [min_eq_right hMb] at hb
        linarith [min_le_right M a]
      · rw [max_eq_right hb]
        rcases le_total M a with hMa | hMa <;> rcases le_total M b with hMb | hMb
        · simp [min_eq_left hMa, min_eq_left hMb, hnn]
        · rw [min_eq_left hMa, min_eq_right hMb]; linarith
        · rw [min_eq_right hMa, min_eq_left hMb]; linarith
        · rw [min_eq_right hMa, min_eq_right hMb]; exact hle
    · rw [max_eq_left ha]
      linarith [le_max_left (-M) (min M b)]
  refine abs_le.mpr ⟨?_, hcl (u x) (u y)⟩
  have := hcl (u y) (u x)
  rw [abs_sub_comm] at this
  linarith

/-- For `0 ≤ M`, `(u^M(x) - u^M(y))^2 ≤ (u(x) - u(y))^2`. -/
theorem sq_truncation_sub_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ → ℝ) (x y : ℝ) :
    (truncation M u x - truncation M u y) ^ 2 ≤ (u x - u y) ^ 2 := by
  rw [← sq_abs (truncation M u x - truncation M u y), ← sq_abs (u x - u y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_sub_le hM u x y) 2

/-- For `1 ≤ M`, truncating at `±M` does not increase the double-well potential. -/
theorem doubleWell_truncation_le {M : ℝ} (hM : 1 ≤ M) (u : ℝ → ℝ) (x : ℝ) :
    doubleWell (truncation M u x) ≤ doubleWell (u x) := by
  unfold doubleWell truncation
  have hM0 : 0 ≤ M := by linarith
  by_cases h1 : M < u x
  · have htr : max (-M) (min M (u x)) = M := by
      rw [min_eq_left h1.le, max_eq_right (by linarith)]
    rw [htr]
    have hsq : M ^ 2 - 1 ≤ (u x) ^ 2 - 1 := by nlinarith
    exact pow_le_pow_left₀ (by nlinarith) hsq 2
  · by_cases h2 : u x < -M
    · have htr : max (-M) (min M (u x)) = -M := by
        rw [min_eq_right (by linarith), max_eq_left h2.le]
      rw [htr]
      have hsq : (-M) ^ 2 - 1 ≤ (u x) ^ 2 - 1 := by nlinarith
      exact pow_le_pow_left₀ (by nlinarith) hsq 2
    · push Not at h1 h2
      have htr : max (-M) (min M (u x)) = u x := by
        rw [min_eq_right h1, max_eq_right h2]
      rw [htr]

/-- When `1 < |u x|`, truncating at `±1` strictly decreases `doubleWell`. -/
private lemma doubleWell_truncation_one_lt {s : ℝ} (hs : 1 < |s|) :
    doubleWell (max (-1) (min 1 s)) < doubleWell s := by
  have hsq : 1 < s ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have hpos : 0 < doubleWell s := by unfold doubleWell; exact sq_pos_of_pos (by linarith)
  have h0 : doubleWell (max (-1) (min 1 s)) = 0 := by
    rcases lt_abs.mp hs with h | h
    · have : max (-1) (min 1 s) = 1 := by rw [min_eq_left h.le, max_eq_right (by norm_num)]
      rw [this, doubleWell_one]
    · have hlt : s < -1 := by linarith
      have : max (-1) (min 1 s) = -1 := by rw [min_eq_right (by linarith), max_eq_left hlt.le]
      rw [this, doubleWell_neg_one]
  linarith

/-- Helper: integrability of `W(x, y) * (v(x) - v(y))^2` for `W ∈ L¹` and measurable bounded `v`. -/
private lemma integrable_mul_sq_sub {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {v : ℝ → ℝ} {R : ℝ}
    (hv : Measurable v) (hvR : ∀ x, |v x| ≤ R) :
    Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * (v p.1 - v p.2) ^ 2) unitProdMeasure := by
  have hR : 0 ≤ R := (abs_nonneg (v 0)).trans (hvR 0)
  refine Integrable.mono' (hW.abs.const_mul ((2 * R) ^ 2))
    (hW.aestronglyMeasurable.mul
      (((hv.comp measurable_fst).sub (hv.comp measurable_snd)).pow_const 2).aestronglyMeasurable)
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v p.1 - v p.2)), mul_comm ((2 * R) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← sq_abs (v p.1 - v p.2)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  linarith [abs_sub (v p.1) (v p.2), hvR p.1, hvR p.2]

/-- Truncation at threshold `M ≥ 0` does not increase `graphonDirichlet` for a nonnegative `L¹`
kernel `W` and any measurable bounded function `u`. -/
theorem graphonDirichlet_truncation_le {W : ℝ → ℝ → ℝ}
    (hW_nonneg : ∀ᵐ p ∂unitProdMeasure, 0 ≤ W p.1 p.2)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {u : ℝ → ℝ} {R M : ℝ} (hu : Measurable u) (huR : ∀ x, |u x| ≤ R) (hM : 0 ≤ M) :
    graphonDirichlet W (fun x ↦ Measure.dirac (truncation M u x)) ≤
      graphonDirichlet W (fun x ↦ Measure.dirac (u x)) := by
  rw [graphonDirichlet_dirac, graphonDirichlet_dirac]
  refine integral_mono_ae
    (integrable_mul_sq_sub hW_int (measurable_truncation M hu) (abs_truncation_le hM u))
    (integrable_mul_sq_sub hW_int hu huR) ?_
  filter_upwards [hW_nonneg] with p hp
  exact mul_le_mul_of_nonneg_left (sq_truncation_sub_le hM u p.1 p.2) hp

private lemma integrable_doubleWell_comp {v : ℝ → ℝ} {B : ℝ} (hv : Measurable v)
    (hvB : ∀ x, |v x| ≤ B) :
    Integrable (fun x ↦ doubleWell (v x)) unitMeasure := by
  refine Integrable.of_bound (continuous_doubleWell.measurable.comp hv).aestronglyMeasurable
    ((B ^ 2 + 1) ^ 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (doubleWell_nonneg _)]
  unfold doubleWell
  rw [← sq_abs ((v x) ^ 2 - 1)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hsq : (v x) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (v x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvB x) 2
  have habs : |(v x) ^ 2 - 1| ≤ (v x) ^ 2 + 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (v x)]
  linarith

/-- Truncation at threshold `M ≥ 1` does not increase `graphonDoubleWell` for any measurable
bounded function `u`. -/
theorem graphonDoubleWell_truncation_le {u : ℝ → ℝ} {R M : ℝ} (hu : Measurable u)
    (huR : ∀ x, |u x| ≤ R) (hM : 1 ≤ M) :
    graphonDoubleWell doubleWell (fun x ↦ Measure.dirac (truncation M u x)) ≤
      graphonDoubleWell doubleWell (fun x ↦ Measure.dirac (u x)) := by
  have hM0 : 0 ≤ M := by linarith
  rw [graphonDoubleWell_dirac, graphonDoubleWell_dirac]
  exact integral_mono
    (integrable_doubleWell_comp (measurable_truncation M hu) (abs_truncation_le hM0 u))
    (integrable_doubleWell_comp hu huR) (doubleWell_truncation_le hM u)

/-- Truncation at threshold `M ≥ 1` does not increase `graphonGL` for `ε > 0`, a nonnegative `L¹`
kernel `W`, and any measurable bounded function `u`. -/
theorem graphonGL_truncation_le {W : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW_nonneg : ∀ᵐ p ∂unitProdMeasure, 0 ≤ W p.1 p.2)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {u : ℝ → ℝ} {R M : ℝ} (hu : Measurable u) (huR : ∀ x, |u x| ≤ R) (hM : 1 ≤ M) :
    graphonGL W ε (fun x ↦ Measure.dirac (truncation M u x)) ≤
      graphonGL W ε (fun x ↦ Measure.dirac (u x)) := by
  rw [graphonGL_def, graphonGL_def]
  exact add_le_add
    (graphonDirichlet_truncation_le hW_nonneg hW_int hu huR (by linarith))
    (mul_le_mul_of_nonneg_left (graphonDoubleWell_truncation_le hu huR hM) (by positivity))

/-- Discrete truncation well-posedness: for nonnegative adjacency weights `A`, `0 < ε`, and
`1 ≤ M`, truncating `u : Fin n → ℝ` at `±M` does not increase `graphGL n A ε u`. -/
theorem graphGL_truncation_le {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (u : Fin n → ℝ) :
    graphGL n A ε (fun i ↦ max (-M) (min M (u i))) ≤ graphGL n A ε u := by
  have hM0 : 0 ≤ M := by linarith
  rw [graphGL_def, graphGL_def, graphDirichlet_def, graphDirichlet_def]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ (hA i j)
    simpa [truncation] using sq_truncation_sub_le hM0 (fun t : ℝ ↦ if t = 0 then u i else u j) 0 1
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [truncation] using doubleWell_truncation_le hM (fun _ : ℝ ↦ u i) 0

/-- Any global minimizer of `graphGL n A ε` for `n > 0`, `A ≥ 0`, and `ε > 0` takes all values
in `[-1, 1]`. -/
theorem abs_le_one_of_isMinOn_graphGL {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {u : Fin n → ℝ}
    (hmin : IsMinOn (graphGL n A ε) Set.univ u) (i : Fin n) : |u i| ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let u' : Fin n → ℝ := fun j ↦ max (-1) (min 1 (u j))
  have hle_min : graphGL n A ε u ≤ graphGL n A ε u' := hmin (Set.mem_univ u')
  have hD : graphDirichlet n A u' ≤ graphDirichlet n A u := by
    rw [graphDirichlet_def, graphDirichlet_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left ?_ (hA j k)) (by positivity)
    simpa [u', truncation] using sq_truncation_sub_le zero_le_one
      (fun t : ℝ ↦ if t = 0 then u j else u k) 0 1
  have hW : ∑ j : Fin n, doubleWell (u' j) < ∑ j : Fin n, doubleWell (u j) := by
    refine Finset.sum_lt_sum (fun j _ ↦ by
      simpa [u', truncation] using doubleWell_truncation_le le_rfl (fun _ : ℝ ↦ u j) 0)
      ⟨i, Finset.mem_univ i, doubleWell_truncation_one_lt hgt⟩
  have hcoef : 0 < 1 / (ε * (n : ℝ)) := by positivity
  have hGL_lt : graphGL n A ε u' < graphGL n A ε u := by
    rw [graphGL_def, graphGL_def]
    exact add_lt_add_of_le_of_lt hD (mul_lt_mul_of_pos_left hW hcoef)
  linarith

/-- Any measurable bounded minimizer of `graphonGL W ε` (for `ε > 0` and nonnegative `L¹` kernel
`W`) takes values in `[-1, 1]` almost everywhere on `(0, 1)`. -/
theorem ae_abs_le_one_of_isMinOn_graphonGL {W : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW_nonneg : ∀ᵐ p ∂unitProdMeasure, 0 ≤ W p.1 p.2)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {u : ℝ → ℝ} {R : ℝ} (hu : Measurable u) (huR : ∀ x, |u x| ≤ R)
    (hmin : ∀ v : ℝ → ℝ, Measurable v → (∃ B, ∀ x, |v x| ≤ B) →
      graphonGL W ε (fun x ↦ Measure.dirac (u x)) ≤
        graphonGL W ε (fun x ↦ Measure.dirac (v x))) :
    ∀ᵐ x ∂unitMeasure, |u x| ≤ 1 := by
  by_contra hnot
  have hle_min := hmin (truncation 1 u) (measurable_truncation 1 hu)
    ⟨1, abs_truncation_le zero_le_one u⟩
  have hD : graphonDirichlet W (fun x ↦ Measure.dirac (truncation 1 u x)) ≤
      graphonDirichlet W (fun x ↦ Measure.dirac (u x)) :=
    graphonDirichlet_truncation_le hW_nonneg hW_int hu huR zero_le_one
  let d : ℝ → ℝ := fun x ↦ doubleWell (u x) - doubleWell (truncation 1 u x)
  have hd_nonneg : ∀ x, 0 ≤ d x := fun x ↦ sub_nonneg.mpr (doubleWell_truncation_le le_rfl u x)
  have hu_int : Integrable (fun x ↦ doubleWell (u x)) unitMeasure :=
    integrable_doubleWell_comp hu huR
  have htr_int : Integrable (fun x ↦ doubleWell (truncation 1 u x)) unitMeasure :=
    integrable_doubleWell_comp (measurable_truncation 1 hu) (abs_truncation_le zero_le_one u)
  have hd_int : Integrable d unitMeasure := hu_int.sub htr_int
  have hsupp_pos : 0 < unitMeasure (Function.support d) := by
    by_contra h0
    have hnull : unitMeasure (Function.support d) = 0 :=
      le_antisymm (le_of_not_gt h0) (bot_le)
    have hae0 : ∀ᵐ x ∂unitMeasure, d x = 0 := by
      rw [ae_iff]
      simpa [Function.support] using hnull
    refine hnot (hae0.mono fun x hx ↦ ?_)
    by_contra hgt
    push Not at hgt
    have hlt : 0 < d x := sub_pos.mpr (doubleWell_truncation_one_lt hgt)
    exact hlt.ne' hx
  have hd_pos : 0 < ∫ x, d x ∂unitMeasure :=
    (integral_pos_iff_support_of_nonneg hd_nonneg hd_int).mpr hsupp_pos
  have hW_lt : graphonDoubleWell doubleWell (fun x ↦ Measure.dirac (truncation 1 u x)) <
      graphonDoubleWell doubleWell (fun x ↦ Measure.dirac (u x)) := by
    rw [graphonDoubleWell_dirac, graphonDoubleWell_dirac]
    have hsub : ∫ x, d x ∂unitMeasure =
        ∫ x, doubleWell (u x) ∂unitMeasure -
          ∫ x, doubleWell (truncation 1 u x) ∂unitMeasure := integral_sub hu_int htr_int
    linarith
  have hGL_lt : graphonGL W ε (fun x ↦ Measure.dirac (truncation 1 u x)) <
      graphonGL W ε (fun x ↦ Measure.dirac (u x)) := by
    rw [graphonGL_def, graphonGL_def]
    exact add_lt_add_of_le_of_lt hD (mul_lt_mul_of_pos_left hW_lt (by positivity))
  linarith

/-! ### 6. Bridges to `TauCeti.DenseGraphLimits` Carriers -/

/-- Package a symmetric adjacency matrix `A : Fin n → Fin n → ℝ` into a canonical
`TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure` via `stepGraphonFn n A`. -/
noncomputable def stepGraphonSymmKernel {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) :
    TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure where
  toFun := stepGraphonFn n A
  symm' := stepGraphonFn_symm hA
  meas' := measurable_uncurry_stepGraphonFn n A
  bdd' := by
    refine ⟨∑ i : Fin n, ∑ j : Fin n, |A i j|, fun x y ↦ abs_stepGraphonFn_le ?_ ?_ x y⟩
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · intro i j
      exact (Finset.single_le_sum (f := fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l ↦ ∑ k, |A l k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Pointwise evaluation of `stepGraphonSymmKernel A hA`. -/
@[simp]
theorem stepGraphonSymmKernel_apply {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = A j i) (x y : ℝ) :
    stepGraphonSymmKernel A hA x y = stepGraphonFn n A x y := rfl

/-- Package a symmetric `[0, 1]`-valued jointly measurable kernel `W : ℝ → ℝ → ℝ` as a canonical
`TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure`. -/
def graphonOfFunction (W : ℝ → ℝ → ℝ) (hW_symm : ∀ x y, W x y = W y x)
    (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure where
  toFun := W
  symm' := hW_symm
  meas' := hW_meas
  bdd' := ⟨1, fun x y ↦ abs_le.mpr ⟨by linarith [(hW_mem x y).1], (hW_mem x y).2⟩⟩
  mem01' := hW_mem

/-- Pointwise evaluation of `graphonOfFunction`. -/
@[simp]
theorem graphonOfFunction_apply (W : ℝ → ℝ → ℝ) (hW_symm : ∀ x y, W x y = W y x)
    (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    graphonOfFunction W hW_symm hW_meas hW_mem x y = W x y := rfl

/-- If `A` is symmetric with entries in `[0, 1]`, `stepGraphonFn n A` defines a canonical
`TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure`. -/
noncomputable def stepGraphonGraphon {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA_symm : ∀ i j, A i j = A j i) (hA_mem : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure :=
  graphonOfFunction (stepGraphonFn n A) (stepGraphonFn_symm hA_symm)
    (measurable_uncurry_stepGraphonFn n A) fun x y ↦ by
      by_cases h : ∃ i j : Fin n, x ∈ stepInterval n i ∧ y ∈ stepInterval n j
      · obtain ⟨i, j, hi, hj⟩ := h
        rw [stepGraphonFn_apply_of_mem A hi hj]
        exact hA_mem i j
      · push Not at h
        have h0 : stepGraphonFn n A x y = 0 := by
          unfold stepGraphonFn
          exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            Set.indicator_of_notMem (fun (hm : (x, y) ∈ stepInterval n i ×ˢ stepInterval n j) ↦
              h i j hm.1 hm.2) _
        rw [h0]
        exact ⟨le_rfl, zero_le_one⟩

/-- Pointwise evaluation of `stepGraphonGraphon`. -/
@[simp]
theorem stepGraphonGraphon_apply {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA_symm : ∀ i j, A i j = A j i) (hA_mem : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    stepGraphonGraphon A hA_symm hA_mem x y = stepGraphonFn n A x y := rfl

end Papers.arxiv_2408_00422
