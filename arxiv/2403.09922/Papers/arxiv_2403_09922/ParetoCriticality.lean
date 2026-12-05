module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich
public import Papers.arxiv_2403_09922.ProximalSubproblem

import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mordukhovich Pareto Criticality, Normal-Cone Multipliers, and Subdifferential Closed-Graph Theory

Formalization of Mordukhovich Pareto criticality, exponential criticality invariance, normal-cone
multiplier sufficiency, indicator normal-cone identity, and repaired Hilbert and finite-dimensional
subdifferential closed-graph theorems for G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Sections 2, 3.1, and 4.1 (`main.tex`
lines 121–234, 432–465, 532–545). Companion counterexamples on `ℝ` and `ℓ²(ℕ, ℝ)` reside in
`Papers.«arxiv-2403.09922».CriticalityCounterexamples`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Mordukhovich Pareto criticality and single-coordinate variant**:
  `IsMordukhovichParetoCritical`, `isMordukhovichParetoCritical_def`,
  `isMordukhovichParetoCritical_iff`, `IsMordukhovichParetoCritical.mem`,
  `not_isMordukhovichParetoCritical_iff`, `IsSingleCoordParetoCritical`,
  `isSingleCoordParetoCritical_def`, `isSingleCoordParetoCritical_iff`,
  `IsSingleCoordParetoCritical.mem`, `IsSingleCoordParetoCritical.isMordukhovichParetoCritical`,
  `isSingleCoordParetoCritical_iff_of_subsingleton_subdiff`,
  `isSingleCoordParetoCritical_iff_of_hasStrictFDerivAt`,
  `isSingleCoordParetoCritical_iff_of_isEmpty`.
- **Exponential rescaling invariance**: `hilbertMordukhovichSubdiffReal_expObj`,
  `isMordukhovichParetoCritical_expObj_iff`, `isSingleCoordParetoCritical_expObj_iff`.
- **Normal-cone multiplier sufficiency**:
  `isMordukhovichParetoCritical_of_neg_sum_mem_normalCone`,
  `isMordukhovichParetoCritical_of_neg_sum_mem_normalCone_of_sum_eq_one`,
  `isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone_of_sum_pos`,
  `isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone`,
  `isSingleCoordParetoCritical_of_neg_sum_mem_normalCone_of_subsingleton`.
- **Indicator normal-cone identity and norm-weak closed-graph theorems**:
  `lowerSemicontinuous_charIndicator_of_isClosed`,
  `exists_charIndicator_eq_zero_and_subdiff_eq_normalCone`,
  `mem_hilbertMordukhovichSubdiffReal_of_locallyLipschitz_tendsto_norm_weak`,
  `mem_hilbertMordukhovichSubdiffReal_of_tendsto_weak_of_finiteDimensional`.

## Source correspondence

- `main.tex` lines 131–137 (`\label{exp}`, Remark 1): `hilbertMordukhovichSubdiffReal_expObj`,
  `isMordukhovichParetoCritical_expObj_iff`, `isSingleCoordParetoCritical_expObj_iff`.
- `main.tex` lines 182–187 (`\label{crit-pareto}`, Definition 1) and lines 432–465, 532–545
  (Corollaries 1 & 2, Theorem 5): `IsMordukhovichParetoCritical`, `IsSingleCoordParetoCritical`,
  `not_isMordukhovichParetoCritical_iff`,
  `isMordukhovichParetoCritical_of_neg_sum_mem_normalCone`,
  `isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone`.
- `main.tex` lines 202–210 (`\label{lemma1}`, Proposition 1):
  `hilbertMordukhovichSubdiff_charIndicator_eq_hilbertMordukhovichNormalCone`,
  `lowerSemicontinuous_charIndicator_of_isClosed`,
  `exists_charIndicator_eq_zero_and_subdiff_eq_normalCone`.
- `main.tex` lines 226–233 (`\label{weakgraph}`, Theorem 2 and Remark 2):
  `mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak`,
  `mem_hilbertMordukhovichSubdiffReal_of_locallyLipschitz_tendsto_norm_weak`,
  `mem_hilbertMordukhovichSubdiffReal_of_tendsto_weak_of_finiteDimensional`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Mordukhovich Pareto criticality and normal-cone multipliers -/

section ParetoCriticalityDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `xBar` is Mordukhovich Pareto critical for `F : H → ι → ℝ` on `Ω : Set H` if `xBar ∈ Ω` and
for every `y ∈ Ω` there exist `i : ι` and a primal Mordukhovich subgradient
`ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar` satisfying `0 ≤ ⟪ω, y - xBar⟫_ℝ`. -/
def IsMordukhovichParetoCritical (Ω : Set H) (F : H → ι → ℝ) (xBar : H) : Prop :=
  xBar ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : ι,
    ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar, 0 ≤ ⟪ω, y - xBar⟫_ℝ
theorem isMordukhovichParetoCritical_def (Ω : Set H) (F : H → ι → ℝ) (xBar : H) :
    IsMordukhovichParetoCritical Ω F xBar =
      (xBar ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : ι,
        ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar, 0 ≤ ⟪ω, y - xBar⟫_ℝ) := rfl
@[simp, grind =]
theorem isMordukhovichParetoCritical_iff {Ω : Set H} {F : H → ι → ℝ} {xBar : H} :
    IsMordukhovichParetoCritical Ω F xBar ↔
      xBar ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : ι,
        ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar, 0 ≤ ⟪ω, y - xBar⟫_ℝ :=
  Iff.rfl
/-- Feasibility projection for `IsMordukhovichParetoCritical`. -/
theorem IsMordukhovichParetoCritical.mem {Ω : Set H} {F : H → ι → ℝ} {xBar : H}
    (h : IsMordukhovichParetoCritical Ω F xBar) : xBar ∈ Ω := h.1

/-- Negation characterization of `IsMordukhovichParetoCritical` at a feasible point `xBar ∈ Ω`:
there exists a direction target `y ∈ Ω` making `⟪ω, y - xBar⟫_ℝ < 0` across every coordinate `i`
and every `ω ∈ ∂^M f_i(xBar)`. -/
theorem not_isMordukhovichParetoCritical_iff {Ω : Set H} {F : H → ι → ℝ} {xBar : H}
    (hx : xBar ∈ Ω) :
    ¬ IsMordukhovichParetoCritical Ω F xBar ↔
      ∃ y ∈ Ω, ∀ i : ι,
        ∀ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar, ⟪ω, y - xBar⟫_ℝ < 0 := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra! hall; exact hnot ⟨hx, hall⟩
  · rintro ⟨y, hy, hlt⟩ ⟨-, hall⟩
    obtain ⟨i, ω, hω, hineq⟩ := hall y hy; linarith [hlt i ω hω]

/-- Literal single-coordinate Pareto criticality (`main.tex` Definition 1): `xBar ∈ Ω` and there
exist a single coordinate `i : ι` and a single subgradient
`ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar` such that
`0 ≤ ⟪ω, y - xBar⟫_ℝ` for all `y ∈ Ω`. -/
def IsSingleCoordParetoCritical (Ω : Set H) (F : H → ι → ℝ) (xBar : H) : Prop :=
  xBar ∈ Ω ∧ ∃ i : ι,
    ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar, ∀ y ∈ Ω, 0 ≤ ⟪ω, y - xBar⟫_ℝ
theorem isSingleCoordParetoCritical_def (Ω : Set H) (F : H → ι → ℝ) (xBar : H) :
    IsSingleCoordParetoCritical Ω F xBar =
      (xBar ∈ Ω ∧ ∃ i : ι,
        ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar,
          ∀ y ∈ Ω, 0 ≤ ⟪ω, y - xBar⟫_ℝ) := rfl
@[simp, grind =]
theorem isSingleCoordParetoCritical_iff {Ω : Set H} {F : H → ι → ℝ} {xBar : H} :
    IsSingleCoordParetoCritical Ω F xBar ↔
      xBar ∈ Ω ∧ ∃ i : ι,
        ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar,
          ∀ y ∈ Ω, 0 ≤ ⟪ω, y - xBar⟫_ℝ := Iff.rfl
/-- Feasibility projection for `IsSingleCoordParetoCritical`. -/
theorem IsSingleCoordParetoCritical.mem {Ω : Set H} {F : H → ι → ℝ} {xBar : H}
    (h : IsSingleCoordParetoCritical Ω F xBar) : xBar ∈ Ω := h.1
/-- Every single-coordinate Pareto critical point is Mordukhovich Pareto critical. -/
theorem IsSingleCoordParetoCritical.isMordukhovichParetoCritical {Ω : Set H} {F : H → ι → ℝ}
    {xBar : H} (h : IsSingleCoordParetoCritical Ω F xBar) :
    IsMordukhovichParetoCritical Ω F xBar := by
  rcases h with ⟨hx, i, ω, hω, hall⟩; exact ⟨hx, fun y hy ↦ ⟨i, ω, hω, hall y hy⟩⟩

/-- On `[Subsingleton ι]`, `IsSingleCoordParetoCritical` and `IsMordukhovichParetoCritical`
coincide whenever every coordinate Mordukhovich subdifferential at `xBar` has at most one element.
-/
theorem isSingleCoordParetoCritical_iff_of_subsingleton_subdiff [Subsingleton ι] {Ω : Set H}
    {F : H → ι → ℝ} {xBar : H}
    (hsub : ∀ i, (hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar).Subsingleton) :
    IsSingleCoordParetoCritical Ω F xBar ↔ IsMordukhovichParetoCritical Ω F xBar := by
  refine ⟨IsSingleCoordParetoCritical.isMordukhovichParetoCritical, fun ⟨hx, hall⟩ ↦ ?_⟩
  obtain ⟨i₀, ω₀, hω₀, -⟩ := hall xBar hx
  refine ⟨hx, i₀, ω₀, hω₀, fun y hy ↦ ?_⟩
  obtain ⟨i, ω, hω, hineq⟩ := hall y hy
  cases Subsingleton.elim i i₀; rwa [hsub i₀ hω₀ hω]
/-- On `[Subsingleton ι]`, `IsSingleCoordParetoCritical` and `IsMordukhovichParetoCritical`
coincide whenever every coordinate has a strict Fréchet derivative at `xBar`. -/
theorem isSingleCoordParetoCritical_iff_of_hasStrictFDerivAt [Subsingleton ι] {Ω : Set H}
    {F : H → ι → ℝ} {xBar : H} {gradF : ι → H}
    (hderiv : ∀ i, HasStrictFDerivAt (fun x ↦ F x i) (innerSL ℝ (gradF i)) xBar) :
    IsSingleCoordParetoCritical Ω F xBar ↔ IsMordukhovichParetoCritical Ω F xBar :=
  isSingleCoordParetoCritical_iff_of_subsingleton_subdiff fun i ↦ by
    rw [(hderiv i).hilbertMordukhovichSubdiffReal_eq_singleton]; exact subsingleton_singleton
/-- On `[IsEmpty ι]`, both criticality predicates are false and hence equivalent. -/
@[grind =] theorem isSingleCoordParetoCritical_iff_of_isEmpty [IsEmpty ι] {Ω : Set H}
    {F : H → ι → ℝ} {xBar : H} :
    IsSingleCoordParetoCritical Ω F xBar ↔ IsMordukhovichParetoCritical Ω F xBar :=
  isSingleCoordParetoCritical_iff_of_subsingleton_subdiff fun i ↦ isEmptyElim i

/-- Coordinatewise exponential chain rule for `expObj`:
`∂^M (expObj F · i)(xBar) = Real.exp (F xBar i) • ∂^M (F · i)(xBar)`. -/
theorem hilbertMordukhovichSubdiffReal_expObj (F : H → ι → ℝ) (xBar : H) (i : ι) :
    hilbertMordukhovichSubdiffReal (fun x ↦ expObj F x i) xBar =
      Real.exp (F xBar i) • hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar := by
  have hfun : (fun x ↦ expObj F x i) = fun x ↦ Real.exp (F x i) := funext fun x ↦ expObj_apply F x i
  rw [hfun, hilbertMordukhovichSubdiffReal_exp_comp]

/-- **Exponential invariance of `IsMordukhovichParetoCritical`** (Remark 1, `\label{exp}`):
`xBar` is Mordukhovich Pareto critical for `expObj F` on `Ω` iff it is for `F`. -/
@[grind =]
theorem isMordukhovichParetoCritical_expObj_iff {Ω : Set H} {F : H → ι → ℝ} {xBar : H} :
    IsMordukhovichParetoCritical Ω (expObj F) xBar ↔ IsMordukhovichParetoCritical Ω F xBar := by
  rw [isMordukhovichParetoCritical_iff, isMordukhovichParetoCritical_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ exists_congr fun i ↦ ?_
  rw [hilbertMordukhovichSubdiffReal_expObj]
  have hpos : 0 < Real.exp (F xBar i) := Real.exp_pos (F xBar i)
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ω₀, hω₀, rfl⟩, hineq⟩
    rw [real_inner_smul_left] at hineq
    exact ⟨ω₀, hω₀, (mul_nonneg_iff_of_pos_left hpos).mp hineq⟩
  · rintro ⟨ω₀, hω₀, hineq⟩
    exact ⟨Real.exp (F xBar i) • ω₀, smul_mem_smul_set hω₀,
      by rw [real_inner_smul_left]; exact mul_nonneg hpos.le hineq⟩

/-- **Exponential invariance of `IsSingleCoordParetoCritical`** (Remark 1, `\label{exp}`):
`xBar` is single-coordinate Pareto critical for `expObj F` on `Ω` iff it is for `F`. -/
@[grind =]
theorem isSingleCoordParetoCritical_expObj_iff {Ω : Set H} {F : H → ι → ℝ} {xBar : H} :
    IsSingleCoordParetoCritical Ω (expObj F) xBar ↔ IsSingleCoordParetoCritical Ω F xBar := by
  rw [isSingleCoordParetoCritical_iff, isSingleCoordParetoCritical_iff]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  rw [hilbertMordukhovichSubdiffReal_expObj]
  have hpos : 0 < Real.exp (F xBar i) := Real.exp_pos (F xBar i)
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ω₀, hω₀, rfl⟩, hall⟩
    refine ⟨ω₀, hω₀, fun y hy ↦ (mul_nonneg_iff_of_pos_left hpos).mp ?_⟩
    simpa only [real_inner_smul_left] using hall y hy
  · rintro ⟨ω₀, hω₀, hall⟩
    refine ⟨Real.exp (F xBar i) • ω₀, smul_mem_smul_set hω₀, fun y hy ↦ ?_⟩
    rw [real_inner_smul_left]; exact mul_nonneg hpos.le (hall y hy)

end ParetoCriticalityDefs

section NormalConeMultipliers

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- **Normal-cone multiplier sufficiency for `IsMordukhovichParetoCritical` (single-subgradient
form)**: on a convex feasible set `Ω`, if `xBar ∈ Ω`, `∀ i, 0 ≤ γ i`, `0 < ∑ i, γ i`,
`∀ i, u i ∈ ∂^M f_i(xBar)`, and `-(∑ i, γ i • u i) ∈ N^M(xBar; Ω)`, then
`IsMordukhovichParetoCritical Ω F xBar`. -/
theorem isMordukhovichParetoCritical_of_neg_sum_mem_normalCone {Ω : Set H} {F : H → ι → ℝ}
    {xBar : H} {γ : ι → ℝ} {u : ι → H} (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hγ_nn : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i)
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hnc : -(∑ i, γ i • u i) ∈ hilbertMordukhovichNormalCone Ω xBar) :
    IsMordukhovichParetoCritical Ω F xBar := by
  classical
  by_contra hnot
  obtain ⟨y, hy, hlt⟩ := (not_isMordukhovichParetoCritical_iff hxBar).mp hnot
  have hnc_ineq := (mem_hilbertMordukhovichNormalCone_iff_of_convex hΩ hxBar).mp hnc y hy
  have hsum_nonneg : 0 ≤ ∑ i, γ i * ⟪u i, y - xBar⟫_ℝ := by
    rw [inner_neg_left, sum_inner] at hnc_ineq
    simp only [real_inner_smul_left] at hnc_ineq; linarith
  obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i₀ ∈ Finset.univ, 0 < γ i₀ :=
    Finset.exists_lt_of_sum_lt (by simpa only [Finset.sum_const_zero] using hγ_pos)
  have hterm_nonpos (i : ι) : γ i * ⟪u i, y - xBar⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hγ_nn i) (hlt i (u i) (hu i)).le
  have hi₀_neg : γ i₀ * ⟪u i₀, y - xBar⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg hi₀_pos (hlt i₀ (u i₀) (hu i₀))
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ γ i * ⟪u i, y - xBar⟫_ℝ)
    (Finset.mem_univ i₀)
  have herase : ∑ i ∈ Finset.univ.erase i₀, γ i * ⟪u i, y - xBar⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hterm_nonpos i
  linarith
/-- Probability-simplex specialization (`∑ i, γ i = 1`) of
`isMordukhovichParetoCritical_of_neg_sum_mem_normalCone`. -/
theorem isMordukhovichParetoCritical_of_neg_sum_mem_normalCone_of_sum_eq_one {Ω : Set H}
    {F : H → ι → ℝ} {xBar : H} {γ : ι → ℝ} {u : ι → H} (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hγ_nn : ∀ i, 0 ≤ γ i) (hγ_sum : ∑ i, γ i = 1)
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hnc : -(∑ i, γ i • u i) ∈ hilbertMordukhovichNormalCone Ω xBar) :
    IsMordukhovichParetoCritical Ω F xBar :=
  isMordukhovichParetoCritical_of_neg_sum_mem_normalCone hΩ hxBar hγ_nn
    (by rw [hγ_sum]; exact zero_lt_one) hu hnc

/-- **Normal-cone multiplier sufficiency for `IsMordukhovichParetoCritical` (two-subgradient
positive-sum form)**: allows distinct subgradients `u i, v i ∈ ∂^M f_i(xBar)` from objective and
improvement-constraint branches when `∂^M f_i(xBar)` is nonconvex. -/
theorem isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone_of_sum_pos {Ω : Set H}
    {F : H → ι → ℝ} {xBar : H} {α β : ι → ℝ} {u v : ι → H} (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (hsum_pos : 0 < ∑ i, (α i + β i))
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hv : ∀ i, v i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hnc : -(∑ i, (α i • u i + β i • v i)) ∈ hilbertMordukhovichNormalCone Ω xBar) :
    IsMordukhovichParetoCritical Ω F xBar := by
  have hcrit := isMordukhovichParetoCritical_of_neg_sum_mem_normalCone (Ω := Ω)
    (F := fun x (s : ι ⊕ ι) ↦ F x (Sum.elim id id s)) (γ := Sum.elim α β) (u := Sum.elim u v)
    hΩ hxBar (fun s ↦ by cases s with | inl i => exact hα_nn i | inr i => exact hβ_nn i)
    (by rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib])
    (fun s ↦ by cases s with | inl i => exact hu i | inr i => exact hv i)
    (by rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib])
  refine ⟨hxBar, fun y hy ↦ ?_⟩
  obtain ⟨s, ω, hω, h⟩ := hcrit.2 y hy; exact ⟨Sum.elim id id s, ω, hω, h⟩
/-- **Normal-cone multiplier sufficiency for `IsMordukhovichParetoCritical` (two-subgradient
normalized form)**: if `Convex ℝ Ω`, `xBar ∈ Ω`, `0 ≤ α i`, `0 ≤ β i`, `∑ i, (α i + β i) = 1`,
`u i ∈ ∂^M f_i(xBar)`, `v i ∈ ∂^M f_i(xBar)`, and `-(∑ i, (α i • u i + β i • v i)) ∈ N^M(xBar; Ω)`,
then `IsMordukhovichParetoCritical Ω F xBar`. -/
theorem isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone {Ω : Set H} {F : H → ι → ℝ}
    {xBar : H} {α β : ι → ℝ} {u v : ι → H} (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (hsum_one : ∑ i, (α i + β i) = 1)
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hv : ∀ i, v i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hnc : -(∑ i, (α i • u i + β i • v i)) ∈ hilbertMordukhovichNormalCone Ω xBar) :
    IsMordukhovichParetoCritical Ω F xBar :=
  isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone_of_sum_pos hΩ hxBar hα_nn hβ_nn
    (by rw [hsum_one]; exact zero_lt_one) hu hv hnc

/-- On `[Subsingleton ι]`, single-subgradient normal-cone stationarity implies the literal
`IsSingleCoordParetoCritical Ω F xBar` condition as well. -/
theorem isSingleCoordParetoCritical_of_neg_sum_mem_normalCone_of_subsingleton [Subsingleton ι]
    {Ω : Set H} {F : H → ι → ℝ} {xBar : H} {γ : ι → ℝ} {u : ι → H}
    (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω) (hγ_pos : 0 < ∑ i, γ i)
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xBar)
    (hnc : -(∑ i, γ i • u i) ∈ hilbertMordukhovichNormalCone Ω xBar) :
    IsSingleCoordParetoCritical Ω F xBar := by
  obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i₀ ∈ Finset.univ, 0 < γ i₀ :=
    Finset.exists_lt_of_sum_lt (by simpa only [Finset.sum_const_zero] using hγ_pos)
  rw [Fintype.sum_subsingleton (fun i ↦ γ i • u i) i₀] at hnc
  refine ⟨hxBar, i₀, u i₀, hu i₀, fun y hy ↦ ?_⟩
  have hle := (mem_hilbertMordukhovichNormalCone_iff_of_convex hΩ hxBar).mp hnc y hy
  rw [inner_neg_left, real_inner_smul_left] at hle
  exact (mul_nonneg_iff_of_pos_left hi₀_pos).mp (by linarith)

end NormalConeMultipliers

/-! ### 2. Indicator normal-cone identity and closed-graph theorems -/

section IndicatorAndClosedGraph

/-- For any closed set `Ω`, the characteristic indicator `charIndicator Ω` is lower semicontinuous.
-/
theorem lowerSemicontinuous_charIndicator_of_isClosed {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (hΩ : IsClosed Ω) : LowerSemicontinuous (charIndicator Ω) := fun x a ha ↦ by
  dsimp only [gt_iff_lt] at ha ⊢
  by_cases hx : x ∈ Ω
  · rw [charIndicator_of_mem hx] at ha
    refine Eventually.of_forall fun y ↦ ha.trans_le ?_
    by_cases hy : y ∈ Ω
    · rw [charIndicator_of_mem hy]
    · rw [charIndicator_of_notMem hy]; exact le_top
  · rw [charIndicator_of_notMem hx] at ha
    filter_upwards [hΩ.isOpen_compl.mem_nhds hx] with y hy
    rwa [charIndicator_of_notMem hy]

/-- **Paper-aligned Proposition 1 (`\label{lemma1}`, `main.tex` line 202)**: for a nonempty closed
set `Ω ⊆ H`, `charIndicator Ω` is proper (`∃ x₀ ∈ Ω, charIndicator Ω x₀ = 0`) and lower
semicontinuous, and its primal Mordukhovich subdifferential equals `hilbertMordukhovichNormalCone`
at every point `x : H`. -/
theorem exists_charIndicator_eq_zero_and_subdiff_eq_normalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Set H} (hne : Ω.Nonempty)
    (hΩ : IsClosed Ω) :
    (∃ x₀ ∈ Ω, charIndicator Ω x₀ = 0) ∧ LowerSemicontinuous (charIndicator Ω) ∧
      ∀ x : H,
        hilbertMordukhovichSubdiff (charIndicator Ω) x = hilbertMordukhovichNormalCone Ω x := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨⟨x₀, hx₀, charIndicator_of_mem hx₀⟩, lowerSemicontinuous_charIndicator_of_isClosed hΩ,
    hilbertMordukhovichSubdiff_charIndicator_eq_hilbertMordukhovichNormalCone Ω⟩

/-- **Norm-weak sequential closed graph theorem under `LocallyLipschitz`** (repaired Theorem 2,
`\label{weakgraph}`, `main.tex` line 226): in a complete real inner product space `H`, if `f` is
locally Lipschitz, `xSeq → x` in norm, `wSeq k ∈ ∂^M f(xSeq k)`, and `wSeq ⇀ w` weakly, then
`w ∈ ∂^M f(x)`. -/
theorem mem_hilbertMordukhovichSubdiffReal_of_locallyLipschitz_tendsto_norm_weak {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x w : H}
    {xSeq wSeq : ℕ → H} (hLip : LocallyLipschitz f) (hxSeq : Tendsto xSeq atTop (𝓝 x))
    (hwSeq : ∀ k, wSeq k ∈ hilbertMordukhovichSubdiffReal f (xSeq k))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (wSeq k)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ hilbertMordukhovichSubdiffReal f x := by
  obtain ⟨K, s, hs, hLipOn⟩ := hLip x
  exact mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak hs hLipOn hxSeq hwSeq hweak

/-- **Finite-dimensional weak-weak sequential closed graph theorem** (Theorem 2 in finite
dimensions, `main.tex` line 226 & Remark 2): on `[FiniteDimensional ℝ H]`, weak convergence
`xSeq ⇀ x` together with `wSeq k ∈ ∂^M f(xSeq k)` and `wSeq ⇀ w` implies `w ∈ ∂^M f(x)` for any
function `K`-Lipschitz on `s ∈ 𝓝 x`. -/
theorem mem_hilbertMordukhovichSubdiffReal_of_tendsto_weak_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ}
    {K : ℝ≥0} {s : Set H} {x w : H} {xSeq wSeq : ℕ → H} (hs : s ∈ 𝓝 x)
    (hLip : LipschitzOnWith K f s)
    (hxSeq : Tendsto (fun k ↦ toWeakSpace ℝ H (xSeq k)) atTop (𝓝 (toWeakSpace ℝ H x)))
    (hwSeq : ∀ k, wSeq k ∈ hilbertMordukhovichSubdiffReal f (xSeq k))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (wSeq k)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ hilbertMordukhovichSubdiffReal f x := by
  let b := stdOrthonormalBasis ℝ H
  have hcoord (i : Fin (Module.finrank ℝ H)) :
      Tendsto (fun k ↦ ⟪b i, xSeq k⟫_ℝ) atTop (𝓝 ⟪b i, x⟫_ℝ) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxSeq (innerSL ℝ (b i))
  have hstrong : Tendsto xSeq atTop (𝓝 x) := by
    have hsum : ∀ t : Finset (Fin (Module.finrank ℝ H)),
        Tendsto (fun k ↦ ∑ i ∈ t, ⟪b i, xSeq k⟫_ℝ • b i) atTop (𝓝 (∑ i ∈ t, ⟪b i, x⟫_ℝ • b i)) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | cons i t _ ih =>
        simp only [Finset.sum_cons]
        exact ((hcoord i).smul tendsto_const_nhds).add ih
    simpa only [b.sum_repr'] using hsum Finset.univ
  exact mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak hs hLip hstrong hwSeq hweak

end IndicatorAndClosedGraph

end Papers.arxiv_2403_09922
