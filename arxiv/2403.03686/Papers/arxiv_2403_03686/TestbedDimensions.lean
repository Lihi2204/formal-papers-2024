module

/- Source paper attribution (adapted work):
   Adapted from: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta,
   "A methodology for the Cross-dock Door Platforms design under uncertainty",
   arXiv:2403.03686 (v1), https://arxiv.org/abs/2403.03686v1.
   Copyright (c) 2024 Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2403_03686.Linearization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BSC Testbed Homogenization and Model Dimensions

This module formalizes the Basic Scenario Cluster (BSC) testbed homogenization scheme and the
structural constraint, variable, and nonzero-element dimension formulas for the linearized
mixed-integer programming reformulation (`LIP`) and its scenario-cluster submodels:

1. **BSC merged-instance homogenization**: `CrossDockProblem.IsBSCHomogenized`, eligibility
   restriction ($\mathcal{I}_m^\omega \subseteq \mathcal{I}_{b(\omega)}$,
   $\mathcal{J}_n^\omega \subseteq \mathcal{J}_{b(\omega)}$), exact equality under intra-BSC
   capacity sufficiency, and vanishing flow outside a scenario's BSC under second-stage feasibility.
2. **Scenario-active doors, active constraints, and `#nz` counts**: scenario-active door sets
   (`CrossDockProblem.scenActiveStrip`, `CrossDockProblem.scenActiveStack`), active constraint
   counts (`CrossDockProblem.lipActiveConstraintCount`), constraint-matrix nonzero counts `#nz`
   (`CrossDockProblem.scenLIPNonzeroCount`, `CrossDockProblem.lipNonzeroCount`), and uniform
   full-eligibility reductions (`uniformLIPNonzeroCount`,
   `CrossDockProblem.lipNonzeroCount_eq_uniform`).
3. **Merged-BSC and cluster dimensions**: `BSCBlockDims`, closed-form evaluators
   (`mergedLIPConstraintCount`, `mergedLIPBinaryVarCount`, `mergedLIPContVarCount`,
   `mergedLIPNonzeroCount`, `mergedLIPDimensions`), single-block agreement with uniform counts,
   the general bridge from `Fin r`-partitioned homogenized problems to `List.ofFn`, and exact
   benchmark dimensions for instances `I1`–`I8` and their largest scenario-cluster submodels.
4. **Concrete homogenized multi-BSC witness**: `homogenizedTwoBSCProblem`,
   `homogenizedTwoBSCDecision`, and `homogenizedTwoBSC_witness` merging a `1`-door BSC and a
   `2`-door BSC without outsourcing.

## Main declarations

- **BSC homogenization**: `CrossDockProblem.IsBSCHomogenized`,
  `CrossDockProblem.notMem_eligStrip_of_dStrip_eq_one`,
  `CrossDockProblem.notMem_eligStack_of_dStack_eq_one`,
  `CrossDockProblem.eligStrip_subset_of_isBSCHomogenized`,
  `CrossDockProblem.eligStack_subset_of_isBSCHomogenized`,
  `CrossDockProblem.eligStrip_eq_of_isBSCHomogenized`,
  `CrossDockProblem.eligStack_eq_of_isBSCHomogenized`,
  `CrossDockProblem.IsSecondStageFeasible.x_some_eq_zero_of_eligStrip_subset`,
  `CrossDockProblem.IsSecondStageFeasible.y_some_eq_zero_of_eligStack_subset`,
  `CrossDockProblem.IsSecondStageFeasible.x_some_eq_zero_of_isBSCHomogenized`,
  `CrossDockProblem.IsSecondStageFeasible.y_some_eq_zero_of_isBSCHomogenized`.
- **Active doors & `#nz` counts**: `CrossDockProblem.scenActiveStrip`,
  `CrossDockProblem.scenActiveStack`, `CrossDockProblem.scenActiveStrip_eq_of_forall_eq`,
  `CrossDockProblem.scenActiveStack_eq_of_forall_eq`, `CrossDockProblem.lipActiveConstraintCount`,
  `CrossDockProblem.lipActiveConstraintCount_le_lipConstraintCount`,
  `CrossDockProblem.lipActiveConstraintCount_eq_lipConstraintCount`,
  `CrossDockProblem.scenLIPNonzeroCount`, `CrossDockProblem.lipNonzeroCount`,
  `CrossDockProblem.lipNonzeroCount_of_elig_eq_univ`, `uniformLIPNonzeroCount`,
  `CrossDockProblem.lipNonzeroCount_eq_uniform`.
- **Merged-BSC & benchmark dimensions**: `BSCBlockDims`, `mergedLIPConstraintCount`,
  `mergedLIPBinaryVarCount`, `mergedLIPContVarCount`, `mergedLIPNonzeroCount`,
  `mergedLIPDimensions`, `mergedLIPConstraintCount_singleton_eq_uniform`,
  `mergedLIPBinaryVarCount_singleton_eq_uniform`, `mergedLIPContVarCount_singleton_eq_uniform`,
  `mergedLIPNonzeroCount_singleton_eq_uniform`,
  `CrossDockProblem.lipActiveConstraintCount_eq_merged`,
  `CrossDockProblem.lipBinaryVarCount_eq_merged`, `CrossDockProblem.lipContVarCount_eq_merged`,
  `CrossDockProblem.lipNonzeroCount_eq_merged`,
  `CrossDockProblem.lipDimensions_eq_merged_of_isBSCHomogenized`, `bsc8x4`, `bsc10x5`, `bsc15x6`,
  `bsc20x10`, `benchmarkLIPDimensions_singleBSC`, `benchmarkLIPDimensions_mergedBSC`,
  `benchmarkClusterDimensions`.
- **Concrete witness & source discrepancy checks**: `homogenizedTwoBSCDoors`,
  `homogenizedTwoBSCBlocks`, `homogenizedTwoBSCProblem`, `homogenizedTwoBSCDecision`,
  `homogenizedTwoBSC_witness`, `complementTwoBSCProblem`,
  `erratum_bscHomogenization_complement_disables_doors`, `erratum_table2_row_I7_dimensions`.

## Source correspondence

Corresponds to Section 6.1 and Section 6.2 of `arXiv:2403.03686v1`.

## Formalization Notes

See `README.md#formalization-notes` (Items 4 and 5): in Section 6.1 (line 768), BSC
homogenization fixes $D_i^\omega = 1$ on $i \in \mathcal{I} \setminus \mathcal{I}_b$ and
$D_j^\omega = 1$ on $j \in \mathcal{J} \setminus \mathcal{J}_b$ for $\omega \in \Omega_b$ rather
than the printed $\omega \in \Omega \setminus \Omega_b$ (`IsBSCHomogenized`,
`erratum_bscHomogenization_complement_disables_doors`); in Section 6.2 Table 2 (`\label{tb:2}`,
line 853, row `I7`), `#nz = 725480` records the second-stage nonzero subtotal omitting the `200`
first-stage nonzeros (full `#nz = 725680`), and `#m_c` for the `4`-scenario `20 × 10S` largest
cluster equals `35622` rather than `35662` (`benchmarkLIPDimensions_mergedBSC`,
`benchmarkClusterDimensions`, `erratum_table2_row_I7_dimensions`).
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Basic Scenario Cluster (BSC) merged-instance homogenization -/

namespace CrossDockProblem

section BSCHomogenization

variable {I J Ω B : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Basic Scenario Cluster (BSC) homogenization predicate for a merged instance: every scenario
`ω` assigned to BSC `bscOf ω` sets full capacity disruption `DStrip ω i = 1` on strip doors
`i ∉ Ib (bscOf ω)` and `DStack ω j = 1` on stack doors `j ∉ Jb (bscOf ω)` outside its inherited
BSC door subsets. -/
def IsBSCHomogenized (P : CrossDockProblem I J Ω KStrip KStack M N)
    (bscOf : Ω → B) (Ib : B → Finset I) (Jb : B → Finset J) : Prop :=
  (∀ ω : Ω, ∀ i : I, i ∉ Ib (bscOf ω) → P.DStrip ω i = 1) ∧
    (∀ ω : Ω, ∀ j : J, j ∉ Jb (bscOf ω) → P.DStack ω j = 1)

lemma isBSCHomogenized_def (P : CrossDockProblem I J Ω KStrip KStack M N)
    (bscOf : Ω → B) (Ib : B → Finset I) (Jb : B → Finset J) :
    P.IsBSCHomogenized bscOf Ib Jb = ((∀ ω : Ω, ∀ i : I, i ∉ Ib (bscOf ω) → P.DStrip ω i = 1) ∧
      (∀ ω : Ω, ∀ j : J, j ∉ Jb (bscOf ω) → P.DStack ω j = 1)) := rfl

@[simp, grind =] lemma isBSCHomogenized_iff {P : CrossDockProblem I J Ω KStrip KStack M N}
    {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J} :
    P.IsBSCHomogenized bscOf Ib Jb ↔ (∀ ω : Ω, ∀ i : I, i ∉ Ib (bscOf ω) → P.DStrip ω i = 1) ∧
      (∀ ω : Ω, ∀ j : J, j ∉ Jb (bscOf ω) → P.DStack ω j = 1) := Iff.rfl

/-- Under BSC homogenization, any strip door `i` outside `Ib (bscOf ω)` has `DStrip ω i = 1`. -/
theorem IsBSCHomogenized.dStrip_eq_one {P : CrossDockProblem I J Ω KStrip KStack M N}
    {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (h : P.IsBSCHomogenized bscOf Ib Jb) (ω : Ω) (i : I) (hi : i ∉ Ib (bscOf ω)) :
    P.DStrip ω i = 1 := h.1 ω i hi

/-- Under BSC homogenization, any stack door `j` outside `Jb (bscOf ω)` has `DStack ω j = 1`. -/
theorem IsBSCHomogenized.dStack_eq_one {P : CrossDockProblem I J Ω KStrip KStack M N}
    {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (h : P.IsBSCHomogenized bscOf Ib Jb) (ω : Ω) (j : J) (hj : j ∉ Jb (bscOf ω)) :
    P.DStack ω j = 1 := h.2 ω j hj

/-- Full strip-door disruption `DStrip ω i = 1` excludes door `i` from `P.eligStrip ω m` whenever
`0 < P.inVolume ω m`. -/
theorem notMem_eligStrip_of_dStrip_eq_one {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype I] {ω : Ω} [Fintype (N ω)] {m : M ω} {i : I}
    (hD : P.DStrip ω i = 1) (hm : 0 < P.inVolume ω m) : i ∉ P.eligStrip ω m := by
  rw [P.mem_eligStrip_iff]; rintro ⟨k, hk⟩; rw [hD, sub_self, zero_mul] at hk; linarith

/-- Full stack-door disruption `DStack ω j = 1` excludes door `j` from `P.eligStack ω n` whenever
`0 < P.outVolume ω n`. -/
theorem notMem_eligStack_of_dStack_eq_one {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype J] {ω : Ω} [Fintype (M ω)] {n : N ω} {j : J}
    (hD : P.DStack ω j = 1) (hn : 0 < P.outVolume ω n) : j ∉ P.eligStack ω n := by
  rw [P.mem_eligStack_iff]; rintro ⟨k, hk⟩; rw [hD, sub_self, zero_mul] at hk; linarith

/-- **Homogenization Strip Eligibility Restriction**: under `P.IsBSCHomogenized bscOf Ib Jb`, every
origin `m` with `0 < P.inVolume ω m` satisfies `P.eligStrip ω m ⊆ Ib (bscOf ω)`. -/
theorem eligStrip_subset_of_isBSCHomogenized {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype I] {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (hHom : P.IsBSCHomogenized bscOf Ib Jb) {ω : Ω} [Fintype (N ω)] {m : M ω}
    (hm : 0 < P.inVolume ω m) : P.eligStrip ω m ⊆ Ib (bscOf ω) := fun i hi ↦ by
  by_contra hNotMem
  exact P.notMem_eligStrip_of_dStrip_eq_one (hHom.dStrip_eq_one ω i hNotMem) hm hi

/-- **Homogenization Stack Eligibility Restriction**: under `P.IsBSCHomogenized bscOf Ib Jb`, every
destination `n` with `0 < P.outVolume ω n` satisfies `P.eligStack ω n ⊆ Jb (bscOf ω)`. -/
theorem eligStack_subset_of_isBSCHomogenized {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype J] {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (hHom : P.IsBSCHomogenized bscOf Ib Jb) {ω : Ω} [Fintype (M ω)] {n : N ω}
    (hn : 0 < P.outVolume ω n) : P.eligStack ω n ⊆ Jb (bscOf ω) := fun j hj ↦ by
  by_contra hNotMem
  exact P.notMem_eligStack_of_dStack_eq_one (hHom.dStack_eq_one ω j hNotMem) hn hj

/-- Exact characterization `P.eligStrip ω m = Ib (bscOf ω)` under BSC homogenization when
`0 < P.inVolume ω m` and every door in `Ib (bscOf ω)` accommodates `P.inVolume ω m`. -/
theorem eligStrip_eq_of_isBSCHomogenized {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype I] {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (hHom : P.IsBSCHomogenized bscOf Ib Jb) {ω : Ω} [Fintype (N ω)] {m : M ω}
    (hm : 0 < P.inVolume ω m)
    (hCap : ∀ i ∈ Ib (bscOf ω), ∃ k : KStrip i, P.inVolume ω m ≤ (1 - P.DStrip ω i) * P.S i k) :
    P.eligStrip ω m = Ib (bscOf ω) :=
  Finset.Subset.antisymm (P.eligStrip_subset_of_isBSCHomogenized hHom hm)
    fun i hi ↦ P.mem_eligStrip_iff.mpr (hCap i hi)

/-- Exact characterization `P.eligStack ω n = Jb (bscOf ω)` under BSC homogenization when
`0 < P.outVolume ω n` and every door in `Jb (bscOf ω)` accommodates `P.outVolume ω n`. -/
theorem eligStack_eq_of_isBSCHomogenized {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype J] {bscOf : Ω → B} {Ib : B → Finset I} {Jb : B → Finset J}
    (hHom : P.IsBSCHomogenized bscOf Ib Jb) {ω : Ω} [Fintype (M ω)] {n : N ω}
    (hn : 0 < P.outVolume ω n)
    (hCap : ∀ j ∈ Jb (bscOf ω), ∃ k : KStack j, P.outVolume ω n ≤ (1 - P.DStack ω j) * P.R j k) :
    P.eligStack ω n = Jb (bscOf ω) :=
  Finset.Subset.antisymm (P.eligStack_subset_of_isBSCHomogenized hHom hn)
    fun j hj ↦ P.mem_eligStack_iff.mpr (hCap j hj)

section ZeroFlowOutsideBSC

variable {P : CrossDockProblem I J Ω KStrip KStack M N}
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
variable {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
variable {sa : ScenarioAssignment I J (M ω) (N ω)}

/-- Under second-stage feasibility and `P.eligStrip ω m ⊆ Ib (bscOf ω)`, every strip door `i`
outside `Ib (bscOf ω)` carries zero assigned indicator `sa.x m (some i) = 0`. -/
theorem IsSecondStageFeasible.x_some_eq_zero_of_eligStrip_subset
    (hFeas : P.IsSecondStageFeasible fs ω sa) {bscOf : Ω → B} {Ib : B → Finset I}
    {m : M ω} (hSub : P.eligStrip ω m ⊆ Ib (bscOf ω)) {i : I} (hi : i ∉ Ib (bscOf ω)) :
    sa.x m (some i) = 0 :=
  hFeas.x_zero_not_elig m fun hMem ↦ hi (hSub (P.some_mem_eligStripAug_iff.mp hMem))

/-- Under second-stage feasibility and `P.eligStack ω n ⊆ Jb (bscOf ω)`, every stack door `j`
outside `Jb (bscOf ω)` carries zero assigned indicator `sa.y n (some j) = 0`. -/
theorem IsSecondStageFeasible.y_some_eq_zero_of_eligStack_subset
    (hFeas : P.IsSecondStageFeasible fs ω sa) {bscOf : Ω → B} {Jb : B → Finset J}
    {n : N ω} (hSub : P.eligStack ω n ⊆ Jb (bscOf ω)) {j : J} (hj : j ∉ Jb (bscOf ω)) :
    sa.y n (some j) = 0 :=
  hFeas.y_zero_not_elig n fun hMem ↦ hj (hSub (P.some_mem_eligStackAug_iff.mp hMem))

/-- Under BSC homogenization and second-stage feasibility, any origin `m` with
`0 < P.inVolume ω m` satisfies `sa.x m (some i) = 0` for all `i ∉ Ib (bscOf ω)`. -/
theorem IsSecondStageFeasible.x_some_eq_zero_of_isBSCHomogenized
    (hFeas : P.IsSecondStageFeasible fs ω sa) {bscOf : Ω → B}
    {Ib : B → Finset I} {Jb : B → Finset J} (hHom : P.IsBSCHomogenized bscOf Ib Jb)
    {m : M ω} (hm : 0 < P.inVolume ω m) {i : I} (hi : i ∉ Ib (bscOf ω)) :
    sa.x m (some i) = 0 :=
  hFeas.x_some_eq_zero_of_eligStrip_subset (P.eligStrip_subset_of_isBSCHomogenized hHom hm) hi

/-- Under BSC homogenization and second-stage feasibility, any destination `n` with
`0 < P.outVolume ω n` satisfies `sa.y n (some j) = 0` for all `j ∉ Jb (bscOf ω)`. -/
theorem IsSecondStageFeasible.y_some_eq_zero_of_isBSCHomogenized
    (hFeas : P.IsSecondStageFeasible fs ω sa) {bscOf : Ω → B}
    {Ib : B → Finset I} {Jb : B → Finset J} (hHom : P.IsBSCHomogenized bscOf Ib Jb)
    {n : N ω} (hn : 0 < P.outVolume ω n) {j : J} (hj : j ∉ Jb (bscOf ω)) :
    sa.y n (some j) = 0 :=
  hFeas.y_some_eq_zero_of_eligStack_subset (P.eligStack_subset_of_isBSCHomogenized hHom hn) hj

end ZeroFlowOutsideBSC

end BSCHomogenization

/-! ### 2. Scenario-active doors, active constraints, and constraint-matrix nonzero count `#nz` -/

section ActiveDoorsAndNonzeros

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Set of candidate strip doors active in scenario `ω` (`∃ m : M ω, i ∈ P.eligStrip ω m`). -/
noncomputable def scenActiveStrip (P : CrossDockProblem I J Ω KStrip KStack M N)
    [Fintype I] (ω : Ω) [Fintype (N ω)] : Finset I :=
  @Finset.filter I (fun i ↦ ∃ m : M ω, i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ

lemma scenActiveStrip_def (P : CrossDockProblem I J Ω KStrip KStack M N)
    [Fintype I] (ω : Ω) [Fintype (N ω)] :
    P.scenActiveStrip ω = @Finset.filter I (fun i ↦ ∃ m : M ω, i ∈ P.eligStrip ω m)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_scenActiveStrip_iff {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype I] {ω : Ω} [Fintype (N ω)] {i : I} :
    i ∈ P.scenActiveStrip ω ↔ ∃ m : M ω, i ∈ P.eligStrip ω m :=
  (@Finset.mem_filter I _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- Set of candidate stack doors active in scenario `ω` (`∃ n : N ω, j ∈ P.eligStack ω n`). -/
noncomputable def scenActiveStack (P : CrossDockProblem I J Ω KStrip KStack M N)
    [Fintype J] (ω : Ω) [Fintype (M ω)] : Finset J :=
  @Finset.filter J (fun j ↦ ∃ n : N ω, j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ

lemma scenActiveStack_def (P : CrossDockProblem I J Ω KStrip KStack M N)
    [Fintype J] (ω : Ω) [Fintype (M ω)] :
    P.scenActiveStack ω = @Finset.filter J (fun j ↦ ∃ n : N ω, j ∈ P.eligStack ω n)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_scenActiveStack_iff {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype J] {ω : Ω} [Fintype (M ω)] {j : J} :
    j ∈ P.scenActiveStack ω ↔ ∃ n : N ω, j ∈ P.eligStack ω n :=
  (@Finset.mem_filter J _ (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

/-- When `M ω` is nonempty and `P.eligStrip ω m = S` for all `m`, `P.scenActiveStrip ω = S`. -/
theorem scenActiveStrip_eq_of_forall_eq {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype I] {ω : Ω} [Nonempty (M ω)] [Fintype (N ω)] {S : Finset I}
    (h : ∀ m : M ω, P.eligStrip ω m = S) : P.scenActiveStrip ω = S := by
  rcases ‹Nonempty (M ω)› with ⟨m₀⟩
  ext i; simp only [mem_scenActiveStrip_iff, h]; exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨m₀, hi⟩⟩

/-- When `N ω` is nonempty and `P.eligStack ω n = T` for all `n`, `P.scenActiveStack ω = T`. -/
theorem scenActiveStack_eq_of_forall_eq {P : CrossDockProblem I J Ω KStrip KStack M N}
    [Fintype J] {ω : Ω} [Fintype (M ω)] [Nonempty (N ω)] {T : Finset J}
    (h : ∀ n : N ω, P.eligStack ω n = T) : P.scenActiveStack ω = T := by
  rcases ‹Nonempty (N ω)› with ⟨n₀⟩
  ext j; simp only [mem_scenActiveStack_iff, h]; exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨n₀, hj⟩⟩

section ScenarioNonzeros
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]

/-- Second-stage constraint-matrix nonzero entries in scenario `ω`: active door capacity rows,
assignment and outsourcing-link rows, and RLT1 marginal equations. -/
noncomputable def scenLIPNonzeroCount (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] : ℕ :=
  ((∑ i ∈ P.scenActiveStrip ω,
      ((@Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
        (Classical.decPred _) Finset.univ).card + Fintype.card (KStrip i))) +
    (∑ j ∈ P.scenActiveStack ω,
      ((@Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
        (Classical.decPred _) Finset.univ).card + Fintype.card (KStack j)))) +
  ((2 * Fintype.card (M ω) + ∑ m : M ω, (P.eligStripAug ω m).card) +
    (2 * Fintype.card (N ω) + ∑ n : N ω, (P.eligStackAug ω n).card)) +
  ∑ m : M ω, ∑ n : N ω, ((P.eligStripAug ω m).card * ((P.eligStackAug ω n).card + 1) +
    (P.eligStackAug ω n).card * ((P.eligStripAug ω m).card + 1))

lemma scenLIPNonzeroCount_def (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.scenLIPNonzeroCount ω =
      ((∑ i ∈ P.scenActiveStrip ω,
          ((@Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ).card + Fintype.card (KStrip i))) +
        (∑ j ∈ P.scenActiveStack ω,
          ((@Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ).card + Fintype.card (KStack j)))) +
      ((2 * Fintype.card (M ω) + ∑ m : M ω, (P.eligStripAug ω m).card) +
        (2 * Fintype.card (N ω) + ∑ n : N ω, (P.eligStackAug ω n).card)) +
      ∑ m : M ω, ∑ n : N ω, ((P.eligStripAug ω m).card * ((P.eligStackAug ω n).card + 1) +
        (P.eligStackAug ω n).card * ((P.eligStripAug ω m).card + 1)) := rfl

@[simp, grind =] lemma scenLIPNonzeroCount_apply (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.scenLIPNonzeroCount ω =
      ((∑ i ∈ P.scenActiveStrip ω,
          ((@Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ).card + Fintype.card (KStrip i))) +
        (∑ j ∈ P.scenActiveStack ω,
          ((@Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ).card + Fintype.card (KStack j)))) +
      ((2 * Fintype.card (M ω) + ∑ m : M ω, (P.eligStripAug ω m).card) +
        (2 * Fintype.card (N ω) + ∑ n : N ω, (P.eligStackAug ω n).card)) +
      ∑ m : M ω, ∑ n : N ω, ((P.eligStripAug ω m).card * ((P.eligStackAug ω n).card + 1) +
        (P.eligStackAug ω n).card * ((P.eligStripAug ω m).card + 1)) := rfl

end ScenarioNonzeros

section ActiveConstraintAndNonzeroCounts

variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Active structural constraint count `#m` for model `LIP`, generating second-stage capacity rows
in each scenario `ω` over `P.scenActiveStrip ω` and `P.scenActiveStack ω`. -/
noncomputable def lipActiveConstraintCount : ℕ :=
  (Fintype.card I + 1 + Fintype.card J + 1) +
    (∑ ω : Ω, ((P.scenActiveStrip ω).card + 2 * Fintype.card (M ω) +
      (P.scenActiveStack ω).card + 2 * Fintype.card (N ω))) +
    ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω, ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card)

lemma lipActiveConstraintCount_def :
    P.lipActiveConstraintCount = (Fintype.card I + 1 + Fintype.card J + 1) +
      (∑ ω : Ω, ((P.scenActiveStrip ω).card + 2 * Fintype.card (M ω) +
        (P.scenActiveStack ω).card + 2 * Fintype.card (N ω))) +
      ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
        ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card) := rfl

@[simp, grind =] lemma lipActiveConstraintCount_apply :
    P.lipActiveConstraintCount = (Fintype.card I + 1 + Fintype.card J + 1) +
      (∑ ω : Ω, ((P.scenActiveStrip ω).card + 2 * Fintype.card (M ω) +
        (P.scenActiveStack ω).card + 2 * Fintype.card (N ω))) +
      ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
        ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card) := rfl

/-- Active structural constraints never outnumber unpruned constraints `P.lipConstraintCount`. -/
theorem lipActiveConstraintCount_le_lipConstraintCount :
    P.lipActiveConstraintCount ≤ P.lipConstraintCount := by
  rw [lipActiveConstraintCount_apply, P.lipConstraintCount_apply]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum fun ω _ ↦ ?_) _) _
  have hI : (P.scenActiveStrip ω).card ≤ Fintype.card I := Finset.card_le_univ _
  have hJ : (P.scenActiveStack ω).card ≤ Fintype.card J := Finset.card_le_univ _
  omega

/-- Agreement `P.lipActiveConstraintCount = P.lipConstraintCount` whenever all candidate strip and
stack doors are active in every scenario. -/
theorem lipActiveConstraintCount_eq_lipConstraintCount
    (hStrip : ∀ ω : Ω, P.scenActiveStrip ω = Finset.univ)
    (hStack : ∀ ω : Ω, P.scenActiveStack ω = Finset.univ) :
    P.lipActiveConstraintCount = P.lipConstraintCount := by
  simp [lipActiveConstraintCount_apply, hStrip, hStack]

/-- Total count `#nz` of structural constraint-matrix nonzero entries in model `LIP`:
first-stage clique and cover nonzeros plus per-scenario second-stage nonzeros. -/
noncomputable def lipNonzeroCount [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] : ℕ :=
  (2 * (∑ i : I, Fintype.card (KStrip i)) + 2 * (∑ j : J, Fintype.card (KStack j))) +
    ∑ ω : Ω, P.scenLIPNonzeroCount ω

lemma lipNonzeroCount_def [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] :
    P.lipNonzeroCount =
      (2 * (∑ i : I, Fintype.card (KStrip i)) + 2 * (∑ j : J, Fintype.card (KStack j))) +
        ∑ ω : Ω, P.scenLIPNonzeroCount ω := rfl

@[simp, grind =] lemma lipNonzeroCount_apply [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] :
    P.lipNonzeroCount =
      (2 * (∑ i : I, Fintype.card (KStrip i)) + 2 * (∑ j : J, Fintype.card (KStack j))) +
        ∑ ω : Ω, P.scenLIPNonzeroCount ω := rfl

/-- Closed-form constraint-matrix nonzero count when all candidate doors are eligible in every
scenario with nonempty origin and destination node sets. -/
theorem lipNonzeroCount_of_elig_eq_univ [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Nonempty (M ω)] [∀ ω, Nonempty (N ω)]
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ) :
    P.lipNonzeroCount =
      (2 * (∑ i : I, Fintype.card (KStrip i)) + 2 * (∑ j : J, Fintype.card (KStack j))) +
        ∑ ω : Ω, (((∑ i : I, (Fintype.card (M ω) + Fintype.card (KStrip i))) +
            (∑ j : J, (Fintype.card (N ω) + Fintype.card (KStack j)))) +
          ((2 * Fintype.card (M ω) + Fintype.card (M ω) * (Fintype.card I + 1)) +
            (2 * Fintype.card (N ω) + Fintype.card (N ω) * (Fintype.card J + 1))) +
          Fintype.card (M ω) * (Fintype.card (N ω) *
            ((Fintype.card I + 1) * (Fintype.card J + 2) +
              (Fintype.card J + 1) * (Fintype.card I + 2)))) := by
  have hActI : ∀ ω : Ω, P.scenActiveStrip ω = Finset.univ := fun ω ↦
    P.scenActiveStrip_eq_of_forall_eq (hStrip ω)
  have hActJ : ∀ ω : Ω, P.scenActiveStack ω = Finset.univ := fun ω ↦
    P.scenActiveStack_eq_of_forall_eq (hStack ω)
  simp [lipNonzeroCount_apply, hActI, hActJ, P.card_eligStripAug, P.card_eligStackAug,
    hStrip, hStack]

end ActiveConstraintAndNonzeroCounts

end ActiveDoorsAndNonzeros

end CrossDockProblem

section UniformNonzeroCount

/-- Closed-form constraint-matrix nonzero count `#nz` for a uniform full-eligibility `LIP`
instance. -/
def uniformLIPNonzeroCount (nScen nStrip nStack nLevels nOrig nDest : ℕ) : ℕ :=
  (2 * (nStrip * nLevels) + 2 * (nStack * nLevels)) +
    nScen * (((nStrip * (nOrig + nLevels) + nStack * (nDest + nLevels)) +
      ((2 * nOrig + nOrig * (nStrip + 1)) + (2 * nDest + nDest * (nStack + 1)))) +
      nOrig * (nDest * ((nStrip + 1) * (nStack + 2) + (nStack + 1) * (nStrip + 2))))

lemma uniformLIPNonzeroCount_def (nScen nStrip nStack nLevels nOrig nDest : ℕ) :
    uniformLIPNonzeroCount nScen nStrip nStack nLevels nOrig nDest =
      (2 * (nStrip * nLevels) + 2 * (nStack * nLevels)) +
        nScen * (((nStrip * (nOrig + nLevels) + nStack * (nDest + nLevels)) +
          ((2 * nOrig + nOrig * (nStrip + 1)) + (2 * nDest + nDest * (nStack + 1)))) +
          nOrig * (nDest * ((nStrip + 1) * (nStack + 2) + (nStack + 1) * (nStrip + 2)))) := rfl

@[simp, grind =] lemma uniformLIPNonzeroCount_apply
    (nScen nStrip nStack nLevels nOrig nDest : ℕ) :
    uniformLIPNonzeroCount nScen nStrip nStack nLevels nOrig nDest =
      (2 * (nStrip * nLevels) + 2 * (nStack * nLevels)) +
        nScen * (((nStrip * (nOrig + nLevels) + nStack * (nDest + nLevels)) +
          ((2 * nOrig + nOrig * (nStrip + 1)) + (2 * nDest + nDest * (nStack + 1)))) +
          nOrig * (nDest * ((nStrip + 1) * (nStack + 2) + (nStack + 1) * (nStrip + 2)))) := rfl

/-- Reduction of `P.lipNonzeroCount` to `uniformLIPNonzeroCount` when all candidate doors are
eligible and capacity-level and node cardinalities are uniform across scenarios. -/
theorem CrossDockProblem.lipNonzeroCount_eq_uniform {I J Ω : Type*}
    {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
    (P : CrossDockProblem I J Ω KStrip KStack M N)
    [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] [∀ ω, Nonempty (M ω)] [∀ ω, Nonempty (N ω)]
    {nLevels nOrig nDest : ℕ} (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ)
    (hKS : ∀ i, Fintype.card (KStrip i) = nLevels) (hKR : ∀ j, Fintype.card (KStack j) = nLevels)
    (hM : ∀ ω, Fintype.card (M ω) = nOrig) (hN : ∀ ω, Fintype.card (N ω) = nDest) :
    P.lipNonzeroCount = uniformLIPNonzeroCount (Fintype.card Ω) (Fintype.card I) (Fintype.card J)
      nLevels nOrig nDest := by
  rw [P.lipNonzeroCount_of_elig_eq_univ hStrip hStack, uniformLIPNonzeroCount_apply]
  simp [hKS, hKR, hM, hN]

end UniformNonzeroCount

/-! ### 3. Merged-BSC dimension blocks, general homogenized bridge, and benchmark dimensions -/

section MergedBSCDimensions

/-- Dimension parameters of a Basic Scenario Cluster (BSC) block embedded in a merged two-stage
`CDDP-TS` / `LIP` instance or scenario-cluster submodel. -/
@[ext]
structure BSCBlockDims where
  /-- Number of scenarios $|\Omega_b|$ belonging to the BSC block. -/
  nScen : ℕ
  /-- Number of active strip doors $|\mathcal{I}_b|$ inherited from the BSC block. -/
  nStripB : ℕ
  /-- Number of active stack doors $|\mathcal{J}_b|$ inherited from the BSC block. -/
  nStackB : ℕ
  /-- Number of origin nodes $|\mathcal{M}^\omega|$ per scenario in the BSC block. -/
  nOrig : ℕ
  /-- Number of destination nodes $|\mathcal{N}^\omega|$ per scenario in the BSC block. -/
  nDest : ℕ

/-- Closed-form active constraint count `#m` for a merged-BSC `LIP` model or cluster submodel. -/
def mergedLIPConstraintCount (nStrip nStack : ℕ) (blocks : List BSCBlockDims) : ℕ :=
  ((nStrip + 1) + (nStack + 1)) +
    (blocks.map fun b ↦ b.nScen * ((b.nStripB + 2 * b.nOrig + b.nStackB + 2 * b.nDest) +
      b.nOrig * (b.nDest * ((b.nStripB + 1) + (b.nStackB + 1))))).sum

lemma mergedLIPConstraintCount_def (nStrip nStack : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPConstraintCount nStrip nStack blocks = ((nStrip + 1) + (nStack + 1)) +
      (blocks.map fun b ↦ b.nScen * ((b.nStripB + 2 * b.nOrig + b.nStackB + 2 * b.nDest) +
        b.nOrig * (b.nDest * ((b.nStripB + 1) + (b.nStackB + 1))))).sum := rfl

@[simp, grind =] lemma mergedLIPConstraintCount_apply
    (nStrip nStack : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPConstraintCount nStrip nStack blocks = ((nStrip + 1) + (nStack + 1)) +
      (blocks.map fun b ↦ b.nScen * ((b.nStripB + 2 * b.nOrig + b.nStackB + 2 * b.nDest) +
        b.nOrig * (b.nDest * ((b.nStripB + 1) + (b.nStackB + 1))))).sum := rfl

/-- Closed-form binary variable count `#n01` for a merged-BSC `LIP` model or cluster submodel. -/
def mergedLIPBinaryVarCount (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) : ℕ :=
  (nStrip * nLevels + nStack * nLevels) +
    (blocks.map fun b ↦ b.nScen * (b.nOrig * (b.nStripB + 1) + b.nDest * (b.nStackB + 1) + 2)).sum

lemma mergedLIPBinaryVarCount_def (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPBinaryVarCount nStrip nStack nLevels blocks = (nStrip * nLevels + nStack * nLevels) +
      (blocks.map fun b ↦
        b.nScen * (b.nOrig * (b.nStripB + 1) + b.nDest * (b.nStackB + 1) + 2)).sum := rfl

@[simp, grind =] lemma mergedLIPBinaryVarCount_apply
    (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPBinaryVarCount nStrip nStack nLevels blocks = (nStrip * nLevels + nStack * nLevels) +
      (blocks.map fun b ↦
        b.nScen * (b.nOrig * (b.nStripB + 1) + b.nDest * (b.nStackB + 1) + 2)).sum := rfl

/-- Closed-form continuous RLT1 variable count `#nc` for a merged-BSC `LIP` model or cluster
submodel. -/
def mergedLIPContVarCount (blocks : List BSCBlockDims) : ℕ :=
  (blocks.map fun b ↦ b.nScen * (b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 1))))).sum

lemma mergedLIPContVarCount_def (blocks : List BSCBlockDims) :
    mergedLIPContVarCount blocks = (blocks.map fun b ↦
      b.nScen * (b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 1))))).sum := rfl

@[simp, grind =] lemma mergedLIPContVarCount_apply (blocks : List BSCBlockDims) :
    mergedLIPContVarCount blocks = (blocks.map fun b ↦
      b.nScen * (b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 1))))).sum := rfl

/-- Closed-form constraint-matrix nonzero count `#nz` for a merged-BSC `LIP` model or cluster
submodel. -/
def mergedLIPNonzeroCount (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) : ℕ :=
  (2 * nStrip * nLevels + 2 * nStack * nLevels) +
    (blocks.map fun b ↦ b.nScen * (((b.nStripB * (b.nOrig + nLevels) +
        b.nStackB * (b.nDest + nLevels)) +
      ((2 * b.nOrig + b.nOrig * (b.nStripB + 1)) + (2 * b.nDest + b.nDest * (b.nStackB + 1)))) +
      b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 2) +
        (b.nStackB + 1) * (b.nStripB + 2))))).sum

lemma mergedLIPNonzeroCount_def (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPNonzeroCount nStrip nStack nLevels blocks =
      (2 * nStrip * nLevels + 2 * nStack * nLevels) +
        (blocks.map fun b ↦ b.nScen * (((b.nStripB * (b.nOrig + nLevels) +
            b.nStackB * (b.nDest + nLevels)) +
          ((2 * b.nOrig + b.nOrig * (b.nStripB + 1)) +
            (2 * b.nDest + b.nDest * (b.nStackB + 1)))) +
          b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 2) +
            (b.nStackB + 1) * (b.nStripB + 2))))).sum := rfl

@[simp, grind =] lemma mergedLIPNonzeroCount_apply
    (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPNonzeroCount nStrip nStack nLevels blocks =
      (2 * nStrip * nLevels + 2 * nStack * nLevels) +
        (blocks.map fun b ↦ b.nScen * (((b.nStripB * (b.nOrig + nLevels) +
            b.nStackB * (b.nDest + nLevels)) +
          ((2 * b.nOrig + b.nOrig * (b.nStripB + 1)) +
            (2 * b.nDest + b.nDest * (b.nStackB + 1)))) +
          b.nOrig * (b.nDest * ((b.nStripB + 1) * (b.nStackB + 2) +
            (b.nStackB + 1) * (b.nStripB + 2))))).sum := rfl

/-- Complete 4-tuple `(#m, #n01, #nc, #nz)` of structural dimensions for a merged-BSC `LIP` model
or scenario-cluster submodel. -/
def mergedLIPDimensions (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    ℕ × ℕ × ℕ × ℕ :=
  (mergedLIPConstraintCount nStrip nStack blocks,
    mergedLIPBinaryVarCount nStrip nStack nLevels blocks,
    mergedLIPContVarCount blocks, mergedLIPNonzeroCount nStrip nStack nLevels blocks)

lemma mergedLIPDimensions_def (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPDimensions nStrip nStack nLevels blocks =
      (mergedLIPConstraintCount nStrip nStack blocks,
        mergedLIPBinaryVarCount nStrip nStack nLevels blocks,
        mergedLIPContVarCount blocks, mergedLIPNonzeroCount nStrip nStack nLevels blocks) := rfl

@[simp, grind =] lemma mergedLIPDimensions_apply
    (nStrip nStack nLevels : ℕ) (blocks : List BSCBlockDims) :
    mergedLIPDimensions nStrip nStack nLevels blocks =
      (mergedLIPConstraintCount nStrip nStack blocks,
        mergedLIPBinaryVarCount nStrip nStack nLevels blocks,
        mergedLIPContVarCount blocks, mergedLIPNonzeroCount nStrip nStack nLevels blocks) := rfl

/-- Single-block agreement between `mergedLIPConstraintCount` and `uniformLIPConstraintCount`. -/
theorem mergedLIPConstraintCount_singleton_eq_uniform (nStrip nStack : ℕ) (b : BSCBlockDims)
    (hStrip : b.nStripB = nStrip) (hStack : b.nStackB = nStack) :
    mergedLIPConstraintCount nStrip nStack [b] =
      uniformLIPConstraintCount b.nScen nStrip nStack b.nOrig b.nDest := by
  simp only [mergedLIPConstraintCount_apply, uniformLIPConstraintCount_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hStrip, hStack]; ring

/-- Single-block agreement between `mergedLIPBinaryVarCount` and `uniformLIPBinaryVarCount`. -/
theorem mergedLIPBinaryVarCount_singleton_eq_uniform (nStrip nStack nLevels : ℕ)
    (b : BSCBlockDims) (hStrip : b.nStripB = nStrip) (hStack : b.nStackB = nStack) :
    mergedLIPBinaryVarCount nStrip nStack nLevels [b] =
      uniformLIPBinaryVarCount b.nScen nStrip nStack nLevels b.nOrig b.nDest := by
  simp only [mergedLIPBinaryVarCount_apply, uniformLIPBinaryVarCount_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hStrip, hStack]; ring

/-- Single-block agreement between `mergedLIPContVarCount` and `uniformLIPContVarCount`. -/
theorem mergedLIPContVarCount_singleton_eq_uniform (nStrip nStack : ℕ) (b : BSCBlockDims)
    (hStrip : b.nStripB = nStrip) (hStack : b.nStackB = nStack) :
    mergedLIPContVarCount [b] =
      uniformLIPContVarCount b.nScen nStrip nStack b.nOrig b.nDest := by
  simp only [mergedLIPContVarCount_apply, uniformLIPContVarCount_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hStrip, hStack]; ring

/-- Single-block agreement between `mergedLIPNonzeroCount` and `uniformLIPNonzeroCount`. -/
theorem mergedLIPNonzeroCount_singleton_eq_uniform (nStrip nStack nLevels : ℕ)
    (b : BSCBlockDims) (hStrip : b.nStripB = nStrip) (hStack : b.nStackB = nStack) :
    mergedLIPNonzeroCount nStrip nStack nLevels [b] =
      uniformLIPNonzeroCount b.nScen nStrip nStack nLevels b.nOrig b.nDest := by
  simp only [mergedLIPNonzeroCount_apply, uniformLIPNonzeroCount_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hStrip, hStack]; ring

namespace CrossDockProblem

section PartitionBridge

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

private lemma sum_fiber_const {r : ℕ} (bscOf : Ω → Fin r) (g : Ω → ℕ) (f v : Fin r → ℕ)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = f b)
    (hVal : ∀ ω : Ω, g ω = v (bscOf ω)) :
    ∑ ω : Ω, g ω = (List.ofFn fun b : Fin r ↦ f b * v b).sum := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bscOf) (fun _ _ ↦ Finset.mem_univ _), List.sum_ofFn]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hFib : ∑ x ∈ Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b), g x =
      ∑ _x ∈ Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b), v b :=
    Finset.sum_congr rfl fun ω hω ↦ by rw [hVal ω, (Finset.mem_filter.mp hω).2]
  rw [hFib, Finset.sum_const, smul_eq_mul, hScen b]

/-- Bridge expressing `P.lipActiveConstraintCount` via `mergedLIPConstraintCount`. -/
theorem lipActiveConstraintCount_eq_merged [∀ ω, Nonempty (M ω)] [∀ ω, Nonempty (N ω)]
    {r : ℕ} (bscOf : Ω → Fin r) (Ib : Fin r → Finset I) (Jb : Fin r → Finset J)
    (blocks : Fin r → BSCBlockDims)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = (blocks b).nScen)
    (hIb : ∀ b : Fin r, (Ib b).card = (blocks b).nStripB)
    (hJb : ∀ b : Fin r, (Jb b).card = (blocks b).nStackB)
    (hM : ∀ ω : Ω, Fintype.card (M ω) = (blocks (bscOf ω)).nOrig)
    (hN : ∀ ω : Ω, Fintype.card (N ω) = (blocks (bscOf ω)).nDest)
    (hStrip : ∀ ω m, P.eligStrip ω m = Ib (bscOf ω))
    (hStack : ∀ ω n, P.eligStack ω n = Jb (bscOf ω)) :
    P.lipActiveConstraintCount =
      mergedLIPConstraintCount (Fintype.card I) (Fintype.card J) (List.ofFn blocks) := by
  have hActI : ∀ ω, (P.scenActiveStrip ω).card = (blocks (bscOf ω)).nStripB := fun ω ↦ by
    rw [P.scenActiveStrip_eq_of_forall_eq (hStrip ω), hIb]
  have hActJ : ∀ ω, (P.scenActiveStack ω).card = (blocks (bscOf ω)).nStackB := fun ω ↦ by
    rw [P.scenActiveStack_eq_of_forall_eq (hStack ω), hJb]
  have h1 : Fintype.card I + 1 + Fintype.card J + 1 =
      (Fintype.card I + 1) + (Fintype.card J + 1) := by omega
  rw [lipActiveConstraintCount_apply, Nat.add_assoc, h1, mergedLIPConstraintCount_apply,
    List.map_ofFn]
  congr 1; rw [← Finset.sum_add_distrib]
  refine sum_fiber_const bscOf _ (fun b ↦ (blocks b).nScen) _ hScen fun ω ↦ ?_
  simp [hActI ω, hActJ ω, hM ω, hN ω, P.card_eligStripAug, P.card_eligStackAug,
    hStrip ω, hStack ω, hIb, hJb]

/-- Bridge expressing `P.lipBinaryVarCount` via `mergedLIPBinaryVarCount`. -/
theorem lipBinaryVarCount_eq_merged [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    {r nLevels : ℕ} (bscOf : Ω → Fin r) (Ib : Fin r → Finset I) (Jb : Fin r → Finset J)
    (blocks : Fin r → BSCBlockDims)
    (hKS : ∀ i : I, Fintype.card (KStrip i) = nLevels)
    (hKR : ∀ j : J, Fintype.card (KStack j) = nLevels)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = (blocks b).nScen)
    (hIb : ∀ b : Fin r, (Ib b).card = (blocks b).nStripB)
    (hJb : ∀ b : Fin r, (Jb b).card = (blocks b).nStackB)
    (hM : ∀ ω : Ω, Fintype.card (M ω) = (blocks (bscOf ω)).nOrig)
    (hN : ∀ ω : Ω, Fintype.card (N ω) = (blocks (bscOf ω)).nDest)
    (hStrip : ∀ ω m, P.eligStrip ω m = Ib (bscOf ω))
    (hStack : ∀ ω n, P.eligStack ω n = Jb (bscOf ω)) :
    P.lipBinaryVarCount =
      mergedLIPBinaryVarCount (Fintype.card I) (Fintype.card J) nLevels (List.ofFn blocks) := by
  rw [P.lipBinaryVarCount_apply, mergedLIPBinaryVarCount_apply, List.map_ofFn]; congr 1
  · simp [hKS, hKR]
  · refine sum_fiber_const bscOf _ (fun b ↦ (blocks b).nScen) _ hScen fun ω ↦ ?_
    simp [hM ω, hN ω, P.card_eligStripAug, P.card_eligStackAug, hStrip ω, hStack ω, hIb, hJb]

/-- Bridge expressing `P.lipContVarCount` via `mergedLIPContVarCount`. -/
theorem lipContVarCount_eq_merged
    {r : ℕ} (bscOf : Ω → Fin r) (Ib : Fin r → Finset I) (Jb : Fin r → Finset J)
    (blocks : Fin r → BSCBlockDims)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = (blocks b).nScen)
    (hIb : ∀ b : Fin r, (Ib b).card = (blocks b).nStripB)
    (hJb : ∀ b : Fin r, (Jb b).card = (blocks b).nStackB)
    (hM : ∀ ω : Ω, Fintype.card (M ω) = (blocks (bscOf ω)).nOrig)
    (hN : ∀ ω : Ω, Fintype.card (N ω) = (blocks (bscOf ω)).nDest)
    (hStrip : ∀ ω m, P.eligStrip ω m = Ib (bscOf ω))
    (hStack : ∀ ω n, P.eligStack ω n = Jb (bscOf ω)) :
    P.lipContVarCount = mergedLIPContVarCount (List.ofFn blocks) := by
  rw [P.lipContVarCount_apply, mergedLIPContVarCount_apply, List.map_ofFn]
  refine sum_fiber_const bscOf _ (fun b ↦ (blocks b).nScen) _ hScen fun ω ↦ ?_
  simp [hM ω, hN ω, P.card_eligStripAug, P.card_eligStackAug, hStrip ω, hStack ω, hIb, hJb]

/-- Bridge expressing `P.lipNonzeroCount` via `mergedLIPNonzeroCount`. -/
theorem lipNonzeroCount_eq_merged [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Nonempty (M ω)] [∀ ω, Nonempty (N ω)] {r nLevels : ℕ}
    (bscOf : Ω → Fin r) (Ib : Fin r → Finset I) (Jb : Fin r → Finset J)
    (blocks : Fin r → BSCBlockDims)
    (hKS : ∀ i : I, Fintype.card (KStrip i) = nLevels)
    (hKR : ∀ j : J, Fintype.card (KStack j) = nLevels)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = (blocks b).nScen)
    (hIb : ∀ b : Fin r, (Ib b).card = (blocks b).nStripB)
    (hJb : ∀ b : Fin r, (Jb b).card = (blocks b).nStackB)
    (hM : ∀ ω : Ω, Fintype.card (M ω) = (blocks (bscOf ω)).nOrig)
    (hN : ∀ ω : Ω, Fintype.card (N ω) = (blocks (bscOf ω)).nDest)
    (hStrip : ∀ ω m, P.eligStrip ω m = Ib (bscOf ω))
    (hStack : ∀ ω n, P.eligStack ω n = Jb (bscOf ω)) :
    P.lipNonzeroCount =
      mergedLIPNonzeroCount (Fintype.card I) (Fintype.card J) nLevels (List.ofFn blocks) := by
  have hActI : ∀ ω, P.scenActiveStrip ω = Ib (bscOf ω) := fun ω ↦
    P.scenActiveStrip_eq_of_forall_eq (hStrip ω)
  have hActJ : ∀ ω, P.scenActiveStack ω = Jb (bscOf ω) := fun ω ↦
    P.scenActiveStack_eq_of_forall_eq (hStack ω)
  rw [P.lipNonzeroCount_apply, mergedLIPNonzeroCount_apply, List.map_ofFn]; congr 1
  · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hKS, hKR]; ring
  · refine sum_fiber_const bscOf _ (fun b ↦ (blocks b).nScen) _ hScen fun ω ↦ ?_
    rw [P.scenLIPNonzeroCount_apply]
    have hCapI : ∑ i ∈ P.scenActiveStrip ω,
        ((@Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ).card + Fintype.card (KStrip i)) =
        (blocks (bscOf ω)).nStripB * ((blocks (bscOf ω)).nOrig + nLevels) := by
      rw [hActI ω, Finset.sum_congr rfl (g := fun _ ↦ (blocks (bscOf ω)).nOrig + nLevels)
        fun i hi ↦ by simp [hStrip ω, hi, hM ω, hKS i], Finset.sum_const, smul_eq_mul, hIb]
    have hCapJ : ∑ j ∈ P.scenActiveStack ω,
        ((@Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ).card + Fintype.card (KStack j)) =
        (blocks (bscOf ω)).nStackB * ((blocks (bscOf ω)).nDest + nLevels) := by
      rw [hActJ ω, Finset.sum_congr rfl (g := fun _ ↦ (blocks (bscOf ω)).nDest + nLevels)
        fun j hj ↦ by simp [hStack ω, hj, hN ω, hKR j], Finset.sum_const, smul_eq_mul, hJb]
    rw [hCapI, hCapJ]
    simp [hM ω, hN ω, P.card_eligStripAug, P.card_eligStackAug, hStrip ω, hStack ω, hIb, hJb]

/-- **Merged-BSC Homogenized Dimension Theorem**: for any `Fin r`-partitioned homogenized
`CrossDockProblem` with positive node volumes and intra-BSC capacity levels accommodating each
node's volume, `(lipActiveConstraintCount, lipBinaryVarCount, lipContVarCount, lipNonzeroCount)`
equals `mergedLIPDimensions` over `List.ofFn blocks`. -/
theorem lipDimensions_eq_merged_of_isBSCHomogenized
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Nonempty (M ω)] [∀ ω, Nonempty (N ω)] {r nLevels : ℕ}
    (bscOf : Ω → Fin r) (Ib : Fin r → Finset I) (Jb : Fin r → Finset J)
    (blocks : Fin r → BSCBlockDims) (hHom : P.IsBSCHomogenized bscOf Ib Jb)
    (hKS : ∀ i : I, Fintype.card (KStrip i) = nLevels)
    (hKR : ∀ j : J, Fintype.card (KStack j) = nLevels)
    (hScen : ∀ b : Fin r, (Finset.univ.filter (fun ω : Ω ↦ bscOf ω = b)).card = (blocks b).nScen)
    (hIb : ∀ b : Fin r, (Ib b).card = (blocks b).nStripB)
    (hJb : ∀ b : Fin r, (Jb b).card = (blocks b).nStackB)
    (hM : ∀ ω : Ω, Fintype.card (M ω) = (blocks (bscOf ω)).nOrig)
    (hN : ∀ ω : Ω, Fintype.card (N ω) = (blocks (bscOf ω)).nDest)
    (hInPos : ∀ ω (m : M ω), 0 < P.inVolume ω m)
    (hOutPos : ∀ ω (n : N ω), 0 < P.outVolume ω n)
    (hInCap : ∀ ω (m : M ω), ∀ i ∈ Ib (bscOf ω), ∃ k : KStrip i,
      P.inVolume ω m ≤ (1 - P.DStrip ω i) * P.S i k)
    (hOutCap : ∀ ω (n : N ω), ∀ j ∈ Jb (bscOf ω), ∃ k : KStack j,
      P.outVolume ω n ≤ (1 - P.DStack ω j) * P.R j k) :
    (P.lipActiveConstraintCount, P.lipBinaryVarCount, P.lipContVarCount, P.lipNonzeroCount) =
      mergedLIPDimensions (Fintype.card I) (Fintype.card J) nLevels (List.ofFn blocks) := by
  have hStrip := fun ω m ↦ P.eligStrip_eq_of_isBSCHomogenized hHom (hInPos ω m) (hInCap ω m)
  have hStack := fun ω n ↦ P.eligStack_eq_of_isBSCHomogenized hHom (hOutPos ω n) (hOutCap ω n)
  rw [mergedLIPDimensions_apply,
    P.lipActiveConstraintCount_eq_merged bscOf Ib Jb blocks hScen hIb hJb hM hN hStrip hStack,
    P.lipBinaryVarCount_eq_merged bscOf Ib Jb blocks hKS hKR hScen hIb hJb hM hN hStrip hStack,
    P.lipContVarCount_eq_merged bscOf Ib Jb blocks hScen hIb hJb hM hN hStrip hStack,
    P.lipNonzeroCount_eq_merged bscOf Ib Jb blocks hKS hKR hScen hIb hJb hM hN hStrip hStack]

end PartitionBridge

end CrossDockProblem

/-! ### 4. Benchmark testbed dimensions (`I1`–`I8` and largest scenario-cluster submodels) -/

/-- Basic Scenario Cluster `8 × 4S` (`5` scenarios, `4` strip/stack doors, `8` origins/dests). -/
def bsc8x4 : BSCBlockDims := ⟨5, 4, 4, 8, 8⟩
lemma bsc8x4_def : bsc8x4 = ⟨5, 4, 4, 8, 8⟩ := rfl

/-- Basic Scenario Cluster `10 × 5S` (`5` scenarios, `5` strip/stack doors, `10` origins/dests). -/
def bsc10x5 : BSCBlockDims := ⟨5, 5, 5, 10, 10⟩
lemma bsc10x5_def : bsc10x5 = ⟨5, 5, 5, 10, 10⟩ := rfl

/-- Basic Scenario Cluster `15 × 6S` (`5` scenarios, `6` strip/stack doors, `15` origins/dests). -/
def bsc15x6 : BSCBlockDims := ⟨5, 6, 6, 15, 15⟩
lemma bsc15x6_def : bsc15x6 = ⟨5, 6, 6, 15, 15⟩ := rfl

/-- Basic Scenario Cluster `20 × 10S` (`5` scenarios, `10` strip/stack doors, `20` nodes). -/
def bsc20x10 : BSCBlockDims := ⟨5, 10, 10, 20, 20⟩
lemma bsc20x10_def : bsc20x10 = ⟨5, 10, 10, 20, 20⟩ := rfl

/-- Exact `(#m, #n01, #nc, #nz)` dimensions for the single-BSC benchmark instances `I1`, `I2`,
`I4`, and `I6`. -/
theorem benchmarkLIPDimensions_singleBSC :
    mergedLIPDimensions 4 4 5 [bsc8x4] = (3410, 450, 8000, 20360) ∧
      mergedLIPDimensions 5 5 5 [bsc10x5] = (6262, 660, 18000, 43650) ∧
      mergedLIPDimensions 6 6 5 [bsc15x6] = (16124, 1120, 55125, 128670) ∧
      mergedLIPDimensions 10 10 5 [bsc20x10] = (44522, 2310, 242000, 533300) := by
  norm_num [mergedLIPDimensions_def, mergedLIPConstraintCount_def, mergedLIPBinaryVarCount_def,
    mergedLIPContVarCount_def, mergedLIPNonzeroCount_def, bsc8x4_def, bsc10x5_def, bsc15x6_def,
    bsc20x10_def]

/-- Exact `(#m, #n01, #nc, #nz)` dimensions for the merged multi-BSC benchmark instances `I3`,
`I5`, `I7`, and `I8`. -/
theorem benchmarkLIPDimensions_mergedBSC :
    mergedLIPDimensions 5 5 5 [bsc8x4, bsc10x5] = (9662, 1070, 26000, 63930) ∧
      mergedLIPDimensions 6 6 5 [bsc8x4, bsc10x5, bsc15x6] = (25774, 2140, 81125, 192500) ∧
      mergedLIPDimensions 10 10 5 [bsc8x4, bsc10x5, bsc15x6, bsc20x10] =
        (70282, 4390, 323125, 725680) ∧
      mergedLIPDimensions 10 10 5
        [⟨15, 4, 4, 8, 8⟩, ⟨15, 5, 5, 10, 10⟩, ⟨15, 6, 6, 15, 15⟩, ⟨15, 10, 10, 20, 20⟩] =
        (210802, 12970, 969375, 2176640) := by
  norm_num [mergedLIPDimensions_def, mergedLIPConstraintCount_def, mergedLIPBinaryVarCount_def,
    mergedLIPContVarCount_def, mergedLIPNonzeroCount_def, bsc8x4_def, bsc10x5_def, bsc15x6_def,
    bsc20x10_def]

/-- Exact largest scenario-cluster submodel dimensions `(#m_c, #n01_c, #nc_c, #z_c)` across
benchmark instances `I1`, `I2`/`I3`, `I4`, `I5`, `I6`, and `I8`. -/
theorem benchmarkClusterDimensions :
    mergedLIPDimensions 4 4 5 [⟨3, 4, 4, 8, 8⟩] = (2050, 286, 4800, 12248) ∧
      mergedLIPDimensions 5 5 5 [⟨2, 5, 5, 10, 10⟩] = (2512, 294, 7200, 17520) ∧
      mergedLIPDimensions 6 6 5 [⟨1, 6, 6, 15, 15⟩] = (3236, 272, 11025, 25830) ∧
      mergedLIPDimensions 6 6 5 [⟨5, 4, 4, 8, 8⟩] = (3414, 470, 8000, 20400) ∧
      mergedLIPDimensions 10 10 5 [⟨4, 10, 10, 20, 20⟩] = (35622, 1868, 193600, 426680) ∧
      mergedLIPDimensions 10 10 5 [⟨10, 10, 10, 20, 20⟩] = (89022, 4520, 484000, 1066400) := by
  norm_num [mergedLIPDimensions_def, mergedLIPConstraintCount_def, mergedLIPBinaryVarCount_def,
    mergedLIPContVarCount_def, mergedLIPNonzeroCount_def]

end MergedBSCDimensions

/-! ### 5. Concrete homogenized two-BSC witness -/

section HomogenizedWitness

/-- Inherited door subsets for `homogenizedTwoBSCProblem`: BSC `0` uses `{0}` (`1` door) and
BSC `1` uses `Finset.univ` (`2` doors). -/
def homogenizedTwoBSCDoors (b : Fin 2) : Finset (Fin 2) := if b = 0 then {0} else Finset.univ

lemma homogenizedTwoBSCDoors_def (b : Fin 2) :
    homogenizedTwoBSCDoors b = if b = 0 then {0} else Finset.univ := rfl

@[simp, grind =] lemma homogenizedTwoBSCDoors_apply (b : Fin 2) :
    homogenizedTwoBSCDoors b = if b = 0 then {0} else Finset.univ := rfl

/-- BSC block dimension descriptors for `homogenizedTwoBSCProblem`: block `0` has `(1, 1, 1, 2, 2)`
and block `1` has `(1, 2, 2, 2, 2)`. -/
def homogenizedTwoBSCBlocks (b : Fin 2) : BSCBlockDims :=
  if b = 0 then ⟨1, 1, 1, 2, 2⟩ else ⟨1, 2, 2, 2, 2⟩

lemma homogenizedTwoBSCBlocks_def (b : Fin 2) :
    homogenizedTwoBSCBlocks b = if b = 0 then ⟨1, 1, 1, 2, 2⟩ else ⟨1, 2, 2, 2, 2⟩ := rfl

@[simp, grind =] lemma homogenizedTwoBSCBlocks_apply (b : Fin 2) :
    homogenizedTwoBSCBlocks b = if b = 0 then ⟨1, 1, 1, 2, 2⟩ else ⟨1, 2, 2, 2, 2⟩ := rfl

/-- Concrete `2`-door, `2`-scenario homogenized `CrossDockProblem` merging a `1`-door BSC
(scenario `0`, with `DStrip 0 1 = 1` and `DStack 0 1 = 1`) and a `2`-door BSC (scenario `1`). -/
noncomputable def homogenizedTwoBSCProblem :
    CrossDockProblem (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  E i j := if i = j then 8 else 9
  S _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  R _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  IBar := 3
  JBar := 3
  FStrip _ k := if k = 0 then 1000 else if k = 1 then 10 else 20
  FStack _ k := if k = 0 then 1000 else if k = 1 then 12 else 24
  F0 := 10000
  w _ := 1 / 2
  H _ _ _ := 2
  DStrip ω i := if ω = 0 ∧ i = 1 then 1 else 0
  DStack ω j := if ω = 0 ∧ j = 1 then 1 else 0
  G _ _ i _ j :=
    match i, j with
    | some i', some j' => (if i' = j' then 8 else 9) * 2
    | _, _ => 10000

/-- Concrete non-outsourcing `CDDP-TS` decision for `homogenizedTwoBSCProblem`, installing level `2`
on doors `0` and level `1` on doors `1`, routing scenario `0` exclusively through doors `0` and
scenario `1` across doors `0` and `1`. -/
def homogenizedTwoBSCDecision :
    CDDPDecision (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  firstStage :=
    { α := fun i k ↦ if (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 1) then 1 else 0
      β := fun j k ↦ if (j = 0 ∧ k = 2) ∨ (j = 1 ∧ k = 1) then 1 else 0 }
  secondStage := fun ω ↦
    if ω = 0 then
      { α0 := 0, β0 := 0,
        x := fun _ i ↦ if i = some 0 then 1 else 0,
        y := fun _ j ↦ if j = some 0 then 1 else 0 }
    else
      { α0 := 0, β0 := 0,
        x := fun m i ↦ if i = some m then 1 else 0,
        y := fun n j ↦ if j = some n then 1 else 0 }

private lemma sum_filter_le_of_nonneg_univ {α : Type*} [Fintype α] (s : Finset α)
    {f : α → ℝ} {rhs : ℝ} (hNonneg : ∀ a, 0 ≤ f a) (hUniv : ∑ a : α, f a ≤ rhs) :
    ∑ a ∈ s, f a ≤ rhs :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ ↦ hNonneg a).trans hUniv

private lemma sum_elig_eq_one_of_zero_off {α : Type*} [Fintype α] (s : Finset α)
    {f : α → ℝ} (hOut : ∀ a ∉ s, f a = 0) (hUniv : ∑ a : α, f a = 1) : ∑ a ∈ s, f a = 1 := by
  rw [← hUniv]; exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ hOut a ha

private lemma isCDDPFeasible_homogenizedTwoBSCDecision
    (hEligI : ∀ ω m, homogenizedTwoBSCProblem.eligStrip ω m = homogenizedTwoBSCDoors ω)
    (hEligJ : ∀ ω n, homogenizedTwoBSCProblem.eligStack ω n = homogenizedTwoBSCDoors ω) :
    homogenizedTwoBSCProblem.IsCDDPFeasible homogenizedTwoBSCDecision := by
  have hFs : homogenizedTwoBSCProblem.IsFirstStageFeasible homogenizedTwoBSCDecision.firstStage :=
    ⟨fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_three, homogenizedTwoBSCDecision] <;>
        norm_num,
      by simp only [Fin.sum_univ_two, Fin.sum_univ_three, homogenizedTwoBSCProblem,
          homogenizedTwoBSCDecision]; norm_num,
      fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [homogenizedTwoBSCDecision],
      fun j ↦ by fin_cases j <;> simp only [Fin.sum_univ_three, homogenizedTwoBSCDecision] <;>
        norm_num,
      by simp only [Fin.sum_univ_two, Fin.sum_univ_three, homogenizedTwoBSCProblem,
          homogenizedTwoBSCDecision]; norm_num,
      fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [homogenizedTwoBSCDecision]⟩
  refine ⟨hFs, fun ω ↦ ?_⟩
  have hxZero : ∀ m i, i ∉ homogenizedTwoBSCProblem.eligStripAug ω m →
      (homogenizedTwoBSCDecision.secondStage ω).x m i = 0 := fun m i hi ↦ by
    rcases i with _ | i
    · exact absurd (homogenizedTwoBSCProblem.none_mem_eligStripAug ω m) hi
    · rw [CrossDockProblem.some_mem_eligStripAug_iff, hEligI ω m,
        homogenizedTwoBSCDoors_apply] at hi
      fin_cases ω <;> fin_cases m <;> fin_cases i <;>
        first
        | (exfalso; exact hi (by decide))
        | simp [homogenizedTwoBSCDecision]
  have hyZero : ∀ n j, j ∉ homogenizedTwoBSCProblem.eligStackAug ω n →
      (homogenizedTwoBSCDecision.secondStage ω).y n j = 0 := fun n j hj ↦ by
    rcases j with _ | j
    · exact absurd (homogenizedTwoBSCProblem.none_mem_eligStackAug ω n) hj
    · rw [CrossDockProblem.some_mem_eligStackAug_iff, hEligJ ω n,
        homogenizedTwoBSCDoors_apply] at hj
      fin_cases ω <;> fin_cases n <;> fin_cases j <;>
        first
        | (exfalso; exact hj (by decide))
        | simp [homogenizedTwoBSCDecision]
  refine ⟨fun i ↦ sum_filter_le_of_nonneg_univ _ ?_ ?_, fun m ↦ ⟨?_, ?_⟩,
    ⟨fun m i _ ↦ ?_, hxZero⟩, fun j ↦ sum_filter_le_of_nonneg_univ _ ?_ ?_,
    fun n ↦ ⟨?_, ?_⟩, ⟨fun n j _ ↦ ?_, hyZero⟩,
    ⟨by fin_cases ω <;> simp [homogenizedTwoBSCDecision],
      by fin_cases ω <;> simp [homogenizedTwoBSCDecision]⟩⟩
  · intro m; fin_cases ω <;> fin_cases m <;> fin_cases i <;>
      simp only [CrossDockProblem.inVolume_apply, Fin.sum_univ_two,
        homogenizedTwoBSCProblem, homogenizedTwoBSCDecision] <;> norm_num
  · fin_cases ω <;> fin_cases i <;> simp only [CrossDockProblem.inVolume_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, homogenizedTwoBSCProblem, homogenizedTwoBSCDecision] <;> norm_num
  · fin_cases ω <;> fin_cases m <;> simp [homogenizedTwoBSCDecision]
  · refine sum_elig_eq_one_of_zero_off _ (hxZero m) ?_
    rw [Fintype.sum_option]
    fin_cases ω <;> fin_cases m <;> simp only [Fin.sum_univ_two, homogenizedTwoBSCDecision] <;>
      norm_num
  · fin_cases ω <;> fin_cases m <;> rcases i with _ | i <;>
      (try fin_cases i) <;> simp [homogenizedTwoBSCDecision]
  · intro n; fin_cases ω <;> fin_cases n <;> fin_cases j <;>
      simp only [CrossDockProblem.outVolume_apply, Fin.sum_univ_two,
        homogenizedTwoBSCProblem, homogenizedTwoBSCDecision] <;> norm_num
  · fin_cases ω <;> fin_cases j <;> simp only [CrossDockProblem.outVolume_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, homogenizedTwoBSCProblem, homogenizedTwoBSCDecision] <;> norm_num
  · fin_cases ω <;> fin_cases n <;> simp [homogenizedTwoBSCDecision]
  · refine sum_elig_eq_one_of_zero_off _ (hyZero n) ?_
    rw [Fintype.sum_option]
    fin_cases ω <;> fin_cases n <;> simp only [Fin.sum_univ_two, homogenizedTwoBSCDecision] <;>
      norm_num
  · fin_cases ω <;> fin_cases n <;> rcases j with _ | j <;>
      (try fin_cases j) <;> simp [homogenizedTwoBSCDecision]

/-- Verification of `homogenizedTwoBSCProblem` and `homogenizedTwoBSCDecision`: establishes
`IsBSCHomogenized`, `HasOrderedPositiveLevels`, `HasScenarioWeights`, `HasNonnegInstallCosts`,
non-outsourcing `CDDP-TS` feasibility, heterogeneous eligible door sets `eligStrip 0 0 = {0}` and
`eligStrip 1 0 = Finset.univ`, strict active-row reduction `lipActiveConstraintCount <
lipConstraintCount`, and exact agreement of `(lipActiveConstraintCount, lipBinaryVarCount,
lipContVarCount, lipNonzeroCount)` with `mergedLIPDimensions` (`(68, 36, 52, 234)`). -/
theorem homogenizedTwoBSC_witness :
    homogenizedTwoBSCProblem.IsBSCHomogenized id
        homogenizedTwoBSCDoors homogenizedTwoBSCDoors ∧
      homogenizedTwoBSCProblem.HasOrderedPositiveLevels ∧
      homogenizedTwoBSCProblem.HasScenarioWeights ∧
      homogenizedTwoBSCProblem.HasNonnegInstallCosts ∧
      homogenizedTwoBSCProblem.IsCDDPFeasible homogenizedTwoBSCDecision ∧
      ¬ IsOutsourcingDecision homogenizedTwoBSCDecision ∧
      homogenizedTwoBSCProblem.eligStrip (0 : Fin 2) (0 : Fin 2) = {(0 : Fin 2)} ∧
      homogenizedTwoBSCProblem.eligStrip (1 : Fin 2) (0 : Fin 2) = Finset.univ ∧
      homogenizedTwoBSCProblem.lipActiveConstraintCount <
        homogenizedTwoBSCProblem.lipConstraintCount ∧
      (homogenizedTwoBSCProblem.lipActiveConstraintCount,
        homogenizedTwoBSCProblem.lipBinaryVarCount,
        homogenizedTwoBSCProblem.lipContVarCount,
        homogenizedTwoBSCProblem.lipNonzeroCount) =
        mergedLIPDimensions 2 2 3 (List.ofFn homogenizedTwoBSCBlocks) ∧
      mergedLIPDimensions 2 2 3 (List.ofFn homogenizedTwoBSCBlocks) = (68, 36, 52, 234) := by
  have hHom : homogenizedTwoBSCProblem.IsBSCHomogenized id
      homogenizedTwoBSCDoors homogenizedTwoBSCDoors := by
    refine ⟨fun ω i hi ↦ ?_, fun ω j hj ↦ ?_⟩
    · fin_cases ω <;> fin_cases i <;> simp_all [homogenizedTwoBSCProblem]
    · fin_cases ω <;> fin_cases j <;> simp_all [homogenizedTwoBSCProblem]
  have hOrd : homogenizedTwoBSCProblem.HasOrderedPositiveLevels := by
    refine ⟨fun _ k k' hk hlt ↦ ?_, fun _ k k' hk hlt ↦ ?_⟩ <;>
      fin_cases k <;> fin_cases k' <;> simp_all [homogenizedTwoBSCProblem] <;> norm_num
  have hWt : homogenizedTwoBSCProblem.HasScenarioWeights :=
    ⟨fun ω ↦ by fin_cases ω <;> norm_num [homogenizedTwoBSCProblem],
      by simp only [Fin.sum_univ_two, homogenizedTwoBSCProblem]; norm_num⟩
  have hCost : homogenizedTwoBSCProblem.HasNonnegInstallCosts := by
    refine ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩ <;>
      [fin_cases i; fin_cases j] <;> fin_cases k <;> norm_num [homogenizedTwoBSCProblem]
  have hInPos : ∀ ω m : Fin 2, 0 < homogenizedTwoBSCProblem.inVolume ω m := fun _ _ ↦ by
    simp only [CrossDockProblem.inVolume_apply, Fin.sum_univ_two, homogenizedTwoBSCProblem]
    norm_num
  have hOutPos : ∀ ω n : Fin 2, 0 < homogenizedTwoBSCProblem.outVolume ω n := fun _ _ ↦ by
    simp only [CrossDockProblem.outVolume_apply, Fin.sum_univ_two, homogenizedTwoBSCProblem]
    norm_num
  have hInCap : ∀ ω m : Fin 2, ∀ i ∈ homogenizedTwoBSCDoors ω, ∃ k : Fin 3,
      homogenizedTwoBSCProblem.inVolume ω m ≤
        (1 - homogenizedTwoBSCProblem.DStrip ω i) * homogenizedTwoBSCProblem.S i k := fun ω _ i hi ↦
    ⟨1, by fin_cases ω <;> fin_cases i <;>
      simp_all [CrossDockProblem.inVolume_apply, homogenizedTwoBSCProblem] <;> norm_num⟩
  have hOutCap : ∀ ω n : Fin 2, ∀ j ∈ homogenizedTwoBSCDoors ω, ∃ k : Fin 3,
      homogenizedTwoBSCProblem.outVolume ω n ≤
        (1 - homogenizedTwoBSCProblem.DStack ω j) * homogenizedTwoBSCProblem.R j k := fun ω _ j hj ↦
    ⟨1, by fin_cases ω <;> fin_cases j <;>
      simp_all [CrossDockProblem.outVolume_apply, homogenizedTwoBSCProblem] <;> norm_num⟩
  have hEligI : ∀ ω m, homogenizedTwoBSCProblem.eligStrip ω m = homogenizedTwoBSCDoors ω :=
    fun ω m ↦ homogenizedTwoBSCProblem.eligStrip_eq_of_isBSCHomogenized hHom
      (hInPos ω m) (hInCap ω m)
  have hEligJ : ∀ ω n, homogenizedTwoBSCProblem.eligStack ω n = homogenizedTwoBSCDoors ω :=
    fun ω n ↦ homogenizedTwoBSCProblem.eligStack_eq_of_isBSCHomogenized hHom
      (hOutPos ω n) (hOutCap ω n)
  have hNonOut : ¬ IsOutsourcingDecision homogenizedTwoBSCDecision := by
    rw [isOutsourcingDecision_iff]; rintro ⟨ω, hω⟩
    fin_cases ω <;> simp [isScenarioOutsourcing_iff, homogenizedTwoBSCDecision] at hω
  have hDims :
      (homogenizedTwoBSCProblem.lipActiveConstraintCount,
        homogenizedTwoBSCProblem.lipBinaryVarCount,
        homogenizedTwoBSCProblem.lipContVarCount,
        homogenizedTwoBSCProblem.lipNonzeroCount) =
        mergedLIPDimensions 2 2 3 (List.ofFn homogenizedTwoBSCBlocks) := by
    simpa [Fintype.card_fin] using
      homogenizedTwoBSCProblem.lipDimensions_eq_merged_of_isBSCHomogenized (nLevels := 3) id
        homogenizedTwoBSCDoors homogenizedTwoBSCDoors homogenizedTwoBSCBlocks hHom
        (fun _ ↦ Fintype.card_fin 3) (fun _ ↦ Fintype.card_fin 3)
        (fun b ↦ by fin_cases b <;> decide)
        (fun b ↦ by fin_cases b <;> simp)
        (fun b ↦ by fin_cases b <;> simp)
        (fun ω ↦ by fin_cases ω <;> simp)
        (fun ω ↦ by fin_cases ω <;> simp)
        hInPos hOutPos hInCap hOutCap
  have hMergedEval :
      mergedLIPDimensions 2 2 3 (List.ofFn homogenizedTwoBSCBlocks) = (68, 36, 52, 234) := by
    norm_num [List.ofFn_succ, List.ofFn_zero, homogenizedTwoBSCBlocks_def,
      mergedLIPDimensions_def, mergedLIPConstraintCount_def, mergedLIPBinaryVarCount_def,
      mergedLIPContVarCount_def, mergedLIPNonzeroCount_def]
  have hActLt : homogenizedTwoBSCProblem.lipActiveConstraintCount <
      homogenizedTwoBSCProblem.lipConstraintCount := by
    have hAct68 : homogenizedTwoBSCProblem.lipActiveConstraintCount = 68 :=
      (Prod.mk.inj (hDims.trans hMergedEval)).1
    have hFull70 : homogenizedTwoBSCProblem.lipConstraintCount = 70 := by
      simp [CrossDockProblem.card_eligStripAug, CrossDockProblem.card_eligStackAug,
        hEligI, hEligJ, Fin.sum_univ_two]
    omega
  exact ⟨hHom, hOrd, hWt, hCost, isCDDPFeasible_homogenizedTwoBSCDecision hEligI hEligJ,
    hNonOut, hEligI 0 0, hEligI 1 0, hActLt, hDims, hMergedEval⟩

/-- Variant of `homogenizedTwoBSCProblem` setting $D_i^\omega = 1$ on $\omega \in \Omega \setminus
\Omega_b$ (`ω = 1, i = 1`) as printed in Section 6.1 (`CDDP-TS.tex`, line 768). -/
noncomputable def complementTwoBSCProblem :
    CrossDockProblem (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  E i j := if i = j then 8 else 9
  S _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  R _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  IBar := 3
  JBar := 3
  FStrip _ k := if k = 0 then 1000 else if k = 1 then 10 else 20
  FStack _ k := if k = 0 then 1200 else if k = 1 then 12 else 24
  F0 := 10000
  w _ := 1 / 2
  H _ _ _ := 2
  DStrip ω i := if ω = 1 ∧ i = 1 then 1 else 0
  DStack ω j := if ω = 1 ∧ j = 1 then 1 else 0
  G _ _ i _ j :=
    match i, j with
    | some i', some j' => (if i' = j' then 8 else 9) * 2
    | _, _ => 10000

/-- Counterexample for the printed complement scenario index $\omega \in \Omega \setminus \Omega_b$
in Section 6.1 (`CDDP-TS.tex`, line 768): `complementTwoBSCProblem` merges `1`-door BSC `0`
(`homogenizedTwoBSCDoors 0 = {0}`) and `2`-door BSC `1` (`homogenizedTwoBSCDoors 1 = Finset.univ`)
and satisfies all standing assumptions plus the printed condition
`∀ b ω, ω ≠ b → ∀ i ∉ homogenizedTwoBSCDoors b, DStrip ω i = 1`, yet door `1` becomes disrupted
inside the `2`-door BSC `ω = 1` (`1 ∉ eligStrip 1 0`) while remaining eligible in the `1`-door BSC
`ω = 0` (`1 ∈ eligStrip 0 0`), and swapping `4`- and `5`-door blocks on `I3` yields
`#nc = 24020 ≠ 26000`. -/
theorem erratum_bscHomogenization_complement_disables_doors :
    complementTwoBSCProblem.HasOrderedPositiveLevels ∧
      complementTwoBSCProblem.HasScenarioWeights ∧
      complementTwoBSCProblem.HasNonnegInstallCosts ∧
      (∀ (b ω : Fin 2), ω ≠ b → ∀ i ∉ homogenizedTwoBSCDoors b,
        complementTwoBSCProblem.DStrip ω i = 1) ∧
      (∀ (b ω : Fin 2), ω ≠ b → ∀ j ∉ homogenizedTwoBSCDoors b,
        complementTwoBSCProblem.DStack ω j = 1) ∧
      (1 : Fin 2) ∉ complementTwoBSCProblem.eligStrip 1 0 ∧
      (1 : Fin 2) ∈ complementTwoBSCProblem.eligStrip 0 0 ∧
      mergedLIPContVarCount [⟨5, 5, 5, 8, 8⟩, ⟨5, 4, 4, 10, 10⟩] = 24020 ∧
      mergedLIPContVarCount [bsc8x4, bsc10x5] = 26000 := by
  have hOrd : complementTwoBSCProblem.HasOrderedPositiveLevels := by
    refine ⟨fun _ k k' hk hlt ↦ ?_, fun _ k k' hk hlt ↦ ?_⟩ <;>
      fin_cases k <;> fin_cases k' <;> simp_all [complementTwoBSCProblem] <;> norm_num
  have hWt : complementTwoBSCProblem.HasScenarioWeights :=
    ⟨fun ω ↦ by fin_cases ω <;> norm_num [complementTwoBSCProblem],
      by simp only [Fin.sum_univ_two, complementTwoBSCProblem]; norm_num⟩
  have hCost : complementTwoBSCProblem.HasNonnegInstallCosts := by
    refine ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩ <;>
      [fin_cases i; fin_cases j] <;> fin_cases k <;> norm_num [complementTwoBSCProblem]
  refine ⟨hOrd, hWt, hCost, fun b ω hne i hi ↦ ?_, fun b ω hne j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases b <;> fin_cases ω <;> fin_cases i <;> simp_all [complementTwoBSCProblem]
  · fin_cases b <;> fin_cases ω <;> fin_cases j <;> simp_all [complementTwoBSCProblem]
  · refine complementTwoBSCProblem.notMem_eligStrip_of_dStrip_eq_one
      (by simp [complementTwoBSCProblem]) ?_
    simp only [CrossDockProblem.inVolume_apply, Fin.sum_univ_two, complementTwoBSCProblem]
    norm_num
  · refine complementTwoBSCProblem.mem_eligStrip_iff.mpr ⟨1, ?_⟩
    simp only [CrossDockProblem.inVolume_apply, Fin.sum_univ_two, complementTwoBSCProblem]
    norm_num
  · norm_num [mergedLIPContVarCount_def]
  · norm_num [mergedLIPContVarCount_def, bsc8x4_def, bsc10x5_def]

/-- Exact verification of the two Table 2 row `I7` arithmetic discrepancies (`CDDP-TS.tex`,
line 853): full `#nz` equals `725680` (`725480` omits the `200` first-stage clique/cover
nonzeros, while `200 + 3 * 725480 = 2176640` matches row `I8`), and largest-cluster
`#m_c` on `4` scenarios of `20 × 10S` equals `35622` (`≠ 35662`, matching row `I6`). -/
theorem erratum_table2_row_I7_dimensions :
    mergedLIPNonzeroCount 10 10 5 [bsc8x4, bsc10x5, bsc15x6, bsc20x10] = 725680 ∧
      mergedLIPNonzeroCount 10 10 5 [bsc8x4, bsc10x5, bsc15x6, bsc20x10] ≠ 725480 ∧
      mergedLIPNonzeroCount 10 10 5 [bsc8x4, bsc10x5, bsc15x6, bsc20x10] -
        2 * (10 * 5 + 10 * 5) = 725480 ∧
      2 * (10 * 5 + 10 * 5) + 3 * 725480 =
        mergedLIPNonzeroCount 10 10 5
          [⟨15, 4, 4, 8, 8⟩, ⟨15, 5, 5, 10, 10⟩, ⟨15, 6, 6, 15, 15⟩, ⟨15, 10, 10, 20, 20⟩] ∧
      mergedLIPConstraintCount 10 10 [⟨4, 10, 10, 20, 20⟩] = 35622 ∧
      mergedLIPConstraintCount 10 10 [⟨4, 10, 10, 20, 20⟩] ≠ 35662 := by
  norm_num [mergedLIPNonzeroCount_def, mergedLIPConstraintCount_def, bsc8x4_def, bsc10x5_def,
    bsc15x6_def, bsc20x10_def]

end HomogenizedWitness

end Papers.arxiv_2403_03686
