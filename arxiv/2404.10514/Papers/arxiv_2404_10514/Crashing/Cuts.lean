module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10514.Crashing.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.NNReal.Basic

/-!
# Critical-Graph Cuts and Optimal 1-Crashing Characterization

This module formalizes Proposition 1 (`\label{prop:cut}`, `main.tex:309-320`) and the minimum
$s$-$t$ cut characterization of optimal 1-crashing plans (`main.tex:302-305`) from Luo, Jin, and
Ye, *Simple $k$-crashing Plan with a Good Approximation Ratio* (`arXiv:2404.10514`).

## Main results

- `AOENetwork.exists_cut_subset_support_of_isCrashing`: Proposition 1: every
  $k$-crashing plan (`k ≥ 1`) of `N` contains an $s$-$t$ cut of the critical graph `N^*`.
- `AOENetwork.isCrashingPlan_one_indicatorPlan_of_cut`: every crashable cut of `N^*` yields a
  1-crashing plan.
- `AOENetwork.isExactCrashingPlan_one_indicatorPlan_of_minimal_cut`: every inclusion-minimal
  crashable cut of `N^*` yields an exact 1-crashing plan.
- `Project.isOptimalOneCrashingPlan_of_pos_cost`: under strictly positive edge slopes, every
  optimal 1-crashing plan is automatically exact.
- `Project.isOptimalOneCrashingPlan_of_isMinCut` and
  `ConvexProject.isOptimalOneCrashingPlan_of_isMinCut`: minimum crashable cuts of `N^*` yield
  optimal exact 1-crashing plans.
-/

public section

namespace Papers.arxiv_2404_10514

open scoped NNReal

universe u v

namespace AOENetwork

variable {V : Type u} {E : Type v}

/-- Proposition 1 (`\label{prop:cut}`, `main.tex:309-320`): any $k$-crashing plan (`k ≥ 1`) of `N`
contains a cut of the critical graph `N^*`. -/
theorem exists_cut_subset_support_of_isCrashing [Finite E] (N : AOENetwork V E)
    {k : ℕ} (hk : 1 ≤ k) {X : E → ℕ} (hX : N.IsCrashingPlan k X) :
    ∃ C, N.IsCut N.criticalGraph C ∧ C ⊆ planSupport X := by
  apply N.exists_cut_subset_of_hits_all_paths N.criticalGraph (planSupport X)
  intro p hp
  by_contra hno
  push Not at hno
  have hsame : N.pathLen (N.applyPlan X).normLen p = N.pathLen N.normLen p := by
    rw [N.pathLen_eq_sum_edgeList, N.pathLen_eq_sum_edgeList]
    congr 1
    apply List.map_congr_left
    intro e he
    have hmem : ¬ 0 < X e := by
      have h1 := hno e he
      rwa [mem_planSupport_iff] at h1
    have he0 : X e = 0 := Nat.eq_zero_of_not_pos hmem
    rw [N.applyPlan_normLen_of_valid hX.isValid e, he0, Nat.sub_zero]
  rw [criticalGraph_eq_critEdges] at hp
  have hcrit : N.pathLen N.normLen p = N.duration := by
    rw [duration_eq_subDuration]
    exact N.pathLen_eq_subDuration_of_usesOnly_critEdges Set.univ N.normLen p hp
  have hle : N.pathLen (N.applyPlan X).normLen p ≤ (N.applyPlan X).duration := by
    rw [applyPlan_duration_eq]
    exact N.pathLen_le_subDuration Set.univ (N.applyPlan X).normLen p (N.usesOnly_univ p)
  have hcr := hX.duration_le
  omega

/-- Any cut `C` of `N^*` contained in the support of `N.fullPlan` (all edges crashable) yields a
1-crashing plan `indicatorPlan C`. -/
theorem isCrashingPlan_one_indicatorPlan_of_cut [Finite V] [Finite E] (N : AOENetwork V E)
    {C : Set E} (hC : N.IsCut N.criticalGraph C) (hCav : C ⊆ planSupport N.fullPlan) :
    N.IsCrashingPlan 1 (indicatorPlan C) := by
  have hval : N.IsValidPlan (indicatorPlan C) :=
    (N.isValidPlan_iff _).mpr fun e ↦ by
      rw [← N.fullPlan_apply]
      exact indicatorPlan_le_of_subset_support hCav e
  refine ⟨hval, ?_⟩
  rw [isCut_iff] at hC
  obtain ⟨U, hU, rfl⟩ := hC
  have hdur_pos : 1 ≤ N.duration := by
    obtain ⟨p, hp⟩ :=
      (N.hasSTPath_iff _).mp (N.hasSTPath_critEdges Set.univ N.normLen N.hasSTPath_univ)
    rw [← criticalGraph_eq_critEdges] at hp
    obtain ⟨e, he, heC⟩ :=
      N.exists_mem_cutEdges_of_path N.criticalGraph U p hp hU.source_mem hU.sink_notMem
    have hpos : 0 < N.normLen e := by
      have h1 : 0 < N.fullPlan e := (mem_planSupport_iff _ _).mp (hCav heC)
      rw [fullPlan_apply] at h1
      omega
    have hlen : N.pathLen N.normLen p = N.duration := by
      rw [duration_eq_subDuration]
      rw [criticalGraph_eq_critEdges] at hp
      exact N.pathLen_eq_subDuration_of_usesOnly_critEdges Set.univ N.normLen p hp
    rw [← hlen, N.pathLen_eq_sum_edgeList]
    have hmem : N.normLen e ∈ (N.edgeList p).map N.normLen := List.mem_map_of_mem he
    exact (Nat.succ_le_of_lt hpos).trans (List.le_sum_of_mem hmem)
  have hsub : (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).duration ≤
      N.duration - 1 := by
    rw [applyPlan_duration_eq]
    apply N.subDuration_le_of_forall Set.univ _ N.hasSTPath_univ
    intro p _
    by_cases hp : N.UsesOnly N.criticalGraph p
    · obtain ⟨e₀, he₀, he₀C⟩ :=
        N.exists_mem_cutEdges_of_path N.criticalGraph U p hp hU.source_mem hU.sink_notMem
      have hlen_p : N.pathLen N.normLen p = N.duration := by
        rw [duration_eq_subDuration]
        rw [criticalGraph_eq_critEdges] at hp
        exact N.pathLen_eq_subDuration_of_usesOnly_critEdges Set.univ N.normLen p hp
      have hdec_le : ∀ e ∈ N.edgeList p,
          indicatorPlan (N.cutEdges N.criticalGraph U) e ≤ N.normLen e := by
        intro e _
        have hv := hval.le e
        have hm := N.minLen_le_normLen e
        omega
      have hsub_p :
          N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p =
          N.pathLen N.normLen p - N.pathLen (indicatorPlan (N.cutEdges N.criticalGraph U)) p := by
        have heq :
            N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p =
            N.pathLen (fun e ↦ N.normLen e - indicatorPlan (N.cutEdges N.criticalGraph U) e) p := by
          rw [N.pathLen_eq_sum_edgeList, N.pathLen_eq_sum_edgeList]
          congr 1
          apply List.map_congr_left
          intro e _
          exact N.applyPlan_normLen_of_valid hval e
        rw [heq, N.pathLen_sub N.normLen _ p hdec_le]
      have hone : 1 ≤ N.pathLen (indicatorPlan (N.cutEdges N.criticalGraph U)) p := by
        rw [N.pathLen_eq_sum_edgeList]
        have hmem : 1 ∈ (N.edgeList p).map (indicatorPlan (N.cutEdges N.criticalGraph U)) := by
          rw [← indicatorPlan_apply_of_mem he₀C]
          exact List.mem_map_of_mem he₀
        exact List.le_sum_of_mem hmem
      omega
    · have hlt : N.pathLen N.normLen p < N.duration := by
        have hle : N.pathLen N.normLen p ≤ N.duration := by
          rw [duration_eq_subDuration]
          exact N.pathLen_le_subDuration Set.univ N.normLen p (N.usesOnly_univ p)
        by_contra hge
        have heq : N.pathLen N.normLen p = N.subDuration Set.univ N.normLen := by
          rw [← duration_eq_subDuration]; omega
        apply hp
        rw [usesOnly_iff]
        intro e he
        rw [criticalGraph_eq_critEdges, mem_critEdges_iff]
        exact ⟨trivial, p, N.usesOnly_univ p, heq, he⟩
      have hle : N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p ≤
          N.pathLen N.normLen p := by
        apply N.pathLen_mono
        intro e
        rw [N.applyPlan_normLen_of_valid hval e]
        exact Nat.sub_le _ _
      omega
  omega

/-- An inclusion-minimal cut `C` of `N^*` contained in `planSupport N.fullPlan` reduces the
duration of `N` by *exactly* 1 day (`IsExactCrashingPlan N 1 (indicatorPlan C)`). -/
theorem isExactCrashingPlan_one_indicatorPlan_of_minimal_cut [Finite V] [Finite E]
    (N : AOENetwork V E) {C : Set E} (hC : N.IsCut N.criticalGraph C)
    (hCav : C ⊆ planSupport N.fullPlan)
    (hmin : ∀ C', N.IsCut N.criticalGraph C' → C' ⊂ C → False) :
    N.IsExactCrashingPlan 1 (indicatorPlan C) := by
  have hcr := N.isCrashingPlan_one_indicatorPlan_of_cut hC hCav
  refine ⟨hcr.isValid, ?_⟩
  by_contra hne
  have hlt : (N.applyPlan (indicatorPlan C)).duration + 2 ≤ N.duration := by
    have := hcr.duration_le
    omega
  rw [isCut_iff] at hC
  obtain ⟨U, hU, rfl⟩ := hC
  obtain ⟨p₀, hp₀⟩ :=
    (N.hasSTPath_iff _).mp (N.hasSTPath_critEdges Set.univ N.normLen N.hasSTPath_univ)
  rw [← criticalGraph_eq_critEdges] at hp₀
  obtain ⟨e₀, _, he₀C⟩ :=
    N.exists_mem_cutEdges_of_path N.criticalGraph U p₀ hp₀ hU.source_mem hU.sink_notMem
  have hhit : ∀ p : N.STPath, N.UsesOnly N.criticalGraph p →
      ∃ e ∈ N.edgeList p, e ∈ N.cutEdges N.criticalGraph U \ {e₀} := by
    intro p hp
    have hlen_p : N.pathLen N.normLen p = N.duration := by
      rw [duration_eq_subDuration]
      rw [criticalGraph_eq_critEdges] at hp
      exact N.pathLen_eq_subDuration_of_usesOnly_critEdges Set.univ N.normLen p hp
    have hle_p :
        N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p ≤
        (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).duration := by
      rw [applyPlan_duration_eq]
      exact N.pathLen_le_subDuration Set.univ _ p (N.usesOnly_univ p)
    have hdec_le : ∀ e ∈ N.edgeList p,
        indicatorPlan (N.cutEdges N.criticalGraph U) e ≤ N.normLen e := by
      intro e _
      have hv := hcr.isValid.le e
      have hm := N.minLen_le_normLen e
      omega
    have hsub_p :
        N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p =
        N.pathLen N.normLen p - N.pathLen (indicatorPlan (N.cutEdges N.criticalGraph U)) p := by
      have heq :
          N.pathLen (N.applyPlan (indicatorPlan (N.cutEdges N.criticalGraph U))).normLen p =
          N.pathLen (fun e ↦ N.normLen e - indicatorPlan (N.cutEdges N.criticalGraph U) e) p := by
        rw [N.pathLen_eq_sum_edgeList, N.pathLen_eq_sum_edgeList]
        congr 1
        apply List.map_congr_left
        intro e _
        exact N.applyPlan_normLen_of_valid hcr.isValid e
      rw [heq, N.pathLen_sub N.normLen _ p hdec_le]
    have htwo : 2 ≤ N.pathLen (indicatorPlan (N.cutEdges N.criticalGraph U)) p := by omega
    by_contra hno
    push Not at hno
    have hle1 : N.pathLen (indicatorPlan (N.cutEdges N.criticalGraph U)) p ≤ 1 := by
      classical
      rw [N.pathLen_eq_sum_edgeList, ← List.sum_toFinset _ (N.edgeList_nodup p)]
      have hsub_sing : ((N.edgeList p).toFinset.filter
          (fun e ↦ e ∈ N.cutEdges N.criticalGraph U)) ⊆ {e₀} := by
        intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        rw [Finset.mem_singleton]
        by_contra hne'
        exact hno e he.1 ⟨he.2, hne'⟩
      have hsum_eq : ∑ e ∈ (N.edgeList p).toFinset,
          indicatorPlan (N.cutEdges N.criticalGraph U) e =
          ((N.edgeList p).toFinset.filter
            (fun e ↦ e ∈ N.cutEdges N.criticalGraph U)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases heC : e ∈ N.cutEdges N.criticalGraph U <;> simp [heC]
      rw [hsum_eq]
      exact (Finset.card_le_card hsub_sing).trans (by simp)
    omega
  obtain ⟨C', hC', hC'sub⟩ := N.exists_cut_subset_of_hits_all_paths N.criticalGraph
    (N.cutEdges N.criticalGraph U \ {e₀}) hhit
  exact hmin C' hC' (Set.ssubset_iff_subset_ne.mpr
    ⟨hC'sub.trans Set.sdiff_subset, fun heq ↦ (hC'sub (heq ▸ he₀C)).2 rfl⟩)

end AOENetwork

namespace Project

variable {V : Type u} {E : Type v}

/-- Under strictly positive edge costs, every optimal 1-crashing plan automatically reduces duration
by *exactly* 1 day. -/
theorem isOptimalOneCrashingPlan_of_pos_cost [Finite V] [Fintype E] (N : Project V E)
    (hpos : ∀ e, 0 < N.cost e) {A : E → ℕ} (hA : N.IsOptimalCrashingPlan 1 A) :
    N.IsOptimalOneCrashingPlan A := by
  refine ⟨⟨hA.isCrashing.isValid, ?_⟩, hA.le_cost⟩
  by_contra hne
  have hge2 : (N.toAOENetwork.applyPlan A).duration + 2 ≤ N.duration := by
    have hcr := hA.isCrashing.duration_le
    omega
  obtain ⟨C, hC, hCsupp⟩ :=
    N.exists_cut_subset_support_of_isCrashing (le_rfl : 1 ≤ 1) hA.isCrashing
  rw [AOENetwork.isCut_iff] at hC
  obtain ⟨U, hU, rfl⟩ := hC
  obtain ⟨p₀, hp₀⟩ :=
    (N.hasSTPath_iff _).mp (N.hasSTPath_critEdges Set.univ N.normLen N.hasSTPath_univ)
  rw [← AOENetwork.criticalGraph_eq_critEdges] at hp₀
  obtain ⟨e₀, _, he₀C⟩ :=
    N.exists_mem_cutEdges_of_path N.criticalGraph U p₀ hp₀ hU.source_mem hU.sink_notMem
  have he₀pos : 0 < A e₀ := (AOENetwork.mem_planSupport_iff _ _).mp (hCsupp he₀C)
  let A' : E → ℕ := fun e ↦ by classical exact if e = e₀ then A e - 1 else A e
  have hA'val : N.IsValidPlan A' := by
    classical
    rw [AOENetwork.isValidPlan_iff]
    intro e
    have hv := hA.isCrashing.isValid.le e
    by_cases he : e = e₀
    · subst he
      simp only [A', ↓reduceIte]
      omega
    · simp only [A', he, ↓reduceIte]
      exact hv
  have hA'cr : N.IsCrashingPlan 1 A' := by
    refine ⟨hA'val, ?_⟩
    have hle : (N.toAOENetwork.applyPlan A').duration ≤
        (N.toAOENetwork.applyPlan A).duration + 1 := by
      rw [AOENetwork.applyPlan_duration_eq]
      apply N.subDuration_le_of_forall Set.univ _ N.hasSTPath_univ
      intro p _
      classical
      have hdiff : N.pathLen (N.toAOENetwork.applyPlan A').normLen p ≤
          N.pathLen (N.toAOENetwork.applyPlan A).normLen p + 1 := by
        have hnd := N.edgeList_nodup p
        rw [N.pathLen_eq_sum_edgeList, N.pathLen_eq_sum_edgeList]
        rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd]
        have hpoint : ∀ e ∈ (N.edgeList p).toFinset,
            (N.toAOENetwork.applyPlan A').normLen e ≤
              (N.toAOENetwork.applyPlan A).normLen e + if e = e₀ then 1 else 0 := by
          intro e _
          rw [N.toAOENetwork.applyPlan_normLen_of_valid hA'val e,
            N.toAOENetwork.applyPlan_normLen_of_valid hA.isCrashing.isValid e]
          by_cases he : e = e₀
          · subst he; simp only [A', ↓reduceIte]; omega
          · simp only [A', he, ↓reduceIte]; omega
        calc
          ∑ e ∈ (N.edgeList p).toFinset, (N.toAOENetwork.applyPlan A').normLen e
            ≤ ∑ e ∈ (N.edgeList p).toFinset,
                ((N.toAOENetwork.applyPlan A).normLen e + if e = e₀ then 1 else 0) :=
              Finset.sum_le_sum hpoint
          _ = (∑ e ∈ (N.edgeList p).toFinset, (N.toAOENetwork.applyPlan A).normLen e) +
                ∑ e ∈ (N.edgeList p).toFinset, (if e = e₀ then 1 else 0) :=
              Finset.sum_add_distrib
          _ ≤ (∑ e ∈ (N.edgeList p).toFinset, (N.toAOENetwork.applyPlan A).normLen e) + 1 := by
              gcongr
              by_cases hm : e₀ ∈ (N.edgeList p).toFinset <;> simp [hm]
      have hpA : N.pathLen (N.toAOENetwork.applyPlan A).normLen p ≤
          (N.toAOENetwork.applyPlan A).duration := by
        rw [AOENetwork.applyPlan_duration_eq]
        exact N.pathLen_le_subDuration Set.univ (N.toAOENetwork.applyPlan A).normLen p
          (N.usesOnly_univ p)
      omega
    omega
  have hlt_cost : N.planCost A' < N.planCost A := by
    classical
    rw [planCost_eq_sum, planCost_eq_sum]
    apply Finset.sum_lt_sum
    · intro e _
      by_cases he : e = e₀
      · simp only [A', he, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le
      · simp only [A', he, ↓reduceIte, le_rfl]
    · refine ⟨e₀, Finset.mem_univ e₀, ?_⟩
      simp only [A', ↓reduceIte]
      have hsub : (A e₀ - 1 : ℕ) < A e₀ := by omega
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hsub) (hpos e₀)
  exact (hA.le_cost A' hA'cr).not_gt hlt_cost

/-- Characterization of optimum 1-crashing via minimum $s$-$t$ cuts of `N^*` (`main.tex:302-305`):
any inclusion-minimal minimum-cost crashable cut of `N^*` is an optimal exact 1-crashing plan. -/
theorem isOptimalOneCrashingPlan_of_isMinCut [Finite V] [Fintype E] (N : Project V E)
    {C : Set E} (hC : N.IsMinCut N.criticalGraph (AOENetwork.planSupport N.fullPlan) N.cost C) :
    N.IsOptimalOneCrashingPlan (AOENetwork.indicatorPlan C) := by
  refine ⟨N.isExactCrashingPlan_one_indicatorPlan_of_minimal_cut
    hC.isMinCost.isCut hC.isMinCost.subset hC.minimal, ?_⟩
  intro Y hY
  obtain ⟨C', hC', hC'supp⟩ :=
    N.exists_cut_subset_support_of_isCrashing (le_rfl : 1 ≤ 1) hY
  have hC'av : C' ⊆ AOENetwork.planSupport N.fullPlan := by
    intro e he
    rw [AOENetwork.mem_planSupport_iff, AOENetwork.fullPlan_apply]
    exact lt_of_lt_of_le ((AOENetwork.mem_planSupport_iff _ _).mp (hC'supp he)) (hY.isValid.le e)
  calc
    N.planCost (AOENetwork.indicatorPlan C)
      = AOENetwork.edgeSetCost N.cost C := N.planCost_indicatorPlan C
    _ ≤ AOENetwork.edgeSetCost N.cost C' := hC.isMinCost.le_cost C' hC' hC'av
    _ = N.planCost (AOENetwork.indicatorPlan C') := (N.planCost_indicatorPlan C').symm
    _ ≤ N.planCost Y := N.planCost_mono (AOENetwork.indicatorPlan_le_of_subset_support hC'supp)

end Project

namespace ConvexProject

variable {V : Type u} {E : Type v}

/-- Optimal 1-crashing characterization via minimum $s$-$t$ cuts of `N^*` for convex projects. -/
theorem isOptimalOneCrashingPlan_of_isMinCut [Finite V] [Fintype E] (N : ConvexProject V E)
    {C : Set E}
    (hC : N.IsMinCut N.criticalGraph (AOENetwork.planSupport N.fullPlan)
      (fun e ↦ N.margCost e 0) C) :
    N.IsOptimalOneCrashingPlan (AOENetwork.indicatorPlan C) := by
  refine ⟨N.isExactCrashingPlan_one_indicatorPlan_of_minimal_cut
    hC.isMinCost.isCut hC.isMinCost.subset hC.minimal, ?_⟩
  intro Y hY
  obtain ⟨C', hC', hC'supp⟩ :=
    N.exists_cut_subset_support_of_isCrashing (le_rfl : 1 ≤ 1) hY
  have hC'av : C' ⊆ AOENetwork.planSupport N.fullPlan := by
    intro e he
    rw [AOENetwork.mem_planSupport_iff, AOENetwork.fullPlan_apply]
    exact lt_of_lt_of_le ((AOENetwork.mem_planSupport_iff _ _).mp (hC'supp he)) (hY.isValid.le e)
  calc
    N.planCost (AOENetwork.indicatorPlan C)
      = AOENetwork.edgeSetCost (fun e ↦ N.margCost e 0) C := N.planCost_indicatorPlan C
    _ ≤ AOENetwork.edgeSetCost (fun e ↦ N.margCost e 0) C' := hC.isMinCost.le_cost C' hC' hC'av
    _ = N.planCost (AOENetwork.indicatorPlan C') := (N.planCost_indicatorPlan C').symm
    _ ≤ N.planCost Y := N.planCost_mono (AOENetwork.indicatorPlan_le_of_subset_support hC'supp)

end ConvexProject

end Papers.arxiv_2404_10514
