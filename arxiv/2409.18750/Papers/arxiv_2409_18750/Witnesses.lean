module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.StaticPath
public import Papers.arxiv_2409_18750.DynamicForest
public import Papers.arxiv_2409_18750.LatencyDynamicBounds
public import Papers.arxiv_2409_18750.LatencyUniformForest
public import Papers.arxiv_2409_18750.HeavyLight

/-!
# Concrete Non-Degenerate Witnesses for Main Theorems

This module provides unconditional, non-degenerate joint-hypothesis witnesses on concrete
multi-vertex (`Fin 4` and `Fin 5`) temporal paths and branching rooted forests exercising all five
headline theorems of `arXiv:2409.18750`:

* `witness_thm_static_path`: 4-vertex path with 6 labels, nontrivial `EA`, and valid updates
  exercising `thm_static_path`.
* `witness_thm_fully_dynamic_forest`: 5-vertex branching forest with 2 components and 5 labels,
  nontrivial cross-LCA `EA`, and valid `addLabel`/`delLabel`/`link`/`cut` exercising
  `thm_fully_dynamic_forest`.
* `witness_thm_incremental_decremental_latencies`: 5-vertex branching forest with heterogeneous
  positive latencies exercising both incremental and decremental bounds of
  `thm_incremental_decremental_latencies`.
* `witness_cor_uniform_latencies`: 5-vertex branching forest with uniform positive latency `δ = 2`
  exercising `cor_uniform_latencies`.
* `witness_thm_heavy_light_static_forest`: 5-vertex branching forest with a genuine heavy chain
  `0-1-3`, a light edge `(2, 0)`, and a 2-segment cross-LCA HLD decomposition exercising
  `thm_heavy_light_static_forest`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure

/-! ### 1. Concrete 4-Vertex Path Witness for Theorem 1 (`thm_static_path`) -/

/-- Concrete 4-vertex static temporal path (`0 - 1 - 2 - 3`) with 6 edge labels:
`λ(0,1) = {1, 5}`, `λ(1,2) = {2, 6}`, `λ(2,3) = {4, 8}`. -/
def witnessPath4 : TemporalPathState 4 where
  labels
    | ⟨0, _⟩ => {1, 5}
    | ⟨1, _⟩ => {2, 6}
    | ⟨2, _⟩ => {4, 8}
    | ⟨3, _⟩ => ∅
  labels_last_empty i hi := by fin_cases i <;> simp_all

private theorem extSucc_pair_eq (a b : ℤ) (hab : a ≤ b) (t : ExtInt) :
    extSucc ({a, b} : Finset ℤ) t =
      if t ≤ ofInt a then ofInt a else if t ≤ ofInt b then ofInt b else ⊤ := by
  by_cases h1 : t ≤ ofInt a
  · simp only [h1, ↓reduceIte]
    exact extSucc_eq_ofInt_iff.mpr
      ⟨by simp, h1, fun z hz _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t ≤ ofInt b
    · simp only [h2, ↓reduceIte]
      exact extSucc_eq_ofInt_iff.mpr
        ⟨by simp, h2, fun z hz htz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (h1 htz).elim
          · exact le_rfl⟩
    · simp only [h2, ↓reduceIte]
      exact extSucc_eq_top_iff.mpr fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact lt_of_not_ge h1
        · exact lt_of_not_ge h2

private theorem extSucc_singleton_eq (a : ℤ) (t : ExtInt) :
    extSucc ({a} : Finset ℤ) t = if t ≤ ofInt a then ofInt a else ⊤ := by
  by_cases h1 : t ≤ ofInt a
  · simp only [h1, ↓reduceIte]
    exact extSucc_eq_ofInt_iff.mpr
      ⟨by simp, h1, fun z hz _ => by simp only [Finset.mem_singleton] at hz; omega⟩
  · simp only [h1, ↓reduceIte]
    exact extSucc_eq_top_iff.mpr fun z hz => by
      simp only [Finset.mem_singleton] at hz; subst hz; exact lt_of_not_ge h1

/-- Unconditional concrete non-degenerate witness for Theorem 1 (`thm_static_path`). -/
theorem witness_thm_static_path :
    (staticPathRefinement 4).toModule.rep witnessPath4 (buildStaticPath witnessPath4) ∧
    staticPathSpace 4 (buildStaticPath witnessPath4) ≤ 8 * witnessPath4.totalLabels ∧
    witnessPath4.totalLabels = 6 ∧
    EA witnessPath4.toForwardForest ⟨0, by omega⟩ ⟨3, by omega⟩ (ofInt 1) = ofInt 4 ∧
    (staticPathSpec 4).valid witnessPath4 (.addLabel ⟨1, by omega⟩ 9) ∧
    (staticPathSpec 4).valid witnessPath4 (.delLabel ⟨1, by omega⟩ 2) := by
  have hthm := (thm_static_path 4).1 witnessPath4
  have htot : witnessPath4.totalLabels = 6 := by
    rw [TemporalPathState.totalLabels_eq]; unfold witnessPath4; decide
  have hp01 : witnessPath4.toForwardForest.forest.parent ⟨0, by omega⟩ = some ⟨1, by omega⟩ := by
    change (TemporalPathState.forwardRootedForest 4).parent ⟨0, by omega⟩ = some ⟨1, by omega⟩
    rw [TemporalPathState.forwardRootedForest_parent]; rfl
  have hp12 : witnessPath4.toForwardForest.forest.parent ⟨1, by omega⟩ = some ⟨2, by omega⟩ := by
    change (TemporalPathState.forwardRootedForest 4).parent ⟨1, by omega⟩ = some ⟨2, by omega⟩
    rw [TemporalPathState.forwardRootedForest_parent]; rfl
  have hp23 : witnessPath4.toForwardForest.forest.parent ⟨2, by omega⟩ = some ⟨3, by omega⟩ := by
    change (TemporalPathState.forwardRootedForest 4).parent ⟨2, by omega⟩ = some ⟨3, by omega⟩
    rw [TemporalPathState.forwardRootedForest_parent]; rfl
  have hea : EA witnessPath4.toForwardForest ⟨0, by omega⟩ ⟨3, by omega⟩ (ofInt 1) = ofInt 4 := by
    have ha01 : witnessPath4.toForwardForest.forest.IsAncestor ⟨1, by omega⟩ ⟨0, by omega⟩ :=
      TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
    have ha13 : witnessPath4.toForwardForest.forest.IsAncestor ⟨3, by omega⟩ ⟨1, by omega⟩ :=
      TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
    have ha12 : witnessPath4.toForwardForest.forest.IsAncestor ⟨2, by omega⟩ ⟨1, by omega⟩ :=
      TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
    have ha23 : witnessPath4.toForwardForest.forest.IsAncestor ⟨3, by omega⟩ ⟨2, by omega⟩ :=
      TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
    rw [EA_split_ancestor _ ha01 ha13, EA_split_ancestor _ ha12 ha23,
      EA_step_parent _ hp01, EA_step_parent _ hp12, EA_step_parent _ hp23]
    change extSucc ({4, 8} : Finset ℤ)
      (extSucc ({2, 6} : Finset ℤ) (extSucc ({1, 5} : Finset ℤ) (ofInt 1))) = ofInt 4
    rw [extSucc_pair_eq 1 5 (by omega), extSucc_pair_eq 2 6 (by omega),
      extSucc_pair_eq 4 8 (by omega)]
    simp [ofInt_le_ofInt]
  refine ⟨hthm.1, hthm.2.1, htot, hea, ?_, ?_⟩
  · change 1 + 1 < 4 ∧ (9 : ℤ) ∉ ({2, 6} : Finset ℤ); decide
  · change 1 + 1 < 4 ∧ (2 : ℤ) ∈ ({2, 6} : Finset ℤ); decide

/-! ### 2. Concrete 5-Vertex Branching Forest Shared Across Theorems 2–4 & Appendix A -/

/-- Parent map on `Fin 5`: tree `{0, 1, 2, 3}` rooted at `0` with heavy chain `3 → 1 → 0` and
light edge `2 → 0`, plus isolated singleton vertex `4`. -/
@[expose] def witnessForest5Parent : Fin 5 → Option (Fin 5)
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some ⟨0, by omega⟩
  | ⟨2, _⟩ => some ⟨0, by omega⟩
  | ⟨3, _⟩ => some ⟨1, by omega⟩
  | ⟨4, _⟩ => none

/-- Concrete 5-vertex rooted forest with two components, heavy edge `(1, 0)`, heavy edge `(3, 1)`,
light edge `(2, 0)`, and isolated root `4`. -/
@[expose] def witnessForest5 : RootedForest (Fin 5) where
  verts := Finset.univ
  parent := witnessForest5Parent
  parent_of_notMem _ h := (h (Finset.mem_univ _)).elim
  parent_mem _ := Finset.mem_univ _
  acyclic := by
    refine WellFounded.intro fun x => ?_
    have hacc : ∀ (k : ℕ) (v : Fin 5), v.val < k →
        Acc (fun p u => witnessForest5Parent u = some p) v := by
      intro k; induction k with
      | zero => intro v hv; omega
      | succ n ih =>
        intro v hv
        refine Acc.intro v fun p hp => ih p ?_
        have hlt : p.val < v.val := by
          fin_cases v <;> simp only [witnessForest5Parent, Option.some.injEq, reduceCtorEq] at hp
          · subst hp; decide
          · subst hp; decide
          · subst hp; decide
        omega
    exact hacc 5 x x.isLt

private theorem wf5_rootOf_0 : witnessForest5.rootOf ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  witnessForest5.rootOf_of_parent_none rfl

private theorem wf5_rootOf_1 : witnessForest5.rootOf ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  rw [witnessForest5.rootOf_of_parent_some (p := ⟨0, by omega⟩) rfl, wf5_rootOf_0]

private theorem wf5_rootOf_2 : witnessForest5.rootOf ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  rw [witnessForest5.rootOf_of_parent_some (p := ⟨0, by omega⟩) rfl, wf5_rootOf_0]

private theorem wf5_rootOf_3 : witnessForest5.rootOf ⟨3, by omega⟩ = ⟨0, by omega⟩ := by
  rw [witnessForest5.rootOf_of_parent_some (p := ⟨1, by omega⟩) rfl, wf5_rootOf_1]

private theorem wf5_rootOf_4 : witnessForest5.rootOf ⟨4, by omega⟩ = ⟨4, by omega⟩ :=
  witnessForest5.rootOf_of_parent_none rfl

/-- LCA of `3` and `2` in `witnessForest5` is the root `0`. -/
theorem wf5_lca_3_2 : witnessForest5.lca ⟨3, by omega⟩ ⟨2, by omega⟩ = some ⟨0, by omega⟩ := by
  rw [witnessForest5.lca_eq_some_iff]
  have ha01 : witnessForest5.IsAncestor ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    witnessForest5.isAncestor_of_parent_some rfl
  have ha13 : witnessForest5.IsAncestor ⟨1, by omega⟩ ⟨3, by omega⟩ :=
    witnessForest5.isAncestor_of_parent_some rfl
  have ha03 : witnessForest5.IsAncestor ⟨0, by omega⟩ ⟨3, by omega⟩ :=
    witnessForest5.isAncestor_trans ha01 ha13
  have ha02 : witnessForest5.IsAncestor ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    witnessForest5.isAncestor_of_parent_some rfl
  refine ⟨ha03, ha02, fun x hx3 hx2 => ?_⟩
  have hd0 : witnessForest5.depth ⟨0, by omega⟩ = 0 :=
    witnessForest5.depth_eq_zero_of_parent_none rfl
  have hd2 : witnessForest5.depth ⟨2, by omega⟩ = 1 := by
    rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨0, by omega⟩) rfl, hd0]
  have hne : x ≠ ⟨2, by omega⟩ := by
    intro heq; subst x
    have h23 : witnessForest5.IsProperAncestor ⟨2, by omega⟩ ⟨3, by omega⟩ :=
      witnessForest5.isProperAncestor_iff.mpr ⟨hx3, by decide⟩
    obtain ⟨p, hp, h2p⟩ := witnessForest5.parent_some_of_isProperAncestor h23
    have hp1 : p = ⟨1, by omega⟩ := Option.some.inj hp.symm
    subst p
    have hd1 : witnessForest5.depth ⟨1, by omega⟩ = 1 := by
      rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨0, by omega⟩) rfl, hd0]
    have heq12 : (⟨2, by omega⟩ : Fin 5) = ⟨1, by omega⟩ :=
      witnessForest5.isAncestor_eq_of_same_depth h2p (witnessForest5.isAncestor_refl _)
        (by rw [hd2, hd1])
    exact absurd heq12 (by decide)
  have hprop : witnessForest5.IsProperAncestor x ⟨2, by omega⟩ :=
    witnessForest5.isProperAncestor_iff.mpr ⟨hx2, hne⟩
  obtain ⟨p, hp, hxp⟩ := witnessForest5.parent_some_of_isProperAncestor hprop
  have hp0 : p = ⟨0, by omega⟩ := Option.some.inj hp.symm
  subst p
  exact hxp

/-- Concrete dynamic latency-free temporal forest state on `witnessForest5` with 5 edge labels:
`λ(1,0) = {2, 7}`, `λ(2,0) = {5}`, `λ(3,1) = {1, 4}`. -/
def witnessDynForest5 : DynamicTemporalForestState (Fin 5) where
  F :=
    { forest := witnessForest5
      labels
        | ⟨0, _⟩ => ∅
        | ⟨1, _⟩ => {2, 7}
        | ⟨2, _⟩ => {5}
        | ⟨3, _⟩ => {1, 4}
        | ⟨4, _⟩ => ∅
      labels_empty_of_root v hv := by
        fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hv ⊢ }
  edges_nonempty v p hp := by
    fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hp <;> simp

/-- Unconditional concrete non-degenerate witness for Theorem 2 (`thm_fully_dynamic_forest`). -/
theorem witness_thm_fully_dynamic_forest :
    (dynamicForestRefinement (Fin 5)).toModule.rep witnessDynForest5
      (buildDynamicForest witnessDynForest5) ∧
    dynamicForestSpace (Fin 5) (buildDynamicForest witnessDynForest5) ≤
      witnessDynForest5.F.forest.verts.card + 8 * witnessDynForest5.totalLabels ∧
    witnessDynForest5.totalLabels = 5 ∧
    EA witnessDynForest5.F ⟨3, by omega⟩ ⟨2, by omega⟩ (ofInt 1) = ofInt 5 ∧
    (dynamicForestSpec (Fin 5)).valid witnessDynForest5 (.addLabel ⟨2, by omega⟩ 9) ∧
    (dynamicForestSpec (Fin 5)).valid witnessDynForest5 (.delLabel ⟨1, by omega⟩ 2) ∧
    (dynamicForestSpec (Fin 5)).valid witnessDynForest5 (.link ⟨4, by omega⟩ ⟨2, by omega⟩ 6) ∧
    (dynamicForestSpec (Fin 5)).valid witnessDynForest5 (.cut ⟨2, by omega⟩) := by
  have hthm := (thm_fully_dynamic_forest (Fin 5)).1 witnessDynForest5
  have htot : witnessDynForest5.totalLabels = 5 := by
    change witnessDynForest5.F.totalLabels = 5
    rw [TemporalForest.totalLabels_eq]; decide
  have hea : EA witnessDynForest5.F ⟨3, by omega⟩ ⟨2, by omega⟩ (ofInt 1) = ofInt 5 := by
    have hr : witnessForest5.rootOf ⟨3, by omega⟩ = witnessForest5.rootOf ⟨2, by omega⟩ :=
      wf5_rootOf_3.trans wf5_rootOf_2.symm
    have h0mem : (⟨0, by omega⟩ : Fin 5) ∈ (witnessForest5.pathBetween hr).support :=
      witnessForest5.lca_mem_pathBetween_support wf5_lca_3_2 hr
    have ha13 : witnessForest5.IsAncestor ⟨1, by omega⟩ ⟨3, by omega⟩ :=
      witnessForest5.isAncestor_of_parent_some rfl
    have ha01 : witnessForest5.IsAncestor ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      witnessForest5.isAncestor_of_parent_some rfl
    rw [EA_split witnessDynForest5.F hr h0mem,
      EA_split_ancestor witnessDynForest5.F (u := ⟨3, by omega⟩) (w := ⟨1, by omega⟩)
        (v := ⟨0, by omega⟩) ha13 ha01,
      EA_step_parent witnessDynForest5.F (u := ⟨3, by omega⟩) (p := ⟨1, by omega⟩) rfl,
      EA_step_parent witnessDynForest5.F (u := ⟨1, by omega⟩) (p := ⟨0, by omega⟩) rfl,
      EA_step_child witnessDynForest5.F (u := ⟨2, by omega⟩) (p := ⟨0, by omega⟩) rfl]
    change extSucc ({5} : Finset ℤ)
      (extSucc ({2, 7} : Finset ℤ) (extSucc ({1, 4} : Finset ℤ) (ofInt 1))) = ofInt 5
    rw [extSucc_pair_eq 1 4 (by omega), extSucc_pair_eq 2 7 (by omega), extSucc_singleton_eq 5]
    simp [ofInt_le_ofInt]
  refine ⟨hthm.1, hthm.2.1, htot, hea, ?_, ?_, ?_, ?_⟩
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧ (9 : ℤ) ∉ ({5} : Finset ℤ); decide
  · change witnessForest5Parent ⟨1, by omega⟩ ≠ none ∧ (2 : ℤ) ∈ ({2, 7} : Finset ℤ) ∧
      (({2, 7} : Finset ℤ).erase 2).Nonempty
    exact ⟨by decide, by decide, ⟨7, by decide⟩⟩
  · change ⟨4, by omega⟩ ∈ witnessForest5.verts ∧ ⟨2, by omega⟩ ∈ witnessForest5.verts ∧
      witnessForest5.parent ⟨4, by omega⟩ = none ∧
      witnessForest5.rootOf ⟨4, by omega⟩ ≠ witnessForest5.rootOf ⟨2, by omega⟩
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, ?_⟩
    rw [wf5_rootOf_4, wf5_rootOf_2]; decide
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧ ({5} : Finset ℤ).card = 1; decide

/-! ### 3. Concrete 5-Vertex Heterogeneous-Latency Witness for Theorem 3 -/

/-- Concrete dynamic latency temporal forest state on `witnessForest5` with 5 positive-latency
labels: `λ(1,0) = {(2,4), (7,10)}`, `λ(2,0) = {(5,9)}`, `λ(3,1) = {(1,2), (4,6)}`. -/
def witnessLatForest5 : DynamicLatencyForestState (Fin 5) where
  F :=
    { forest := witnessForest5
      labels
        | ⟨0, _⟩ => ∅
        | ⟨1, _⟩ => {(2, 4), (7, 10)}
        | ⟨2, _⟩ => {(5, 9)}
        | ⟨3, _⟩ => {(1, 2), (4, 6)}
        | ⟨4, _⟩ => ∅
      labels_empty_of_root v hv := by
        fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hv ⊢
      labels_valid v p hp := by
        fin_cases v <;>
          simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton] at hp
        · rcases hp with rfl | rfl <;> omega
        · subst hp; omega
        · rcases hp with rfl | rfl <;> omega }
  edges_nonempty v p hp := by
    fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hp <;> simp

/-- Unconditional concrete non-degenerate witness for Theorem 3
(`thm_incremental_decremental_latencies`). -/
theorem witness_thm_incremental_decremental_latencies :
    (latencyForestIncRefinement (Fin 5)).toModule.rep witnessLatForest5
      (buildLatencyForest witnessLatForest5) ∧
    (latencyForestDecRefinement (Fin 5)).toModule.rep witnessLatForest5
      (buildLatencyForest witnessLatForest5) ∧
    latencyForestSpace (Fin 5) (buildLatencyForest witnessLatForest5) ≤
      witnessLatForest5.F.forest.verts.card + 12 * witnessLatForest5.totalLabels ∧
    witnessLatForest5.totalLabels = 5 ∧
    (latencyForestIncSpec (Fin 5)).valid witnessLatForest5 (.addLabel ⟨2, by omega⟩ 8 11) ∧
    (latencyForestIncSpec (Fin 5)).valid witnessLatForest5
      (.link ⟨4, by omega⟩ ⟨2, by omega⟩ 3 6) ∧
    (latencyForestDecSpec (Fin 5)).valid witnessLatForest5 (.delLabel ⟨1, by omega⟩ 2 4) ∧
    (latencyForestDecSpec (Fin 5)).valid witnessLatForest5 (.cut ⟨2, by omega⟩) ∧
    (latencyForestDecSpec (Fin 5)).valid witnessLatForest5 (.delSingleton ⟨4, by omega⟩) := by
  have hthm := (thm_incremental_decremental_latencies (Fin 5)).1 witnessLatForest5
  have htot : witnessLatForest5.totalLabels = 5 := by
    change witnessLatForest5.F.totalLabels = 5
    rw [LatencyTemporalForest.totalLabels_eq]; decide
  refine ⟨hthm.1, hthm.2.1, hthm.2.2.1, htot, ?_, ?_, ?_, ?_, ?_⟩
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧ (8 : ℤ) ≤ 11 ∧
      ((8, 11) : ℤ × ℤ) ∉ ({(5, 9)} : Finset (ℤ × ℤ))
    decide
  · change ⟨4, by omega⟩ ∈ witnessForest5.verts ∧ ⟨2, by omega⟩ ∈ witnessForest5.verts ∧
      witnessForest5.parent ⟨4, by omega⟩ = none ∧
      witnessForest5.rootOf ⟨4, by omega⟩ ≠ witnessForest5.rootOf ⟨2, by omega⟩ ∧ (3 : ℤ) ≤ 6
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, ?_, by omega⟩
    rw [wf5_rootOf_4, wf5_rootOf_2]; decide
  · change witnessForest5Parent ⟨1, by omega⟩ ≠ none ∧
      ((2, 4) : ℤ × ℤ) ∈ ({(2, 4), (7, 10)} : Finset (ℤ × ℤ)) ∧
      (({(2, 4), (7, 10)} : Finset (ℤ × ℤ)).erase (2, 4)).Nonempty
    exact ⟨by decide, by decide, ⟨(7, 10), by decide⟩⟩
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧
      ({(5, 9)} : Finset (ℤ × ℤ)).card = 1
    decide
  · change ⟨4, by omega⟩ ∈ witnessForest5.verts ∧ witnessForest5.parent ⟨4, by omega⟩ = none ∧
      ∀ x : Fin 5, witnessForest5Parent x ≠ some ⟨4, by omega⟩
    refine ⟨Finset.mem_univ _, rfl, fun x => ?_⟩
    fin_cases x <;> decide

/-! ### 4. Concrete 5-Vertex Uniform-Latency (`δ = 2`) Witness for Corollary 4 -/

/-- Concrete uniform-latency (`δ = 2`) temporal forest state on `witnessForest5` with 5 labels:
`λ(1,0) = {(3,5), (8,10)}`, `λ(2,0) = {(6,8)}`, `λ(3,1) = {(1,3), (5,7)}`. -/
def witnessUniformForest5 : UniformLatencyForestState (Fin 5) 2 where
  state :=
    { F :=
        { forest := witnessForest5
          labels
            | ⟨0, _⟩ => ∅
            | ⟨1, _⟩ => {(3, 5), (8, 10)}
            | ⟨2, _⟩ => {(6, 8)}
            | ⟨3, _⟩ => {(1, 3), (5, 7)}
            | ⟨4, _⟩ => ∅
          labels_empty_of_root v hv := by
            fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hv ⊢
          labels_valid v p hp := by
            fin_cases v <;>
              simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton] at hp
            · rcases hp with rfl | rfl <;> omega
            · subst hp; omega
            · rcases hp with rfl | rfl <;> omega }
      edges_nonempty v p hp := by
        fin_cases v <;> simp [witnessForest5, witnessForest5Parent] at hp <;> simp }
  uniform := (isUniformLatency_iff _ 2).mpr ⟨by omega, fun v p hp => by
    fin_cases v <;>
      simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton] at hp
    · rcases hp with rfl | rfl <;> omega
    · subst hp; omega
    · rcases hp with rfl | rfl <;> omega⟩

/-- Unconditional concrete non-degenerate witness for Corollary 4 (`cor_uniform_latencies`). -/
theorem witness_cor_uniform_latencies :
    (uniformLatencyRefinement (Fin 5) 2 (by omega)).toModule.rep witnessUniformForest5
      (buildLatencyForest witnessUniformForest5.state) ∧
    latencyForestSpace (Fin 5) (buildLatencyForest witnessUniformForest5.state) ≤
      witnessUniformForest5.state.F.forest.verts.card +
      12 * witnessUniformForest5.state.totalLabels ∧
    witnessUniformForest5.state.totalLabels = 5 ∧
    (uniformLatencySpec (Fin 5) 2).valid witnessUniformForest5 (.addLabel ⟨2, by omega⟩ 9) ∧
    (uniformLatencySpec (Fin 5) 2).valid witnessUniformForest5 (.delLabel ⟨1, by omega⟩ 3) ∧
    (uniformLatencySpec (Fin 5) 2).valid witnessUniformForest5
      (.link ⟨4, by omega⟩ ⟨2, by omega⟩ 4) ∧
    (uniformLatencySpec (Fin 5) 2).valid witnessUniformForest5 (.cut ⟨2, by omega⟩) := by
  have hthm := (cor_uniform_latencies (Fin 5) 2 (by omega)).1 witnessUniformForest5
  have htot : witnessUniformForest5.state.totalLabels = 5 := by
    change witnessUniformForest5.state.F.totalLabels = 5
    rw [LatencyTemporalForest.totalLabels_eq]; decide
  refine ⟨hthm.1, hthm.2.1, htot, ?_, ?_, ?_, ?_⟩
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧
      ((9, 9 + 2) : ℤ × ℤ) ∉ ({(6, 8)} : Finset (ℤ × ℤ))
    decide
  · change witnessForest5Parent ⟨1, by omega⟩ ≠ none ∧
      ((3, 3 + 2) : ℤ × ℤ) ∈ ({(3, 5), (8, 10)} : Finset (ℤ × ℤ)) ∧
      (({(3, 5), (8, 10)} : Finset (ℤ × ℤ)).erase (3, 3 + 2)).Nonempty
    exact ⟨by decide, by decide, ⟨(8, 10), by decide⟩⟩
  · change ⟨4, by omega⟩ ∈ witnessForest5.verts ∧ ⟨2, by omega⟩ ∈ witnessForest5.verts ∧
      witnessForest5.parent ⟨4, by omega⟩ = none ∧
      witnessForest5.rootOf ⟨4, by omega⟩ ≠ witnessForest5.rootOf ⟨2, by omega⟩
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, ?_⟩
    rw [wf5_rootOf_4, wf5_rootOf_2]; decide
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧
      ({(6, 8)} : Finset (ℤ × ℤ)).card = 1
    decide

/-! ### 5. Concrete 5-Vertex Branching HLD Witness for Appendix A -/

/-- Static-forest state matching `witnessDynForest5` on `witnessForest5`. -/
def witnessStaticForest5 : StaticTemporalForestState witnessForest5 where
  labels := witnessDynForest5.F.labels
  labels_empty_of_root := witnessDynForest5.F.labels_empty_of_root

/-- Unconditional concrete non-degenerate witness for Appendix A (`thm_heavy_light_static_forest`),
including proof that `(1, 0)` is heavy, `(2, 0)` is a genuine light edge, and the path from `3` to
`2` splits into at least `2` extended heavy path segments. -/
theorem witness_thm_heavy_light_static_forest :
    ((staticForestHLDRefinement witnessForest5).toModule.realize
      (hldOracleImpl witnessForest5)).rep witnessStaticForest5
        (buildStaticForestHLD witnessStaticForest5) ∧
    hldSpace witnessForest5 (buildStaticForestHLD witnessStaticForest5) ≤
      witnessForest5.verts.card + 8 * witnessStaticForest5.toTemporalForest.totalLabels ∧
    witnessForest5.heavyChild ⟨0, by omega⟩ = some ⟨1, by omega⟩ ∧
    ¬ witnessForest5.isHeavyEdge ⟨2, by omega⟩ ∧
    2 ≤ (hldSegmentsBetween witnessForest5 (Finset.mem_univ ⟨3, by omega⟩)
      (Finset.mem_univ ⟨2, by omega⟩) wf5_lca_3_2).length ∧
    (staticForestHLDSpec witnessForest5).valid witnessStaticForest5
      (.addLabel ⟨2, by omega⟩ 9) ∧
    (staticForestHLDSpec witnessForest5).valid witnessStaticForest5
      (.delLabel ⟨1, by omega⟩ 2) := by
  have hthm := (thm_heavy_light_static_forest witnessForest5).1 witnessStaticForest5
  have hd0 : witnessForest5.depth ⟨0, by omega⟩ = 0 :=
    witnessForest5.depth_eq_zero_of_parent_none rfl
  have hd1 : witnessForest5.depth ⟨1, by omega⟩ = 1 := by
    rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨0, by omega⟩) rfl, hd0]
  have hd2 : witnessForest5.depth ⟨2, by omega⟩ = 1 := by
    rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨0, by omega⟩) rfl, hd0]
  have hs1 : witnessForest5.subtreeSize ⟨1, by omega⟩ = 2 := by
    have hsub : witnessForest5.subtree ⟨1, by omega⟩ = {⟨1, by omega⟩, ⟨3, by omega⟩} := by
      ext x; rw [witnessForest5.mem_subtree_iff]
      fin_cases x
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ => ?_, fun h => by rcases h with h | h <;> cases h⟩
        have := witnessForest5.depth_le_of_isAncestor h; omega
      · exact ⟨fun _ => by simp, fun _ => ⟨Finset.mem_univ _, witnessForest5.isAncestor_refl _⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ => ?_, fun h => by rcases h with h | h <;> cases h⟩
        have h12 : witnessForest5.IsProperAncestor ⟨1, by omega⟩ ⟨2, by omega⟩ :=
          witnessForest5.isProperAncestor_iff.mpr ⟨h, by decide⟩
        obtain ⟨p, hp, h1p⟩ := witnessForest5.parent_some_of_isProperAncestor h12
        have hp0 : p = ⟨0, by omega⟩ := Option.some.inj hp.symm; subst p
        have := witnessForest5.depth_le_of_isAncestor h1p; omega
      · exact ⟨fun _ => by simp, fun _ =>
          ⟨Finset.mem_univ _, witnessForest5.isAncestor_of_parent_some rfl⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ => ?_, fun h => by rcases h with h | h <;> cases h⟩
        have hr := witnessForest5.rootOf_eq_of_isAncestor h
        rw [wf5_rootOf_1, wf5_rootOf_4] at hr; cases hr
    rw [RootedForest.subtreeSize_eq_card, hsub]; decide
  have hs2 : witnessForest5.subtreeSize ⟨2, by omega⟩ = 1 := by
    have hsub : witnessForest5.subtree ⟨2, by omega⟩ = {⟨2, by omega⟩} := by
      ext x; rw [witnessForest5.mem_subtree_iff]
      refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
      · rw [Finset.mem_singleton]
        by_contra hne
        have hprop : witnessForest5.IsProperAncestor ⟨2, by omega⟩ x :=
          witnessForest5.isProperAncestor_iff.mpr ⟨hx, Ne.symm hne⟩
        obtain ⟨c, ⟨_, hpc⟩, _⟩ := witnessForest5.existsUnique_child_ancestor hprop
        fin_cases c <;> simp [witnessForest5, witnessForest5Parent] at hpc
      · rw [Finset.mem_singleton] at hx; subst hx
        exact ⟨Finset.mem_univ _, witnessForest5.isAncestor_refl _⟩
    rw [RootedForest.subtreeSize_eq_card, hsub]; decide
  have hhc0 : witnessForest5.heavyChild ⟨0, by omega⟩ = some ⟨1, by omega⟩ := by
    obtain ⟨c, hc⟩ := witnessForest5.heavyChild_isSome_of_parent (c := ⟨1, by omega⟩) rfl
    obtain ⟨hpc, hmax⟩ := witnessForest5.heavyChild_spec hc
    have hc_eq : c = ⟨1, by omega⟩ := by
      fin_cases c <;> simp [witnessForest5, witnessForest5Parent] at hpc
      · rfl
      · have hle := hmax ⟨1, by omega⟩ rfl; rw [hs1, hs2] at hle; omega
    rwa [hc_eq] at hc
  have hlight2 : ¬ witnessForest5.isHeavyEdge ⟨2, by omega⟩ := by
    rintro ⟨u, hpu, hhu⟩
    have hu0 : u = ⟨0, by omega⟩ := Option.some.inj hpu.symm
    subst u; rw [hhc0] at hhu; cases hhu
  have hlen : 2 ≤ (hldSegmentsBetween witnessForest5 (Finset.mem_univ ⟨3, by omega⟩)
      (Finset.mem_univ ⟨2, by omega⟩) wf5_lca_3_2).length := by
    have h3 : (⟨3, by omega⟩ : Fin 5) ∈ witnessForest5.verts := Finset.mem_univ _
    have h2 : (⟨2, by omega⟩ : Fin 5) ∈ witnessForest5.verts := Finset.mem_univ _
    rw [hldSegmentsBetween_eq witnessForest5 h3 h2 wf5_lca_3_2]
    rw [List.length_append, List.length_map, List.length_reverse]
    have hpos1 : 1 ≤ (hldDecomposeUp witnessForest5 ⟨0, by omega⟩ ⟨3, by omega⟩
        (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).1).length := by
      have hv := (hldDecomposeUp_spec witnessForest5 ⟨0, by omega⟩ ⟨3, by omega⟩
        (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).1).1
      cases heq : hldDecomposeUp witnessForest5 ⟨0, by omega⟩ ⟨3, by omega⟩
          (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).1 with
      | nil => rw [heq, hldChainValid_nil] at hv; exact absurd hv (by decide)
      | cons _ _ => simp
    have hpos2 : 1 ≤ (hldDecomposeUp witnessForest5 ⟨0, by omega⟩ ⟨2, by omega⟩
        (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).2.1).length := by
      have hv := (hldDecomposeUp_spec witnessForest5 ⟨0, by omega⟩ ⟨2, by omega⟩
        (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).2.1).1
      cases heq : hldDecomposeUp witnessForest5 ⟨0, by omega⟩ ⟨2, by omega⟩
          (Finset.mem_univ _) (witnessForest5.lca_eq_some_iff.mp wf5_lca_3_2).2.1 with
      | nil => rw [heq, hldChainValid_nil] at hv; exact absurd hv (by decide)
      | cons _ _ => simp
    omega
  refine ⟨hthm.1, hthm.2.1, hhc0, hlight2, hlen, ?_, ?_⟩
  · change witnessForest5Parent ⟨2, by omega⟩ ≠ none ∧ (9 : ℤ) ∉ ({5} : Finset ℤ); decide
  · change witnessForest5Parent ⟨1, by omega⟩ ≠ none ∧ (2 : ℤ) ∈ ({2, 7} : Finset ℤ); decide

/-! ### 6. Formalization-Note Counterexample Witnesses (`README.md ## Formalization Notes`) -/

/-- Counterexample for the unguarded upward-LD binary search condition `EA(u, v, ℓ*) ≤ t` at
`t = +∞` (`main.tex:460`): on the 3-vertex path `0 - 1 - 2` with `λ(0,1) = {5}` and `λ(1,2) = {1}`,
`5 ∈ λ(0,1)` satisfies `EA(0, 2, 5) = ⊤ ≤ ⊤`, yet `LD(0, 2, ⊤) = ⊥ ≠ ofInt 5`. -/
theorem not_unguarded_upward_ld_top :
    ∃ (P : TemporalPathState 3),
      (5 : ℤ) ∈ P.labels ⟨0, by omega⟩ ∧
      EA P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ (ofInt 5) ≤ ⊤ ∧
      EA P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ (ofInt 5) = ⊤ ∧
      LD P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ ⊤ = ⊥ := by
  let P : TemporalPathState 3 :=
    { labels
        | ⟨0, _⟩ => {5}
        | ⟨1, _⟩ => {1}
        | ⟨2, _⟩ => ∅
      labels_last_empty i hi := by fin_cases i <;> simp_all }
  have hp01 : P.toForwardForest.forest.parent ⟨0, by omega⟩ = some ⟨1, by omega⟩ := by
    change (TemporalPathState.forwardRootedForest 3).parent ⟨0, by omega⟩ = some ⟨1, by omega⟩
    rw [TemporalPathState.forwardRootedForest_parent]; rfl
  have hp12 : P.toForwardForest.forest.parent ⟨1, by omega⟩ = some ⟨2, by omega⟩ := by
    change (TemporalPathState.forwardRootedForest 3).parent ⟨1, by omega⟩ = some ⟨2, by omega⟩
    rw [TemporalPathState.forwardRootedForest_parent]; rfl
  have ha01 : P.toForwardForest.forest.IsAncestor ⟨1, by omega⟩ ⟨0, by omega⟩ :=
    TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
  have ha12 : P.toForwardForest.forest.IsAncestor ⟨2, by omega⟩ ⟨1, by omega⟩ :=
    TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by decide)
  have hea_bot : EA P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ ⊥ = ⊤ := by
    rw [EA_split_ancestor _ ha01 ha12, EA_step_parent _ hp01, EA_step_parent _ hp12]
    change extSucc ({1} : Finset ℤ) (extSucc ({5} : Finset ℤ) ⊥) = ⊤
    rw [extSucc_singleton_eq 5, extSucc_singleton_eq 1]
    simp [ofInt_le_ofInt]
  have hea5 : EA P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ (ofInt 5) = ⊤ := by
    have hle : (⊥ : ExtInt) ≤ ofInt 5 := bot_le
    have hmono := latEA_mono_time P.toForwardForest.toLatency ⟨0, by omega⟩ ⟨2, by omega⟩ hle
    rw [← EA_eq_latEA_toLatency, ← EA_eq_latEA_toLatency, hea_bot] at hmono
    exact top_le_iff.mp hmono
  have hld : LD P.toForwardForest ⟨0, by omega⟩ ⟨2, by omega⟩ ⊤ = ⊥ := by
    rw [LD_eq_latLD_toLatency, latLD_eq_bot_iff P.toForwardForest.toLatency (by decide) ⊤]
    intro π
    have hle := latEA_le_of_path P.toForwardForest.toLatency π (t := ⊥) bot_le
    rw [← EA_eq_latEA_toLatency, hea_bot] at hle
    exact absurd (top_le_iff.mp hle) (ofInt_ne_top _)
  exact ⟨P, by decide, le_top, hea5, hld⟩

/-- Witness for the depth-difference sign reversal `d_v - d_u - 1` vs `d_u - d_v - 1` in
`lemma:correctness_ea_query` (`main.tex:447, 452, 701`): when `v = 0` is a proper ancestor of
`u = 3` in `witnessForest5`, `(d_v : ℤ) - d_u - 1 = -3 < 0` whereas `d_u - d_v - 1 = 1`. -/
theorem not_neg_depth_diff_level_ancestor :
    witnessForest5.IsProperAncestor ⟨0, by omega⟩ ⟨3, by omega⟩ ∧
    ((witnessForest5.depth ⟨0, by omega⟩ : ℤ) -
      (witnessForest5.depth ⟨3, by omega⟩ : ℤ) - 1) < 0 ∧
    witnessForest5.depth ⟨3, by omega⟩ - witnessForest5.depth ⟨0, by omega⟩ - 1 = 1 := by
  have hd0 : witnessForest5.depth ⟨0, by omega⟩ = 0 :=
    witnessForest5.depth_eq_zero_of_parent_none rfl
  have hd1 : witnessForest5.depth ⟨1, by omega⟩ = 1 := by
    rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨0, by omega⟩) rfl, hd0]
  have hd3 : witnessForest5.depth ⟨3, by omega⟩ = 2 := by
    rw [witnessForest5.depth_eq_succ_of_parent_some (p := ⟨1, by omega⟩) rfl, hd1]
  have hprop : witnessForest5.IsProperAncestor ⟨0, by omega⟩ ⟨3, by omega⟩ :=
    witnessForest5.isProperAncestor_iff.mpr
      ⟨witnessForest5.isAncestor_trans (witnessForest5.isAncestor_of_parent_some rfl)
        (witnessForest5.isAncestor_of_parent_some rfl), by decide⟩
  exact ⟨hprop, by omega, by omega⟩

/-- Counterexample for (a) the strict-`<` arrival threshold in latency label addition
(`main.tex:554`) when two labels share arrival time `α = 5`, and (b) the head-discovery condition
`ℓ' < ℓ_z^-` in latency label deletion (`main.tex:578`), which fails in both directions when
departure time `ℓ'` differs from arrival time `α'` or `α' = ℓ_z^-`. -/
theorem not_unguarded_latency_tiebreak_and_head_check :
    let S₁ : Finset (ℤ × ℤ) := {(1, 5), (3, 5)}
    let S₂ : Finset (ℤ × ℤ) := {(3, 4), (6, 8)}
    (S₁.filter (fun p => p.2 < 5) = ∅ ∧ nextHopLabel S₁ 2 = some (3, 5)) ∧
    ((1 : ℤ) < 3 ∧ nextHopLabel S₂ 5 = some (6, 8)) ∧
    (¬ ((3 : ℤ) < 3) ∧ nextHopLabel S₂ 3 = some (3, 4)) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [nextHopLabel_eq_some_iff]
    refine ⟨by decide, by omega, fun p hp hle => ?_, fun p hp hle ha => ?_⟩ <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
  · rw [nextHopLabel_eq_some_iff]
    refine ⟨by decide, by omega, fun p hp hle => ?_, fun p hp hle ha => ?_⟩ <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
  · rw [nextHopLabel_eq_some_iff]
    refine ⟨by decide, by omega, fun p hp hle => ?_, fun p hp hle ha => ?_⟩ <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega

end Papers.arxiv_2409_18750
