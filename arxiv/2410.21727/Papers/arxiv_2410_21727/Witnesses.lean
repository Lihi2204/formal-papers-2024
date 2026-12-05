module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.ForestMCMMain
public import Papers.arxiv_2410_21727.GrowingTreeMCM
public import Papers.arxiv_2410_21727.GrowingTreeMWMAnalysis

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

Provides concrete, non-degenerate (`≥ 4` edges, nontrivial matchings and strictly distinct
positive edge weights) inhabitation witnesses for every custom arrival predicate, merge condition,
ordinal equivalence relation, and algorithm output formalized in `Papers.arxiv_2410_21727`.

## Main results

* `Papers.arxiv_2410_21727.witness_growingTree_mcm`: concrete 4-edge growing tree on `Fin 5`
  with a 2-edge integral matching, verifying non-vacuity of `IsGrowingTreeArrival`,
  `IsEdgeMatching`, and `growingTreeMCMFracAlg_isCompetitive` (`≥ 4/3`).
* `Papers.arxiv_2410_21727.witness_forest_nonTrivialMerge`: concrete 8-edge forest on `Fin 9`
  with a genuine non-trivial merge of two multi-edge trees and a 3-edge integral matching,
  verifying non-vacuity of `IsForestArrival`, `IsNonTrivialMerge`, and
  `forestMCMFracAlg_isCompetitive` (`≥ 15/8`).
* `Papers.arxiv_2410_21727.witness_weighted_growingTree_ordinal`: concrete 4-edge weighted
  growing trees on `Fin 5` with strictly ordered distinct positive weights obeying
  `SameWeightOrder` and distinct total weights, verifying non-vacuity of
  `IsWeightedGrowingTreeArrival`, `SameWeightOrder`, `IsOrdinal`, and
  `growingTreeMWMFracAlg_isCompetitive`.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section Witnesses

private theorem fourEdgeGrowingTree_valid :
    IsGrowingTreeArrival [s((0 : Fin 5), 1), s(0, 2), s(1, 3), s(2, 4)] := by
  have h1 : IsGrowingTreeArrival [s((0 : Fin 5), 1)] :=
    IsGrowingTreeArrival.singleton (by decide)
  have h2 := h1.append_singleton (u := (0 : Fin 5)) (v := 2) (by decide)
    (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
      simp [mem_activeVerts_iff]⟩)
  have h3 := h2.append_singleton (u := (1 : Fin 5)) (v := 3) (by decide)
    (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
      simp [mem_activeVerts_iff]⟩)
  exact h3.append_singleton (u := (2 : Fin 5)) (v := 4) (by decide)
    (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 2), by simp, by simp⟩, by
      simp [mem_activeVerts_iff]⟩)

/-- Concrete 4-edge growing tree on `Fin 5` with a 2-edge integral matching `{s(1, 3), s(2, 4)}`,
witnessing non-vacuity of `IsGrowingTreeArrival`, `IsEdgeMatching`, and Theorem 1's `2/3`
fractional competitiveness (`fracCard ≥ 4/3`). -/
theorem witness_growingTree_mcm :
    ∃ (L : List (Sym2 (Fin 5))) (M : Finset (Sym2 (Fin 5))),
      L.length = 4 ∧
      IsGrowingTreeArrival L ∧
      IsEdgeMatching L M ∧
      M.card = 2 ∧
      (4 / 3 : ℝ) ≤ fracCard L (growingTreeMCMFracAlg.frac L) := by
  let L : List (Sym2 (Fin 5)) := [s(0, 1), s(0, 2), s(1, 3), s(2, 4)]
  let M : Finset (Sym2 (Fin 5)) := {s(1, 3), s(2, 4)}
  have h4 : IsGrowingTreeArrival L := fourEdgeGrowingTree_valid
  have hmem : ∀ e ∈ M, e ∈ L := fun e he ↦ by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [L]
  have hM : IsEdgeMatching L M := by
    refine ⟨hmem, fun e he ↦ h4.simple.not_isDiag e (hmem e he),
      fun e₁ h1 e₂ h2 hne w hw1 hw2 ↦ ?_⟩
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hne rfl
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · exact hne rfl
  have hcard : M.card = 2 := Finset.card_pair (by decide)
  have hcomp := (FracOnlineAlg.isCompetitive_iff.mp
    (growingTreeMCMFracAlg_isCompetitive (V := Fin 5))) L h4 M hM
  rw [hcard] at hcomp
  exact ⟨L, M, rfl, h4, hM, hcard, by linarith⟩

/-- Concrete 8-edge forest on `Fin 9` exhibiting a genuine `IsNonTrivialMerge` of two multi-edge
trees and a 3-edge integral matching `{s(0, 1), s(3, 4), s(5, 6)}`, witnessing non-vacuity of
`IsForestArrival`, `IsNonTrivialMerge`, `ForestMCMInv`, and Lemma `lem_frac5/8` (`≥ 15/8`). -/
theorem witness_forest_nonTrivialMerge :
    ∃ (L₆ : List (Sym2 (Fin 9))) (L₈ : List (Sym2 (Fin 9))) (M : Finset (Sym2 (Fin 9))),
      L₈ = L₆ ++ [s(4, 5), s(4, 8)] ∧
      L₈.length = 8 ∧
      IsForestArrival L₈ ∧
      IsNonTrivialMerge L₆ 4 5 ∧
      IsEdgeMatching L₈ M ∧
      M.card = 3 ∧
      (15 / 8 : ℝ) ≤ fracCard L₈ (forestMCMFracAlg.frac L₈) := by
  let L₆ : List (Sym2 (Fin 9)) := [s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6), s(5, 7)]
  let L₈ : List (Sym2 (Fin 9)) := L₆ ++ [s(4, 5), s(4, 8)]
  let M : Finset (Sym2 (Fin 9)) := {s(0, 1), s(3, 4), s(5, 6)}
  have htree : IsGrowingTreeArrival
      [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(4, 5), s(5, 6), s(5, 7), s(4, 8)] := by
    have h1 : IsGrowingTreeArrival [s((0 : Fin 9), 1)] :=
      IsGrowingTreeArrival.singleton (by decide)
    have h2 := h1.append_singleton (u := (0 : Fin 9)) (v := 2) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h3 := h2.append_singleton (u := (0 : Fin 9)) (v := 3) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h4 := h3.append_singleton (u := (3 : Fin 9)) (v := 4) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 3), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h5 := h4.append_singleton (u := (4 : Fin 9)) (v := 5) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(3, 4), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h6 := h5.append_singleton (u := (5 : Fin 9)) (v := 6) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(4, 5), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h7 := h6.append_singleton (u := (5 : Fin 9)) (v := 7) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(4, 5), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    exact h7.append_singleton (u := (4 : Fin 9)) (v := 8) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(3, 4), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
  have hperm : L₈.Perm
      [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(4, 5), s(5, 6), s(5, 7), s(4, 8)] := by
    dsimp only [L₈, L₆]
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    have hsw1 : [s((5 : Fin 9), 6), s(5, 7), s(4, 5), s(4, 8)].Perm
        [s(5, 6), s(4, 5), s(5, 7), s(4, 8)] :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    have hsw2 : [s((5 : Fin 9), 6), s(4, 5), s(5, 7), s(4, 8)].Perm
        [s(4, 5), s(5, 6), s(5, 7), s(4, 8)] :=
      List.Perm.swap _ _ _
    exact hsw1.trans hsw2
  have hF8 : IsForestArrival L₈ := by
    have hf := htree.isForestArrival
    exact ⟨⟨hperm.nodup_iff.mpr hf.simple.nodup,
      fun e he ↦ hf.simple.not_isDiag e (hperm.subset he)⟩,
      hf.acyclic.anti (graphOfEdges_mono hperm.subset)⟩
  have hntm : IsNonTrivialMerge L₆ 4 5 := by
    refine ⟨mem_activeVerts_iff.mpr ⟨s(3, 4), by simp [L₆], by simp⟩,
      mem_activeVerts_iff.mpr ⟨s(5, 6), by simp [L₆], by simp⟩, ?_, ?_⟩
    · rintro ⟨e, h4e, hi⟩
      have he34 : e = s(3, 4) := by
        have hm := hi.mem
        simp only [L₆, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · simp at h4e
        · simp at h4e
        · simp at h4e
        · rfl
        · simp at h4e
        · simp at h4e
      subst he34
      exact hi.disjoint_other s(0, 3) (by simp [L₆]) (by decide) 3 (by simp) (by simp)
    · rintro ⟨e, h5e, hi⟩
      have hm := hi.mem
      simp only [L₆, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at h5e
      · simp at h5e
      · simp at h5e
      · simp at h5e
      · exact hi.disjoint_other s(5, 7) (by simp [L₆]) (by decide) 5 (by simp) (by simp)
      · exact hi.disjoint_other s(5, 6) (by simp [L₆]) (by decide) 5 (by simp) (by simp)
  have hmem : ∀ e ∈ M, e ∈ L₈ := fun e he ↦ by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [L₈, L₆]
  have hM : IsEdgeMatching L₈ M := by
    refine ⟨hmem, fun e he ↦ hF8.simple.not_isDiag e (hmem e he),
      fun e₁ h1 e₂ h2 hne w hw1 hw2 ↦ ?_⟩
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact hne rfl
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · exact hne rfl
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · exact hne rfl
  have hcard : M.card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hcomp := (FracOnlineAlg.isCompetitive_iff.mp
    (forestMCMFracAlg_isCompetitive (V := Fin 9))) L₈ hF8 M hM
  rw [hcard] at hcomp
  exact ⟨L₆, L₈, M, rfl, rfl, hF8, hntm, hM, hcard, by linarith⟩

/-- Concrete 4-edge weighted growing-tree instances on `Fin 5` with strictly ordered distinct
positive weights (`[1, 2, 3, 4]` vs. `[1, 10, 100, 1000]`), witnessing non-vacuity of
`IsWeightedGrowingTreeArrival`, `SameWeightOrder`, `IsOrdinal`, and `1/2`-competitiveness of
`growingTreeMWMFracAlg`. -/
theorem witness_weighted_growingTree_ordinal :
    ∃ L₁ L₂ : List (Sym2 (Fin 5) × ℝ),
      L₁.length = 4 ∧
      IsWeightedGrowingTreeArrival L₁ ∧
      IsWeightedGrowingTreeArrival L₂ ∧
      SameWeightOrder L₁ L₂ ∧
      L₁ ≠ L₂ ∧
      (growingTreeMWMFracAlg (V := Fin 5)).frac L₁ =
        (growingTreeMWMFracAlg (V := Fin 5)).frac L₂ ∧
      (7 / 2 : ℝ) ≤ fracWeight L₁ ((growingTreeMWMFracAlg (V := Fin 5)).frac L₁) := by
  let L₁ : List (Sym2 (Fin 5) × ℝ) :=
    [(s(0, 1), 1), (s(0, 2), 2), (s(1, 3), 3), (s(2, 4), 4)]
  let L₂ : List (Sym2 (Fin 5) × ℝ) :=
    [(s(0, 1), 1), (s(0, 2), 10), (s(1, 3), 100), (s(2, 4), 1000)]
  have hE1 : arrivalEdges L₁ = [s((0 : Fin 5), 1), s(0, 2), s(1, 3), s(2, 4)] := by
    simp [L₁, arrivalEdges_eq_map]
  have hE2 : arrivalEdges L₂ = [s((0 : Fin 5), 1), s(0, 2), s(1, 3), s(2, 4)] := by
    simp [L₂, arrivalEdges_eq_map]
  have h1 : IsWeightedGrowingTreeArrival L₁ :=
    ⟨hE1 ▸ fourEdgeGrowingTree_valid, fun p hp ↦ by
      simp only [L₁, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num⟩
  have h2 : IsWeightedGrowingTreeArrival L₂ :=
    ⟨hE2 ▸ fourEdgeGrowingTree_valid, fun p hp ↦ by
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hord : SameWeightOrder L₁ L₂ := by
    refine ⟨hE1.trans hE2.symm, fun i j hi1 hj1 _ _ ↦ ?_⟩
    simp only [L₁, List.length_cons, List.length_nil] at hi1 hj1
    interval_cases i <;> interval_cases j <;> simp [L₁, L₂] <;> norm_num
  have hne : L₁ ≠ L₂ := by
    intro h
    have h2nd := congrArg (fun l ↦ (l[1]?.map Prod.snd)) h
    simp [L₁, L₂] at h2nd
  have hfrac_eq : (growingTreeMWMFracAlg (V := Fin 5)).frac L₁ =
      (growingTreeMWMFracAlg (V := Fin 5)).frac L₂ :=
    (WeightedFracOnlineAlg.isOrdinal_iff.mp (growingTreeMWMFracAlg_isOrdinal (V := Fin 5)))
      L₁ L₂ h1 h2 hord
  let M : Finset (Sym2 (Fin 5)) := {s(1, 3), s(2, 4)}
  have hmem : ∀ e ∈ M, e ∈ arrivalEdges L₁ := fun e he ↦ by
    rw [hE1]
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  have hM : IsEdgeMatching (arrivalEdges L₁) M := by
    refine ⟨hmem, fun e he ↦ h1.growingTree.simple.not_isDiag e (hmem e he),
      fun e₁ h1' e₂ h2' hne' w hw1 hw2 ↦ ?_⟩
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact hne' rfl
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · rw [Sym2.mem_iff] at hw1 hw2; rcases hw1 with rfl | rfl <;> simp at hw2
    · exact hne' rfl
  have hcomp := (WeightedFracOnlineAlg.isCompetitive_iff.mp
    (growingTreeMWMFracAlg_isCompetitive (V := Fin 5))) L₁ h1 M hM
  have hmw : matchingWeight L₁ M = 7 := by
    rw [matchingWeight_eq_sum, Finset.sum_pair (by decide)]
    have hw13 : edgeWeight L₁ s(1, 3) = 3 :=
      edgeWeight_eq_of_mem h1.growingTree.simple.nodup (by simp [L₁])
    have hw24 : edgeWeight L₁ s(2, 4) = 4 :=
      edgeWeight_eq_of_mem h1.growingTree.simple.nodup (by simp [L₁])
    rw [hw13, hw24]; norm_num
  rw [hmw] at hcomp
  exact ⟨L₁, L₂, rfl, h1, h2, hord, hne, hfrac_eq, by linarith⟩

end Witnesses

end Papers.arxiv_2410_21727

end
