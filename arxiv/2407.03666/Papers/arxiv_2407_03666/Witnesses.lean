module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.OnlineGeometryToBST
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity Witnesses

This module constructs concrete, non-degenerate, intended-domain witnesses (`n = 3` and `n = 4`)
showing that the hypotheses of all headline theorems in `Papers.arxiv_2407_03666` are jointly
satisfiable and non-vacuous, including:

- A concrete 4-node ordered BST `witnessBST4` and its non-monotone preorder permutation
  `witnessPerm4 = [2, 0, 1, 3]` witnessing Theorems 1, 2, 3, and 4 and Corollaries 1 and 4
  (`IsPermutationInitialTree`, `I_p ≠ I_f`, `IsPreorderSeq`, `IsPreorderInitialTree`).
- A concrete non-preorder permutation `witnessNonPreorder4 = [1, 2, 0, 3]` containing the
  `(2, 3, 1)` pattern, demonstrating non-triviality of `IsPreorderSeq`.
- A concrete `n = 3` sequential search witness for Corollary 2 (`cor:samecost1`) proving
  `optArboralCost (seqPoints id) = greedyCost (flatInit Finset.univ) id = 5`, together with
  `greedyCost (mirrorSet (seqPoints id)) id = 5`.
- Concrete instantiation of Lemma 1 (`lem:bsttogeometry`, `onlineBSTOfGeom_cost_equiv_perm`,
  `greedyOnlineBST_cost_equiv_perm`) on `greedyOnlineGeomAlg 4`, `witnessBST4`, and `witnessPerm4`.

## Main definitions

- `witnessBST4`: a concrete 4-key ordered BST with both left and right subtrees.
- `witnessPerm4`: the preorder permutation `[2, 0, 1, 3] : Equiv.Perm (Fin 4)` of `witnessBST4`.
- `witnessNonPreorder4`: the permutation `[1, 2, 0, 3] : Equiv.Perm (Fin 4)` containing `(2, 3, 1)`.

## Main results

- `witness_preorder_and_nonFlat_permInitialTree`: joint witness for Theorems 1–4 and
  Corollaries 1 & 4.
- `witness_not_isPreorderSeq`: `witnessNonPreorder4` is not a preorder sequence.
- `witness_cor_samecost1_n3`: joint witness for Corollary 2 (`cor:samecost1`) at `n = 3` with
  exact cost `5`.
- `witness_lem_bsttogeometry_n4`: joint witness for Lemma 1 (`lem:bsttogeometry`) at `n = 4`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

/-- Concrete 4-key ordered BST with root `2`, left subtree `(0, nil, 1)`, and right leaf `3`. -/
@[expose]
public def witnessBST4 : BinaryTree (Fin 4) :=
  .node 2 (.node 0 .nil (.node 1 .nil .nil)) (.node 3 .nil .nil)

/-- Concrete preorder permutation `[2, 0, 1, 3]` of `Fin 4`. -/
@[expose]
public def witnessPerm4 : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Concrete permutation `[1, 2, 0, 3]` of `Fin 4` containing the `(2, 3, 1)` pattern. -/
@[expose]
public def witnessNonPreorder4 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `witnessBST4` is an `Ordered` BST containing all keys of `Fin 4`. -/
public theorem witnessBST4_ordered :
    Ordered witnessBST4 ∧ elements witnessBST4 = Finset.univ := by
  refine ⟨?_, ?_⟩
  · simp only [witnessBST4, Ordered, elements]
    refine ⟨⟨trivial, ⟨trivial, trivial, by decide, by decide⟩, by decide, ?_⟩,
      ⟨trivial, trivial, by decide, by decide⟩, ?_, ?_⟩
    · intro x hx
      have : x = 1 := by simpa using hx
      subst this; decide
    · intro x hx
      have : x = 0 ∨ x = 1 := by simpa [Finset.mem_insert, Finset.mem_union] using hx
      rcases this with rfl | rfl <;> decide
    · intro x hx
      have : x = 3 := by simpa using hx
      subst this; decide
  · ext x
    fin_cases x <;> simp [witnessBST4, elements]

/-- `witnessPerm4` is the preorder traversal of `witnessBST4`, hence a preorder sequence. -/
public theorem witnessPerm4_isPreorderSeq : IsPreorderSeq witnessPerm4 := by
  rw [isPreorderSeq_iff]
  refine ⟨witnessBST4, witnessBST4_ordered.1, witnessBST4_ordered.2, ?_⟩
  decide

/-- `witnessNonPreorder4` contains the `(2, 3, 1)` pattern and is therefore not a preorder
sequence. -/
public theorem witness_not_isPreorderSeq : ¬ IsPreorderSeq witnessNonPreorder4 := by
  rw [isPreorderSeq_iff_avoids_231, avoids_pattern231_iff]
  intro h
  exact h 0 1 2 (by decide) (by decide) ⟨by decide, by decide⟩

/-- Joint non-degenerate witness (`n = 4`) for Theorems 1, 2, 3, and 4 and Corollaries 1 and 4:
`permInitialTree witnessPerm4` is a non-flat preorder permutation initial tree whose `Greedy` cost
matches `flatInit Finset.univ` and is at most `16`. -/
public theorem witness_preorder_and_nonFlat_permInitialTree :
    IsPermutationInitialTree (permInitialTree witnessPerm4) ∧
    permInitialTree witnessPerm4 ≠ flatInit Finset.univ ∧
    IsPreorderInitialTree (permInitialTree witnessPerm4) ∧
    IsPreorderSeq witnessPerm4 ∧
    greedyCost (permInitialTree witnessPerm4) (fun i => witnessPerm4 i) =
      greedyCost (flatInit Finset.univ) (fun i => witnessPerm4 i) ∧
    greedyCost (permInitialTree witnessPerm4) (fun i => witnessPerm4 i) ≤ 16 := by
  refine ⟨isPermutationInitialTree_permInitialTree witnessPerm4,
    permInitialTree_ne_flatInit (by decide : 2 ≤ 4) witnessPerm4,
    (isPreorderInitialTree_iff witnessPerm4).mpr witnessPerm4_isPreorderSeq,
    witnessPerm4_isPreorderSeq,
    greedyCost_mirror_eq_flat witnessPerm4,
    greedyCost_mirror_le_of_isPreorderSeq witnessPerm4 witnessPerm4_isPreorderSeq⟩

/-- Concrete `n = 3` joint non-vacuity witness for Corollary 2 (`cor:samecost1`): on the ascending
search sequence `S = id : Fin 3 → Fin 3`, both `optArboralCost (seqPoints id)` and
`greedyCost (flatInit Finset.univ) id` equal `5`, and hence
`greedyCost (mirrorSet (seqPoints id)) id = 5`. -/
public theorem witness_cor_samecost1_n3 :
    optArboralCost (seqPoints (id : Fin 3 → Fin 3)) =
      greedyCost (flatInit Finset.univ) (id : Fin 3 → Fin 3) ∧
    greedyCost (mirrorSet (seqPoints (id : Fin 3 → Fin 3))) (id : Fin 3 → Fin 3) = 5 ∧
    optArboralCost (seqPoints (id : Fin 3 → Fin 3)) = 5 := by
  let S : Fin 3 → Fin 3 := id
  have hcost_empty : greedyCost emptyInit S = 5 := by
    have h0 : greedyTouchedAt emptyInit S 0 = ∅ := by
      ext x
      simp [mem_greedyTouchedAt]
    have hstate1 : greedyStateAux emptyInit S 1 (by decide) =
        ({⟨0, 1⟩} : Finset (GridPoint (Fin 3))) := by
      ext p
      rw [mem_greedyStateAux_succ_iff]
      have h0' : greedyTouchedAt emptyInit S ⟨0, by decide⟩ = ∅ := h0
      rw [h0', greedyStateAux_zero]
      simp [S]
    have h1 : greedyTouchedAt emptyInit S 1 = {0} := by
      ext x
      rw [mem_greedyTouchedAt]
      have h1val : (1 : Fin 3).val = 1 := rfl
      simp only [h1val, hstate1, Finset.mem_singleton]
      constructor
      · rintro ⟨_, z, rfl, rfl, _, _⟩
        rfl
      · rintro rfl
        refine ⟨by decide, ⟨0, 1⟩, rfl, rfl, by decide, ?_⟩
        rintro (hk | ht | ⟨r, hr, _, hrne2, _⟩)
        · exact absurd hk (by decide)
        · exact absurd ht (by decide)
        · exact hrne2 (Finset.mem_singleton.mp hr)
    have h2 : greedyTouchedAt emptyInit S 2 = {1} := by
      have hstate2 : greedyStateAux emptyInit S 2 (by decide) =
          ({⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩} : Finset (GridPoint (Fin 3))) := by
        ext p
        rw [mem_greedyStateAux_succ_iff]
        have h1' : greedyTouchedAt emptyInit S ⟨1, by decide⟩ = {0} := h1
        rw [h1', hstate1]
        simp only [Finset.mem_singleton, Finset.mem_insert, S]
        constructor
        · rintro (rfl | rfl | ⟨ht, hk⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (GridPoint.ext hk ht))
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      ext x
      rw [mem_greedyTouchedAt]
      have h2val : (2 : Fin 3).val = 2 := rfl
      simp only [h2val, hstate2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, z, rfl | rfl | rfl, rfl, _, hunsat⟩
        · exfalso
          apply hunsat
          refine Or.inr (Or.inr ⟨⟨0, 2⟩, by simp, by simp [S], by simp, ?_⟩)
          rw [inRect_iff]; simp [S]
        · rfl
        · exfalso
          apply hunsat
          refine Or.inr (Or.inr ⟨⟨1, 2⟩, by simp, by simp [S], by simp, ?_⟩)
          rw [inRect_iff]; simp [S]
      · rintro rfl
        refine ⟨by decide, ⟨1, 2⟩, Or.inr (Or.inl rfl), rfl, by decide, ?_⟩
        rintro (hk | ht | ⟨r, hr, _, hrne2, hrin⟩)
        · exact absurd hk (by decide)
        · exact absurd ht (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · have := hrin.1; simp [S] at this
          · exact hrne2 rfl
          · have := hrin.1; simp [S] at this
    rw [greedyCost_eq_add_sum, Fin.sum_univ_three, h0, h1, h2]
    simp
  have hcost_flat : greedyCost (flatInit Finset.univ) S = 5 := by
    rw [greedyCost_flatInit_eq_emptyInit Finset.univ S (fun _ => Finset.mem_univ _), hcost_empty]
  have hopt_le : optArboralCost (seqPoints S) ≤ 5 := by
    have hcard : (greedyPoints emptyInit S).card = 5 := by
      have hpos := greedyCost_eq_card_pos (fun p hp => absurd hp (notMem_emptyInit p)) S
      have hfilt : (greedyPoints emptyInit S).filter (fun p => 0 < p.time) =
          greedyPoints emptyInit S := by
        rw [Finset.filter_eq_self]
        intro p hp
        rw [greedyPoints_eq_stateAux] at hp
        have h1 : ∀ (k : ℕ) (hk : k ≤ 3) (q : GridPoint (Fin 3)),
            q ∈ greedyStateAux emptyInit S k hk → 0 < q.time := by
          intro k
          induction k with
          | zero =>
            intro _ q hq
            rw [greedyStateAux_zero] at hq
            exact absurd hq (notMem_emptyInit q)
          | succ k ih =>
            intro hk q hq
            rcases mem_greedyStateAux_succ_iff.mp hq with rfl | hprev | ⟨ht, _⟩
            · dsimp only; omega
            · exact ih (Nat.le_of_succ_le hk) q hprev
            · omega
        exact h1 3 le_rfl p hp
      rw [hfilt] at hpos
      omega
    rw [← hcard]
    exact optArboralCost_le (seqPoints_subset_greedyPoints emptyInit S)
      (isArborallySatisfied_greedyPoints (fun p hp => absurd hp (notMem_emptyInit p))
        isArborallySatisfied_emptyInit S)
  have hopt_ge : 5 ≤ optArboralCost (seqPoints S) := by
    obtain ⟨Y, hsub, hsat, hcard⟩ := optArboralCost_attained (seqPoints S)
    rw [← hcard]
    have hp0 : (⟨0, 1⟩ : GridPoint (Fin 3)) ∈ seqPoints S :=
      mem_seqPoints.mpr ⟨0, rfl⟩
    have hp1 : (⟨1, 2⟩ : GridPoint (Fin 3)) ∈ seqPoints S :=
      mem_seqPoints.mpr ⟨1, rfl⟩
    have hp2 : (⟨2, 3⟩ : GridPoint (Fin 3)) ∈ seqPoints S :=
      mem_seqPoints.mpr ⟨2, rfl⟩
    have hsat01 := (isArborallySatisfied_iff Y).mp hsat ⟨0, 1⟩ (hsub hp0) ⟨1, 2⟩ (hsub hp1)
    have hsat12 := (isArborallySatisfied_iff Y).mp hsat ⟨1, 2⟩ (hsub hp1) ⟨2, 3⟩ (hsub hp2)
    obtain ⟨r₁, hr₁Y, hr₁ne0, hr₁ne1, hr₁in⟩ :
        ∃ r₁ ∈ Y, r₁ ≠ ⟨0, 1⟩ ∧ r₁ ≠ ⟨1, 2⟩ ∧ InRect ⟨0, 1⟩ ⟨1, 2⟩ r₁ := by
      rcases hsat01 with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    obtain ⟨r₂, hr₂Y, hr₂ne1, hr₂ne2, hr₂in⟩ :
        ∃ r₂ ∈ Y, r₂ ≠ ⟨1, 2⟩ ∧ r₂ ≠ ⟨2, 3⟩ ∧ InRect ⟨1, 2⟩ ⟨2, 3⟩ r₂ := by
      rcases hsat12 with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    have hr₁_not_seq : r₁ ∉ seqPoints S := by
      intro hmem
      rcases mem_seqPoints.mp hmem with ⟨i, hi⟩
      rcases hr₁in with ⟨h1, h2, h3, h4⟩
      fin_cases i
      · exact hr₁ne0 hi.symm
      · exact hr₁ne1 hi.symm
      · have hk : r₁.key = 2 := by rw [← hi]; rfl
        rw [hk] at h2
        exact absurd h2 (by decide)
    have hr₂_not_seq : r₂ ∉ seqPoints S := by
      intro hmem
      rcases mem_seqPoints.mp hmem with ⟨i, hi⟩
      rcases hr₂in with ⟨h1, h2, h3, h4⟩
      fin_cases i
      · have hk : r₂.key = 0 := by rw [← hi]; rfl
        rw [hk] at h1
        exact absurd h1 (by decide)
      · exact hr₂ne1 hi.symm
      · exact hr₂ne2 hi.symm
    have hr12_ne : r₁ ≠ r₂ := by
      intro heq
      subst heq
      rcases hr₁in with ⟨_, h2, _, h4⟩
      rcases hr₂in with ⟨h1, _, h3, _⟩
      have hk : r₁.key = 1 := le_antisymm h2 h1
      have ht : r₁.time = 2 := le_antisymm h4 h3
      exact hr₁ne1 (GridPoint.ext hk ht)
    have hsub5 : insert r₁ (insert r₂ (seqPoints S)) ⊆ Y := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hr₁Y
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · exact hr₂Y
        · exact hsub hp''
    have hcard5 : (insert r₁ (insert r₂ (seqPoints S))).card = 5 := by
      rw [Finset.card_insert_of_notMem (by
            simp [Finset.mem_insert, hr12_ne, hr₁_not_seq]),
        Finset.card_insert_of_notMem hr₂_not_seq, card_seqPoints]
    calc
      5 = (insert r₁ (insert r₂ (seqPoints S))).card := hcard5.symm
      _ ≤ Y.card := Finset.card_le_card hsub5
  have hopt_eq : optArboralCost (seqPoints S) = 5 := le_antisymm hopt_le hopt_ge
  have hopt_eq_flat : optArboralCost (seqPoints S) = greedyCost (flatInit Finset.univ) S :=
    hopt_eq.trans hcost_flat.symm
  have hmir := greedyCost_mirror_eq_opt_of_flat_eq_opt Finset.univ S
    (fun _ => Finset.mem_univ _) hopt_eq_flat
  exact ⟨hopt_eq_flat, hmir.trans hopt_eq, hopt_eq⟩

/-- Concrete `n = 4` joint non-vacuity witness for Lemma 1 (`lem:bsttogeometry`): applying
`greedyOnlineBST 4` (`onlineBSTOfGeom (greedyOnlineGeomAlg 4)`) to the valid 4-key initial BST
`witnessBST4` and preorder permutation `witnessPerm4` satisfies the exact constant-factor cost
equivalence and linear upper bound. -/
public theorem witness_lem_bsttogeometry_n4 :
    greedyCost (flatInit Finset.univ) (fun i => witnessPerm4 i) ≤
      (greedyOnlineBST 4).cost witnessBST4 (fun i => witnessPerm4 i) ∧
    (greedyOnlineBST 4).cost witnessBST4 (fun i => witnessPerm4 i) ≤
      4849 * greedyCost (flatInit Finset.univ) (fun i => witnessPerm4 i) ∧
    (greedyOnlineBST 4).cost witnessBST4 (fun i => witnessPerm4 i) ≤ 4849 * 16 := by
  have h := greedyOnlineBST_cost_equiv_perm witnessBST4_ordered.1 witnessBST4_ordered.2 witnessPerm4
  have hlin := greedyCost_flatInit_le_of_isPreorderSeq witnessPerm4 witnessPerm4_isPreorderSeq
  exact ⟨h.1, h.2, h.2.trans (Nat.mul_le_mul_left 4849 hlin)⟩

end Papers.arxiv_2407_03666
