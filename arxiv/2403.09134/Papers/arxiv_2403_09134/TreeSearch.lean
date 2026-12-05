module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.TransversalTree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TreeSearch, Random Tree-Edge Orderings, and Survival Probabilities

This module formalizes Subsection 3.2 (`sections/transversal-tree.tex`), Subsection 4.1 and
`path-pessim` (`sections/monotone.tex`), and `lemma:double-marking-weight`
(`sections/non-monotone.tex`) of `arXiv:2403.09134`.

## Main definitions

* `Papers.arxiv_2403_09134.EdgeOrdering`, `treeSearch`, `leavesVisited`: dependent product of
  local child-edge permutations and pruned `TreeSearch` enumeration.
* `Papers.arxiv_2403_09134.survivalProb`, `edgeSurvivalProb`, `treeSurvivalVal`,
  `expectedLeavesVisited`: exact survival probabilities under the uniform random edge ordering.
* `Papers.arxiv_2403_09134.singleMarkedSurvivalVal`, `doubleMarkedSurvivalVal`: pessimistic
  `λ`-marking survival values `σ'(T)` and `σ''(T)`.

## Main results

* `Papers.arxiv_2403_09134.treeSearch_outputs_minTransversals_once`: Fact
  (`sections/transversal-tree.tex:252-256`).
* `Papers.arxiv_2403_09134.expectedLeavesVisited_eq_treeSurvivalVal`,
  `numMinTransversals_le_treeSurvivalVal`: Fact `fact:ntrans-tree` (`sections/monotone.tex:50-60`).
* `Papers.arxiv_2403_09134.edgeSurvivalProb_eq`: Fact (`sections/monotone.tex:90-92`).
* `Papers.arxiv_2403_09134.survivalProb_eq_prod`: Fact `fact:path-prob`
  (`sections/monotone.tex:101-115`).
* `Papers.arxiv_2403_09134.survivalProb_le_lam_pow_weight` (`path-pessim`) and
  `survivalProb_le_lam_pow_doubleWeight` (`lemma:double-marking-weight`).
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib.Logic.PL Finset

/-! ### Tree-edge orderings, `TreeSearch`, and exact survival probabilities -/

section TreeSearchAndProb

universe u
variable {X : Type u}

/-- A tree-edge ordering `π` assigns a left-to-right permutation of child indices at every internal
node of `T` (`sections/transversal-tree.tex:39, 43-44`). -/
inductive EdgeOrdering {X : Type u} : LTree X → Type u where
  | leaf (b : Bool) : EdgeOrdering (.leaf b)
  | node {cs : List (X × LTree X)}
      (perm : Equiv.Perm (Fin cs.length))
      (children : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2) :
      EdgeOrdering (.node cs)

/-- Equivalence between `EdgeOrdering (.leaf b)` and `PUnit`. -/
def edgeOrderingLeafEquiv (b : Bool) : EdgeOrdering (X := X) (.leaf b) ≃ PUnit.{u + 1} where
  toFun
    | .leaf _ => PUnit.unit
  invFun _ := .leaf b
  left_inv
    | .leaf _ => rfl
  right_inv
    | PUnit.unit => rfl

/-- Equivalence between `EdgeOrdering (.node cs)` and the product of root permutation and child
orderings. -/
@[expose] def edgeOrderingNodeEquiv (cs : List (X × LTree X)) :
    EdgeOrdering (.node cs) ≃
      Equiv.Perm (Fin cs.length) × (∀ i : Fin cs.length, EdgeOrdering (cs.get i).2) where
  toFun
    | .node σ subπ => (σ, subπ)
  invFun p := .node p.1 p.2
  left_inv
    | .node _ _ => rfl
  right_inv _ := rfl

theorem edgeOrderingNodeEquiv_apply (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2) :
    edgeOrderingNodeEquiv cs (.node σ subπ) = (σ, subπ) := rfl

theorem edgeOrderingNodeEquiv_symm_apply (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2) :
    (edgeOrderingNodeEquiv cs).symm (σ, subπ) = .node σ subπ := rfl

/-- `EdgeOrdering T` is finite (product of symmetric groups over all internal nodes of `T`). -/
noncomputable def instFintypeEdgeOrderingAux : (T : LTree X) → Fintype (EdgeOrdering T)
  | .leaf b => Fintype.ofEquiv PUnit.{u + 1} (edgeOrderingLeafEquiv b).symm
  | .node cs =>
    let _ : ∀ i : Fin cs.length, Fintype (EdgeOrdering (cs.get i).2) :=
      fun i ↦ instFintypeEdgeOrderingAux (cs.get i).2
    Fintype.ofEquiv
      (Equiv.Perm (Fin cs.length) × ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2)
      (edgeOrderingNodeEquiv cs).symm
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

noncomputable instance instFintypeEdgeOrdering (T : LTree X) : Fintype (EdgeOrdering T) :=
  instFintypeEdgeOrderingAux T

/-- Every `LTree X` admits at least one tree-edge ordering (the identity at every node). -/
def defaultEdgeOrdering : (T : LTree X) → EdgeOrdering T
  | .leaf b => .leaf b
  | .node cs => .node (Equiv.refl _) fun i ↦ defaultEdgeOrdering (cs.get i).2
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

instance instNonemptyEdgeOrdering (T : LTree X) : Nonempty (EdgeOrdering T) :=
  ⟨defaultEdgeOrdering T⟩

theorem card_edgeOrdering_pos (T : LTree X) : 0 < Fintype.card (EdgeOrdering T) :=
  Fintype.card_pos

/-- Labels of child edges of `cs` appearing strictly to the left of child `i` under permutation
`σ`. -/
@[expose] def leftLabels [DecidableEq X] (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (i : Fin cs.length) : Finset X :=
  (Finset.univ.filter fun j : Fin cs.length ↦ σ j < σ i).image fun j ↦ (cs.get j).1

theorem mem_leftLabels [DecidableEq X] {cs : List (X × LTree X)}
    {σ : Equiv.Perm (Fin cs.length)} {i : Fin cs.length} {x : X} :
    x ∈ leftLabels cs σ i ↔ ∃ j : Fin cs.length, σ j < σ i ∧ (cs.get j).1 = x := by
  simp [leftLabels]

/-- Number of leaves visited by `TreeSearch` on `T` under ordering `π` given the set `forbidden`
of labels appearing to the left of the path from root (`sections/transversal-tree.tex:237-250`). -/
def leavesVisitedAux [DecidableEq X] : (T : LTree X) → EdgeOrdering T → Finset X → ℕ
  | .leaf _, .leaf _, _ => 1
  | .node cs, .node σ subπ, forbidden =>
    ∑ i : Fin cs.length,
      if (cs.get i).1 ∈ forbidden then 0
      else leavesVisitedAux (cs.get i).2 (subπ i) (forbidden ∪ leftLabels cs σ i)
termination_by T _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

theorem leavesVisitedAux_leaf [DecidableEq X] (b : Bool) (forbidden : Finset X) :
    leavesVisitedAux (.leaf b) (.leaf b) forbidden = 1 := by
  rw [leavesVisitedAux]

theorem leavesVisitedAux_node [DecidableEq X] (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2)
    (forbidden : Finset X) :
    leavesVisitedAux (.node cs) (.node σ subπ) forbidden =
      ∑ i : Fin cs.length,
        if (cs.get i).1 ∈ forbidden then 0
        else leavesVisitedAux (cs.get i).2 (subπ i) (forbidden ∪ leftLabels cs σ i) := by
  rw [leavesVisitedAux]

/-- Total number of leaves visited by `TreeSearch` starting at the root. -/
@[expose] def leavesVisited [DecidableEq X] (T : LTree X) (π : EdgeOrdering T) : ℕ :=
  leavesVisitedAux T π ∅

theorem leavesVisited_eq [DecidableEq X] (T : LTree X) (π : EdgeOrdering T) :
    leavesVisited T π = leavesVisitedAux T π ∅ := rfl

/-- Pruned `TreeSearch` enumeration algorithm (`sections/transversal-tree.tex:228-250`):
returns the list of leaf transversal sets encountered during the pruned left-to-right traversal. -/
def treeSearchAux [DecidableEq X] (F : CNF X) :
    (T : LTree X) → EdgeOrdering T → Finset X → Finset X → List (Finset X)
  | .leaf false, .leaf _, _, pathVars =>
    if F.eval (assignmentOfFinset pathVars) = true then [pathVars] else []
  | .leaf true, .leaf _, _, _ => []
  | .node cs, .node σ subπ, forbidden, pathVars =>
    ((List.finRange cs.length).map fun r ↦ σ.symm r).flatMap fun i ↦
      if (cs.get i).1 ∈ forbidden then []
      else treeSearchAux F (cs.get i).2 (subπ i)
        (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)
termination_by T _ _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

theorem treeSearchAux_leaf_false [DecidableEq X] (F : CNF X) (forbidden pathVars : Finset X) :
    treeSearchAux F (.leaf false) (.leaf false) forbidden pathVars =
      if F.eval (assignmentOfFinset pathVars) = true then [pathVars] else [] := by
  rw [treeSearchAux]

theorem treeSearchAux_leaf_true [DecidableEq X] (F : CNF X) (forbidden pathVars : Finset X) :
    treeSearchAux F (.leaf true) (.leaf true) forbidden pathVars = [] := by
  rw [treeSearchAux]

theorem treeSearchAux_node [DecidableEq X] (F : CNF X) (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2)
    (forbidden pathVars : Finset X) :
    treeSearchAux F (.node cs) (.node σ subπ) forbidden pathVars =
      ((List.finRange cs.length).map fun r ↦ σ.symm r).flatMap fun i ↦
        if (cs.get i).1 ∈ forbidden then []
        else treeSearchAux F (cs.get i).2 (subπ i)
          (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars) := by
  rw [treeSearchAux]

/-- Top-level `TreeSearch` call starting from the root of `T`. -/
@[expose] def treeSearch [DecidableEq X] (F : CNF X) (T : LTree X) (π : EdgeOrdering T) :
    List (Finset X) :=
  treeSearchAux F T π ∅ ∅

theorem treeSearch_eq [DecidableEq X] (F : CNF X) (T : LTree X) (π : EdgeOrdering T) :
    treeSearch F T π = treeSearchAux F T π ∅ ∅ := rfl

theorem length_treeSearchAux_le_leavesVisitedAux [DecidableEq X] (F : CNF X)
    (T : LTree X) (π : EdgeOrdering T) (forbidden pathVars : Finset X) :
    (treeSearchAux F T π forbidden pathVars).length ≤ leavesVisitedAux T π forbidden := by
  induction T using LTree.ind generalizing forbidden pathVars with
  | hleaf b =>
    cases π
    cases b with
    | true => simp [treeSearchAux_leaf_true, leavesVisitedAux_leaf]
    | false =>
      rw [treeSearchAux_leaf_false, leavesVisitedAux_leaf]
      split_ifs <;> simp
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      rw [treeSearchAux_node, leavesVisitedAux_node]
      rw [List.length_flatMap, List.map_map]
      have hsum : (((List.finRange cs.length).map
          ((fun i : Fin cs.length ↦
              (if (cs.get i).1 ∈ forbidden then []
                else treeSearchAux F (cs.get i).2 (subπ i)
                  (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)).length) ∘
            fun r ↦ σ.symm r)).sum) =
          ∑ i : Fin cs.length,
            (if (cs.get i).1 ∈ forbidden then []
              else treeSearchAux F (cs.get i).2 (subπ i)
                (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)).length := by
        have hfin : ∀ g : Fin cs.length → ℕ,
            ((List.finRange cs.length).map g).sum = ∑ r : Fin cs.length, g r := fun g ↦ by
          rw [← Fin.sum_univ_def]
        rw [hfin]
        exact Equiv.sum_comp σ.symm (fun i ↦
          (if (cs.get i).1 ∈ forbidden then []
            else treeSearchAux F (cs.get i).2 (subπ i)
              (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)).length)
      rw [hsum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hmem
      · simp
      · exact ih (cs.get i) (List.get_mem cs i) (subπ i) _ _

theorem mem_treeSearchAux_subset [DecidableEq X] {F : CNF X} {T : LTree X}
    {π : EdgeOrdering T} {forbidden pathVars S : Finset X}
    (hS : S ∈ treeSearchAux F T π forbidden pathVars) :
    pathVars ⊆ S ∧ Disjoint forbidden (S \ pathVars) ∧ IsTransversal F S := by
  induction T using LTree.ind generalizing forbidden pathVars with
  | hleaf b =>
    cases π
    cases b with
    | true => simp [treeSearchAux_leaf_true] at hS
    | false =>
      rw [treeSearchAux_leaf_false] at hS
      split_ifs at hS with hTr
      · simp only [List.mem_singleton] at hS
        subst hS
        exact ⟨Finset.Subset.refl _, by simp, hTr⟩
      · simp at hS
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      rw [treeSearchAux_node] at hS
      rw [List.mem_flatMap] at hS
      obtain ⟨i, _, hSi⟩ := hS
      split_ifs at hSi with hforb
      · simp at hSi
      · obtain ⟨hsub, hdisj, hTr⟩ := ih (cs.get i) (List.get_mem cs i) hSi
        refine ⟨(Finset.subset_insert _ _).trans hsub, ?_, hTr⟩
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hxF hxS
        have hxS' := Finset.mem_sdiff.mp hxS
        by_cases hxa : x = (cs.get i).1
        · subst hxa; exact hforb hxF
        · exact hdisj (Finset.mem_union_left _ hxF)
            (Finset.mem_sdiff.mpr ⟨hxS'.1, by
              rw [Finset.mem_insert]
              rintro (rfl | h)
              · exact hxa rfl
              · exact hxS'.2 h⟩)

private lemma count_treeSearchAux_eq_zero_of_not_subset [DecidableEq X] {F : CNF X} {T : LTree X}
    {π : EdgeOrdering T} {forbidden pathVars Y : Finset X}
    (h : ¬ pathVars ⊆ Y ∨ ¬ Disjoint forbidden (Y \ pathVars)) :
    (treeSearchAux F T π forbidden pathVars).count Y = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  obtain ⟨hsub, hdisj, _⟩ := mem_treeSearchAux_subset hmem
  rcases h with h1 | h2
  · exact h1 hsub
  · exact h2 hdisj

private lemma treeSearchAux_count_eq_one_of_covers [Fintype X] [DecidableEq X] {k d : ℕ}
    {F : CNF X} {T : LTree X} {pathVars : Finset X}
    (hKX : IsKXTreeAux k T pathVars d) (hCov : CoversMinTransversalsAux F T pathVars)
    (π : EdgeOrdering T) (forbidden : Finset X)
    {Y : Finset X} (hY : Y ∈ minTransversals F)
    (hsub : pathVars ⊆ Y) (hdisj : Disjoint forbidden (Y \ pathVars)) :
    (treeSearchAux F T π forbidden pathVars).count Y = 1 := by
  induction T using LTree.ind generalizing d pathVars forbidden with
  | hleaf b =>
    cases π
    cases b with
    | true =>
      rw [coversMinTransversalsAux_leaf_true] at hCov
      exact (hCov Y hY hsub).elim
    | false =>
      rw [coversMinTransversalsAux_leaf_false] at hCov
      have heq : pathVars = Y := hCov Y hY hsub
      subst heq
      have hTr : F.eval (assignmentOfFinset pathVars) = true := (mem_minTransversals.mp hY).1
      simp [treeSearchAux, hTr]
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      rw [isKXTreeAux_node] at hKX
      rw [coversMinTransversalsAux_node] at hCov
      obtain ⟨_, _, hnd, _, hKXch⟩ := hKX
      obtain ⟨hex, hCovch⟩ := hCov
      let hit : Finset (Fin cs.length) := Finset.univ.filter fun i ↦ (cs.get i).1 ∈ Y
      have hhit_ne : hit.Nonempty := by
        obtain ⟨p, hpcs, hpY⟩ := hex Y hY hsub
        obtain ⟨i, hi⟩ := List.get_of_mem hpcs
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        rw [hi]; exact hpY
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := hit.exists_min_image σ hhit_ne
      have hi₀_inY : (cs.get i₀).1 ∈ Y := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_notPV : (cs.get i₀).1 ∉ pathVars := (hKXch _ (List.get_mem cs i₀)).1
      have hi₀_notForb : (cs.get i₀).1 ∉ forbidden := fun hf ↦
        Finset.disjoint_left.mp hdisj hf (Finset.mem_sdiff.mpr ⟨hi₀_inY, hi₀_notPV⟩)
      -- Count in `flatMap` is sum over `r`, reindexed by `σ.symm` to `i : Fin cs.length`.
      rw [treeSearchAux_node, List.count_flatMap, List.map_map]
      simp only [Function.comp_def]
      have hsum : (((List.finRange cs.length).map fun r ↦
            (if (cs.get (σ.symm r)).1 ∈ forbidden then []
              else treeSearchAux F (cs.get (σ.symm r)).2 (subπ (σ.symm r))
                (forbidden ∪ leftLabels cs σ (σ.symm r))
                (insert (cs.get (σ.symm r)).1 pathVars)).count Y).sum) =
          ∑ i : Fin cs.length,
            (if (cs.get i).1 ∈ forbidden then []
              else treeSearchAux F (cs.get i).2 (subπ i)
                (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)).count Y := by
        have hfin : ∀ g : Fin cs.length → ℕ,
            ((List.finRange cs.length).map g).sum = ∑ r : Fin cs.length, g r := fun g ↦ by
          rw [← Fin.sum_univ_def]
        rw [hfin]
        exact Equiv.sum_comp σ.symm (fun i ↦
          (if (cs.get i).1 ∈ forbidden then []
            else treeSearchAux F (cs.get i).2 (subπ i)
              (forbidden ∪ leftLabels cs σ i) (insert (cs.get i).1 pathVars)).count Y)
      rw [hsum]
      rw [Finset.sum_eq_single i₀]
      · simp only [hi₀_notForb, ↓reduceIte]
        refine ih (cs.get i₀) (List.get_mem cs i₀) (hKXch _ (List.get_mem cs i₀)).2
          (hCovch _ (List.get_mem cs i₀)) (subπ i₀) (forbidden ∪ leftLabels cs σ i₀)
          (Finset.insert_subset hi₀_inY hsub) ?_
        rw [Finset.disjoint_left]
        intro x hxF hxS
        have hxS' := Finset.mem_sdiff.mp hxS
        rw [Finset.mem_union] at hxF
        rcases hxF with hxF | hxL
        · exact Finset.disjoint_left.mp hdisj hxF
            (Finset.mem_sdiff.mpr ⟨hxS'.1, fun hpv ↦ hxS'.2 (Finset.mem_insert_of_mem hpv)⟩)
        · rw [leftLabels, Finset.mem_image] at hxL
          obtain ⟨j, hj, rfl⟩ := hxL
          have hlt : σ j < σ i₀ := (Finset.mem_filter.mp hj).2
          have hj_hit : j ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxS'.1⟩
          exact absurd (hi₀_min j hj_hit) (not_le.mpr hlt)
      · intro i _ hne
        split_ifs with hforb
        · simp
        · apply count_treeSearchAux_eq_zero_of_not_subset
          by_cases hiY : (cs.get i).1 ∈ Y
          · right
            have hi_hit : i ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiY⟩
            have hlt : σ i₀ < σ i :=
              lt_of_le_of_ne (hi₀_min i hi_hit) (fun heq ↦ hne (σ.injective heq).symm)
            intro hdisj'
            have hleft : (cs.get i₀).1 ∈ leftLabels cs σ i :=
              Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt⟩, rfl⟩
            have hneq_lab : (cs.get i₀).1 ≠ (cs.get i).1 := fun heq ↦ by
              have hnodup : (cs.map Prod.fst).Nodup := hnd
              have hget : ∀ a b : Fin cs.length, (cs.get a).1 = (cs.get b).1 → a = b := by
                intro a b hab
                have hlen : (cs.map Prod.fst).length = cs.length := List.length_map _
                have ha' : (cs.map Prod.fst)[a.val]'(by omega) = (cs.get a).1 := by simp
                have hb' : (cs.map Prod.fst)[b.val]'(by omega) = (cs.get b).1 := by simp
                have heq' : (cs.map Prod.fst)[a.val]'(by omega) =
                    (cs.map Prod.fst)[b.val]'(by omega) := by rw [ha', hb', hab]
                exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq')
              exact hne (hget i₀ i heq).symm
            exact Finset.disjoint_left.mp hdisj' (Finset.mem_union_right _ hleft)
              (Finset.mem_sdiff.mpr ⟨hi₀_inY, by
                rw [Finset.mem_insert]
                rintro (h1 | h2)
                · exact hneq_lab h1
                · exact hi₀_notPV h2⟩)
          · left
            intro hsub'
            exact hiY (hsub' (Finset.mem_insert_self _ _))
      · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- **Fact (`sections/transversal-tree.tex:252-256`)**:
For any transversal tree `T` of a `k`-CNF `F` and ANY tree-edge ordering `π`, `treeSearch F T π`
outputs every minimum-size transversal `Y ∈ Γ(F)` with multiplicity **exactly 1**, and outputs
no non-minimum transversals. -/
theorem treeSearch_outputs_minTransversals_once [Fintype X] [DecidableEq X] {k : ℕ} {F : CNF X}
    {T : LTree X} (hT : IsTransversalTree k F T) (π : EdgeOrdering T) :
    (∀ Y ∈ minTransversals F, (treeSearch F T π).count Y = 1) ∧
    (∀ S ∈ treeSearch F T π, S ∈ minTransversals F) ∧
    (treeSearch F T π).length = numMinTransversals F := by
  have hcnt : ∀ Y ∈ minTransversals F, (treeSearch F T π).count Y = 1 := fun Y hY ↦
    treeSearchAux_count_eq_one_of_covers hT.1 hT.2 π ∅ hY (Finset.empty_subset Y)
      (Finset.disjoint_empty_left _)
  have hmem_all : ∀ S ∈ treeSearch F T π, S ∈ minTransversals F := by
    intro S hS
    have hcard : ∀ {T' : LTree X} {pv forb : Finset X} {d : ℕ} {π' : EdgeOrdering T'},
        IsKXTreeAux k T' pv d → S ∈ treeSearchAux F T' π' forb pv → S.card = pv.card + d := by
      intro T'
      induction T' using LTree.ind with
      | hleaf b =>
        intro pv forb d π' hKX hmem
        cases π'
        cases b with
        | true => simp [treeSearchAux_leaf_true] at hmem
        | false =>
          rw [isKXTreeAux_leaf_false] at hKX
          rw [treeSearchAux_leaf_false] at hmem
          split_ifs at hmem with hTr
          · simp only [List.mem_singleton] at hmem
            subst hmem
            omega
          · simp at hmem
      | hnode cs ih =>
        intro pv forb d π' hKX hmem
        cases π' with
        | node σ subπ =>
          rw [isKXTreeAux_node] at hKX
          obtain ⟨_, _, _, hdpos, hch⟩ := hKX
          rw [treeSearchAux_node, List.mem_flatMap] at hmem
          obtain ⟨i, _, hmi⟩ := hmem
          split_ifs at hmi with hf
          · simp at hmi
          · have hrec := ih (cs.get i) (List.get_mem cs i) (hch _ (List.get_mem cs i)).2 hmi
            have hnot : (cs.get i).1 ∉ pv := (hch _ (List.get_mem cs i)).1
            rw [Finset.card_insert_of_notMem hnot] at hrec
            omega
    have hTr := (mem_treeSearchAux_subset hS).2.2
    have hS_card := hcard hT.1 hS
    simp only [Finset.card_empty, zero_add] at hS_card
    exact mem_minTransversals.mpr ⟨hTr, hS_card⟩
  have hlen : (treeSearch F T π).length = numMinTransversals F := by
    have hnd : (treeSearch F T π).Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro S
      by_cases hS : S ∈ treeSearch F T π
      · rw [hcnt S (hmem_all S hS)]
      · rw [List.count_eq_zero.mpr hS]; exact Nat.zero_le 1
    have hfin : (treeSearch F T π).toFinset = minTransversals F := by
      ext S
      rw [List.mem_toFinset]
      exact ⟨hmem_all S, fun hS ↦ List.count_pos_iff.mp (by rw [hcnt S hS]; omega)⟩
    rw [numMinTransversals_eq_card, ← hfin, List.toFinset_card_of_nodup hnd]
  exact ⟨hcnt, hmem_all, hlen⟩

/-- Whether path `p` in `T` survives (no edge along `p` is cut) under ordering `π` starting with
already-forbidden labels `forbidden` (`sections/monotone.tex:21-31`). -/
def pathSurvivesAux [DecidableEq X] : (T : LTree X) → EdgeOrdering T → List ℕ → Finset X → Prop
  | _, _, [], _ => True
  | .leaf _, .leaf _, _ :: _, _ => False
  | .node cs, .node σ subπ, i :: rest, forbidden =>
    ∃ hi : i < cs.length,
      (cs.get ⟨i, hi⟩).1 ∉ forbidden ∧
      pathSurvivesAux (cs.get ⟨i, hi⟩).2 (subπ ⟨i, hi⟩) rest
        (forbidden ∪ leftLabels cs σ ⟨i, hi⟩)
termination_by T _ _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs ⟨i, hi⟩)

private lemma pathSurvivesAux_nil [DecidableEq X] (T : LTree X) (π : EdgeOrdering T)
    (forbidden : Finset X) : pathSurvivesAux T π [] forbidden ↔ True := by
  cases T <;> cases π <;> simp [pathSurvivesAux]

private lemma pathSurvivesAux_node_cons [DecidableEq X] (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2)
    (i : ℕ) (rest : List ℕ) (forbidden : Finset X) :
    pathSurvivesAux (.node cs) (.node σ subπ) (i :: rest) forbidden ↔
      ∃ hi : i < cs.length,
        (cs.get ⟨i, hi⟩).1 ∉ forbidden ∧
        pathSurvivesAux (cs.get ⟨i, hi⟩).2 (subπ ⟨i, hi⟩) rest
          (forbidden ∪ leftLabels cs σ ⟨i, hi⟩) := by
  rw [pathSurvivesAux]

/-- Path survival event `φ(P_{ru})` from the root (`forbidden = ∅`). -/
def pathSurvives [DecidableEq X] (T : LTree X) (π : EdgeOrdering T) (p : List ℕ) : Prop :=
  pathSurvivesAux T π p ∅

/-- Exact survival probability `σ(P_{ru}) = P(φ(P_{ru}))` under uniform random tree-edge ordering
(`sections/monotone.tex:33-37`). -/
noncomputable def survivalProb [DecidableEq X] (T : LTree X) (p : List ℕ) : ℝ :=
  by classical exact
    ((Finset.univ.filter fun π : EdgeOrdering T ↦ pathSurvives T π p).card : ℝ) /
      (Fintype.card (EdgeOrdering T) : ℝ)

/-- Survival value `σ(T) = ∑_{v leaf} σ(v)` (`sections/monotone.tex:40-46`). -/
noncomputable def treeSurvivalVal [DecidableEq X] (T : LTree X) : ℝ :=
  ∑ p ∈ (allLeafPaths T).toFinset, survivalProb T p

/-- Expected number of leaves visited by `TreeSearch` under a uniform random tree-edge ordering. -/
@[expose] noncomputable def expectedLeavesVisited [DecidableEq X] (T : LTree X) : ℝ :=
  (∑ π : EdgeOrdering T, (leavesVisited T π : ℝ)) / (Fintype.card (EdgeOrdering T) : ℝ)

theorem expectedLeavesVisited_eq [DecidableEq X] (T : LTree X) :
    expectedLeavesVisited T =
      (∑ π : EdgeOrdering T, (leavesVisited T π : ℝ)) / (Fintype.card (EdgeOrdering T) : ℝ) := rfl

private lemma leavesVisitedAux_eq_count_pathSurvives [DecidableEq X]
    (T : LTree X) (π : EdgeOrdering T) (forbidden : Finset X) :
    (leavesVisitedAux T π forbidden : ℝ) =
      ∑ p ∈ (allLeafPaths T).toFinset,
        by classical exact if pathSurvivesAux T π p forbidden then (1 : ℝ) else 0 := by
  classical
  induction T using LTree.ind generalizing forbidden with
  | hleaf b =>
    cases π
    have h1 : (allLeafPaths (X := X) (.leaf b)).toFinset = {[]} := by
      ext x; simp [allLeafPaths_leaf]
    rw [leavesVisitedAux_leaf, h1, Finset.sum_singleton]
    simp [pathSurvivesAux_nil]
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      rw [leavesVisitedAux_node, Nat.cast_sum]
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length))
          (fun i : Fin cs.length ↦ ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [List.mem_toFinset, List.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hij (Fin.ext (List.cons.inj heq).1.symm)
      have hunion : (allLeafPaths (.node cs)).toFinset =
          Finset.univ.biUnion fun i : Fin cs.length ↦
            ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset := by
        ext p
        simp [allLeafPaths_node]
      rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmap : ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset =
          (allLeafPaths (cs.get i).2).toFinset.image (i.val :: ·) := by
        ext p; simp
      rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      split_ifs with hforb
      · simp only [Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hfalse : ¬ pathSurvivesAux (.node cs) (.node σ subπ) (i.val :: q) forbidden := by
          rw [pathSurvivesAux_node_cons]
          rintro ⟨hi, hnf, _⟩
          exact hnf hforb
        simp [hfalse]
      · rw [ih (cs.get i) (List.get_mem cs i) (subπ i) (forbidden ∪ leftLabels cs σ i)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hiff : pathSurvivesAux (.node cs) (.node σ subπ) (i.val :: q) forbidden ↔
            pathSurvivesAux (cs.get i).2 (subπ i) q (forbidden ∪ leftLabels cs σ i) := by
          rw [pathSurvivesAux_node_cons]
          constructor
          · rintro ⟨hi, _, hrest⟩; exact hrest
          · intro hrest; exact ⟨i.isLt, hforb, hrest⟩
        simp [hiff]

/-- **Fact `fact:ntrans-tree`, Part 1 (`sections/monotone.tex:50-54`)**:
The expected number of leaves visited by `TreeSearch` equals the survival value `σ(T)`. -/
theorem expectedLeavesVisited_eq_treeSurvivalVal [DecidableEq X] (T : LTree X) :
    expectedLeavesVisited T = treeSurvivalVal T := by
  classical
  unfold expectedLeavesVisited treeSurvivalVal survivalProb
  have h1 : ∑ π : EdgeOrdering T, (leavesVisited T π : ℝ) =
      ∑ p ∈ (allLeafPaths T).toFinset,
        ((Finset.univ.filter fun π : EdgeOrdering T ↦ pathSurvives T π p).card : ℝ) := by
    calc
      ∑ π : EdgeOrdering T, (leavesVisited T π : ℝ)
        = ∑ π : EdgeOrdering T, ∑ p ∈ (allLeafPaths T).toFinset,
            (if pathSurvives T π p then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun π _ ↦ leavesVisitedAux_eq_count_pathSurvives T π ∅
      _ = ∑ p ∈ (allLeafPaths T).toFinset, ∑ π : EdgeOrdering T,
            (if pathSurvives T π p then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ p ∈ (allLeafPaths T).toFinset,
            ((Finset.univ.filter fun π : EdgeOrdering T ↦ pathSurvives T π p).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp
  rw [h1, Finset.sum_div]

theorem treeSurvivalVal_nonneg [DecidableEq X] (T : LTree X) : 0 ≤ treeSurvivalVal T := by
  unfold treeSurvivalVal survivalProb
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem treeSurvivalVal_leaf [DecidableEq X] (b : Bool) :
    treeSurvivalVal (X := X) (.leaf b) = 1 := by
  classical
  have hall : (allLeafPaths (X := X) (.leaf b)).toFinset = {[]} := by
    ext x; simp [allLeafPaths_leaf]
  unfold treeSurvivalVal survivalProb
  rw [hall, Finset.sum_singleton]
  have hfilt : (Finset.univ.filter fun π : EdgeOrdering (X := X) (.leaf b) ↦
      pathSurvives (.leaf b) π []) = Finset.univ := by
    ext π; simp [pathSurvives, pathSurvivesAux_nil]
  rw [hfilt, Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card (EdgeOrdering (X := X) (.leaf b)) : ℝ) := by
    exact_mod_cast card_edgeOrdering_pos (.leaf b)
  exact div_self hpos.ne'

/-- **Fact `fact:ntrans-tree`, Part 2 (`sections/monotone.tex:53`)**:
For any transversal tree `T` of a `k`-CNF `F`, `#Γ(F) ≤ σ(T)`. -/
theorem numMinTransversals_le_treeSurvivalVal [Fintype X] [DecidableEq X] {k : ℕ} {F : CNF X}
    {T : LTree X} (hT : IsTransversalTree k F T) :
    (numMinTransversals F : ℝ) ≤ treeSurvivalVal T := by
  rw [← expectedLeavesVisited_eq_treeSurvivalVal, expectedLeavesVisited]
  have hcard_pos : (0 : ℝ) < (Fintype.card (EdgeOrdering T) : ℝ) := by
    exact_mod_cast card_edgeOrdering_pos T
  rw [le_div_iff₀ hcard_pos]
  calc
    (numMinTransversals F : ℝ) * (Fintype.card (EdgeOrdering T) : ℝ)
      = ∑ _π : EdgeOrdering T, (numMinTransversals F : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ π : EdgeOrdering T, (leavesVisited T π : ℝ) := by
        refine Finset.sum_le_sum fun π _ ↦ ?_
        have hlen := (treeSearch_outputs_minTransversals_once hT π).2.2
        have hle := length_treeSearchAux_le_leavesVisitedAux F T π ∅ ∅
        rw [← hlen]
        exact_mod_cast hle

/-! ### Exact edge and path survival probabilities (`sections/monotone.tex:90-115`) -/

/-- Event that a single edge with label `a` leaving node `p` is NOT cut under `π`
(`sections/monotone.tex:21-29`). -/
def edgeSurvives [DecidableEq X] : (T : LTree X) → EdgeOrdering T → List ℕ → X → Prop
  | _, _, [], _ => True
  | .leaf _, .leaf _, _ :: _, _ => False
  | .node cs, .node σ subπ, i :: rest, a =>
    ∃ hi : i < cs.length,
      a ∉ leftLabels cs σ ⟨i, hi⟩ ∧
      edgeSurvives (cs.get ⟨i, hi⟩).2 (subπ ⟨i, hi⟩) rest a
termination_by T _ _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs ⟨i, hi⟩)

private lemma edgeSurvives_nil [DecidableEq X] (T : LTree X) (π : EdgeOrdering T) (a : X) :
    edgeSurvives T π [] a ↔ True := by
  cases T <;> cases π <;> simp [edgeSurvives]

private lemma edgeSurvives_node_cons [DecidableEq X] (cs : List (X × LTree X))
    (σ : Equiv.Perm (Fin cs.length)) (subπ : ∀ i : Fin cs.length, EdgeOrdering (cs.get i).2)
    (i : ℕ) (rest : List ℕ) (a : X) :
    edgeSurvives (.node cs) (.node σ subπ) (i :: rest) a ↔
      ∃ hi : i < cs.length,
        a ∉ leftLabels cs σ ⟨i, hi⟩ ∧
        edgeSurvives (cs.get ⟨i, hi⟩).2 (subπ ⟨i, hi⟩) rest a := by
  rw [edgeSurvives]

/-- Exact survival probability `σ(e)` of a single edge with label `a` leaving node `p`. -/
noncomputable def edgeSurvivalProb [DecidableEq X] (T : LTree X) (p : List ℕ) (a : X) : ℝ :=
  by classical exact
    ((Finset.univ.filter fun π : EdgeOrdering T ↦ edgeSurvives T π p a).card : ℝ) /
      (Fintype.card (EdgeOrdering T) : ℝ)

private lemma card_filter_edgeOrdering_node (cs : List (X × LTree X))
    (i : Fin cs.length) (P : Equiv.Perm (Fin cs.length) → Prop) [DecidablePred P]
    (Q : EdgeOrdering (cs.get i).2 → Prop) [DecidablePred Q] :
    ((Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦
        P (edgeOrderingNodeEquiv cs π).1 ∧ Q ((edgeOrderingNodeEquiv cs π).2 i)).card : ℝ) /
      (Fintype.card (EdgeOrdering (.node cs)) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) *
        (((Finset.univ.filter Q).card : ℝ) / (Fintype.card (EdgeOrdering (cs.get i).2) : ℝ)) := by
  classical
  let A := Equiv.Perm (Fin cs.length)
  let B := fun j : Fin cs.length ↦ EdgeOrdering (cs.get j).2
  let e := edgeOrderingNodeEquiv cs
  have hprod :
      (Finset.univ.filter fun p : A × (∀ j, B j) ↦ P p.1 ∧ Q (p.2 i)) =
        (Finset.univ.filter P) ×ˢ (Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)) := by
    ext ⟨σ, f⟩; simp
  have hpi :
      ((Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)).card : ℝ) * (Fintype.card (B i) : ℝ) =
        ((Finset.univ.filter Q).card : ℝ) * (Fintype.card (∀ j, B j) : ℝ) := by
    let castEmb : ∀ {j : Fin cs.length}, j = i → B i ↪ B j := fun h ↦
      ⟨fun x ↦ h ▸ x, fun _ _ hx ↦ by cases h; exact hx⟩
    have hfil : (Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)) =
        Fintype.piFinset fun j : Fin cs.length ↦
          if h : j = i then (Finset.univ.filter Q).map (castEmb h) else Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hf j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceDIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f j, hf, rfl⟩
        · simp [hj]
      · intro hf
        have hfi := hf i
        simp only [↓reduceDIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          at hfi
        obtain ⟨a, ha, heq⟩ := hfi
        exact heq ▸ ha
    rw [hfil, Fintype.card_piFinset, Fintype.card_pi]
    have hprod_eq : (∏ j : Fin cs.length,
        (if h : j = i then (Finset.univ.filter Q).map (castEmb h) else Finset.univ).card) *
        Fintype.card (B i) =
        (Finset.univ.filter Q).card * ∏ j : Fin cs.length, Fintype.card (B j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ Fintype.card (B j)) (Finset.mem_univ i)]
      have hi_term :
          (if h : i = i then (Finset.univ.filter Q).map (castEmb h) else Finset.univ).card =
          (Finset.univ.filter Q).card := by simp
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (if h : j = i then (Finset.univ.filter Q).map (castEmb h) else Finset.univ).card =
          ∏ j ∈ Finset.univ.erase i, Fintype.card (B j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [hne, ↓reduceDIte, Finset.card_univ]
      rw [hi_term, hrest]
      ring
    exact_mod_cast hprod_eq
  have hcard_total : Fintype.card (EdgeOrdering (.node cs)) =
      Fintype.card A * Fintype.card (∀ j, B j) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_filter :
      (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦ P (e π).1 ∧ Q ((e π).2 i)).card =
      (Finset.univ.filter P).card *
        (Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)).card := by
    have hbij :
        (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦ P (e π).1 ∧ Q ((e π).2 i)).card =
        (Finset.univ.filter fun p : A × (∀ j, B j) ↦ P p.1 ∧ Q (p.2 i)).card := by
      refine Finset.card_nbij' (fun π ↦ e π) (fun p ↦ e.symm p) ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        exact hπ
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [e] using hp
      · intro π _; exact e.symm_apply_apply π
      · intro p _; exact e.apply_symm_apply p
    rw [hbij, hprod, Finset.card_product]
  change ((Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦ P (e π).1 ∧ Q ((e π).2 i)).card :
      ℝ) / (Fintype.card (EdgeOrdering (.node cs)) : ℝ) = _
  rw [hcard_filter, hcard_total]
  push_cast
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := A)).ne'
  have hBi : (Fintype.card (B i) : ℝ) ≠ 0 := by exact_mod_cast (card_edgeOrdering_pos _).ne'
  have hBall : (Fintype.card (∀ j, B j) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ∀ j, B j)).ne'
  change ((Finset.univ.filter P).card : ℝ) *
      ((Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)).card : ℝ) /
      ((Fintype.card A : ℝ) * (Fintype.card (∀ j, B j) : ℝ)) =
    ((Finset.univ.filter P).card : ℝ) / (Fintype.card A : ℝ) *
      (((Finset.univ.filter Q).card : ℝ) / (Fintype.card (B i) : ℝ))
  field_simp [hA, hBi, hBall]
  calc
    ((Finset.univ.filter P).card : ℝ) *
        ((Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)).card : ℝ) * (Fintype.card (B i) : ℝ)
      = ((Finset.univ.filter P).card : ℝ) *
          (((Finset.univ.filter fun f : ∀ j, B j ↦ Q (f i)).card : ℝ) *
            (Fintype.card (B i) : ℝ)) := by ring
    _ = ((Finset.univ.filter P).card : ℝ) *
          (((Finset.univ.filter Q).card : ℝ) * (Fintype.card (∀ j, B j) : ℝ)) := by rw [hpi]
    _ = ((Finset.univ.filter P).card : ℝ) * (Fintype.card (∀ j, B j) : ℝ) *
          ((Finset.univ.filter Q).card : ℝ) := by ring

/-- **Fact (`sections/monotone.tex:90-92`)**:
For any valid path `p` in a `(k, X)`-tree `T` and any edge label `a ∉ pathLabels T p` leaving `p`,
the edge survival probability is `σ(e) = 2 ^ (-|M(e)|)`. -/
theorem edgeSurvivalProb_eq [DecidableEq X] {k d : ℕ} {T : LTree X} {pv : Finset X}
    (hT : IsKXTreeAux k T pv d) {p : List ℕ} (hp : ValidPath T p)
    {a : X} (ha_not : a ∉ pathLabels T p) :
    edgeSurvivalProb T p a = (2 : ℝ)⁻¹ ^ (markingSet T p a).card := by
  classical
  rw [card_markingSet_eq_shootLabelCount]
  induction T using LTree.ind generalizing pv d p with
  | hleaf _ =>
    cases p with
    | nil =>
      simp [edgeSurvivalProb, edgeSurvives_nil, shootLevels_nil, shootLabelCount_nil]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil =>
      simp [edgeSurvivalProb, edgeSurvives_nil, shootLevels_nil, shootLabelCount_nil]
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := hp
      rw [isKXTreeAux_node] at hT
      obtain ⟨_, _, hnd, _, hch⟩ := hT
      simp only [pathLabels_node_cons, hi, ↓reduceDIte, List.mem_cons, not_or] at ha_not
      obtain ⟨ha_ne, ha_rest⟩ := ha_not
      set idx : Fin cs.length := ⟨i, hi⟩
      have hfactor : edgeSurvivalProb (.node cs) (i :: rest) a =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
            a ∉ leftLabels cs σ idx).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) *
            edgeSurvivalProb (cs.get idx).2 rest a := by
        unfold edgeSurvivalProb
        have hfilt : (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦
            edgeSurvives (.node cs) π (i :: rest) a) =
            (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦
              a ∉ leftLabels cs (edgeOrderingNodeEquiv cs π).1 idx ∧
                edgeSurvives (cs.get idx).2 ((edgeOrderingNodeEquiv cs π).2 idx) rest a) := by
          ext π
          cases π with
          | node σ subπ =>
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, edgeOrderingNodeEquiv, Equiv.coe_fn_mk,
              edgeSurvives_node_cons]
            exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hi, h1, h2⟩⟩
        rw [hfilt]
        convert card_filter_edgeOrdering_node cs idx
          (fun σ ↦ a ∉ leftLabels cs σ idx)
          (fun π' ↦ edgeSurvives (cs.get idx).2 π' rest a)
      rw [hfactor, ih (cs.get idx) (List.get_mem cs idx) (hch _ (List.get_mem cs idx)).2 hrest
        ha_rest]
      simp only [shootLevels_node_cons, hi, ↓reduceDIte, shootLabelCount_cons]
      by_cases ha_in : a ∈ cs.map Prod.fst
      · simp only [ha_in, ↓reduceIte, pow_add, pow_one]
        rw [List.mem_map] at ha_in
        obtain ⟨q, hqcs, hqa⟩ := ha_in
        obtain ⟨j₀, hj₀⟩ := List.get_of_mem hqcs
        have hj₀_lab : (cs.get j₀).1 = a := by rw [hj₀]; exact hqa
        have hj₀_ne : idx ≠ j₀ := fun heq ↦ ha_ne (heq ▸ hj₀_lab).symm
        have hiff : ∀ σ : Equiv.Perm (Fin cs.length),
            a ∉ leftLabels cs σ idx ↔ ∀ j ∈ ({j₀} : Finset (Fin cs.length)), σ idx < σ j := by
          intro σ
          simp only [Finset.mem_singleton, forall_eq, leftLabels, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          constructor
          · intro h
            have hle : σ idx ≤ σ j₀ := not_lt.mp fun hlt ↦ h j₀ hlt hj₀_lab
            exact lt_of_le_of_ne hle fun heq ↦ hj₀_ne (σ.injective heq)
          · intro hlt j hσj hjlab
            have hj_eq : j = j₀ := by
              have hlen : (cs.map Prod.fst).length = cs.length := List.length_map _
              have h1 : (cs.map Prod.fst)[j.val]'(by omega) = (cs.get j).1 := by simp
              have h2 : (cs.map Prod.fst)[j₀.val]'(by omega) = (cs.get j₀).1 := by simp
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by rw [h1, h2, hjlab, hj₀_lab]))
            subst hj_eq
            exact lt_asymm hlt hσj
        have hcnt := card_perm_lt_on_finset idx {j₀} (by simp [hj₀_ne])
        simp only [Finset.card_singleton, Nat.reduceAdd, Nat.cast_ofNat] at hcnt
        have hprob : ((Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
            a ∉ leftLabels cs σ idx).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) = (2 : ℝ)⁻¹ := by
          have hfeq : (Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
              a ∉ leftLabels cs σ idx) =
              (Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
                ∀ j ∈ ({j₀} : Finset (Fin cs.length)), σ idx < σ j) := by
            ext σ; simp [hiff σ]
          rw [hfeq]
          have hpos : (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) ≠ 0 := by
            exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin cs.length))).ne'
          rw [div_eq_iff hpos]
          linarith
        rw [hprob]
      · simp only [ha_in, ↓reduceIte, zero_add]
        have hall : ∀ σ : Equiv.Perm (Fin cs.length), a ∉ leftLabels cs σ idx := by
          intro σ hmem
          rw [leftLabels, Finset.mem_image] at hmem
          obtain ⟨j, _, hja⟩ := hmem
          exact ha_in (List.mem_map.mpr ⟨cs.get j, List.get_mem cs j, hja⟩)
        have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
            a ∉ leftLabels cs σ idx) = Finset.univ := by
          ext σ; simp [hall σ]
        rw [hfilt, Finset.card_univ, div_self (by
          exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin cs.length))).ne'), one_mul]

private lemma pathSurvivesAux_iff_split [DecidableEq X] (T : LTree X) (π : EdgeOrdering T)
    (p : List ℕ) (forbidden : Finset X) :
    pathSurvivesAux T π p forbidden ↔
      (∀ a ∈ pathLabels T p, a ∉ forbidden) ∧ pathSurvivesAux T π p ∅ := by
  induction T using LTree.ind generalizing p forbidden with
  | hleaf _ =>
    cases π
    cases p <;> simp [pathSurvivesAux, pathSurvivesAux_nil, pathLabels_leaf]
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      cases p with
      | nil => simp [pathSurvivesAux_nil, pathLabels_nil]
      | cons i rest =>
        rw [pathSurvivesAux_node_cons, pathSurvivesAux_node_cons]
        constructor
        · rintro ⟨hi, hnf, hrest⟩
          have hih := (ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) (subπ ⟨i, hi⟩) rest
            (forbidden ∪ leftLabels cs σ ⟨i, hi⟩)).mp hrest
          refine ⟨?_, hi, Finset.notMem_empty _, ?_⟩
          · simp only [pathLabels_node_cons, hi, ↓reduceDIte, List.mem_cons]
            rintro a (rfl | ha)
            · exact hnf
            · exact fun hf ↦ hih.1 a ha (Finset.mem_union_left _ hf)
          · exact (ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) (subπ ⟨i, hi⟩) rest
              (∅ ∪ leftLabels cs σ ⟨i, hi⟩)).mpr
              ⟨fun a ha hmem ↦ hih.1 a ha (Finset.mem_union_right _ (by simpa using hmem)), hih.2⟩
        · rintro ⟨hforb, hi, _, hrest0⟩
          simp only [pathLabels_node_cons, hi, ↓reduceDIte, List.mem_cons] at hforb
          have hih0 := (ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) (subπ ⟨i, hi⟩) rest
            (∅ ∪ leftLabels cs σ ⟨i, hi⟩)).mp hrest0
          refine ⟨hi, hforb _ (Or.inl rfl),
            (ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) (subπ ⟨i, hi⟩) rest
              (forbidden ∪ leftLabels cs σ ⟨i, hi⟩)).mpr ⟨?_, hih0.2⟩⟩
          intro a ha hmem
          rw [Finset.mem_union] at hmem
          rcases hmem with hf | hl
          · exact hforb a (Or.inr ha) hf
          · exact hih0.1 a ha (by simpa using hl)

private lemma pathLabels_nodup_and_disjoint [DecidableEq X] {k d : ℕ} {T : LTree X}
    {pv : Finset X} (hT : IsKXTreeAux k T pv d) {p : List ℕ} (hp : ValidPath T p) :
    (pathLabels T p).Nodup ∧ ∀ a ∈ pathLabels T p, a ∉ pv := by
  induction T using LTree.ind generalizing pv d p with
  | hleaf _ =>
    cases p with
    | nil => simp [pathLabels_nil]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil => simp [pathLabels_nil]
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := hp
      rw [isKXTreeAux_node] at hT
      obtain ⟨_, _, _, _, hch⟩ := hT
      have ⟨ha_not, hsubT⟩ := hch _ (List.get_mem cs ⟨i, hi⟩)
      obtain ⟨hnd, hdisj⟩ := ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) hsubT hrest
      simp only [pathLabels_node_cons, hi, ↓reduceDIte, List.nodup_cons, List.mem_cons]
      refine ⟨⟨fun hmem ↦ hdisj _ hmem (Finset.mem_insert_self _ _), hnd⟩, ?_⟩
      rintro a (rfl | ha)
      · exact ha_not
      · exact fun hpv ↦ hdisj a ha (Finset.mem_insert_of_mem hpv)

private lemma list_get_eq_of_eq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {n : ℕ} (h₁ : n = l₁.length) (h₂ : n = l₂.length) (k : Fin n) :
    l₁.get (k.cast h₁) = l₂.get (k.cast h₂) := by
  subst hl; rfl

private lemma pathLabels_node_get_zero {cs : List (X × LTree X)} {i : ℕ} {rest : List ℕ}
    (hi : i < cs.length) (hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest) :
    (pathLabels (.node cs) (i :: rest)).get
      ((0 : Fin (i :: rest).length).cast
        (length_pathLabels (T := .node cs) (p := i :: rest) ⟨hi, hrest⟩).symm) =
      (cs.get ⟨i, hi⟩).1 :=
  list_get_eq_of_eq
    (l₂ := (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest)
    (by simp [pathLabels_node_cons, hi, ↓reduceDIte])
    _ (by rw [List.length_cons, List.length_cons, length_pathLabels hrest]) 0

private lemma pathLabels_node_get_succ {cs : List (X × LTree X)} {i : ℕ} {rest : List ℕ}
    (hi : i < cs.length) (hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest) (k' : Fin rest.length) :
    (pathLabels (.node cs) (i :: rest)).get
      (k'.succ.cast
        (length_pathLabels (T := .node cs) (p := i :: rest) ⟨hi, hrest⟩).symm) =
      (pathLabels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_pathLabels hrest).symm) :=
  list_get_eq_of_eq
    (l₂ := (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest)
    (by simp [pathLabels_node_cons, hi, ↓reduceDIte])
    _ (by rw [List.length_cons, length_pathLabels hrest]) k'.succ

private lemma shootLevels_node_get_zero {cs : List (X × LTree X)} {i : ℕ} {rest : List ℕ}
    (hi : i < cs.length) (hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest) :
    (shootLevels (.node cs) (i :: rest)).get
      ((0 : Fin (i :: rest).length).cast
        (length_shootLevels (T := .node cs) (p := i :: rest) ⟨hi, hrest⟩).symm) =
      cs.map Prod.fst :=
  list_get_eq_of_eq
    (l₂ := cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest)
    (by simp [shootLevels_node_cons, hi, ↓reduceDIte])
    _ (by rw [List.length_cons, List.length_cons, length_shootLevels hrest]) 0

private lemma shootLevels_node_get_succ {cs : List (X × LTree X)} {i : ℕ} {rest : List ℕ}
    (hi : i < cs.length) (hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest) (k' : Fin rest.length) :
    (shootLevels (.node cs) (i :: rest)).get
      (k'.succ.cast
        (length_shootLevels (T := .node cs) (p := i :: rest) ⟨hi, hrest⟩).symm) =
      (shootLevels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_shootLevels hrest).symm) :=
  list_get_eq_of_eq
    (l₂ := cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest)
    (by simp [shootLevels_node_cons, hi, ↓reduceDIte])
    _ (by rw [List.length_cons, length_shootLevels hrest]) k'.succ

/-- **Fact `fact:path-prob` (`sections/monotone.tex:101-115`)**:
For any valid path `p` in a `(k, X)`-tree `T`,
`σ(P_{ru}) = ∏ j : Fin p.length, 1 / (|N_u(v_j)| + 1)`. -/
theorem survivalProb_eq_prod [DecidableEq X] {k d : ℕ} {T : LTree X} {pv : Finset X}
    (hT : IsKXTreeAux k T pv d) {p : List ℕ} (hp : ValidPath T p) :
    survivalProb T p = ∏ j : Fin p.length, (1 : ℝ) / ((markedAlongPath T p hp j).card + 1) := by
  classical
  induction T using LTree.ind generalizing pv d p with
  | hleaf _ =>
    cases p with
    | nil => simp [survivalProb, pathSurvives, pathSurvivesAux_nil]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil => simp [survivalProb, pathSurvives, pathSurvivesAux_nil]
    | cons i rest =>
      have ⟨hi, hrest⟩ := hp
      have hvalid : ValidPath (.node cs) (i :: rest) := hp
      have hT_orig := hT
      rw [isKXTreeAux_node] at hT
      obtain ⟨_, _, hnd, _, hch⟩ := hT
      set idx : Fin cs.length := ⟨i, hi⟩
      have hsubT := (hch _ (List.get_mem cs idx)).2
      have hsub_nd := pathLabels_nodup_and_disjoint hsubT hrest
      have ha_not_rest : (cs.get idx).1 ∉ pathLabels (cs.get idx).2 rest :=
        fun hmem ↦ hsub_nd.2 _ hmem (Finset.mem_insert_self _ _)
      let S : Finset (Fin cs.length) :=
        Finset.univ.filter fun j ↦ (cs.get j).1 ∈ pathLabels (cs.get idx).2 rest
      have hidx_not_S : idx ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha_not_rest
      have hiff_root : ∀ π : EdgeOrdering (.node cs),
          pathSurvives (.node cs) π (i :: rest) ↔
            (∀ j ∈ S, (edgeOrderingNodeEquiv cs π).1 idx < (edgeOrderingNodeEquiv cs π).1 j) ∧
              pathSurvives (cs.get idx).2 ((edgeOrderingNodeEquiv cs π).2 idx) rest := by
        intro π
        cases π with
        | node σ subπ =>
          simp only [pathSurvives, edgeOrderingNodeEquiv, Equiv.coe_fn_mk,
            pathSurvivesAux_node_cons, Finset.notMem_empty, not_false_eq_true, true_and,
            Finset.empty_union]
          constructor
          · rintro ⟨_, hsub⟩
            have hsp := (pathSurvivesAux_iff_split _ _ _ _).mp hsub
            refine ⟨fun j hj ↦ ?_, hsp.2⟩
            have hmem_rest : (cs.get j).1 ∈ pathLabels (cs.get idx).2 rest :=
              (Finset.mem_filter.mp hj).2
            have hnot_left := hsp.1 _ hmem_rest
            have hne : idx ≠ j := fun heq ↦ hidx_not_S (heq ▸ hj)
            have hle : σ idx ≤ σ j := not_lt.mp fun hlt ↦
              hnot_left (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, rfl⟩)
            exact lt_of_le_of_ne hle fun heq ↦ hne (σ.injective heq)
          · rintro ⟨hlt, hsub⟩
            refine ⟨hi, (pathSurvivesAux_iff_split _ _ _ _).mpr ⟨?_, hsub⟩⟩
            intro a ha hleft
            rw [leftLabels, Finset.mem_image] at hleft
            obtain ⟨j, hj, rfl⟩ := hleft
            have hltj : σ j < σ idx := (Finset.mem_filter.mp hj).2
            exact lt_asymm hltj (hlt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha⟩))
      have hfactor : survivalProb (.node cs) (i :: rest) =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
            ∀ j ∈ S, σ idx < σ j).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) *
            survivalProb (cs.get idx).2 rest := by
        unfold survivalProb
        have hfeq : (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦
            pathSurvives (.node cs) π (i :: rest)) =
            (Finset.univ.filter fun π : EdgeOrdering (.node cs) ↦
              (∀ j ∈ S, (edgeOrderingNodeEquiv cs π).1 idx < (edgeOrderingNodeEquiv cs π).1 j) ∧
                pathSurvives (cs.get idx).2 ((edgeOrderingNodeEquiv cs π).2 idx) rest) := by
          ext π; simp [hiff_root π]
        rw [hfeq]
        convert card_filter_edgeOrdering_node cs idx
          (fun σ ↦ ∀ j ∈ S, σ idx < σ j)
          (fun π' ↦ pathSurvives (cs.get idx).2 π' rest)
      have hroot_prob :
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin cs.length) ↦
            ∀ j ∈ S, σ idx < σ j).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) =
            (1 : ℝ) / ((S.card : ℝ) + 1) := by
        have hcnt := card_perm_lt_on_finset idx S hidx_not_S
        have hpos1 : (Fintype.card (Equiv.Perm (Fin cs.length)) : ℝ) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin cs.length))).ne'
        have hpos2 : ((S.card : ℝ) + 1) ≠ 0 := by positivity
        rw [div_eq_div_iff hpos1 hpos2]
        push_cast at hcnt
        linarith
      have hS_eq : S.card = (markedAlongPath (.node cs) (i :: rest) hvalid 0).card := by
        have hcard1 : S.card =
            ((pathLabels (cs.get idx).2 rest).toFinset ∩ (cs.map Prod.fst).toFinset).card := by
          refine Finset.card_nbij (fun j ↦ (cs.get j).1) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2,
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨cs.get j, List.get_mem cs j, rfl⟩)⟩
          · intro j₁ _ j₂ _ heq
            dsimp only at heq
            have hlen : (cs.map Prod.fst).length = cs.length := List.length_map _
            have h1 : (cs.map Prod.fst)[j₁.val]'(by omega) = (cs.get j₁).1 := by simp
            have h2 : (cs.map Prod.fst)[j₂.val]'(by omega) = (cs.get j₂).1 := by simp
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by rw [h1, h2, heq]))
          · intro a ha
            rw [Finset.mem_coe, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset,
              List.mem_map] at ha
            obtain ⟨ha_rest, ⟨q, hqcs, hqa⟩⟩ := ha
            obtain ⟨j, hj⟩ := List.get_of_mem hqcs
            refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, by rwa [hj, hqa]⟩), by dsimp only; rw [hj, hqa]⟩
        have hcard2 : (markedAlongPath (.node cs) (i :: rest) hvalid 0).card =
            ((pathLabels (cs.get idx).2 rest).toFinset ∩ (cs.map Prod.fst).toFinset).card := by
          refine Finset.card_nbij
            (fun k : Fin (i :: rest).length ↦
              (pathLabels (.node cs) (i :: rest)).get
                (k.cast (length_pathLabels hvalid).symm))
            ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, mem_markedAlongPath] at hk
            obtain ⟨hk0, hmem⟩ := hk
            have hlab : (pathLabels (.node cs) (i :: rest)).get
                (k.cast (length_pathLabels hvalid).symm) ∈
                pathLabels (cs.get idx).2 rest := by
              obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.pos_iff_ne_zero.mp hk0)
              rw [pathLabels_node_get_succ hi hrest k']
              exact List.get_mem _ _
            rw [shootLevels_node_get_zero hi hrest] at hmem
            exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
              ⟨List.mem_toFinset.mpr hlab, List.mem_toFinset.mpr hmem⟩)
          · intro k₁ _ k₂ _ heq
            have hnd_full := (pathLabels_nodup_and_disjoint hT_orig hvalid).1
            have hget := (List.Nodup.get_inj_iff hnd_full).mp heq
            exact Fin.ext (by simpa using congrArg Fin.val hget)
          · intro a ha
            rw [Finset.mem_coe, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at ha
            obtain ⟨ha_rest, ha_cs⟩ := ha
            obtain ⟨k', hk'⟩ := List.get_of_mem ha_rest
            let k : Fin (i :: rest).length := (k'.cast (length_pathLabels hrest)).succ
            have hval : (pathLabels (.node cs) (i :: rest)).get
                (k.cast (length_pathLabels hvalid).symm) = a := by
              have h1 := pathLabels_node_get_succ hi hrest (k'.cast (length_pathLabels hrest))
              have h2 : (k'.cast (length_pathLabels hrest)).cast (length_pathLabels hrest).symm =
                  k' := by ext; rfl
              simpa [k, idx, h2] using h1.trans (by rw [h2]; exact hk')
            refine ⟨k, ?_, hval⟩
            simp only [Finset.mem_coe, mem_markedAlongPath, hval]
            refine ⟨Fin.succ_pos _, ?_⟩
            rw [shootLevels_node_get_zero hi hrest]; exact ha_cs
        omega
      have hsucc_card : ∀ j : Fin rest.length,
          (markedAlongPath (.node cs) (i :: rest) hvalid j.succ).card =
            (markedAlongPath (cs.get idx).2 rest hrest j).card := by
        intro j
        refine Finset.card_nbij (fun k : Fin (i :: rest).length ↦
          if hk : 0 < k.val then
            ⟨k.val - 1, by have hlt := k.isLt; simp only [List.length_cons] at hlt; omega⟩
          else ⟨0, by have := j.isLt; omega⟩) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_coe, mem_markedAlongPath] at hk ⊢
          have hk0 : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk.1
          simp only [hk0, ↓reduceDIte]
          refine ⟨by change j.val < k.val - 1; have := hk.1; simp [Fin.lt_def] at this; omega, ?_⟩
          obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.pos_iff_ne_zero.mp hk0)
          have hk_sub : (⟨k'.succ.val - 1, by have hlt := k'.succ.isLt; omega⟩ :
              Fin rest.length) = k' := Fin.ext (by simp)
          rw [hk_sub]
          have h1 := pathLabels_node_get_succ hi hrest k'
          have h2 := shootLevels_node_get_succ hi hrest j
          rw [← h1, ← h2]
          exact hk.2
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, mem_markedAlongPath] at hk₁ hk₂
          have h1 : 0 < k₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk₁.1
          have h2 : 0 < k₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk₂.1
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
          exact Fin.ext (by omega)
        · intro k' hk'
          simp only [Finset.mem_coe, mem_markedAlongPath] at hk'
          refine ⟨k'.succ, ?_, ?_⟩
          · simp only [Finset.mem_coe, mem_markedAlongPath]
            refine ⟨Fin.succ_lt_succ_iff.mpr hk'.1, ?_⟩
            rw [pathLabels_node_get_succ hi hrest k', shootLevels_node_get_succ hi hrest j]
            exact hk'.2
          · simp
      rw [hfactor, hroot_prob, hS_eq, ih (cs.get idx) (List.get_mem cs idx) hsubT hrest]
      symm
      refine (Fin.prod_univ_succ (n := rest.length)
        (fun j : Fin (i :: rest).length ↦
          (1 : ℝ) / ((markedAlongPath (.node cs) (i :: rest) hp j).card + 1))).trans ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hsucc_card j]

/-- For a `(3, X)`-tree, every strict ancestor `v_j` on a path `p` marks at most `2` edges along
`p` (`|N_u(v_j)| ≤ 2`) (`sections/monotone.tex:244`). -/
theorem card_markedAlongPath_le_two [DecidableEq X] {d : ℕ} {T : LTree X} {pv : Finset X}
    (hT : IsKXTreeAux 3 T pv d) {p : List ℕ} (hp : ValidPath T p) (j : Fin p.length) :
    (markedAlongPath T p hp j).card ≤ 2 := by
  have hnd_path := (pathLabels_nodup_and_disjoint hT hp).1
  have hshoot_le : ((shootLevels T p).get (j.cast (length_shootLevels hp).symm)).length ≤ 3 :=
    (shootLevels_nodup_and_le hT hp _ (List.get_mem _ _)).2
  have hj_in_shoot : ∀ {T' : LTree X} {q : List ℕ} (hq : ValidPath T' q) (m : Fin q.length),
      (pathLabels T' q).get (m.cast (length_pathLabels hq).symm) ∈
        (shootLevels T' q).get (m.cast (length_shootLevels hq).symm) := by
    intro T'
    induction T' using LTree.ind with
    | hleaf _ =>
      intro q hq m
      cases q with
      | nil => exact Fin.elim0 m
      | cons _ _ => exact hq.elim
    | hnode cs ih =>
      intro q hq m
      cases q with
      | nil => exact Fin.elim0 m
      | cons i rest =>
        obtain ⟨hi, hrest⟩ := hq
        refine Fin.cases ?_ ?_ m
        · rw [pathLabels_node_get_zero hi hrest, shootLevels_node_get_zero hi hrest]
          exact List.mem_map.mpr ⟨cs.get ⟨i, hi⟩, List.get_mem cs ⟨i, hi⟩, rfl⟩
        · intro m'
          rw [pathLabels_node_get_succ hi hrest m', shootLevels_node_get_succ hi hrest m']
          exact ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) hrest m'
  let img : Finset X := (insert j (markedAlongPath T p hp j)).image fun k ↦
    (pathLabels T p).get (k.cast (length_pathLabels hp).symm)
  have hj_not_mem : j ∉ markedAlongPath T p hp j := by
    simp [mem_markedAlongPath]
  have himg_card : img.card = (markedAlongPath T p hp j).card + 1 := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦
      Fin.ext (by simpa using congrArg Fin.val ((List.Nodup.get_inj_iff hnd_path).mp h))),
      Finset.card_insert_of_notMem hj_not_mem]
  have himg_sub : img ⊆ ((shootLevels T p).get (j.cast (length_shootLevels hp).symm)).toFinset := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [List.mem_toFinset]
    rw [Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact hj_in_shoot hp k
    · exact (mem_markedAlongPath.mp hk).2
  have hle := (Finset.card_le_card himg_sub).trans (List.toFinset_card_le _)
  omega

/-- Key single-factor inequality: for `m ≤ 2`, `1 / (m + 1) ≤ λ ^ m`. -/
private lemma inv_add_one_le_lam_pow {m : ℕ} (hm : m ≤ 2) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ lam ^ m := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · norm_num
  · simp only [Nat.cast_one, pow_one]
    linarith [lam_gt]
  · simp only [Nat.cast_ofNat, lam_sq]
    norm_num

/-- **Lemma `lemma:double-marking-weight` (`sections/non-monotone.tex:102-113`)**:
For any valid path `p` in a `(3, X)`-tree `T`,
`σ(P_{ru}) ≤ λ ^ (W(P_{ru}) + W_{\ge 2}(P_{ru}))`. -/
theorem survivalProb_le_lam_pow_doubleWeight [DecidableEq X] {d : ℕ} {T : LTree X} {pv : Finset X}
    (hT : IsKXTreeAux 3 T pv d) {p : List ℕ} (hp : ValidPath T p) :
    survivalProb T p ≤ lam ^ (pathWeight T p hp + pathDoubleWeight T p hp) := by
  rw [survivalProb_eq_prod hT hp]
  have hprod_le :
      (∏ j : Fin p.length, (1 : ℝ) / ((markedAlongPath T p hp j).card + 1)) ≤
        ∏ j : Fin p.length, lam ^ (markedAlongPath T p hp j).card := by
    have hgen : ∀ s : Finset (Fin p.length),
        (∏ j ∈ s, (1 : ℝ) / ((markedAlongPath T p hp j).card + 1)) ≤
          ∏ j ∈ s, lam ^ (markedAlongPath T p hp j).card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (inv_add_one_le_lam_pow (card_markedAlongPath_le_two hT hp j)) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (pow_nonneg lam_pos.le _)
    exact hgen Finset.univ
  rw [Finset.prod_pow_eq_pow_sum, sum_card_markedAlongPath_eq_sum_edgeMarkCount] at hprod_le
  refine hprod_le.trans ?_
  have hexp : pathWeight T p hp + pathDoubleWeight T p hp ≤
      ∑ k : Fin p.length, edgeMarkCountAlongPath T p hp k := by
    rw [pathWeight_add_pathDoubleWeight_eq_sum]
    exact Finset.sum_le_sum fun k _ ↦ Nat.min_le_left _ _
  exact pow_le_pow_of_le_one lam_pos.le lam_lt_one.le hexp

/-- **Lemma `path-pessim` (`sections/monotone.tex:226-265`)**:
For any valid path `p` in a `(3, X)`-tree `T`, `σ(P_{ru}) ≤ λ ^ W(P_{ru})`. -/
theorem survivalProb_le_lam_pow_weight [DecidableEq X] {d : ℕ} {T : LTree X} {pv : Finset X}
    (hT : IsKXTreeAux 3 T pv d) {p : List ℕ} (hp : ValidPath T p) :
    survivalProb T p ≤ lam ^ pathWeight T p hp :=
  (survivalProb_le_lam_pow_doubleWeight hT hp).trans
    (pow_le_pow_of_le_one lam_pos.le lam_lt_one.le (Nat.le_add_right _ _))

/-- Pessimistic single-marking survival value `σ'(T)` under the independent `λ`-marking process
(`sections/monotone.tex:219-221`). -/
@[expose] noncomputable def singleMarkedSurvivalVal [DecidableEq X] {k d : ℕ} (T : LTree X)
    (_hT : IsKXTree k d T) : ℝ :=
  ∑ p ∈ (allLeafPaths T).toFinset,
    by classical exact
      if hp : IsLeafPath T p then lam ^ pathWeight T p (ValidPath.of_isLeafPath hp) else 0

theorem singleMarkedSurvivalVal_eq [DecidableEq X] {k d : ℕ} (T : LTree X)
    (hT : IsKXTree k d T) :
    singleMarkedSurvivalVal T hT =
      ∑ p ∈ (allLeafPaths T).toFinset,
        by classical exact
          if hp : IsLeafPath T p then lam ^ pathWeight T p (ValidPath.of_isLeafPath hp) else 0 :=
  rfl

/-- Pessimistic double-marking survival value
`σ''(T) = ∑_{v leaf} λ^{W(P_{rv}) + W_{\ge 2}(P_{rv})}`. -/
@[expose] noncomputable def doubleMarkedSurvivalVal [DecidableEq X] {k d : ℕ} (T : LTree X)
    (_hT : IsKXTree k d T) : ℝ :=
  ∑ p ∈ (allLeafPaths T).toFinset,
    by classical exact
      if hp : IsLeafPath T p then
        lam ^ (pathWeight T p (ValidPath.of_isLeafPath hp) +
          pathDoubleWeight T p (ValidPath.of_isLeafPath hp))
      else 0

theorem doubleMarkedSurvivalVal_eq [DecidableEq X] {k d : ℕ} (T : LTree X)
    (hT : IsKXTree k d T) :
    doubleMarkedSurvivalVal T hT =
      ∑ p ∈ (allLeafPaths T).toFinset,
        by classical exact
          if hp : IsLeafPath T p then
            lam ^ (pathWeight T p (ValidPath.of_isLeafPath hp) +
              pathDoubleWeight T p (ValidPath.of_isLeafPath hp))
          else 0 := rfl

theorem treeSurvivalVal_le_doubleMarkedSurvivalVal [DecidableEq X] {d : ℕ} (T : LTree X)
    (hT : IsKXTree 3 d T) :
    treeSurvivalVal T ≤ doubleMarkedSurvivalVal T hT := by
  unfold treeSurvivalVal doubleMarkedSurvivalVal
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hleaf : IsLeafPath T p := mem_allLeafPaths_iff.mp (List.mem_toFinset.mp hp)
  simp only [hleaf, ↓reduceDIte]
  exact survivalProb_le_lam_pow_doubleWeight hT (ValidPath.of_isLeafPath hleaf)

theorem treeSurvivalVal_le_singleMarkedSurvivalVal [DecidableEq X] {d : ℕ} (T : LTree X)
    (hT : IsKXTree 3 d T) :
    treeSurvivalVal T ≤ singleMarkedSurvivalVal T hT := by
  unfold treeSurvivalVal singleMarkedSurvivalVal
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hleaf : IsLeafPath T p := mem_allLeafPaths_iff.mp (List.mem_toFinset.mp hp)
  simp only [hleaf, ↓reduceDIte]
  exact survivalProb_le_lam_pow_weight hT (ValidPath.of_isLeafPath hleaf)

end TreeSearchAndProb

end Papers.arxiv_2403_09134
