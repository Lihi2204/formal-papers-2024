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

public import Papers.arxiv_2403_09134.Defs
public import Papers.arxiv_2403_09134.RecurrenceBase
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transversal Trees, TreeSearch, and Random Tree-Edge Orderings

This module formalizes Section 3 (`sections/transversal-tree.tex`), Subsection 4.1 and basic shoot
bounds of Section 4 (`sections/monotone.tex`), and the uniform-weight and double-marking survival
bounds of Section 5 (`sections/non-monotone.tex`) of `arXiv:2403.09134`.

## Main definitions

* `Papers.arxiv_2403_09134.LTree`: rooted edge-labeled trees with boolean `isBot` marker on
  leaves (`(k, X)`-trees).
* `Papers.arxiv_2403_09134.IsKXTree`, `IsTransversalTree`: `(k, X)`-trees and transversal trees
  for a `k`-CNF `F`.
* `Papers.arxiv_2403_09134.simplifyCNF`, `buildTransversalTree`: simplification of a CNF under a
  partial all-1 assignment and clause-selector transversal tree construction.
* `Papers.arxiv_2403_09134.EdgeOrdering`, `treeSearch`, `leavesVisited`: dependent product of
  local child-edge permutations and the pruned `TreeSearch` enumeration algorithm.
* `Papers.arxiv_2403_09134.markingSet`, `markedAlongPath`, `pathWeight`, `pathDoubleWeight`,
  `shootWeight`, `shootUniformWeight`: edge markings, path weights, and shoot uniform weights.
* `Papers.arxiv_2403_09134.survivalProb`, `edgeSurvivalProb`, `treeSurvivalVal`,
  `expectedLeavesVisited`: exact survival probabilities under the uniform random edge ordering.

## Main results

* `Papers.arxiv_2403_09134.buildTransversalTree_isTransversalTree`: Proposition
  `prop:general-tree-existence` (`sections/transversal-tree.tex:168-183`).
* `Papers.arxiv_2403_09134.treeTransversals_eq_minTransversals`: Fact
  (`sections/transversal-tree.tex:116-119`), `Γ(T) = Γ(F)`.
* `Papers.arxiv_2403_09134.treeSearch_count_eq_one`: Fact
  (`sections/transversal-tree.tex:252-256`), `TreeSearch` outputs every minimum-size transversal
  of `F` exactly once for every tree-edge ordering `π`.
* `Papers.arxiv_2403_09134.expectedLeavesVisited_eq_treeSurvivalVal` and
  `numMinTransversals_le_treeSurvivalVal`: Fact `fact:ntrans-tree` (`sections/monotone.tex:50-60`).
* `Papers.arxiv_2403_09134.edgeSurvivalProb_eq`: Fact (`sections/monotone.tex:90-92`),
  `σ(e) = 2^{-|M(e)|}`.
* `Papers.arxiv_2403_09134.survivalProb_eq_prod`: Fact `fact:path-prob`
  (`sections/monotone.tex:101-115`), `σ(P_{ru}) = ∏_v 1 / (|N_u(v)| + 1)`.
* `Papers.arxiv_2403_09134.survivalProb_le_lam_pow_weight` (`path-pessim`) and
  `survivalProb_le_lam_pow_doubleWeight` (`lemma:double-marking-weight`).
* `Papers.arxiv_2403_09134.shootWeight_ge` (`fact:shoot-extended-weight-lower-bound`) and
  `shootUniformWeight_ge` (`fact:shoot-uniform-extended-weight-lower-bound`).
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib.Logic.PL Finset

/-! ### Permutation counting lemma for uniform child-edge orderings -/

section PermCounting

/-- Among all permutations `σ : Equiv.Perm (Fin d)`, the fraction placing a fixed element `i₀`
strictly before every element of a disjoint subset `S` (`i₀ ∉ S`) is `1 / (|S| + 1)`. -/
theorem card_perm_lt_on_finset {d : ℕ} (i₀ : Fin d) (S : Finset (Fin d)) (hi₀ : i₀ ∉ S) :
    ((S.card + 1 : ℕ) : ℝ) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ ∀ j ∈ S, σ i₀ < σ j).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) := by
  classical
  set T : Finset (Fin d) := insert i₀ S
  have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hi₀
  have hTne : T.Nonempty := ⟨i₀, Finset.mem_insert_self i₀ S⟩
  -- For each `t ∈ T`, let `fiber t` be the set of permutations minimizing on `T` at `t`.
  let fiber : Fin d → Finset (Equiv.Perm (Fin d)) := fun t ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ ∀ j ∈ T, σ t ≤ σ j
  have hfiber_i0 : fiber i₀ =
      Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ ∀ j ∈ S, σ i₀ < σ j := by
    ext σ
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert]
    constructor
    · intro h j hj
      have hle := h j (Or.inr hj)
      have hne : σ i₀ ≠ σ j := fun heq ↦ hi₀ ((σ.injective heq) ▸ hj)
      exact lt_of_le_of_ne hle hne
    · rintro h j (rfl | hj)
      · exact le_rfl
      · exact (h j hj).le
  -- Every `t ∈ T` has the same fiber size as `i₀`, via right-multiplication by `Equiv.swap i₀ t`.
  have hfiber_card : ∀ t ∈ T, (fiber t).card = (fiber i₀).card := by
    intro t ht
    refine Finset.card_nbij' (fun σ ↦ σ * Equiv.swap i₀ t) (fun σ ↦ σ * Equiv.swap i₀ t)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hswap_mem : Equiv.swap i₀ t j ∈ T := by
        by_cases h1 : j = i₀
        · subst h1; simpa using ht
        · by_cases h2 : j = t
          · subst h2; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self i₀ S
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hσ _ hswap_mem
    · intro σ hσ
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hswap_mem : Equiv.swap i₀ t j ∈ T := by
        by_cases h1 : j = i₀
        · subst h1; simpa using ht
        · by_cases h2 : j = t
          · subst h2; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self i₀ S
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hσ _ hswap_mem
    · intro σ _; ext x; simp
    · intro σ _; ext x; simp
  -- The fibers over `t ∈ T` partition `Finset.univ : Finset (Equiv.Perm (Fin d))`.
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin d)) fiber := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (fiber t₁) (fiber t₂)
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have le1 := (Finset.mem_filter.mp h1).2 t₂ ht₂
    have le2 := (Finset.mem_filter.mp h2).2 t₁ ht₁
    exact hne (σ.injective (le_antisymm le1 le2))
  have hbiUnion : T.biUnion fiber = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨t, htT, htmin⟩ := T.exists_min_image σ hTne
    exact ⟨t, htT, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, htmin⟩⟩
  have hcard_nat : (S.card + 1) * (fiber i₀).card = Fintype.card (Equiv.Perm (Fin d)) := by
    rw [← hTcard, ← Finset.card_univ, ← hbiUnion, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  rw [← hfiber_i0]
  exact_mod_cast hcard_nat

end PermCounting

/-! ### Labeled trees (`LTree`), `(k, X)`-trees, paths, and markings -/

section LTreeDefs

/-- A finite rooted edge-labeled tree with variable labels in `X` and an `isBot` flag on leaves
marking empty-clause dead ends (`sections/transversal-tree.tex:36-61`). -/
inductive LTree (X : Type*) where
  | leaf (isBot : Bool) : LTree X
  | node (children : List (X × LTree X)) : LTree X

variable {X : Type*}

/-- Any child subtree of an internal `LTree` node has strictly smaller `sizeOf`. -/
theorem sizeOf_child_lt {cs : List (X × LTree X)} {p : X × LTree X}
    (hp : p ∈ cs) : sizeOf p.2 < sizeOf (LTree.node cs) := by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨a, T'⟩; simp
  have h3 : sizeOf cs < sizeOf (LTree.node cs) := by simp
  omega

/-- Structural induction principle for the nested inductive type `LTree`. -/
theorem LTree.ind {P : LTree X → Prop}
    (hleaf : ∀ b, P (.leaf b))
    (hnode : ∀ cs, (∀ p ∈ cs, P p.2) → P (.node cs)) :
    ∀ T : LTree X, P T
  | .leaf b => hleaf b
  | .node cs => hnode cs fun p _hp ↦ LTree.ind hleaf hnode p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt _hp

/-- Structural `(k, X)`-tree invariant starting from accumulated path variables `pathVars` with
remaining valid-leaf depth `remDepth` (`sections/transversal-tree.tex:36-61`). -/
@[expose] def IsKXTreeAux [DecidableEq X] (k : ℕ) : LTree X → Finset X → ℕ → Prop
  | .leaf false, _, remDepth => remDepth = 0
  | .leaf true, _, _ => True
  | .node cs, pathVars, remDepth =>
    0 < cs.length ∧
    cs.length ≤ k ∧
    (cs.map Prod.fst).Nodup ∧
    0 < remDepth ∧
    (∀ p, p ∈ cs → p.1 ∉ pathVars ∧ IsKXTreeAux k p.2 (insert p.1 pathVars) (remDepth - 1))
termination_by T _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt ‹_›

/-- A tree `T` is a `(k, X)`-tree of valid-leaf depth `d` when it satisfies all five properties of
Definition `(k, X)`-trees (`sections/transversal-tree.tex:36-61`). -/
@[expose] def IsKXTree [DecidableEq X] (k d : ℕ) (T : LTree X) : Prop :=
  IsKXTreeAux k T ∅ d

theorem isKXTreeAux_leaf_false [DecidableEq X] (k : ℕ) (pv : Finset X) (d : ℕ) :
    IsKXTreeAux k (.leaf false) pv d ↔ d = 0 := by
  rw [IsKXTreeAux]

theorem isKXTreeAux_leaf_true [DecidableEq X] (k : ℕ) (pv : Finset X) (d : ℕ) :
    IsKXTreeAux k (.leaf true) pv d ↔ True := by
  rw [IsKXTreeAux]

theorem isKXTreeAux_node [DecidableEq X] (k : ℕ) (cs : List (X × LTree X))
    (pv : Finset X) (d : ℕ) :
    IsKXTreeAux k (.node cs) pv d ↔
      0 < cs.length ∧ cs.length ≤ k ∧ (cs.map Prod.fst).Nodup ∧ 0 < d ∧
      ∀ p ∈ cs, p.1 ∉ pv ∧ IsKXTreeAux k p.2 (insert p.1 pv) (d - 1) := by
  rw [IsKXTreeAux]

theorem isKXTree_iff [DecidableEq X] (k d : ℕ) (T : LTree X) :
    IsKXTree k d T ↔ IsKXTreeAux k T ∅ d := Iff.rfl

/-- A `(k, X)`-tree is uniform `k`-regular of depth `d` when every non-leaf has exactly `k`
children and every leaf has `isBot = false` at depth `d` (as in monotone `k`-CNFs). -/
@[expose] def IsRegularKXTreeAux [DecidableEq X] (k : ℕ) : LTree X → Finset X → ℕ → Prop
  | .leaf false, _, remDepth => remDepth = 0
  | .leaf true, _, _ => False
  | .node cs, pathVars, remDepth =>
    cs.length = k ∧
    (cs.map Prod.fst).Nodup ∧
    0 < remDepth ∧
    (∀ p, p ∈ cs → p.1 ∉ pathVars ∧ IsRegularKXTreeAux k p.2 (insert p.1 pathVars) (remDepth - 1))
termination_by T _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt ‹_›

/-- Regular `(k, X)`-tree of depth `d`. -/
@[expose] def IsRegularKXTree [DecidableEq X] (k d : ℕ) (T : LTree X) : Prop :=
  IsRegularKXTreeAux k T ∅ d

theorem IsRegularKXTreeAux.toKXTreeAux [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {T : LTree X} {pathVars : Finset X} {d : ℕ} (h : IsRegularKXTreeAux k T pathVars d) :
    IsKXTreeAux k T pathVars d := by
  induction T using LTree.ind generalizing pathVars d with
  | hleaf b =>
    cases b with
    | false =>
      unfold IsRegularKXTreeAux at h
      unfold IsKXTreeAux
      exact h
    | true =>
      unfold IsRegularKXTreeAux at h
      exact h.elim
  | hnode cs ih =>
    unfold IsRegularKXTreeAux at h
    unfold IsKXTreeAux
    obtain ⟨hlen, hnd, hd, hch⟩ := h
    refine ⟨by omega, by omega, hnd, hd, fun p hp ↦ ?_⟩
    exact ⟨(hch p hp).1, ih p hp (hch p hp).2⟩

/-- All valid (non-bot) leaf variable sets of a tree `T`, accumulated from `pathVars`. -/
@[expose] def nonBotLeafSetsAux [DecidableEq X] : LTree X → Finset X → List (Finset X)
  | .leaf false, pathVars => [pathVars]
  | .leaf true, _ => []
  | .node cs, pathVars =>
    cs.attach.flatMap fun ⟨p, _⟩ ↦ nonBotLeafSetsAux p.2 (insert p.1 pathVars)
termination_by T _ => sizeOf T
decreasing_by exact sizeOf_child_lt ‹_›

/-- List of all leaf paths in `T` (each path is a list of child indices). -/
@[expose] def allLeafPaths : LTree X → List (List ℕ)
  | .leaf _ => [[]]
  | .node cs =>
    (List.finRange cs.length).flatMap fun i ↦
      (allLeafPaths (cs.get i).2).map fun rest ↦ i.val :: rest
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

theorem allLeafPaths_leaf (b : Bool) : allLeafPaths (X := X) (.leaf b) = [[]] := by
  rw [allLeafPaths]

theorem allLeafPaths_node (cs : List (X × LTree X)) :
    allLeafPaths (.node cs) =
      (List.finRange cs.length).flatMap fun i ↦
        (allLeafPaths (cs.get i).2).map fun rest ↦ i.val :: rest := by
  rw [allLeafPaths]

/-- Whether a list of child indices `p` identifies a valid node of `T`. -/
@[expose] def ValidPath : LTree X → List ℕ → Prop
  | _, [] => True
  | .leaf _, _ :: _ => False
  | .node cs, i :: rest => ∃ hi : i < cs.length, ValidPath (cs.get ⟨i, hi⟩).2 rest

/-- Whether `p` identifies a leaf of `T`. -/
@[expose] def IsLeafPath : LTree X → List ℕ → Prop
  | .leaf _, [] => True
  | .leaf _, _ :: _ => False
  | .node _, [] => False
  | .node cs, i :: rest => ∃ hi : i < cs.length, IsLeafPath (cs.get ⟨i, hi⟩).2 rest

theorem ValidPath.of_isLeafPath {T : LTree X} {p : List ℕ} (h : IsLeafPath T p) :
    ValidPath T p := by
  induction T using LTree.ind generalizing p with
  | hleaf b =>
    cases p with
    | nil => trivial
    | cons _ _ => exact h
  | hnode cs ih =>
    cases p with
    | nil => exact h.elim
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := h
      exact ⟨hi, ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) hrest⟩

theorem mem_allLeafPaths_iff {T : LTree X} {p : List ℕ} :
    p ∈ allLeafPaths T ↔ IsLeafPath T p := by
  induction T using LTree.ind generalizing p with
  | hleaf b =>
    cases p <;> simp [allLeafPaths, IsLeafPath]
  | hnode cs ih =>
    cases p with
    | nil => simp [allLeafPaths, IsLeafPath]
    | cons i rest =>
      simp only [allLeafPaths, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.cons.injEq, IsLeafPath]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        exact ⟨j.isLt, (ih (cs.get j) (List.get_mem cs j)).mp hq⟩
      · rintro ⟨hi, hrest⟩
        exact ⟨⟨i, hi⟩, rest,
          (ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩)).mpr hrest, rfl, rfl⟩

theorem nodup_allLeafPaths (T : LTree X) : (allLeafPaths T).Nodup := by
  induction T using LTree.ind with
  | hleaf _ => simp [allLeafPaths]
  | hnode cs ih =>
    rw [allLeafPaths, List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · exact (ih (cs.get i) (List.get_mem cs i)).map fun _ _ h ↦
        (List.cons.inj h).2
    · refine (List.nodup_finRange cs.length).pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
      intro p hp1 hp2
      rw [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hij (Fin.ext (List.cons.inj heq).1.symm)

/-- Subtree of `T` rooted at node `p` (defaults to `.leaf true` if `p` is invalid). -/
@[expose] def subtreeAt : LTree X → List ℕ → LTree X
  | T, [] => T
  | .leaf _, _ :: _ => .leaf true
  | .node cs, i :: rest =>
    if hi : i < cs.length then subtreeAt (cs.get ⟨i, hi⟩).2 rest else .leaf true

/-- List of edge labels along the path `p` from root to node `p`. -/
@[expose] def pathLabels : LTree X → List ℕ → List X
  | _, [] => []
  | .leaf _, _ :: _ => []
  | .node cs, i :: rest =>
    if hi : i < cs.length then
      (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest
    else []

/-- Sequence of child-label lists along all strict ancestors of `p` (the shoot `S_{rp}`). -/
@[expose] def shootLevels : LTree X → List ℕ → List (List X)
  | _, [] => []
  | .leaf _, _ :: _ => []
  | .node cs, i :: rest =>
    if hi : i < cs.length then
      (cs.map Prod.fst) :: shootLevels (cs.get ⟨i, hi⟩).2 rest
    else []

theorem pathLabels_nil (T : LTree X) : pathLabels T [] = [] := rfl

theorem pathLabels_leaf (b : Bool) (p : List ℕ) : pathLabels (X := X) (.leaf b) p = [] := by
  cases p <;> rfl

theorem pathLabels_node_cons (cs : List (X × LTree X)) (i : ℕ) (rest : List ℕ) :
    pathLabels (.node cs) (i :: rest) =
      if hi : i < cs.length then
        (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest
      else [] := rfl

theorem shootLevels_nil (T : LTree X) : shootLevels T [] = [] := rfl

theorem shootLevels_leaf (b : Bool) (p : List ℕ) : shootLevels (X := X) (.leaf b) p = [] := by
  cases p <;> rfl

theorem shootLevels_node_cons (cs : List (X × LTree X)) (i : ℕ) (rest : List ℕ) :
    shootLevels (.node cs) (i :: rest) =
      if hi : i < cs.length then
        (cs.map Prod.fst) :: shootLevels (cs.get ⟨i, hi⟩).2 rest
      else [] := rfl

theorem length_pathLabels {T : LTree X} {p : List ℕ} (h : ValidPath T p) :
    (pathLabels T p).length = p.length := by
  induction T using LTree.ind generalizing p with
  | hleaf _ =>
    cases p with
    | nil => rfl
    | cons _ _ => exact h.elim
  | hnode cs ih =>
    cases p with
    | nil => rfl
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := h
      simp only [pathLabels, hi, ↓reduceDIte, List.length_cons]
      rw [ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) hrest]

theorem length_shootLevels {T : LTree X} {p : List ℕ} (h : ValidPath T p) :
    (shootLevels T p).length = p.length := by
  induction T using LTree.ind generalizing p with
  | hleaf _ =>
    cases p with
    | nil => rfl
    | cons _ _ => exact h.elim
  | hnode cs ih =>
    cases p with
    | nil => rfl
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := h
      simp only [shootLevels, hi, ↓reduceDIte, List.length_cons]
      rw [ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) hrest]

/-- The marking set `M(e)` of an edge labeled `a` leaving node `p`: the set of strict ancestor
levels `j < p.length` whose child-edge labels include `a` (`sections/monotone.tex:71-79`). -/
@[expose] def markingSet [DecidableEq X] (T : LTree X) (p : List ℕ) (a : X) :
    Finset (Fin (shootLevels T p).length) :=
  Finset.univ.filter fun j ↦ a ∈ (shootLevels T p).get j

/-- Multiplicity `|M(e)|` of edge label `a` in a shoot `levels : List (List X)`. -/
@[expose] def shootLabelCount [DecidableEq X] (levels : List (List X)) (a : X) : ℕ :=
  levels.countP fun L ↦ decide (a ∈ L)

theorem shootLabelCount_nil [DecidableEq X] (a : X) : shootLabelCount ([] : List (List X)) a = 0 :=
  rfl

theorem shootLabelCount_cons [DecidableEq X] (L : List X) (Ls : List (List X)) (a : X) :
    shootLabelCount (L :: Ls) a = (if a ∈ L then 1 else 0) + shootLabelCount Ls a := by
  unfold shootLabelCount
  rw [List.countP_cons]
  by_cases h : a ∈ L <;> simp [h, Nat.add_comm]

theorem shootLabelCount_append [DecidableEq X] (Ls₁ Ls₂ : List (List X)) (a : X) :
    shootLabelCount (Ls₁ ++ Ls₂) a = shootLabelCount Ls₁ a + shootLabelCount Ls₂ a := by
  unfold shootLabelCount
  exact List.countP_append

theorem card_markingSet_eq_shootLabelCount [DecidableEq X] (T : LTree X) (p : List ℕ) (a : X) :
    (markingSet T p a).card = shootLabelCount (shootLevels T p) a := by
  classical
  unfold markingSet shootLabelCount
  induction shootLevels T p with
  | nil => simp
  | cons L rest ih =>
    rw [List.countP_cons, ← ih]
    simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : a ∈ L
    · simp [h, Nat.add_comm]
    · simp [h]

/-- For a path `p` to node `u` and a strict ancestor level `j`, the set `N_u(v_j)` of edges along
`P_{ru}` strictly below `v_j` that `v_j` marks (`sections/monotone.tex:94-99`). -/
@[expose] def markedAlongPath [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p)
    (j : Fin p.length) : Finset (Fin p.length) :=
  Finset.univ.filter fun k ↦
    j < k ∧ (pathLabels T p).get (k.cast (length_pathLabels h).symm) ∈
      (shootLevels T p).get (j.cast (length_shootLevels h).symm)

/-- Marking count `|M(e_k)|` of the `k`-th edge along path `p`. -/
@[expose] def edgeMarkCountAlongPath [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p)
    (k : Fin p.length) : ℕ :=
  (Finset.univ.filter fun j : Fin p.length ↦
    j < k ∧ (pathLabels T p).get (k.cast (length_pathLabels h).symm) ∈
      (shootLevels T p).get (j.cast (length_shootLevels h).symm)).card

/-- Path weight `W(P_{ru})`: number of marked edges (`|M(e)| ≥ 1`) along path `p`
(`sections/monotone.tex:127-135`). -/
@[expose] def pathWeight [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p) : ℕ :=
  (Finset.univ.filter fun k : Fin p.length ↦ 1 ≤ edgeMarkCountAlongPath T p h k).card

/-- Double-marking path weight `W_{\ge 2}(P_{ru})`: number of edges with `|M(e)| ≥ 2` along `p`
(`sections/non-monotone.tex:53-56`). -/
@[expose] def pathDoubleWeight [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p) : ℕ :=
  (Finset.univ.filter fun k : Fin p.length ↦ 2 ≤ edgeMarkCountAlongPath T p h k).card

theorem mem_markedAlongPath [DecidableEq X] {T : LTree X} {p : List ℕ} {h : ValidPath T p}
    {j k : Fin p.length} :
    k ∈ markedAlongPath T p h j ↔
      j < k ∧ (pathLabels T p).get (k.cast (length_pathLabels h).symm) ∈
        (shootLevels T p).get (j.cast (length_shootLevels h).symm) := by
  simp [markedAlongPath]

theorem edgeMarkCountAlongPath_eq_card [DecidableEq X] (T : LTree X) (p : List ℕ)
    (h : ValidPath T p) (k : Fin p.length) :
    edgeMarkCountAlongPath T p h k =
      (Finset.univ.filter fun j : Fin p.length ↦
        j < k ∧ (pathLabels T p).get (k.cast (length_pathLabels h).symm) ∈
          (shootLevels T p).get (j.cast (length_shootLevels h).symm)).card := rfl

theorem pathWeight_eq_card [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p) :
    pathWeight T p h =
      (Finset.univ.filter fun k : Fin p.length ↦ 1 ≤ edgeMarkCountAlongPath T p h k).card := rfl

theorem pathDoubleWeight_eq_card [DecidableEq X] (T : LTree X) (p : List ℕ) (h : ValidPath T p) :
    pathDoubleWeight T p h =
      (Finset.univ.filter fun k : Fin p.length ↦ 2 ≤ edgeMarkCountAlongPath T p h k).card := rfl

theorem pathWeight_add_pathDoubleWeight_eq_sum [DecidableEq X] (T : LTree X) (p : List ℕ)
    (h : ValidPath T p) :
    pathWeight T p h + pathDoubleWeight T p h =
      ∑ k : Fin p.length, min (edgeMarkCountAlongPath T p h k) 2 := by
  unfold pathWeight pathDoubleWeight
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcase : ∀ m : ℕ, (if 1 ≤ m then 1 else 0) + (if 2 ≤ m then 1 else 0) = min m 2 := by
    intro m; split_ifs <;> omega
  exact hcase (edgeMarkCountAlongPath T p h k)

/-- Double-counting identity: `∑_j |N_u(v_j)| = ∑_k |M(e_k)|`. -/
theorem sum_card_markedAlongPath_eq_sum_edgeMarkCount [DecidableEq X]
    (T : LTree X) (p : List ℕ) (h : ValidPath T p) :
    ∑ j : Fin p.length, (markedAlongPath T p h j).card =
      ∑ k : Fin p.length, edgeMarkCountAlongPath T p h k := by
  classical
  simp only [markedAlongPath, edgeMarkCountAlongPath, Finset.card_filter]
  exact Finset.sum_comm

/-- Number of marked edges in a shoot `levels` (counted level by level): an edge labeled `a` at
level `k` is marked iff `a` already appeared in some earlier level `< k`. -/
@[expose] def shootWeightOfLevels [DecidableEq X] : List (List X) → List X → ℕ
  | [], _ => 0
  | L :: rest, seen =>
    (L.countP fun a ↦ decide (a ∈ seen)) + shootWeightOfLevels rest (L ++ seen)

/-- Shoot weight `W(S_{ru})` (`sections/monotone.tex:132-133`). -/
@[expose] def shootWeight [DecidableEq X] (T : LTree X) (p : List ℕ) : ℕ :=
  shootWeightOfLevels (shootLevels T p) []

/-- Total number of edges in the shoot `S_{ru}`. -/
@[expose] def shootEdgeCount (T : LTree X) (p : List ℕ) : ℕ :=
  ((shootLevels T p).map List.length).sum

/-- Uniform weight `W^+(S_{ru}) = W(S_{ru}) + 3 * ℓ - a` (`sections/non-monotone.tex:30-34`). -/
@[expose] def shootUniformWeight [DecidableEq X] (T : LTree X) (p : List ℕ) : ℕ :=
  shootWeight T p + (3 * p.length - shootEdgeCount T p)

theorem shootWeightOfLevels_nil [DecidableEq X] (seen : List X) :
    shootWeightOfLevels [] seen = 0 := rfl

theorem shootWeightOfLevels_cons [DecidableEq X] (L : List X) (rest : List (List X))
    (seen : List X) :
    shootWeightOfLevels (L :: rest) seen =
      (L.countP fun a ↦ decide (a ∈ seen)) + shootWeightOfLevels rest (L ++ seen) := rfl

theorem shootWeight_eq [DecidableEq X] (T : LTree X) (p : List ℕ) :
    shootWeight T p = shootWeightOfLevels (shootLevels T p) [] := rfl

theorem shootEdgeCount_eq (T : LTree X) (p : List ℕ) :
    shootEdgeCount T p = ((shootLevels T p).map List.length).sum := rfl

theorem shootUniformWeight_eq [DecidableEq X] (T : LTree X) (p : List ℕ) :
    shootUniformWeight T p = shootWeight T p + (3 * p.length - shootEdgeCount T p) := rfl

private lemma shootWeightOfLevels_add_distinct [DecidableEq X]
    (levels : List (List X)) (seen : List X) (hnd : ∀ L ∈ levels, L.Nodup) :
    (levels.map List.length).sum + seen.toFinset.card =
      shootWeightOfLevels levels seen + (levels.flatten ++ seen).toFinset.card := by
  induction levels generalizing seen with
  | nil => simp [shootWeightOfLevels]
  | cons L rest ih =>
    have hLnd : L.Nodup := hnd L List.mem_cons_self
    have hrest_nd : ∀ L' ∈ rest, L'.Nodup := fun L' hL' ↦ hnd L' (List.mem_cons_of_mem _ hL')
    have hih := ih (L ++ seen) hrest_nd
    simp only [List.map_cons, List.sum_cons, shootWeightOfLevels, List.flatten_cons,
      List.append_assoc]
    -- Count how many elements of `L` are already in `seen` vs new to `seen`.
    have hsplit : L.length + seen.toFinset.card =
        (L.countP fun a ↦ decide (a ∈ seen)) + (L ++ seen).toFinset.card := by
      have hU : (L ++ seen).toFinset = L.toFinset ∪ seen.toFinset := by
        ext x; simp
      have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hLnd
      have hinter : (L.toFinset ∩ seen.toFinset).card = L.countP (fun a ↦ decide (a ∈ seen)) := by
        have hflt : L.toFinset ∩ seen.toFinset = (L.filter fun a ↦ decide (a ∈ seen)).toFinset := by
          ext x; simp
        rw [hflt, List.toFinset_card_of_nodup (hLnd.filter _), List.countP_eq_length_filter]
      have hiu := Finset.card_union_add_card_inter L.toFinset seen.toFinset
      rw [← hU, hcardL, hinter] at hiu
      omega
    have hfin : (rest.flatten ++ (L ++ seen)).toFinset =
        (L ++ (rest.flatten ++ seen)).toFinset := by
      ext x; simp [or_left_comm]
    rw [hfin] at hih
    omega

theorem shootLevels_nodup_and_le [DecidableEq X] {k d : ℕ} {T : LTree X}
    {pathVars : Finset X} (hT : IsKXTreeAux k T pathVars d) {p : List ℕ} (hp : ValidPath T p) :
    (∀ L ∈ shootLevels T p, L.Nodup ∧ L.length ≤ k) := by
  induction T using LTree.ind generalizing pathVars d p with
  | hleaf _ =>
    cases p with
    | nil => simp [shootLevels]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil => simp [shootLevels]
    | cons i rest =>
      obtain ⟨hi, hrest⟩ := hp
      unfold IsKXTreeAux at hT
      obtain ⟨_, hlen, hnd, _, hch⟩ := hT
      simp only [shootLevels, hi, ↓reduceDIte, List.mem_cons]
      rintro L (rfl | hL)
      · exact ⟨hnd, by rw [List.length_map]; exact hlen⟩
      · exact ih _ (List.get_mem cs ⟨i, hi⟩) (hch _ (List.get_mem cs ⟨i, hi⟩)).2 hrest L hL

/-- Core shoot-weight lower bound: for any valid path `p` in a `(k, Fin n)`-tree,
`shootEdgeCount T p ≤ shootWeight T p + n`. -/
theorem shootEdgeCount_le_shootWeight_add [DecidableEq X] [Fintype X] {k d : ℕ} {T : LTree X}
    (hT : IsKXTree k d T) {p : List ℕ} (hp : ValidPath T p) :
    shootEdgeCount T p ≤ shootWeight T p + Fintype.card X := by
  have hnd := fun L hL ↦ (shootLevels_nodup_and_le hT hp L hL).1
  have heq := shootWeightOfLevels_add_distinct (shootLevels T p) [] hnd
  simp only [List.toFinset_nil, Finset.card_empty, add_zero, List.append_nil] at heq
  have hle : (shootLevels T p).flatten.toFinset.card ≤ Fintype.card X := Finset.card_le_univ _
  unfold shootEdgeCount shootWeight
  omega

/-- **Fact `fact:shoot-extended-weight-lower-bound` (`sections/monotone.tex:140-151`)**:
In a regular `(3, Fin n)`-tree of depth `t`, every root-to-leaf shoot has weight `≥ 3t - n`. -/
theorem shootWeight_ge_of_regular {n t : ℕ} {T : LTree (Fin n)}
    (hT : IsRegularKXTree 3 t T) {p : List ℕ} (hp : IsLeafPath T p) :
    3 * t - n ≤ shootWeight T p := by
  have hlen : ∀ {T' : LTree (Fin n)} {pv : Finset (Fin n)} {d' : ℕ} {q : List ℕ},
      IsRegularKXTreeAux 3 T' pv d' → IsLeafPath T' q →
      shootEdgeCount T' q = 3 * d' := by
    intro T'
    induction T' using LTree.ind with
    | hleaf b =>
      intro pv d' q hR hq
      cases b with
      | false =>
        unfold IsRegularKXTreeAux at hR
        cases q with
        | nil => simp [shootEdgeCount, shootLevels, hR]
        | cons _ _ => exact hq.elim
      | true =>
        unfold IsRegularKXTreeAux at hR
        exact hR.elim
    | hnode cs ih =>
      intro pv d' q hR hq
      cases q with
      | nil => exact hq.elim
      | cons i rest =>
        obtain ⟨hi, hrest⟩ := hq
        unfold IsRegularKXTreeAux at hR
        obtain ⟨hclen, _, hdpos, hch⟩ := hR
        simp only [shootEdgeCount, shootLevels, hi, ↓reduceDIte, List.map_cons, List.sum_cons,
          List.length_map]
        have hih := ih _ (List.get_mem cs ⟨i, hi⟩) (hch _ (List.get_mem cs ⟨i, hi⟩)).2 hrest
        unfold shootEdgeCount at hih
        omega
  have hcnt := hlen hT hp
  have hbound :=
    shootEdgeCount_le_shootWeight_add (hT.toKXTreeAux (by omega)) (ValidPath.of_isLeafPath hp)
  rw [hcnt, Fintype.card_fin] at hbound
  omega

/-- **Fact `fact:shoot-uniform-extended-weight-lower-bound` (`sections/non-monotone.tex:38-49`)**:
In any `(3, Fin n)`-tree, every valid path `p` of length `ℓ` has uniform shoot weight
`W^+(S_{ru}) ≥ 3 * ℓ - n` (in particular `≥ 3t - n` for leaves at depth `t`). -/
theorem shootUniformWeight_ge {n d : ℕ} {T : LTree (Fin n)}
    (hT : IsKXTree 3 d T) {p : List ℕ} (hp : ValidPath T p) :
    3 * p.length - n ≤ shootUniformWeight T p := by
  have hcnt_le : shootEdgeCount T p ≤ 3 * p.length := by
    have hprops := shootLevels_nodup_and_le hT hp
    have hsum : ((shootLevels T p).map List.length).sum ≤ 3 * (shootLevels T p).length := by
      have h : ∀ ls : List (List (Fin n)), (∀ L ∈ ls, L.length ≤ 3) →
          (ls.map List.length).sum ≤ 3 * ls.length := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons L ls ih =>
          have hL := hls L List.mem_cons_self
          have hls' := ih fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact h _ fun L hL ↦ (hprops L hL).2
    rw [length_shootLevels hp] at hsum
    exact hsum
  have hbound := shootEdgeCount_le_shootWeight_add hT hp
  rw [Fintype.card_fin] at hbound
  unfold shootUniformWeight
  omega

end LTreeDefs

/-! ### Transversal tree definition and construction (`sections/transversal-tree.tex`) -/

section TransversalTreeConstruction

variable {X : Type*}

/-- Recursive property of a transversal tree for `F`: every minimum-size transversal `Y ∈ Γ(F)`
extending `pathVars` appears as a non-bot leaf in the subtree (`transversal-tree.tex:84-96`). -/
@[expose] def CoversMinTransversalsAux [Fintype X] [DecidableEq X] (F : CNF X) :
    LTree X → Finset X → Prop
  | .leaf false, pathVars =>
    ∀ Y ∈ minTransversals F, pathVars ⊆ Y → pathVars = Y
  | .leaf true, pathVars =>
    ∀ Y ∈ minTransversals F, ¬ pathVars ⊆ Y
  | .node cs, pathVars =>
    (∀ Y ∈ minTransversals F, pathVars ⊆ Y → ∃ p ∈ cs, p.1 ∈ Y) ∧
    (∀ p, p ∈ cs → CoversMinTransversalsAux F p.2 (insert p.1 pathVars))
termination_by T _ => sizeOf T
decreasing_by exact sizeOf_child_lt ‹_›

theorem coversMinTransversalsAux_leaf_false [Fintype X] [DecidableEq X] (F : CNF X)
    (pv : Finset X) :
    CoversMinTransversalsAux F (.leaf false) pv ↔
      ∀ Y ∈ minTransversals F, pv ⊆ Y → pv = Y := by
  rw [CoversMinTransversalsAux]

theorem coversMinTransversalsAux_leaf_true [Fintype X] [DecidableEq X] (F : CNF X)
    (pv : Finset X) :
    CoversMinTransversalsAux F (.leaf true) pv ↔
      ∀ Y ∈ minTransversals F, ¬ pv ⊆ Y := by
  rw [CoversMinTransversalsAux]

theorem coversMinTransversalsAux_node [Fintype X] [DecidableEq X] (F : CNF X)
    (cs : List (X × LTree X)) (pv : Finset X) :
    CoversMinTransversalsAux F (.node cs) pv ↔
      (∀ Y ∈ minTransversals F, pv ⊆ Y → ∃ p ∈ cs, p.1 ∈ Y) ∧
      (∀ p ∈ cs, CoversMinTransversalsAux F p.2 (insert p.1 pv)) := by
  rw [CoversMinTransversalsAux]

/-- A `(k, X)`-tree `T` of depth `τ(F)` is a *transversal tree* for a satisfiable `k`-CNF `F` if
at every node `v`, every minimum-size transversal extending `Q_v` appears as a leaf in `T_v`
(`sections/transversal-tree.tex:84-96`). -/
@[expose] def IsTransversalTree [Fintype X] [DecidableEq X] (k : ℕ) (F : CNF X)
    (T : LTree X) : Prop :=
  IsKXTree k (transversalNumber F) T ∧ CoversMinTransversalsAux F T ∅

/-- A leaf `v` (with variable set `Q_v`) is valid iff `Q_v ∈ Γ(F)`
(`sections/transversal-tree.tex:103-109`). -/
def treeTransversals [Fintype X] [DecidableEq X] (F : CNF X) (T : LTree X) : Finset (Finset X) :=
  (nonBotLeafSetsAux T ∅).toFinset.filter fun S ↦ S ∈ minTransversals F

private lemma mem_nonBotLeafSetsAux_of_covers [Fintype X] [DecidableEq X] {F : CNF X}
    {T : LTree X} {pathVars : Finset X} (hCov : CoversMinTransversalsAux F T pathVars)
    {Y : Finset X} (hY : Y ∈ minTransversals F) (hsub : pathVars ⊆ Y) :
    Y ∈ nonBotLeafSetsAux T pathVars := by
  induction T using LTree.ind generalizing pathVars with
  | hleaf b =>
    cases b with
    | false =>
      unfold CoversMinTransversalsAux at hCov
      have heq := hCov Y hY hsub
      simp [nonBotLeafSetsAux, heq]
    | true =>
      unfold CoversMinTransversalsAux at hCov
      exact (hCov Y hY hsub).elim
  | hnode cs ih =>
    unfold CoversMinTransversalsAux at hCov
    obtain ⟨hex, hch⟩ := hCov
    obtain ⟨p, hpcs, hpY⟩ := hex Y hY hsub
    simp only [nonBotLeafSetsAux, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨p, hpcs, ih p hpcs (hch p hpcs) (Finset.insert_subset hpY hsub)⟩

/-- **Fact (`sections/transversal-tree.tex:116-119`)**:
For any transversal tree `T` of a `k`-CNF `F`, `Γ(T) = Γ(F)`. -/
theorem treeTransversals_eq_minTransversals [Fintype X] [DecidableEq X] {k : ℕ} {F : CNF X}
    {T : LTree X} (hT : IsTransversalTree k F T) :
    treeTransversals F T = minTransversals F := by
  ext Y
  simp only [treeTransversals, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro hY
  exact mem_nonBotLeafSetsAux_of_covers hT.2 hY (Finset.empty_subset Y)

/-- Simplify a clause by setting all variables in `S` to `true`: returns `none` if the clause is
satisfied (`(v, true) ∈ c` with `v ∈ S`), otherwise drops falsified negative literals
(`(v, false)` with `v ∈ S`). -/
@[expose] def simplifyClause [DecidableEq X] (S : Finset X) (c : Clause X) : Option (Clause X) :=
  if c.any fun l ↦ l.2 && decide (l.1 ∈ S) then none
  else some (c.filter fun l ↦ !(decide (l.1 ∈ S)))

/-- Simplify a CNF formula by setting all variables in `S` to `true`
(`sections/transversal-tree.tex:154-156`). -/
@[expose] def simplifyCNF [DecidableEq X] (S : Finset X) (F : CNF X) : CNF X :=
  F.filterMap (simplifyClause S)

theorem mem_simplifyCNF [DecidableEq X] {S : Finset X} {F : CNF X} {c : Clause X} :
    c ∈ simplifyCNF S F ↔ ∃ c₀ ∈ F, simplifyClause S c₀ = some c :=
  List.mem_filterMap

theorem simplifyCNF_append [DecidableEq X] (S : Finset X) (F₁ F₂ : CNF X) :
    simplifyCNF S (F₁ ++ F₂) = simplifyCNF S F₁ ++ simplifyCNF S F₂ :=
  List.filterMap_append

theorem simplifyCNF_cons [DecidableEq X] (S : Finset X) (c : Clause X) (F : CNF X) :
    simplifyCNF S (c :: F) =
      match simplifyClause S c with
      | none => simplifyCNF S F
      | some c' => c' :: simplifyCNF S F := by
  unfold simplifyCNF
  cases h : simplifyClause S c <;> simp [h]

theorem simplifyCNF_eq_nil_iff [DecidableEq X] {S : Finset X} {F : CNF X} :
    simplifyCNF S F = [] ↔ ∀ c ∈ F, simplifyClause S c = none :=
  List.filterMap_eq_nil_iff

theorem simplifyClause_eq_none_of_pos_mem [DecidableEq X] {S : Finset X} {c : Clause X}
    {l : Literal X} (hl : l ∈ c) (hpos : l.2 = true) (hmem : l.1 ∈ S) :
    simplifyClause S c = none := by
  unfold simplifyClause
  have hany : (c.any fun l' ↦ l'.2 && decide (l'.1 ∈ S)) = true :=
    List.any_eq_true.mpr ⟨l, hl, by simp [hpos, hmem]⟩
  simp [hany]

theorem simplifyClause_sublist_pos_of_monotone [DecidableEq X] {S : Finset X} {c₀ c : Clause X}
    (hsc : simplifyClause S c₀ = some c) (hM : IsMonotoneClause c) :
    c.Sublist (c₀.filter fun l ↦ l.2) := by
  unfold simplifyClause at hsc
  by_cases hsat : (c₀.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true
  · simp [hsat] at hsc
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsc
    subst hsc
    have hgen : ∀ (l : Clause X),
        IsMonotoneClause (l.filter fun x ↦ !decide (x.1 ∈ S)) →
        (l.filter fun x ↦ !decide (x.1 ∈ S)).Sublist (l.filter fun x ↦ x.2) := by
      intro l hlM
      induction l with
      | nil => simp
      | cons a as ihas =>
        have htail : IsMonotoneClause (as.filter fun x ↦ !decide (x.1 ∈ S)) :=
          fun x hx ↦ hlM x (by
            rw [List.filter_cons]; split_ifs
            · exact List.mem_cons_of_mem _ hx
            · exact hx)
        have ih' := ihas htail
        rw [List.filter_cons, List.filter_cons]
        cases ha : !decide (a.1 ∈ S) with
        | true =>
          have ha2 : a.2 = true := hlM a (by simp [ha])
          simp only [ha2, ↓reduceIte]
          exact ih'.cons_cons a
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ih'.cons a
          · exact ih'
    exact hgen c₀ hM

theorem eval_simplifyClause_of_subset [DecidableEq X] {S Y : Finset X} (hSY : S ⊆ Y)
    (c : Clause X) :
    match simplifyClause S c with
    | none => c.eval (assignmentOfFinset Y) = true
    | some c' => c'.eval (assignmentOfFinset Y) = c.eval (assignmentOfFinset Y) := by
  unfold simplifyClause
  by_cases hsat : (c.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true
  · simp only [hsat, ↓reduceIte]
    rw [List.any_eq_true] at hsat
    obtain ⟨⟨v, b⟩, hl, hcond⟩ := hsat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨rfl, hvS⟩
    rw [Clause.eval_eq_true_iff]
    exact ⟨(v, true), hl, by simp [assignmentOfFinset_apply, hSY hvS]⟩
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hval⟩
      exact ⟨l, (List.mem_filter.mp hl).1, hval⟩
    · rintro ⟨⟨v, b⟩, hl, hval⟩
      by_cases hvS : v ∈ S
      · cases b with
        | true =>
          exfalso; apply hsat
          rw [List.any_eq_true]
          exact ⟨(v, true), hl, by simp [hvS]⟩
        | false =>
          simp [assignmentOfFinset_apply, hSY hvS] at hval
      · exact ⟨(v, b), List.mem_filter.mpr ⟨hl, by simp [hvS]⟩, hval⟩

theorem eval_simplifyCNF_of_subset [DecidableEq X] {S Y : Finset X} (hSY : S ⊆ Y) (F : CNF X) :
    (simplifyCNF S F).eval (assignmentOfFinset Y) = F.eval (assignmentOfFinset Y) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [simplifyCNF, List.filterMap_cons]
    have hc := eval_simplifyClause_of_subset hSY c
    cases hsc : simplifyClause S c with
    | none =>
      rw [hsc] at hc
      dsimp only at hc
      rw [CNF.eval_cons, hc, Bool.true_and]
      exact ih
    | some c' =>
      rw [hsc] at hc
      dsimp only at hc
      rw [CNF.eval_cons, CNF.eval_cons, hc]
      congr 1

theorem not_isTransversal_of_nil_mem_simplifyCNF [DecidableEq X] {S Y : Finset X} (hSY : S ⊆ Y)
    {F : CNF X} (hnil : [] ∈ simplifyCNF S F) : ¬ IsTransversal F Y := by
  intro hY
  rw [isTransversal_iff_eval, ← eval_simplifyCNF_of_subset hSY] at hY
  have hc := (CNF.eval_eq_true_iff _ _).mp hY [] hnil
  simp at hc

theorem simplifyClause_vars_disjoint [DecidableEq X] {S : Finset X} {c c' : Clause X}
    (h : simplifyClause S c = some c') {l : Literal X} (hl : l ∈ c') : l.1 ∉ S := by
  unfold simplifyClause at h
  by_cases hsat : (c.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true
  · simp [hsat] at h
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hmem := (List.mem_filter.mp hl).2
    simpa using hmem

theorem simplifyClause_length_le [DecidableEq X] {S : Finset X} {c c' : Clause X}
    (h : simplifyClause S c = some c') : c'.length ≤ c.length := by
  unfold simplifyClause at h
  by_cases hsat : (c.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true
  · simp [hsat] at h
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact List.length_filter_le _ _

theorem simplifyClause_eq_self_of_monotone [DecidableEq X] {S : Finset X} {c : Clause X}
    (_hM : IsMonotoneClause c) (hdisj : ∀ l ∈ c, l.1 ∉ S) :
    simplifyClause S c = some c := by
  unfold simplifyClause
  have hnot : ¬ (c.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true := by
    rw [List.any_eq_true]
    rintro ⟨l, hl, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hdisj l hl hcond.2
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  exact List.filter_eq_self.mpr fun l hl ↦ by simp [hdisj l hl]

theorem simplifyClause_length_eq_imp_mem [DecidableEq X] {S : Finset X} {c c' : Clause X}
    (h : simplifyClause S c = some c') (hlen : c'.length = c.length) : c' = c := by
  unfold simplifyClause at h
  by_cases hsat : (c.any fun l ↦ l.2 && decide (l.1 ∈ S)) = true
  · simp [hsat] at h
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hlen)

theorem exists_monotone_clause_of_not_transversal [DecidableEq X] {F : CNF X} {S : Finset X}
    (hnot : ¬ IsTransversal F S) (hnonil : [] ∉ simplifyCNF S F) :
    ∃ c ∈ simplifyCNF S F, c ≠ [] ∧ IsMonotoneClause c := by
  rw [isTransversal_iff_eval, ← eval_simplifyCNF_of_subset (Finset.Subset.refl S),
    CNF.eval_eq_true_iff] at hnot
  push Not at hnot
  obtain ⟨c, hc, hceval⟩ := hnot
  refine ⟨c, hc, fun hnil ↦ hnonil (hnil ▸ hc), fun l hl ↦ ?_⟩
  cases hb : l.2 with
  | true => rfl
  | false =>
    exfalso
    rw [simplifyCNF, List.mem_filterMap] at hc
    obtain ⟨c₀, _, hsc⟩ := hc
    have hlnotS : l.1 ∉ S := simplifyClause_vars_disjoint hsc hl
    apply hceval
    rw [Clause.eval_eq_true_iff]
    exact ⟨l, hl, by simp [assignmentOfFinset_apply, hlnotS, hb]⟩

/-- A valid clause selector for `F` chooses, from the current shoot `shoot`, path variables
`pathVars`, and simplified formula `F' = simplifyCNF pathVars F`, a nonempty monotone clause in `F'`
whenever `F'` has one (and `[] ∉ F'`). -/
@[expose] def ValidSelector [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X)) : Prop :=
  ∀ shoot pathVars,
    [] ∉ simplifyCNF pathVars F →
    (∃ c ∈ simplifyCNF pathVars F, c ≠ [] ∧ IsMonotoneClause c) →
    ∃ c, sel shoot pathVars (simplifyCNF pathVars F) = some c ∧
      c ∈ simplifyCNF pathVars F ∧ c ≠ [] ∧ IsMonotoneClause c

/-- Standard selector: pick the first nonempty monotone clause in the simplified CNF order `Π`
(`sections/transversal-tree.tex:141-142`). -/
@[expose] def firstMonotoneSelector : List (List X) → Finset X → CNF X → Option (Clause X) :=
  fun _ _ F' ↦ F'.find? fun c ↦ !c.isEmpty && c.all fun l ↦ l.2

theorem firstMonotoneSelector_eq (shoot : List (List X)) (pv : Finset X) (F' : CNF X) :
    firstMonotoneSelector shoot pv F' = F'.find? fun c ↦ !c.isEmpty && c.all fun l ↦ l.2 := rfl

theorem validSelector_firstMonotone [DecidableEq X] (F : CNF X) :
    ValidSelector F firstMonotoneSelector := by
  intro shoot pathVars _ ⟨c₀, hc₀, hne, hM⟩
  have hex : ∃ c ∈ simplifyCNF pathVars F, (!c.isEmpty && c.all fun l ↦ l.2) = true := by
    refine ⟨c₀, hc₀, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨hne, hM⟩
  cases hfind : (simplifyCNF pathVars F).find? (fun c ↦ !c.isEmpty && c.all fun l ↦ l.2) with
  | none =>
    rw [List.find?_eq_none] at hfind
    obtain ⟨c, hc, hcond⟩ := hex
    exact (hfind c hc hcond).elim
  | some c =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hpred
    exact ⟨c, hfind, hmem, hpred.1, hpred.2⟩

/-- Build a transversal tree of remaining depth `remDepth` from `F` using clause selector `sel`,
stopping early at empty clauses (`leaf true`), at `remDepth = 0` (`leaf false`), or (when
`stopAtTransversal = true`) at any node whose `pathVars` already satisfies `F`. -/
@[expose] def buildTransversalTreeAux [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X))
    (stopAtTransversal : Bool) :
    ℕ → List (List X) → Finset X → LTree X
  | 0, _, pathVars =>
    if [] ∈ simplifyCNF pathVars F then .leaf true else .leaf false
  | d + 1, shoot, pathVars =>
    let F' := simplifyCNF pathVars F
    if [] ∈ F' then .leaf true
    else if stopAtTransversal && F.eval (assignmentOfFinset pathVars) then .leaf false
    else
      match sel shoot pathVars F' with
      | none => .leaf false
      | some c =>
        let vars := (c.map Prod.fst).dedup
        if vars.isEmpty then .leaf true
        else
          .node (vars.map fun a ↦
            (a, buildTransversalTreeAux F sel stopAtTransversal d
              (shoot ++ [vars]) (insert a pathVars)))

/-- Canonical transversal tree of depth `τ(F)` for a satisfiable `k`-CNF `F`
(`sections/transversal-tree.tex:135-166`). -/
@[expose] def buildTransversalTree [Fintype X] [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X)) : LTree X :=
  buildTransversalTreeAux F sel false (transversalNumber F) [] ∅

theorem buildTransversalTreeAux_zero [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X))
    (stop : Bool) (shoot : List (List X)) (pv : Finset X) :
    buildTransversalTreeAux F sel stop 0 shoot pv =
      if [] ∈ simplifyCNF pv F then .leaf true else .leaf false := rfl

theorem buildTransversalTreeAux_succ [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X))
    (stop : Bool) (d : ℕ) (shoot : List (List X)) (pv : Finset X) :
    buildTransversalTreeAux F sel stop (d + 1) shoot pv =
      let F' := simplifyCNF pv F
      if [] ∈ F' then .leaf true
      else if stop && F.eval (assignmentOfFinset pv) then .leaf false
      else
        match sel shoot pv F' with
        | none => .leaf false
        | some c =>
          let vars := (c.map Prod.fst).dedup
          if vars.isEmpty then .leaf true
          else
            .node (vars.map fun a ↦
              (a, buildTransversalTreeAux F sel stop d (shoot ++ [vars]) (insert a pv))) := rfl

theorem buildTransversalTree_eq [Fintype X] [DecidableEq X] (F : CNF X)
    (sel : List (List X) → Finset X → CNF X → Option (Clause X)) :
    buildTransversalTree F sel =
      buildTransversalTreeAux F sel false (transversalNumber F) [] ∅ := rfl

private lemma buildTransversalTreeAux_isKXTree [Fintype X] [DecidableEq X] {k : ℕ} {F : CNF X}
    (hK : IsKCNF k F) {sel} (hSel : ValidSelector F sel)
    (d : ℕ) (shoot : List (List X)) (pathVars : Finset X)
    (hd : pathVars.card + d = transversalNumber F) :
    IsKXTreeAux k (buildTransversalTreeAux F sel false d shoot pathVars) pathVars d := by
  induction d generalizing shoot pathVars with
  | zero =>
    unfold buildTransversalTreeAux
    split_ifs <;> simp [IsKXTreeAux]
  | succ d ih =>
    unfold buildTransversalTreeAux
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hnil
    · simp [IsKXTreeAux]
    · have hnotTr : ¬ IsTransversal F pathVars := by
        intro hTr
        have hle := transversalNumber_le_card hTr
        omega
      have hex := exists_monotone_clause_of_not_transversal hnotTr hnil
      obtain ⟨c, hsel_eq, hcF', hcne, hM⟩ := hSel shoot pathVars hnil hex
      rw [hsel_eq]
      dsimp only
      set vars := (c.map Prod.fst).dedup
      have hvars_ne : vars ≠ [] := by
        intro hemp
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hcne
        have hmem : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
      change IsKXTreeAux k (if vars.isEmpty = true then _ else _) pathVars (d + 1)
      simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
      unfold IsKXTreeAux
      have hvars_len : vars.length ≤ k := by
        rw [simplifyCNF, List.mem_filterMap] at hcF'
        obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
        calc
          vars.length ≤ (c.map Prod.fst).length := List.Sublist.length_le (List.dedup_sublist _)
          _ = c.length := List.length_map _
          _ ≤ c₀.length := simplifyClause_length_le hsc
          _ ≤ k := hK c₀ hc₀F
      have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
        intro a ha
        have ha' : a ∈ c.map Prod.fst := (List.mem_dedup.mp ha)
        rw [List.mem_map] at ha'
        obtain ⟨l, hl, rfl⟩ := ha'
        rw [simplifyCNF, List.mem_filterMap] at hcF'
        obtain ⟨_, _, hsc⟩ := hcF'
        exact simplifyClause_vars_disjoint hsc hl
      have hmap_fst : (vars.map fun a ↦
          (a, buildTransversalTreeAux F sel false d (shoot ++ [vars]) (insert a pathVars))).map
            Prod.fst = vars := by
        simp [List.map_map, Function.comp_def]
      refine ⟨?_, ?_, ?_, Nat.zero_lt_succ d, ?_⟩
      · rw [List.length_map]; exact List.length_pos_of_ne_nil hvars_ne
      · rw [List.length_map]; exact hvars_len
      · rw [hmap_fst]; exact List.nodup_dedup _
      · intro p hp
        rw [List.mem_map] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        have ha_not : a ∉ pathVars := hvars_disj a ha
        refine ⟨ha_not, ih (shoot ++ [vars]) (insert a pathVars) ?_⟩
        rw [Finset.card_insert_of_notMem ha_not]
        omega

private lemma buildTransversalTreeAux_covers [Fintype X] [DecidableEq X] {F : CNF X}
    {sel} (hSel : ValidSelector F sel)
    (d : ℕ) (shoot : List (List X)) (pathVars : Finset X)
    (hd : pathVars.card + d = transversalNumber F) :
    CoversMinTransversalsAux F (buildTransversalTreeAux F sel false d shoot pathVars) pathVars := by
  induction d generalizing shoot pathVars with
  | zero =>
    unfold buildTransversalTreeAux
    split_ifs with hnil
    · unfold CoversMinTransversalsAux
      intro Y hY hsub
      exact not_isTransversal_of_nil_mem_simplifyCNF hsub hnil (mem_minTransversals.mp hY).1
    · unfold CoversMinTransversalsAux
      intro Y hY hsub
      have hcard : Y.card = transversalNumber F := (mem_minTransversals.mp hY).2
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  | succ d ih =>
    unfold buildTransversalTreeAux
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hnil
    · unfold CoversMinTransversalsAux
      intro Y hY hsub
      exact not_isTransversal_of_nil_mem_simplifyCNF hsub hnil (mem_minTransversals.mp hY).1
    · have hnotTr : ¬ IsTransversal F pathVars := by
        intro hTr
        have hle := transversalNumber_le_card hTr
        omega
      have hex := exists_monotone_clause_of_not_transversal hnotTr hnil
      obtain ⟨c, hsel_eq, hcF', hcne, hM⟩ := hSel shoot pathVars hnil hex
      rw [hsel_eq]
      dsimp only
      set vars := (c.map Prod.fst).dedup
      have hvars_ne : vars ≠ [] := by
        intro hemp
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hcne
        have hmem : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
      change CoversMinTransversalsAux F (if vars.isEmpty = true then _ else _) pathVars
      simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
      unfold CoversMinTransversalsAux
      have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
        intro a ha
        have ha' : a ∈ c.map Prod.fst := List.mem_dedup.mp ha
        rw [List.mem_map] at ha'
        obtain ⟨l, hl, rfl⟩ := ha'
        rw [simplifyCNF, List.mem_filterMap] at hcF'
        obtain ⟨_, _, hsc⟩ := hcF'
        exact simplifyClause_vars_disjoint hsc hl
      refine ⟨fun Y hY hsub ↦ ?_, fun p hp ↦ ?_⟩
      · have hYsat : (simplifyCNF pathVars F).eval (assignmentOfFinset Y) = true := by
          rw [eval_simplifyCNF_of_subset hsub]
          exact (mem_minTransversals.mp hY).1
        have hcsat := (CNF.eval_eq_true_iff _ _).mp hYsat c hcF'
        rw [Clause.eval_eq_true_iff] at hcsat
        obtain ⟨l, hl, hlval⟩ := hcsat
        have hpol : l.2 = true := hM l hl
        rw [hpol, assignmentOfFinset_apply, decide_eq_true_eq] at hlval
        have ha_mem : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        exact ⟨_, List.mem_map.mpr ⟨l.1, ha_mem, rfl⟩, hlval⟩
      · rw [List.mem_map] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        refine ih (shoot ++ [vars]) (insert a pathVars) ?_
        rw [Finset.card_insert_of_notMem (hvars_disj a ha)]
        omega

/-- **Proposition `prop:general-tree-existence` (`sections/transversal-tree.tex:168-183`)**:
For any `k`-CNF `F` and any valid clause selector `sel` (including any clause ordering `Π`),
`buildTransversalTree F sel` is a transversal tree for `F`. -/
theorem buildTransversalTree_isTransversalTree [Fintype X] [DecidableEq X] {k : ℕ} {F : CNF X}
    (hK : IsKCNF k F) {sel} (hSel : ValidSelector F sel) :
    IsTransversalTree k F (buildTransversalTree F sel) :=
  ⟨buildTransversalTreeAux_isKXTree hK hSel (transversalNumber F) [] ∅ (by simp),
   buildTransversalTreeAux_covers hSel (transversalNumber F) [] ∅ (by simp)⟩

/-- For a uniform monotone `k`-CNF `F` (`k > 0`), `buildTransversalTree F sel` is a regular
`(k, X)`-tree of depth `τ(F)` (no empty clauses and every internal node has exact degree `k`). -/
theorem buildTransversalTree_isRegular_of_monotone [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {F : CNF X} (hUnif : IsUniformKCNF k F) (hMono : IsMonotoneCNF F)
    {sel} (hSel : ValidSelector F sel) :
    IsRegularKXTree k (transversalNumber F) (buildTransversalTree F sel) := by
  have hnonil_all : ∀ pathVars : Finset X, [] ∉ simplifyCNF pathVars F := by
    intro pathVars hnil
    rw [simplifyCNF, List.mem_filterMap] at hnil
    obtain ⟨c₀, hc₀F, hsc⟩ := hnil
    unfold simplifyClause at hsc
    by_cases hsat : (c₀.any fun l ↦ l.2 && decide (l.1 ∈ pathVars)) = true
    · simp [hsat] at hsc
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsc
      have hdisj : ∀ l ∈ c₀, l.1 ∉ pathVars := by
        intro l hl hmem
        apply hsat
        rw [List.any_eq_true]
        exact ⟨l, hl, by simp [hMono c₀ hc₀F l hl, hmem]⟩
      have hfilt : c₀.filter (fun l ↦ !decide (l.1 ∈ pathVars)) = c₀ :=
        List.filter_eq_self.mpr fun l hl ↦ by simp [hdisj l hl]
      rw [hfilt] at hsc
      subst hsc
      have hlen := (hUnif [] hc₀F).1
      simp at hlen
      omega
  have haux : ∀ (d : ℕ) (shoot : List (List X)) (pathVars : Finset X),
      pathVars.card + d = transversalNumber F →
      IsRegularKXTreeAux k (buildTransversalTreeAux F sel false d shoot pathVars) pathVars d := by
    intro d
    induction d with
    | zero =>
      intro shoot pathVars _
      unfold buildTransversalTreeAux
      simp only [hnonil_all pathVars, ↓reduceIte]
      simp [IsRegularKXTreeAux]
    | succ d ih =>
      intro shoot pathVars hd
      unfold buildTransversalTreeAux
      have hnil := hnonil_all pathVars
      simp only [hnil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hnotTr : ¬ IsTransversal F pathVars := by
        intro hTr
        have hle := transversalNumber_le_card hTr
        omega
      have hex := exists_monotone_clause_of_not_transversal hnotTr hnil
      obtain ⟨c, hsel_eq, hcF', hcne, _⟩ := hSel shoot pathVars hnil hex
      rw [hsel_eq]
      dsimp only
      -- Since `F` is monotone and uniform of width `k`, `c` is unchanged from some `c₀ ∈ F`.
      have hc_in_F : c ∈ F := by
        rw [simplifyCNF, List.mem_filterMap] at hcF'
        obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
        unfold simplifyClause at hsc
        by_cases hsat : (c₀.any fun l ↦ l.2 && decide (l.1 ∈ pathVars)) = true
        · simp [hsat] at hsc
        · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsc
          have hdisj : ∀ l ∈ c₀, l.1 ∉ pathVars := by
            intro l hl hmem
            apply hsat
            rw [List.any_eq_true]
            exact ⟨l, hl, by simp [hMono c₀ hc₀F l hl, hmem]⟩
          have hfilt : c₀.filter (fun l ↦ !decide (l.1 ∈ pathVars)) = c₀ :=
            List.filter_eq_self.mpr fun l hl ↦ by simp [hdisj l hl]
          rw [hfilt] at hsc
          exact hsc ▸ hc₀F
      have hc_len : c.length = k := (hUnif c hc_in_F).1
      have hc_nd : (c.map Prod.fst).Nodup := (hUnif c hc_in_F).2
      set vars := (c.map Prod.fst).dedup
      have hvars_eq : vars = c.map Prod.fst := List.Nodup.dedup hc_nd
      have hvars_len : vars.length = k := by rw [hvars_eq, List.length_map, hc_len]
      have hvars_ne : vars ≠ [] := by
        intro hemp
        rw [hemp] at hvars_len
        simp at hvars_len
        omega
      have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
      change IsRegularKXTreeAux k (if vars.isEmpty = true then _ else _) pathVars (d + 1)
      simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
      unfold IsRegularKXTreeAux
      have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
        intro a ha
        rw [hvars_eq, List.mem_map] at ha
        obtain ⟨l, hl, rfl⟩ := ha
        rw [simplifyCNF, List.mem_filterMap] at hcF'
        obtain ⟨_, _, hsc⟩ := hcF'
        exact simplifyClause_vars_disjoint hsc hl
      have hmap_fst : (vars.map fun a ↦
          (a, buildTransversalTreeAux F sel false d (shoot ++ [vars]) (insert a pathVars))).map
            Prod.fst = vars := by
        simp [List.map_map, Function.comp_def]
      refine ⟨by rw [List.length_map]; exact hvars_len,
        by rw [hmap_fst, hvars_eq]; exact hc_nd, Nat.zero_lt_succ d, ?_⟩
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      have ha_not : a ∉ pathVars := hvars_disj a ha
      refine ⟨ha_not, ih (shoot ++ [vars]) (insert a pathVars) ?_⟩
      rw [Finset.card_insert_of_notMem ha_not]
      omega
  exact haux (transversalNumber F) [] ∅ (by simp)

end TransversalTreeConstruction


end Papers.arxiv_2403_09134
