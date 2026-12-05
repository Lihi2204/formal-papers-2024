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

public import Papers.arxiv_2403_09134.Monotone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary 3-CNF Transversal Trees, Double Marking, and `NM(w, d, y)`

This module formalizes the core structural analysis of Section 5 (`sections/non-monotone.tex`)
of `arXiv:2403.09134`:

## Main definitions

* `Papers.arxiv_2403_09134.doubleMarkedValFrom`: recursive double-marking survival value
  `σ''(T; seen₁, seen₂)` tracking singly and doubly marked variables.
* `Papers.arxiv_2403_09134.AllNodesDoubleOrDegLeTwo`,
  `Papers.arxiv_2403_09134.HasFullnessProperty`: tree invariants capturing the fullness budget
  `Y` and double-marking property (`lemma:disjoint-marking`).
* `Papers.arxiv_2403_09134.canonicalNonMonotoneSelector`: the modified canonical clause selector
  of `sections/non-monotone.tex:20-22`.

## Main results

* `Papers.arxiv_2403_09134.doubleMarkedSurvivalVal_eq_doubleMarkedValFrom`: equivalence between
  pathwise and recursive double-marking survival values.
* `Papers.arxiv_2403_09134.doubleMarkedValFrom_le_L_zero`,
  `Papers.arxiv_2403_09134.doubleMarkedValFrom_le_L`,
  `Papers.arxiv_2403_09134.nonmonotone_NM_bound`: Proposition `claim:NMwd-recurrence` and
  Lemma `lem:NMwdo` (`sections/non-monotone.tex:162-185, 293-378`).
* `Papers.arxiv_2403_09134.buildTransversalTreeAux_isKXTree_of_noSmall`: general `(k, X)`-tree
  soundness for any CNF with at most `k` positive literals per clause and no small transversals.
* `Papers.arxiv_2403_09134.hasFullnessProperty_after_prefix`: Lemma `lemma:disjoint-marking` and
  fullness invariant below depth `m = |D|`.
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib.Logic.PL Finset

/-! ### Recursive double-marking survival value -/

section DoubleMarkedFrom

variable {X : Type*}

/-- Multiplicity contribution (`0`, `1`, or `2`) of a label `a` given `seen₁` (seen `≥ 1` times)
and `seen₂` (seen `≥ 2` times). -/
@[expose] def initMarkCount [DecidableEq X] (seen₁ seen₂ : Finset X) (a : X) : ℕ :=
  (if a ∈ seen₁ then 1 else 0) + (if a ∈ seen₂ then 1 else 0)

/-- Sum of `min 2 (|M(e)|)` along path `p` in `T`, given sets `seen₁` and `seen₂` of labels seen
at least once and at least twice in strict ancestor levels above `T`. -/
def doubleMarkedEdgesFrom [DecidableEq X] :
    LTree X → List ℕ → Finset X → Finset X → ℕ
  | _, [], _, _ => 0
  | .leaf _, _ :: _, _, _ => 0
  | .node cs, i :: rest, seen₁, seen₂ =>
    if hi : i < cs.length then
      initMarkCount seen₁ seen₂ (cs.get ⟨i, hi⟩).1 +
        doubleMarkedEdgesFrom (cs.get ⟨i, hi⟩).2 rest
          (seen₁ ∪ (cs.map Prod.fst).toFinset)
          (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))
    else 0

/-- Recursive double-marking survival value `σ''(T; seen₁, seen₂)`. -/
noncomputable def doubleMarkedValFrom [DecidableEq X] :
    LTree X → Finset X → Finset X → ℝ
  | .leaf _, _, _ => 1
  | .node cs, seen₁, seen₂ =>
    ∑ i : Fin cs.length,
      (if (cs.get i).1 ∈ seen₂ then lam ^ 2
        else if (cs.get i).1 ∈ seen₁ then lam else 1) *
        doubleMarkedValFrom (cs.get i).2
          (seen₁ ∪ (cs.map Prod.fst).toFinset)
          (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))
termination_by T _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

theorem doubleMarkedValFrom_leaf [DecidableEq X] (b : Bool) (seen₁ seen₂ : Finset X) :
    doubleMarkedValFrom (.leaf b) seen₁ seen₂ = 1 := by
  rw [doubleMarkedValFrom]

theorem doubleMarkedValFrom_node [DecidableEq X] (cs : List (X × LTree X))
    (seen₁ seen₂ : Finset X) :
    doubleMarkedValFrom (.node cs) seen₁ seen₂ =
      ∑ i : Fin cs.length,
        (if (cs.get i).1 ∈ seen₂ then lam ^ 2
          else if (cs.get i).1 ∈ seen₁ then lam else 1) *
          doubleMarkedValFrom (cs.get i).2
            (seen₁ ∪ (cs.map Prod.fst).toFinset)
            (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)) := by
  rw [doubleMarkedValFrom]

theorem doubleMarkedValFrom_eq_sum_leaves [DecidableEq X] (T : LTree X)
    (seen₁ seen₂ : Finset X) (hsub : seen₂ ⊆ seen₁) :
    doubleMarkedValFrom T seen₁ seen₂ =
      ∑ p ∈ (allLeafPaths T).toFinset, lam ^ doubleMarkedEdgesFrom T p seen₁ seen₂ := by
  induction T using LTree.ind generalizing seen₁ seen₂ with
  | hleaf b =>
    have h1 : (allLeafPaths (X := X) (.leaf b)).toFinset = {[]} := by
      ext x; simp [allLeafPaths_leaf]
    rw [doubleMarkedValFrom_leaf, h1, Finset.sum_singleton]
    simp [doubleMarkedEdgesFrom]
  | hnode cs ih =>
    rw [doubleMarkedValFrom_node]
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
      ext p; simp [allLeafPaths_node]
    have hsub' : seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset) ⊆
        seen₁ ∪ (cs.map Prod.fst).toFinset := by
      intro a ha
      rcases Finset.mem_union.mp ha with h2 | h12
      · exact Finset.mem_union_left _ (hsub h2)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h12).1
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset =
        (allLeafPaths (cs.get i).2).toFinset.image (i.val :: ·) := by
      ext p; simp
    rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
      ih (cs.get i) (List.get_mem cs i) _ _ hsub', Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [doubleMarkedEdgesFrom, i.isLt, ↓reduceDIte, pow_add, initMarkCount]
    by_cases h2 : (cs.get i).1 ∈ seen₂
    · have h1 : (cs.get i).1 ∈ seen₁ := hsub h2
      simp only [h2, h1, ↓reduceIte, pow_one]
      ring
    · by_cases h1 : (cs.get i).1 ∈ seen₁
      · simp only [h2, h1, ↓reduceIte, pow_one, pow_zero, mul_one]
      · simp only [h2, h1, ↓reduceIte, pow_zero, one_mul]

private lemma initMarkCount_step [DecidableEq X] {seen₁ seen₂ L : Finset X}
    (hsub : seen₂ ⊆ seen₁) (a : X) :
    initMarkCount (seen₁ ∪ L) (seen₂ ∪ (seen₁ ∩ L)) a =
      min 2 (initMarkCount seen₁ seen₂ a + if a ∈ L then 1 else 0) := by
  unfold initMarkCount
  by_cases h2 : a ∈ seen₂
  · have h1 : a ∈ seen₁ := hsub h2
    by_cases hL : a ∈ L <;> simp [h1, h2, hL]
  · by_cases h1 : a ∈ seen₁
    · by_cases hL : a ∈ L <;> simp [h1, h2, hL]
    · by_cases hL : a ∈ L <;> simp [h1, h2, hL]

private lemma doubleMarkedEdgesFrom_eq_sum [DecidableEq X] (T : LTree X) (p : List ℕ)
    (hp : ValidPath T p) (seen₁ seen₂ : Finset X) (hsub : seen₂ ⊆ seen₁) :
    doubleMarkedEdgesFrom T p seen₁ seen₂ =
      ∑ k : Fin p.length,
        min 2 (initMarkCount seen₁ seen₂
            ((pathLabels T p).get (k.cast (length_pathLabels hp).symm)) +
          edgeMarkCountAlongPath T p hp k) := by
  classical
  induction T using LTree.ind generalizing p seen₁ seen₂ with
  | hleaf _ =>
    cases p with
    | nil => simp [doubleMarkedEdgesFrom]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil => simp [doubleMarkedEdgesFrom]
    | cons i rest =>
      have hi : i < cs.length := hp.1
      have hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest := hp.2
      have hsub' : seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset) ⊆
          seen₁ ∪ (cs.map Prod.fst).toFinset := by
        intro a ha
        rcases Finset.mem_union.mp ha with h2 | h12
        · exact Finset.mem_union_left _ (hsub h2)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h12).1
      simp only [doubleMarkedEdgesFrom, hi, ↓reduceDIte]
      rw [ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) rest hrest _ _ hsub']
      let f : Fin (rest.length + 1) → ℕ := fun k ↦
        min 2 (initMarkCount seen₁ seen₂
            ((pathLabels (.node cs) (i :: rest)).get (k.cast (length_pathLabels hp).symm)) +
          edgeMarkCountAlongPath (.node cs) (i :: rest) hp k)
      change _ = ∑ k : Fin (rest.length + 1), f k
      rw [Fin.sum_univ_succ]
      dsimp only [f]
      congr 1
      · have hzero_cnt : edgeMarkCountAlongPath (.node cs) (i :: rest) hp 0 = 0 := by
          rw [edgeMarkCountAlongPath_eq_card]
          have hemp : (Finset.univ.filter fun j : Fin (i :: rest).length ↦
              j < 0 ∧ (pathLabels (.node cs) (i :: rest)).get
                ((0 : Fin (i :: rest).length).cast (length_pathLabels hp).symm) ∈
                (shootLevels (.node cs) (i :: rest)).get
                  (j.cast (length_shootLevels hp).symm)) = ∅ := by
            ext j; simp
          rw [hemp, Finset.card_empty]
        have hlab0 :
            (pathLabels (.node cs) (i :: rest)).get
              ((0 : Fin (i :: rest).length).cast (length_pathLabels hp).symm) =
              (cs.get ⟨i, hi⟩).1 := by
          have hl : pathLabels (.node cs) (i :: rest) =
              (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest := by
            simp [pathLabels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List X) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get ((0 : Fin (i :: rest).length).cast h1) =
                l₂.get ((0 : Fin (i :: rest).length).cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_pathLabels hrest])
        rw [hzero_cnt, hlab0, add_zero]
        have hle2 : initMarkCount seen₁ seen₂ (cs.get ⟨i, hi⟩).1 ≤ 2 := by
          unfold initMarkCount; split_ifs <;> omega
        omega
      · refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hlab_s : (pathLabels (.node cs) (i :: rest)).get
            (k'.succ.cast (length_pathLabels hp).symm) =
            (pathLabels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_pathLabels hrest).symm) := by
          have hl : pathLabels (.node cs) (i :: rest) =
              (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest := by
            simp [pathLabels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List X) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get (k'.succ.cast h1) = l₂.get (k'.succ.cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_pathLabels hrest])
        have hsh0 : (shootLevels (.node cs) (i :: rest)).get
            ((0 : Fin (i :: rest).length).cast (length_shootLevels hp).symm) =
            cs.map Prod.fst := by
          have hl : shootLevels (.node cs) (i :: rest) =
              cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest := by
            simp [shootLevels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List (List X)) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get ((0 : Fin (i :: rest).length).cast h1) =
                l₂.get ((0 : Fin (i :: rest).length).cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_shootLevels hrest])
        have hsh_s : ∀ j' : Fin rest.length,
            (shootLevels (.node cs) (i :: rest)).get
              (j'.succ.cast (length_shootLevels hp).symm) =
            (shootLevels (cs.get ⟨i, hi⟩).2 rest).get
              (j'.cast (length_shootLevels hrest).symm) := by
          intro j'
          have hl : shootLevels (.node cs) (i :: rest) =
              cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest := by
            simp [shootLevels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List (List X)) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get (j'.succ.cast h1) = l₂.get (j'.succ.cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_shootLevels hrest])
        set a := (pathLabels (cs.get ⟨i, hi⟩).2 rest).get
          (k'.cast (length_pathLabels hrest).symm)
        have hcnt_step : edgeMarkCountAlongPath (.node cs) (i :: rest) hp k'.succ =
            (if a ∈ (cs.map Prod.fst).toFinset then 1 else 0) +
              edgeMarkCountAlongPath (cs.get ⟨i, hi⟩).2 rest hrest k' := by
          rw [edgeMarkCountAlongPath_eq_card, edgeMarkCountAlongPath_eq_card]
          rw [Finset.card_filter, Finset.card_filter]
          let g : Fin (rest.length + 1) → ℕ := fun j ↦
            if j < k'.succ ∧ (pathLabels (.node cs) (i :: rest)).get
                (k'.succ.cast (length_pathLabels hp).symm) ∈
              (shootLevels (.node cs) (i :: rest)).get
                (j.cast (length_shootLevels hp).symm) then 1 else 0
          change ∑ j : Fin (rest.length + 1), g j = _
          rw [Fin.sum_univ_succ]
          dsimp only [g]
          congr 1
          · simp only [hlab_s, hsh0, Fin.succ_pos, true_and, List.mem_toFinset]
          · refine Finset.sum_congr rfl fun j' _ ↦ ?_
            simp only [hlab_s, hsh_s j', Fin.succ_lt_succ_iff, a]
        rw [hlab_s, hcnt_step, initMarkCount_step hsub a]
        omega

/-- `doubleMarkedSurvivalVal T hT` equals the recursive `doubleMarkedValFrom T ∅ ∅`. -/
theorem doubleMarkedSurvivalVal_eq_doubleMarkedValFrom [DecidableEq X] {k d : ℕ}
    (T : LTree X) (hT : IsKXTree k d T) :
    doubleMarkedSurvivalVal T hT = doubleMarkedValFrom T ∅ ∅ := by
  classical
  rw [doubleMarkedSurvivalVal_eq, doubleMarkedValFrom_eq_sum_leaves T ∅ ∅ (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hleaf : IsLeafPath T p := mem_allLeafPaths_iff.mp (List.mem_toFinset.mp hp)
  simp only [hleaf, ↓reduceDIte]
  congr 1
  rw [doubleMarkedEdgesFrom_eq_sum T p (ValidPath.of_isLeafPath hleaf) ∅ ∅ (Finset.Subset.refl _),
    pathWeight_add_pathDoubleWeight_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [initMarkCount, Finset.notMem_empty, ↓reduceIte, zero_add]
  omega

end DoubleMarkedFrom

/-! ### Tree invariants & Proposition `claim:NMwd-recurrence` / Lemma `lem:NMwdo` -/

section NonMonotoneRecurrence

variable {X : Type*}

/-- Every internal node of `T` (along its recursive descent from `(seen₁, seen₂)`) either has
degree `≤ 2` or has at least one child edge label already in `seen₂` (`|M(e)| ≥ 2`). -/
def AllNodesDoubleOrDegLeTwo [DecidableEq X] : LTree X → Finset X → Finset X → Prop
  | .leaf _, _, _ => True
  | .node cs, seen₁, seen₂ =>
    (cs.length ≤ 2 ∨ ∃ p ∈ cs, p.1 ∈ seen₂) ∧
    ∀ p, (hp : p ∈ cs) → AllNodesDoubleOrDegLeTwo p.2
      (seen₁ ∪ (cs.map Prod.fst).toFinset)
      (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))
termination_by T _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt hp

theorem allNodesDoubleOrDegLeTwo_leaf [DecidableEq X] (b : Bool) (seen₁ seen₂ : Finset X) :
    AllNodesDoubleOrDegLeTwo (.leaf b) seen₁ seen₂ = True := by
  rw [AllNodesDoubleOrDegLeTwo]

theorem allNodesDoubleOrDegLeTwo_node [DecidableEq X] (cs : List (X × LTree X))
    (seen₁ seen₂ : Finset X) :
    AllNodesDoubleOrDegLeTwo (.node cs) seen₁ seen₂ =
      ((cs.length ≤ 2 ∨ ∃ p ∈ cs, p.1 ∈ seen₂) ∧
        ∀ p ∈ cs, AllNodesDoubleOrDegLeTwo p.2
          (seen₁ ∪ (cs.map Prod.fst).toFinset)
          (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))) := by
  rw [AllNodesDoubleOrDegLeTwo]

/-- Fullness-and-double-marking invariant for a subtree below depth `m`: at every internal node,
either the entire subtree enters the `y = 0` regime (`AllNodesDoubleOrDegLeTwo`), or the node
consumes at least one variable from `XD \ seen₂` (strictly reducing the remaining fullness budget)
and all children preserve the invariant. -/
def HasFullnessProperty [DecidableEq X] (XD : Finset X) :
    LTree X → Finset X → Finset X → Finset X → Prop
  | .leaf _, _, _, _ => True
  | .node cs, pathVars, seen₁, seen₂ =>
    AllNodesDoubleOrDegLeTwo (.node cs) seen₁ seen₂ ∨
    ((∃ p ∈ cs, p.1 ∈ XD ∧ p.1 ∉ seen₂) ∧
      ∀ p, (hp : p ∈ cs) → HasFullnessProperty XD p.2 (insert p.1 pathVars)
        (seen₁ ∪ (cs.map Prod.fst).toFinset)
        (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)))
termination_by T _ _ _ => sizeOf T
decreasing_by exact sizeOf_child_lt hp

theorem hasFullnessProperty_leaf [DecidableEq X] (XD : Finset X) (b : Bool)
    (pathVars seen₁ seen₂ : Finset X) :
    HasFullnessProperty XD (.leaf b) pathVars seen₁ seen₂ = True := by
  rw [HasFullnessProperty]

theorem hasFullnessProperty_node [DecidableEq X] (XD : Finset X) (cs : List (X × LTree X))
    (pathVars seen₁ seen₂ : Finset X) :
    HasFullnessProperty XD (.node cs) pathVars seen₁ seen₂ =
      (AllNodesDoubleOrDegLeTwo (.node cs) seen₁ seen₂ ∨
        ((∃ p ∈ cs, p.1 ∈ XD ∧ p.1 ∉ seen₂) ∧
          ∀ p ∈ cs, HasFullnessProperty XD p.2 (insert p.1 pathVars)
            (seen₁ ∪ (cs.map Prod.fst).toFinset)
            (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)))) := by
  rw [HasFullnessProperty]

theorem shootWeightOfLevels_eq_of_toFinset [DecidableEq X] (levels : List (List X))
    {s₁ s₂ : List X} (h : s₁.toFinset = s₂.toFinset) :
    shootWeightOfLevels levels s₁ = shootWeightOfLevels levels s₂ := by
  induction levels generalizing s₁ s₂ with
  | nil => rfl
  | cons L rest ih =>
    rw [shootWeightOfLevels_cons, shootWeightOfLevels_cons]
    have hc : (L.countP fun a ↦ decide (a ∈ s₁)) = (L.countP fun a ↦ decide (a ∈ s₂)) := by
      refine List.countP_congr fun a _ ↦ ?_
      have hmem : a ∈ s₁ ↔ a ∈ s₂ := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, h]
      simp [hmem]
    have hnext : (L ++ s₁).toFinset = (L ++ s₂).toFinset := by
      ext x; simp only [List.mem_toFinset, List.mem_append]
      have hx : x ∈ s₁ ↔ x ∈ s₂ := by rw [← List.mem_toFinset, ← List.mem_toFinset, h]
      tauto
    rw [hc, ih hnext]

private lemma countP_fst_eq_card_filter [DecidableEq X] (cs : List (X × LTree X))
    (seen : Finset X) :
    ((cs.map Prod.fst).countP fun a ↦ decide (a ∈ seen.toList)) =
      (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen).card := by
  rw [List.countP_map]
  have hcard : (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen).card =
      (List.finRange cs.length).countP
        (fun i : Fin cs.length ↦ decide ((cs.get i).1 ∈ seen)) := by
    rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
    have hgen : ∀ l : List (Fin cs.length),
        (l.map fun i ↦ if (cs.get i).1 ∈ seen then 1 else 0).sum =
        (l.filter fun i ↦ decide ((cs.get i).1 ∈ seen)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihxs =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        rw [ihxs]
        by_cases hx : (cs.get x).1 ∈ seen
        · simp only [hx, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact hgen (List.finRange cs.length)
  rw [hcard]
  have hmap_get : cs = (List.finRange cs.length).map cs.get := by
    apply List.ext_getElem <;> simp
  conv_lhs => rw [hmap_get]
  rw [List.countP_map]
  refine List.countP_congr fun i _ ↦ ?_
  simp [Function.comp_def]

private lemma child_uniform_weight_bound [DecidableEq X] {cs : List (X × LTree X)}
    {pathVars seen : Finset X} {d w : ℕ}
    (hle3 : cs.length ≤ 3) (hdpos : 0 < d)
    (hch : ∀ p ∈ cs, p.1 ∉ pathVars ∧ IsKXTreeAux 3 p.2 (insert p.1 pathVars) (d - 1))
    (hw : ∀ p, IsLeafPath (.node cs) p →
      w ≤ shootWeightOfLevels (shootLevels (.node cs) p) seen.toList +
        (3 * d - shootEdgeCount (.node cs) p))
    (i : Fin cs.length) :
    let s := (Finset.univ.filter fun k : Fin cs.length ↦ (cs.get k).1 ∈ seen).card
    let j := s + (3 - cs.length)
    ∀ q, IsLeafPath (cs.get i).2 q →
      w - j ≤ shootWeightOfLevels (shootLevels (cs.get i).2 q)
          (seen ∪ (cs.map Prod.fst).toFinset).toList +
        (3 * (d - 1) - shootEdgeCount (cs.get i).2 q) := by
  intro s j q hq
  have hwq := hw (i.val :: q) ⟨i.isLt, hq⟩
  have hsh_eq : shootLevels (.node cs) (i.val :: q) =
      (cs.map Prod.fst) :: shootLevels (cs.get i).2 q := by
    simp [shootLevels_node_cons, i.isLt, ↓reduceDIte]
  have hedge_eq : shootEdgeCount (.node cs) (i.val :: q) =
      cs.length + shootEdgeCount (cs.get i).2 q := by
    rw [shootEdgeCount_eq, shootEdgeCount_eq, hsh_eq, List.map_cons, List.sum_cons, List.length_map]
  have hwt_eq : shootWeightOfLevels (shootLevels (.node cs) (i.val :: q)) seen.toList =
      s + shootWeightOfLevels (shootLevels (cs.get i).2 q)
        (seen ∪ (cs.map Prod.fst).toFinset).toList := by
    rw [hsh_eq, shootWeightOfLevels_cons, countP_fst_eq_card_filter]
    congr 1
    refine shootWeightOfLevels_eq_of_toFinset _ ?_
    ext x; simp [or_comm]
  have hcnt_le_sub : shootEdgeCount (cs.get i).2 q ≤ 3 * (d - 1) := by
    have hprops := shootLevels_nodup_and_le (hch _ (List.get_mem cs i)).2
      (ValidPath.of_isLeafPath hq)
    have hlen_le : ∀ {T' : LTree X} {pv' : Finset X} {d' : ℕ} {q' : List ℕ},
        IsKXTreeAux 3 T' pv' d' → ValidPath T' q' → q'.length ≤ d' := by
      intro T'
      induction T' using LTree.ind with
      | hleaf _ =>
        intro _ _ q' _ hq'
        cases q' with
        | nil => simp
        | cons _ _ => exact hq'.elim
      | hnode cs' ih' =>
        intro pv' d' q' hK' hq'
        cases q' with
        | nil => simp
        | cons a rest' =>
          obtain ⟨ha, hrest'⟩ := hq'
          rw [isKXTreeAux_node] at hK'
          have := ih' _ (List.get_mem cs' ⟨a, ha⟩) (hK'.2.2.2.2 _ (List.get_mem cs' ⟨a, ha⟩)).2
            hrest'
          simp only [List.length_cons]; omega
    have hql := hlen_le (hch _ (List.get_mem cs i)).2 (ValidPath.of_isLeafPath hq)
    have hsum_le : ∀ ls : List (List X), (∀ L ∈ ls, L.length ≤ 3) →
        (ls.map List.length).sum ≤ 3 * ls.length := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons L ls ihls =>
        have h1 := hls L List.mem_cons_self
        have h2 := ihls fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hs1 := hsum_le (shootLevels (cs.get i).2 q) fun L hL ↦ (hprops L hL).2
    rw [length_shootLevels (ValidPath.of_isLeafPath hq)] at hs1
    rw [shootEdgeCount_eq]
    omega
  rw [hwt_eq, hedge_eq] at hwq
  omega

private lemma doubleMarked_node_coeff [DecidableEq X] (cs : List (X × LTree X))
    {seen₁ seen₂ : Finset X} (hsub : seen₂ ⊆ seen₁) :
    let s := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁).card
    let s₁ := (Finset.univ.filter fun i : Fin cs.length ↦
      (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂).card
    let s₂ := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₂).card
    s = s₁ + s₂ ∧ s ≤ cs.length ∧
    (∑ i : Fin cs.length,
        if (cs.get i).1 ∈ seen₂ then lam ^ 2
        else if (cs.get i).1 ∈ seen₁ then lam else (1 : ℝ)) =
      ((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2 := by
  intro s s₁ s₂
  have hs_le : s ≤ cs.length := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin cs.length))
      (fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁)
    simpa [s] using this
  have hpart : (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁) =
      (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂) ∪
      (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₂) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h1; by_cases h2 : (cs.get i).1 ∈ seen₂
      · exact Or.inr h2
      · exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hsub h2
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂)
      (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₂) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2
  have hs_eq : s = s₁ + s₂ := by
    simp only [s, s₁, s₂, hpart, Finset.card_union_of_disjoint hdisj]
  have hc0 : (∑ i : Fin cs.length, if (cs.get i).1 ∉ seen₁ then (1 : ℝ) else 0) =
      (cs.length : ℝ) - (s : ℝ) := by
    have h1 : (∑ i : Fin cs.length, if (cs.get i).1 ∈ seen₁ then (1 : ℝ) else 0) = (s : ℝ) := by
      simp [s]
    have htot : (∑ i : Fin cs.length, ((if (cs.get i).1 ∈ seen₁ then (1 : ℝ) else 0) +
        (if (cs.get i).1 ∉ seen₁ then (1 : ℝ) else 0))) = (cs.length : ℝ) := by
      trans ∑ _i : Fin cs.length, (1 : ℝ)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> norm_num
      · simp
    rw [Finset.sum_add_distrib, h1] at htot
    linarith
  have hc1 : (∑ i : Fin cs.length,
      if (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂ then (1 : ℝ) else 0) = (s₁ : ℝ) := by
    simp [s₁]
  have hc2 : (∑ i : Fin cs.length, if (cs.get i).1 ∈ seen₂ then (1 : ℝ) else 0) = (s₂ : ℝ) := by
    simp [s₂]
  refine ⟨hs_eq, hs_le, ?_⟩
  calc
    (∑ i : Fin cs.length,
        if (cs.get i).1 ∈ seen₂ then lam ^ 2
        else if (cs.get i).1 ∈ seen₁ then lam else (1 : ℝ))
      = ∑ i : Fin cs.length,
          ((if (cs.get i).1 ∉ seen₁ then (1 : ℝ) else 0) +
           (if (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂ then (1 : ℝ) else 0) * lam +
           (if (cs.get i).1 ∈ seen₂ then (1 : ℝ) else 0) * lam ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h2 : (cs.get i).1 ∈ seen₂
        · have h1 : (cs.get i).1 ∈ seen₁ := hsub h2
          simp only [h2, h1, not_true_eq_false, and_false, ↓reduceIte, zero_mul, add_zero,
            zero_add, one_mul]
        · by_cases h1 : (cs.get i).1 ∈ seen₁
          · simp only [h2, h1, not_true_eq_false, not_false_eq_true, and_self, ↓reduceIte,
              zero_mul, add_zero, zero_add, one_mul]
          · simp only [h2, h1, not_false_eq_true, false_and, ↓reduceIte, zero_mul, add_zero]
    _ = (∑ i : Fin cs.length, if (cs.get i).1 ∉ seen₁ then (1 : ℝ) else 0) +
        (∑ i : Fin cs.length,
          if (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂ then (1 : ℝ) else 0) * lam +
        (∑ i : Fin cs.length, if (cs.get i).1 ∈ seen₂ then (1 : ℝ) else 0) * lam ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2 := by
        rw [hc0, hc1, hc2]

/-- **Base `y = 0` recurrence bound (`sections/non-monotone.tex:334-361`)**:
For every `(3, X)`-tree `T` satisfying `AllNodesDoubleOrDegLeTwo` whose root-to-leaf shoots have
uniform weight at least `w`, `σ''(T; seen₁, seen₂) ≤ L(w, d, 0)`. -/
theorem doubleMarkedValFrom_le_L_zero [DecidableEq X] :
    ∀ {T : LTree X} {pathVars seen₁ seen₂ : Finset X} {d w : ℕ},
      IsKXTreeAux 3 T pathVars d →
      seen₂ ⊆ seen₁ →
      AllNodesDoubleOrDegLeTwo T seen₁ seen₂ →
      (∀ p, IsLeafPath T p →
        w ≤ shootWeightOfLevels (shootLevels T p) seen₁.toList + (3 * d - shootEdgeCount T p)) →
      doubleMarkedValFrom T seen₁ seen₂ ≤ L w d 0 := by
  intro T
  induction T using LTree.ind with
  | hleaf b =>
    intro pathVars seen₁ seen₂ d w _ _ _ hw
    rw [doubleMarkedValFrom_leaf]
    have hw_le : w ≤ 3 * d := by
      have h0 := hw [] trivial
      simpa [shootLevels_nil, shootWeightOfLevels_nil, shootEdgeCount_eq] using h0
    exact one_le_L hw_le
  | hnode cs ih =>
    intro pathVars seen₁ seen₂ d w hKX hsub hAll hw
    rw [isKXTreeAux_node] at hKX
    obtain ⟨_, hle3, _, hdpos, hch⟩ := hKX
    rw [allNodesDoubleOrDegLeTwo_node] at hAll
    obtain ⟨hdeg_or, hAll_ch⟩ := hAll
    rw [doubleMarkedValFrom_node]
    set s := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁).card
    set s₁ := (Finset.univ.filter fun i : Fin cs.length ↦
      (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂).card
    set s₂ := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₂).card
    obtain ⟨hs_eq, hs_le, hsum_coeff⟩ := doubleMarked_node_coeff cs hsub
    set j := s + (3 - cs.length)
    have hj_pos : 1 ≤ j := by
      rcases hdeg_or with hdeg2 | ⟨p, hpcs, hp2⟩
      · omega
      · obtain ⟨i, hi⟩ := List.get_of_mem hpcs
        have hs2_pos : 1 ≤ s₂ := Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hp2⟩⟩
        omega
    have hj_le3 : j ≤ 3 := by omega
    have hs1_le : s₁ ≤ j - 1 := by
      rcases hdeg_or with hdeg2 | ⟨p, hpcs, hp2⟩
      · omega
      · obtain ⟨i, hi⟩ := List.get_of_mem hpcs
        have hs2_pos : 1 ≤ s₂ := Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hp2⟩⟩
        omega
    have hsub' : seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset) ⊆
        seen₁ ∪ (cs.map Prod.fst).toFinset := by
      intro a ha
      rcases Finset.mem_union.mp ha with h2 | h12
      · exact Finset.mem_union_left _ (hsub h2)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h12).1
    have hch_bound : ∀ i : Fin cs.length,
        doubleMarkedValFrom (cs.get i).2
          (seen₁ ∪ (cs.map Prod.fst).toFinset)
          (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)) ≤ L (w - j) (d - 1) 0 := fun i ↦
      ih (cs.get i) (List.get_mem cs i) (hch _ (List.get_mem cs i)).2 hsub'
        (hAll_ch _ (List.get_mem cs i)) (child_uniform_weight_bound hle3 hdpos hch hw i)
    have hcoeff_le :
        ((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2 ≤
          (3 - (j : ℝ)) + ((j : ℝ) - 1) * lam + lam ^ 2 := by
      have hrs : (cs.length : ℝ) - (s : ℝ) = 3 - (j : ℝ) := by
        have h1 : (j : ℝ) = (s : ℝ) + (3 - (cs.length : ℝ)) := by
          simp only [j, Nat.cast_add, Nat.cast_sub hle3, Nat.cast_ofNat]
        linarith
      have hlam_ge_sq : lam ^ 2 ≤ lam := by rw [lam_sq]; linarith [lam_gt]
      have hs1_r : (s₁ : ℝ) ≤ (j : ℝ) - 1 := by
        have hnat : (s₁ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : s₁ + 1 ≤ j)
        linarith
      have hs12_r : (s₁ : ℝ) + (s₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : s₁ + s₂ ≤ j)
      have hdiff : ((3 - (j : ℝ)) + ((j : ℝ) - 1) * lam + lam ^ 2) -
          (((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2) =
          (((j : ℝ) - 1) - (s₁ : ℝ)) * (lam - lam ^ 2) +
            ((j : ℝ) - ((s₁ : ℝ) + (s₂ : ℝ))) * lam ^ 2 := by
        rw [hrs]; ring
      nlinarith [sq_nonneg lam]
    have hstep_le :
        ((3 - (j : ℝ)) + ((j : ℝ) - 1) * lam + lam ^ 2) * L (w - j) (d - 1) 0 ≤ L w d 0 := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd_eq, L_succ_zero]
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with hj1 | hj2 | hj3
      · rw [hj1]; norm_num
      · rw [hj2]; norm_num
      · rw [hj3]; norm_num
    have hlam_nn : 0 ≤ lam := lam_pos.le
    calc
      ∑ i : Fin cs.length,
          (if (cs.get i).1 ∈ seen₂ then lam ^ 2
            else if (cs.get i).1 ∈ seen₁ then lam else 1) *
            doubleMarkedValFrom (cs.get i).2
              (seen₁ ∪ (cs.map Prod.fst).toFinset)
              (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))
        ≤ ∑ i : Fin cs.length,
            (if (cs.get i).1 ∈ seen₂ then lam ^ 2
              else if (cs.get i).1 ∈ seen₁ then lam else 1) * L (w - j) (d - 1) 0 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hch_bound i) ?_
          split_ifs <;> positivity
      _ = (((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2) *
            L (w - j) (d - 1) 0 := by
          rw [← Finset.sum_mul, hsum_coeff]
      _ ≤ ((3 - (j : ℝ)) + ((j : ℝ) - 1) * lam + lam ^ 2) * L (w - j) (d - 1) 0 :=
          mul_le_mul_of_nonneg_right hcoeff_le (L_nonneg _ _ _)
      _ ≤ L w d 0 := hstep_le

/-- **Proposition `claim:NMwd-recurrence` (`sections/non-monotone.tex:293-378`)**:
For every `(3, X)`-tree `T` satisfying `HasFullnessProperty XD` with `XD ⊆ seen₁`, `seen₂ ⊆ seen₁`,
and uniform shoot weight at least `w`,
`σ''(T; seen₁, seen₂) ≤ L(w, d, |(XD \ pathVars) \ seen₂|)`. -/
theorem doubleMarkedValFrom_le_L [DecidableEq X] {XD : Finset X} :
    ∀ {T : LTree X} {pathVars seen₁ seen₂ : Finset X} {d w : ℕ},
      IsKXTreeAux 3 T pathVars d →
      seen₂ ⊆ seen₁ →
      XD ⊆ seen₁ →
      HasFullnessProperty XD T pathVars seen₁ seen₂ →
      (∀ p, IsLeafPath T p →
        w ≤ shootWeightOfLevels (shootLevels T p) seen₁.toList + (3 * d - shootEdgeCount T p)) →
      doubleMarkedValFrom T seen₁ seen₂ ≤ L w d ((XD \ pathVars) \ seen₂).card := by
  intro T
  induction T using LTree.ind with
  | hleaf b =>
    intro pathVars seen₁ seen₂ d w _ _ _ _ hw
    rw [doubleMarkedValFrom_leaf]
    have hw_le : w ≤ 3 * d := by
      have h0 := hw [] trivial
      simpa [shootLevels_nil, shootWeightOfLevels_nil, shootEdgeCount_eq] using h0
    exact one_le_L hw_le
  | hnode cs ih =>
    intro pathVars seen₁ seen₂ d w hKX hsub hXD hFull hw
    rw [hasFullnessProperty_node] at hFull
    rcases hFull with hAll | ⟨⟨p₀, hp₀cs, hp₀XD, hp₀not2⟩, hFull_ch⟩
    · exact (doubleMarkedValFrom_le_L_zero hKX hsub hAll hw).trans
        (L_monotone_y w d (Nat.zero_le _))
    · rw [isKXTreeAux_node] at hKX
      obtain ⟨_, hle3, _, hdpos, hch⟩ := hKX
      rw [doubleMarkedValFrom_node]
      set s := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₁).card
      set s₁ := (Finset.univ.filter fun i : Fin cs.length ↦
        (cs.get i).1 ∈ seen₁ ∧ (cs.get i).1 ∉ seen₂).card
      set s₂ := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen₂).card
      obtain ⟨hs_eq, hs_le, hsum_coeff⟩ := doubleMarked_node_coeff cs hsub
      set j := s + (3 - cs.length)
      obtain ⟨i₀, hi₀⟩ := List.get_of_mem hp₀cs
      have hp₀_seen₁ : p₀.1 ∈ seen₁ := hXD hp₀XD
      have hs_pos : 1 ≤ s := Finset.card_pos.mpr
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm ▸ hp₀_seen₁⟩⟩
      have hj_pos : 1 ≤ j := by omega
      have hj_le3 : j ≤ 3 := by omega
      have hp₀_not_pv : p₀.1 ∉ pathVars := (hch p₀ hp₀cs).1
      have hp₀_mem_rem : p₀.1 ∈ (XD \ pathVars) \ seen₂ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp₀XD, hp₀_not_pv⟩, hp₀not2⟩
      set y := ((XD \ pathVars) \ seen₂).card
      have hy_pos : 1 ≤ y := Finset.card_pos.mpr ⟨p₀.1, hp₀_mem_rem⟩
      have hsub' : seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset) ⊆
          seen₁ ∪ (cs.map Prod.fst).toFinset := by
        intro a ha
        rcases Finset.mem_union.mp ha with h2 | h12
        · exact Finset.mem_union_left _ (hsub h2)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h12).1
      have hXD' : XD ⊆ seen₁ ∪ (cs.map Prod.fst).toFinset :=
        hXD.trans Finset.subset_union_left
      have hch_bound : ∀ i : Fin cs.length,
          doubleMarkedValFrom (cs.get i).2
            (seen₁ ∪ (cs.map Prod.fst).toFinset)
            (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)) ≤ L (w - j) (d - 1) (y - 1) := by
        intro i
        have hih := ih (cs.get i) (List.get_mem cs i) (hch _ (List.get_mem cs i)).2
          hsub' hXD' (hFull_ch _ (List.get_mem cs i))
          (child_uniform_weight_bound hle3 hdpos hch hw i)
        refine hih.trans (L_monotone_y (w - j) (d - 1) ?_)
        have hss : (XD \ insert (cs.get i).1 pathVars) \
            (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset)) ⊆
            ((XD \ pathVars) \ seen₂).erase p₀.1 := by
          intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or] at ha
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha.1.1, ha.1.2.2⟩, ha.2.1⟩⟩
          subst heq
          exact ha.2.2 (Finset.mem_inter.mpr
            ⟨hp₀_seen₁, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₀, hp₀cs, rfl⟩)⟩)
        have hcard_le := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem hp₀_mem_rem] at hcard_le
        exact hcard_le
      have hcoeff_le :
          ((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2 ≤
            (3 - (j : ℝ)) + (j : ℝ) * lam := by
        have hrs : (cs.length : ℝ) - (s : ℝ) = 3 - (j : ℝ) := by
          have h1 : (j : ℝ) = (s : ℝ) + (3 - (cs.length : ℝ)) := by
            simp only [j, Nat.cast_add, Nat.cast_sub hle3, Nat.cast_ofNat]
          linarith
        have hlam_ge_sq : lam ^ 2 ≤ lam := by rw [lam_sq]; linarith [lam_gt]
        have hs12_r : (s₁ : ℝ) + (s₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : s₁ + s₂ ≤ j)
        rw [hrs]
        nlinarith [lam_pos, Nat.cast_nonneg (α := ℝ) s₂]
      have hstep_le : ((3 - (j : ℝ)) + (j : ℝ) * lam) * L (w - j) (d - 1) (y - 1) ≤ L w d y := by
        have hd_eq : d = (d - 1) + 1 := by omega
        have hy_eq : y = (y - 1) + 1 := by omega
        conv_rhs => rw [hd_eq, hy_eq, L_succ_succ]
        have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj_cases with hj1 | hj2 | hj3
        · rw [hj1]; norm_num
        · rw [hj2]; norm_num
        · rw [hj3]; norm_num
      have hlam_nn : 0 ≤ lam := lam_pos.le
      calc
        ∑ i : Fin cs.length,
            (if (cs.get i).1 ∈ seen₂ then lam ^ 2
              else if (cs.get i).1 ∈ seen₁ then lam else 1) *
              doubleMarkedValFrom (cs.get i).2
                (seen₁ ∪ (cs.map Prod.fst).toFinset)
                (seen₂ ∪ (seen₁ ∩ (cs.map Prod.fst).toFinset))
          ≤ ∑ i : Fin cs.length,
              (if (cs.get i).1 ∈ seen₂ then lam ^ 2
                else if (cs.get i).1 ∈ seen₁ then lam else 1) * L (w - j) (d - 1) (y - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hch_bound i) ?_
            split_ifs <;> positivity
        _ = (((cs.length : ℝ) - (s : ℝ)) + (s₁ : ℝ) * lam + (s₂ : ℝ) * lam ^ 2) *
              L (w - j) (d - 1) (y - 1) := by
            rw [← Finset.sum_mul, hsum_coeff]
        _ ≤ ((3 - (j : ℝ)) + (j : ℝ) * lam) * L (w - j) (d - 1) (y - 1) :=
            mul_le_mul_of_nonneg_right hcoeff_le (L_nonneg _ _ _)
        _ ≤ L w d y := hstep_le

/-- **Lemma `lem:NMwdo` (`sections/non-monotone.tex:162-185`)**:
For every `(3, X)`-tree `T` satisfying `HasFullnessProperty XD` with `XD ⊆ seen₁`, `seen₂ ⊆ seen₁`,
uniform shoot weight at least `w ≤ 3d`, and remaining fullness budget
`y = |(XD \ pathVars) \ seen₂|`, both the 5-piece bound (for `y ≤ d`) and the `M'(w, d)` bound
hold. -/
theorem nonmonotone_NM_bound [DecidableEq X] {XD : Finset X}
    {T : LTree X} {pathVars seen₁ seen₂ : Finset X} {d w : ℕ}
    (hKX : IsKXTreeAux 3 T pathVars d) (hsub : seen₂ ⊆ seen₁) (hXD : XD ⊆ seen₁)
    (hFull : HasFullnessProperty XD T pathVars seen₁ seen₂)
    (hw_le : w ≤ 3 * d)
    (hw : ∀ p, IsLeafPath T p →
      w ≤ shootWeightOfLevels (shootLevels T p) seen₁.toList + (3 * d - shootEdgeCount T p)) :
    let y := ((XD \ pathVars) \ seen₂).card
    doubleMarkedValFrom T seen₁ seen₂ ≤ L w d y ∧
    doubleMarkedValFrom T seen₁ seen₂ ≤ MPrime w d ∧
    (y ≤ d → doubleMarkedValFrom T seen₁ seen₂ ≤
      if w ≤ d then
        (2 + lam) ^ y * (2 + lam ^ 2) ^ (d - y)
      else if w ≤ d + y then
        (2 + lam) ^ (y - (w - d)) * (1 + 2 * lam) ^ (w - d) * (2 + lam ^ 2) ^ (d - y)
      else if w ≤ 2 * d then
        (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d - y)
      else if w ≤ 2 * d + y then
        (1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) *
          (1 + lam + lam ^ 2) ^ (d - y)
      else
        (3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w) *
          (2 * lam + lam ^ 2) ^ (w - 2 * d - y)) := by
  have hL := doubleMarkedValFrom_le_L hKX hsub hXD hFull hw
  refine ⟨hL, ?_, fun hyd ↦ hL.trans (L_le_piecewise hw_le hyd)⟩
  rw [MPrime_eq_mPrimeFormula hw_le]
  exact hL.trans (L_le_mPrimeFormula hw_le)

end NonMonotoneRecurrence

/-! ### Canonical non-monotone selector and Lemma `lemma:disjoint-marking` -/

section CanonicalSelector

variable {X : Type*}

/-- Predicate: clause `c` is a nonempty monotone clause of dedup-width 3 with no variable in `XD`
already appearing at least twice in `shoot` (`sections/non-monotone.tex:20-22`). -/
@[expose] def isFreshWidth3Mono [DecidableEq X] (XD : Finset X) (shoot : List (List X))
    (c : Clause X) : Bool :=
  !c.isEmpty && (c.all fun l ↦ l.2) && ((c.map Prod.fst).dedup.length == 3) &&
    (c.all fun l ↦ !(decide (l.1 ∈ XD) && decide (2 ≤ shootLabelCount shoot l.1)))

/-- Predicate: clause `c` is a nonempty monotone clause of dedup-width 3. -/
@[expose] def isWidth3Mono [DecidableEq X] (c : Clause X) : Bool :=
  !c.isEmpty && (c.all fun l ↦ l.2) && ((c.map Prod.fst).dedup.length == 3)

/-- Modified canonical clause selector for arbitrary 3-CNFs (`sections/non-monotone.tex:20-22`). -/
@[expose] def canonicalNonMonotoneSelector [DecidableEq X] (D : List (Clause X)) :
    List (List X) → Finset X → CNF X → Option (Clause X) :=
  fun shoot pathVars F' ↦
    if h : shoot.length < D.length then
      let c := D.get ⟨shoot.length, h⟩
      if c ∈ F' then some c else firstMonotoneSelector shoot pathVars F'
    else
      match F'.find? (isFreshWidth3Mono (clausesVars D) shoot) with
      | some c => some c
      | none =>
        match F'.find? isWidth3Mono with
        | some c => some c
        | none => firstMonotoneSelector shoot pathVars F'

theorem canonicalNonMonotoneSelector_of_lt [DecidableEq X] {D : List (Clause X)}
    {shoot : List (List X)} (hlt : shoot.length < D.length) (pathVars : Finset X) (F' : CNF X) :
    canonicalNonMonotoneSelector D shoot pathVars F' =
      if D.get ⟨shoot.length, hlt⟩ ∈ F' then some (D.get ⟨shoot.length, hlt⟩)
      else firstMonotoneSelector shoot pathVars F' := by
  unfold canonicalNonMonotoneSelector
  simp only [hlt, ↓reduceDIte]

theorem canonicalNonMonotoneSelector_mem [DecidableEq X] {F : CNF X} {D : List (Clause X)}
    (hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c)
    (shoot : List (List X)) (pathVars : Finset X) {c : Clause X}
    (hsel : canonicalNonMonotoneSelector D shoot pathVars (simplifyCNF pathVars F) = some c) :
    c ∈ simplifyCNF pathVars F ∧ c ≠ [] ∧ IsMonotoneClause c := by
  have hfirst : ∀ c', firstMonotoneSelector shoot pathVars (simplifyCNF pathVars F) = some c' →
      c' ∈ simplifyCNF pathVars F ∧ c' ≠ [] ∧ IsMonotoneClause c' := by
    intro c' hf
    rw [firstMonotoneSelector_eq] at hf
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hpred
    exact ⟨hmem, hpred.1, hpred.2⟩
  unfold canonicalNonMonotoneSelector at hsel
  by_cases h : shoot.length < D.length
  · simp only [h, ↓reduceDIte] at hsel
    by_cases hmem : D.get ⟨shoot.length, h⟩ ∈ simplifyCNF pathVars F
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hsel
      subst hsel
      have hc := hD _ (List.get_mem D ⟨shoot.length, h⟩)
      have hlen : (D.get ⟨shoot.length, h⟩).length = 3 := hc.1
      exact ⟨hmem, fun heq ↦ by rw [heq] at hlen; simp at hlen, hc.2⟩
    · simp only [hmem, ↓reduceIte] at hsel
      exact hfirst c hsel
  · simp only [h, ↓reduceDIte] at hsel
    cases hf1 : (simplifyCNF pathVars F).find? (isFreshWidth3Mono (clausesVars D) shoot) with
    | some c₁ =>
      rw [hf1] at hsel; cases hsel
      have hmem := List.mem_of_find?_eq_some hf1
      have hpred := List.find?_some hf1
      simp only [isFreshWidth3Mono, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true] at hpred
      exact ⟨hmem, hpred.1.1.1, hpred.1.1.2⟩
    | none =>
      rw [hf1] at hsel
      cases hf2 : (simplifyCNF pathVars F).find? isWidth3Mono with
      | some c₂ =>
        rw [hf2] at hsel; cases hsel
        have hmem := List.mem_of_find?_eq_some hf2
        have hpred := List.find?_some hf2
        simp only [isWidth3Mono, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff, List.all_eq_true] at hpred
        exact ⟨hmem, hpred.1.1, hpred.1.2⟩
      | none =>
        rw [hf2] at hsel
        exact hfirst c hsel

theorem validSelector_canonicalNonMonotone [DecidableEq X] {F : CNF X} {D : List (Clause X)}
    (hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c) :
    ValidSelector F (canonicalNonMonotoneSelector D) := by
  intro shoot pathVars hnil hex
  cases hsel : canonicalNonMonotoneSelector D shoot pathVars (simplifyCNF pathVars F) with
  | some c =>
    obtain ⟨hmem, hne, hM⟩ := canonicalNonMonotoneSelector_mem hD shoot pathVars hsel
    exact ⟨c, rfl, hmem, hne, hM⟩
  | none =>
    exfalso
    obtain ⟨c₀, hc₀, _, _, _⟩ := validSelector_firstMonotone F shoot pathVars hnil hex
    unfold canonicalNonMonotoneSelector at hsel
    by_cases h : shoot.length < D.length
    · simp only [h, ↓reduceDIte] at hsel
      by_cases hmem : D.get ⟨shoot.length, h⟩ ∈ simplifyCNF pathVars F
      · simp only [hmem, ↓reduceIte] at hsel; cases hsel
      · simp only [hmem, ↓reduceIte, hc₀] at hsel; cases hsel
    · simp only [h, ↓reduceDIte] at hsel
      cases hf1 : (simplifyCNF pathVars F).find? (isFreshWidth3Mono (clausesVars D) shoot) with
      | some _ => rw [hf1] at hsel; cases hsel
      | none =>
        rw [hf1] at hsel
        cases hf2 : (simplifyCNF pathVars F).find? isWidth3Mono with
        | some _ => rw [hf2] at hsel; cases hsel
        | none => rw [hf2, hc₀] at hsel; cases hsel

/-- General `(k, X)`-tree soundness of `buildTransversalTreeAux` for any CNF `F` whose clauses each
contain at most `k` positive literals (in particular, any `k`-CNF) and has no transversal of size
`< t`, with `pathVars.card + d = t`. -/
theorem buildTransversalTreeAux_isKXTree_of_noSmall [DecidableEq X] {k t : ℕ} {F : CNF X}
    (hPos : ∀ c ∈ F, (c.filter fun l ↦ l.2).length ≤ k)
    (hNoSmall : ∀ S : Finset X, IsTransversal F S → t ≤ S.card)
    {sel} (hSel : ValidSelector F sel)
    (d : ℕ) (shoot : List (List X)) (pathVars : Finset X) (hd : pathVars.card + d = t) :
    IsKXTreeAux k (buildTransversalTreeAux F sel false d shoot pathVars) pathVars d := by
  induction d generalizing shoot pathVars with
  | zero =>
    rw [buildTransversalTreeAux_zero]
    split_ifs <;> simp [isKXTreeAux_leaf_true, isKXTreeAux_leaf_false]
  | succ d ih =>
    rw [buildTransversalTreeAux_succ]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hnil : [] ∈ simplifyCNF pathVars F
    · simp only [hnil, ↓reduceIte, isKXTreeAux_leaf_true]
    · simp only [hnil, ↓reduceIte]
      have hnotTr : ¬ IsTransversal F pathVars := fun hTr ↦ by
        have hle := hNoSmall pathVars hTr; omega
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
      have hvars_len : vars.length ≤ k := by
        rw [mem_simplifyCNF] at hcF'
        obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
        have hsub : c.Sublist (c₀.filter fun l ↦ l.2) :=
          simplifyClause_sublist_pos_of_monotone hsc hM
        calc
          vars.length ≤ (c.map Prod.fst).length := List.Sublist.length_le (List.dedup_sublist _)
          _ = c.length := List.length_map _
          _ ≤ (c₀.filter fun l ↦ l.2).length := hsub.length_le
          _ ≤ k := hPos c₀ hc₀F
      have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
        intro a ha
        have ha' : a ∈ c.map Prod.fst := List.mem_dedup.mp ha
        rw [List.mem_map] at ha'
        obtain ⟨l, hl, rfl⟩ := ha'
        rw [mem_simplifyCNF] at hcF'
        obtain ⟨_, _, hsc⟩ := hcF'
        exact simplifyClause_vars_disjoint hsc hl
      have hmap_fst : (vars.map fun a ↦
          (a, buildTransversalTreeAux F sel false d (shoot ++ [vars]) (insert a pathVars))).map
            Prod.fst = vars := by
        simp [List.map_map, Function.comp_def]
      rw [isKXTreeAux_node]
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

/-- Set of labels seen at least once in `shoot`. -/
@[expose] def shootSeen1 [DecidableEq X] (shoot : List (List X)) : Finset X :=
  shoot.flatten.toFinset

/-- Set of labels seen at least twice in `shoot`. -/
@[expose] def shootSeen2 [DecidableEq X] (shoot : List (List X)) : Finset X :=
  (shoot.flatten.filter fun a ↦ decide (2 ≤ shootLabelCount shoot a)).toFinset

theorem shootSeen1_nil [DecidableEq X] : shootSeen1 ([] : List (List X)) = ∅ := by
  simp [shootSeen1]

theorem shootSeen2_nil [DecidableEq X] : shootSeen2 ([] : List (List X)) = ∅ := by
  simp [shootSeen2]

theorem mem_shootSeen1_iff [DecidableEq X] (shoot : List (List X)) (a : X) :
    a ∈ shootSeen1 shoot ↔ 1 ≤ shootLabelCount shoot a := by
  induction shoot with
  | nil => simp [shootSeen1, shootLabelCount_nil]
  | cons L rest ih =>
    simp only [shootSeen1, List.flatten_cons, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, shootLabelCount_cons]
    have hih : a ∈ rest.flatten ↔ 1 ≤ shootLabelCount rest a := by
      simpa [shootSeen1] using ih
    by_cases hL : a ∈ L <;> simp [hL, hih]

theorem mem_shootSeen2_iff [DecidableEq X] (shoot : List (List X)) (a : X) :
    a ∈ shootSeen2 shoot ↔ 2 ≤ shootLabelCount shoot a := by
  simp only [shootSeen2, List.mem_toFinset, List.mem_filter, List.mem_flatten,
    decide_eq_true_eq, and_iff_right_iff_imp]
  intro h2
  have h1 : 1 ≤ shootLabelCount shoot a := by omega
  have := (mem_shootSeen1_iff shoot a).mpr h1
  simpa [shootSeen1] using this

theorem shootSeen2_subset_shootSeen1 [DecidableEq X] (shoot : List (List X)) :
    shootSeen2 shoot ⊆ shootSeen1 shoot := by
  intro a ha
  rw [mem_shootSeen2_iff] at ha
  exact (mem_shootSeen1_iff shoot a).mpr (by omega)

theorem shootLabelCount_append_singleton [DecidableEq X] (shoot : List (List X))
    (vars : List X) (a : X) :
    shootLabelCount (shoot ++ [vars]) a =
      shootLabelCount shoot a + (if a ∈ vars then 1 else 0) := by
  rw [shootLabelCount_append, shootLabelCount_cons, shootLabelCount_nil, add_zero]

theorem shootSeen1_append_singleton [DecidableEq X] (shoot : List (List X))
    (vars : List X) :
    shootSeen1 (shoot ++ [vars]) = shootSeen1 shoot ∪ vars.toFinset := by
  ext a
  simp only [mem_shootSeen1_iff, Finset.mem_union, List.mem_toFinset,
    shootLabelCount_append_singleton]
  by_cases h : a ∈ vars <;> simp [h]

theorem shootSeen2_append_singleton [DecidableEq X] (shoot : List (List X))
    (vars : List X) :
    shootSeen2 (shoot ++ [vars]) =
      shootSeen2 shoot ∪ (shootSeen1 shoot ∩ vars.toFinset) := by
  ext a
  simp only [mem_shootSeen2_iff, mem_shootSeen1_iff, Finset.mem_union, Finset.mem_inter,
    List.mem_toFinset, shootLabelCount_append_singleton]
  by_cases h : a ∈ vars
  · simp only [h, ↓reduceIte, and_true]; omega
  · simp only [h, ↓reduceIte, add_zero, and_false, or_false]

/-- If `F` is a 3-CNF and `c ∈ simplifyCNF pathVars F` has 3 distinct variables, then
`c` is an original width-3 clause in `F` disjoint from `pathVars`. -/
theorem simplifyClause_width3_mem_orig [DecidableEq X] {F : CNF X} (hK : IsKCNF 3 F)
    {pathVars : Finset X} {c : Clause X} (hcF' : c ∈ simplifyCNF pathVars F)
    (hdedup : (c.map Prod.fst).dedup.length = 3) :
    c ∈ F ∧ c.length = 3 ∧ ClauseDistinctVars c ∧ ∀ l ∈ c, l.1 ∉ pathVars := by
  rw [mem_simplifyCNF] at hcF'
  obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
  have hle1 : (c.map Prod.fst).dedup.length ≤ (c.map Prod.fst).length :=
    List.Sublist.length_le (List.dedup_sublist _)
  have hle2 : c.length ≤ c₀.length := simplifyClause_length_le hsc
  have hle3 : c₀.length ≤ 3 := hK c₀ hc₀F
  rw [List.length_map] at hle1
  have hclen : c.length = 3 := by omega
  have hceq : c.length = c₀.length := by omega
  have hc_orig : c = c₀ := simplifyClause_length_eq_imp_mem hsc hceq
  have hnd : ClauseDistinctVars c := by
    rw [clauseDistinctVars_iff]
    have heq_dedup : (c.map Prod.fst).dedup = c.map Prod.fst :=
      (List.dedup_sublist _).eq_of_length (by rw [List.length_map, hdedup, hclen])
    rw [← heq_dedup]
    exact List.nodup_dedup _
  refine ⟨hc_orig ▸ hc₀F, hclen, hnd, fun l hl ↦ simplifyClause_vars_disjoint hsc hl⟩

private lemma allNodesDoubleOrDegLeTwo_of_branch2_none [DecidableEq X] {F : CNF X}
    (hK : IsKCNF 3 F) {D : List (Clause X)}
    (hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c)
    {shoot₀ : List (List X)} {pathVars₀ : Finset X}
    (hnone : (simplifyCNF pathVars₀ F).find? (isFreshWidth3Mono (clausesVars D) shoot₀) = none) :
    ∀ (d' : ℕ) (shoot : List (List X)) (pathVars : Finset X),
      (∀ a, shootLabelCount shoot₀ a ≤ shootLabelCount shoot a) →
      pathVars₀ ⊆ pathVars →
      AllNodesDoubleOrDegLeTwo
        (buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d' shoot pathVars)
        (shootSeen1 shoot) (shootSeen2 shoot) := by
  intro d'
  induction d' with
  | zero =>
    intro shoot pathVars _ _
    rw [buildTransversalTreeAux_zero]
    split_ifs <;> simp [allNodesDoubleOrDegLeTwo_leaf]
  | succ d' ih =>
    intro shoot pathVars hsh_mono hpv_sub
    rw [buildTransversalTreeAux_succ]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hnil
    · simp [allNodesDoubleOrDegLeTwo_leaf]
    · cases hsel : canonicalNonMonotoneSelector D shoot pathVars (simplifyCNF pathVars F) with
      | none => simp [allNodesDoubleOrDegLeTwo_leaf]
      | some c =>
        dsimp only
        set vars := (c.map Prod.fst).dedup
        by_cases hemp : vars.isEmpty = true
        · simp [hemp, allNodesDoubleOrDegLeTwo_leaf]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcF', _, hM⟩ := canonicalNonMonotoneSelector_mem hD shoot pathVars hsel
          have hmap_fst : (vars.map fun a ↦
              (a, buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d'
                (shoot ++ [vars]) (insert a pathVars))).map Prod.fst = vars := by
            simp [List.map_map, Function.comp_def]
          rw [allNodesDoubleOrDegLeTwo_node]
          refine ⟨?_, ?_⟩
          · by_cases hle2 : vars.length ≤ 2
            · exact Or.inl (by rw [List.length_map]; exact hle2)
            · right
              have hvars_le3 : vars.length ≤ 3 := by
                rw [mem_simplifyCNF] at hcF'
                obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
                calc
                  vars.length ≤ (c.map Prod.fst).length :=
                    List.Sublist.length_le (List.dedup_sublist _)
                  _ = c.length := List.length_map _
                  _ ≤ c₀.length := simplifyClause_length_le hsc
                  _ ≤ 3 := hK c₀ hc₀F
              have hvars3 : vars.length = 3 := by omega
              obtain ⟨hcF, hclen, _, hdisj⟩ := simplifyClause_width3_mem_orig hK hcF' hvars3
              have hc_in_F0 : c ∈ simplifyCNF pathVars₀ F := by
                rw [mem_simplifyCNF]
                exact ⟨c, hcF, simplifyClause_eq_self_of_monotone hM
                  (fun l hl hmem ↦ hdisj l hl (hpv_sub hmem))⟩
              have hnot_fresh := List.find?_eq_none.mp hnone c hc_in_F0
              have hcne : c ≠ [] := fun h ↦ by simp [h] at hclen
              have hall_false : (c.all fun l ↦
                  !(decide (l.1 ∈ clausesVars D) && decide (2 ≤ shootLabelCount shoot₀ l.1))) =
                  false := by
                by_contra htrue
                have htrue' : (c.all fun l ↦
                    !(decide (l.1 ∈ clausesVars D) && decide (2 ≤ shootLabelCount shoot₀ l.1))) =
                    true := Bool.eq_true_of_not_eq_false htrue
                apply hnot_fresh
                simp only [isFreshWidth3Mono, Bool.and_eq_true, Bool.not_eq_true',
                  List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq]
                exact ⟨⟨⟨hcne, hM⟩, hvars3⟩, fun x hx ↦ by
                  have h := List.all_eq_true.mp htrue' x hx
                  cases hb : (decide (x.1 ∈ clausesVars D) &&
                    decide (2 ≤ shootLabelCount shoot₀ x.1)) <;> simp_all⟩
              rw [List.all_eq_false] at hall_false
              obtain ⟨l, hl, hbad⟩ := hall_false
              have hbad' : l.1 ∈ clausesVars D ∧ 1 < shootLabelCount shoot₀ l.1 := by
                simpa [Bool.and_eq_true, decide_eq_true_eq] using hbad
              have hl_vars : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
              have hl_seen2 : l.1 ∈ shootSeen2 shoot :=
                (mem_shootSeen2_iff shoot l.1).mpr (by have := hsh_mono l.1; omega)
              exact ⟨(l.1, buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d'
                (shoot ++ [vars]) (insert l.1 pathVars)),
                List.mem_map.mpr ⟨l.1, hl_vars, rfl⟩, hl_seen2⟩
          · intro p hp
            rw [List.mem_map] at hp
            obtain ⟨a, _, rfl⟩ := hp
            rw [hmap_fst, ← shootSeen1_append_singleton, ← shootSeen2_append_singleton]
            exact ih (shoot ++ [vars]) (insert a pathVars)
              (fun b ↦ by rw [shootLabelCount_append_singleton]; have := hsh_mono b; omega)
              (hpv_sub.trans (Finset.subset_insert a pathVars))

/-- **Lemma `lemma:disjoint-marking` + fullness invariant (`sections/non-monotone.tex:76-95`)**:
For any 3-CNF `F` and `D = greedyDisjointWidth3 F`, every subtree below depth `m = D.length`
built with `canonicalNonMonotoneSelector D` satisfies `HasFullnessProperty (clausesVars D)`. -/
theorem hasFullnessProperty_after_prefix [DecidableEq X] {F : CNF X} (hK : IsKCNF 3 F)
    (d' : ℕ) (shoot : List (List X)) (pathVars : Finset X)
    (hlen_ge : (greedyDisjointWidth3 F).length ≤ shoot.length) :
    HasFullnessProperty (clausesVars (greedyDisjointWidth3 F))
      (buildTransversalTreeAux F (canonicalNonMonotoneSelector (greedyDisjointWidth3 F))
        false d' shoot pathVars)
      pathVars (shootSeen1 shoot) (shootSeen2 shoot) := by
  set D := greedyDisjointWidth3 F
  obtain ⟨hDsub, _, hDmax⟩ := greedyDisjointWidth3_props F
  have hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c :=
    fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩
  induction d' generalizing shoot pathVars with
  | zero =>
    rw [buildTransversalTreeAux_zero]
    split_ifs <;> simp [hasFullnessProperty_leaf]
  | succ d' ih =>
    by_cases hnil : [] ∈ simplifyCNF pathVars F
    · have hleaf : buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false
          (d' + 1) shoot pathVars = .leaf true := by
        rw [buildTransversalTreeAux_succ]; simp [hnil]
      rw [hleaf, hasFullnessProperty_leaf]; trivial
    · cases hfind : (simplifyCNF pathVars F).find? (isFreshWidth3Mono (clausesVars D) shoot) with
      | none =>
        have hAll := allNodesDoubleOrDegLeTwo_of_branch2_none hK hD hfind (d' + 1) shoot pathVars
          (fun _ ↦ le_rfl) (Finset.Subset.refl _)
        cases hT : buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false
            (d' + 1) shoot pathVars with
        | leaf b => simp [hasFullnessProperty_leaf]
        | node cs =>
          rw [hT] at hAll
          rw [hasFullnessProperty_node]
          exact Or.inl hAll
      | some c =>
        have hsel_eq : canonicalNonMonotoneSelector D shoot pathVars (simplifyCNF pathVars F) =
            some c := by
          unfold canonicalNonMonotoneSelector
          have hnotlt : ¬ (shoot.length < D.length) := by omega
          simp only [hnotlt, ↓reduceDIte, hfind]
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [isFreshWidth3Mono, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hpred
        obtain ⟨⟨⟨_, hM⟩, hvars3⟩, hfresh⟩ := hpred
        set vars := (c.map Prod.fst).dedup
        have hvars_ne : vars ≠ [] := fun h ↦ by simp [vars, h] at hvars3
        have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
        have hTnode : buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false
            (d' + 1) shoot pathVars =
            .node (vars.map fun a ↦
              (a, buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d'
                (shoot ++ [vars]) (insert a pathVars))) := by
          conv_lhs => rw [buildTransversalTreeAux_succ]
          simp only [hnil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsel_eq]
          change (if vars.isEmpty = true then _ else _) = _
          simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hTnode, hasFullnessProperty_node]
        right
        have hmap_fst : (vars.map fun a ↦
            (a, buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d'
              (shoot ++ [vars]) (insert a pathVars))).map Prod.fst = vars := by
          simp [List.map_map, Function.comp_def]
        refine ⟨?_, ?_⟩
        · obtain ⟨hcF, hclen, hcnd, _⟩ := simplifyClause_width3_mem_orig hK hmem hvars3
          have hnot_disj := hDmax c hcF hclen hcnd hM
          rw [Finset.not_disjoint_iff] at hnot_disj
          obtain ⟨v, hv_c, hv_XD⟩ := hnot_disj
          rw [mem_clauseVars, List.mem_map] at hv_c
          obtain ⟨l, hl, rfl⟩ := hv_c
          have hl_fresh := hfresh l hl
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hl_fresh
          have hl_not2 : l.1 ∉ shootSeen2 shoot := by
            rw [mem_shootSeen2_iff]
            rcases hl_fresh with hnotXD | hnot2
            · exact (hnotXD hv_XD).elim
            · exact hnot2
          have hl_vars : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
          exact ⟨(l.1, buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false d'
            (shoot ++ [vars]) (insert l.1 pathVars)),
            List.mem_map.mpr ⟨l.1, hl_vars, rfl⟩, hv_XD, hl_not2⟩
        · intro p hp
          rw [List.mem_map] at hp
          obtain ⟨a, _, rfl⟩ := hp
          rw [hmap_fst, ← shootSeen1_append_singleton, ← shootSeen2_append_singleton]
          exact ih (shoot ++ [vars]) (insert a pathVars) (by simp; omega)

end CanonicalSelector

end Papers.arxiv_2403_09134
