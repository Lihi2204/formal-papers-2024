module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Abate, Mirco Giacobbe, Yannik
   Schnitzer, "Bisimulation Learning", arXiv:2405.15723, https://arxiv.org/abs/2405.15723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_15723.WellFoundedBisimulation

import Mathlib.Tactic.Linarith

/-!
# Binary Decision Tree Partition Templates

This module formalizes Section 4.2 (Definition 8, Equation (8), label-preserving top-node
constructions, and template enlargement) of Abate, Giacobbe, and Schnitzer, *Bisimulation
Learning* (`arXiv:2405.15723`, `main.tex`).

## Main definitions

- `BDTTemplate`: Parametric binary decision tree templates over state space `S`, parameter space
  `Θ`, and class space `C` (Definition 8, `main.tex:691-706`).
- `BDTTemplate.eval`: Induced parametric state classifier `f_t : Θ → S → C`, bridged to
  `Cslib.DecisionTree` via `BDTTemplate.toCslibDecisionTree`.
- `labelOfThresholds`: Threshold-based observation labelling `⟦s⟧ = {a ∈ AP | p_a(s) ≥ 0}`
  (Equation (8), `main.tex:750-752`).
- `BDTTemplate.obsTree` and `BDTTemplate.taggedObsTree`: Top-node observation-encoding BDT
  templates (`main.tex:754-756`).
- `BDTTemplate.enlarge`: Single-layer BDT enlargement doubling leaf classes (`main.tex:784`).

## Main results

- `BDTTemplate.eval_eq_cslib_eval`: Semantic agreement with `Cslib.DecisionTree.eval`.
- `BDTTemplate.obsTree_labelPreserving` and `BDTTemplate.taggedObsTree_labelPreserving`:
  Every parameter instantiation of an observation-encoded BDT template is label-preserving.
- `BDTTemplate.leafCount_enlarge`, `BDTTemplate.depth_enlarge`, and
  `BDTTemplate.enlarge_labelPreserving`: Enlargement doubles available partitions, increases
  depth by 1, refines the induced partition, and preserves label-preservation.
-/

public section

namespace Papers.arxiv_2405_15723

universe u v w z

/-- Binary decision tree templates `𝕋` over state space `S`, parameter space `Θ`, and class
space `C` (Definition 8, `main.tex:691-706`). -/
inductive BDTTemplate (S : Type u) (Θ : Type v) (C : Type w) : Type (max u v w)
  /-- Leaf node assigning a constant class `c ∈ C`. -/
  | leaf (c : C) : BDTTemplate S Θ C
  /-- Decision node branching left (`p θ s ≥ 0`) or right (`p θ s < 0`). -/
  | node (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) : BDTTemplate S Θ C

namespace BDTTemplate

variable {S : Type u} {Θ : Type v} {C : Type w}

/-- The parametric state classifier `f_t : Θ → S → C` induced by a binary decision tree template
`t` (Definition 8, `main.tex:698-705`). -/
noncomputable def eval : BDTTemplate S Θ C → Θ → S → C
  | .leaf c, _, _ => c
  | .node p left right, θ, s => by
    classical
    exact if 0 ≤ p θ s then eval left θ s else eval right θ s

@[simp]
theorem eval_leaf (c : C) (θ : Θ) (s : S) : (leaf (S := S) (Θ := Θ) c).eval θ s = c := by
  simp only [eval]

/-- Branching equation at a decision node when `p θ s ≥ 0`. -/
theorem eval_node_of_nonneg (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) (θ : Θ) (s : S)
    (hp : 0 ≤ p θ s) : (node p left right).eval θ s = left.eval θ s := by
  classical
  simp only [eval]
  split_ifs
  rfl

/-- Branching equation at a decision node when `p θ s < 0`. -/
theorem eval_node_of_neg (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) (θ : Θ) (s : S)
    (hp : p θ s < 0) : (node p left right).eval θ s = right.eval θ s := by
  classical
  simp only [eval]
  split_ifs with h
  · exact absurd (lt_of_lt_of_le hp h) (lt_irrefl _)
  · rfl

/-- Number of leaves (available partition slots) in a BDT template. -/
def leafCount : BDTTemplate S Θ C → ℕ
  | .leaf _ => 1
  | .node _ left right => left.leafCount + right.leafCount

@[simp]
theorem leafCount_leaf (c : C) : (leaf (S := S) (Θ := Θ) c).leafCount = 1 := by
  simp only [leafCount]

@[simp]
theorem leafCount_node (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) :
    (node p left right).leafCount = left.leafCount + right.leafCount := by
  simp only [leafCount]

/-- Depth of a BDT template. -/
def depth : BDTTemplate S Θ C → ℕ
  | .leaf _ => 0
  | .node _ left right => max left.depth right.depth + 1

@[simp]
theorem depth_leaf (c : C) : (leaf (S := S) (Θ := Θ) c).depth = 0 := by
  simp only [depth]

@[simp]
theorem depth_node (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) :
    (node p left right).depth = max left.depth right.depth + 1 := by
  simp only [depth]

/-- The set of class labels appearing at the leaves of a BDT template. -/
def leaves : BDTTemplate S Θ C → Set C
  | .leaf c => {c}
  | .node _ left right => left.leaves ∪ right.leaves

@[simp]
theorem leaves_leaf (c : C) : (leaf (S := S) (Θ := Θ) c).leaves = {c} := by
  simp only [leaves]

@[simp]
theorem leaves_node (p : Θ → S → ℝ) (left right : BDTTemplate S Θ C) :
    (node p left right).leaves = left.leaves ∪ right.leaves := by
  simp only [leaves]

/-- Evaluating a BDT template always produces a class occurring at one of its leaves. -/
theorem eval_mem_leaves (t : BDTTemplate S Θ C) (θ : Θ) (s : S) : t.eval θ s ∈ t.leaves := by
  induction t with
  | leaf c => simp only [eval_leaf, leaves_leaf, Set.mem_singleton_iff]
  | node p left right ihl ihr =>
    by_cases hp : 0 ≤ p θ s
    · rw [eval_node_of_nonneg p left right θ s hp, leaves_node]
      exact Or.inl ihl
    · rw [eval_node_of_neg p left right θ s (lt_of_not_ge hp), leaves_node]
      exact Or.inr ihr

/-- Map a function across all leaf classes of a BDT template. -/
def mapLeaves {D : Type z} (φ : C → D) : BDTTemplate S Θ C → BDTTemplate S Θ D
  | .leaf c => .leaf (φ c)
  | .node p left right => .node p (left.mapLeaves φ) (right.mapLeaves φ)

@[simp]
theorem eval_mapLeaves {D : Type z} (φ : C → D) (t : BDTTemplate S Θ C) (θ : Θ) (s : S) :
    (t.mapLeaves φ).eval θ s = φ (t.eval θ s) := by
  induction t with
  | leaf c => simp only [mapLeaves, eval_leaf]
  | node p left right ihl ihr =>
    by_cases hp : 0 ≤ p θ s
    · simp only [mapLeaves, eval_node_of_nonneg p _ _ θ s hp, ihl]
    · have hneg : p θ s < 0 := lt_of_not_ge hp
      simp only [mapLeaves, eval_node_of_neg p _ _ θ s hneg, ihr]

@[simp]
theorem leaves_mapLeaves {D : Type z} (φ : C → D) (t : BDTTemplate S Θ C) :
    (t.mapLeaves φ).leaves = φ '' t.leaves := by
  induction t with
  | leaf c => simp only [mapLeaves, leaves_leaf, Set.image_singleton]
  | node p left right ihl ihr =>
    simp only [mapLeaves, leaves_node, ihl, ihr, Set.image_union]

/-! ## Bridge to `Cslib.DecisionTree` -/

/-- Convert a `BDTTemplate` to an upstream `Cslib.DecisionTree` queried on predicates
`p : Θ → S → ℝ` (swapping branch order because `Cslib.DecisionTree.eval` sends `true` to the
second subtree and `false` to the first). -/
def toCslibDecisionTree : BDTTemplate S Θ C → Cslib.DecisionTree (Θ → S → ℝ) C
  | .leaf c => .leaf c
  | .node p left right => .node p right.toCslibDecisionTree left.toCslibDecisionTree

/-- Semantic agreement between `BDTTemplate.eval` and `Cslib.DecisionTree.eval`. -/
theorem eval_eq_cslib_eval (t : BDTTemplate S Θ C) (θ : Θ) (s : S) :
    t.eval θ s =
      t.toCslibDecisionTree.eval (fun p ↦ by classical exact decide (0 ≤ p θ s)) := by
  classical
  induction t with
  | leaf c =>
    simp only [eval_leaf, toCslibDecisionTree, Cslib.DecisionTree.eval_leaf]
  | node p left right ihl ihr =>
    simp only [toCslibDecisionTree, Cslib.DecisionTree.eval_node]
    by_cases hp : 0 ≤ p θ s
    · rw [eval_node_of_nonneg p left right θ s hp, ihl]
      simp only [decide_eq_true hp, Bool.cond_true]
    · have hneg : p θ s < 0 := lt_of_not_ge hp
      rw [eval_node_of_neg p left right θ s hneg, ihr]
      simp only [decide_eq_false hp, Bool.cond_false]

/-- Depth agreement between `BDTTemplate` and `Cslib.DecisionTree`. -/
theorem depth_toCslibDecisionTree (t : BDTTemplate S Θ C) :
    t.toCslibDecisionTree.depth = t.depth := by
  induction t with
  | leaf c => simp only [toCslibDecisionTree, Cslib.DecisionTree.depth_leaf, depth_leaf]
  | node p left right ihl ihr =>
    simp only [toCslibDecisionTree, Cslib.DecisionTree.depth_node, depth_node, ihl, ihr, max_comm]

/-! ## Equation (8) & Label-Preserving Top-Node BDT Construction (`main.tex:748-756`) -/

/-- Threshold-induced labelling function `⟦s⟧ = {a ∈ AP | p_a(s) ≥ 0}`
(Equation (8), `main.tex:750-752`). -/
def labelOfThresholds {AP : Type z} (p : AP → S → ℝ) (s : S) : Set AP :=
  {a : AP | 0 ≤ p a s}

@[simp]
theorem mem_labelOfThresholds_iff {AP : Type z} (p : AP → S → ℝ) (s : S) (a : AP) :
    a ∈ labelOfThresholds p s ↔ 0 ≤ p a s :=
  Iff.rfl

/-- Boolean observation vector recording `0 ≤ p a s` for each atomic proposition `a` in `aps`. -/
noncomputable def obsBits {AP : Type z} (p : AP → S → ℝ) (s : S) : List AP → List Bool
  | [] => []
  | a :: rest => (by classical exact decide (0 ≤ p a s)) :: obsBits p s rest

/-- Length of `obsBits p s aps` equals `aps.length`. -/
@[simp]
theorem length_obsBits {AP : Type z} (p : AP → S → ℝ) (s : S) (aps : List AP) :
    (obsBits p s aps).length = aps.length := by
  induction aps with
  | nil => rfl
  | cons _ rest ih => simp only [obsBits, List.length_cons, ih]

/-- Equal observation bit vectors imply identical satisfaction of every atomic proposition in
`aps`. -/
theorem nonneg_iff_of_obsBits_eq {AP : Type z} {p : AP → S → ℝ} {s t : S} {aps : List AP}
    (heq : obsBits p s aps = obsBits p t aps) {a : AP} (ha : a ∈ aps) :
    0 ≤ p a s ↔ 0 ≤ p a t := by
  classical
  induction aps with
  | nil => cases ha
  | cons b rest ih =>
    simp only [obsBits, List.cons.injEq] at heq
    rcases List.mem_cons.mp ha with rfl | hrest
    · have hb : decide (0 ≤ p a s) = decide (0 ≤ p a t) := heq.1
      simpa only [decide_eq_decide] using hb
    · exact ih heq.2 hrest

/-- Top-node BDT template fixing the observation predicates `p a` at the top levels and placing
parametric refinement subtrees `sub bs` below each observation signature `bs`
(`main.tex:754-756`). -/
def obsTree {AP : Type z} (p : AP → S → ℝ) :
    List AP → (List Bool → BDTTemplate S Θ C) → BDTTemplate S Θ C
  | [], sub => sub []
  | a :: rest, sub =>
    .node (fun _ s ↦ p a s)
      (obsTree p rest (fun bs ↦ sub (true :: bs)))
      (obsTree p rest (fun bs ↦ sub (false :: bs)))

/-- Evaluating `obsTree p aps sub` routes state `s` directly to the subtree `sub (obsBits p s aps)`
corresponding to its observation signature. -/
theorem eval_obsTree {AP : Type z} (p : AP → S → ℝ) (aps : List AP)
    (sub : List Bool → BDTTemplate S Θ C) (θ : Θ) (s : S) :
    (obsTree p aps sub).eval θ s = (sub (obsBits p s aps)).eval θ s := by
  classical
  induction aps generalizing sub with
  | nil => rfl
  | cons a rest ih =>
    by_cases hp : 0 ≤ p a s
    · rw [obsTree, eval_node_of_nonneg _ _ _ θ s hp, ih]
      simp only [obsBits, decide_eq_true hp]
    · have hneg : p a s < 0 := lt_of_not_ge hp
      rw [obsTree, eval_node_of_neg _ _ _ θ s hneg, ih]
      simp only [obsBits, decide_eq_false hp]

/-- **Label-Preserving BDT Construction** (`main.tex:748-756`): If `M.label = labelOfThresholds p`,
`aps` enumerates all atomic propositions, and distinct observation branches use disjoint leaf
classes, then EVERY parameter instantiation `θ : Θ` of `obsTree p aps sub` induces a
label-preserving state classifier on `M`. -/
theorem obsTree_labelPreserving {AP : Type z} {M : LabelledTransitionSystem S AP}
    (p : AP → S → ℝ) (hlab : M.label = labelOfThresholds p)
    (aps : List AP) (haps : ∀ a : AP, a ∈ aps)
    (sub : List Bool → BDTTemplate S Θ C)
    (hdisj : ∀ bs₁ bs₂ : List Bool, bs₁.length = aps.length → bs₂.length = aps.length →
      bs₁ ≠ bs₂ → Disjoint (sub bs₁).leaves (sub bs₂).leaves)
    (θ : Θ) :
    M.IsLabelPreservingClassifier (fun s ↦ (obsTree p aps sub).eval θ s) := by
  rw [LabelledTransitionSystem.isLabelPreservingClassifier_iff]
  intro s t hst
  rw [eval_obsTree, eval_obsTree] at hst
  have hbits : obsBits p s aps = obsBits p t aps := by
    by_contra hne
    have hd := hdisj _ _ (length_obsBits p s aps) (length_obsBits p t aps) hne
    have hms : (sub (obsBits p s aps)).eval θ s ∈ (sub (obsBits p s aps)).leaves :=
      eval_mem_leaves _ θ s
    have hmt : (sub (obsBits p t aps)).eval θ t ∈ (sub (obsBits p t aps)).leaves :=
      eval_mem_leaves _ θ t
    rw [← hst] at hmt
    exact Set.disjoint_left.mp hd hms hmt
  rw [hlab]
  ext a
  exact nonneg_iff_of_obsBits_eq hbits (haps a)

/-- Canonical tagged observation BDT template pairing each leaf class with its observation
signature `bs`, guaranteeing label-preservation unconditionally for any family of refinement
subtrees `sub`. -/
def taggedObsTree {AP : Type z} (p : AP → S → ℝ) (aps : List AP)
    (sub : List Bool → BDTTemplate S Θ C) : BDTTemplate S Θ (List Bool × C) :=
  obsTree p aps (fun bs ↦ (sub bs).mapLeaves (fun c ↦ (bs, c)))

/-- Every parameter instantiation of `taggedObsTree` is automatically label-preserving. -/
theorem taggedObsTree_labelPreserving {AP : Type z} {M : LabelledTransitionSystem S AP}
    (p : AP → S → ℝ) (hlab : M.label = labelOfThresholds p)
    (aps : List AP) (haps : ∀ a : AP, a ∈ aps)
    (sub : List Bool → BDTTemplate S Θ C) (θ : Θ) :
    M.IsLabelPreservingClassifier (fun s ↦ (taggedObsTree p aps sub).eval θ s) := by
  apply obsTree_labelPreserving p hlab aps haps _ _ θ
  intro bs₁ bs₂ _ _ hne
  rw [leaves_mapLeaves, leaves_mapLeaves, Set.disjoint_left]
  rintro ⟨b, c⟩ ⟨c₁, _, h1⟩ ⟨c₂, _, h2⟩
  have hb1 : bs₁ = b := congrArg Prod.fst h1
  have hb2 : bs₂ = b := congrArg Prod.fst h2
  exact hne (hb1.trans hb2.symm)

/-! ## Template Enlargement (`main.tex:784`) -/

/-- Enlarge a BDT template by adding one parametric decision layer at every leaf, splitting each
class `c` into `(c, true)` and `(c, false)` (`main.tex:784`). -/
def enlarge (pLeaf : C → Θ → S → ℝ) : BDTTemplate S Θ C → BDTTemplate S Θ (C × Bool)
  | .leaf c => .node (pLeaf c) (.leaf (c, true)) (.leaf (c, false))
  | .node p left right => .node p (left.enlarge pLeaf) (right.enlarge pLeaf)

/-- Enlarging a BDT template doubles the number of available partitions (`main.tex:784`). -/
theorem leafCount_enlarge (pLeaf : C → Θ → S → ℝ) (t : BDTTemplate S Θ C) :
    (t.enlarge pLeaf).leafCount = 2 * t.leafCount := by
  induction t with
  | leaf c =>
    simp only [enlarge, leafCount_node, leafCount_leaf]
  | node p left right ihl ihr =>
    simp only [enlarge, leafCount_node, ihl, ihr]
    omega

/-- Enlarging a BDT template adds one layer to its depth (`main.tex:784`). -/
theorem depth_enlarge (pLeaf : C → Θ → S → ℝ) (t : BDTTemplate S Θ C) :
    (t.enlarge pLeaf).depth = t.depth + 1 := by
  induction t with
  | leaf c =>
    simp only [enlarge, depth_node, depth_leaf, max_self]
  | node p left right ihl ihr =>
    simp only [enlarge, depth_node, ihl, ihr]
    omega

/-- Projecting the first component of an enlarged BDT recovers the original classifier exactly. -/
theorem fst_eval_enlarge (pLeaf : C → Θ → S → ℝ) (t : BDTTemplate S Θ C) (θ : Θ) (s : S) :
    ((t.enlarge pLeaf).eval θ s).1 = t.eval θ s := by
  induction t with
  | leaf c =>
    by_cases hp : 0 ≤ pLeaf c θ s
    · simp only [enlarge, eval_node_of_nonneg _ _ _ θ s hp, eval_leaf]
    · simp only [enlarge, eval_node_of_neg _ _ _ θ s (lt_of_not_ge hp), eval_leaf]
  | node p left right ihl ihr =>
    by_cases hp : 0 ≤ p θ s
    · simp only [enlarge, eval_node_of_nonneg _ _ _ θ s hp, ihl]
    · simp only [enlarge, eval_node_of_neg _ _ _ θ s (lt_of_not_ge hp), ihr]

/-- Enlargement refines the induced partition and preserves label-preservation (`main.tex:784`). -/
theorem enlarge_labelPreserving {AP : Type z} {M : LabelledTransitionSystem S AP}
    (pLeaf : C → Θ → S → ℝ) (t : BDTTemplate S Θ C) (θ : Θ)
    (hlp : M.IsLabelPreservingClassifier (t.eval θ)) :
    M.IsLabelPreservingClassifier ((t.enlarge pLeaf).eval θ) := by
  rw [LabelledTransitionSystem.isLabelPreservingClassifier_iff] at hlp ⊢
  intro s s' hss'
  apply hlp
  rw [← fst_eval_enlarge pLeaf t θ s, ← fst_eval_enlarge pLeaf t θ s', hss']

end BDTTemplate

end Papers.arxiv_2405_15723
