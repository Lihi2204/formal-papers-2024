module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15983.Defs
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interchange Distance Metric and $O(n \log n)$ Upper Bound

Formalization of Section 4 of Hossein Jowhari, *Hierarchical Clustering via Local Search*
(`arXiv:2405.15983`, `main.tex:599-629`): the interchange distance metric `interchangeDist`,
the $O(n \log n)$ upper bound (Lemma 7, `lem:interchange`), the twist–rotation interpretation
for ordered HC trees (`main.tex:621-628`), and Dasgupta's complete unweighted graph optimality
consequence (`main.tex:616`).

## Main definitions

- `InterchangeSteps`: multi-step reachability in `k` interchange operations on `HCTree n`.
- `interchangeDist`: `idist(T₁, T₂)`, the minimum number of interchange operations needed to
  convert `T₁` to `T₂` (`def:idist`, `main.tex:604-607`).
- `instMetricSpaceHCTree`: metric space structure on `HCTree n` induced by `interchangeDist`.
- `OrderedBTree.twist`, `OrderedBTree.rotateRight`: twist and rotation operations on ordered HC
  trees (`main.tex:621-628`).

## Main results

- `interchange_reachable`: any two HC trees of order `n` are connected by a finite sequence of
  interchanges (`main.tex:609`).
- `interchangeDist_self`, `interchangeDist_symm`, `interchangeDist_triangle`,
  `interchangeDist_eq_zero_iff`: metric axioms for `interchangeDist`.
- `interchangeDist_le`: explicit bound
  `interchangeDist T₁ T₂ ≤ 4 * (n - 1) * Nat.clog 2 n + 4 * (n - 2)`.
- `interchangeDist_isBigO`: Lemma 7 (`lem:interchange`, `main.tex:611-614`), asserting
  `idist(T₁, T₂) = O(n log n)` via `Cslib.CostIsBigO`.
- `const_weight_all_optimal`: Dasgupta's complete unweighted graph optimality corollary
  (`main.tex:616`).
-/

public section

namespace Papers.arxiv_2405_15983

/-! ### Multi-step interchange reachability -/

/-- `TreeInterchangeSteps k t₁ t₂` holds when `t₂` is obtained from `t₁` by `k` interchange
operations. -/
inductive TreeInterchangeSteps {α : Type*} : ℕ → UnorderedBTree α → UnorderedBTree α → Prop
  | zero (t : UnorderedBTree α) : TreeInterchangeSteps 0 t t
  | step {k : ℕ} {t₁ t₂ t₃ : UnorderedBTree α} :
      InterchangeStep t₁ t₂ → TreeInterchangeSteps k t₂ t₃ → TreeInterchangeSteps (k + 1) t₁ t₃

namespace TreeInterchangeSteps

variable {α : Type*}

theorem single {t₁ t₂ : UnorderedBTree α} (h : InterchangeStep t₁ t₂) :
    TreeInterchangeSteps 1 t₁ t₂ :=
  .step h (.zero t₂)

theorem trans {k₁ k₂ : ℕ} {t₁ t₂ t₃ : UnorderedBTree α}
    (h₁ : TreeInterchangeSteps k₁ t₁ t₂) (h₂ : TreeInterchangeSteps k₂ t₂ t₃) :
    TreeInterchangeSteps (k₁ + k₂) t₁ t₃ := by
  induction h₁ with
  | zero _ => simpa only [Nat.zero_add] using h₂
  | @step k a b c hstep _ ih =>
    simpa only [Nat.succ_add] using TreeInterchangeSteps.step hstep (ih h₂)

theorem symm {k : ℕ} {t₁ t₂ : UnorderedBTree α} (h : TreeInterchangeSteps k t₁ t₂) :
    TreeInterchangeSteps k t₂ t₁ := by
  induction h with
  | zero t => exact .zero t
  | @step k a b c hstep _ ih =>
    simpa only [Nat.add_comm] using ih.trans (single hstep.symm)

theorem cong_left {k : ℕ} {l l' : UnorderedBTree α} (r : UnorderedBTree α)
    (h : TreeInterchangeSteps k l l') :
    TreeInterchangeSteps k (.node l r) (.node l' r) := by
  induction h with
  | zero t => exact .zero (.node t r)
  | step hstep _ ih => exact .step (.cong r hstep) ih

theorem cong_right {k : ℕ} (l : UnorderedBTree α) {r r' : UnorderedBTree α}
    (h : TreeInterchangeSteps k r r') :
    TreeInterchangeSteps k (.node l r) (.node l r') := by
  rw [UnorderedBTree.node_comm l r, UnorderedBTree.node_comm l r']
  exact cong_left l h

theorem eq_of_zero {t₁ t₂ : UnorderedBTree α} (h : TreeInterchangeSteps 0 t₁ t₂) : t₁ = t₂ := by
  cases h
  rfl

theorem leafCount_eq {k : ℕ} {t₁ t₂ : UnorderedBTree α} (h : TreeInterchangeSteps k t₁ t₂) :
    t₁.leafCount = t₂.leafCount := by
  induction h with
  | zero _ => rfl
  | step hstep _ ih => exact hstep.leafCount_eq.trans ih

theorem leaves_eq [DecidableEq α] {k : ℕ} {t₁ t₂ : UnorderedBTree α}
    (h : TreeInterchangeSteps k t₁ t₂) : t₁.leaves = t₂.leaves := by
  induction h with
  | zero _ => rfl
  | step hstep _ ih => exact hstep.leaves_eq.trans ih

end TreeInterchangeSteps

/-- `InterchangeSteps k T₁ T₂` holds when HC tree `T₂` is obtained from `T₁` by `k` interchange
operations. -/
inductive InterchangeSteps {n : ℕ} : ℕ → HCTree n → HCTree n → Prop
  | zero (T : HCTree n) : InterchangeSteps 0 T T
  | step {k : ℕ} {T₁ T₂ T₃ : HCTree n} :
      HCInterchange T₁ T₂ → InterchangeSteps k T₂ T₃ → InterchangeSteps (k + 1) T₁ T₃

theorem interchangeSteps_iff_treeInterchangeSteps {n : ℕ} {k : ℕ} {T₁ T₂ : HCTree n} :
    InterchangeSteps k T₁ T₂ ↔
      TreeInterchangeSteps k T₁.toUnorderedBTree T₂.toUnorderedBTree := by
  constructor
  · intro h
    induction h with
    | zero T => exact .zero T.toUnorderedBTree
    | step hstep _ ih => exact .step ((hcInterchange_iff _ _).mp hstep) ih
  · intro h
    induction k generalizing T₁ with
    | zero =>
      have heq := TreeInterchangeSteps.eq_of_zero h
      have : T₁ = T₂ := HCTree.ext heq
      subst this
      exact .zero T₁
    | succ k ih =>
      cases h with
      | @step _ _ t₂ _ hstep hrest =>
        let Tmid : HCTree n := T₁.ofInterchange hstep
        have hhc : HCInterchange T₁ Tmid := by
          rw [hcInterchange_iff, HCTree.ofInterchange_toUnorderedBTree]
          exact hstep
        have hrest' : TreeInterchangeSteps k Tmid.toUnorderedBTree T₂.toUnorderedBTree := by
          rw [HCTree.ofInterchange_toUnorderedBTree]
          exact hrest
        exact .step hhc (ih hrest')

theorem InterchangeSteps.trans {n : ℕ} {k₁ k₂ : ℕ} {T₁ T₂ T₃ : HCTree n}
    (h₁ : InterchangeSteps k₁ T₁ T₂) (h₂ : InterchangeSteps k₂ T₂ T₃) :
    InterchangeSteps (k₁ + k₂) T₁ T₃ :=
  interchangeSteps_iff_treeInterchangeSteps.mpr
    ((interchangeSteps_iff_treeInterchangeSteps.mp h₁).trans
      (interchangeSteps_iff_treeInterchangeSteps.mp h₂))

theorem InterchangeSteps.symm {n : ℕ} {k : ℕ} {T₁ T₂ : HCTree n}
    (h : InterchangeSteps k T₁ T₂) : InterchangeSteps k T₂ T₁ :=
  interchangeSteps_iff_treeInterchangeSteps.mpr
    (interchangeSteps_iff_treeInterchangeSteps.mp h).symm

/-! ### Twist and rotation operations on ordered HC trees (`main.tex:621-628`) -/

namespace OrderedBTree

variable {α : Type*}

/-- Twist operation at the root of an ordered binary tree: swaps the left and right children
(`main.tex:621-622`). -/
def twist : OrderedBTree α → OrderedBTree α
  | .leaf a => .leaf a
  | .node l r => .node r l

/-- Right rotation at the root of an ordered binary tree: transforms `((A, B), C)` into
`(A, (B, C))` (`main.tex:621-622`). -/
def rotateRight : OrderedBTree α → OrderedBTree α
  | .node (.node a b) c => .node a (.node b c)
  | t => t

/-- Twisting an ordered binary tree does not change the underlying unordered HC tree
(`main.tex:628`). -/
theorem toUnordered_twist (t : OrderedBTree α) : t.twist.toUnordered = t.toUnordered := by
  cases t with
  | leaf a => rfl
  | node l r =>
    simp only [twist, UnorderedBTree.toUnordered_node]
    exact UnorderedBTree.node_comm r.toUnordered l.toUnordered

/-- Figure 2(b) (`main.tex:622`): twist on `x`, then right-rotate on `x`, then twist on the
resulting child yields `((A, C), B)` up to child ordering, which is a single interchange from
`((A, B), C)`. -/
theorem interchange_fig2b (A B C : OrderedBTree α) :
    InterchangeStep (node (node A B) C).toUnordered
      (match rotateRight (node (twist (node A B)) C) with
       | node b' ac => node (twist ac) b'
       | t => t).toUnordered := by
  simp only [twist, rotateRight, UnorderedBTree.toUnordered_node]
  rw [UnorderedBTree.node_comm C.toUnordered A.toUnordered]
  exact InterchangeStep.root A.toUnordered B.toUnordered C.toUnordered

/-- Figure 2(c) (`main.tex:622`): right-rotate on `x`, twist the new child `y`, then twist at
the root yields `((C, B), A)`, which is a single interchange from `((A, B), C)`. -/
theorem interchange_fig2c (A B C : OrderedBTree α) :
    InterchangeStep (node (node A B) C).toUnordered
      (twist (match rotateRight (node (node A B) C) with
       | node a bc => node a (twist bc)
       | t => t)).toUnordered := by
  simp only [twist, rotateRight, UnorderedBTree.toUnordered_node]
  rw [UnorderedBTree.node_comm A.toUnordered B.toUnordered,
    UnorderedBTree.node_comm C.toUnordered B.toUnordered]
  exact InterchangeStep.root B.toUnordered A.toUnordered C.toUnordered

/-- Every nontrivial right rotation corresponds to a single interchange on the underlying
unordered tree (`main.tex:628`). -/
theorem interchange_rotateRight (A B C : OrderedBTree α) :
    InterchangeStep (node (node A B) C).toUnordered
      (rotateRight (node (node A B) C)).toUnordered := by
  simp only [rotateRight, UnorderedBTree.toUnordered_node]
  rw [UnorderedBTree.node_comm A.toUnordered B.toUnordered,
    UnorderedBTree.node_comm A.toUnordered (UnorderedBTree.node B.toUnordered C.toUnordered)]
  exact InterchangeStep.root B.toUnordered A.toUnordered C.toUnordered

/-- Left-to-right list of leaf labels in an ordered full binary tree. -/
def leafList : OrderedBTree α → List α
  | .leaf a => [a]
  | .node l r => l.leafList ++ r.leafList

theorem leafList_length (t : OrderedBTree α) : t.leafList.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp only [leafList, List.length_append, leafCount_node, ihl, ihr]

theorem leafList_ne_nil (t : OrderedBTree α) : t.leafList ≠ [] := by
  intro h
  have h1 := t.leafList_length
  have h2 := t.leafCount_pos
  rw [h] at h1
  simp only [List.length_nil] at h1
  omega

theorem mem_leafList_iff [DecidableEq α] (t : OrderedBTree α) (a : α) :
    a ∈ t.leafList ↔ a ∈ t.leaves := by
  induction t with
  | leaf b => simp [leafList]
  | node l r ihl ihr => simp [leafList, ihl, ihr]

/-- Map a function over all leaf labels of an ordered full binary tree. -/
def map {β : Type*} (f : α → β) : OrderedBTree α → OrderedBTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

theorem map_equiv {β : Type*} (f : α → β) {t₁ t₂ : OrderedBTree α}
    (h : UnorderedEquiv t₁ t₂) : UnorderedEquiv (t₁.map f) (t₂.map f) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | node _ _ ihl ihr => exact .node ihl ihr
  | node_swap _ _ ihl ihr => exact .node_swap ihl ihr

theorem map_leafList {β : Type*} (f : α → β) (t : OrderedBTree α) :
    (t.map f).leafList = t.leafList.map f := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [map, leafList, ihl, ihr]

end OrderedBTree

/-! ### Functoriality of `UnorderedBTree.map` -/

namespace UnorderedBTree

variable {α β : Type*}

/-- Map a function over all leaf labels of an unordered full binary tree. -/
def map (f : α → β) (t : UnorderedBTree α) : UnorderedBTree β :=
  Quotient.lift (fun x ↦ (x.map f).toUnordered)
    (fun _ _ h ↦ Quotient.sound (OrderedBTree.map_equiv f h)) t

@[simp]
theorem map_toUnordered (f : α → β) (t : OrderedBTree α) :
    t.toUnordered.map f = (t.map f).toUnordered := by
  rfl

@[simp]
theorem map_leaf (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := by
  rw [← toUnordered_leaf, map_toUnordered, OrderedBTree.map, toUnordered_leaf]

@[simp]
theorem map_node (f : α → β) (l r : UnorderedBTree α) :
    (node l r).map f = node (l.map f) (r.map f) := by
  obtain ⟨x, rfl⟩ := l.exists_ordered_rep
  obtain ⟨y, rfl⟩ := r.exists_ordered_rep
  rw [← toUnordered_node, map_toUnordered, OrderedBTree.map, toUnordered_node,
    map_toUnordered, map_toUnordered]

@[simp]
theorem map_id (t : UnorderedBTree α) : t.map id = t := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp [map_leaf]
  | node l r ihl ihr => simp [ihl, ihr]

theorem map_comp {γ : Type*} (g : β → γ) (f : α → β) (t : UnorderedBTree α) :
    t.map (g ∘ f) = (t.map f).map g := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp [map_leaf]
  | node l r ihl ihr => simp [ihl, ihr]

theorem map_congr [DecidableEq α] {f g : α → β} {t : UnorderedBTree α}
    (h : ∀ a ∈ t.leaves, f a = g a) : t.map f = t.map g := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    simp only [map_leaf]
    exact congrArg leaf (h a (by simp))
  | node l r ihl ihr =>
    simp only [map_node]
    rw [ihl (fun a ha ↦ h a (by rw [leaves_node]; exact Finset.mem_union_left _ ha)),
      ihr (fun a ha ↦ h a (by rw [leaves_node]; exact Finset.mem_union_right _ ha))]

theorem map_leafCount (f : α → β) (t : UnorderedBTree α) :
    (t.map f).leafCount = t.leafCount := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp [map_leaf]
  | node l r ihl ihr => simp [ihl, ihr]

theorem map_height (f : α → β) (t : UnorderedBTree α) :
    (t.map f).height = t.height := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp [map_leaf]
  | node l r ihl ihr => simp [ihl, ihr]

theorem map_leaves [DecidableEq α] [DecidableEq β] (f : α → β) (t : UnorderedBTree α) :
    (t.map f).leaves = t.leaves.image f := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp
  | node l r ihl ihr => simp [Finset.image_union, ihl, ihr]

theorem map_isUniqueLeaf [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {t : UnorderedBTree α} (hu : t.IsUniqueLeaf) :
    (t.map f).IsUniqueLeaf := by
  refine isUniqueLeaf_of_card_leaves ?_
  rw [map_leaves, Finset.card_image_of_injective _ hf, map_leafCount]
  exact hu.card_leaves

theorem map_interchangeStep (f : α → β) {t₁ t₂ : UnorderedBTree α}
    (h : InterchangeStep t₁ t₂) : InterchangeStep (t₁.map f) (t₂.map f) := by
  induction h with
  | root A B C =>
    simp only [map_node]
    exact .root (A.map f) (B.map f) (C.map f)
  | cong r _ ih =>
    simp only [map_node]
    exact .cong (r.map f) ih

theorem map_interchangeSteps (f : α → β) {k : ℕ} {t₁ t₂ : UnorderedBTree α}
    (h : TreeInterchangeSteps k t₁ t₂) : TreeInterchangeSteps k (t₁.map f) (t₂.map f) := by
  induction h with
  | zero t => exact .zero (t.map f)
  | step hstep _ ih => exact .step (map_interchangeStep f hstep) ih

end UnorderedBTree

/-! ### Stage 1: Reshaping any tree to a canonical shape with the same leaf list (`≤ 2(n - 2)`) -/

/-- Right-comb tree obtained by prepending leaves of `l` onto `rest`. -/
private def listComb {α : Type*} : List α → UnorderedBTree α → UnorderedBTree α
  | [], rest => rest
  | a :: as, rest => UnorderedBTree.node (.leaf a) (listComb as rest)

private theorem listComb_append {α : Type*} (l₁ l₂ : List α) (rest : UnorderedBTree α) :
    listComb (l₁ ++ l₂) rest = listComb l₁ (listComb l₂ rest) := by
  induction l₁ with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, listComb, ih]

/-- Nonempty right-comb tree on a nonempty list of leaves. -/
private def nonemptyComb {α : Type*} : (l : List α) → l ≠ [] → UnorderedBTree α
  | [a], _ => UnorderedBTree.leaf a
  | a :: b :: bs, _ => UnorderedBTree.node (.leaf a) (nonemptyComb (b :: bs) (List.cons_ne_nil _ _))

private theorem nonemptyComb_cons {α : Type*} (a : α) (s : List α) (hs : s ≠ []) :
    nonemptyComb (a :: s) (List.cons_ne_nil _ _) =
      UnorderedBTree.node (.leaf a) (nonemptyComb s hs) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs => rfl

private theorem listComb_nonemptyComb {α : Type*} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    listComb l₁ (nonemptyComb l₂ h₂) =
      nonemptyComb (l₁ ++ l₂) (by simp [h₂]) := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, listComb, ih]
    exact (nonemptyComb_cons a (as ++ l₂) (by simp [h₂])).symm

/-- Converting `node t.toUnordered rest` into `listComb t.leafList rest` takes at most
`t.leafCount - 1` interchanges. -/
private theorem to_listComb_steps {α : Type*} (t : OrderedBTree α) (rest : UnorderedBTree α) :
    ∃ k ≤ t.leafCount - 1,
      TreeInterchangeSteps k (.node t.toUnordered rest) (listComb t.leafList rest) := by
  induction t generalizing rest with
  | leaf a =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [UnorderedBTree.toUnordered_leaf, OrderedBTree.leafList, listComb]
    exact .zero _
  | node l r ihl ihr =>
    have hrot : InterchangeStep (.node (.node l.toUnordered r.toUnordered) rest)
        (.node l.toUnordered (.node r.toUnordered rest)) := by
      rw [UnorderedBTree.node_comm l.toUnordered r.toUnordered,
        UnorderedBTree.node_comm l.toUnordered (.node r.toUnordered rest)]
      exact .root r.toUnordered l.toUnordered rest
    obtain ⟨kr, hkr, hr⟩ := ihr rest
    obtain ⟨kl, hkl, hl⟩ := ihl (listComb r.leafList rest)
    refine ⟨1 + kr + kl, ?_, ?_⟩
    · have := l.leafCount_pos
      have := r.leafCount_pos
      rw [OrderedBTree.leafCount_node]
      omega
    · have h1 := TreeInterchangeSteps.single hrot
      have h2 := TreeInterchangeSteps.cong_right l.toUnordered hr
      have h3 := (h1.trans h2).trans hl
      simpa only [UnorderedBTree.toUnordered_node, OrderedBTree.leafList, listComb_append] using h3

/-- Converting `t.toUnordered` into `nonemptyComb t.leafList` takes at most `t.leafCount - 2`
interchanges (truncated at `0` for `t.leafCount ≤ 2`). -/
private theorem to_nonemptyComb_steps {α : Type*} (t : OrderedBTree α) :
    ∃ k ≤ t.leafCount - 2,
      TreeInterchangeSteps k t.toUnordered (nonemptyComb t.leafList t.leafList_ne_nil) := by
  induction t with
  | leaf a =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [UnorderedBTree.toUnordered_leaf, OrderedBTree.leafList, nonemptyComb]
    exact .zero _
  | node l r _ ihr =>
    obtain ⟨kr, hkr, hr⟩ := ihr
    obtain ⟨kl, hkl, hl⟩ := to_listComb_steps l (nonemptyComb r.leafList r.leafList_ne_nil)
    refine ⟨kr + kl, ?_, ?_⟩
    · have hlp := l.leafCount_pos
      have hrp := r.leafCount_pos
      rw [OrderedBTree.leafCount_node]
      omega
    · have h1 := TreeInterchangeSteps.cong_right l.toUnordered hr
      have h2 := h1.trans hl
      rw [listComb_nonemptyComb l.leafList r.leafList r.leafList_ne_nil] at h2
      simpa only [UnorderedBTree.toUnordered_node, OrderedBTree.leafList] using h2

/-- Any two ordered binary trees with the same leaf list are within `2 * (n - 2)` interchanges. -/
private theorem same_leafList_steps {α : Type*} {t₁ t₂ : OrderedBTree α}
    (h : t₁.leafList = t₂.leafList) :
    ∃ k ≤ 2 * (t₁.leafCount - 2),
      TreeInterchangeSteps k t₁.toUnordered t₂.toUnordered := by
  obtain ⟨k₁, hk₁, h₁⟩ := to_nonemptyComb_steps t₁
  obtain ⟨k₂, hk₂, h₂⟩ := to_nonemptyComb_steps t₂
  have hc : t₁.leafCount = t₂.leafCount := by
    rw [← t₁.leafList_length, ← t₂.leafList_length, h]
  have hcomb : nonemptyComb t₁.leafList t₁.leafList_ne_nil =
      nonemptyComb t₂.leafList t₂.leafList_ne_nil := by
    congr 1
  rw [hcomb] at h₁
  exact ⟨k₁ + k₂, by omega, h₁.trans h₂.symm⟩

/-! ### Stage 2: Balanced binary tree of height `≤ Nat.clog 2 n` -/

/-- A balanced ordered full binary tree whose leaf list is `l` and whose height is at most
`Nat.clog 2 l.length`. -/
private def balancedTree {α : Type*} : (l : List α) → l ≠ [] → OrderedBTree α
  | [a], _ => .leaf a
  | a :: b :: bs, _ =>
    let l := a :: b :: bs
    let m := l.length / 2
    have hm1 : m < l.length := Nat.div_lt_self (by simp [l]) (by decide)
    have hm2 : l.length - m < l.length := by
      have : 0 < m := Nat.div_pos (by simp [l]) (by decide)
      omega
    have hne1 : l.take m ≠ [] := by
      intro h
      have hlen : (l.take m).length = 0 := by simp [h]
      rw [List.length_take, Nat.min_eq_left (le_of_lt hm1)] at hlen
      have : 0 < m := Nat.div_pos (by simp [l]) (by decide)
      omega
    have hne2 : l.drop m ≠ [] := by
      intro h
      have hlen : (l.drop m).length = 0 := by simp [h]
      rw [List.length_drop] at hlen
      omega
    .node (balancedTree (l.take m) hne1) (balancedTree (l.drop m) hne2)
termination_by l _ => l.length
decreasing_by
  · rw [List.length_take, Nat.min_eq_left (le_of_lt hm1)]; exact hm1
  · rw [List.length_drop]; exact hm2

private theorem balancedTree_ind {α : Type*} (P : (l : List α) → l ≠ [] → Prop)
    (hsingle : ∀ a, P [a] (List.cons_ne_nil a []))
    (hsplit : ∀ (a b : α) (bs : List α),
      let l := a :: b :: bs
      let m := l.length / 2
      ∀ (hne1 : l.take m ≠ []) (hne2 : l.drop m ≠ []),
        P (l.take m) hne1 → P (l.drop m) hne2 → P l (List.cons_ne_nil a (b :: bs)))
    (l : List α) (hl : l ≠ []) : P l hl := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => exact absurd rfl hl
    | cons a rest =>
      cases rest with
      | nil => exact hsingle a
      | cons b bs =>
        let l := a :: b :: bs
        have hln : l.length = n := hn
        let m := l.length / 2
        have hl_ge : 2 ≤ l.length := by simp [l]
        have hm_pos : 0 < m := Nat.div_pos hl_ge (by decide)
        have hm_lt : m < l.length := Nat.div_lt_self (by omega) (by decide)
        have hlen1 : (l.take m).length = m := by
          rw [List.length_take, Nat.min_eq_left (le_of_lt hm_lt)]
        have hlen2 : (l.drop m).length = l.length - m := List.length_drop
        have hne1 : l.take m ≠ [] := by
          intro h; rw [h] at hlen1; simp only [List.length_nil] at hlen1; omega
        have hne2 : l.drop m ≠ [] := by
          intro h; rw [h] at hlen2; simp only [List.length_nil] at hlen2; omega
        exact hsplit a b bs hne1 hne2
          (ih _ (by omega) (l.take m) hne1 rfl)
          (ih _ (by omega) (l.drop m) hne2 rfl)

private theorem balancedTree_leafList {α : Type*} (l : List α) (hl : l ≠ []) :
    (balancedTree l hl).leafList = l := by
  refine balancedTree_ind (fun l hl ↦ (balancedTree l hl).leafList = l) ?_ ?_ l hl
  · intro a; simp [balancedTree, OrderedBTree.leafList]
  · intro a b bs l m hne1 hne2 ih1 ih2
    unfold balancedTree
    simp only [OrderedBTree.leafList]
    rw [ih1, ih2]
    exact List.take_append_drop m l

private theorem balancedTree_map {α β : Type*} (f : α → β) (l : List α) (hl : l ≠ []) :
    (balancedTree l hl).map f = balancedTree (l.map f) (by simp [hl]) := by
  refine balancedTree_ind
    (fun l hl ↦ (balancedTree l hl).map f = balancedTree (l.map f) (by simp [hl])) ?_ ?_ l hl
  · intro a; simp [balancedTree, OrderedBTree.map]
  · intro a b bs l m hne1 hne2 ih1 ih2
    conv_lhs => unfold balancedTree
    conv_rhs => unfold balancedTree
    simp only [OrderedBTree.map]
    congr 1
    · rw [ih1]; congr 1; simp [l, m]
    · rw [ih2]; congr 1; simp [l, m]

private theorem balancedTree_height_le {α : Type*} (l : List α) (hl : l ≠ []) :
    (balancedTree l hl).height ≤ Nat.clog 2 l.length := by
  refine balancedTree_ind (fun l hl ↦ (balancedTree l hl).height ≤ Nat.clog 2 l.length) ?_ ?_ l hl
  · intro a; simp [balancedTree]
  · intro a b bs l m hne1 hne2 ih1 ih2
    have hl_ge : 2 ≤ l.length := by simp [l]
    have hm_pos : 0 < m := Nat.div_pos hl_ge (by decide)
    have hm_lt : m < l.length := Nat.div_lt_self (by omega) (by decide)
    have hlen1 : (l.take m).length = m := by
      rw [List.length_take, Nat.min_eq_left (le_of_lt hm_lt)]
    have hlen2 : (l.drop m).length = l.length - m := List.length_drop
    unfold balancedTree
    simp only [OrderedBTree.height_node]
    rw [hlen1] at ih1
    rw [hlen2] at ih2
    have hstep : Nat.clog 2 l.length = Nat.clog 2 ((l.length + 1) / 2) + 1 := by
      rw [Nat.clog_of_one_lt (by decide) (by omega)]
      have : (l.length + 2 - 1) / 2 = (l.length + 1) / 2 := by omega
      rw [this]
    have hmono1 : Nat.clog 2 m ≤ Nat.clog 2 ((l.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmono2 : Nat.clog 2 (l.length - m) ≤ Nat.clog 2 ((l.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    change 1 + max (balancedTree (l.take m) hne1).height
      (balancedTree (l.drop m) hne2).height ≤ Nat.clog 2 l.length
    omega

/-! ### Stage 3: Swapping any two leaves in `≤ 4 * height` interchanges -/

/-- Three-step swap of two root-children across two sibling internal nodes:
`((x, L₀), (y, R₀)) ↦ ((y, L₀), (x, R₀))`. -/
private theorem three_step_swap {α : Type*} (x y L₀ R₀ : UnorderedBTree α) :
    TreeInterchangeSteps 3
      (.node (.node x L₀) (.node y R₀))
      (.node (.node y L₀) (.node x R₀)) := by
  have h1 : InterchangeStep (.node (.node x L₀) (.node y R₀))
      (.node (.node (.node y R₀) L₀) x) := by
    rw [UnorderedBTree.node_comm x L₀, UnorderedBTree.node_comm (.node y R₀) L₀]
    exact .root L₀ x (.node y R₀)
  have h2 : InterchangeStep (.node (.node (.node y R₀) L₀) x)
      (.node (.node (.node y L₀) R₀) x) :=
    .cong x (.root y R₀ L₀)
  have h3 : InterchangeStep (.node (.node (.node y L₀) R₀) x)
      (.node (.node y L₀) (.node x R₀)) := by
    rw [UnorderedBTree.node_comm (.node y L₀) R₀,
      UnorderedBTree.node_comm (.node y L₀) (.node x R₀),
      UnorderedBTree.node_comm x R₀]
    exact .root R₀ (.node y L₀) x
  exact .step h1 (.step h2 (.single h3))

/-- Bubble a single leaf `x` up to be a direct child of the root in at most `t.height - 1`
interchanges, keeping all other leaves in a single complementary subtree `rest`. -/
private theorem exists_bubble_leaf {α : Type*} [DecidableEq α] (t : UnorderedBTree α)
    (hu : t.IsUniqueLeaf) {x : α} (hx : x ∈ t.leaves) (hne : t ≠ .leaf x) :
    ∃ rest : UnorderedBTree α, x ∉ rest.leaves ∧ rest.leaves ⊆ t.leaves ∧
      ∃ k ≤ t.height - 1, TreeInterchangeSteps k t (.node (.leaf x) rest) := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    simp only [UnorderedBTree.leaves_leaf, Finset.mem_singleton] at hx
    exact absurd (congrArg UnorderedBTree.leaf hx.symm) hne
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    rw [UnorderedBTree.leaves_node] at hx
    have hside :
        ∀ (u v : UnorderedBTree α),
          u.IsUniqueLeaf → Disjoint u.leaves v.leaves → x ∈ u.leaves →
          (u.IsUniqueLeaf → x ∈ u.leaves → u ≠ .leaf x →
            ∃ rest, x ∉ rest.leaves ∧ rest.leaves ⊆ u.leaves ∧
              ∃ k ≤ u.height - 1, TreeInterchangeSteps k u (.node (.leaf x) rest)) →
          ∃ rest, x ∉ rest.leaves ∧ rest.leaves ⊆ (UnorderedBTree.node u v).leaves ∧
            ∃ k ≤ (UnorderedBTree.node u v).height - 1,
              TreeInterchangeSteps k (.node u v) (.node (.leaf x) rest) := by
      intro u v huu hduv hxu ihu
      by_cases hul : u = .leaf x
      · subst hul
        refine ⟨v, fun hxv ↦ Finset.disjoint_left.mp hduv (by simp) hxv, ?_, 0, Nat.zero_le _,
          .zero _⟩
        rw [UnorderedBTree.leaves_node]
        exact Finset.subset_union_right
      · obtain ⟨rest, hxrest, hsub, k, hk, hsteps⟩ := ihu huu hxu hul
        have hstep1 : InterchangeStep (.node (.node (.leaf x) rest) v)
            (.node (.leaf x) (.node rest v)) := by
          rw [UnorderedBTree.node_comm (.leaf x) rest,
            UnorderedBTree.node_comm (.leaf x) (.node rest v)]
          exact .root rest (.leaf x) v
        have hheight_pos : 1 ≤ u.height := by
          induction u using UnorderedBTree.inductionOn with
          | leaf b =>
            simp only [UnorderedBTree.leaves_leaf, Finset.mem_singleton] at hxu
            exact absurd (congrArg UnorderedBTree.leaf hxu.symm) hul
          | node _ _ _ _ =>
            rw [UnorderedBTree.height_node]
            omega
        refine ⟨.node rest v, ?_, ?_, k + 1, ?_,
          (TreeInterchangeSteps.cong_left v hsteps).trans (.single hstep1)⟩
        · rw [UnorderedBTree.leaves_node, Finset.mem_union]
          rintro (h1 | h2)
          · exact hxrest h1
          · exact Finset.disjoint_left.mp hduv hxu h2
        · rw [UnorderedBTree.leaves_node, UnorderedBTree.leaves_node]
          exact Finset.union_subset_union_left hsub
        · rw [UnorderedBTree.height_node]
          omega
    rcases Finset.mem_union.mp hx with hxl | hxr
    · exact hside l r hlu hdisj hxl ihl
    · rw [UnorderedBTree.node_comm l r]
      exact hside r l hru hdisj.symm hxr ihr

/-- Swapping any two leaf labels `x` and `y` in a unique-leaf unordered binary tree `t` takes at
most `4 * t.height` interchange operations. -/
private theorem swap_leaves_steps {α : Type*} [DecidableEq α] (t : UnorderedBTree α)
    (hu : t.IsUniqueLeaf) {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) :
    ∃ k ≤ 4 * t.height, TreeInterchangeSteps k t (t.map (Equiv.swap x y)) := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    simp only [UnorderedBTree.leaves_leaf, Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨0, Nat.zero_le _, by simp [TreeInterchangeSteps.zero]⟩
  | node l r ihl ihr =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, Nat.zero_le _, by simp [TreeInterchangeSteps.zero]⟩
    obtain ⟨hlu, hru, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    rw [UnorderedBTree.leaves_node] at hx hy
    have hswap_disj :
        ∀ (u : UnorderedBTree α), x ∉ u.leaves → y ∉ u.leaves → u.map (Equiv.swap x y) = u := by
      intro u hxu hyu
      trans u.map id
      · refine UnorderedBTree.map_congr fun a ha ↦ ?_
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxu (h ▸ ha)) (fun h ↦ hyu (h ▸ ha))
      · exact u.map_id
    rcases Finset.mem_union.mp hx with hxl | hxr <;> rcases Finset.mem_union.mp hy with hyl | hyr
    · obtain ⟨k, hk, hsteps⟩ := ihl hlu hxl hyl
      have hrmap : r.map (Equiv.swap x y) = r :=
        hswap_disj r (Finset.disjoint_left.mp hdisj hxl) (Finset.disjoint_left.mp hdisj hyl)
      refine ⟨k, by rw [UnorderedBTree.height_node]; omega, ?_⟩
      rw [UnorderedBTree.map_node, hrmap]
      exact TreeInterchangeSteps.cong_left r hsteps
    · -- `x ∈ l` and `y ∈ r`.
      have hyl_not : y ∉ l.leaves := Finset.disjoint_right.mp hdisj hyr
      have hxr_not : x ∉ r.leaves := Finset.disjoint_left.mp hdisj hxl
      by_cases hll : l = .leaf x <;> by_cases hrl : r = .leaf y
      · subst hll; subst hrl
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, UnorderedBTree.map_leaf,
          Equiv.swap_apply_left, Equiv.swap_apply_right, UnorderedBTree.node_comm]
        exact .zero _
      · subst hll
        obtain ⟨R₀, hyR₀, hR₀sub, k₂, hk₂, hsteps₂⟩ := exists_bubble_leaf r hru hyr hrl
        have hR₀map : R₀.map (Equiv.swap x y) = R₀ :=
          hswap_disj R₀ (fun h ↦ hxr_not (hR₀sub h)) hyR₀
        have hsteps₂' : TreeInterchangeSteps k₂ (r.map (Equiv.swap x y)) (.node (.leaf x) R₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right,
            hR₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₂
        have hmid : InterchangeStep (.node (.leaf x) (.node (.leaf y) R₀))
            (.node (.leaf y) (.node (.leaf x) R₀)) := by
          rw [UnorderedBTree.node_comm (.leaf x) (.node (.leaf y) R₀),
            UnorderedBTree.node_comm (.leaf y) R₀,
            UnorderedBTree.node_comm (.leaf y) (.node (.leaf x) R₀),
            UnorderedBTree.node_comm (.leaf x) R₀]
          exact .root R₀ (.leaf y) (.leaf x)
        refine ⟨k₂ + 1 + k₂, by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left]
        exact ((TreeInterchangeSteps.cong_right (.leaf x) hsteps₂).trans
          (.single hmid)).trans (TreeInterchangeSteps.cong_right (.leaf y) hsteps₂'.symm)
      · subst hrl
        obtain ⟨L₀, hxL₀, hL₀sub, k₁, hk₁, hsteps₁⟩ := exists_bubble_leaf l hlu hxl hll
        have hL₀map : L₀.map (Equiv.swap x y) = L₀ :=
          hswap_disj L₀ hxL₀ (fun h ↦ hyl_not (hL₀sub h))
        have hsteps₁' : TreeInterchangeSteps k₁ (l.map (Equiv.swap x y)) (.node (.leaf y) L₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left,
            hL₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₁
        have hmid : InterchangeStep (.node (.node (.leaf x) L₀) (.leaf y))
            (.node (.node (.leaf y) L₀) (.leaf x)) := by
          rw [UnorderedBTree.node_comm (.leaf x) L₀, UnorderedBTree.node_comm (.leaf y) L₀]
          exact .root L₀ (.leaf x) (.leaf y)
        refine ⟨k₁ + 1 + k₁, by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right]
        exact ((TreeInterchangeSteps.cong_left (.leaf y) hsteps₁).trans
          (.single hmid)).trans (TreeInterchangeSteps.cong_left (.leaf x) hsteps₁'.symm)
      · obtain ⟨L₀, hxL₀, hL₀sub, k₁, hk₁, hsteps₁⟩ := exists_bubble_leaf l hlu hxl hll
        obtain ⟨R₀, hyR₀, hR₀sub, k₂, hk₂, hsteps₂⟩ := exists_bubble_leaf r hru hyr hrl
        have hL₀map : L₀.map (Equiv.swap x y) = L₀ :=
          hswap_disj L₀ hxL₀ (fun h ↦ hyl_not (hL₀sub h))
        have hR₀map : R₀.map (Equiv.swap x y) = R₀ :=
          hswap_disj R₀ (fun h ↦ hxr_not (hR₀sub h)) hyR₀
        have hsteps₁' : TreeInterchangeSteps k₁ (l.map (Equiv.swap x y)) (.node (.leaf y) L₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left,
            hL₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₁
        have hsteps₂' : TreeInterchangeSteps k₂ (r.map (Equiv.swap x y)) (.node (.leaf x) R₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right,
            hR₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₂
        have hfront := (TreeInterchangeSteps.cong_left r hsteps₁).trans
          (TreeInterchangeSteps.cong_right (.node (.leaf x) L₀) hsteps₂)
        have hback := (TreeInterchangeSteps.cong_left (.node (.leaf x) R₀) hsteps₁'.symm).trans
          (TreeInterchangeSteps.cong_right (l.map (Equiv.swap x y)) hsteps₂'.symm)
        refine ⟨(k₁ + k₂) + 3 + (k₁ + k₂), by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node]
        exact (hfront.trans (three_step_swap (.leaf x) (.leaf y) L₀ R₀)).trans hback
    · -- `x ∈ r` and `y ∈ l`: swap the roles of `l` and `r` and `x` and `y`.
      have hxl_not : x ∉ l.leaves := Finset.disjoint_right.mp hdisj hxr
      have hyr_not : y ∉ r.leaves := Finset.disjoint_left.mp hdisj hyl
      by_cases hll : l = .leaf y <;> by_cases hrl : r = .leaf x
      · subst hll; subst hrl
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, UnorderedBTree.map_leaf,
          Equiv.swap_apply_left, Equiv.swap_apply_right, UnorderedBTree.node_comm]
        exact .zero _
      · subst hll
        obtain ⟨R₀, hxR₀, hR₀sub, k₂, hk₂, hsteps₂⟩ := exists_bubble_leaf r hru hxr hrl
        have hR₀map : R₀.map (Equiv.swap x y) = R₀ :=
          hswap_disj R₀ hxR₀ (fun h ↦ hyr_not (hR₀sub h))
        have hsteps₂' : TreeInterchangeSteps k₂ (r.map (Equiv.swap x y)) (.node (.leaf y) R₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left,
            hR₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₂
        have hmid : InterchangeStep (.node (.leaf y) (.node (.leaf x) R₀))
            (.node (.leaf x) (.node (.leaf y) R₀)) := by
          rw [UnorderedBTree.node_comm (.leaf y) (.node (.leaf x) R₀),
            UnorderedBTree.node_comm (.leaf x) R₀,
            UnorderedBTree.node_comm (.leaf x) (.node (.leaf y) R₀),
            UnorderedBTree.node_comm (.leaf y) R₀]
          exact .root R₀ (.leaf x) (.leaf y)
        refine ⟨k₂ + 1 + k₂, by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right]
        exact ((TreeInterchangeSteps.cong_right (.leaf y) hsteps₂).trans
          (.single hmid)).trans (TreeInterchangeSteps.cong_right (.leaf x) hsteps₂'.symm)
      · subst hrl
        obtain ⟨L₀, hyL₀, hL₀sub, k₁, hk₁, hsteps₁⟩ := exists_bubble_leaf l hlu hyl hll
        have hL₀map : L₀.map (Equiv.swap x y) = L₀ :=
          hswap_disj L₀ (fun h ↦ hxl_not (hL₀sub h)) hyL₀
        have hsteps₁' : TreeInterchangeSteps k₁ (l.map (Equiv.swap x y)) (.node (.leaf x) L₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right,
            hL₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₁
        have hmid : InterchangeStep (.node (.node (.leaf y) L₀) (.leaf x))
            (.node (.node (.leaf x) L₀) (.leaf y)) := by
          rw [UnorderedBTree.node_comm (.leaf y) L₀, UnorderedBTree.node_comm (.leaf x) L₀]
          exact .root L₀ (.leaf y) (.leaf x)
        refine ⟨k₁ + 1 + k₁, by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left]
        exact ((TreeInterchangeSteps.cong_left (.leaf x) hsteps₁).trans
          (.single hmid)).trans (TreeInterchangeSteps.cong_left (.leaf y) hsteps₁'.symm)
      · obtain ⟨L₀, hyL₀, hL₀sub, k₁, hk₁, hsteps₁⟩ := exists_bubble_leaf l hlu hyl hll
        obtain ⟨R₀, hxR₀, hR₀sub, k₂, hk₂, hsteps₂⟩ := exists_bubble_leaf r hru hxr hrl
        have hL₀map : L₀.map (Equiv.swap x y) = L₀ :=
          hswap_disj L₀ (fun h ↦ hxl_not (hL₀sub h)) hyL₀
        have hR₀map : R₀.map (Equiv.swap x y) = R₀ :=
          hswap_disj R₀ hxR₀ (fun h ↦ hyr_not (hR₀sub h))
        have hsteps₁' : TreeInterchangeSteps k₁ (l.map (Equiv.swap x y)) (.node (.leaf x) L₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_right,
            hL₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₁
        have hsteps₂' : TreeInterchangeSteps k₂ (r.map (Equiv.swap x y)) (.node (.leaf y) R₀) := by
          simpa only [UnorderedBTree.map_node, UnorderedBTree.map_leaf, Equiv.swap_apply_left,
            hR₀map] using UnorderedBTree.map_interchangeSteps (Equiv.swap x y) hsteps₂
        have hfront := (TreeInterchangeSteps.cong_left r hsteps₁).trans
          (TreeInterchangeSteps.cong_right (.node (.leaf y) L₀) hsteps₂)
        have hback := (TreeInterchangeSteps.cong_left (.node (.leaf y) R₀) hsteps₁'.symm).trans
          (TreeInterchangeSteps.cong_right (l.map (Equiv.swap x y)) hsteps₂'.symm)
        refine ⟨(k₁ + k₂) + 3 + (k₁ + k₂), by rw [UnorderedBTree.height_node]; omega, ?_⟩
        rw [UnorderedBTree.map_node]
        exact (hfront.trans (three_step_swap (.leaf y) (.leaf x) L₀ R₀)).trans hback
    · obtain ⟨k, hk, hsteps⟩ := ihr hru hxr hyr
      have hlmap : l.map (Equiv.swap x y) = l :=
        hswap_disj l (Finset.disjoint_right.mp hdisj hxr) (Finset.disjoint_right.mp hdisj hyr)
      refine ⟨k, by rw [UnorderedBTree.height_node]; omega, ?_⟩
      rw [UnorderedBTree.map_node, hlmap]
      exact TreeInterchangeSteps.cong_right l hsteps

/-- Applying any permutation `σ : Equiv.Perm (Fin n)` to the leaves of a full HC tree `t`
takes at most `4 * (n - 1) * t.height` interchange operations. -/
private theorem perm_leaves_steps {n : ℕ} (t : UnorderedBTree (Fin n)) (hu : t.IsUniqueLeaf)
    (huniv : t.leaves = Finset.univ) (σ : Equiv.Perm (Fin n)) :
    ∃ k ≤ 4 * (n - 1) * t.height, TreeInterchangeSteps k t (t.map σ) := by
  have hgen :
      ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun i ↦ τ i ≠ i)).card = m →
        ∃ k ≤ 4 * (m - 1) * t.height, TreeInterchangeSteps k t (t.map τ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro τ hm
      by_cases hm0 : m = 0
      · have hτ : τ = 1 := by
          refine Equiv.ext fun i ↦ ?_
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun j ↦ τ j ≠ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          have hpos : 0 < (Finset.univ.filter (fun j ↦ τ j ≠ j)).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        subst hτ
        refine ⟨0, Nat.zero_le _, ?_⟩
        simpa only [Equiv.Perm.coe_one, UnorderedBTree.map_id] using TreeInterchangeSteps.zero t
      · have hpos : 0 < (Finset.univ.filter (fun i ↦ τ i ≠ i)).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        have ha_ne : τ a ≠ a := (Finset.mem_filter.mp ha).2
        have hba_ne : τ (τ a) ≠ τ a := fun h ↦ ha_ne (τ.injective h)
        have h_ge2 : 2 ≤ m := by
          rw [← hm]
          have hpair : ({a, τ a} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i ↦ τ i ≠ i) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_ne⟩
          have hcard2 : ({a, τ a} : Finset (Fin n)).card = 2 :=
            Finset.card_pair ha_ne.symm
          exact hcard2 ▸ Finset.card_le_card hpair
        let τ' : Equiv.Perm (Fin n) := Equiv.swap a (τ a) * τ
        have hsub : Finset.univ.filter (fun i ↦ τ' i ≠ i) ⊂
            Finset.univ.filter (fun i ↦ τ i ≠ i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            have hx' : τ' x ≠ x := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
            intro hfix
            apply hx'
            simp only [τ', Equiv.Perm.mul_apply, hfix]
            have hx_a : x ≠ a := fun h ↦ ha_ne (h ▸ hfix)
            have hx_ta : x ≠ τ a := fun h ↦ hba_ne (h ▸ hfix)
            exact Equiv.swap_apply_of_ne_of_ne hx_a hx_ta
          · intro heq
            have ha_in : a ∈ Finset.univ.filter (fun i ↦ τ' i ≠ i) := by
              rw [heq]; exact ha
            have ha_fix : τ' a = a := by
              simp [τ', Equiv.Perm.mul_apply]
            exact (Finset.mem_filter.mp ha_in).2 ha_fix
        have hm' : (Finset.univ.filter (fun i ↦ τ' i ≠ i)).card < m :=
          hm ▸ Finset.card_lt_card hsub
        obtain ⟨k₁, hk₁, hsteps₁⟩ := ih _ hm' τ' rfl
        have hu' : (t.map τ').IsUniqueLeaf := t.map_isUniqueLeaf τ'.injective hu
        have huniv' : (t.map τ').leaves = Finset.univ := by
          rw [UnorderedBTree.map_leaves, huniv]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨τ'.symm x, τ'.apply_symm_apply x⟩
        obtain ⟨k₂, hk₂, hsteps₂⟩ := swap_leaves_steps (t.map τ') hu'
          (by rw [huniv']; exact Finset.mem_univ a) (by rw [huniv']; exact Finset.mem_univ (τ a))
        have hht' : (t.map τ').height = t.height := t.map_height τ'
        have hcomp : (t.map τ').map (Equiv.swap a (τ a)) = t.map τ := by
          rw [← UnorderedBTree.map_comp]
          congr 1
          ext x
          simp [τ']
        rw [hcomp] at hsteps₂
        rw [hht'] at hk₂
        have hm'_le : (Finset.univ.filter (fun i ↦ τ' i ≠ i)).card ≤ m - 1 := by omega
        have hbound : k₁ + k₂ ≤ 4 * (m - 1) * t.height := by
          have h1 : (Finset.univ.filter (fun i ↦ τ' i ≠ i)).card - 1 + 1 ≤ m - 1 := by omega
          calc k₁ + k₂
              ≤ 4 * ((Finset.univ.filter (fun i ↦ τ' i ≠ i)).card - 1) * t.height +
                  4 * t.height := Nat.add_le_add hk₁ hk₂
            _ = 4 * ((Finset.univ.filter (fun i ↦ τ' i ≠ i)).card - 1 + 1) * t.height := by ring
            _ ≤ 4 * (m - 1) * t.height := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
        exact ⟨k₁ + k₂, hbound, hsteps₁.trans hsteps₂⟩
  obtain ⟨k, hk, hsteps⟩ := hgen _ σ rfl
  have hcard_le : (Finset.univ.filter (fun i ↦ σ i ≠ i)).card ≤ n := by
    calc (Finset.univ.filter (fun i ↦ σ i ≠ i)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  refine ⟨k, le_trans hk ?_, hsteps⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right hcard_le 1))

/-- Given two `Nodup` lists covering `Fin n`, construct a permutation `σ : Equiv.Perm (Fin n)`
such that `l₁.map σ = l₂`. -/
private theorem exists_perm_map_eq {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hl₁ : l₁.length = n) (hl₂ : l₂.length = n)
    (hnodup₁ : l₁.Nodup) (hnodup₂ : l₂.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), l₁.map σ = l₂ := by
  have hbij₁ : Function.Bijective (fun i : Fin n ↦ l₁[i.1]'(by omega)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup₁).mp hij)
  have hbij₂ : Function.Bijective (fun i : Fin n ↦ l₂[i.1]'(by omega)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup₂).mp hij)
  let e₁ : Fin n ≃ Fin n := Equiv.ofBijective _ hbij₁
  let e₂ : Fin n ≃ Fin n := Equiv.ofBijective _ hbij₂
  let σ : Equiv.Perm (Fin n) := e₁.symm.trans e₂
  refine ⟨σ, List.ext_getElem (by simp [hl₁, hl₂]) fun i hi₁ hi₂ ↦ ?_⟩
  simp only [List.getElem_map]
  have hi : i < n := by omega
  have hi₁' : i < l₁.length := by omega
  have h1 : e₁ ⟨i, hi⟩ = l₁[i]'hi₁' := rfl
  have h2 : e₂ ⟨i, hi⟩ = l₂[i]'hi₂ := rfl
  calc σ (l₁[i]'hi₁') = e₂ (e₁.symm (e₁ ⟨i, hi⟩)) := by rw [← h1]; rfl
    _ = e₂ ⟨i, hi⟩ := by rw [Equiv.symm_apply_apply]
    _ = l₂[i]'hi₂ := h2

/-- Any two HC trees of order `n` are connected by at most
`4 * (n - 1) * Nat.clog 2 n + 4 * (n - 2)` interchange operations. -/
theorem interchangeSteps_bound {n : ℕ} (T₁ T₂ : HCTree n) :
    ∃ k ≤ 4 * (n - 1) * Nat.clog 2 n + 4 * (n - 2), InterchangeSteps k T₁ T₂ := by
  obtain ⟨o₁, ho₁⟩ := T₁.toUnorderedBTree.exists_ordered_rep
  obtain ⟨o₂, ho₂⟩ := T₂.toUnorderedBTree.exists_ordered_rep
  have hlen₁ : o₁.leafList.length = n := by
    rw [o₁.leafList_length, ← UnorderedBTree.leafCount_toUnordered, ho₁, T₁.leafCount_eq]
  have hlen₂ : o₂.leafList.length = n := by
    rw [o₂.leafList_length, ← UnorderedBTree.leafCount_toUnordered, ho₂, T₂.leafCount_eq]
  have hnodup_of_card : ∀ l : List (Fin n), l.toFinset.card = l.length → l.Nodup := by
    intro l hc
    have hdedup_len : l.dedup.length = l.length := by
      rw [← List.card_toFinset, hc]
    have hdedup_eq : l.dedup = l :=
      List.Sublist.eq_of_length (List.dedup_sublist l) hdedup_len
    rw [← hdedup_eq]
    exact List.nodup_dedup l
  have hnodup₁ : o₁.leafList.Nodup := by
    refine hnodup_of_card _ ?_
    have hset : o₁.leafList.toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset, o₁.mem_leafList_iff, ← UnorderedBTree.leaves_toUnordered,
        ho₁, T₁.leaves_eq_univ]
    rw [hset, Finset.card_univ, Fintype.card_fin, hlen₁]
  have hnodup₂ : o₂.leafList.Nodup := by
    refine hnodup_of_card _ ?_
    have hset : o₂.leafList.toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset, o₂.mem_leafList_iff, ← UnorderedBTree.leaves_toUnordered,
        ho₂, T₂.leaves_eq_univ]
    rw [hset, Finset.card_univ, Fintype.card_fin, hlen₂]
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq hlen₁ hlen₂ hnodup₁ hnodup₂
  let H₁ := balancedTree o₁.leafList o₁.leafList_ne_nil
  let H₂ := balancedTree o₂.leafList o₂.leafList_ne_nil
  have hH₁_list : H₁.leafList = o₁.leafList := balancedTree_leafList _ _
  have hH₂_list : H₂.leafList = o₂.leafList := balancedTree_leafList _ _
  have hH₁_map : H₁.map σ = H₂ := by
    dsimp only [H₁, H₂]
    rw [balancedTree_map σ o₁.leafList o₁.leafList_ne_nil]
    congr 1
  obtain ⟨k₁, hk₁, hsteps₁⟩ := same_leafList_steps (t₁ := o₁) (t₂ := H₁) hH₁_list.symm
  obtain ⟨k₃, hk₃, hsteps₃⟩ := same_leafList_steps (t₁ := H₂) (t₂ := o₂) hH₂_list
  have hH₁_leaves : H₁.toUnordered.leaves = Finset.univ := by
    rw [← hsteps₁.leaves_eq, ho₁, T₁.leaves_eq_univ]
  have hH₁_count : H₁.toUnordered.leafCount = n := by
    rw [← hsteps₁.leafCount_eq, ho₁, T₁.leafCount_eq]
  have hH₁_uniq : H₁.toUnordered.IsUniqueLeaf := by
    refine UnorderedBTree.isUniqueLeaf_of_card_leaves ?_
    rw [hH₁_leaves, hH₁_count, Finset.card_univ, Fintype.card_fin]
  obtain ⟨k₂, hk₂, hsteps₂⟩ := perm_leaves_steps H₁.toUnordered hH₁_uniq hH₁_leaves σ
  have hH₁_ht : H₁.toUnordered.height ≤ Nat.clog 2 n := by
    rw [UnorderedBTree.height_toUnordered]
    have hle := balancedTree_height_le o₁.leafList o₁.leafList_ne_nil
    rw [hlen₁] at hle
    exact hle
  have hH₁_map_u : H₁.toUnordered.map σ = H₂.toUnordered := by
    rw [UnorderedBTree.map_toUnordered, hH₁_map]
  rw [hH₁_map_u] at hsteps₂
  have htotal : TreeInterchangeSteps (k₁ + k₂ + k₃) T₁.toUnorderedBTree T₂.toUnorderedBTree := by
    rw [← ho₁, ← ho₂]
    exact (hsteps₁.trans hsteps₂).trans hsteps₃
  have ho₁_cnt : o₁.leafCount = n := by rw [← o₁.leafList_length, hlen₁]
  have hH₂_cnt : H₂.leafCount = n := by rw [← H₂.leafList_length, hH₂_list, hlen₂]
  rw [ho₁_cnt] at hk₁
  rw [hH₂_cnt] at hk₃
  refine ⟨k₁ + k₂ + k₃, ?_, interchangeSteps_iff_treeInterchangeSteps.mpr htotal⟩
  have hk₂' : k₂ ≤ 4 * (n - 1) * Nat.clog 2 n :=
    le_trans hk₂ (Nat.mul_le_mul_left _ hH₁_ht)
  omega

/-- Reachability (`main.tex:609`): any HC tree `T₁` of order `n` can be transformed into any other
HC tree `T₂` of order `n` using finitely many interchange operations. -/
theorem interchange_reachable {n : ℕ} (T₁ T₂ : HCTree n) :
    ∃ k : ℕ, InterchangeSteps k T₁ T₂ :=
  let ⟨k, _, h⟩ := interchangeSteps_bound T₁ T₂
  ⟨k, h⟩

/-! ### Interchange distance metric (Definition 3 & Lemma 7) -/

/-- Definition 3 (`def:idist`, `main.tex:604-607`):
`interchangeDist T₁ T₂` (`idist(T₁, T₂)`) is the minimum number of interchange operations needed
to convert `T₁` to `T₂`. -/
noncomputable def interchangeDist {n : ℕ} (T₁ T₂ : HCTree n) : ℕ := by
  classical
  exact Nat.find (interchange_reachable T₁ T₂)

theorem interchangeDist_spec {n : ℕ} (T₁ T₂ : HCTree n) :
    InterchangeSteps (interchangeDist T₁ T₂) T₁ T₂ := by
  classical
  exact Nat.find_spec (interchange_reachable T₁ T₂)

theorem interchangeDist_le_of_steps {n : ℕ} {k : ℕ} {T₁ T₂ : HCTree n}
    (h : InterchangeSteps k T₁ T₂) : interchangeDist T₁ T₂ ≤ k := by
  classical
  exact Nat.find_min' (interchange_reachable T₁ T₂) h

@[simp]
theorem interchangeDist_self {n : ℕ} (T : HCTree n) : interchangeDist T T = 0 :=
  Nat.eq_zero_of_le_zero (interchangeDist_le_of_steps (.zero T))

theorem interchangeDist_eq_zero_iff {n : ℕ} {T₁ T₂ : HCTree n} :
    interchangeDist T₁ T₂ = 0 ↔ T₁ = T₂ := by
  constructor
  · intro h
    have hs := interchangeDist_spec T₁ T₂
    rw [h] at hs
    exact HCTree.ext (TreeInterchangeSteps.eq_of_zero
      (interchangeSteps_iff_treeInterchangeSteps.mp hs))
  · rintro rfl
    exact interchangeDist_self T₁

theorem interchangeDist_symm {n : ℕ} (T₁ T₂ : HCTree n) :
    interchangeDist T₁ T₂ = interchangeDist T₂ T₁ :=
  le_antisymm
    (interchangeDist_le_of_steps (interchangeDist_spec T₂ T₁).symm)
    (interchangeDist_le_of_steps (interchangeDist_spec T₁ T₂).symm)

theorem interchangeDist_triangle {n : ℕ} (T₁ T₂ T₃ : HCTree n) :
    interchangeDist T₁ T₃ ≤ interchangeDist T₁ T₂ + interchangeDist T₂ T₃ :=
  interchangeDist_le_of_steps
    ((interchangeDist_spec T₁ T₂).trans (interchangeDist_spec T₂ T₃))

/-- `HCTree n` equipped with the interchange distance forms a metric space (`main.tex:599-609`). -/
noncomputable instance instMetricSpaceHCTree (n : ℕ) : MetricSpace (HCTree n) where
  dist T₁ T₂ := (interchangeDist T₁ T₂ : ℝ)
  dist_self T := by simp
  dist_comm T₁ T₂ := by simp [interchangeDist_symm]
  dist_triangle T₁ T₂ T₃ := by exact_mod_cast interchangeDist_triangle T₁ T₂ T₃
  eq_of_dist_eq_zero h := interchangeDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

/-- Explicit upper bound for Lemma 7 (`lem:interchange`, `main.tex:611-614`):
for all HC trees `T₁, T₂` of order `n`,
`idist(T₁, T₂) ≤ 4 * (n - 1) * Nat.clog 2 n + 4 * (n - 2)`. -/
theorem interchangeDist_le {n : ℕ} (T₁ T₂ : HCTree n) :
    interchangeDist T₁ T₂ ≤ 4 * (n - 1) * Nat.clog 2 n + 4 * (n - 2) := by
  obtain ⟨k, hk, hsteps⟩ := interchangeSteps_bound T₁ T₂
  exact le_trans (interchangeDist_le_of_steps hsteps) hk

/-- Lemma 7 (`lem:interchange`, `main.tex:611-614`):
For any two HC trees `T₁` and `T₂` of order `n`, `idist(T₁, T₂) = O(n log n)`. -/
theorem interchangeDist_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))
      (fun p : Σ n : ℕ, HCTree n × HCTree n ↦ p.1)
      (fun p ↦ interchangeDist p.2.1 p.2.2) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ 4 * n * Nat.clog 2 n + 4 * n) ?_ ?_ ?_
  · intro m n hmn
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hmn) (Nat.clog_mono_right 2 hmn))
      (Nat.mul_le_mul_left 4 hmn)
  · refine Asymptotics.IsBigO.of_bound (12 / Real.log 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
      have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
      have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_lt_of_lt_clog (Nat.sub_lt hclog_pos Nat.zero_lt_one)
      have hpow_lt_r : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow_lt
      have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
        Real.log_lt_log (by positivity) hpow_lt_r
      rw [Real.log_pow] at hlog_lt
      have hsub_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub hclog_pos
      rw [hsub_cast] at hlog_lt
      have hdiv : (Nat.clog 2 n : ℝ) - 1 < Real.log (n : ℝ) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr hlog_lt
      linarith
    have hone_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlogn_ge
    have hclog_bound : (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hterm1 : 4 * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
        8 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hclog_bound (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      calc 4 * (n : ℝ) * (Nat.clog 2 n : ℝ)
          ≤ 4 * (n : ℝ) * (2 * (Real.log (n : ℝ) / Real.log 2)) := hmul
        _ = 8 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have hterm2 : 4 * (n : ℝ) ≤ 4 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hone_le (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      calc 4 * (n : ℝ) = 4 * (n : ℝ) * 1 := by ring
        _ ≤ 4 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := hmul
        _ = 4 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have hsum12 :
        8 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) +
          4 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) =
        12 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    linarith
  · intro ⟨n, T₁, T₂⟩
    dsimp only
    have hle := interchangeDist_le T₁ T₂
    have h1 : 4 * (n - 1) * Nat.clog 2 n ≤ 4 * n * Nat.clog 2 n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le n 1))
    have h2 : 4 * (n - 2) ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sub_le n 2)
    omega

/-! ### Dasgupta's complete unweighted graph optimality corollary (`main.tex:616`) -/

/-- On a complete graph with constant pairwise similarity `w(i, j) = c` for `i ≠ j` (in particular
the complete unweighted graph `c = 1`), every HC tree is locally optimal (`main.tex:616`). -/
theorem const_weight_isLocallyOptimal {n : ℕ} {w : Fin n → Fin n → ℝ} (c : ℝ)
    (hw : ∀ i j, i ≠ j → w i j = c) (T : HCTree n) :
    IsLocallyOptimal w T := by
  have hsymm : ∀ i j, w i j = w j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · rw [hw i j h, hw j i (Ne.symm h)]
  rw [isLocallyOptimal_iff hsymm T]
  refine LocalEdgeCondition.intro fun A B C hsub ↦ ?_
  have hu : (UnorderedBTree.node (.node A B) C).IsUniqueLeaf := hsub.isUniqueLeaf T.isUniqueLeaf
  obtain ⟨hABu, hCu, hAB_C⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
  obtain ⟨hAu, hBu, hA_B⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hABu
  have hA_C : Disjoint A.leaves C.leaves :=
    hAB_C.mono_left (by rw [UnorderedBTree.leaves_node]; exact Finset.subset_union_left)
  have hB_C : Disjoint B.leaves C.leaves :=
    hAB_C.mono_left (by rw [UnorderedBTree.leaves_node]; exact Finset.subset_union_right)
  have hcut : ∀ (X Y : UnorderedBTree (Fin n)), X.IsUniqueLeaf → Y.IsUniqueLeaf →
      Disjoint X.leaves Y.leaves →
      cutWeight w X.leaves Y.leaves = (X.leafCount : ℝ) * (Y.leafCount : ℝ) * c := by
    intro X Y hXu hYu hXY
    rw [cutWeight_eq_sum]
    trans ∑ _ ∈ X.leaves, ∑ _ ∈ Y.leaves, c
    · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      exact hw i j (fun h ↦ Finset.disjoint_left.mp hXY hi (h ▸ hj))
    · simp only [Finset.sum_const, nsmul_eq_mul, hXu.card_leaves, hYu.card_leaves]
      ring
  rw [hcut A B hAu hBu hA_B, hcut B C hBu hCu hB_C, hcut A C hAu hCu hA_C]
  exact ⟨by linarith, by linarith⟩

/-- Dasgupta's complete unweighted graph optimality theorem via Observation 3 and Lemma 7
(`main.tex:616`): when `w(i, j) = c` for all `i ≠ j` (e.g. `c = 1`), all HC trees of order `n`
have equal revenue and cost, so every HC tree is globally optimal. -/
theorem const_weight_all_optimal {n : ℕ} {w : Fin n → Fin n → ℝ} (c : ℝ)
    (hw : ∀ i j, i ≠ j → w i j = c) (T₁ T₂ : HCTree n) :
    mwRevenue w T₁ = mwRevenue w T₂ ∧ dasguptaCost w T₁ = dasguptaCost w T₂ := by
  have hle : ∀ S₁ S₂ : HCTree n, mwRevenue w S₁ ≤ mwRevenue w S₂ := by
    intro S₁ S₂
    obtain ⟨k, hsteps⟩ := interchange_reachable S₂ S₁
    induction hsteps with
    | zero S => exact le_rfl
    | @step _ A B C hstep _ ih =>
      have hopt := (const_weight_isLocallyOptimal c hw A).le_of_interchange hstep
      exact le_trans ih hopt
  have hrev : mwRevenue w T₁ = mwRevenue w T₂ := le_antisymm (hle T₁ T₂) (hle T₂ T₁)
  have h1 := dasguptaCost_add_mwRevenue w T₁
  have h2 := dasguptaCost_add_mwRevenue w T₂
  exact ⟨hrev, by linarith⟩

end Papers.arxiv_2405_15983
