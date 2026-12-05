module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.IntervalMatching
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_00429.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Added-Path Multigraph Reduction for Weighted $(l, b)$-Matchings

This module constructs the added-path auxiliary multigraph $G^* = \mathrm{addedPathGraph}(G', l, b)$
with capacities $b^*$ (`addedPathCap`) and edge weights $w^*$ (`addedPathWeight`), and proves the
bidirectional optimality equivalence between minimum-weight $(l, b)$-matchings of $(G', w')$ and
maximum-weight $(b^*, b^*)$-matchings of $(G^*, w^*)$ from Subsection 6.1 of Paluch and
Wasylkiewicz (`arXiv:2405.00429v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_00429.edgeIncCard_biUnion_of_disjoint`,
  `Papers.arxiv_2405_00429.edgeIncCard_eq_sum_ite`.
- `Papers.arxiv_2405_00429.isMinWeightIntervalMatching_iff_maxWeight_neg`.
- `Papers.arxiv_2405_00429.AddedPathVert`, `Papers.arxiv_2405_00429.AddedPathVert.equivSum`,
  `Papers.arxiv_2405_00429.AddedPathEdge`, `Papers.arxiv_2405_00429.AddedPathEdge.equivSum`,
  `Papers.arxiv_2405_00429.addedPathGraph`, `Papers.arxiv_2405_00429.apVertMk`,
  `Papers.arxiv_2405_00429.apEdgeMk`.
- `Papers.arxiv_2405_00429.addedPathCap`, `Papers.arxiv_2405_00429.maxAbsEdgeWeight`,
  `Papers.arxiv_2405_00429.addedPathWeight`.
- `Papers.arxiv_2405_00429.addedPathLift`, `Papers.arxiv_2405_00429.addedPathProj`,
  `Papers.arxiv_2405_00429.addedPathLift_isIntervalMatching`,
  `Papers.arxiv_2405_00429.addedPathLift_edgeWeightSum`,
  `Papers.arxiv_2405_00429.addedPathProj_isIntervalMatching`,
  `Papers.arxiv_2405_00429.addedPath_edgeWeightSum_eq_proj`,
  `Papers.arxiv_2405_00429.addedPath_exists_isIntervalMatching_iff`,
  `Papers.arxiv_2405_00429.addedPath_maxWeight_iff_minWeight_proj`.

## Source correspondence

`preliminaries.tex` (`lines 24-28`) and
`running.tex` (`line 20`, Subsection 6.1) (`arXiv:2405.00429v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph Graph Finset
open scoped Graph

/-- Incident-edge count of a pairwise disjoint `Finset.biUnion` at `z` is the sum of the
incident-edge counts of its parts. -/
theorem edgeIncCard_biUnion_of_disjoint {γ δ ι : Type*} {K : Graph γ δ}
    [DecidableEq E(K)] {S : Finset ι} {f : ι → Finset E(K)}
    (hd : (S : Set ι).PairwiseDisjoint f) (z : V(K)) :
    K.edgeIncCard (S.biUnion f) z = ∑ i ∈ S, K.edgeIncCard (f i) z := by
  classical
  simp only [Graph.edgeIncCard_def, Finset.filter_biUnion]
  exact Finset.card_biUnion fun _ hi _ hj hne ↦
    (hd hi hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Expresses `K.edgeIncCard M z` as a sum of indicators over an indexed `Finset` `s` mapped
injectively onto the edges of `K` incident to `z`. -/
theorem edgeIncCard_eq_sum_ite {γ δ ι : Type*} {K : Graph γ δ} (M : Finset E(K))
    (z : V(K)) [DecidablePred (· ∈ M)] (g : ι ↪ E(K)) (s : Finset ι)
    (hiff : ∀ f : E(K), K.Inc f.1 z.1 ↔ ∃ a ∈ s, g a = f) :
    K.edgeIncCard M z = ∑ a ∈ s, if g a ∈ M then 1 else 0 := by
  classical
  have hfeq : (M.filter fun f ↦ K.Inc f.1 z.1) = (s.filter fun a ↦ g a ∈ M).map g := by
    ext f; simp only [Finset.mem_filter, Finset.mem_map]
    refine ⟨fun ⟨hm, hi⟩ ↦ ?_, fun ⟨a, ⟨ha, hm⟩, hgf⟩ ↦ ⟨hgf ▸ hm, (hiff f).mpr ⟨a, ha, hgf⟩⟩⟩
    obtain ⟨a, ha, rfl⟩ := (hiff f).mp hi; exact ⟨a, ⟨ha, hm⟩, rfl⟩
  rw [Graph.edgeIncCard_def, hfeq, Finset.card_map, Finset.card_filter]

/-! ### Added-Path Multigraph $G^*$ and $(l, b)$-to-$(b^*, b^*)$ Reduction -/

section AddedPathGraph

variable {α β : Type*}

/-- Negating edge weights reduces minimum-weight `(l, b)`-matching to maximum-weight
`(l, b)`-matching. -/
theorem isMinWeightIntervalMatching_iff_maxWeight_neg (G' : Graph α β) (l b : V(G') → ℕ)
    (w' : E(G') → ℝ) (M' : Finset E(G')) :
    IsMinWeightIntervalMatching G' l b w' M' ↔
      G'.IsIntervalMatching l b M' ∧
        ∀ N' : Finset E(G'), G'.IsIntervalMatching l b N' →
          G'.edgeWeightSum (fun e ↦ -w' e) N' ≤ G'.edgeWeightSum (fun e ↦ -w' e) M' := by
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Graph.edgeWeightSum_def, Finset.sum_neg_distrib]
  exact ⟨neg_le_neg, fun h ↦ by linarith⟩

/-- Vertex type of the added-path multigraph `G*`: two copies `copy i v` (`i : Bool`) of each
vertex `v : V(G')` and two central vertices `central i v j` (`i : Bool`) on each of the
`b v - l v` length-three added paths joining `copy false v` and `copy true v`. -/
inductive AddedPathVert (G' : Graph α β) (l b : V(G') → ℕ) : Type _ where
  /-- Copy `i` (`false` or `true`) of an original vertex `v : V(G')`. -/
  | copy (i : Bool) (v : V(G'))
  /-- Central vertex on side `i` of the `j`-th added path of `v : V(G')`. -/
  | central (i : Bool) (v : V(G')) (j : Fin (b v - l v))

/-- Canonical equivalence decomposing `AddedPathVert G' l b` into copy and central vertices. -/
def AddedPathVert.equivSum (G' : Graph α β) (l b : V(G') → ℕ) :
    AddedPathVert G' l b ≃ (Bool × V(G')) ⊕ (Bool × Σ v : V(G'), Fin (b v - l v)) where
  toFun | .copy i v => .inl (i, v) | .central i v j => .inr (i, ⟨v, j⟩)
  invFun | .inl (i, v) => .copy i v | .inr (i, ⟨v, j⟩) => .central i v j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩ <;> rfl

/-- Evaluation of `AddedPathVert.equivSum` on `.copy i v`. -/
@[simp] theorem AddedPathVert.equivSum_copy (G' : Graph α β) (l b : V(G') → ℕ)
    (i : Bool) (v : V(G')) :
    AddedPathVert.equivSum G' l b (.copy i v) = .inl (i, v) := by
  unfold AddedPathVert.equivSum; rfl

/-- Evaluation of `AddedPathVert.equivSum` on `.central i v j`. -/
@[simp] theorem AddedPathVert.equivSum_central (G' : Graph α β) (l b : V(G') → ℕ)
    (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    AddedPathVert.equivSum G' l b (.central i v j) = .inr (i, ⟨v, j⟩) := by
  unfold AddedPathVert.equivSum; rfl

/-- Inverse evaluation of `AddedPathVert.equivSum` on `.inl x`. -/
@[simp] theorem AddedPathVert.equivSum_symm_inl (G' : Graph α β) (l b : V(G') → ℕ)
    (x : Bool × V(G')) :
    (AddedPathVert.equivSum G' l b).symm (.inl x) = .copy x.1 x.2 := by
  unfold AddedPathVert.equivSum; rfl

/-- Inverse evaluation of `AddedPathVert.equivSum` on `.inr x`. -/
@[simp] theorem AddedPathVert.equivSum_symm_inr (G' : Graph α β) (l b : V(G') → ℕ)
    (x : Bool × Σ v : V(G'), Fin (b v - l v)) :
    (AddedPathVert.equivSum G' l b).symm (.inr x) = .central x.1 x.2.1 x.2.2 := by
  unfold AddedPathVert.equivSum; rfl

/-- Decidable equality on `AddedPathVert G' l b`. -/
noncomputable instance instDecidableEqAddedPathVert {G' : Graph α β} {l b : V(G') → ℕ} :
    DecidableEq (AddedPathVert G' l b) := Classical.typeDecidableEq _

/-- Finiteness of `AddedPathVert G' l b` when `V(G')` is finite. -/
noncomputable instance instFintypeAddedPathVert {G' : Graph α β} {l b : V(G') → ℕ}
    [Fintype V(G')] : Fintype (AddedPathVert G' l b) :=
  Fintype.ofEquiv _ (AddedPathVert.equivSum G' l b).symm

/-- Edge type of the added-path multigraph `G*`: two copies `origCopy i e` (`i : Bool`) of each
edge `e : E(G')`, together with two outermost edges `outer i v j` (`i : Bool`) and one middle
edge `middle v j` on each added path `(v, j)`. -/
inductive AddedPathEdge (G' : Graph α β) (l b : V(G') → ℕ) : Type _ where
  /-- Copy `i` (`false` or `true`) of an edge `e : E(G')`. -/
  | origCopy (i : Bool) (e : E(G'))
  /-- Outermost edge on side `i` of the `j`-th added path of `v`, linking `copy i v` and
  `central i v j`. -/
  | outer (i : Bool) (v : V(G')) (j : Fin (b v - l v))
  /-- Middle edge of the `j`-th added path of `v`, linking `central false v j` and
  `central true v j`. -/
  | middle (v : V(G')) (j : Fin (b v - l v))

/-- Canonical equivalence decomposing `AddedPathEdge G' l b` into edge copies, outermost edges,
and middle edges. -/
def AddedPathEdge.equivSum (G' : Graph α β) (l b : V(G') → ℕ) :
    AddedPathEdge G' l b ≃ (Bool × E(G')) ⊕ (Bool × Σ v : V(G'), Fin (b v - l v)) ⊕
      (Σ v : V(G'), Fin (b v - l v)) where
  toFun
    | .origCopy i e => .inl (i, e) | .outer i v j => .inr (.inl (i, ⟨v, j⟩))
    | .middle v j => .inr (.inr ⟨v, j⟩)
  invFun
    | .inl (i, e) => .origCopy i e | .inr (.inl (i, ⟨v, j⟩)) => .outer i v j
    | .inr (.inr ⟨v, j⟩) => .middle v j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨_, _⟩ | (⟨_, ⟨_, _⟩⟩ | ⟨_, _⟩) <;> rfl

/-- Evaluation of `AddedPathEdge.equivSum` on `.origCopy i e`. -/
@[simp] theorem AddedPathEdge.equivSum_origCopy (G' : Graph α β) (l b : V(G') → ℕ)
    (i : Bool) (e : E(G')) :
    AddedPathEdge.equivSum G' l b (.origCopy i e) = .inl (i, e) := by
  unfold AddedPathEdge.equivSum; rfl

/-- Evaluation of `AddedPathEdge.equivSum` on `.outer i v j`. -/
@[simp] theorem AddedPathEdge.equivSum_outer (G' : Graph α β) (l b : V(G') → ℕ)
    (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    AddedPathEdge.equivSum G' l b (.outer i v j) = .inr (.inl (i, ⟨v, j⟩)) := by
  unfold AddedPathEdge.equivSum; rfl

/-- Evaluation of `AddedPathEdge.equivSum` on `.middle v j`. -/
@[simp] theorem AddedPathEdge.equivSum_middle (G' : Graph α β) (l b : V(G') → ℕ)
    (v : V(G')) (j : Fin (b v - l v)) :
    AddedPathEdge.equivSum G' l b (.middle v j) = .inr (.inr ⟨v, j⟩) := by
  unfold AddedPathEdge.equivSum; rfl

/-- Inverse evaluation of `AddedPathEdge.equivSum` on `.inl x`. -/
@[simp] theorem AddedPathEdge.equivSum_symm_inl (G' : Graph α β) (l b : V(G') → ℕ)
    (x : Bool × E(G')) :
    (AddedPathEdge.equivSum G' l b).symm (.inl x) = .origCopy x.1 x.2 := by
  unfold AddedPathEdge.equivSum; rfl

/-- Inverse evaluation of `AddedPathEdge.equivSum` on `.inr (.inl x)`. -/
@[simp] theorem AddedPathEdge.equivSum_symm_inr_inl (G' : Graph α β) (l b : V(G') → ℕ)
    (x : Bool × Σ v : V(G'), Fin (b v - l v)) :
    (AddedPathEdge.equivSum G' l b).symm (.inr (.inl x)) = .outer x.1 x.2.1 x.2.2 := by
  unfold AddedPathEdge.equivSum; rfl

/-- Inverse evaluation of `AddedPathEdge.equivSum` on `.inr (.inr x)`. -/
@[simp] theorem AddedPathEdge.equivSum_symm_inr_inr (G' : Graph α β) (l b : V(G') → ℕ)
    (x : Σ v : V(G'), Fin (b v - l v)) :
    (AddedPathEdge.equivSum G' l b).symm (.inr (.inr x)) = .middle x.1 x.2 := by
  unfold AddedPathEdge.equivSum; rfl

/-- Decidable equality on `AddedPathEdge G' l b`. -/
noncomputable instance instDecidableEqAddedPathEdge {G' : Graph α β} {l b : V(G') → ℕ} :
    DecidableEq (AddedPathEdge G' l b) := Classical.typeDecidableEq _

/-- Finiteness of `AddedPathEdge G' l b` when `V(G')` and `E(G')` are finite. -/
noncomputable instance instFintypeAddedPathEdge {G' : Graph α β} {l b : V(G') → ℕ}
    [Fintype V(G')] [Fintype G'.edgeSet] : Fintype (AddedPathEdge G' l b) :=
  Fintype.ofEquiv _ (AddedPathEdge.equivSum G' l b).symm

/-- The added-path auxiliary multigraph `G*` formed from two copies of `G'` by connecting
`copy false v` and `copy true v` via `b v - l v` paths of length three for every `v : V(G')`. -/
@[expose] def addedPathGraph (G' : Graph α β) (l b : V(G') → ℕ) :
    Graph (AddedPathVert G' l b) (AddedPathEdge G' l b) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | .origCopy i e₀ => ∃ u w : V(G'), G'.IsLink e₀.1 u.1 w.1 ∧ x = .copy i u ∧ y = .copy i w
    | .outer i v j =>
        (x = .copy i v ∧ y = .central i v j) ∨ (x = .central i v j ∧ y = .copy i v)
    | .middle v j =>
        (x = .central false v j ∧ y = .central true v j) ∨
          (x = .central true v j ∧ y = .central false v j)
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | origCopy _ _ => obtain ⟨u, w, hl, rfl, rfl⟩ := h; exact ⟨w, u, hl.symm, rfl, rfl⟩
    | outer _ _ _ | middle _ _ =>
      exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    cases e with
    | origCopy i _ =>
      obtain ⟨_, _, hl₁, rfl, rfl⟩ := h1; obtain ⟨_, _, hl₂, rfl, rfl⟩ := h2
      exact (hl₁.left_eq_or_eq hl₂).elim
        (fun h ↦ Or.inl (congrArg (AddedPathVert.copy i) (Subtype.ext h)))
        (fun h ↦ Or.inr (congrArg (AddedPathVert.copy i) (Subtype.ext h)))
    | outer _ _ _ | middle _ _ =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    cases e with
    | origCopy i e₀ =>
      obtain ⟨u, w, hl⟩ := G'.exists_isLink_of_mem_edgeSet e₀.2
      exact ⟨.copy i ⟨u, hl.left_mem⟩, .copy i ⟨w, hl.right_mem⟩,
        ⟨u, hl.left_mem⟩, ⟨w, hl.right_mem⟩, hl, rfl, rfl⟩
    | outer i v j => exact ⟨.copy i v, .central i v j, Or.inl ⟨rfl, rfl⟩⟩
    | middle v j => exact ⟨.central false v j, .central true v j, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Vertex subtype constructor for `addedPathGraph G' l b`. -/
abbrev apVertMk {G' : Graph α β} {l b : V(G') → ℕ} (x : AddedPathVert G' l b) :
    V(addedPathGraph G' l b) := ⟨x, Set.mem_univ x⟩

/-- Edge subtype constructor for `addedPathGraph G' l b`. -/
abbrev apEdgeMk {G' : Graph α β} {l b : V(G') → ℕ} (e : AddedPathEdge G' l b) :
    E(addedPathGraph G' l b) := ⟨e, Set.mem_univ e⟩

section AddedPathAPI

variable {G' : Graph α β} {l b : V(G') → ℕ}

/-- Vertex set of `addedPathGraph G' l b`. -/
@[simp] theorem vertexSet_addedPathGraph : V(addedPathGraph G' l b) = Set.univ := rfl
/-- Edge set of `addedPathGraph G' l b`. -/
@[simp] theorem edgeSet_addedPathGraph : E(addedPathGraph G' l b) = Set.univ := rfl

/-- Finiteness of `V(addedPathGraph G' l b)` when `V(G')` is finite. -/
noncomputable instance instFintypeAddedPathGraphVert [Fintype V(G')] :
    Fintype V(addedPathGraph G' l b) :=
  Fintype.ofEquiv (AddedPathVert G' l b) (Equiv.Set.univ _).symm

/-- Finiteness of `E(addedPathGraph G' l b)` when `V(G')` and `E(G')` are finite. -/
noncomputable instance instFintypeAddedPathGraphEdge [Fintype V(G')] [Fintype G'.edgeSet] :
    Fintype E(addedPathGraph G' l b) :=
  Fintype.ofEquiv (AddedPathEdge G' l b) (Equiv.Set.univ _).symm

/-- `addedPathGraph G' l b` is loopless whenever `G'` is loopless. -/
instance instLooplessAddedPathGraph [G'.Loopless] : (addedPathGraph G' l b).Loopless where
  not_isLoopAt e _ h := by
    cases e with
    | origCopy _ _ => obtain ⟨_, _, hl, rfl, heq⟩ := h; cases heq; exact hl.ne rfl
    | outer _ _ _ | middle _ _ => rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2

/-- Link characterization for `origCopy i e` in `addedPathGraph G' l b`. -/
@[simp] theorem addedPathGraph_isLink_origCopy (i : Bool) (e : E(G'))
    (x y : AddedPathVert G' l b) :
    (addedPathGraph G' l b).IsLink (.origCopy i e) x y ↔
      ∃ u w : V(G'), G'.IsLink e.1 u.1 w.1 ∧ x = .copy i u ∧ y = .copy i w := Iff.rfl

/-- Link characterization for `outer i v j` in `addedPathGraph G' l b`. -/
@[simp] theorem addedPathGraph_isLink_outer (i : Bool) (v : V(G')) (j : Fin (b v - l v))
    (x y : AddedPathVert G' l b) :
    (addedPathGraph G' l b).IsLink (.outer i v j) x y ↔
      (x = .copy i v ∧ y = .central i v j) ∨ (x = .central i v j ∧ y = .copy i v) := Iff.rfl

/-- Link characterization for `middle v j` in `addedPathGraph G' l b`. -/
@[simp] theorem addedPathGraph_isLink_middle (v : V(G')) (j : Fin (b v - l v))
    (x y : AddedPathVert G' l b) :
    (addedPathGraph G' l b).IsLink (.middle v j) x y ↔
      (x = .central false v j ∧ y = .central true v j) ∨
        (x = .central true v j ∧ y = .central false v j) := Iff.rfl

/-- Incidence of `origCopy i e` on `copy i' v`. -/
@[simp] theorem addedPathGraph_inc_origCopy_copy (i i' : Bool) (e : E(G')) (v : V(G')) :
    (addedPathGraph G' l b).Inc (.origCopy i e) (.copy i' v) ↔ i' = i ∧ G'.Inc e.1 v.1 := by
  refine ⟨fun ⟨_, _, _, hl, h1, _⟩ ↦ by cases h1; exact ⟨rfl, hl.inc_left⟩, fun ⟨hi, w, hl⟩ ↦ ?_⟩
  cases hi; exact ⟨.copy i ⟨w, hl.right_mem⟩, v, ⟨w, hl.right_mem⟩, hl, rfl, rfl⟩

/-- `origCopy i e` is never incident to `central i' v j`. -/
@[simp] theorem addedPathGraph_not_inc_origCopy_central (i i' : Bool) (e : E(G')) (v : V(G'))
    (j : Fin (b v - l v)) : ¬ (addedPathGraph G' l b).Inc (.origCopy i e) (.central i' v j) :=
  fun ⟨_, _, _, _, h, _⟩ ↦ by cases h

/-- Incidence of `outer i v j` on `copy i' v'`. -/
@[simp] theorem addedPathGraph_inc_outer_copy (i i' : Bool) (v v' : V(G')) (j : Fin (b v - l v)) :
    (addedPathGraph G' l b).Inc (.outer i v j) (.copy i' v') ↔ i' = i ∧ v' = v := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hi, hv⟩ ↦ by subst hi; subst hv; exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; exact ⟨rfl, rfl⟩

/-- Incidence of `outer i v j` on `central i' v' j'`. -/
@[simp] theorem addedPathGraph_inc_outer_central (i i' : Bool) (v v' : V(G'))
    (j : Fin (b v - l v)) (j' : Fin (b v' - l v')) :
    (addedPathGraph G' l b).Inc (.outer i v j) (.central i' v' j') ↔
      i' = i ∧ ∃ hv : v' = v, hv ▸ j' = j := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hi, hv, hj⟩ ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; exact ⟨rfl, rfl, rfl⟩
  · cases hi; obtain rfl := hv.symm; obtain rfl := hj.symm; exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩

/-- `middle v j` is never incident to `copy i' v'`. -/
@[simp] theorem addedPathGraph_not_inc_middle_copy (i' : Bool) (v v' : V(G'))
    (j : Fin (b v - l v)) : ¬ (addedPathGraph G' l b).Inc (.middle v j) (.copy i' v') := by
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h

/-- Incidence of `middle v j` on `central i' v' j'`. -/
@[simp] theorem addedPathGraph_inc_middle_central (i' : Bool) (v v' : V(G'))
    (j : Fin (b v - l v)) (j' : Fin (b v' - l v')) :
    (addedPathGraph G' l b).Inc (.middle v j) (.central i' v' j') ↔
      ∃ hv : v' = v, hv ▸ j' = j := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hv, hj⟩ ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1 <;> exact ⟨rfl, rfl⟩
  · obtain rfl := hv.symm; obtain rfl := hj.symm
    cases i' <;> [exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩]

end AddedPathAPI

/-- Target degree capacity `b*` on `addedPathGraph G' l b`: `b v` on `copy i v` and `1` on
`central i v j`. -/
def addedPathCap (G' : Graph α β) (l b : V(G') → ℕ)
    (x : V(addedPathGraph G' l b)) : ℕ :=
  match x.1 with | .copy _ v => b v | .central _ _ _ => 1

/-- Definitional unfolding of `addedPathCap`. -/
theorem addedPathCap_def (G' : Graph α β) (l b : V(G') → ℕ) (x : V(addedPathGraph G' l b)) :
    addedPathCap G' l b x = (match x.1 with | .copy _ v => b v | .central _ _ _ => 1) := by
  unfold addedPathCap; rfl

/-- Evaluation of `addedPathCap` on `copy i v`. -/
@[simp] theorem addedPathCap_copy {G' : Graph α β} (l b : V(G') → ℕ) (i : Bool) (v : V(G')) :
    addedPathCap G' l b (apVertMk (.copy i v)) = b v := by
  unfold addedPathCap; rfl

/-- Evaluation of `addedPathCap` on `central i v j`. -/
@[simp] theorem addedPathCap_central {G' : Graph α β} (l b : V(G') → ℕ) (i : Bool) (v : V(G'))
    (j : Fin (b v - l v)) : addedPathCap G' l b (apVertMk (.central i v j)) = 1 := by
  unfold addedPathCap; rfl

/-- Maximum absolute edge weight `W = max_{e ∈ E(G')} |w'(e)|` on `G'` (`0` if empty). -/
noncomputable def maxAbsEdgeWeight (G' : Graph α β) [Fintype G'.edgeSet] (w' : E(G') → ℝ) : ℝ :=
  (Finset.univ : Finset E(G')).fold max 0 fun e ↦ |w' e|

/-- Definitional unfolding of `maxAbsEdgeWeight`. -/
theorem maxAbsEdgeWeight_def (G' : Graph α β) [Fintype G'.edgeSet] (w' : E(G') → ℝ) :
    maxAbsEdgeWeight G' w' = (Finset.univ : Finset E(G')).fold max 0 fun e ↦ |w' e| := by
  unfold maxAbsEdgeWeight; rfl

/-- `maxAbsEdgeWeight G' w'` is nonnegative. -/
theorem maxAbsEdgeWeight_nonneg (G' : Graph α β) [Fintype G'.edgeSet] (w' : E(G') → ℝ) :
    0 ≤ maxAbsEdgeWeight G' w' := by
  rw [maxAbsEdgeWeight_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Every edge `e : E(G')` satisfies `|w' e| ≤ maxAbsEdgeWeight G' w'`. -/
theorem abs_le_maxAbsEdgeWeight {G' : Graph α β} [Fintype G'.edgeSet] (w' : E(G') → ℝ)
    (e : E(G')) : |w' e| ≤ maxAbsEdgeWeight G' w' := by
  rw [maxAbsEdgeWeight_def, Finset.le_fold_max]; exact Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩

/-- Every edge `e : E(G')` satisfies `-w' e ≤ maxAbsEdgeWeight G' w'`. -/
theorem neg_le_maxAbsEdgeWeight {G' : Graph α β} [Fintype G'.edgeSet] (w' : E(G') → ℝ)
    (e : E(G')) : -w' e ≤ maxAbsEdgeWeight G' w' :=
  (neg_le_abs (w' e)).trans (abs_le_maxAbsEdgeWeight w' e)

/-- Edge weight function `w*` on `addedPathGraph G' l b`: `-w' e` on copies of `e : E(G')`,
`W` on outermost added-path edges, and `2 * W` on middle added-path edges. -/
noncomputable def addedPathWeight (G' : Graph α β) [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (e : E(addedPathGraph G' l b)) : ℝ :=
  match e.1 with
  | .origCopy _ e₀ => -w' e₀ | .outer _ _ _ => maxAbsEdgeWeight G' w'
  | .middle _ _ => 2 * maxAbsEdgeWeight G' w'

/-- Definitional unfolding of `addedPathWeight`. -/
theorem addedPathWeight_def (G' : Graph α β) [Fintype G'.edgeSet] (l b : V(G') → ℕ)
    (w' : E(G') → ℝ) (e : E(addedPathGraph G' l b)) :
    addedPathWeight G' l b w' e =
      (match e.1 with
        | .origCopy _ e₀ => -w' e₀ | .outer _ _ _ => maxAbsEdgeWeight G' w'
        | .middle _ _ => 2 * maxAbsEdgeWeight G' w') := by
  unfold addedPathWeight; rfl

/-- Evaluation of `addedPathWeight` on `origCopy i e`. -/
@[simp] theorem addedPathWeight_origCopy {G' : Graph α β} [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (i : Bool) (e : E(G')) :
    addedPathWeight G' l b w' (apEdgeMk (.origCopy i e)) = -w' e := by
  unfold addedPathWeight; rfl

/-- Evaluation of `addedPathWeight` on `outer i v j`. -/
@[simp] theorem addedPathWeight_outer {G' : Graph α β} [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    addedPathWeight G' l b w' (apEdgeMk (.outer i v j)) = maxAbsEdgeWeight G' w' := by
  unfold addedPathWeight; rfl

/-- Evaluation of `addedPathWeight` on `middle v j`. -/
@[simp] theorem addedPathWeight_middle {G' : Graph α β} [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (v : V(G')) (j : Fin (b v - l v)) :
    addedPathWeight G' l b w' (apEdgeMk (.middle v j)) = 2 * maxAbsEdgeWeight G' w' := by
  unfold addedPathWeight; rfl

/-- Projection extracting the copy-`i` edges of `G'` from an edge subset `M*` of
`addedPathGraph G' l b`. -/
noncomputable def addedPathProj (G' : Graph α β) (l b : V(G') → ℕ)
    (i : Bool) (MStar : Finset E(addedPathGraph G' l b)) : Finset E(G') := by
  classical
  exact MStar.biUnion fun e ↦ match e.1 with
    | .origCopy i' e₀ => if i' = i then {e₀} else ∅ | _ => ∅

/-- Membership characterization for `addedPathProj`. -/
@[simp] theorem mem_addedPathProj {G' : Graph α β} {l b : V(G') → ℕ}
    {i : Bool} {MStar : Finset E(addedPathGraph G' l b)} {e : E(G')} :
    e ∈ addedPathProj G' l b i MStar ↔ apEdgeMk (.origCopy i e) ∈ MStar := by
  classical
  rw [addedPathProj]; simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨⟨x, _⟩, hxM, hm⟩ ↦ ?_, fun hm ↦ ⟨apEdgeMk (.origCopy i e), hm, by simp⟩⟩
  cases x with
  | origCopy i' _ =>
    dsimp only at hm; split_ifs at hm with hi <;> [skip; simp at hm]
    cases hi; obtain rfl := Finset.mem_singleton.mp hm; exact hxM
  | outer _ _ _ | middle _ _ => simp at hm

/-- Representation of `addedPathProj` as a filtered subset of `Finset.univ` when `E(G')` is
finite. -/
theorem addedPathProj_eq_filter {G' : Graph α β} [Fintype G'.edgeSet] {l b : V(G') → ℕ}
    (i : Bool) (MStar : Finset E(addedPathGraph G' l b))
    [DecidablePred fun e : E(G') ↦ apEdgeMk (.origCopy i e) ∈ MStar] :
    addedPathProj G' l b i MStar =
      Finset.univ.filter fun e ↦ apEdgeMk (.origCopy i e) ∈ MStar := by
  ext e; simp [mem_addedPathProj]

/-- Incident-edge count of `MStar` at `.copy i v` decomposes into the incident-edge count of
`addedPathProj G' l b i MStar` at `v` plus the number of selected outer edges at `.copy i v`. -/
theorem edgeIncCard_addedPath_copy {G' : Graph α β} {l b : V(G') → ℕ}
    (MStar : Finset E(addedPathGraph G' l b)) (i : Bool) (v : V(G'))
    [DecidablePred (· ∈ MStar)] :
    (addedPathGraph G' l b).edgeIncCard MStar (apVertMk (.copy i v)) =
      G'.edgeIncCard (addedPathProj G' l b i MStar) v +
        ((Finset.univ : Finset (Fin (b v - l v))).filter fun j ↦
          apEdgeMk (.outer i v j) ∈ MStar).card := by
  classical
  let g₁ : E(G') ↪ E(addedPathGraph G' l b) :=
    ⟨fun e ↦ apEdgeMk (.origCopy i e), fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩
  let g₂ : Fin (b v - l v) ↪ E(addedPathGraph G' l b) :=
    ⟨fun j ↦ apEdgeMk (.outer i v j), fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩
  let s₁ := (addedPathProj G' l b i MStar).filter fun e ↦ G'.Inc e.1 v.1
  let s₂ := (Finset.univ : Finset (Fin (b v - l v))).filter fun j ↦
    apEdgeMk (.outer i v j) ∈ MStar
  have hdisj : Disjoint (s₁.map g₁) (s₂.map g₂) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hf1
    obtain ⟨j, _, h⟩ := Finset.mem_map.mp hf2
    cases Subtype.mk.inj h
  have hfeq :
      (MStar.filter fun f ↦ (addedPathGraph G' l b).Inc f.1 (apVertMk (.copy i v)).1) =
        s₁.map g₁ ∪ s₂.map g₂ := by
    ext ⟨f, hf⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
    cases f with
    | origCopy i' e₀ =>
      change (⟨.origCopy i' e₀, hf⟩ ∈ MStar ∧
        (addedPathGraph G' l b).Inc (.origCopy i' e₀) (.copy i v)) ↔ _
      rw [addedPathGraph_inc_origCopy_copy]
      constructor
      · rintro ⟨hm, hi, hinc⟩; cases hi
        exact Or.inl ⟨e₀, Finset.mem_filter.mpr ⟨mem_addedPathProj.mpr hm, hinc⟩, rfl⟩
      · rintro (⟨e', he', h⟩ | ⟨_, _, h⟩)
        · cases Subtype.mk.inj h
          obtain ⟨hm, hinc⟩ := Finset.mem_filter.mp he'
          exact ⟨mem_addedPathProj.mp hm, rfl, hinc⟩
        · cases Subtype.mk.inj h
    | outer i' v' j' =>
      change (⟨.outer i' v' j', hf⟩ ∈ MStar ∧
        (addedPathGraph G' l b).Inc (.outer i' v' j') (.copy i v)) ↔ _
      rw [addedPathGraph_inc_outer_copy]
      constructor
      · rintro ⟨hm, hi, hv⟩; cases hi; cases hv
        exact Or.inr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨j', hj', h⟩)
        · cases Subtype.mk.inj h
        · cases Subtype.mk.inj h; exact ⟨(Finset.mem_filter.mp hj').2, rfl, rfl⟩
    | middle _ _ =>
      constructor
      · rintro ⟨_, h⟩; exact absurd h (addedPathGraph_not_inc_middle_copy _ _ _ _)
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases Subtype.mk.inj h
  rw [Graph.edgeIncCard_def, hfeq, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Graph.edgeIncCard_def]

/-- Incident-edge count of `MStar` at a central vertex `.central i v j`. -/
theorem edgeIncCard_addedPath_central {G' : Graph α β} {l b : V(G') → ℕ}
    (MStar : Finset E(addedPathGraph G' l b)) (i : Bool) (v : V(G'))
    (j : Fin (b v - l v)) [DecidablePred (· ∈ MStar)] :
    (addedPathGraph G' l b).edgeIncCard MStar (apVertMk (.central i v j)) =
      (if apEdgeMk (.outer i v j) ∈ MStar then 1 else 0) +
        (if apEdgeMk (.middle v j) ∈ MStar then 1 else 0) := by
  classical
  let g : Bool ↪ E(addedPathGraph G' l b) :=
    ⟨fun b ↦ if b then apEdgeMk (.outer i v j) else apEdgeMk (.middle v j),
      fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases Subtype.mk.inj h⟩
  rw [edgeIncCard_eq_sum_ite MStar (apVertMk (.central i v j)) g Finset.univ (fun ⟨e, _⟩ ↦ by
    cases e with
    | origCopy _ _ =>
      exact ⟨fun h ↦ absurd h (addedPathGraph_not_inc_origCopy_central _ _ _ _ _),
        fun ⟨b, _, h⟩ ↦ by cases b <;> cases Subtype.mk.inj h⟩
    | outer i' v' j' =>
      change (addedPathGraph G' l b).Inc (.outer i' v' j') (.central i v j) ↔ _
      rw [addedPathGraph_inc_outer_central]
      exact ⟨fun ⟨hi, hv, hj⟩ ↦ ⟨true, Finset.mem_univ _, by subst hi; subst hv; subst hj; rfl⟩,
        fun ⟨b, _, h⟩ ↦ by cases b <;> cases Subtype.mk.inj h; exact ⟨rfl, rfl, rfl⟩⟩
    | middle v' j' =>
      change (addedPathGraph G' l b).Inc (.middle v' j') (.central i v j) ↔ _
      rw [addedPathGraph_inc_middle_central]
      exact ⟨fun ⟨hv, hj⟩ ↦ ⟨false, Finset.mem_univ _, by subst hv; subst hj; rfl⟩,
        fun ⟨b, _, h⟩ ↦ by cases b <;> cases Subtype.mk.inj h; exact ⟨rfl, rfl⟩⟩)]
  rw [Fintype.sum_bool]; rfl

/-- Incident-edge count at a vertex copy `.copy i v` in `addedPathGraph G' l b`. -/
theorem addedPathGraph_incidenceCount_copy {G' : Graph α β} {l b : V(G') → ℕ}
    [Finite V(G')] [Finite G'.edgeSet] (i : Bool) (v : V(G')) :
    (addedPathGraph G' l b).incidenceCount (.copy i v) =
      G'.incidenceCount v.1 + (b v - l v) := by
  classical
  let _ := Fintype.ofFinite V(G'); let _ := Fintype.ofFinite G'.edgeSet
  have hp : addedPathProj G' l b i Finset.univ = Finset.univ := by
    ext e; rw [mem_addedPathProj]; exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  rw [← (addedPathGraph G' l b).card_incidentEdges_singleton (apVertMk (.copy i v)),
    ← (addedPathGraph G' l b).edgeIncCard_univ_eq_card_incidentEdges,
    edgeIncCard_addedPath_copy Finset.univ i v, hp,
    G'.edgeIncCard_univ_eq_card_incidentEdges, G'.card_incidentEdges_singleton]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

/-- Incident-edge count at a central vertex `.central i v j` in `addedPathGraph G' l b` is `2`. -/
theorem addedPathGraph_incidenceCount_central {G' : Graph α β} {l b : V(G') → ℕ}
    [Finite V(G')] [Finite G'.edgeSet] (i : Bool) (v : V(G')) (j : Fin (b v - l v)) :
    (addedPathGraph G' l b).incidenceCount (.central i v j) = 2 := by
  classical
  let _ := Fintype.ofFinite V(G'); let _ := Fintype.ofFinite G'.edgeSet
  rw [← (addedPathGraph G' l b).card_incidentEdges_singleton (apVertMk (.central i v j)),
    ← (addedPathGraph G' l b).edgeIncCard_univ_eq_card_incidentEdges,
    edgeIncCard_addedPath_central Finset.univ i v j]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Symmetric lift of an `(l, b)`-matching `M'` of `G'` to a `(b*, b*)`-matching of
`addedPathGraph G' l b`. -/
noncomputable def addedPathLift (G' : Graph α β) [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (M' : Finset E(G')) : Finset E(addedPathGraph G' l b) := by
  classical
  exact Finset.univ.filter fun e ↦ match e.1 with
    | .origCopy _ e₀ => e₀ ∈ M'
    | .outer _ v j => j.1 < b v - G'.edgeIncCard M' v
    | .middle v j => b v - G'.edgeIncCard M' v ≤ j.1

/-- Membership characterization for `addedPathLift`. -/
theorem mem_addedPathLift {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} {M' : Finset E(G')} {e : E(addedPathGraph G' l b)} :
    e ∈ addedPathLift G' l b M' ↔
      match e.1 with
      | .origCopy _ e₀ => e₀ ∈ M'
      | .outer _ v j => j.1 < b v - G'.edgeIncCard M' v
      | .middle v j => b v - G'.edgeIncCard M' v ≤ j.1 := by
  classical rw [addedPathLift]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- Membership of `origCopy i e` in `addedPathLift`. -/
@[simp] theorem mem_addedPathLift_origCopy {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} {M' : Finset E(G')} {i : Bool} {e : E(G')} :
    apEdgeMk (.origCopy i e) ∈ addedPathLift G' l b M' ↔ e ∈ M' :=
  mem_addedPathLift

/-- Membership of `outer i v j` in `addedPathLift`. -/
@[simp] theorem mem_addedPathLift_outer {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} {M' : Finset E(G')} {i : Bool} {v : V(G')} {j : Fin (b v - l v)} :
    apEdgeMk (.outer i v j) ∈ addedPathLift G' l b M' ↔ j.1 < b v - G'.edgeIncCard M' v :=
  mem_addedPathLift

/-- Membership of `middle v j` in `addedPathLift`. -/
@[simp] theorem mem_addedPathLift_middle {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} {M' : Finset E(G')} {v : V(G')} {j : Fin (b v - l v)} :
    apEdgeMk (.middle v j) ∈ addedPathLift G' l b M' ↔ b v - G'.edgeIncCard M' v ≤ j.1 :=
  mem_addedPathLift

/-- Both copy projections of `addedPathLift G' l b M'` recover `M'`. -/
@[simp] theorem addedPathProj_addedPathLift {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (i : Bool) (M' : Finset E(G')) :
    addedPathProj G' l b i (addedPathLift G' l b M') = M' := by
  ext e; rw [mem_addedPathProj, mem_addedPathLift_origCopy]

/-- Weight decomposition of any edge subset `MStar` of `addedPathGraph G' l b` contributing
total weight `2 * W` per added path. -/
theorem addedPath_edgeWeightSum_of_path_two {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] {l b : V(G') → ℕ} (w' : E(G') → ℝ)
    (MStar : Finset E(addedPathGraph G' l b)) [DecidablePred (· ∈ MStar)]
    (hpath : ∀ (v : V(G')) (j : Fin (b v - l v)),
      (if apEdgeMk (.outer false v j) ∈ MStar then (1 : ℝ) else 0) +
        (if apEdgeMk (.outer true v j) ∈ MStar then (1 : ℝ) else 0) +
        2 * (if apEdgeMk (.middle v j) ∈ MStar then (1 : ℝ) else 0) = 2) :
    (addedPathGraph G' l b).edgeWeightSum (addedPathWeight G' l b w') MStar =
      -G'.edgeWeightSum w' (addedPathProj G' l b false MStar) -
        G'.edgeWeightSum w' (addedPathProj G' l b true MStar) +
        2 * maxAbsEdgeWeight G' w' * ∑ v : V(G'), ((b v - l v : ℕ) : ℝ) := by
  classical
  let eqv : E(addedPathGraph G' l b) ≃
      (Bool × E(G')) ⊕ (Bool × Σ v : V(G'), Fin (b v - l v)) ⊕
        (Σ v : V(G'), Fin (b v - l v)) :=
    (Equiv.Set.univ (AddedPathEdge G' l b)).trans (AddedPathEdge.equivSum G' l b)
  let W := maxAbsEdgeWeight G' w'
  have hsum : ∑ e ∈ MStar, addedPathWeight G' l b w' e =
      ∑ e : E(addedPathGraph G' l b),
        if e ∈ MStar then addedPathWeight G' l b w' e else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have heqv : (∑ e : E(addedPathGraph G' l b),
        if e ∈ MStar then addedPathWeight G' l b w' e else 0) =
      ∑ y, if eqv.symm y ∈ MStar then addedPathWeight G' l b w' (eqv.symm y) else 0 :=
    Fintype.sum_equiv eqv _ _ fun _ ↦ by rw [Equiv.symm_apply_apply]
  rw [Graph.edgeWeightSum_def, hsum, heqv]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma]
  have hcopy (i : Bool) : (∑ e : E(G'), if eqv.symm (.inl (i, e)) ∈ MStar then
      addedPathWeight G' l b w' (eqv.symm (.inl (i, e))) else 0) =
      -G'.edgeWeightSum w' (addedPathProj G' l b i MStar) := by
    have hp := addedPathProj_eq_filter i MStar
    rw [Graph.edgeWeightSum_def, hp, Finset.sum_filter, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by
      have hsub : eqv.symm (.inl (i, e)) = apEdgeMk (.origCopy i e) := by
        simp [eqv]; rfl
      rw [hsub, addedPathWeight_origCopy]; split_ifs <;> ring
  have h1 (v : V(G')) (j : Fin (b v - l v)) :
      (if eqv.symm (.inr (.inl (true, ⟨v, j⟩))) ∈ MStar then
        addedPathWeight G' l b w' (eqv.symm (.inr (.inl (true, ⟨v, j⟩)))) else 0) +
      ((if eqv.symm (.inr (.inl (false, ⟨v, j⟩))) ∈ MStar then
        addedPathWeight G' l b w' (eqv.symm (.inr (.inl (false, ⟨v, j⟩)))) else 0) +
      (if eqv.symm (.inr (.inr ⟨v, j⟩)) ∈ MStar then
        addedPathWeight G' l b w' (eqv.symm (.inr (.inr ⟨v, j⟩))) else 0)) = 2 * W := by
    have hp := hpath v j
    have hs1 : eqv.symm (.inr (.inl (true, ⟨v, j⟩))) = apEdgeMk (.outer true v j) := by
      simp [eqv]; rfl
    have hs0 : eqv.symm (.inr (.inl (false, ⟨v, j⟩))) = apEdgeMk (.outer false v j) := by
      simp [eqv]; rfl
    have hsm : eqv.symm (.inr (.inr ⟨v, j⟩)) = apEdgeMk (.middle v j) := by
      simp [eqv]; rfl
    rw [hs1, hs0, hsm, addedPathWeight_outer, addedPathWeight_outer, addedPathWeight_middle]
    change (if apEdgeMk (.outer true v j) ∈ MStar then W else 0) +
      ((if apEdgeMk (.outer false v j) ∈ MStar then W else 0) +
      (if apEdgeMk (.middle v j) ∈ MStar then 2 * W else 0)) = 2 * W
    by_cases a : apEdgeMk (.outer false v j) ∈ MStar <;>
      by_cases b : apEdgeMk (.outer true v j) ∈ MStar <;>
      by_cases c : apEdgeMk (.middle v j) ∈ MStar <;>
      simp only [a, b, c, ↓reduceIte] at hp ⊢ <;> linarith
  rw [hcopy true, hcopy false]
  have hpSum : (∑ x : V(G'), ∑ j : Fin (b x - l x),
      if eqv.symm (.inr (.inl (true, ⟨x, j⟩))) ∈ MStar then
        addedPathWeight G' l b w' (eqv.symm (.inr (.inl (true, ⟨x, j⟩)))) else 0) +
      ((∑ x : V(G'), ∑ j : Fin (b x - l x),
        if eqv.symm (.inr (.inl (false, ⟨x, j⟩))) ∈ MStar then
          addedPathWeight G' l b w' (eqv.symm (.inr (.inl (false, ⟨x, j⟩)))) else 0) +
      ∑ x : V(G'), ∑ j : Fin (b x - l x),
        if eqv.symm (.inr (.inr ⟨x, j⟩)) ∈ MStar then
          addedPathWeight G' l b w' (eqv.symm (.inr (.inr ⟨x, j⟩))) else 0) =
      2 * W * ∑ v : V(G'), ((b v - l v : ℕ) : ℝ) := by
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun v _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ h1 v j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul], ← Finset.sum_mul]; ring
  linarith

/-- Lifting an `(l, b)`-matching `M'` of `G'` produces a `(b*, b*)`-matching of
`addedPathGraph G' l b`. -/
theorem addedPathLift_isIntervalMatching {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} {M' : Finset E(G')} (hM' : G'.IsIntervalMatching l b M') :
    (addedPathGraph G' l b).IsIntervalMatching
      (addedPathCap G' l b) (addedPathCap G' l b) (addedPathLift G' l b M') := by
  classical
  rw [Graph.isIntervalMatching_def] at hM' ⊢
  rintro ⟨x, _⟩
  cases x with
  | copy i v =>
    change (addedPathGraph G' l b).edgeIncCard _ (apVertMk (.copy i v)) ∈ Set.Icc _ _
    rw [addedPathCap_copy, edgeIncCard_addedPath_copy, addedPathProj_addedPathLift]
    have hle : b v - G'.edgeIncCard M' v ≤ b v - l v := Nat.sub_le_sub_left (hM' v).1 (b v)
    let g : Fin (b v - G'.edgeIncCard M' v) ↪ Fin (b v - l v) :=
      ⟨fun k ↦ ⟨k.1, k.2.trans_le hle⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hf : (Finset.univ.filter fun j : Fin (b v - l v) ↦
        apEdgeMk (.outer i v j) ∈ addedPathLift G' l b M') = Finset.univ.map g := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        mem_addedPathLift_outer, g]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    have := (hM' v).2; rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact ⟨by omega, by omega⟩
  | central i v j =>
    change (addedPathGraph G' l b).edgeIncCard _ (apVertMk (.central i v j)) ∈ Set.Icc _ _
    rw [addedPathCap_central, edgeIncCard_addedPath_central]
    simp only [mem_addedPathLift_outer, mem_addedPathLift_middle]
    by_cases hj : j.1 < b v - G'.edgeIncCard M' v <;> [simp [hj, not_le.mpr hj];
      simp [hj, le_of_not_gt hj]]

/-- Weight of `addedPathLift G' l b M'` in `(addedPathGraph G' l b, addedPathWeight G' l b w')`. -/
theorem addedPathLift_edgeWeightSum {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} (w' : E(G') → ℝ) (M' : Finset E(G')) :
    (addedPathGraph G' l b).edgeWeightSum (addedPathWeight G' l b w') (addedPathLift G' l b M') =
      -2 * G'.edgeWeightSum w' M' +
        2 * maxAbsEdgeWeight G' w' * ∑ v : V(G'), ((b v - l v : ℕ) : ℝ) := by
  classical
  rw [addedPath_edgeWeightSum_of_path_two, addedPathProj_addedPathLift, addedPathProj_addedPathLift]
  · ring
  · intro v j; simp only [mem_addedPathLift_outer, mem_addedPathLift_middle]
    by_cases hj : j.1 < b v - G'.edgeIncCard M' v <;> simp [hj, not_le.mpr, le_of_not_gt]; ring

/-- In any `(b*, b*)`-matching `M*` of `addedPathGraph G' l b` (`∀ v, l v ≤ b v`), both copy
projections `addedPathProj G' l b i M*` (`i = false, true`) are `(l, b)`-matchings of `G'`. -/
theorem addedPathProj_isIntervalMatching {G' : Graph α β} {l b : V(G') → ℕ}
    (hlb : ∀ v : V(G'), l v ≤ b v) (i : Bool) {MStar : Finset E(addedPathGraph G' l b)}
    (hM : (addedPathGraph G' l b).IsIntervalMatching
      (addedPathCap G' l b) (addedPathCap G' l b) MStar) :
    G'.IsIntervalMatching l b (addedPathProj G' l b i MStar) := by
  classical
  rw [Graph.isIntervalMatching_def]
  intro v
  have hcopy := (Graph.isIntervalMatching_def _ _ _ _).mp hM (apVertMk (.copy i v))
  rw [addedPathCap_copy, edgeIncCard_addedPath_copy] at hcopy
  have hle : ((Finset.univ : Finset (Fin (b v - l v))).filter fun j ↦
      apEdgeMk (.outer i v j) ∈ MStar).card ≤ b v - l v :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have := hlb v; omega

/-- Exact weight formula for any `(b*, b*)`-matching `M*` of `addedPathGraph G' l b`. -/
theorem addedPath_edgeWeightSum_eq_proj {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    {l b : V(G') → ℕ} (w' : E(G') → ℝ) {MStar : Finset E(addedPathGraph G' l b)}
    (hM : (addedPathGraph G' l b).IsIntervalMatching
      (addedPathCap G' l b) (addedPathCap G' l b) MStar) :
    (addedPathGraph G' l b).edgeWeightSum (addedPathWeight G' l b w') MStar =
      -G'.edgeWeightSum w' (addedPathProj G' l b false MStar) -
        G'.edgeWeightSum w' (addedPathProj G' l b true MStar) +
        2 * maxAbsEdgeWeight G' w' * ∑ v : V(G'), ((b v - l v : ℕ) : ℝ) := by
  classical
  refine addedPath_edgeWeightSum_of_path_two w' MStar fun v j ↦ ?_
  have hc0 := (Graph.isIntervalMatching_def _ _ _ _).mp hM (apVertMk (.central false v j))
  have hc1 := (Graph.isIntervalMatching_def _ _ _ _).mp hM (apVertMk (.central true v j))
  rw [addedPathCap_central, edgeIncCard_addedPath_central] at hc0 hc1
  by_cases hm : apEdgeMk (.middle v j) ∈ MStar <;>
    by_cases ho0 : apEdgeMk (.outer false v j) ∈ MStar <;>
    by_cases ho1 : apEdgeMk (.outer true v j) ∈ MStar <;>
    simp only [hm, ho0, ho1, ↓reduceIte] at hc0 hc1 ⊢ <;> first | omega | ring

/-- Feasibility equivalence: when `∀ v, l v ≤ b v`, `addedPathGraph G' l b` admits a
`(b*, b*)`-matching if and only if `G'` admits an `(l, b)`-matching. -/
theorem addedPath_exists_isIntervalMatching_iff {G' : Graph α β} [Finite V(G')]
    [Finite G'.edgeSet] {l b : V(G') → ℕ} (hlb : ∀ v : V(G'), l v ≤ b v) :
    (∃ MStar : Finset E(addedPathGraph G' l b),
        (addedPathGraph G' l b).IsIntervalMatching
          (addedPathCap G' l b) (addedPathCap G' l b) MStar) ↔
      (∃ M' : Finset E(G'), G'.IsIntervalMatching l b M') := by
  let _ := Fintype.ofFinite V(G'); let _ := Fintype.ofFinite G'.edgeSet
  exact ⟨fun ⟨_, hM⟩ ↦ ⟨_, addedPathProj_isIntervalMatching hlb false hM⟩,
    fun ⟨_, hM'⟩ ↦ ⟨_, addedPathLift_isIntervalMatching hM'⟩⟩

/-- Bidirectional optimality equivalence between maximum-weight `(b*, b*)`-matchings of
`(addedPathGraph G' l b, addedPathWeight G' l b w')` and minimum-weight `(l, b)`-matchings of
`(G', w')`. -/
theorem addedPath_maxWeight_iff_minWeight_proj {G' : Graph α β} [Finite V(G')]
    [Fintype G'.edgeSet] {l b : V(G') → ℕ} (hlb : ∀ v : V(G'), l v ≤ b v) (w' : E(G') → ℝ)
    (MStar : Finset E(addedPathGraph G' l b)) :
    ((addedPathGraph G' l b).IsIntervalMatching
        (addedPathCap G' l b) (addedPathCap G' l b) MStar ∧
      ∀ NStar : Finset E(addedPathGraph G' l b),
        (addedPathGraph G' l b).IsIntervalMatching
          (addedPathCap G' l b) (addedPathCap G' l b) NStar →
        (addedPathGraph G' l b).edgeWeightSum (addedPathWeight G' l b w') NStar ≤
          (addedPathGraph G' l b).edgeWeightSum (addedPathWeight G' l b w') MStar) ↔
    ((addedPathGraph G' l b).IsIntervalMatching
        (addedPathCap G' l b) (addedPathCap G' l b) MStar ∧
      IsMinWeightIntervalMatching G' l b w' (addedPathProj G' l b false MStar) ∧
      IsMinWeightIntervalMatching G' l b w' (addedPathProj G' l b true MStar)) := by
  let _ := Fintype.ofFinite V(G')
  refine and_congr_right fun hM ↦ ?_
  have hM0 := addedPathProj_isIntervalMatching hlb false hM
  have hM1 := addedPathProj_isIntervalMatching hlb true hM
  have hwM := addedPath_edgeWeightSum_eq_proj w' hM
  constructor
  · intro hmax
    have hsum_le (N' : Finset E(G')) (hN' : G'.IsIntervalMatching l b N') :
        G'.edgeWeightSum w' (addedPathProj G' l b false MStar) +
          G'.edgeWeightSum w' (addedPathProj G' l b true MStar) ≤ 2 * G'.edgeWeightSum w' N' := by
      have hle := hmax (addedPathLift G' l b N') (addedPathLift_isIntervalMatching hN')
      rw [addedPathLift_edgeWeightSum, hwM] at hle; linarith
    have := hsum_le _ hM1; have := hsum_le _ hM0
    exact ⟨⟨hM0, fun N' hN' ↦ by have := hsum_le N' hN'; linarith⟩,
      ⟨hM1, fun N' hN' ↦ by have := hsum_le N' hN'; linarith⟩⟩
  · rintro ⟨⟨_, hmin0⟩, ⟨_, hmin1⟩⟩ NStar hN
    have hwN := addedPath_edgeWeightSum_eq_proj w' hN
    have := hmin0 _ (addedPathProj_isIntervalMatching hlb false hN)
    have := hmin1 _ (addedPathProj_isIntervalMatching hlb true hN)
    linarith

end AddedPathGraph

end Papers.arxiv_2405_00429
