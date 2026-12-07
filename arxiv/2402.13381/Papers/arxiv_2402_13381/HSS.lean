module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.Construction

/-!
# Hierarchically Semi-Separable Matrices as TSS Subcases

This module formalizes hierarchically semi-separable (HSS) matrices over arbitrary binary cluster
trees and their exact bidirectional unification as tree semi-separable (TSS) matrices with empty
internal nodes from Sections 2.2 and 3.4 of Govindarajan and Chandrasekaran, *Tree Semi-separable
Matrices* (`arXiv:2402.13381v2`), under standard Lean axioms.

## Main declarations

- **Binary cluster trees (`HSSBinTree`)**:
  `HSSBinTree`, `HSSBinTree.Leaf`, `HSSBinTree.Node`,
  `HSSBinTree.root`, `HSSBinTree.leafNode`, `HSSBinTree.leafNode_injective`,
  `HSSBinTree.Adj`, `HSSBinTree.graph`, `HSSBinTree.graphLeftHom`,
  `HSSBinTree.graphRightHom`, `HSSBinTree.isTree_graph`,
  `HSSBinTree.extDim`, `HSSBinTree.sigmaLeafEquiv`,
  `HSSBinTree.sigmaLeafEquiv_apply_leaf`, `HSSBinTree.ChildEdge`,
  `HSSBinTree.childNode`, `HSSBinTree.parentNode`, `HSSBinTree.upDart`,
  `HSSBinTree.downDart`, `HSSBinTree.dartRankProfile`,
  `HSSBinTree.dartRankProfile_upDart`, `HSSBinTree.dartRankProfile_downDart`.
- **HSS generators & recursive operators**:
  `HSSChildTree`, `HSSGenerator`, `HSSChildTree.toHSSGenerator`,
  `HSSChildTree.tallQ`, `HSSChildTree.wideB`, `HSSGenerator.toMatrix`.
- **Binary-tree TSS conversions**:
  `TSSGenerator.restrictLeft`, `TSSGenerator.restrictRight`,
  `HSSChildTree.rootInp`, `HSSChildTree.rootOut`,
  `HSSChildTree.rootDownTrans`, `HSSChildTree.rootUpTrans`,
  `HSSGenerator.toTSSGenerator`, `TSSGenerator.toHSSChildTree`,
  `TSSGenerator.toHSSGenerator`.

## Source correspondence

Corresponds to `main.tex`: `\label{sec:HSS}`, and the HSS generator-to-TSS
dictionary in `\label{sec:HSSandSSSandTSS}`.

## Formalization Notes

None. (Minor display slips in `\label{eq:HSSexample}` and the example spinner tables $S^4, S^5$ in
`\label{sec:HSSandSSSandTSS}` of `main.tex` are normalized directly according to the general
recurrence.)
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 1. Binary Cluster Trees and Empty-Internal-Node Extensions -/

/-- A binary cluster tree indexing a hierarchically semi-separable (HSS) matrix partition. -/
inductive HSSBinTree : Type
  | leaf : HSSBinTree
  | branch (left right : HSSBinTree) : HSSBinTree
  deriving DecidableEq

namespace HSSBinTree

/-- Leaves of `HSSBinTree`. -/
def Leaf : HSSBinTree → Type
  | .leaf => Unit
  | .branch tL tR => tL.Leaf ⊕ tR.Leaf

instance instFintypeLeaf (t : HSSBinTree) : Fintype t.Leaf := match t with
  | .leaf => inferInstanceAs (Fintype Unit)
  | .branch tL tR => @instFintypeSum _ _ (instFintypeLeaf tL) (instFintypeLeaf tR)

instance instDecidableEqLeaf (t : HSSBinTree) : DecidableEq t.Leaf := match t with
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .branch tL tR => @instDecidableEqSum _ _ (instDecidableEqLeaf tL) (instDecidableEqLeaf tR)

/-- All nodes (root, internal branches, and leaves) of `HSSBinTree`. -/
def Node : HSSBinTree → Type
  | .leaf => Unit
  | .branch tL tR => Unit ⊕ (tL.Node ⊕ tR.Node)

instance instFintypeNode (t : HSSBinTree) : Fintype t.Node := match t with
  | .leaf => inferInstanceAs (Fintype Unit)
  | .branch tL tR => @instFintypeSum _ _ (inferInstanceAs (Fintype Unit))
      (@instFintypeSum _ _ (instFintypeNode tL) (instFintypeNode tR))

instance instDecidableEqNode (t : HSSBinTree) : DecidableEq t.Node := match t with
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .branch tL tR => @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq Unit))
      (@instDecidableEqSum _ _ (instDecidableEqNode tL) (instDecidableEqNode tR))

/-- The root node of `t : HSSBinTree`. -/
def root : (t : HSSBinTree) → t.Node
  | .leaf => ()
  | .branch _ _ => Sum.inl ()

/-- Embed each leaf `a : t.Leaf` as a vertex `t.leafNode a : t.Node`. -/
def leafNode : (t : HSSBinTree) → t.Leaf → t.Node
  | .leaf, () => ()
  | .branch tL _, Sum.inl a => Sum.inr (Sum.inl (tL.leafNode a))
  | .branch _ tR, Sum.inr b => Sum.inr (Sum.inr (tR.leafNode b))

theorem leafNode_injective : ∀ (t : HSSBinTree), Function.Injective t.leafNode
  | .leaf, (), (), _ => rfl
  | .branch tL _, Sum.inl _, Sum.inl _, h =>
    congrArg Sum.inl (leafNode_injective tL (Sum.inl.inj (Sum.inr.inj h)))
  | .branch _ tR, Sum.inr _, Sum.inr _, h =>
    congrArg Sum.inr (leafNode_injective tR (Sum.inr.inj (Sum.inr.inj h)))

/-- Adjacency predicate on `t.Node` for the binary cluster tree `t`. -/
def Adj : (t : HSSBinTree) → t.Node → t.Node → Prop
  | .leaf, _, _ => False
  | .branch tL _, Sum.inl (), Sum.inr (Sum.inl v) => v = tL.root
  | .branch _ tR, Sum.inl (), Sum.inr (Sum.inr v) => v = tR.root
  | .branch tL _, Sum.inr (Sum.inl u), Sum.inl () => u = tL.root
  | .branch _ tR, Sum.inr (Sum.inr u), Sum.inl () => u = tR.root
  | .branch tL _, Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => tL.Adj u v
  | .branch _ tR, Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => tR.Adj u v
  | .branch _ _, _, _ => False

lemma adj_symm : ∀ (t : HSSBinTree) {u v : t.Node}, t.Adj u v → t.Adj v u
  | .leaf, _, _, h => h.elim
  | .branch _ _, Sum.inl (), Sum.inr (Sum.inl _), h => h
  | .branch _ _, Sum.inl (), Sum.inr (Sum.inr _), h => h
  | .branch _ _, Sum.inr (Sum.inl _), Sum.inl (), h => h
  | .branch _ _, Sum.inr (Sum.inr _), Sum.inl (), h => h
  | .branch tL _, Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), h => adj_symm tL h
  | .branch _ tR, Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), h => adj_symm tR h

lemma adj_irrefl : ∀ (t : HSSBinTree) (u : t.Node), ¬ t.Adj u u
  | .leaf, _, h => h
  | .branch _ _, Sum.inl (), h => h
  | .branch tL _, Sum.inr (Sum.inl u), h => adj_irrefl tL u h
  | .branch _ tR, Sum.inr (Sum.inr u), h => adj_irrefl tR u h

/-- The underlying `SimpleGraph t.Node` of a binary cluster tree `t`. -/
def graph (t : HSSBinTree) : SimpleGraph t.Node where
  Adj := t.Adj
  symm := ⟨fun _ _ h ↦ adj_symm t h⟩
  loopless := ⟨fun u h ↦ adj_irrefl t u h⟩

theorem graph_adj_def (t : HSSBinTree) (u v : t.Node) : t.graph.Adj u v = t.Adj u v := rfl

/-- Graph embedding of the left child subtree `tL.graph` into `(branch tL tR).graph`. -/
def graphLeftHom (tL tR : HSSBinTree) : tL.graph →g (branch tL tR).graph :=
  ⟨fun v ↦ Sum.inr (Sum.inl v), fun h ↦ h⟩

/-- Graph embedding of the right child subtree `tR.graph` into `(branch tL tR).graph`. -/
def graphRightHom (tL tR : HSSBinTree) : tR.graph →g (branch tL tR).graph :=
  ⟨fun v ↦ Sum.inr (Sum.inr v), fun h ↦ h⟩

private def edgeSetEmbed (tL tR : HSSBinTree) :
    (Unit ⊕ Unit) ⊕ (tL.graph.edgeSet ⊕ tR.graph.edgeSet) → (branch tL tR).graph.edgeSet
  | Sum.inl (Sum.inl ()) => ⟨s(Sum.inl (), Sum.inr (Sum.inl tL.root)), rfl⟩
  | Sum.inl (Sum.inr ()) => ⟨s(Sum.inl (), Sum.inr (Sum.inr tR.root)), rfl⟩
  | Sum.inr (Sum.inl ⟨e, he⟩) =>
    ⟨Sym2.map (Sum.inr ∘ Sum.inl) e, by rcases e with ⟨u, v⟩; exact he⟩
  | Sum.inr (Sum.inr ⟨e, he⟩) =>
    ⟨Sym2.map (Sum.inr ∘ Sum.inr) e, by rcases e with ⟨u, v⟩; exact he⟩

private lemma edgeSetEmbed_bijective (tL tR : HSSBinTree) :
    Function.Bijective (edgeSetEmbed tL tR) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hv := congrArg Subtype.val h
    rcases x₁ with (⟨⟩ | ⟨⟩) | (⟨⟨e₁, h₁⟩⟩ | ⟨⟨e₁, h₁⟩⟩) <;>
      rcases x₂ with (⟨⟩ | ⟨⟩) | (⟨⟨e₂, h₂⟩⟩ | ⟨⟨e₂, h₂⟩⟩)
    · rfl
    · rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (Sum.inr.inj h2) (by rintro ⟨⟩)
      · exact absurd h1 (by rintro ⟨⟩)
    · rcases e₂ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by rintro ⟨⟩)
    · rcases e₂ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by rintro ⟨⟩)
    · rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (Sum.inr.inj h2) (by rintro ⟨⟩)
      · exact absurd h1 (by rintro ⟨⟩)
    · rfl
    · rcases e₂ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by rintro ⟨⟩)
    · rcases e₂ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by rintro ⟨⟩)
    · rcases e₁ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        first | exact absurd h1 (by rintro ⟨⟩) | exact absurd h2 (by rintro ⟨⟩)
    · rcases e₁ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        first | exact absurd h1 (by rintro ⟨⟩) | exact absurd h2 (by rintro ⟨⟩)
    · have hinj := Sym2.map.injective (α := tL.Node) (β := (branch tL tR).Node)
        (fun _ _ eqv ↦ Sum.inl.inj (Sum.inr.inj eqv))
      exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (hinj hv))
    · rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
      rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (Sum.inr.inj h1) (by rintro ⟨⟩)
    · rcases e₁ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        first | exact absurd h1 (by rintro ⟨⟩) | exact absurd h2 (by rintro ⟨⟩)
    · rcases e₁ with ⟨u, v⟩; rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        first | exact absurd h1 (by rintro ⟨⟩) | exact absurd h2 (by rintro ⟨⟩)
    · rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
      rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (Sum.inr.inj h1) (by rintro ⟨⟩)
    · have hinj := Sym2.map.injective (α := tR.Node) (β := (branch tL tR).Node)
        (fun _ _ eqv ↦ Sum.inr.inj (Sum.inr.inj eqv))
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hinj hv))
  · rcases e with ⟨u, v⟩; rw [SimpleGraph.mem_edgeSet, graph_adj_def] at he
    rcases u with ⟨⟩ | (uL | uR) <;> rcases v with ⟨⟩ | (vL | vR)
    · exact he.elim
    · obtain rfl : vL = tL.root := he; exact ⟨Sum.inl (Sum.inl ()), rfl⟩
    · obtain rfl : vR = tR.root := he; exact ⟨Sum.inl (Sum.inr ()), rfl⟩
    · obtain rfl : uL = tL.root := he; exact ⟨Sum.inl (Sum.inl ()), Subtype.ext Sym2.eq_swap⟩
    · exact ⟨Sum.inr (Sum.inl ⟨s(uL, vL), he⟩), rfl⟩
    · exact he.elim
    · obtain rfl : uR = tR.root := he; exact ⟨Sum.inl (Sum.inr ()), Subtype.ext Sym2.eq_swap⟩
    · exact he.elim
    · exact ⟨Sum.inr (Sum.inr ⟨s(uR, vR), he⟩), rfl⟩

private lemma card_edgeSet_add_one : ∀ (t : HSSBinTree),
    Nat.card t.graph.edgeSet + 1 = Nat.card t.Node
  | .leaf => by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hemp : Fintype.card leaf.graph.edgeSet = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨e, h⟩ ↦ by rcases e with ⟨_, _⟩; exact h⟩
    rw [hemp]; decide
  | .branch tL tR => by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard := Fintype.card_of_bijective (edgeSetEmbed_bijective tL tR)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at hcard
    have hL := card_edgeSet_add_one tL
    have hR := card_edgeSet_add_one tR
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hL hR
    change Fintype.card (branch tL tR).graph.edgeSet + 1 =
      Fintype.card (Unit ⊕ (tL.Node ⊕ tR.Node))
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]; omega

private lemma connected_graph : ∀ (t : HSSBinTree), t.graph.Connected
  | .leaf => by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨(), fun u ↦ by cases u; exact .rfl⟩
  | .branch tL tR => by
    have hL := connected_graph tL; have hR := connected_graph tR
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl (), fun v ↦ ?_⟩
    rcases v with ⟨⟩ | (vL | vR)
    · exact .rfl
    · exact (SimpleGraph.Adj.reachable (rfl : (branch tL tR).graph.Adj (Sum.inl ())
          (Sum.inr (Sum.inl tL.root)))).trans ((hL tL.root vL).map (graphLeftHom tL tR))
    · exact (SimpleGraph.Adj.reachable (rfl : (branch tL tR).graph.Adj (Sum.inl ())
          (Sum.inr (Sum.inr tR.root)))).trans ((hR tR.root vR).map (graphRightHom tL tR))

/-- Every binary cluster tree graph `t.graph` is a finite tree (`t.graph.IsTree`). -/
theorem isTree_graph (t : HSSBinTree) : t.graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨connected_graph t, card_edgeSet_add_one t⟩

/-- Extend leaf dimensions `m : t.Leaf → Type*` to `t.Node`, assigning `PEmpty` at internal
branch nodes. -/
def extDim.{u} : (t : HSSBinTree) → (t.Leaf → Type u) → t.Node → Type u
  | .leaf, m, () => m ()
  | .branch _ _, _, Sum.inl () => PEmpty
  | .branch tL _, m, Sum.inr (Sum.inl u) => tL.extDim (fun a ↦ m (Sum.inl a)) u
  | .branch _ tR, m, Sum.inr (Sum.inr v) => tR.extDim (fun b ↦ m (Sum.inr b)) v

/-- Canonical equivalence identifying `Σ a : t.Leaf, m a` with `Σ v : t.Node, t.extDim m v`. -/
def sigmaLeafEquiv.{u} : (t : HSSBinTree) → (m : t.Leaf → Type u) →
    (Σ a : t.Leaf, m a) ≃ (Σ v : t.Node, t.extDim m v)
  | .leaf, _ =>
    { toFun := fun p ↦ ⟨(), p.2⟩, invFun := fun p ↦ ⟨(), p.2⟩,
      left_inv := fun ⟨(), _⟩ ↦ rfl, right_inv := fun ⟨(), _⟩ ↦ rfl }
  | .branch tL tR, m =>
    let eL := tL.sigmaLeafEquiv (fun a ↦ m (Sum.inl a))
    let eR := tR.sigmaLeafEquiv (fun b ↦ m (Sum.inr b))
    { toFun := fun p ↦ match p with
        | ⟨Sum.inl a, x⟩ => ⟨Sum.inr (Sum.inl (eL ⟨a, x⟩).1), (eL ⟨a, x⟩).2⟩
        | ⟨Sum.inr b, x⟩ => ⟨Sum.inr (Sum.inr (eR ⟨b, x⟩).1), (eR ⟨b, x⟩).2⟩,
      invFun := fun p ↦ match p with
        | ⟨Sum.inl (), e⟩ => PEmpty.elim e
        | ⟨Sum.inr (Sum.inl u), x⟩ => ⟨Sum.inl (eL.symm ⟨u, x⟩).1, (eL.symm ⟨u, x⟩).2⟩
        | ⟨Sum.inr (Sum.inr v), x⟩ => ⟨Sum.inr (eR.symm ⟨v, x⟩).1, (eR.symm ⟨v, x⟩).2⟩,
      left_inv := fun p ↦ by
        rcases p with ⟨a | b, x⟩
        · dsimp only; have h := eL.left_inv ⟨a, x⟩
          rcases hq : eL.symm (eL ⟨a, x⟩) with ⟨a', x'⟩
          have heq : (⟨a', x'⟩ : Σ a' : tL.Leaf, m (Sum.inl a')) = ⟨a, x⟩ := hq ▸ h
          rcases heq with ⟨⟩; rfl
        · dsimp only; have h := eR.left_inv ⟨b, x⟩
          rcases hq : eR.symm (eR ⟨b, x⟩) with ⟨b', x'⟩
          have heq : (⟨b', x'⟩ : Σ b' : tR.Leaf, m (Sum.inr b')) = ⟨b, x⟩ := hq ▸ h
          rcases heq with ⟨⟩; rfl,
      right_inv := fun p ↦ by
        rcases p with ⟨⟨⟩ | (u | v), x⟩
        · exact PEmpty.elim x
        · dsimp only; have h := eL.right_inv ⟨u, x⟩
          rcases hq : eL (eL.symm ⟨u, x⟩) with ⟨u', x'⟩
          have heq : (⟨u', x'⟩ : Σ u' : tL.Node, tL.extDim (fun a ↦ m (Sum.inl a)) u') =
              ⟨u, x⟩ := hq ▸ h
          rcases heq with ⟨⟩; rfl
        · dsimp only; have h := eR.right_inv ⟨v, x⟩
          rcases hq : eR (eR.symm ⟨v, x⟩) with ⟨v', x'⟩
          have heq : (⟨v', x'⟩ : Σ v' : tR.Node, tR.extDim (fun b ↦ m (Sum.inr b)) v') =
              ⟨v, x⟩ := hq ▸ h
          rcases heq with ⟨⟩; rfl }

@[simp, grind =] theorem sigmaLeafEquiv_apply_leaf.{u} :
    ∀ (t : HSSBinTree) (m : t.Leaf → Type u) (a : t.Leaf) (x : m a),
      (t.sigmaLeafEquiv m ⟨a, x⟩).1 = t.leafNode a
  | .leaf, _, (), _ => rfl
  | .branch tL _, m, Sum.inl a, x =>
    congrArg (fun u ↦ Sum.inr (Sum.inl u))
      (sigmaLeafEquiv_apply_leaf tL (fun a' ↦ m (Sum.inl a')) a x)
  | .branch _ tR, m, Sum.inr b, x =>
    congrArg (fun v ↦ Sum.inr (Sum.inr v))
      (sigmaLeafEquiv_apply_leaf tR (fun b' ↦ m (Sum.inr b')) b x)

/-- Non-root child edges of `t : HSSBinTree`. -/
def ChildEdge : HSSBinTree → Type
  | .leaf => Empty
  | .branch tL tR => (Unit ⊕ Unit) ⊕ (tL.ChildEdge ⊕ tR.ChildEdge)

instance instFintypeChildEdge (t : HSSBinTree) : Fintype t.ChildEdge := match t with
  | .leaf => inferInstanceAs (Fintype Empty)
  | .branch tL tR => @instFintypeSum _ _ (inferInstanceAs (Fintype (Unit ⊕ Unit)))
      (@instFintypeSum _ _ (instFintypeChildEdge tL) (instFintypeChildEdge tR))

instance instDecidableEqChildEdge (t : HSSBinTree) : DecidableEq t.ChildEdge := match t with
  | .leaf => inferInstanceAs (DecidableEq Empty)
  | .branch tL tR => @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Unit ⊕ Unit)))
      (@instDecidableEqSum _ _ (instDecidableEqChildEdge tL) (instDecidableEqChildEdge tR))

/-- Target child node in `t.Node` of a child edge `e : t.ChildEdge`. -/
def childNode : (t : HSSBinTree) → t.ChildEdge → t.Node
  | .leaf, e => Empty.elim e
  | .branch tL _, Sum.inl (Sum.inl ()) => Sum.inr (Sum.inl tL.root)
  | .branch _ tR, Sum.inl (Sum.inr ()) => Sum.inr (Sum.inr tR.root)
  | .branch tL _, Sum.inr (Sum.inl e) => Sum.inr (Sum.inl (tL.childNode e))
  | .branch _ tR, Sum.inr (Sum.inr e) => Sum.inr (Sum.inr (tR.childNode e))

/-- Parent node in `t.Node` of a child edge `e : t.ChildEdge`. -/
def parentNode : (t : HSSBinTree) → t.ChildEdge → t.Node
  | .leaf, e => Empty.elim e
  | .branch _ _, Sum.inl _ => Sum.inl ()
  | .branch tL _, Sum.inr (Sum.inl e) => Sum.inr (Sum.inl (tL.parentNode e))
  | .branch _ tR, Sum.inr (Sum.inr e) => Sum.inr (Sum.inr (tR.parentNode e))

lemma adj_childNode_parentNode :
    ∀ (t : HSSBinTree) (e : t.ChildEdge), t.Adj (t.childNode e) (t.parentNode e)
  | .leaf, e => Empty.elim e
  | .branch _ _, Sum.inl (Sum.inl ()) => rfl
  | .branch _ _, Sum.inl (Sum.inr ()) => rfl
  | .branch tL _, Sum.inr (Sum.inl e) => adj_childNode_parentNode tL e
  | .branch _ tR, Sum.inr (Sum.inr e) => adj_childNode_parentNode tR e

/-- Upward dart `(child, parent)` in `t.graph` associated with `e : t.ChildEdge`. -/
def upDart (t : HSSBinTree) (e : t.ChildEdge) : t.graph.Dart :=
  ⟨(t.childNode e, t.parentNode e), t.adj_childNode_parentNode e⟩

/-- Downward dart `(parent, child)` in `t.graph` associated with `e : t.ChildEdge`. -/
def downDart (t : HSSBinTree) (e : t.ChildEdge) : t.graph.Dart :=
  (t.upDart e).symm

/-- Dart rank profile on `t.graph` induced by upward/downward child-edge rank profiles. -/
def dartRankProfile : (t : HSSBinTree) →
    (t.ChildEdge → ℕ) → (t.ChildEdge → ℕ) → t.graph.Dart → ℕ
  | .leaf, _, _, d => absurd d.adj (adj_irrefl .leaf d.fst)
  | .branch tL tR, ρUp, ρDown, ⟨(u, v), hadj⟩ =>
    match u, v, hadj with
    | Sum.inl (), Sum.inr (Sum.inl _), _ => ρDown (Sum.inl (Sum.inl ()))
    | Sum.inl (), Sum.inr (Sum.inr _), _ => ρDown (Sum.inl (Sum.inr ()))
    | Sum.inr (Sum.inl _), Sum.inl (), _ => ρUp (Sum.inl (Sum.inl ()))
    | Sum.inr (Sum.inr _), Sum.inl (), _ => ρUp (Sum.inl (Sum.inr ()))
    | Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL), h =>
      tL.dartRankProfile (fun e ↦ ρUp (Sum.inr (Sum.inl e)))
        (fun e ↦ ρDown (Sum.inr (Sum.inl e))) ⟨(uL, vL), h⟩
    | Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR), h =>
      tR.dartRankProfile (fun e ↦ ρUp (Sum.inr (Sum.inr e)))
        (fun e ↦ ρDown (Sum.inr (Sum.inr e))) ⟨(uR, vR), h⟩

@[simp, grind =] theorem dartRankProfile_upDart : ∀ (t : HSSBinTree)
    (ρUp ρDown : t.ChildEdge → ℕ) (e : t.ChildEdge),
    t.dartRankProfile ρUp ρDown (t.upDart e) = ρUp e
  | .leaf, _, _, e => Empty.elim e
  | .branch _ _, _, _, Sum.inl (Sum.inl ()) => rfl
  | .branch _ _, _, _, Sum.inl (Sum.inr ()) => rfl
  | .branch tL _, ρUp, ρDown, Sum.inr (Sum.inl e) =>
    tL.dartRankProfile_upDart (fun e' ↦ ρUp (Sum.inr (Sum.inl e')))
      (fun e' ↦ ρDown (Sum.inr (Sum.inl e'))) e
  | .branch _ tR, ρUp, ρDown, Sum.inr (Sum.inr e) =>
    tR.dartRankProfile_upDart (fun e' ↦ ρUp (Sum.inr (Sum.inr e')))
      (fun e' ↦ ρDown (Sum.inr (Sum.inr e'))) e

@[simp, grind =] theorem dartRankProfile_downDart : ∀ (t : HSSBinTree)
    (ρUp ρDown : t.ChildEdge → ℕ) (e : t.ChildEdge),
    t.dartRankProfile ρUp ρDown (t.downDart e) = ρDown e
  | .leaf, _, _, e => Empty.elim e
  | .branch _ _, _, _, Sum.inl (Sum.inl ()) => rfl
  | .branch _ _, _, _, Sum.inl (Sum.inr ()) => rfl
  | .branch tL _, ρUp, ρDown, Sum.inr (Sum.inl e) =>
    tL.dartRankProfile_downDart (fun e' ↦ ρUp (Sum.inr (Sum.inl e')))
      (fun e' ↦ ρDown (Sum.inr (Sum.inl e'))) e
  | .branch _ tR, ρUp, ρDown, Sum.inr (Sum.inr e) =>
    tR.dartRankProfile_downDart (fun e' ↦ ρUp (Sum.inr (Sum.inr e')))
      (fun e' ↦ ρDown (Sum.inr (Sum.inr e'))) e

end HSSBinTree

/-! ## Section 2. HSS Child Trees, Generators, and Tall/Wide Basis Matrices -/

/-- Leaf-edge operators `(Q^c_p, B^c_p)` and internal branch transition operators `(W, U, V)`
over binary cluster tree `t`, parameterized by upward/downward child-edge dimensions
`ρUp, ρDown : t.ChildEdge → ℕ`. -/
inductive HSSChildTree.{u₁, u₂, u₃} :
    (t : HSSBinTree) → (t.Leaf → Type u₁) → (t.Leaf → Type u₂) →
    ℕ → ℕ → (t.ChildEdge → ℕ) → (t.ChildEdge → ℕ) → Type u₃ →
    Type (max (u₁ + 1) (u₂ + 1) u₃ + 1)
  | leaf {m : HSSBinTree.leaf.Leaf → Type u₁} {n : HSSBinTree.leaf.Leaf → Type u₂}
      {rOut rIn : ℕ} {ρUp ρDown : HSSBinTree.leaf.ChildEdge → ℕ} {R : Type u₃}
      (diag : Matrix (m ()) (n ()) R)
      (leafQ : Matrix (m ()) (Fin rOut) R)
      (leafB : Matrix (Fin rIn) (n ()) R) :
      HSSChildTree .leaf m n rOut rIn ρUp ρDown R
  | branch {tL tR : HSSBinTree}
      {m : (HSSBinTree.branch tL tR).Leaf → Type u₁}
      {n : (HSSBinTree.branch tL tR).Leaf → Type u₂}
      {rOut rIn : ℕ} {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ} {R : Type u₃}
      (leftSub : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
        (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
        (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
      (rightSub : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
        (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
        (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
      (downWL : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin rOut) R)
      (downWR : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin rOut) R)
      (upUL : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
      (upUR : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
      (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ()))))
        (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
      (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ()))))
        (Fin (ρUp (Sum.inl (Sum.inl ())))) R) :
      HSSChildTree (.branch tL tR) m n rOut rIn ρUp ρDown R

/-- A *hierarchically semi-separable (HSS) generator* over a binary cluster tree `t` with rank
profiles `ρUp, ρDown : t.ChildEdge → ℕ`. -/
inductive HSSGenerator.{u₁, u₂, u₃} :
    (t : HSSBinTree) → (t.Leaf → Type u₁) → (t.Leaf → Type u₂) →
    (t.ChildEdge → ℕ) → (t.ChildEdge → ℕ) → Type u₃ → Type (max (u₁ + 1) (u₂ + 1) u₃ + 1)
  | leaf {m : HSSBinTree.leaf.Leaf → Type u₁} {n : HSSBinTree.leaf.Leaf → Type u₂}
      {ρUp ρDown : HSSBinTree.leaf.ChildEdge → ℕ} {R : Type u₃}
      (diag : Matrix (m ()) (n ()) R) :
      HSSGenerator .leaf m n ρUp ρDown R
  | branch {tL tR : HSSBinTree}
      {m : (HSSBinTree.branch tL tR).Leaf → Type u₁}
      {n : (HSSBinTree.branch tL tR).Leaf → Type u₂}
      {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ} {R : Type u₃}
      (leftSub : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
        (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
        (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
      (rightSub : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
        (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
        (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
      (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ()))))
        (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
      (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ()))))
        (Fin (ρUp (Sum.inl (Sum.inl ())))) R) :
      HSSGenerator (.branch tL tR) m n ρUp ρDown R

namespace HSSChildTree

/-- Forget the top-level interface operators of an `HSSChildTree` to obtain an `HSSGenerator`. -/
def toHSSGenerator : ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ} {R : Type*},
    HSSChildTree t m n rOut rIn ρUp ρDown R → HSSGenerator t m n ρUp ρDown R
  | .leaf, _, _, _, _, _, _, _, .leaf diag _ _ => .leaf diag
  | .branch _ _, _, _, _, _, _, _, _, .branch l r _ _ _ _ vLR vRL => .branch l r vLR vRL

/-- Recursive tall column-basis matrix `\mathcal{Q}^c_p` for an `HSSChildTree` subtree. -/
def tallQ {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R → Matrix (Σ a : t.Leaf, m a) (Fin rOut) R
  | .leaf, _, _, _, _, _, _, .leaf _ q _ => Matrix.of fun ⟨(), r⟩ c ↦ q r c
  | .branch _ _, _, _, _, _, _, _, .branch l r wL wR _ _ _ _ =>
    Matrix.of fun ⟨a, row⟩ col ↦ match a with
      | Sum.inl aL => (l.tallQ * wL) ⟨aL, row⟩ col
      | Sum.inr aR => (r.tallQ * wR) ⟨aR, row⟩ col

/-- Recursive wide row-basis matrix `\mathcal{B}^c_p` for an `HSSChildTree` subtree. -/
def wideB {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R → Matrix (Fin rIn) (Σ b : t.Leaf, n b) R
  | .leaf, _, _, _, _, _, _, .leaf _ _ b => Matrix.of fun r ⟨(), c⟩ ↦ b r c
  | .branch _ _, _, _, _, _, _, _, .branch l r _ _ uL uR _ _ =>
    Matrix.of fun row ⟨b, col⟩ ↦ match b with
      | Sum.inl bL => (uL * l.wideB) row ⟨bL, col⟩
      | Sum.inr bR => (uR * r.wideB) row ⟨bR, col⟩

@[simp] theorem tallQ_leaf {R : Type*} [Semiring R] {m : HSSBinTree.leaf.Leaf → Type*}
    {n : HSSBinTree.leaf.Leaf → Type*} {rOut rIn : ℕ}
    {ρUp ρDown : HSSBinTree.leaf.ChildEdge → ℕ}
    (d : Matrix (m ()) (n ()) R) (q : Matrix (m ()) (Fin rOut) R) (b : Matrix (Fin rIn) (n ()) R)
    (r : m ()) (c : Fin rOut) :
    (HSSChildTree.leaf (ρUp := ρUp) (ρDown := ρDown) d q b).tallQ ⟨(), r⟩ c = q r c := rfl

@[simp] theorem tallQ_branch_inl {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {rOut rIn : ℕ} {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (wL : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin rOut) R)
    (wR : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin rOut) R)
    (uL : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (uR : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aL : tL.Leaf) (x : m (Sum.inl aL)) (c : Fin rOut) :
    (HSSChildTree.branch l r wL wR uL uR vLR vRL).tallQ ⟨Sum.inl aL, x⟩ c =
      (l.tallQ * wL) ⟨aL, x⟩ c := rfl

@[simp] theorem tallQ_branch_inr {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {rOut rIn : ℕ} {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (wL : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin rOut) R)
    (wR : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin rOut) R)
    (uL : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (uR : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aR : tR.Leaf) (x : m (Sum.inr aR)) (c : Fin rOut) :
    (HSSChildTree.branch l r wL wR uL uR vLR vRL).tallQ ⟨Sum.inr aR, x⟩ c =
      (r.tallQ * wR) ⟨aR, x⟩ c := rfl

@[simp] theorem wideB_leaf {R : Type*} [Semiring R] {m : HSSBinTree.leaf.Leaf → Type*}
    {n : HSSBinTree.leaf.Leaf → Type*} {rOut rIn : ℕ}
    {ρUp ρDown : HSSBinTree.leaf.ChildEdge → ℕ}
    (d : Matrix (m ()) (n ()) R) (q : Matrix (m ()) (Fin rOut) R) (b : Matrix (Fin rIn) (n ()) R)
    (r : Fin rIn) (c : n ()) :
    (HSSChildTree.leaf (ρUp := ρUp) (ρDown := ρDown) d q b).wideB r ⟨(), c⟩ = b r c := rfl

@[simp] theorem wideB_branch_inl {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {rOut rIn : ℕ} {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (wL : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin rOut) R)
    (wR : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin rOut) R)
    (uL : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (uR : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (r₀ : Fin rIn) (bL : tL.Leaf) (y : n (Sum.inl bL)) :
    (HSSChildTree.branch l r wL wR uL uR vLR vRL).wideB r₀ ⟨Sum.inl bL, y⟩ =
      (uL * l.wideB) r₀ ⟨bL, y⟩ := rfl

@[simp] theorem wideB_branch_inr {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {rOut rIn : ℕ} {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (wL : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin rOut) R)
    (wR : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin rOut) R)
    (uL : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (uR : Matrix (Fin rIn) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (r₀ : Fin rIn) (bR : tR.Leaf) (y : n (Sum.inr bR)) :
    (HSSChildTree.branch l r wL wR uL uR vLR vRL).wideB r₀ ⟨Sum.inr bR, y⟩ =
      (uR * r.wideB) r₀ ⟨bR, y⟩ := rfl

end HSSChildTree

namespace HSSGenerator

/-- The hierarchically semi-separable (HSS) matrix realized by an `HSSGenerator` over `t`. -/
def toMatrix {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρUp ρDown : t.ChildEdge → ℕ},
      HSSGenerator t m n ρUp ρDown R → Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) R
  | .leaf, _, _, _, _, .leaf d => Matrix.of fun ⟨(), r⟩ ⟨(), c⟩ ↦ d r c
  | .branch _ _, _, _, _, _, .branch l r vLR vRL =>
    Matrix.of fun ⟨a, row⟩ ⟨b, col⟩ ↦ match a, b with
      | Sum.inl aL, Sum.inl bL => l.toHSSGenerator.toMatrix ⟨aL, row⟩ ⟨bL, col⟩
      | Sum.inl aL, Sum.inr bR => (l.tallQ * vLR * r.wideB) ⟨aL, row⟩ ⟨bR, col⟩
      | Sum.inr aR, Sum.inl bL => (r.tallQ * vRL * l.wideB) ⟨aR, row⟩ ⟨bL, col⟩
      | Sum.inr aR, Sum.inr bR => r.toHSSGenerator.toMatrix ⟨aR, row⟩ ⟨bR, col⟩

@[simp] theorem toMatrix_leaf {R : Type*} [Semiring R] {m : HSSBinTree.leaf.Leaf → Type*}
    {n : HSSBinTree.leaf.Leaf → Type*} {ρUp ρDown : HSSBinTree.leaf.ChildEdge → ℕ}
    (d : Matrix (m ()) (n ()) R) (x : m ()) (y : n ()) :
    (HSSGenerator.leaf (ρUp := ρUp) (ρDown := ρDown) d).toMatrix ⟨(), x⟩ ⟨(), y⟩ = d x y := rfl

@[simp] theorem toMatrix_branch_inl_inl {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aL bL : tL.Leaf) (row : m (Sum.inl aL)) (col : n (Sum.inl bL)) :
    (HSSGenerator.branch l r vLR vRL).toMatrix ⟨Sum.inl aL, row⟩ ⟨Sum.inl bL, col⟩ =
      l.toHSSGenerator.toMatrix ⟨aL, row⟩ ⟨bL, col⟩ := rfl

@[simp] theorem toMatrix_branch_inl_inr {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aL : tL.Leaf) (bR : tR.Leaf) (row : m (Sum.inl aL)) (col : n (Sum.inr bR)) :
    (HSSGenerator.branch l r vLR vRL).toMatrix ⟨Sum.inl aL, row⟩ ⟨Sum.inr bR, col⟩ =
      (l.tallQ * vLR * r.wideB) ⟨aL, row⟩ ⟨bR, col⟩ := rfl

@[simp] theorem toMatrix_branch_inr_inl {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aR : tR.Leaf) (bL : tL.Leaf) (row : m (Sum.inr aR)) (col : n (Sum.inl bL)) :
    (HSSGenerator.branch l r vLR vRL).toMatrix ⟨Sum.inr aR, row⟩ ⟨Sum.inl bL, col⟩ =
      (r.tallQ * vRL * l.wideB) ⟨aR, row⟩ ⟨bL, col⟩ := rfl

@[simp] theorem toMatrix_branch_inr_inr {R : Type*} [Semiring R] {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    (aR bR : tR.Leaf) (row : m (Sum.inr aR)) (col : n (Sum.inr bR)) :
    (HSSGenerator.branch l r vLR vRL).toMatrix ⟨Sum.inr aR, row⟩ ⟨Sum.inr bR, col⟩ =
      r.toHSSGenerator.toMatrix ⟨aR, row⟩ ⟨bR, col⟩ := rfl

end HSSGenerator

/-! ## Section 3. Binary-Tree TSS Unification, Rank-Profile Equivalence, and Witnesses -/

section HSSTSSEquivalence

/-- Restriction of a `TSSGenerator` on `(branch tL tR).graph` to the left child subtree `tL`. -/
def TSSGenerator.restrictLeft {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    TSSGenerator tL.graph (tL.extDim (fun a ↦ m (Sum.inl a)))
      (tL.extDim (fun a ↦ n (Sum.inl a)))
      (fun d ↦ σ ⟨(Sum.inr (Sum.inl d.fst), Sum.inr (Sum.inl d.snd)), d.adj⟩) R where
  diag v := S.diag (Sum.inr (Sum.inl v))
  inp d := S.inp ⟨(Sum.inr (Sum.inl d.fst), Sum.inr (Sum.inl d.snd)), d.adj⟩
  trans d_out d_in h :=
    S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)), d_out.adj⟩
      ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
      (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h)
  out d := S.out ⟨(Sum.inr (Sum.inl d.fst), Sum.inr (Sum.inl d.snd)), d.adj⟩

/-- Restriction of a `TSSGenerator` on `(branch tL tR).graph` to the right child subtree `tR`. -/
def TSSGenerator.restrictRight {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    TSSGenerator tR.graph (tR.extDim (fun b ↦ m (Sum.inr b)))
      (tR.extDim (fun b ↦ n (Sum.inr b)))
      (fun d ↦ σ ⟨(Sum.inr (Sum.inr d.fst), Sum.inr (Sum.inr d.snd)), d.adj⟩) R where
  diag v := S.diag (Sum.inr (Sum.inr v))
  inp d := S.inp ⟨(Sum.inr (Sum.inr d.fst), Sum.inr (Sum.inr d.snd)), d.adj⟩
  trans d_out d_in h :=
    S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)), d_out.adj⟩
      ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
      (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h)
  out d := S.out ⟨(Sum.inr (Sum.inr d.fst), Sum.inr (Sum.inr d.snd)), d.adj⟩

/-- Extract leaf input operator `B` when `t` is `.leaf`, or zero matrix on empty internal node. -/
def HSSChildTree.rootInp {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R → Matrix (Fin rIn) (t.extDim n t.root) R
  | .leaf, _, _, _, _, _, _, .leaf _ _ leafB => leafB
  | .branch _ _, _, _, _, _, _, _, .branch _ _ _ _ _ _ _ _ => Matrix.of fun _ c ↦ PEmpty.elim c

/-- Extract leaf output operator `Q` when `t` is `.leaf`, or zero matrix on empty internal node. -/
def HSSChildTree.rootOut {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R → Matrix (t.extDim m t.root) (Fin rOut) R
  | .leaf, _, _, _, _, _, _, .leaf _ leafQ _ => leafQ
  | .branch _ _, _, _, _, _, _, _, .branch _ _ _ _ _ _ _ _ => Matrix.of fun r _ ↦ PEmpty.elim r

/-- Extract top downward transition `W` from `d_out : t.graph.Dart` with `d_out.fst = t.root`. -/
def HSSChildTree.rootDownTrans {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R →
      ∀ d_out : t.graph.Dart, d_out.fst = t.root →
        Matrix (Fin (t.dartRankProfile ρUp ρDown d_out)) (Fin rOut) R
  | .leaf, _, _, _, _, _, _, _, d, _ => absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst)
  | .branch _ _, _, _, _, _, _, _, .branch _ _ wL wR _ _ _ _, ⟨(u, v), hadj⟩, h =>
    match u, v, hadj, h with
    | Sum.inl (), Sum.inr (Sum.inl _), _, _ => wL
    | Sum.inl (), Sum.inr (Sum.inr _), _, _ => wR

/-- Extract top upward transition `U` into `d_in : t.graph.Dart` with `d_in.snd = t.root`. -/
def HSSChildTree.rootUpTrans {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ},
      HSSChildTree t m n rOut rIn ρUp ρDown R →
      ∀ d_in : t.graph.Dart, d_in.snd = t.root →
        Matrix (Fin rIn) (Fin (t.dartRankProfile ρUp ρDown d_in)) R
  | .leaf, _, _, _, _, _, _, _, d, _ => absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst)
  | .branch _ _, _, _, _, _, _, _, .branch _ _ _ _ uL uR _ _, ⟨(u, v), hadj⟩, h =>
    match u, v, hadj, h with
    | Sum.inr (Sum.inl _), Sum.inl (), _, _ => uL
    | Sum.inr (Sum.inr _), Sum.inl (), _, _ => uR

/-- Convert an `HSSGenerator` over `t` into a `TSSGenerator` on `t.graph` with empty internal
node dimensions `t.extDim m`, `t.extDim n`. -/
def HSSGenerator.toTSSGenerator {R : Type*} [Zero R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρUp ρDown : t.ChildEdge → ℕ},
      HSSGenerator t m n ρUp ρDown R →
      TSSGenerator t.graph (t.extDim m) (t.extDim n)
        (fun d ↦ Fin (t.dartRankProfile ρUp ρDown d)) R
  | .leaf, _, _, _, _, .leaf diag =>
    { diag := fun () ↦ diag,
      inp := fun d ↦ absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst),
      trans := fun d _ _ ↦ absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst),
      out := fun d ↦ absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst) }
  | .branch _ _, _, _, _, _, .branch l r vLR vRL =>
    let SL := l.toHSSGenerator.toTSSGenerator
    let SR := r.toHSSGenerator.toTSSGenerator
    { diag := fun v ↦ match v with
        | Sum.inl () => Matrix.of fun p _ ↦ PEmpty.elim p
        | Sum.inr (Sum.inl vL) => SL.diag vL
        | Sum.inr (Sum.inr vR) => SR.diag vR,
      inp := fun ⟨(u, v), hadj⟩ ↦ match u, v, hadj with
        | Sum.inl (), Sum.inr (Sum.inl _), _ => Matrix.of fun _ c ↦ PEmpty.elim c
        | Sum.inl (), Sum.inr (Sum.inr _), _ => Matrix.of fun _ c ↦ PEmpty.elim c
        | Sum.inr (Sum.inl _), Sum.inl (), h => (h : _ = _).symm ▸ l.rootInp
        | Sum.inr (Sum.inr _), Sum.inl (), h => (h : _ = _).symm ▸ r.rootInp
        | Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL), h => SL.inp ⟨(uL, vL), h⟩
        | Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR), h => SR.inp ⟨(uR, vR), h⟩,
      trans := fun d_out d_in hjoin ↦
        match d_out, d_in, hjoin with
        | ⟨(Sum.inl (), Sum.inr (Sum.inl _)), _⟩,
            ⟨(Sum.inr (Sum.inr _), Sum.inl ()), _⟩, _ => vLR
        | ⟨(Sum.inl (), Sum.inr (Sum.inr _)), _⟩,
            ⟨(Sum.inr (Sum.inl _), Sum.inl ()), _⟩, _ => vRL
        | ⟨(Sum.inl (), Sum.inr (Sum.inl _)), _⟩,
            ⟨(Sum.inr (Sum.inl _), Sum.inl ()), _⟩, _ => 0
        | ⟨(Sum.inl (), Sum.inr (Sum.inr _)), _⟩,
            ⟨(Sum.inr (Sum.inr _), Sum.inl ()), _⟩, _ => 0
        | ⟨(Sum.inr (Sum.inl _), Sum.inl ()), _⟩,
            ⟨(Sum.inl (), Sum.inr (Sum.inl _)), _⟩, _ => 0
        | ⟨(Sum.inr (Sum.inr _), Sum.inl ()), _⟩,
            ⟨(Sum.inl (), Sum.inr (Sum.inr _)), _⟩, _ => 0
        | ⟨(Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL)), h_out⟩,
            ⟨(Sum.inl (), Sum.inr (Sum.inl _)), h_in⟩, hj =>
          l.rootDownTrans ⟨(uL, vL), h_out⟩
            ((Sum.inl.inj (Sum.inr.inj hj)).symm.trans h_in)
        | ⟨(Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR)), h_out⟩,
            ⟨(Sum.inl (), Sum.inr (Sum.inr _)), h_in⟩, hj =>
          r.rootDownTrans ⟨(uR, vR), h_out⟩
            ((Sum.inr.inj (Sum.inr.inj hj)).symm.trans h_in)
        | ⟨(Sum.inr (Sum.inl _), Sum.inl ()), h_out⟩,
            ⟨(Sum.inr (Sum.inl uL'), Sum.inr (Sum.inl vL')), h_in⟩, hj =>
          l.rootUpTrans ⟨(uL', vL'), h_in⟩
            ((Sum.inl.inj (Sum.inr.inj hj)).trans h_out)
        | ⟨(Sum.inr (Sum.inr _), Sum.inl ()), h_out⟩,
            ⟨(Sum.inr (Sum.inr uR'), Sum.inr (Sum.inr vR')), h_in⟩, hj =>
          r.rootUpTrans ⟨(uR', vR'), h_in⟩
            ((Sum.inr.inj (Sum.inr.inj hj)).trans h_out)
        | ⟨(Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL)), h_out⟩,
            ⟨(Sum.inr (Sum.inl uL'), Sum.inr (Sum.inl vL')), h_in⟩, hj =>
          SL.trans ⟨(uL, vL), h_out⟩ ⟨(uL', vL'), h_in⟩ (Sum.inl.inj (Sum.inr.inj hj))
        | ⟨(Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR)), h_out⟩,
            ⟨(Sum.inr (Sum.inr uR'), Sum.inr (Sum.inr vR')), h_in⟩, hj =>
          SR.trans ⟨(uR, vR), h_out⟩ ⟨(uR', vR'), h_in⟩ (Sum.inr.inj (Sum.inr.inj hj)),
      out := fun ⟨(u, v), hadj⟩ ↦ match u, v, hadj with
        | Sum.inl (), Sum.inr (Sum.inl _), h => (h : _ = _).symm ▸ l.rootOut
        | Sum.inl (), Sum.inr (Sum.inr _), h => (h : _ = _).symm ▸ r.rootOut
        | Sum.inr (Sum.inl _), Sum.inl (), _ => Matrix.of fun p _ ↦ PEmpty.elim p
        | Sum.inr (Sum.inr _), Sum.inl (), _ => Matrix.of fun p _ ↦ PEmpty.elim p
        | Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL), h => SL.out ⟨(uL, vL), h⟩
        | Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR), h => SR.out ⟨(uR, vR), h⟩ }

/-- Convert a `TSSGenerator` on `t.graph` with empty internal node dimensions (and top-interface
maps) into an `HSSChildTree`. -/
def TSSGenerator.toHSSChildTree : ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    {ρ : t.graph.Dart → ℕ} {rOut rIn : ℕ} {R : Type*},
    TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R →
    (∀ d_out : t.graph.Dart, d_out.fst = t.root → Matrix (Fin (ρ d_out)) (Fin rOut) R) →
    (∀ d_in : t.graph.Dart, d_in.snd = t.root → Matrix (Fin rIn) (Fin (ρ d_in)) R) →
    Matrix (t.extDim m t.root) (Fin rOut) R → Matrix (Fin rIn) (t.extDim n t.root) R →
    HSSChildTree t m n rOut rIn (fun e ↦ ρ (t.upDart e)) (fun e ↦ ρ (t.downDart e)) R
  | .leaf, _, _, _, _, _, _, S, _, _, q, b => .leaf (S.diag ()) q b
  | .branch tL tR, _, _, _, _, _, _, S, wFun, uFun, _, _ =>
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    let lSub := S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ dDownL (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h).symm)
      (fun d_in h ↦ S.trans dUpL ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h))
      (S.out dDownL) (S.inp dUpL)
    let rSub := S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ dDownR (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h).symm)
      (fun d_in h ↦ S.trans dUpR ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h))
      (S.out dDownR) (S.inp dUpR)
    .branch lSub rSub (wFun dDownL rfl) (wFun dDownR rfl) (uFun dUpL rfl) (uFun dUpR rfl)
      (S.trans dDownL dUpR rfl) (S.trans dDownR dUpL rfl)

/-- Convert any `TSSGenerator` on `t.graph` with empty internal node dimensions into an
`HSSGenerator`. -/
def TSSGenerator.toHSSGenerator : ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    {ρ : t.graph.Dart → ℕ} {R : Type*},
    TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R →
    HSSGenerator t m n (fun e ↦ ρ (t.upDart e)) (fun e ↦ ρ (t.downDart e)) R
  | .leaf, _, _, _, _, S => .leaf (S.diag ())
  | .branch tL tR, _, _, _, _, S =>
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    let lSub := S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ dDownL (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h).symm)
      (fun d_in h ↦ S.trans dUpL ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h))
      (S.out dDownL) (S.inp dUpL)
    let rSub := S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ dDownR (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h).symm)
      (fun d_in h ↦ S.trans dUpR ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h))
      (S.out dDownR) (S.inp dUpR)
    .branch lSub rSub (S.trans dDownL dUpR rfl) (S.trans dDownR dUpL rfl)

end HSSTSSEquivalence

end Papers.arxiv_2402_13381
