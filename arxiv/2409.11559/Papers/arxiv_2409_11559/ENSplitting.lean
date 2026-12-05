module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.OutPairs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Simplifications

/-!
# Decorated Trees: Edge-Cut Branches and Eisenbud–Neumann Splitting

This module formalizes the parameterized edge-cut branch construction `DecoratedTree.cutBranch` and
the Eisenbud–Neumann splitting (`ENSpl`) of a decorated tree along an edge, together with its
degree, type, and the behavior of cell multiplicities $N_x$, arrow GCD invariants $F(\alpha)$,
global multiplicity $M(\mathcal{T})$, and $F(\mathcal{T})$ under standard Lean axioms, following
Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.CutVert`, `DecoratedTree.CutArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.liftCutCell`, `DecoratedTree.cutAnchor`,
  `Papers.arxiv_2409_11559.DecoratedTree.cutBranch`: connected component vertex/arrow subtypes on
  the `x₁`-side of an edge `{x₁, x₂}` and the decorated tree obtained by attaching one new arrow
  decorated by `s : ℤ` to `x₁` with endpoint decorations `q({x₁, x₂}, x₁)` and `1`.
* `Papers.arxiv_2409_11559.DecoratedTree.card_cutVert_lt`: strict vertex-count bound
  `Fintype.card (T.CutVert x₁ (.inl v₂)) < Fintype.card V` when `x₂ = .inl v₂` is a vertex.
* `Papers.arxiv_2409_11559.DecoratedTree.enSplitLeft`, `DecoratedTree.enSplitRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.enSplitDegree`, `DecoratedTree.enSplitType`: left and
  right trees, degree, and type of the Eisenbud–Neumann splitting at an edge.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_enSplitLeft_liftCutCell`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowF_enSplitLeft_inl`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowF_enSplitLeft_inr`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_enSplitEdge`, `DecoratedTree.F_enSplitEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.modEq_M_add_F_enSplitEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.even_M_add_F_iff_enSplitEdge`: preservation of cell
  multiplicities and arrow invariants and the additive and parity formulas for $M$ and $F$ under
  edge EN-splitting.

## Source correspondence

* Connected component cut-branch construction — `DecoratedTree.CutVert`, `DecoratedTree.CutArrow`,
  `DecoratedTree.liftCutCell`, `DecoratedTree.cutAnchor`, `DecoratedTree.cutBranch`,
  `DecoratedTree.card_cutVert_lt`
* Eisenbud–Neumann splitting at an edge, degree, and type — `DecoratedTree.enSplitLeft`,
  `DecoratedTree.enSplitRight`, `DecoratedTree.enSplitDegree`, `DecoratedTree.enSplitType`,
  `DecoratedTree.enSplitType_mem`
* Invariant formulas for edge EN-splitting — `DecoratedTree.mult_enSplitLeft_liftCutCell`,
  `DecoratedTree.arrowF_enSplitLeft_inl`, `DecoratedTree.arrowF_enSplitLeft_inr`,
  `DecoratedTree.M_enSplitEdge`, `DecoratedTree.F_enSplitEdge`,
  `DecoratedTree.modEq_M_add_F_enSplitEdge`, `DecoratedTree.even_M_add_F_iff_enSplitEdge`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

section WalkAndFinsetHelpers

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h; induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem walk_map_injective {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (φ : G →g H) (hφ : Function.Injective φ) {x y : X} :
    Function.Injective (SimpleGraph.Walk.map φ : G.Walk x y → H.Walk (φ x) (φ y)) := by
  intro p q hpq; induction p with
  | nil => cases q <;> [rfl; simp at hpq]
  | @cons a b c hp p' ih =>
    cases q with
    | nil => simp at hpq
    | @cons _ b' _ hq q' =>
      obtain ⟨hb, hpq'⟩ := SimpleGraph.Walk.cons.inj hpq; cases hφ hb
      exact congrArg (SimpleGraph.Walk.cons hp) (ih (eq_of_heq hpq'))

private theorem mem_support_of_mem_edges_of_mem {X : Type*} {G : SimpleGraph X} {x y w : X}
    (p : G.Walk x y) {e : Sym2 X} (he : e ∈ p.edges) (hw : w ∈ e) : w ∈ p.support := by
  rw [← Sym2.other_spec hw] at he; exact p.fst_mem_support_of_mem_edges he

private theorem sum_eq_ite_add_sum_erase {α : Type*} [DecidableEq α] (S : Finset α)
    (x₀ : α) (g : α → ℤ) :
    ∑ y ∈ S, g y = (if x₀ ∈ S then g x₀ else 0) + ∑ y ∈ S.erase x₀, g y := by
  split_ifs with h
  · exact (Finset.add_sum_erase S g h).symm
  · rw [zero_add, Finset.erase_eq_of_notMem h]

end WalkAndFinsetHelpers

/-! ### Connected component geometry on the `x₁`-side of an edge -/

section CutComponent

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Along an edge `{x₁, x₂}`, `s(x₁, x₂)` is absent from `uniquePath x₁ u` if and only if `x₂` is
absent from the support of `uniquePath x₁ u`. -/
theorem notMem_edges_uniquePath_iff_notMem_support (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (u : V ⊕ A) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges ↔ x₂ ∉ (T.uniquePath x₁ u).support := by
  refine ⟨fun h ↦ ?_, fun h hm ↦ h ((T.uniquePath x₁ u).snd_mem_support_of_mem_edges hm)⟩
  rcases T.adj_uniquePath_dichotomy hadj u with ⟨_, _, h1, _⟩ | ⟨_, hx₂, _, _⟩
  · exact (h h1).elim
  · exact hx₂

/-- Along an edge `{x₁, x₂}`, `u` lies in the `x₁`-component of `T - {x₁, x₂}` if and only if
`u ∈ T.allOutCells x₂ s(x₁, x₂)`. -/
theorem notMem_edges_uniquePath_iff_mem_allOutCells (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (u : V ⊕ A) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges ↔ u ∈ T.allOutCells x₂ s(x₁, x₂) := by
  rw [T.mem_allOutCells]
  rcases T.adj_uniquePath_dichotomy hadj u with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · exact ⟨fun h ↦ (h h1).elim, fun h ↦ (h2 h).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- Exact complementation between the `x₁`-component and the `x₂`-component across `{x₁, x₂}`. -/
theorem notMem_edges_uniquePath_symm_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (u : V ⊕ A) :
    s(x₂, x₁) ∉ (T.uniquePath x₂ u).edges ↔ s(x₁, x₂) ∈ (T.uniquePath x₁ u).edges := by
  rw [Sym2.eq_swap]
  rcases T.adj_uniquePath_dichotomy hadj u with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  · exact ⟨fun h ↦ (h h2).elim, fun h ↦ (h1 h).elim⟩

private theorem mem_edges_adj_self (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : s(x₁, x₂) ∈ (T.uniquePath x₁ x₂).edges := by
  rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self

private theorem uniquePath_to_snd_of_notMem_edges (T : DecoratedTree V A) {x₁ x₂ u : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges) :
    T.uniquePath u x₂ = (T.uniquePath u x₁).append (.cons hadj .nil) := by
  rcases T.adj_uniquePath_dichotomy hadj u with ⟨_, _, h1, _⟩ | ⟨hwalk, _, _, _⟩
  · exact (hu h1).elim
  · simpa only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] using
      congrArg SimpleGraph.Walk.reverse hwalk

private theorem notMem_edges_of_mem_support_prefix (T : DecoratedTree V A) {x₁ x₂ y z : V ⊕ A}
    (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges) (hz : z ∈ (T.uniquePath x₁ y).support) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges := fun hm ↦
  hy (T.uniquePath_append_of_mem_support hz ▸
    SimpleGraph.Walk.edges_append _ _ ▸ List.mem_append_left _ hm)

private theorem notMem_edges_of_mem_support (T : DecoratedTree V A) {x₁ x₂ u w z : V ⊕ A}
    (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges) (hw : s(x₁, x₂) ∉ (T.uniquePath x₁ w).edges)
    (hz : z ∈ (T.uniquePath u w).support) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges := by
  classical
  let q := (T.uniquePath u x₁).append (T.uniquePath x₁ w)
  have hpath : T.uniquePath u w = q.toPath.1 := T.uniquePath_eq_of_isPath q.toPath.2
  rcases (SimpleGraph.Walk.mem_support_append_iff (T.uniquePath u x₁) (T.uniquePath x₁ w)).mp
      (SimpleGraph.Walk.support_toPath_subset_support q (hpath ▸ hz)) with hz₁ | hz₂
  · rw [← T.uniquePath_reverse x₁ u, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
    exact T.notMem_edges_of_mem_support_prefix hu hz₁
  · exact T.notMem_edges_of_mem_support_prefix hw hz₂

private theorem eq_endpoints_of_adj_of_notMem_edges (T : DecoratedTree V A) {x₁ x₂ u w : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges)
    (huw : T.graph.Adj u w) (hw : s(x₁, x₂) ∈ (T.uniquePath x₁ w).edges) :
    u = x₁ ∧ w = x₂ := by
  have hu_ne : u ≠ x₂ := fun h ↦ by subst h; exact hu (T.mem_edges_adj_self hadj)
  rcases T.adj_uniquePath_dichotomy huw x₁ with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
  · have hw_supp : w ∈ (T.uniquePath x₁ u).support := by
      rw [← T.uniquePath_reverse u x₁, hwalk, SimpleGraph.Walk.support_reverse,
        List.mem_reverse, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (T.uniquePath w x₁).start_mem_support
    exact (T.notMem_edges_of_mem_support_prefix hu hw_supp hw).elim
  · have hrev := congrArg SimpleGraph.Walk.reverse hwalk
    simp only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] at hrev
    rw [hrev, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at hw
    rcases hw with h1 | heq
    · exact (hu h1).elim
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (hu_ne rfl).elim

/-- Vertices of `T` in the connected component of `T - {x₁, x₂}` containing `x₁`. -/
@[expose] def CutVert (T : DecoratedTree V A) (x₁ x₂ : V ⊕ A) : Type u :=
  { v : V // s(x₁, x₂) ∉ (T.uniquePath x₁ (.inl v)).edges }

/-- Arrows of `T` in the connected component of `T - {x₁, x₂}` containing `x₁`. -/
@[expose] def CutArrow (T : DecoratedTree V A) (x₁ x₂ : V ⊕ A) : Type u :=
  { α : A // s(x₁, x₂) ∉ (T.uniquePath x₁ (.inr α)).edges }

noncomputable instance instFintypeCutVert (T : DecoratedTree V A) (x₁ x₂ : V ⊕ A) :
    Fintype (T.CutVert x₁ x₂) := by
  classical exact Subtype.fintype _

noncomputable instance instFintypeCutArrow (T : DecoratedTree V A) (x₁ x₂ : V ⊕ A) :
    Fintype (T.CutArrow x₁ x₂) := by
  classical exact Subtype.fintype _

/-- When `x₂ = .inl v₂` is a vertex, `v₂` is excluded from `T.CutVert x₁ (.inl v₂)`, so
`CutVert` has strictly fewer vertices than `V`. -/
theorem card_cutVert_lt (T : DecoratedTree V A) {x₁ : V ⊕ A} {v₂ : V}
    (hadj : T.graph.Adj x₁ (.inl v₂)) :
    Fintype.card (T.CutVert x₁ (.inl v₂)) < Fintype.card V := by
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := v₂) ?_
  rintro ⟨⟨w, hw⟩, heq⟩
  dsimp only at heq
  subst heq
  exact hw (T.mem_edges_adj_self hadj)

/-- Symmetric vertex-count bound for `T.CutVert x₂ (.inl v₁)` when `x₁ = .inl v₁` is a vertex. -/
theorem card_cutVert_symm_lt (T : DecoratedTree V A) {v₁ : V} {x₂ : V ⊕ A}
    (hadj : T.graph.Adj (.inl v₁) x₂) :
    Fintype.card (T.CutVert x₂ (.inl v₁)) < Fintype.card V :=
  T.card_cutVert_lt hadj.symm

/-- Lift a `0`-cell `x` on the `x₁`-side of `{x₁, x₂}` into the `0`-cell type of `cutBranch`. -/
@[expose] def liftCutCell (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} :
    ∀ x : V ⊕ A, s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges →
      T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)
  | .inl v, hv => .inl ⟨v, hv⟩
  | .inr α, hα => .inr (.inl ⟨α, hα⟩)

@[simp] theorem liftCutCell_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (v : V)
    (hv : s(x₁, x₂) ∉ (T.uniquePath x₁ (.inl v)).edges) :
    T.liftCutCell (.inl v) hv = .inl ⟨v, hv⟩ := rfl

@[simp] theorem liftCutCell_inr (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (α : A)
    (hα : s(x₁, x₂) ∉ (T.uniquePath x₁ (.inr α)).edges) :
    T.liftCutCell (.inr α) hα = .inr (.inl ⟨α, hα⟩) := rfl

@[simp] theorem liftCutCell_ne_new (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    T.liftCutCell x hx ≠ .inr (.inr ()) := by cases x <;> simp

/-- Lift `x₁` into the `0`-cell type of `cutBranch` as the anchor of the newly attached arrow. -/
@[expose] def cutAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (_hadj : T.graph.Adj x₁ x₂) :
    T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) :=
  T.liftCutCell x₁ (by simp)

theorem cutAnchor_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.cutAnchor hadj = T.liftCutCell x₁ (by simp) := rfl

@[simp] theorem cutAnchor_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.cutAnchor hadj ≠ .inr (.inr ()) :=
  T.liftCutCell_ne_new _

/-- Map `0`-cells of `cutBranch` into `V ⊕ A`, sending old `0`-cells to themselves and the new
arrow `.inr (.inr ())` to `x₂`. -/
@[expose] def cutCellToOrig (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (_hadj : T.graph.Adj x₁ x₂) :
    T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) → V ⊕ A
  | .inl v => .inl v.1
  | .inr (.inl α) => .inr α.1
  | .inr (.inr ()) => x₂

@[simp] theorem cutCellToOrig_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (v : T.CutVert x₁ x₂) :
    T.cutCellToOrig hadj (.inl v) = .inl v.1 := rfl

@[simp] theorem cutCellToOrig_inr_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    T.cutCellToOrig hadj (.inr (.inl α)) = .inr α.1 := rfl

@[simp] theorem cutCellToOrig_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.cutCellToOrig hadj (.inr (.inr ())) = x₂ := rfl

@[simp] theorem cutCellToOrig_liftCutCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    T.cutCellToOrig hadj (T.liftCutCell x hx) = x := by cases x <;> rfl

@[simp] theorem cutCellToOrig_cutAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.cutCellToOrig hadj (T.cutAnchor hadj) = x₁ :=
  T.cutCellToOrig_liftCutCell hadj _

private theorem notMem_edges_cutCellToOrig_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ (T.cutCellToOrig hadj a)).edges := by
  rcases a with v | (α | ⟨⟩)
  · exact v.2
  · exact α.2
  · exact (ha rfl).elim

theorem cutCellToOrig_injective (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    Function.Injective (T.cutCellToOrig hadj) := by
  have hm₀ := T.mem_edges_adj_self hadj
  intro a b heq
  rcases a with v₁ | (α₁ | ⟨⟩) <;> rcases b with v₂ | (α₂ | ⟨⟩) <;>
    dsimp only [cutCellToOrig] at heq
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq))
  · cases heq
  · exact (v₁.2 (by rw [heq]; exact hm₀)).elim
  · cases heq
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Sum.inr.inj heq))
  · exact (α₁.2 (by rw [heq]; exact hm₀)).elim
  · exact (v₂.2 (by rw [← heq]; exact hm₀)).elim
  · exact (α₂.2 (by rw [← heq]; exact hm₀)).elim
  · rfl

private theorem exists_cutCellToOrig_of_or (T : DecoratedTree V A) {x₁ x₂ z : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hz : s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges ∨ z = x₂) :
    ∃ c, T.cutCellToOrig hadj c = z := by
  rcases hz with hnot | rfl
  · exact ⟨T.liftCutCell z hnot, T.cutCellToOrig_liftCutCell hadj hnot⟩
  · exact ⟨.inr (.inr ()), rfl⟩

private theorem mem_support_old_to_new (T : DecoratedTree V A) {x₁ x₂ u z : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges)
    (hz : z ∈ (T.uniquePath u x₂).support) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges ∨ z = x₂ := by
  rw [T.uniquePath_to_snd_of_notMem_edges hadj hu] at hz
  rcases (SimpleGraph.Walk.mem_support_append_iff (T.uniquePath u x₁) (.cons hadj .nil)).mp hz
    with h1 | h2
  · exact Or.inl (T.notMem_edges_of_mem_support hu (by simp) h1)
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr rfl

private theorem exists_cutCellToOrig_of_mem_support (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    {z : V ⊕ A}
    (hz : z ∈ (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).support) :
    ∃ c, T.cutCellToOrig hadj c = z := by
  apply T.exists_cutCellToOrig_of_or hadj
  by_cases ha : a = .inr (.inr ()) <;> by_cases hb : b = .inr (.inr ())
  · subst ha hb
    rw [T.cutCellToOrig_new, T.uniquePath_self, SimpleGraph.Walk.support_nil] at hz
    exact Or.inr (List.mem_singleton.mp hz)
  · subst ha
    rw [T.cutCellToOrig_new, ← T.uniquePath_reverse, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hz
    exact T.mem_support_old_to_new hadj (T.notMem_edges_cutCellToOrig_of_ne_new hadj hb) hz
  · subst hb
    rw [T.cutCellToOrig_new] at hz
    exact T.mem_support_old_to_new hadj (T.notMem_edges_cutCellToOrig_of_ne_new hadj ha) hz
  · exact Or.inl (T.notMem_edges_of_mem_support
      (T.notMem_edges_cutCellToOrig_of_ne_new hadj ha)
      (T.notMem_edges_cutCellToOrig_of_ne_new hadj hb) hz)

/-! ### Construction and basic API of `cutBranch` -/

private theorem cutBranch_is_tree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    ∀ x y : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit),
      ∃! p : (T.graph.comap (T.cutCellToOrig hadj)).Walk x y, p.IsPath := by
  classical
  let ψ := T.cutCellToOrig hadj
  have hψ : Function.Injective ψ := T.cutCellToOrig_injective hadj
  have hlift : ∀ (u w : V ⊕ A) (q : T.graph.Walk u w),
      (∀ z ∈ q.support, ∃ c, ψ c = z) →
      ∀ a b, ψ a = u → ψ b = w → Nonempty ((T.graph.comap ψ).Walk a b) := by
    intro u w q
    induction q with
    | nil => intro _ a b ha hb; exact hψ (ha.trans hb.symm) ▸ ⟨.nil⟩
    | @cons u₀ m w₀ hm q ih =>
      intro hsupp a b ha hb; subst ha hb
      obtain ⟨c, hc⟩ := hsupp m
        (SimpleGraph.Walk.support_cons hm q ▸ List.mem_cons_of_mem _ q.start_mem_support)
      obtain ⟨q'⟩ := ih (fun z hz ↦ hsupp z
        (SimpleGraph.Walk.support_cons hm q ▸ List.mem_cons_of_mem _ hz)) c b hc rfl
      exact ⟨.cons (by change T.graph.Adj (ψ a) (ψ c); rwa [hc]) q'⟩
  intro a b
  obtain ⟨w'⟩ := hlift (ψ a) (ψ b) (T.uniquePath (ψ a) (ψ b))
    (fun _ hz ↦ T.exists_cutCellToOrig_of_mem_support hadj a b hz) a b rfl rfl
  refine ⟨w'.toPath.1, w'.toPath.2, fun q hq ↦ ?_⟩
  let emb := SimpleGraph.Embedding.comap ⟨ψ, hψ⟩ T.graph
  apply walk_map_injective emb.toHom hψ
  exact (T.uniquePath_eq_of_isPath (hq.map (f := emb.toHom) hψ)).symm.trans
    (T.uniquePath_eq_of_isPath (w'.toPath.2.map (f := emb.toHom) hψ))

private theorem exists_cutCellToOrig_of_adj_old (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) {z : V ⊕ A} (hz : T.graph.Adj (T.cutCellToOrig hadj a) z) :
    ∃ c, T.cutCellToOrig hadj c = z := by
  apply T.exists_cutCellToOrig_of_or hadj
  by_cases hnot : s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges
  · exact Or.inl hnot
  · rw [not_not] at hnot
    exact Or.inr (T.eq_endpoints_of_adj_of_notMem_edges hadj
      (T.notMem_edges_cutCellToOrig_of_ne_new hadj ha) hz hnot).2

private theorem comap_adj_new_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (c : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.graph.comap (T.cutCellToOrig hadj)).Adj (.inr (.inr ())) c ↔ c = T.cutAnchor hadj := by
  change T.graph.Adj x₂ (T.cutCellToOrig hadj c) ↔ c = T.cutAnchor hadj
  refine ⟨fun hc ↦ ?_, fun h ↦ by subst h; rw [T.cutCellToOrig_cutAnchor]; exact hadj.symm⟩
  by_cases hnew : c = .inr (.inr ())
  · subst hnew; exact (hc.ne rfl).elim
  · have heq := (T.eq_endpoints_of_adj_of_notMem_edges hadj
      (T.notMem_edges_cutCellToOrig_of_ne_new hadj hnew) hc.symm
      (T.mem_edges_adj_self hadj)).1
    exact T.cutCellToOrig_injective hadj (heq.trans (T.cutCellToOrig_cutAnchor hadj).symm)

private theorem cutBranch_arrow_valency_one (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (β : T.CutArrow x₁ x₂ ⊕ Unit) :
    Set.ncard ((T.graph.comap (T.cutCellToOrig hadj)).incidenceSet (.inr β)) = 1 := by
  classical
  let G' := T.graph.comap (T.cutCellToOrig hadj)
  rw [Set.ncard_congr' (G'.incidenceSetEquivNeighborSet (.inr β))]
  rcases β with α | ⟨⟩
  · have hnb : T.graph.neighborSet (.inr α.1) =
        (T.cutCellToOrig hadj) '' (G'.neighborSet (.inr (.inl α))) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, G', SimpleGraph.comap_adj,
        cutCellToOrig_inr_inl]
      refine ⟨fun hz ↦ ?_, fun ⟨c, hc, heq⟩ ↦ heq ▸ hc⟩
      obtain ⟨c, rfl⟩ := T.exists_cutCellToOrig_of_adj_old hadj (a := .inr (.inl α)) (by simp) hz
      exact ⟨c, hz, rfl⟩
    have hcard := T.valency_inr α.1
    rw [T.valency_eq_ncard_neighborSet, hnb,
      Set.ncard_image_of_injective _ (T.cutCellToOrig_injective hadj)] at hcard
    exact hcard
  · have hnb : G'.neighborSet (.inr (.inr ())) = {T.cutAnchor hadj} := by
      ext c
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, G', T.comap_adj_new_iff hadj]
    rw [hnb, Set.ncard_singleton]

/-- The edge-cut branch of `T` on the `x₁`-side of `hadj : T.graph.Adj x₁ x₂`, obtained by
retaining the `x₁`-component of `T - {x₁, x₂}` and attaching one new arrow `.inr (.inr ())`
decorated by `s` to `cutAnchor hadj` with endpoint decorations `T.adjDec hadj` near `cutAnchor`
and `1` near `.inr (.inr ())`. -/
noncomputable def cutBranch (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    DecoratedTree (T.CutVert x₁ x₂) (T.CutArrow x₁ x₂ ⊕ Unit) :=
  DecoratedTree.ofAdjDec (T.graph.comap (T.cutCellToOrig hadj)) (T.cutBranch_is_tree hadj)
    (T.cutBranch_arrow_valency_one hadj) (Sum.elim (fun α ↦ T.f α.1) (fun _ ↦ s))
    (fun a _ h ↦ match a with | .inl _ | .inr (.inl _) => T.adjDec h | .inr (.inr ()) => 1)
    (fun β _ h ↦ by rcases β with α | ⟨⟩ <;> [exact T.adjDec_inr h; rfl])
    (fun _ _ _ hy hz hyz ↦ T.gcd_adjDec_eq_one hy hz ((T.cutCellToOrig_injective hadj).ne hyz))

@[simp, grind =] theorem cutBranch_graph (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).graph = T.graph.comap (T.cutCellToOrig hadj) := by rfl

@[grind =] theorem cutBranch_adj_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.cutBranch hadj s).graph.Adj a b ↔
      T.graph.Adj (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b) := by rfl

theorem cutBranch_adj_liftCutCell_iff (T : DecoratedTree V A) {x₁ x₂ x y : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges) :
    (T.cutBranch hadj s).graph.Adj (T.liftCutCell x hx) (T.liftCutCell y hy) ↔
      T.graph.Adj x y := by simp

theorem cutBranch_adj_anchor_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).graph.Adj (T.cutAnchor hadj) (.inr (.inr ())) := by simpa using hadj

theorem cutBranch_adj_new_left_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.cutBranch hadj s).graph.Adj (.inr (.inr ())) b ↔ b = T.cutAnchor hadj :=
  T.comap_adj_new_iff hadj b

theorem cutBranch_adj_new_right_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.cutBranch hadj s).graph.Adj a (.inr (.inr ())) ↔ a = T.cutAnchor hadj := by
  rw [SimpleGraph.adj_comm, T.cutBranch_adj_new_left_iff]

@[simp, grind =] theorem cutBranch_f_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (α : T.CutArrow x₁ x₂) :
    (T.cutBranch hadj s).f (.inl α) = T.f α.1 := by rfl

@[simp, grind =] theorem cutBranch_f_inr (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (u : Unit) :
    (T.cutBranch hadj s).f (.inr u) = s := by rfl

theorem cutBranch_adjDec_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (h : (T.cutBranch hadj s).graph.Adj a b) :
    (T.cutBranch hadj s).adjDec h = T.adjDec ((T.cutBranch_adj_iff hadj s a b).mp h) := by
  have heq := ofAdjDec_adjDec (T.graph.comap (T.cutCellToOrig hadj)) (T.cutBranch_is_tree hadj)
    (T.cutBranch_arrow_valency_one hadj) (Sum.elim (fun α ↦ T.f α.1) (fun _ ↦ s))
    (fun a _ h ↦ match a with | .inl _ | .inr (.inl _) => T.adjDec h | .inr (.inr ()) => 1)
    (fun β _ h ↦ by rcases β with α | ⟨⟩ <;> [exact T.adjDec_inr h; rfl])
    (fun _ _ _ hy hz hyz ↦ T.gcd_adjDec_eq_one hy hz ((T.cutCellToOrig_injective hadj).ne hyz)) h
  refine heq.trans ?_
  rcases a with v | (α | ⟨⟩) <;> [rfl; rfl; exact (ha rfl).elim]

@[simp] theorem cutBranch_adjDec_liftCutCell (T : DecoratedTree V A) {x₁ x₂ x y : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges)
    (h : (T.cutBranch hadj s).graph.Adj (T.liftCutCell x hx) (T.liftCutCell y hy)) :
    (T.cutBranch hadj s).adjDec h =
      T.adjDec ((T.cutBranch_adj_liftCutCell_iff hadj s hx hy).mp h) := by
  rw [T.cutBranch_adjDec_of_ne_new hadj s (T.liftCutCell_ne_new hx) h]
  exact T.adjDec_congr (T.cutCellToOrig_liftCutCell hadj hx)
    (T.cutCellToOrig_liftCutCell hadj hy) _ _

@[simp] theorem cutBranch_adjDec_anchor_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).adjDec (T.cutBranch_adj_anchor_new hadj s) = T.adjDec hadj := by
  rw [T.cutBranch_adjDec_of_ne_new hadj s (T.cutAnchor_ne_new hadj)]
  exact T.adjDec_congr (T.cutCellToOrig_cutAnchor hadj) (T.cutCellToOrig_new hadj) _ _

theorem cutBranch_adjDec_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (h : (T.cutBranch hadj s).graph.Adj (.inr (.inr ())) b) :
    (T.cutBranch hadj s).adjDec h = 1 :=
  (T.cutBranch hadj s).adjDec_inr h

/-- Valency preservation at every old `0`-cell in `cutBranch` (including `cutAnchor`, where the
deleted edge `{x₁, x₂}` is replaced by `{cutAnchor, .inr (.inr ())}`). -/
theorem cutBranch_valency_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.cutBranch hadj s).valency a = T.valency (T.cutCellToOrig hadj a) := by
  rw [(T.cutBranch hadj s).valency_eq_ncard_neighborSet, T.valency_eq_ncard_neighborSet]
  have hnb : T.graph.neighborSet (T.cutCellToOrig hadj a) =
      (T.cutCellToOrig hadj) '' ((T.cutBranch hadj s).graph.neighborSet a) := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image, cutBranch_adj_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨c, hc, heq⟩ ↦ heq ▸ hc⟩
    obtain ⟨c, rfl⟩ := T.exists_cutCellToOrig_of_adj_old hadj ha hz
    exact ⟨c, hz, rfl⟩
  rw [hnb, Set.ncard_image_of_injective _ (T.cutCellToOrig_injective hadj)]

@[simp] theorem cutBranch_valency_liftCutCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    (T.cutBranch hadj s).valency (T.liftCutCell x hx) = T.valency x := by
  rw [T.cutBranch_valency_of_ne_new hadj s (T.liftCutCell_ne_new hx),
    T.cutCellToOrig_liftCutCell]

@[simp] theorem cutBranch_valency_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).valency (T.cutAnchor hadj) = T.valency x₁ :=
  T.cutBranch_valency_liftCutCell hadj s _

theorem cutBranch_valency_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).valency (.inr (.inr ())) = 1 :=
  (T.cutBranch hadj s).valency_inr (.inr ())

/-- Graph homomorphism mapping `(T.cutBranch hadj s).graph` into `T.graph` via `cutCellToOrig`. -/
@[expose] def cutBranchHom (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) : (T.cutBranch hadj s).graph →g T.graph :=
  ⟨T.cutCellToOrig hadj, fun {a b} h ↦ (T.cutBranch_adj_iff hadj s a b).mp h⟩

@[simp] theorem cutBranchHom_apply (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    T.cutBranchHom hadj s a = T.cutCellToOrig hadj a := rfl

theorem cutBranchHom_coe (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranchHom hadj s :
      T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) → V ⊕ A) = T.cutCellToOrig hadj := rfl

private theorem cutBranch_uniquePath_map_hom (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).map (T.cutBranchHom hadj s) =
      T.uniquePath (T.cutBranchHom hadj s a) (T.cutBranchHom hadj s b) :=
  (T.uniquePath_eq_of_isPath (((T.cutBranch hadj s).uniquePath_isPath a b).map
    (f := T.cutBranchHom hadj s) (T.cutCellToOrig_injective hadj))).symm

/-- Every unique path in `cutBranch` maps under `cutBranchHom` to the corresponding `uniquePath`
in `T`. -/
theorem cutBranch_uniquePath_map (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).map (T.cutBranchHom hadj s) =
      T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b) :=
  T.cutBranch_uniquePath_map_hom hadj s a b

private theorem cutBranch_uniquePath_edges (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).edges.map (Sym2.map (T.cutCellToOrig hadj)) =
      (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).edges := by
  have h := congrArg SimpleGraph.Walk.edges (T.cutBranch_uniquePath_map_hom hadj s a b)
  rwa [SimpleGraph.Walk.edges_map, cutBranchHom_coe] at h

private theorem cutBranch_uniquePath_support (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).support.map (T.cutCellToOrig hadj) =
      (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).support := by
  have h := congrArg SimpleGraph.Walk.support (T.cutBranch_uniquePath_map_hom hadj s a b)
  rwa [SimpleGraph.Walk.support_map, cutBranchHom_coe] at h

private theorem cutBranch_uniquePath_length (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).length =
      (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).length := by
  have h := congrArg SimpleGraph.Walk.length (T.cutBranch_uniquePath_map_hom hadj s a b)
  rwa [SimpleGraph.Walk.length_map, cutBranchHom_apply, cutBranchHom_apply] at h

private theorem cutBranch_uniquePath_getVert (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) (i : ℕ) :
    T.cutCellToOrig hadj (((T.cutBranch hadj s).uniquePath a b).getVert i) =
      (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).getVert i := by
  have h := congrArg (fun w ↦ SimpleGraph.Walk.getVert w i)
    (T.cutBranch_uniquePath_map_hom hadj s a b)
  rwa [SimpleGraph.Walk.getVert_map, cutBranchHom_apply, cutBranchHom_apply, cutBranchHom_apply]
    at h

/-- For every old `0`-cell `a` in `cutBranch`, the unique path to `.inr (.inr ())` decomposes as
the unique path to `cutAnchor` followed by the new edge. -/
theorem cutBranch_uniquePath_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.cutBranch hadj s).uniquePath a (.inr (.inr ())) =
      ((T.cutBranch hadj s).uniquePath a (T.cutAnchor hadj)).append
        (.cons (T.cutBranch_adj_anchor_new hadj s) .nil) := by
  apply walk_map_injective (T.cutBranchHom hadj s) (T.cutCellToOrig_injective hadj)
  rw [T.cutBranch_uniquePath_map_hom, SimpleGraph.Walk.map_append,
    T.cutBranch_uniquePath_map_hom, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.map_nil]
  have hpath := T.uniquePath_to_snd_of_notMem_edges hadj
    (T.notMem_edges_cutCellToOrig_of_ne_new hadj ha)
  rcases x₁ with v₁ | α₁ <;> exact hpath

@[simp] theorem cutBranch_arrowNeighbor_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).arrowNeighbor (.inr ()) = T.cutAnchor hadj :=
  ((T.cutBranch hadj s).adj_inr_iff.mp (T.cutBranch_adj_anchor_new hadj s).symm).symm

@[simp] theorem cutBranch_arrowEdge_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).arrowEdge (.inr ()) = s(.inr (.inr ()), T.cutAnchor hadj) := by
  rw [(T.cutBranch hadj s).arrowEdge_def, T.cutBranch_arrowNeighbor_new]

/-! ### Path weights, multiplicities, and directional sums in `cutBranch` -/

theorem cutBranch_adjBigQ_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (h : (T.cutBranch hadj s).graph.Adj a b) :
    (T.cutBranch hadj s).adjBigQ h =
      T.adjBigQ ((T.cutBranch_adj_iff hadj s a b).mp h) := by
  classical
  rw [(T.cutBranch hadj s).adjBigQ_def, T.adjBigQ_def]
  refine Finset.prod_bij
    (fun z' _ ↦ ⟨T.cutCellToOrig hadj z'.1, z'.2⟩)
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz' ⊢
      exact (T.cutCellToOrig_injective hadj).ne hz')
    (fun _ _ _ _ heq ↦ Subtype.ext (T.cutCellToOrig_injective hadj (congrArg Subtype.val heq)))
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      obtain ⟨c, hc⟩ := T.exists_cutCellToOrig_of_adj_old hadj ha z.2
      refine ⟨⟨c, by rw [cutBranch_adj_iff, hc]; exact z.2⟩, ?_, Subtype.ext hc⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact fun heq ↦ hz (hc.symm.trans (congrArg (T.cutCellToOrig hadj) heq)))
    (fun z' _ ↦ T.cutBranch_adjDec_of_ne_new hadj s ha z'.2)

theorem cutBranch_pathBigQ_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    {u : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (hu : u ≠ .inr (.inr ())) :
    (T.cutBranch hadj s).pathBigQ ((T.cutBranch hadj s).uniquePath a b) u =
      T.pathBigQ (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b))
        (T.cutCellToOrig hadj u) := by
  classical
  have hp_edges := (T.cutBranch_uniquePath_edges hadj s a b).symm
  rw [(T.cutBranch hadj s).pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
  refine Finset.prod_bij
    (fun z' _ ↦ ⟨T.cutCellToOrig hadj z'.1, z'.2⟩)
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz' ⊢
      dsimp only
      rw [hp_edges, List.mem_map]
      rintro ⟨e0, he0, heq⟩
      have heq' : Sym2.map (T.cutCellToOrig hadj) e0 =
          Sym2.map (T.cutCellToOrig hadj) s(u, z'.1) := heq
      exact hz' ((sym2_map_injective (T.cutCellToOrig_injective hadj) heq') ▸ he0))
    (fun _ _ _ _ heq ↦ Subtype.ext (T.cutCellToOrig_injective hadj (congrArg Subtype.val heq)))
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      obtain ⟨c, hc⟩ := T.exists_cutCellToOrig_of_adj_old hadj hu z.2
      refine ⟨⟨c, by rw [cutBranch_adj_iff, hc]; exact z.2⟩, ?_, Subtype.ext hc⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact fun hm ↦ hz (hp_edges ▸ List.mem_map.mpr ⟨s(u, c), hm, by simp [hc]⟩))
    (fun z' _ ↦ T.cutBranch_adjDec_of_ne_new hadj s hu z'.2)

theorem cutBranch_pathQStar (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.cutBranch hadj s).pathQStar ((T.cutBranch hadj s).uniquePath a b) =
      T.pathQStar (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)) := by
  rw [(T.cutBranch hadj s).pathQStar_def, T.pathQStar_def,
    ← T.cutBranch_uniquePath_length hadj s a b]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ioo] at hi
  obtain ⟨v', hv'⟩ := (T.cutBranch hadj s).exists_inl_getVert_of_isPath
    ((T.cutBranch hadj s).uniquePath_isPath a b) hi.1 hi.2
  rw [← T.cutBranch_uniquePath_getVert hadj s a b i]
  exact T.cutBranch_pathBigQ_of_ne_new hadj s a b (by rw [hv']; simp)

theorem cutBranch_xHatVal_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) (α : T.CutArrow x₁ x₂)
    (hne' : a ≠ .inr (.inl α)) (hne : T.cutCellToOrig hadj a ≠ .inr α.1) :
    (T.cutBranch hadj s).xHatVal a (.inl α) hne' =
      T.xHatVal (T.cutCellToOrig hadj a) α.1 hne := by
  rw [(T.cutBranch hadj s).xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar,
    T.cutBranch_f_inl, T.cutBranch_pathQStar]
  rfl

theorem cutBranch_xVal_inl_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (α : T.CutArrow x₁ x₂)
    (hne' : a ≠ .inr (.inl α)) (hne : T.cutCellToOrig hadj a ≠ .inr α.1) :
    (T.cutBranch hadj s).xVal a (.inl α) hne' =
      T.xVal (T.cutCellToOrig hadj a) α.1 hne := by
  have hnil : ¬(T.uniquePath (T.cutCellToOrig hadj a) (.inr α.1)).Nil :=
    SimpleGraph.Walk.not_nil_of_ne hne
  rw [(T.cutBranch hadj s).xVal_eq_adjBigQ_mul_xHatVal, T.xVal_eq_adjBigQ_mul_xHatVal,
    T.cutBranch_xHatVal_inl hadj s a α hne' hne]
  congr 1
  have hsnd : T.cutCellToOrig hadj ((T.cutBranch hadj s).uniquePath a (.inr (.inl α))).snd =
      (T.uniquePath (T.cutCellToOrig hadj a) (.inr α.1)).snd := by
    simpa only [SimpleGraph.Walk.snd, cutCellToOrig_inr_inl] using
      T.cutBranch_uniquePath_getVert hadj s a (.inr (.inl α)) 1
  rw [T.cutBranch_adjBigQ_of_ne_new hadj s ha]
  have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj (T.cutCellToOrig hadj a) z),
      z = (T.uniquePath (T.cutCellToOrig hadj a) (.inr α.1)).snd →
      T.adjBigQ hz =
        T.adjBigQ ((T.uniquePath (T.cutCellToOrig hadj a) (.inr α.1)).adj_snd hnil) := by
    rintro z hz rfl; rfl
  exact hgen _ _ hsnd

private theorem pVal_arrowEdge_eq_mult {W B : Type u} [Fintype W] [Fintype B]
    (S : DecoratedTree W B) (β : B) :
    S.pVal (.inr β) (S.arrowEdge β) = S.mult (.inr β) := by
  classical
  have hdir : ∀ γ : B, γ ∈ S.arrowDir (.inr β) (S.arrowEdge β) ↔
      γ ∈ S.nonZeroArrows ∧ (.inr β : W ⊕ B) ≠ .inr γ := by
    intro γ
    rw [S.mem_arrowDir]
    refine and_congr_right fun _ ↦ ⟨fun hm h ↦ ?_, fun hne ↦ ?_⟩
    · rw [← h, S.uniquePath_self] at hm; exact List.not_mem_nil hm
    · have hnil : ¬(S.uniquePath (.inr β) (.inr γ)).Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hsnd : (S.uniquePath (.inr β) (.inr γ)).snd = S.arrowNeighbor β :=
        S.adj_inr_iff.mp ((S.uniquePath (.inr β) (.inr γ)).adj_snd hnil)
      have hm : s(.inr β, (S.uniquePath (.inr β) (.inr γ)).snd) ∈
          (S.uniquePath (.inr β) (.inr γ)).edges :=
        (S.uniquePath (.inr β) (.inr γ)).edge_firstDart hnil ▸
          List.mem_map_of_mem ((S.uniquePath (.inr β) (.inr γ)).firstDart_mem_darts hnil)
      rwa [hsnd, ← S.arrowEdge_def] at hm
  rw [S.pVal_def, S.mult_def]
  refine Finset.sum_bij
    (fun γ _ ↦ ⟨γ.1, (hdir γ.1).mp γ.2 |>.2⟩)
    (fun γ _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (hdir γ.1).mp γ.2 |>.1)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun γ hγ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ
      exact ⟨⟨γ.1, (hdir γ.1).mpr ⟨hγ, γ.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun γ _ ↦ by rw [S.xVal_eq_adjBigQ_mul_xHatVal, S.adjBigQ_inr, one_mul])

/-- The multiplicity of the newly attached arrow `.inr (.inr ())` in `cutBranch` equals
`T.pVal x₂ s(x₁, x₂)` for every decoration `s`. -/
theorem cutBranch_mult_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).mult (.inr (.inr ())) = T.pVal x₂ s(x₁, x₂) := by
  classical
  rw [(T.cutBranch hadj s).mult_def, T.pVal_symm_eq_sum_arrowDirCompl hadj]
  symm
  refine Finset.sum_bij
    (fun α _ ↦ ⟨.inl ⟨α.1, (T.mem_arrowDirCompl.mp α.2).2⟩, by simp⟩)
    (fun α _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_nonZeroArrows]
      exact T.mem_nonZeroArrows.mp (T.mem_arrowDirCompl.mp α.2).1)
    (fun _ _ _ _ heq ↦ Subtype.ext
      (Subtype.mk.inj (Sum.inl.inj (Subtype.mk.inj heq))))
    (fun β hβ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_nonZeroArrows] at hβ
      rcases β with ⟨α | ⟨⟩, hne⟩
      · exact ⟨⟨α.1, T.mem_arrowDirCompl.mpr ⟨T.mem_nonZeroArrows.mpr hβ, α.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · exact (hne rfl).elim)
    (fun α _ ↦ by
      rw [(T.cutBranch hadj s).xVal_eq_adjBigQ_mul_xHatVal, (T.cutBranch hadj s).adjBigQ_inr,
        one_mul]
      exact (T.cutBranch_xHatVal_inl hadj s (.inr (.inr ()))
        ⟨α.1, (T.mem_arrowDirCompl.mp α.2).2⟩ (by simp)
        (T.ne_inr_of_mem_arrowDirCompl hadj α.2)).symm)

/-- Directional sum `pVal` at the newly attached arrow `.inr (.inr ())` along its incident edge in
`cutBranch` equals `T.pVal x₂ s(x₁, x₂)`. -/
@[simp] theorem cutBranch_pVal_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).pVal (.inr (.inr ())) s(.inr (.inr ()), T.cutAnchor hadj) =
      T.pVal x₂ s(x₁, x₂) := by
  rw [← T.cutBranch_arrowEdge_new hadj s, pVal_arrowEdge_eq_mult, T.cutBranch_mult_new]

private theorem cutBranch_xVal_new_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.cutBranch hadj s).xVal a (.inr ()) ha =
      s * ∏ w ∈ (Set.toFinite { w : V ⊕ A |
        w ∈ (T.uniquePath (T.cutCellToOrig hadj a) x₁).support }).toFinset,
        T.pathBigQ (T.uniquePath (T.cutCellToOrig hadj a) x₂) w := by
  classical
  let T' := T.cutBranch hadj s
  let u := T.cutCellToOrig hadj a
  have hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges :=
    T.notMem_edges_cutCellToOrig_of_ne_new hadj ha
  rw [T'.xVal_eq_f_mul_prod_support, T.cutBranch_f_inr]
  congr 1
  let p' := T'.uniquePath a (.inr (.inr ()))
  have hnil' : ¬p'.Nil := SimpleGraph.Walk.not_nil_of_ne ha
  let S' := (Set.toFinite { w' : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) |
    w' ∈ p'.support }).toFinset
  have hmem_end : (.inr (.inr ()) : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) ∈ S' := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact p'.end_mem_support
  have hrend : T'.pathBigQ p' (.inr (.inr ())) = 1 := by
    rw [T'.pathBigQ_end_eq_adjBigQ (T'.uniquePath_isPath _ _) hnil', T'.adjBigQ_inr]
  rw [← Finset.mul_prod_erase S' (fun w' ↦ T'.pathBigQ p' w') hmem_end, hrend, one_mul]
  have hp_supp : (T.uniquePath u x₂).support = (T.uniquePath u x₁).support ++ [x₂] := by
    rw [T.uniquePath_to_snd_of_notMem_edges hadj hu, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
  have hmap_eq : p'.support.map (T.cutCellToOrig hadj) = (T.uniquePath u x₂).support :=
    T.cutBranch_uniquePath_support hadj s a (.inr (.inr ()))
  refine Finset.prod_bij
    (fun w' _ ↦ T.cutCellToOrig hadj w')
    (fun w' hw' ↦ by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw'
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hmap_supp : T.cutCellToOrig hadj w' ∈ (T.uniquePath u x₂).support :=
        hmap_eq ▸ List.mem_map_of_mem hw'.2
      rw [hp_supp, List.mem_append, List.mem_singleton] at hmap_supp
      exact hmap_supp.resolve_right fun heq ↦ hw'.1
        (T.cutCellToOrig_injective hadj (heq.trans (T.cutCellToOrig_new hadj).symm)))
    (fun _ _ _ _ heq ↦ T.cutCellToOrig_injective hadj heq)
    (fun w hw ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
      have hw_not : s(x₁, x₂) ∉ (T.uniquePath x₁ w).edges :=
        T.notMem_edges_of_mem_support hu (by simp) hw
      refine ⟨T.liftCutCell w hw_not, ?_, T.cutCellToOrig_liftCutCell hadj hw_not⟩
      rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨T.liftCutCell_ne_new hw_not, ?_⟩
      have hmem_map : T.cutCellToOrig hadj (T.liftCutCell w hw_not) ∈
          p'.support.map (T.cutCellToOrig hadj) := by
        rw [hmap_eq, hp_supp, T.cutCellToOrig_liftCutCell]
        exact List.mem_append_left _ hw
      obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp hmem_map
      exact T.cutCellToOrig_injective hadj hc_eq ▸ hc_mem)
    (fun w' hw' ↦ by
      have hne' : w' ≠ .inr (.inr ()) := (Finset.mem_erase.mp hw').1
      simpa [T', p', u] using T.cutBranch_pathBigQ_of_ne_new hadj s a (.inr (.inr ())) hne')

private theorem prod_support_erase_eq_pathQStar [DecidableEq (V ⊕ A)] (T : DecoratedTree V A)
    (v : V ⊕ A) (α : A) (hne : v ≠ .inr α) :
    (∏ w ∈ (Set.toFinite { w : V ⊕ A |
        w ∈ (T.uniquePath v (.inr α)).support }).toFinset.erase v,
        T.pathBigQ (T.uniquePath v (.inr α)) w) =
      T.pathQStar (T.uniquePath v (.inr α)) := by
  let q := T.uniquePath v (.inr α)
  have hp_q : q.IsPath := T.uniquePath_isPath v (.inr α)
  have hnil_q : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  let Sq := (Set.toFinite { w : V ⊕ A | w ∈ q.support }).toFinset
  have hrend_q : T.pathBigQ q (.inr α) = 1 := by
    rw [T.pathBigQ_end_eq_adjBigQ hp_q hnil_q, T.adjBigQ_inr]
  have hinj_get : ∀ {i j : ℕ}, i ≤ q.length → j ≤ q.length →
      q.getVert i = q.getVert j → i = j := fun {i j} hi hj h ↦ by
    have hinj := @List.Nodup.getElem_inj_iff _ _ hp_q.support_nodup
      i (by rw [SimpleGraph.Walk.length_support]; omega)
      j (by rw [SimpleGraph.Walk.length_support]; omega)
    rw [SimpleGraph.Walk.support_getElem_eq_getVert,
      SimpleGraph.Walk.support_getElem_eq_getVert] at hinj
    exact hinj.mp h
  have hsub : Finset.image q.getVert (Finset.Ioo 0 q.length) ⊆ Sq.erase v := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ioo] at hi
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h0 ↦ hi.1.ne' (hinj_get hi.2.le (Nat.zero_le _) (by simpa using h0)),
      q.getVert_mem_support i⟩
  have himg : (∏ x ∈ Finset.image q.getVert (Finset.Ioo 0 q.length), T.pathBigQ q x) =
      ∏ i ∈ Finset.Ioo 0 q.length, T.pathBigQ q (q.getVert i) :=
    Finset.prod_image fun i hi j hj h ↦ by
      rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj; exact hinj_get hi.2.le hj.2.le h
  rw [T.pathQStar_def, ← himg]
  symm
  refine Finset.prod_subset hsub (fun w hw hnot ↦ ?_)
  rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hw.2
  rw [SimpleGraph.Walk.support_getElem_eq_getVert] at hi_eq
  rw [SimpleGraph.Walk.length_support] at hi_len
  change i < q.length + 1 at hi_len
  change q.getVert i = w at hi_eq
  have hi0 : i ≠ 0 := fun h0 ↦ hw.1 (by simpa [h0] using hi_eq.symm)
  have hil : i = q.length := by
    by_contra hne_l
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hi_eq⟩)
  subst hil; rw [q.getVert_length] at hi_eq; rw [← hi_eq, hrend_q]

private theorem xVal_eq_prod_support_mul_xHatVal_of_mem_arrowDir (T : DecoratedTree V A)
    {x₁ x₂ u : V ⊕ A} (hadj : T.graph.Adj x₁ x₂)
    (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges)
    {α : A} (hα : α ∈ T.arrowDir x₁ s(x₁, x₂)) (hne : u ≠ .inr α) :
    T.xVal u α hne =
      (∏ w ∈ (Set.toFinite { w : V ⊕ A |
        w ∈ (T.uniquePath u x₁).support }).toFinset,
        T.pathBigQ (T.uniquePath u x₂) w) *
      T.xHatVal x₁ α (T.ne_inr_of_mem_arrowDir hα) := by
  classical
  obtain ⟨_, hα_edge⟩ := T.mem_arrowDir.mp hα
  rcases T.adj_uniquePath_dichotomy hadj (.inr α) with ⟨hq_walk, hx₁_not, _, _⟩ | ⟨_, _, hnot, _⟩
  · let p₁ := T.uniquePath u x₁
    let p₂ := T.uniquePath x₂ (.inr α)
    let q := T.uniquePath x₁ (.inr α)
    have hp₂_out : ∀ z ∈ p₂.support, s(x₁, x₂) ∈ (T.uniquePath x₁ z).edges := by
      intro z hz
      obtain ⟨r₁, r₂, hr₁, _, hr_eq⟩ :=
        (T.uniquePath_isPath x₂ (.inr α)).mem_support_iff_exists_append.mp hz
      have hx₁_not_r₁ : x₁ ∉ r₁.support := fun hm ↦
        hx₁_not (hr_eq ▸ (SimpleGraph.Walk.mem_support_append_iff r₁ r₂).mpr (Or.inl hm))
      rw [T.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hadj r₁).mpr
        ⟨hr₁, hx₁_not_r₁⟩), SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
    have hdisj_list : List.Disjoint p₁.support p₂.support := fun z hz₁ hz₂ ↦
      T.notMem_edges_of_mem_support hu (by simp) hz₁ (hp₂_out z hz₂)
    have htail : q.support.tail = p₂.support := by
      dsimp only [q]; rw [hq_walk, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hp_eq : T.uniquePath u (.inr α) = p₁.append q :=
      T.uniquePath_eq_of_isPath <| by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, htail]
        exact List.Nodup.append (T.uniquePath_isPath u x₁).support_nodup
          (T.uniquePath_isPath x₂ (.inr α)).support_nodup hdisj_list
    let S₁ := (Set.toFinite { w : V ⊕ A | w ∈ p₁.support }).toFinset
    let S₂ := (Set.toFinite { w : V ⊕ A | w ∈ p₂.support }).toFinset
    have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
      exact hdisj_list hz₁ hz₂
    have hS_union : (Set.toFinite { w : V ⊕ A |
        w ∈ (T.uniquePath u (.inr α)).support }).toFinset = S₁ ∪ S₂ := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, S₁, S₂,
        hp_eq, SimpleGraph.Walk.support_append, htail, List.mem_append]
    have hpart₁ : (∏ w ∈ S₁, T.pathBigQ (T.uniquePath u (.inr α)) w) =
        ∏ w ∈ S₁, T.pathBigQ (T.uniquePath u x₂) w := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
      rw [T.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
      refine Finset.prod_congr (by
        ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have hp_edges : (T.uniquePath u (.inr α)).edges =
            (T.uniquePath u x₂).edges ++ p₂.edges := by
          rw [hp_eq, SimpleGraph.Walk.edges_append, T.uniquePath_to_snd_of_notMem_edges hadj hu,
            SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
            SimpleGraph.Walk.edges_nil, List.append_assoc, List.singleton_append]
          dsimp only [p₁, q]; rw [hq_walk, SimpleGraph.Walk.edges_cons]
        have hnot_p₂ : s(w, z.1) ∉ p₂.edges := fun hm ↦
          hdisj_list hw (mem_support_of_mem_edges_of_mem p₂ hm (Sym2.mem_mk_left w z.1))
        rw [hp_edges, List.mem_append]; tauto) fun _ _ ↦ rfl
    have hSq_erase : (Set.toFinite { w : V ⊕ A | w ∈ q.support }).toFinset.erase x₁ = S₂ := by
      ext z
      simp only [Finset.mem_erase, S₂, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      dsimp only [q]
      rw [hq_walk, SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨fun ⟨hne_z, h⟩ ↦ h.resolve_left hne_z,
        fun hz ↦ ⟨fun heq ↦ hx₁_not (heq ▸ hz), Or.inr hz⟩⟩
    have hpart₂ : (∏ w ∈ S₂, T.pathBigQ (T.uniquePath u (.inr α)) w) = T.pathQStar q := by
      rw [← T.prod_support_erase_eq_pathQStar x₁ α (T.ne_inr_of_mem_arrowDir hα), hSq_erase]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
      rw [T.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
      refine Finset.prod_congr (by
        ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have hp_edges : (T.uniquePath u (.inr α)).edges = p₁.edges ++ q.edges := by
          rw [hp_eq, SimpleGraph.Walk.edges_append]
        have hnot_p₁ : s(w, z.1) ∉ p₁.edges := fun hm ↦
          hdisj_list (mem_support_of_mem_edges_of_mem p₁ hm (Sym2.mem_mk_left w z.1)) hw
        rw [hp_edges, List.mem_append]; tauto) fun _ _ ↦ rfl
    rw [T.xVal_eq_f_mul_prod_support, hS_union, Finset.prod_union hS_disj, hpart₁, hpart₂,
      T.xHatVal_eq_f_mul_pathQStar]
    change T.f α * ((∏ w ∈ S₁, T.pathBigQ (T.uniquePath u x₂) w) * T.pathQStar q) =
      (∏ w ∈ S₁, T.pathBigQ (T.uniquePath u x₂) w) * (T.f α * T.pathQStar q)
    ring
  · exact (hnot hα_edge).elim

/-- General multiplicity formula at every old `0`-cell `a` in `T.cutBranch hadj s`:
`(T.cutBranch hadj s).mult a = T.mult (ψ a) + C(a) * (s - T.pVal x₁ s(x₁, x₂))`. -/
theorem cutBranch_mult_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.cutBranch hadj s).mult a =
      T.mult (T.cutCellToOrig hadj a) +
        (∏ w ∈ (Set.toFinite { w : V ⊕ A |
          w ∈ (T.uniquePath (T.cutCellToOrig hadj a) x₁).support }).toFinset,
          T.pathBigQ (T.uniquePath (T.cutCellToOrig hadj a) x₂) w) *
          (s - T.pVal x₁ s(x₁, x₂)) := by
  classical
  let T' := T.cutBranch hadj s
  let u := T.cutCellToOrig hadj a
  have hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges :=
    T.notMem_edges_cutCellToOrig_of_ne_new hadj ha
  let C : ℤ := ∏ w ∈ (Set.toFinite { w : V ⊕ A |
    w ∈ (T.uniquePath u x₁).support }).toFinset, T.pathBigQ (T.uniquePath u x₂) w
  change T'.mult a = T.mult u + C * (s - T.pVal x₁ s(x₁, x₂))
  let U' := (Set.toFinite { β : { β : T.CutArrow x₁ x₂ ⊕ Unit // a ≠ .inr β } |
    β.1 ∈ T'.nonZeroArrows }).toFinset
  let b₀ : { β : T.CutArrow x₁ x₂ ⊕ Unit // a ≠ .inr β } := ⟨.inr (), ha⟩
  rw [T'.mult_def, sum_eq_ite_add_sum_erase U' b₀]
  have hnew_term : (if b₀ ∈ U' then T'.xVal a b₀.1 b₀.2 else 0) = C * s := by
    have hb₀_iff : b₀ ∈ U' ↔ s ≠ 0 := by simp [U', b₀, T', mem_nonZeroArrows]
    split_ifs with hmem
    · rw [mul_comm]; exact T.cutBranch_xVal_new_of_ne_new hadj s ha
    · rw [not_not.mp (mt hb₀_iff.mpr hmem), mul_zero]
  let U := (Set.toFinite { α : { α : A // u ≠ .inr α } | α.1 ∈ T.nonZeroArrows }).toFinset
  let U₁ := U.filter (fun α ↦ s(x₁, x₂) ∉ (T.uniquePath x₁ (.inr α.1)).edges)
  let U₂ := U.filter (fun α ↦ s(x₁, x₂) ∈ (T.uniquePath x₁ (.inr α.1)).edges)
  have hU_part : U = U₁ ∪ U₂ := by
    ext α; simp only [Finset.mem_union, U₁, U₂, Finset.mem_filter]; tauto
  have hU_disj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hold_sum : (∑ β ∈ U'.erase b₀, T'.xVal a β.1 β.2) = ∑ α ∈ U₁, T.xVal u α.1 α.2 := by
    symm
    refine Finset.sum_bij
      (fun α hα ↦ ⟨.inl (⟨α.1, (Finset.mem_filter.mp hα).2⟩ : T.CutArrow x₁ x₂),
        fun h ↦ α.2 (congrArg (T.cutCellToOrig hadj) h)⟩)
      (fun α hα ↦ by
        have hm : α.1 ∈ T.nonZeroArrows := by
          have hm₀ := (Finset.mem_filter.mp hα).1
          rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm₀
        exact Finset.mem_erase.mpr ⟨by simp [b₀],
          (Set.Finite.mem_toFinset _).mpr (T'.mem_nonZeroArrows.mpr (T.mem_nonZeroArrows.mp hm))⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj (Subtype.mk.inj heq))))
      (fun β hβ ↦ by
        obtain ⟨hne_b₀, hm⟩ := Finset.mem_erase.mp hβ
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T'.mem_nonZeroArrows] at hm
        rcases β with ⟨α | ⟨⟩, hne⟩
        · refine ⟨⟨α.1, fun h ↦ hne (T.cutCellToOrig_injective hadj h)⟩, ?_, rfl⟩
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T.mem_nonZeroArrows]
          exact ⟨hm, α.2⟩
        · exact (hne_b₀ rfl).elim)
      (fun α hα ↦ (T.cutBranch_xVal_inl_of_ne_new hadj s ha
        ⟨α.1, (Finset.mem_filter.mp hα).2⟩
        (fun h ↦ α.2 (congrArg (T.cutCellToOrig hadj) h)) α.2).symm)
  have hout_sum : (∑ α ∈ U₂, T.xVal u α.1 α.2) = C * T.pVal x₁ s(x₁, x₂) := by
    rw [T.pVal_def, Finset.mul_sum]; symm
    refine Finset.sum_bij
      (fun α _ ↦ ⟨α.1, fun h ↦ hu (h ▸ (T.mem_arrowDir.mp α.2).2)⟩)
      (fun α _ ↦ by
        obtain ⟨hα_nz, hα_edge⟩ := T.mem_arrowDir.mp α.2
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨hα_nz, hα_edge⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
      (fun α hα ↦ by
        obtain ⟨hm, hedge⟩ := Finset.mem_filter.mp hα
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
        exact ⟨⟨α.1, T.mem_arrowDir.mpr ⟨hm, hedge⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun α _ ↦ (T.xVal_eq_prod_support_mul_xHatVal_of_mem_arrowDir hadj hu α.2 _).symm)
  rw [hnew_term, hold_sum, T.mult_def]
  change C * s + ∑ α ∈ U₁, T.xVal u α.1 α.2 =
    (∑ α ∈ U, T.xVal u α.1 α.2) + C * (s - T.pVal x₁ s(x₁, x₂))
  rw [hU_part, Finset.sum_union hU_disj, hout_sum]; ring

end CutComponent

/-! ### Eisenbud–Neumann splitting at an edge, degree, and type -/

section ENSplitEdge

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Left tree $\mathcal{T}_1$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, e)$
along `hadj : T.graph.Adj x₁ x₂`, obtained as `T.cutBranch hadj (T.pVal x₁ s(x₁, x₂))`. -/
noncomputable def enSplitLeft (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : DecoratedTree (T.CutVert x₁ x₂) (T.CutArrow x₁ x₂ ⊕ Unit) :=
  T.cutBranch hadj (T.pVal x₁ s(x₁, x₂))

theorem enSplitLeft_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitLeft hadj = T.cutBranch hadj (T.pVal x₁ s(x₁, x₂)) := by rfl

/-- Right tree $\mathcal{T}_2$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, e)$
along `hadj : T.graph.Adj x₁ x₂`, obtained as `T.cutBranch hadj.symm (T.pVal x₂ s(x₁, x₂))`. -/
noncomputable def enSplitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : DecoratedTree (T.CutVert x₂ x₁) (T.CutArrow x₂ x₁ ⊕ Unit) :=
  T.cutBranch hadj.symm (T.pVal x₂ s(x₁, x₂))

theorem enSplitRight_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitRight hadj = T.cutBranch hadj.symm (T.pVal x₂ s(x₁, x₂)) := by rfl

/-- Symmetry identity identifying `enSplitRight hadj` with `enSplitLeft hadj.symm`. -/
theorem enSplitRight_eq_enSplitLeft_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.enSplitRight hadj = T.enSplitLeft hadj.symm := by
  rw [enSplitRight_def, enSplitLeft_def, Sym2.eq_swap]

/-- Degree $d = \gcd(p(x_1, e), p(x_2, e)) \in \mathbb{N}$ of the Eisenbud–Neumann splitting
$\mathrm{ENSpl}(\mathcal{T}, e)$. -/
noncomputable def enSplitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (_hadj : T.graph.Adj x₁ x₂) : ℕ :=
  Int.gcd (T.pVal x₁ s(x₁, x₂)) (T.pVal x₂ s(x₁, x₂))

theorem enSplitDegree_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitDegree hadj = Int.gcd (T.pVal x₁ s(x₁, x₂)) (T.pVal x₂ s(x₁, x₂)) := by rfl

theorem enSplitDegree_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitDegree hadj.symm = T.enSplitDegree hadj := by
  rw [enSplitDegree_def, enSplitDegree_def, Sym2.eq_swap, Int.gcd_comm]

/-- Type $t \in \{-1, 0, 1\}$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, e)$:
`0` if `(p₁ = 0 ↔ p₂ = 0)` (an even number of `i ∈ {1, 2}` satisfy `pᵢ = 0`), `-1` if
`p₁ * p₂ = 0` and `p₁ + p₂ < 0`, and `1` if `p₁ * p₂ = 0` and `0 < p₁ + p₂`. -/
noncomputable def enSplitType (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (_hadj : T.graph.Adj x₁ x₂) : ℤ :=
  if T.pVal x₁ s(x₁, x₂) = 0 ↔ T.pVal x₂ s(x₁, x₂) = 0 then 0
  else if T.pVal x₁ s(x₁, x₂) + T.pVal x₂ s(x₁, x₂) < 0 then -1 else 1

theorem enSplitType_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj =
      if T.pVal x₁ s(x₁, x₂) = 0 ↔ T.pVal x₂ s(x₁, x₂) = 0 then 0
      else if T.pVal x₁ s(x₁, x₂) + T.pVal x₂ s(x₁, x₂) < 0 then -1 else 1 := by rfl

theorem enSplitType_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj.symm = T.enSplitType hadj := by
  rw [enSplitType_def, enSplitType_def, Sym2.eq_swap]
  generalize T.pVal x₁ s(x₁, x₂) = p₁, T.pVal x₂ s(x₁, x₂) = p₂
  split_ifs <;> first | rfl | tauto | omega

/-- The type of an EN-splitting belongs to `{-1, 0, 1}`. -/
theorem enSplitType_mem (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [enSplitType_def]; split_ifs <;> simp

/-- Characterization of type `0`: an even number of `i ∈ {1, 2}` satisfy `pᵢ = 0`. -/
theorem enSplitType_eq_zero_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj = 0 ↔ (T.pVal x₁ s(x₁, x₂) = 0 ↔ T.pVal x₂ s(x₁, x₂) = 0) := by
  rw [enSplitType_def]; split_ifs with h1 h2 <;> simp_all

/-- Characterization of type `-1`: `p₁ * p₂ = 0` and `p₁ + p₂ < 0`. -/
theorem enSplitType_eq_neg_one_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj = -1 ↔
      T.pVal x₁ s(x₁, x₂) * T.pVal x₂ s(x₁, x₂) = 0 ∧
        T.pVal x₁ s(x₁, x₂) + T.pVal x₂ s(x₁, x₂) < 0 := by
  rw [enSplitType_def]; generalize T.pVal x₁ s(x₁, x₂) = p₁, T.pVal x₂ s(x₁, x₂) = p₂
  rcases eq_or_ne p₁ 0 with rfl | hp₁ <;> rcases eq_or_ne p₂ 0 with rfl | hp₂
  · simp
  · split_ifs with h1 h2 <;> simp_all
  · split_ifs with h1 h2 <;> simp_all
  · simp [hp₁, hp₂]

/-- Characterization of type `1`: `p₁ * p₂ = 0` and `0 < p₁ + p₂`. -/
theorem enSplitType_eq_one_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.enSplitType hadj = 1 ↔
      T.pVal x₁ s(x₁, x₂) * T.pVal x₂ s(x₁, x₂) = 0 ∧
        0 < T.pVal x₁ s(x₁, x₂) + T.pVal x₂ s(x₁, x₂) := by
  rw [enSplitType_def]; generalize T.pVal x₁ s(x₁, x₂) = p₁, T.pVal x₂ s(x₁, x₂) = p₂
  rcases eq_or_ne p₁ 0 with rfl | hp₁ <;> rcases eq_or_ne p₂ 0 with rfl | hp₂
  · simp
  · split_ifs with h1 h2 <;> simp_all <;> omega
  · split_ifs with h1 h2 <;> simp_all <;> omega
  · simp [hp₁, hp₂]

/-! ### Invariant formulas under edge EN-splitting -/

/-- Every old `0`-cell in `enSplitLeft` has the same multiplicity as in `T`. -/
theorem mult_enSplitLeft_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.enSplitLeft hadj).mult a = T.mult (T.cutCellToOrig hadj a) := by
  rw [enSplitLeft_def, T.cutBranch_mult_of_ne_new hadj _ ha, sub_self, mul_zero, add_zero]

/-- Multiplicity preservation in `enSplitLeft` for `0`-cells on the `x₁`-side of `{x₁, x₂}`. -/
@[simp] theorem mult_enSplitLeft_liftCutCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    (T.enSplitLeft hadj).mult (T.liftCutCell x hx) = T.mult x := by
  rw [T.mult_enSplitLeft_of_ne_new hadj (T.liftCutCell_ne_new hx), T.cutCellToOrig_liftCutCell]

/-- The new arrow `.inr (.inr ())` in `enSplitLeft` has multiplicity `T.pVal x₂ s(x₁, x₂)`. -/
@[simp] theorem mult_enSplitLeft_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).mult (.inr (.inr ())) = T.pVal x₂ s(x₁, x₂) :=
  T.cutBranch_mult_new hadj _

@[simp] theorem enSplitLeft_f_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    (T.enSplitLeft hadj).f (.inl α) = T.f α.1 := by rfl

@[simp] theorem enSplitLeft_f_inr (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (u : Unit) :
    (T.enSplitLeft hadj).f (.inr u) = T.pVal x₁ s(x₁, x₂) := by rfl

/-- Characterization of when the new arrow `.inr ()` in `enSplitLeft` is in `zeroArrows`. -/
theorem new_mem_zeroArrows_enSplitLeft_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (.inr () : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).zeroArrows ↔
      T.pVal x₁ s(x₁, x₂) = 0 := by simp

/-- Characterization of when the new arrow `.inr ()` in `enSplitLeft` is in `nonZeroArrows`. -/
theorem new_mem_nonZeroArrows_enSplitLeft_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (.inr () : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).nonZeroArrows ↔
      T.pVal x₁ s(x₁, x₂) ≠ 0 := by simp

/-- Every old arrow `α` in `enSplitLeft` has the same GCD invariant `arrowF` as in `T`. -/
@[simp] theorem arrowF_enSplitLeft_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    (T.enSplitLeft hadj).arrowF (.inl α) = T.arrowF α.1 := by
  rw [(T.enSplitLeft hadj).arrowF_def, T.arrowF_def, pVal_arrowEdge_eq_mult,
    pVal_arrowEdge_eq_mult, T.mult_enSplitLeft_of_ne_new hadj (by simp)]; rfl

/-- The new arrow `.inr ()` in `enSplitLeft` has `arrowF` equal to `T.enSplitDegree hadj`. -/
@[simp] theorem arrowF_enSplitLeft_inr (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).arrowF (.inr ()) = T.enSplitDegree hadj := by
  rw [(T.enSplitLeft hadj).arrowF_def, pVal_arrowEdge_eq_mult, T.mult_enSplitLeft_new,
    enSplitLeft_def, T.cutBranch_f_inr, T.enSplitDegree_def]

private theorem M_enSplitLeft_eq (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).M =
      (if T.pVal x₁ s(x₁, x₂) = 0 then T.pVal x₂ s(x₁, x₂) else 0) -
        ∑ x ∈ (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
          s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges }).toFinset,
          T.mult x * ((T.valency x : ℤ) - 2) := by
  classical
  let T₁ := T.enSplitLeft hadj
  let z₀ : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) := .inr (.inr ())
  rw [T₁.M_def, sum_eq_ite_add_sum_erase T₁.zeroCells z₀]
  have hz₀_iff : z₀ ∈ T₁.zeroCells ↔ T.pVal x₁ s(x₁, x₂) = 0 := by
    rw [T₁.mem_zeroCells, isZeroCell_inr, T.new_mem_zeroArrows_enSplitLeft_iff]
  have hz₀_term : (if z₀ ∈ T₁.zeroCells then T₁.mult z₀ * ((T₁.valency z₀ : ℤ) - 2) else 0) =
      -(if T.pVal x₁ s(x₁, x₂) = 0 then T.pVal x₂ s(x₁, x₂) else 0) := by
    have hz₀_val : T₁.mult z₀ * ((T₁.valency z₀ : ℤ) - 2) = -T.pVal x₂ s(x₁, x₂) := by
      change (T.enSplitLeft hadj).mult (.inr (.inr ())) *
        (((T.enSplitLeft hadj).valency (.inr (.inr ())) : ℤ) - 2) = _
      rw [T.mult_enSplitLeft_new, enSplitLeft_def, T.cutBranch_valency_new]; ring
    by_cases hp : T.pVal x₁ s(x₁, x₂) = 0
    · have hz₀ : z₀ ∈ T₁.zeroCells := hz₀_iff.mpr hp
      simp [hp, hz₀, hz₀_val]
    · have hz₀ : z₀ ∉ T₁.zeroCells := mt hz₀_iff.mp hp
      simp [hp, hz₀]
  have hrest : (∑ z ∈ T₁.zeroCells.erase z₀, T₁.mult z * ((T₁.valency z : ℤ) - 2)) =
      ∑ x ∈ (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
        s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges }).toFinset,
        T.mult x * ((T.valency x : ℤ) - 2) := by
    refine Finset.sum_bij
      (fun z _ ↦ T.cutCellToOrig hadj z)
      (fun z hz ↦ by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
        rw [T₁.mem_zeroCells] at hm
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨?_, T.notMem_edges_cutCellToOrig_of_ne_new hadj hne⟩
        rcases z with v | (α | ⟨⟩)
        · exact T.isZeroCell_inl v.1
        · rw [T₁.isZeroCell_inr, T₁.mem_zeroArrows] at hm
          exact T.isZeroCell_inr.mpr (T.mem_zeroArrows.mpr hm)
        · exact (hne rfl).elim)
      (fun _ _ _ _ heq ↦ T.cutCellToOrig_injective hadj heq)
      (fun x hx ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
        refine ⟨T.liftCutCell x hx.2, ?_, T.cutCellToOrig_liftCutCell hadj hx.2⟩
        rw [Finset.mem_erase, T₁.mem_zeroCells]
        refine ⟨T.liftCutCell_ne_new hx.2, ?_⟩
        rcases x with v | α
        · exact T₁.isZeroCell_inl ⟨v, hx.2⟩
        · rw [liftCutCell_inr, T₁.isZeroCell_inr, T₁.mem_zeroArrows]
          exact T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.1))
      (fun z hz ↦ by
        have hne : z ≠ .inr (.inr ()) := (Finset.mem_erase.mp hz).1
        rw [T.mult_enSplitLeft_of_ne_new hadj hne]
        have hval : T₁.valency z = T.valency (T.cutCellToOrig hadj z) :=
          T.cutBranch_valency_of_ne_new hadj _ hne
        rw [hval])
  rw [hz₀_term, hrest]; ring

private theorem F_enSplitLeft_eq (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).F =
      (if T.pVal x₁ s(x₁, x₂) = 0 then 0 else (T.enSplitDegree hadj : ℤ)) +
        ∑ α ∈ T.arrowDirCompl x₁ s(x₁, x₂), (T.arrowF α : ℤ) := by
  classical
  let T₁ := T.enSplitLeft hadj
  let b₀ : T.CutArrow x₁ x₂ ⊕ Unit := .inr ()
  rw [T₁.F_def, sum_eq_ite_add_sum_erase T₁.nonZeroArrows b₀]
  have hb₀ : (if b₀ ∈ T₁.nonZeroArrows then (T₁.arrowF b₀ : ℤ) else 0) =
      if T.pVal x₁ s(x₁, x₂) = 0 then 0 else (T.enSplitDegree hadj : ℤ) := by
    by_cases hp : T.pVal x₁ s(x₁, x₂) = 0
    · have hnot : b₀ ∉ T₁.nonZeroArrows :=
        mt (T.new_mem_nonZeroArrows_enSplitLeft_iff hadj).mp (not_not.mpr hp)
      simp [hp, hnot]
    · have hmem : b₀ ∈ T₁.nonZeroArrows :=
        (T.new_mem_nonZeroArrows_enSplitLeft_iff hadj).mpr hp
      simp only [hp, hmem, ↓reduceIte]
      exact congrArg Nat.cast (T.arrowF_enSplitLeft_inr hadj)
  have hrest : (∑ β ∈ T₁.nonZeroArrows.erase b₀, (T₁.arrowF β : ℤ)) =
      ∑ α ∈ T.arrowDirCompl x₁ s(x₁, x₂), (T.arrowF α : ℤ) := by
    symm
    refine Finset.sum_bij
      (fun α hα ↦ .inl ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩)
      (fun α hα ↦ by
        rw [Finset.mem_erase, T₁.mem_nonZeroArrows]
        exact ⟨by simp [b₀], T.mem_nonZeroArrows.mp (T.mem_arrowDirCompl.mp hα).1⟩)
      (fun _ _ _ _ heq ↦ Subtype.mk.inj (Sum.inl.inj heq))
      (fun β hβ ↦ by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hβ
        rw [T₁.mem_nonZeroArrows] at hm
        rcases β with α | ⟨⟩
        · exact ⟨α.1, T.mem_arrowDirCompl.mpr ⟨T.mem_nonZeroArrows.mpr hm, α.2⟩, rfl⟩
        · exact (hne rfl).elim)
      (fun α hα ↦ (congrArg Nat.cast
        (T.arrowF_enSplitLeft_inl hadj ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩)).symm)
  rw [hb₀, hrest]

private theorem ite_zero_add_ite_zero_eq_type_mul_gcd (p₁ p₂ : ℤ) :
    (if p₁ = 0 then p₂ else 0) + (if p₂ = 0 then p₁ else 0) =
      (if p₁ = 0 ↔ p₂ = 0 then 0 else if p₁ + p₂ < 0 then -1 else 1) *
        (Int.gcd p₁ p₂ : ℤ) := by
  rcases lt_trichotomy p₁ 0 with hp₁ | rfl | hp₁ <;>
    rcases lt_trichotomy p₂ 0 with hp₂ | rfl | hp₂
  · simp [hp₁.ne, hp₂.ne]
  · simp [hp₁.ne, hp₁, abs_of_neg hp₁]
  · simp [hp₁.ne, hp₂.ne']
  · simp [hp₂.ne, hp₂, abs_of_neg hp₂]
  · simp
  · simp [hp₂.ne', not_lt.mpr hp₂.le, abs_of_pos hp₂]
  · simp [hp₁.ne', hp₂.ne]
  · simp [hp₁.ne', not_lt.mpr hp₁.le, abs_of_pos hp₁]
  · simp [hp₁.ne', hp₂.ne']

private theorem ite_gcd_add_ite_gcd_eq_two_sub_abs_mul_gcd (p₁ p₂ : ℤ) :
    (if p₁ = 0 then 0 else (Int.gcd p₁ p₂ : ℤ)) +
      (if p₂ = 0 then 0 else (Int.gcd p₁ p₂ : ℤ)) =
      (2 - |if p₁ = 0 ↔ p₂ = 0 then (0 : ℤ) else if p₁ + p₂ < 0 then -1 else 1|) *
        (Int.gcd p₁ p₂ : ℤ) := by
  rcases lt_trichotomy p₁ 0 with hp₁ | rfl | hp₁ <;>
    rcases lt_trichotomy p₂ 0 with hp₂ | rfl | hp₂
  · simp [hp₁.ne, hp₂.ne]; ring
  · simp [hp₁.ne, hp₁]
  · simp [hp₁.ne, hp₂.ne']; ring
  · simp [hp₂.ne, hp₂]
  · simp
  · simp [hp₂.ne', not_lt.mpr hp₂.le]
  · simp [hp₁.ne', hp₂.ne]; ring
  · simp [hp₁.ne', not_lt.mpr hp₁.le]
  · simp [hp₁.ne', hp₂.ne']; ring

/-- Additive formula for global multiplicity $M$ under edge EN-splitting:
$M(\mathcal{T}_1) + M(\mathcal{T}_2) = M(\mathcal{T}) + t d$. -/
theorem M_enSplitEdge (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).M + (T.enSplitRight hadj).M =
      T.M + T.enSplitType hadj * (T.enSplitDegree hadj : ℤ) := by
  classical
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.M_enSplitLeft_eq hadj,
    T.M_enSplitLeft_eq hadj.symm]
  let X₁ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges }).toFinset
  let X₂ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(x₂, x₁) ∉ (T.uniquePath x₂ x).edges }).toFinset
  have hpart : T.zeroCells = X₁ ∪ X₂ := by
    ext x
    simp only [T.mem_zeroCells, Finset.mem_union, X₁, X₂, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, T.notMem_edges_uniquePath_symm_iff hadj]
    tauto
  have hdisj : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact hx₁.2 ((T.notMem_edges_uniquePath_symm_iff hadj x).mp hx₂.2)
  have hM : T.M = -((∑ x ∈ X₁, T.mult x * ((T.valency x : ℤ) - 2)) +
      ∑ x ∈ X₂, T.mult x * ((T.valency x : ℤ) - 2)) := by
    rw [T.M_def, hpart, Finset.sum_union hdisj]
  have hswap : T.pVal x₂ s(x₂, x₁) = T.pVal x₂ s(x₁, x₂) := congrArg (T.pVal x₂) Sym2.eq_swap
  have hswap₁ : T.pVal x₁ s(x₂, x₁) = T.pVal x₁ s(x₁, x₂) := congrArg (T.pVal x₁) Sym2.eq_swap
  change ((if T.pVal x₁ s(x₁, x₂) = 0 then T.pVal x₂ s(x₁, x₂) else 0) -
      ∑ x ∈ X₁, T.mult x * ((T.valency x : ℤ) - 2)) +
    ((if T.pVal x₂ s(x₂, x₁) = 0 then T.pVal x₁ s(x₂, x₁) else 0) -
      ∑ x ∈ X₂, T.mult x * ((T.valency x : ℤ) - 2)) = _
  rw [hswap, hswap₁, hM, T.enSplitType_def, T.enSplitDegree_def,
    ← ite_zero_add_ite_zero_eq_type_mul_gcd]
  ring

/-- Additive formula for $F$ under edge EN-splitting:
$F(\mathcal{T}_1) + F(\mathcal{T}_2) = F(\mathcal{T}) + (2 - |t|) d$. -/
theorem F_enSplitEdge (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).F + (T.enSplitRight hadj).F =
      T.F + (2 - |T.enSplitType hadj|) * (T.enSplitDegree hadj : ℤ) := by
  classical
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.F_enSplitLeft_eq hadj,
    T.F_enSplitLeft_eq hadj.symm, T.enSplitDegree_symm hadj]
  have hA₂ : T.arrowDirCompl x₂ s(x₂, x₁) = T.arrowDir x₁ s(x₁, x₂) := by
    rw [T.arrowDirCompl_eq_arrowDir hadj.symm, Sym2.eq_swap]
  have hpart : T.nonZeroArrows = T.arrowDirCompl x₁ s(x₁, x₂) ∪ T.arrowDir x₁ s(x₁, x₂) := by
    ext α; simp only [Finset.mem_union, T.mem_arrowDirCompl, T.mem_arrowDir]; tauto
  have hdisj : Disjoint (T.arrowDirCompl x₁ s(x₁, x₂)) (T.arrowDir x₁ s(x₁, x₂)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (T.mem_arrowDirCompl.mp h1).2 (T.mem_arrowDir.mp h2).2
  have hF : T.F = (∑ α ∈ T.arrowDirCompl x₁ s(x₁, x₂), (T.arrowF α : ℤ)) +
      ∑ α ∈ T.arrowDir x₁ s(x₁, x₂), (T.arrowF α : ℤ) := by
    rw [T.F_def, hpart, Finset.sum_union hdisj]
  have hswap : T.pVal x₂ s(x₂, x₁) = T.pVal x₂ s(x₁, x₂) := congrArg (T.pVal x₂) Sym2.eq_swap
  rw [hA₂, hswap, hF, T.enSplitType_def, T.enSplitDegree_def,
    ← ite_gcd_add_ite_gcd_eq_two_sub_abs_mul_gcd]
  ring

private theorem two_dvd_type_add_two_sub_abs (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (2 : ℤ) ∣ (T.enSplitType hadj + (2 - |T.enSplitType hadj|)) := by
  rcases T.enSplitType_mem hadj with h | h | h <;> rw [h] <;> decide

/-- Modulo-`2` congruence for $M + F$ under edge EN-splitting:
$M(\mathcal{T}) + F(\mathcal{T}) \equiv (M(\mathcal{T}_1) + F(\mathcal{T}_1)) +
(M(\mathcal{T}_2) + F(\mathcal{T}_2)) \pmod{2}$. -/
theorem modEq_M_add_F_enSplitEdge (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.M + T.F ≡
      ((T.enSplitLeft hadj).M + (T.enSplitLeft hadj).F) +
        ((T.enSplitRight hadj).M + (T.enSplitRight hadj).F) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  have hsum : (((T.enSplitLeft hadj).M + (T.enSplitLeft hadj).F) +
      ((T.enSplitRight hadj).M + (T.enSplitRight hadj).F)) - (T.M + T.F) =
      (T.enSplitType hadj + (2 - |T.enSplitType hadj|)) * (T.enSplitDegree hadj : ℤ) := by
    calc (((T.enSplitLeft hadj).M + (T.enSplitLeft hadj).F) +
          ((T.enSplitRight hadj).M + (T.enSplitRight hadj).F)) - (T.M + T.F)
      _ = ((T.enSplitLeft hadj).M + (T.enSplitRight hadj).M) +
            ((T.enSplitLeft hadj).F + (T.enSplitRight hadj).F) - (T.M + T.F) := by ring
      _ = (T.M + T.enSplitType hadj * (T.enSplitDegree hadj : ℤ)) +
            (T.F + (2 - |T.enSplitType hadj|) * (T.enSplitDegree hadj : ℤ)) - (T.M + T.F) := by
          rw [T.M_enSplitEdge hadj, T.F_enSplitEdge hadj]
      _ = (T.enSplitType hadj + (2 - |T.enSplitType hadj|)) * (T.enSplitDegree hadj : ℤ) := by
          ring
  rw [hsum]
  exact dvd_mul_of_dvd_left (T.two_dvd_type_add_two_sub_abs hadj) _

/-- Parity equivalence for $M(\mathcal{T}) + F(\mathcal{T})$ across an edge EN-splitting. -/
theorem even_M_add_F_iff_enSplitEdge (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    Even (T.M + T.F) ↔
      Even (((T.enSplitLeft hadj).M + (T.enSplitLeft hadj).F) +
        ((T.enSplitRight hadj).M + (T.enSplitRight hadj).F)) := by
  rw [even_iff_two_dvd, even_iff_two_dvd]
  exact (T.modEq_M_add_F_enSplitEdge hadj).dvd_iff

/-- If both branches of an edge EN-splitting have even $M + F$, then $M(\mathcal{T}) +
F(\mathcal{T})$ is even. -/
theorem even_M_add_F_of_enSplitEdge (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (h₁ : Even ((T.enSplitLeft hadj).M + (T.enSplitLeft hadj).F))
    (h₂ : Even ((T.enSplitRight hadj).M + (T.enSplitRight hadj).F)) :
    Even (T.M + T.F) :=
  (T.even_M_add_F_iff_enSplitEdge hadj).mpr (h₁.add h₂)

end ENSplitEdge

end DecoratedTree

end Papers.arxiv_2409_11559
