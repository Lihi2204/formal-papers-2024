module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.SubsetAut
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Edge-Labeled Directed Graphs, Gram Graphs, and Complete Cayley Graphs

Graph-theoretic structures for *Recovering a group from few orbits* (`arXiv:2411.17434`) by
Dustin G. Mixon and Brantley Vose:

1. **Edge-labeled directed graphs (`\label{subsec:conventions}`)**: `EdgeLabeledDigraph` (directed
   graphs without multiple edges equipped with an edge-labeling function), bundled relabeling
   isomorphisms `EdgeLabeledDigraph.Iso`, label-preserving vertex automorphism groups
   `LabelPreservingAut`, and complete edge-labeled digraphs induced by level sets.
2. **Gram graphs and complete Cayley graphs (`\label{sec.abstract recovery}`)**: the Gram graph
   `gramGraph 𝕜 S` of a subset `S ⊆ V`, the injective homomorphism
   `subsetAutToLabelPreservingAut`, the complete Cayley graph `completeCayleyGraph G`, and the
   canonical group isomorphism `labelPreservingAutCompleteCayleyMulEquiv` identifying
   `LabelPreservingAut (completeCayleyGraph G)` with `G`.

## Main declarations

- Edge-labeled digraphs: `Papers.arxiv_2411_17434.EdgeLabeledDigraph`,
  `Papers.arxiv_2411_17434.EdgeLabeledDigraph.Iso`,
  `Papers.arxiv_2411_17434.LabelPreservingAut`,
  `Papers.arxiv_2411_17434.EdgeLabeledDigraph.Iso.mapLabelPreservingAut`,
  `Papers.arxiv_2411_17434.EdgeLabeledDigraph.Iso.labelPreservingAutMulEquiv`,
  `Papers.arxiv_2411_17434.EdgeLabeledDigraph.complete`,
  `Papers.arxiv_2411_17434.EdgeLabeledDigraph.completeIsoOfLevelSets`.
- Gram & Cayley graphs: `Papers.arxiv_2411_17434.gramGraph`,
  `Papers.arxiv_2411_17434.subsetAutToLabelPreservingAut`,
  `Papers.arxiv_2411_17434.subsetAutToLabelPreservingAut_injective`,
  `Papers.arxiv_2411_17434.completeCayleyGraph`,
  `Papers.arxiv_2411_17434.labelPreservingAutCompleteCayleyMulEquiv`.

## Source correspondence

- Section 1.2 (`\label{subsec:conventions}`): `EdgeLabeledDigraph`, `EdgeLabeledDigraph.Iso`.
- Section 2 (Gram graph definition and complete Cayley graph): `gramGraph`,
  `subsetAutToLabelPreservingAut`, `completeCayleyGraph`,
  `labelPreservingAutCompleteCayleyMulEquiv`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2411_17434

universe u v u₁ u₂ u₃ v₁ v₂ v₃

/-- An edge-labeled directed graph without multiple edges: consists of a vertex type `vert`, an
edge-label type `labelType`, an underlying `Digraph vert`, and a labeling function on its directed
edges. -/
structure EdgeLabeledDigraph where
  /-- The vertex type of the edge-labeled directed graph. -/
  vert : Type u
  /-- The edge-label type of the edge-labeled directed graph. -/
  labelType : Type v
  /-- The underlying directed graph without multiple edges. -/
  graph : Digraph vert
  /-- The function assigning a label in `labelType` to each directed edge `(u, v)`. -/
  edgeLabel : {e : vert × vert // graph.Adj e.1 e.2} → labelType

namespace EdgeLabeledDigraph

/-- An isomorphism between edge-labeled directed graphs `Γ₁` and `Γ₂`: a relation isomorphism
`f_V : Γ₁.graph.Adj ≃r Γ₂.graph.Adj` paired with a bijection of label sets
`f_L : Γ₁.labelType ≃ Γ₂.labelType` intertwining `edgeLabel` on every directed edge. -/
def Iso (Γ₁ : EdgeLabeledDigraph.{u₁, v₁}) (Γ₂ : EdgeLabeledDigraph.{u₂, v₂}) :
    Type (max (max u₁ u₂) (max v₁ v₂)) :=
  { p : RelIso Γ₁.graph.Adj Γ₂.graph.Adj × (Γ₁.labelType ≃ Γ₂.labelType) //
    ∀ (u v : Γ₁.vert) (h : Γ₁.graph.Adj u v),
      Γ₂.edgeLabel ⟨(p.1 u, p.1 v), p.1.map_rel_iff.2 h⟩ =
        p.2 (Γ₁.edgeLabel ⟨(u, v), h⟩) }

namespace Iso

variable {Γ₁ : EdgeLabeledDigraph.{u₁, v₁}} {Γ₂ : EdgeLabeledDigraph.{u₂, v₂}}
  {Γ₃ : EdgeLabeledDigraph.{u₃, v₃}}

/-- The underlying adjacency-preserving bijection `Γ₁.graph.Adj ≃r Γ₂.graph.Adj`. -/
def vertRelIso (e : Γ₁.Iso Γ₂) : RelIso Γ₁.graph.Adj Γ₂.graph.Adj := e.1.1

/-- The underlying bijection `Γ₁.vert ≃ Γ₂.vert` on vertex types. -/
def vertEquiv (e : Γ₁.Iso Γ₂) : Γ₁.vert ≃ Γ₂.vert := e.1.1.toEquiv

/-- The underlying bijection `Γ₁.labelType ≃ Γ₂.labelType` on edge-label types. -/
def labelEquiv (e : Γ₁.Iso Γ₂) : Γ₁.labelType ≃ Γ₂.labelType := e.1.2

@[simp, grind =] theorem vertRelIso_apply (e : Γ₁.Iso Γ₂) (x : Γ₁.vert) :
    e.vertRelIso x = e.vertEquiv x := rfl

/-- An isomorphism of edge-labeled digraphs preserves and reflects directed adjacency. -/
@[simp, grind =] theorem adj_iff (e : Γ₁.Iso Γ₂) {x y : Γ₁.vert} :
    Γ₂.graph.Adj (e.vertEquiv x) (e.vertEquiv y) ↔ Γ₁.graph.Adj x y :=
  e.vertRelIso.map_rel_iff

/-- An isomorphism of edge-labeled digraphs intertwines `edgeLabel` via `labelEquiv`. -/
@[simp, grind =] theorem map_edgeLabel (e : Γ₁.Iso Γ₂) (x y : Γ₁.vert) (h : Γ₁.graph.Adj x y) :
    Γ₂.edgeLabel ⟨(e.vertEquiv x, e.vertEquiv y), e.adj_iff.2 h⟩ =
      e.labelEquiv (Γ₁.edgeLabel ⟨(x, y), h⟩) := e.2 x y h

/-- Constructs an `EdgeLabeledDigraph.Iso` from a vertex bijection `fV`, a label bijection `fL`,
adjacency preservation, and label intertwining. -/
def mk' (fV : Γ₁.vert ≃ Γ₂.vert) (fL : Γ₁.labelType ≃ Γ₂.labelType)
    (hadj : ∀ x y : Γ₁.vert, Γ₂.graph.Adj (fV x) (fV y) ↔ Γ₁.graph.Adj x y)
    (hlbl : ∀ (x y : Γ₁.vert) (h : Γ₁.graph.Adj x y),
      Γ₂.edgeLabel ⟨(fV x, fV y), (hadj x y).2 h⟩ = fL (Γ₁.edgeLabel ⟨(x, y), h⟩)) : Γ₁.Iso Γ₂ :=
  ⟨(⟨fV, fun {a b} ↦ hadj a b⟩, fL), hlbl⟩

@[simp, grind =] theorem vertEquiv_mk' (fV : Γ₁.vert ≃ Γ₂.vert) (fL : Γ₁.labelType ≃ Γ₂.labelType)
    (hadj : ∀ x y : Γ₁.vert, Γ₂.graph.Adj (fV x) (fV y) ↔ Γ₁.graph.Adj x y)
    (hlbl : ∀ (x y : Γ₁.vert) (h : Γ₁.graph.Adj x y),
      Γ₂.edgeLabel ⟨(fV x, fV y), (hadj x y).2 h⟩ = fL (Γ₁.edgeLabel ⟨(x, y), h⟩)) :
    (mk' fV fL hadj hlbl).vertEquiv = fV := rfl

@[simp, grind =] theorem labelEquiv_mk' (fV : Γ₁.vert ≃ Γ₂.vert) (fL : Γ₁.labelType ≃ Γ₂.labelType)
    (hadj : ∀ x y : Γ₁.vert, Γ₂.graph.Adj (fV x) (fV y) ↔ Γ₁.graph.Adj x y)
    (hlbl : ∀ (x y : Γ₁.vert) (h : Γ₁.graph.Adj x y),
      Γ₂.edgeLabel ⟨(fV x, fV y), (hadj x y).2 h⟩ = fL (Γ₁.edgeLabel ⟨(x, y), h⟩)) :
    (mk' fV fL hadj hlbl).labelEquiv = fL := rfl

@[ext] theorem ext {e₁ e₂ : Γ₁.Iso Γ₂} (hV : ∀ x, e₁.vertEquiv x = e₂.vertEquiv x)
    (hL : ∀ l, e₁.labelEquiv l = e₂.labelEquiv l) : e₁ = e₂ :=
  Subtype.ext (Prod.ext (RelIso.ext hV) (Equiv.ext hL))

/-- The identity isomorphism of an edge-labeled directed graph. -/
def refl (Γ : EdgeLabeledDigraph.{u, v}) : Γ.Iso Γ :=
  mk' (Equiv.refl Γ.vert) (Equiv.refl Γ.labelType) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem vertEquiv_refl (Γ : EdgeLabeledDigraph.{u, v}) :
    (refl Γ).vertEquiv = Equiv.refl Γ.vert := rfl

@[simp] theorem labelEquiv_refl (Γ : EdgeLabeledDigraph.{u, v}) :
    (refl Γ).labelEquiv = Equiv.refl Γ.labelType := rfl

/-- The inverse of an isomorphism of edge-labeled directed graphs. -/
def symm (e : Γ₁.Iso Γ₂) : Γ₂.Iso Γ₁ :=
  mk' e.vertEquiv.symm e.labelEquiv.symm (fun x y ↦ by rw [← e.adj_iff]; simp) fun x y h ↦ by
    apply e.labelEquiv.injective
    rw [e.labelEquiv.apply_symm_apply, ← e.map_edgeLabel]
    congr 1
    exact Subtype.ext (Prod.ext (e.vertEquiv.apply_symm_apply x) (e.vertEquiv.apply_symm_apply y))

@[simp] theorem vertEquiv_symm (e : Γ₁.Iso Γ₂) : e.symm.vertEquiv = e.vertEquiv.symm := rfl

@[simp] theorem labelEquiv_symm (e : Γ₁.Iso Γ₂) : e.symm.labelEquiv = e.labelEquiv.symm := rfl

/-- Composition of isomorphisms of edge-labeled directed graphs. -/
def trans (e₁ : Γ₁.Iso Γ₂) (e₂ : Γ₂.Iso Γ₃) : Γ₁.Iso Γ₃ :=
  mk' (e₁.vertEquiv.trans e₂.vertEquiv) (e₁.labelEquiv.trans e₂.labelEquiv)
    (fun _ _ ↦ e₂.adj_iff.trans e₁.adj_iff) fun x y h ↦ by
      simp only [Equiv.trans_apply]
      rw [e₂.map_edgeLabel (e₁.vertEquiv x) (e₁.vertEquiv y) (e₁.adj_iff.2 h),
        e₁.map_edgeLabel x y h]

@[simp] theorem vertEquiv_trans (e₁ : Γ₁.Iso Γ₂) (e₂ : Γ₂.Iso Γ₃) :
    (e₁.trans e₂).vertEquiv = e₁.vertEquiv.trans e₂.vertEquiv := rfl

@[simp] theorem labelEquiv_trans (e₁ : Γ₁.Iso Γ₂) (e₂ : Γ₂.Iso Γ₃) :
    (e₁.trans e₂).labelEquiv = e₁.labelEquiv.trans e₂.labelEquiv := rfl

/-- Isomorphic edge-labeled directed graphs have the same vertex cardinality `Nat.card`. -/
theorem natCard_vert_eq (e : Γ₁.Iso Γ₂) : Nat.card Γ₁.vert = Nat.card Γ₂.vert :=
  Nat.card_congr e.vertEquiv

/-- Isomorphic edge-labeled directed graphs have the same label-set cardinality `Nat.card`. -/
theorem natCard_labelType_eq (e : Γ₁.Iso Γ₂) : Nat.card Γ₁.labelType = Nat.card Γ₂.labelType :=
  Nat.card_congr e.labelEquiv

end Iso

end EdgeLabeledDigraph

/-- The group of *label-preserving* graph automorphisms of `Γ : EdgeLabeledDigraph`: permutations
`σ` of `Γ.vert` preserving directed adjacency and preserving the exact edge label of every directed
edge. -/
def LabelPreservingAut (Γ : EdgeLabeledDigraph.{u, v}) : Subgroup (Equiv.Perm Γ.vert) where
  carrier :=
    {σ : Equiv.Perm Γ.vert |
      ∃ hadj : ∀ x y : Γ.vert, Γ.graph.Adj (σ x) (σ y) ↔ Γ.graph.Adj x y,
        ∀ (x y : Γ.vert) (h : Γ.graph.Adj x y),
          Γ.edgeLabel ⟨(σ x, σ y), (hadj x y).2 h⟩ = Γ.edgeLabel ⟨(x, y), h⟩}
  one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hσ_adj, hσ_lbl⟩ ⟨hτ_adj, hτ_lbl⟩
    refine ⟨fun x y ↦ (hσ_adj (τ x) (τ y)).trans (hτ_adj x y), fun x y h ↦ ?_⟩
    exact (hσ_lbl (τ x) (τ y) ((hτ_adj x y).2 h)).trans (hτ_lbl x y h)
  inv_mem' := by
    rintro σ ⟨hσ_adj, hσ_lbl⟩
    have hadj_inv : ∀ x y : Γ.vert, Γ.graph.Adj (σ⁻¹ x) (σ⁻¹ y) ↔ Γ.graph.Adj x y := by
      intro x y
      rw [← hσ_adj (σ⁻¹ x) (σ⁻¹ y)]
      simp
    refine ⟨hadj_inv, fun x y h ↦ ?_⟩
    refine (hσ_lbl (σ⁻¹ x) (σ⁻¹ y) ((hadj_inv x y).2 h)).symm.trans ?_
    congr 1
    exact Subtype.ext (Prod.ext (σ.apply_symm_apply x) (σ.apply_symm_apply y))

theorem labelPreservingAut_def (Γ : EdgeLabeledDigraph.{u, v}) :
    (LabelPreservingAut Γ : Set (Equiv.Perm Γ.vert)) =
      {σ : Equiv.Perm Γ.vert |
        ∃ hadj : ∀ x y : Γ.vert, Γ.graph.Adj (σ x) (σ y) ↔ Γ.graph.Adj x y,
          ∀ (x y : Γ.vert) (h : Γ.graph.Adj x y),
            Γ.edgeLabel ⟨(σ x, σ y), (hadj x y).2 h⟩ = Γ.edgeLabel ⟨(x, y), h⟩} := rfl

@[simp, grind =]
theorem mem_labelPreservingAut_iff {Γ : EdgeLabeledDigraph.{u, v}} {σ : Equiv.Perm Γ.vert} :
    σ ∈ LabelPreservingAut Γ ↔
      ∃ hadj : ∀ x y : Γ.vert, Γ.graph.Adj (σ x) (σ y) ↔ Γ.graph.Adj x y,
        ∀ (x y : Γ.vert) (h : Γ.graph.Adj x y),
          Γ.edgeLabel ⟨(σ x, σ y), (hadj x y).2 h⟩ = Γ.edgeLabel ⟨(x, y), h⟩ := Iff.rfl

/-- Any label-preserving automorphism preserves and reflects directed adjacency. -/
@[simp, grind =]
theorem LabelPreservingAut.adj_iff {Γ : EdgeLabeledDigraph.{u, v}} (σ : LabelPreservingAut Γ)
    {x y : Γ.vert} : Γ.graph.Adj (σ.1 x) (σ.1 y) ↔ Γ.graph.Adj x y :=
  σ.2.choose x y

/-- Any label-preserving automorphism fixes edge labels on all directed edges. -/
@[simp, grind =]
theorem LabelPreservingAut.map_edgeLabel {Γ : EdgeLabeledDigraph.{u, v}}
    (σ : LabelPreservingAut Γ) (x y : Γ.vert) (h : Γ.graph.Adj x y) :
    Γ.edgeLabel ⟨(σ.1 x, σ.1 y), (LabelPreservingAut.adj_iff σ).2 h⟩ =
      Γ.edgeLabel ⟨(x, y), h⟩ :=
  σ.2.choose_spec x y h

/-- Pushes a label-preserving automorphism forward along an isomorphism of edge-labeled digraphs
by conjugating along `f.vertEquiv`. -/
def EdgeLabeledDigraph.Iso.mapLabelPreservingAut {Γ₁ : EdgeLabeledDigraph.{u₁, v₁}}
    {Γ₂ : EdgeLabeledDigraph.{u₂, v₂}} (f : Γ₁.Iso Γ₂)
    (σ : LabelPreservingAut Γ₁) : LabelPreservingAut Γ₂ :=
  ⟨Equiv.permCongr f.vertEquiv σ.1, by
    have hadj : ∀ x y : Γ₂.vert,
        Γ₂.graph.Adj (Equiv.permCongr f.vertEquiv σ.1 x) (Equiv.permCongr f.vertEquiv σ.1 y) ↔
          Γ₂.graph.Adj x y := by
      intro x y
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, f.adj_iff, LabelPreservingAut.adj_iff,
        ← f.adj_iff, f.vertEquiv.apply_symm_apply, f.vertEquiv.apply_symm_apply]
    refine ⟨hadj, fun x y h ↦ ?_⟩
    have h₁ : Γ₁.graph.Adj (f.vertEquiv.symm x) (f.vertEquiv.symm y) := by
      rw [← f.adj_iff]
      simpa using h
    simp only [Equiv.permCongr_apply]
    rw [f.map_edgeLabel _ _ ((LabelPreservingAut.adj_iff σ).2 h₁),
      LabelPreservingAut.map_edgeLabel σ _ _ h₁, ← f.map_edgeLabel _ _ h₁]
    congr 1
    exact Subtype.ext (Prod.ext (f.vertEquiv.apply_symm_apply x)
      (f.vertEquiv.apply_symm_apply y))⟩

/-- Any isomorphism `e : Γ₁.Iso Γ₂` of edge-labeled directed graphs (even when `e` relabels edges
between distinct label sets) induces a group isomorphism
`LabelPreservingAut Γ₁ ≃* LabelPreservingAut Γ₂` by conjugating vertex permutations along
`e.vertEquiv`. -/
def EdgeLabeledDigraph.Iso.labelPreservingAutMulEquiv {Γ₁ : EdgeLabeledDigraph.{u₁, v₁}}
    {Γ₂ : EdgeLabeledDigraph.{u₂, v₂}} (e : Γ₁.Iso Γ₂) :
    LabelPreservingAut Γ₁ ≃* LabelPreservingAut Γ₂ where
  toFun := e.mapLabelPreservingAut
  invFun := e.symm.mapLabelPreservingAut
  left_inv σ := by ext x; simp [EdgeLabeledDigraph.Iso.mapLabelPreservingAut]
  right_inv τ := by ext x; simp [EdgeLabeledDigraph.Iso.mapLabelPreservingAut]
  map_mul' σ τ := by ext x; simp [EdgeLabeledDigraph.Iso.mapLabelPreservingAut]

@[simp, grind =] theorem EdgeLabeledDigraph.Iso.labelPreservingAutMulEquiv_apply_coe
    {Γ₁ : EdgeLabeledDigraph.{u₁, v₁}} {Γ₂ : EdgeLabeledDigraph.{u₂, v₂}}
    (e : Γ₁.Iso Γ₂) (σ : LabelPreservingAut Γ₁) (x : Γ₂.vert) :
    (e.labelPreservingAutMulEquiv σ).1 x = e.vertEquiv (σ.1 (e.vertEquiv.symm x)) := by
  rfl

namespace EdgeLabeledDigraph

/-- The complete edge-labeled directed graph on vertex type `α` with edge weights `w : α → α → β`
and edge-label set equal to the range `Set.range (Function.uncurry w)` of attained labels. -/
def complete (α : Type u) {β : Type v} (w : α → α → β) : EdgeLabeledDigraph.{u, v} where
  vert := α
  labelType := Set.range (Function.uncurry w)
  graph := ⊤
  edgeLabel e := ⟨w e.1.1 e.1.2, ⟨(e.1.1, e.1.2), rfl⟩⟩

@[simp]
theorem complete_vert (α : Type u) {β : Type v} (w : α → α → β) :
    (complete α w).vert = α := rfl

@[simp]
theorem complete_labelType (α : Type u) {β : Type v} (w : α → α → β) :
    (complete α w).labelType = Set.range (Function.uncurry w) := rfl

@[simp]
theorem complete_adj (α : Type u) {β : Type v} (w : α → α → β) (x y : α) :
    (complete α w).graph.Adj x y := trivial

@[simp]
theorem complete_edgeLabel_coe (α : Type u) {β : Type v} (w : α → α → β)
    (e : {p : α × α // (complete α w).graph.Adj p.1 p.2}) :
    ((complete α w).edgeLabel e).1 = w e.1.1 e.1.2 := rfl

/-- Two complete edge-labeled directed graphs `complete α₁ w₁` and `complete α₂ w₂` are isomorphic
along any vertex bijection `fV : α₁ ≃ α₂` under which `w₁` and `(x, y) ↦ w₂ (fV x) (fV y)` have
identical level sets on `α₁ × α₁`. -/
noncomputable def completeIsoOfLevelSets {α₁ : Type u₁} {α₂ : Type u₂}
    {β₁ : Type v₁} {β₂ : Type v₂} (w₁ : α₁ → α₁ → β₁) (w₂ : α₂ → α₂ → β₂) (fV : α₁ ≃ α₂)
    (hlvl : ∀ x₁ y₁ x₂ y₂ : α₁,
      w₁ x₁ y₁ = w₁ x₂ y₂ ↔ w₂ (fV x₁) (fV y₁) = w₂ (fV x₂) (fV y₂)) :
    (complete α₁ w₁).Iso (complete α₂ w₂) := by
  let fwd : Set.range (Function.uncurry w₁) → Set.range (Function.uncurry w₂) := fun l₁ ↦
    let p := Classical.choose l₁.2
    ⟨w₂ (fV p.1) (fV p.2), ⟨(fV p.1, fV p.2), rfl⟩⟩
  have hfwd_mk : ∀ x y : α₁,
      fwd ⟨w₁ x y, ⟨(x, y), rfl⟩⟩ = ⟨w₂ (fV x) (fV y), ⟨(fV x, fV y), rfl⟩⟩ := by
    intro x y
    apply Subtype.ext
    have hp : w₁ (Classical.choose (⟨(x, y), rfl⟩ : _ ∈ Set.range (Function.uncurry w₁))).1
        (Classical.choose (⟨(x, y), rfl⟩ : _ ∈ Set.range (Function.uncurry w₁))).2 = w₁ x y :=
      Classical.choose_spec (⟨(x, y), rfl⟩ : w₁ x y ∈ Set.range (Function.uncurry w₁))
    exact (hlvl _ _ x y).1 hp
  let bwd : Set.range (Function.uncurry w₂) → Set.range (Function.uncurry w₁) := fun l₂ ↦
    let q := Classical.choose l₂.2
    ⟨w₁ (fV.symm q.1) (fV.symm q.2), ⟨(fV.symm q.1, fV.symm q.2), rfl⟩⟩
  have hbwd_mk : ∀ x' y' : α₂,
      bwd ⟨w₂ x' y', ⟨(x', y'), rfl⟩⟩ =
        ⟨w₁ (fV.symm x') (fV.symm y'), ⟨(fV.symm x', fV.symm y'), rfl⟩⟩ := by
    intro x' y'
    apply Subtype.ext
    have hq : w₂ (Classical.choose (⟨(x', y'), rfl⟩ : _ ∈ Set.range (Function.uncurry w₂))).1
        (Classical.choose (⟨(x', y'), rfl⟩ : _ ∈ Set.range (Function.uncurry w₂))).2 = w₂ x' y' :=
      Classical.choose_spec (⟨(x', y'), rfl⟩ : w₂ x' y' ∈ Set.range (Function.uncurry w₂))
    rw [hlvl]
    simpa using hq
  let fL : Set.range (Function.uncurry w₁) ≃ Set.range (Function.uncurry w₂) :=
    { toFun := fwd
      invFun := bwd
      left_inv := by
        rintro ⟨_, ⟨⟨x, y⟩, rfl⟩⟩
        dsimp only [Function.uncurry_apply_pair]
        rw [hfwd_mk, hbwd_mk]
        exact Subtype.ext (by simp)
      right_inv := by
        rintro ⟨_, ⟨⟨x', y'⟩, rfl⟩⟩
        dsimp only [Function.uncurry_apply_pair]
        rw [hbwd_mk, hfwd_mk]
        exact Subtype.ext (by simp) }
  exact Iso.mk' fV fL (fun _ _ ↦ Iff.rfl) fun x y _ ↦ (hfwd_mk x y).symm

@[simp]
theorem vertEquiv_completeIsoOfLevelSets {α₁ : Type u₁} {α₂ : Type u₂}
    {β₁ : Type v₁} {β₂ : Type v₂} (w₁ : α₁ → α₁ → β₁) (w₂ : α₂ → α₂ → β₂) (fV : α₁ ≃ α₂)
    (hlvl : ∀ x₁ y₁ x₂ y₂ : α₁,
      w₁ x₁ y₁ = w₁ x₂ y₂ ↔ w₂ (fV x₁) (fV y₁) = w₂ (fV x₂) (fV y₂)) :
    (completeIsoOfLevelSets w₁ w₂ fV hlvl).vertEquiv = fV := rfl

end EdgeLabeledDigraph

/-- The **Gram graph** of a subset `S` of a `𝕜`-inner product space `V`: the complete edge-labeled
directed graph on vertex set `S` in which each directed edge `(s, t)` carries label `⟪s.1, t.1⟫_𝕜`.
-/
def gramGraph (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (S : Set V) : EdgeLabeledDigraph :=
  EdgeLabeledDigraph.complete S (fun s t : S ↦ ⟪s.1, t.1⟫_𝕜)

theorem gramGraph_def (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (S : Set V) :
    gramGraph 𝕜 S = EdgeLabeledDigraph.complete S (fun s t : S ↦ ⟪s.1, t.1⟫_𝕜) := rfl

theorem gramGraph_vert (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (S : Set V) : (gramGraph 𝕜 S).vert = S := rfl

@[simp] theorem gramGraph_adj {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {S : Set V} (s t : S) : (gramGraph 𝕜 S).graph.Adj s t := trivial

/-- Every subset automorphism `σ ∈ subsetAut 𝕜 S` preserves inner products on `S` and therefore
induces a label-preserving automorphism of `gramGraph 𝕜 S`. -/
def subsetAutToLabelPreservingAut (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (S : Set V) :
    subsetAut 𝕜 S →* LabelPreservingAut (gramGraph 𝕜 S) where
  toFun σ := ⟨σ.1, ⟨fun _ _ ↦ Iff.rfl, fun x y _ ↦ Subtype.ext (subsetAut_inner_eq σ x y)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem subsetAutToLabelPreservingAut_apply_coe {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set V} (σ : subsetAut 𝕜 S) (x : S) :
    (subsetAutToLabelPreservingAut 𝕜 S σ).1 x = σ.1 x := rfl

/-- The canonical group homomorphism `subsetAut 𝕜 S →* LabelPreservingAut (gramGraph 𝕜 S)` is
injective. -/
theorem subsetAutToLabelPreservingAut_injective (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (S : Set V) :
    Function.Injective (subsetAutToLabelPreservingAut 𝕜 S) := by
  intro σ τ hστ; ext x
  exact congrArg (fun ρ : LabelPreservingAut (gramGraph 𝕜 S) ↦ (ρ.1 x).1) hστ

/-- The **complete Cayley graph** of a group `G`: the complete edge-labeled directed graph on
vertex set `G` in which each directed edge `(h, k)` carries label `h⁻¹ * k`. -/
def completeCayleyGraph (G : Type*) [Group G] : EdgeLabeledDigraph :=
  EdgeLabeledDigraph.complete G (fun h k : G ↦ h⁻¹ * k)

theorem completeCayleyGraph_def (G : Type*) [Group G] :
    completeCayleyGraph G = EdgeLabeledDigraph.complete G (fun h k : G ↦ h⁻¹ * k) := rfl

theorem completeCayleyGraph_vert (G : Type*) [Group G] :
    (completeCayleyGraph G).vert = G := rfl

@[simp] theorem completeCayleyGraph_adj (G : Type*) [Group G] (h k : G) :
    (completeCayleyGraph G).graph.Adj h k := trivial

/-- The group of label-preserving graph automorphisms of `completeCayleyGraph G` is canonically
isomorphic to `G` via evaluation at `1` (whose inverse acts by left multiplication). -/
def labelPreservingAutCompleteCayleyMulEquiv (G : Type*) [Group G] :
    LabelPreservingAut (completeCayleyGraph G) ≃* G := by
  let valG : (completeCayleyGraph G).vert → G := id
  have hmul_eq : ∀ (σ : LabelPreservingAut (completeCayleyGraph G)) (k : G),
      valG (σ.1 k) = valG (σ.1 (1 : G)) * k := by
    intro σ k
    have hlbl : (valG (σ.1 (1 : G)))⁻¹ * valG (σ.1 k) = (1 : G)⁻¹ * k :=
      congrArg Subtype.val (LabelPreservingAut.map_edgeLabel σ (1 : G) k trivial)
    calc
      valG (σ.1 k) = valG (σ.1 (1 : G)) * ((valG (σ.1 (1 : G)))⁻¹ * valG (σ.1 k)) :=
        (mul_inv_cancel_left (valG (σ.1 (1 : G))) (valG (σ.1 k))).symm
      _ = valG (σ.1 (1 : G)) * k := by rw [hlbl, inv_one, one_mul]
  refine
    { toFun := fun σ ↦ valG (σ.1 (1 : G))
      invFun := fun g ↦
        ⟨(Equiv.mulLeft g : Equiv.Perm G), ⟨fun _ _ ↦ Iff.rfl,
          fun (h : G) (k : G) _ ↦ Subtype.ext <| by
            change (g * h)⁻¹ * (g * k) = h⁻¹ * k
            group⟩⟩
      left_inv := fun σ ↦ by ext (k : G); exact (hmul_eq σ k).symm
      right_inv := fun g ↦ mul_one g
      map_mul' := fun σ τ ↦ hmul_eq σ (valG (τ.1 (1 : G))) }

@[simp, grind =] theorem labelPreservingAutCompleteCayleyMulEquiv_apply {G : Type*} [Group G]
    (σ : LabelPreservingAut (completeCayleyGraph G)) :
    labelPreservingAutCompleteCayleyMulEquiv G σ = σ.1 (1 : G) := rfl

@[simp, grind =] theorem labelPreservingAutCompleteCayleyMulEquiv_symm_apply_coe {G : Type*}
    [Group G] (g h : G) :
    ((labelPreservingAutCompleteCayleyMulEquiv G).symm g).1 h = g * h := rfl

end Papers.arxiv_2411_17434
