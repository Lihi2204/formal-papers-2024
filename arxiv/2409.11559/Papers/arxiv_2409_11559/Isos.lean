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

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Papers.arxiv_2409_11559.Basic

/-!
# Decorated Trees: Isomorphisms and Invariance

This module formalizes isomorphisms of decorated, pseudo-rooted, and rooted trees under standard
Lean axioms, together with invariance of all core tree invariants, following Cassou-Noguès and
Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.Iso`: isomorphisms between decorated trees, with
  `refl`, `symm`, `trans`, and invariance theorems (`valency_eq`, `bigQ_eq`, `adjDet_eq`,
  `edgeDet_eq`, `xHatVal_eq`, `xVal_eq`, `mult_eq`, `M_eq`, `pVal_eq`, `arrowF_eq`, `F_eq`,
  `pathDet_eq`, `isLinearPath_iff`, `isPseudoRoot_iff`, `isRoot_iff`).
* `Papers.arxiv_2409_11559.PseudoRootedTree.Iso`: isomorphisms of pseudo-rooted trees.
* `Papers.arxiv_2409_11559.RootedTree.Iso`: isomorphisms of rooted trees.

## Source correspondence

* Tree isomorphisms and invariance — `DecoratedTree.Iso`, `PseudoRootedTree.Iso`,
  `RootedTree.Iso`, `DecoratedTree.Iso.M_eq`, `DecoratedTree.Iso.F_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11559

universe u v w

namespace DecoratedTree

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a with | h a₁ a₂ =>
  induction b with | h b₁ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem sym2_mem_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {x : α} {e : Sym2 α} : f x ∈ Sym2.map f e ↔ x ∈ e := by
  induction e with | h a b =>
  simp only [Sym2.map_mk, Sym2.mem_iff, hf.eq_iff]

/-- An isomorphism between two decorated trees `T₁` and `T₂` consists of bijections between their
vertex and arrow sets inducing a graph isomorphism and preserving `f` and `q`. -/
structure Iso {V₁ A₁ : Type u} {V₂ A₂ : Type v} [Fintype V₁] [Fintype A₁]
    [Fintype V₂] [Fintype A₂] (T₁ : DecoratedTree V₁ A₁) (T₂ : DecoratedTree V₂ A₂) where
  /-- Bijection between vertex sets. -/
  vertEquiv : V₁ ≃ V₂
  /-- Bijection between arrow sets. -/
  arrowEquiv : A₁ ≃ A₂
  /-- Adjacency equivalence under `vertEquiv ⊕ arrowEquiv`. -/
  adj_iff : ∀ x y : V₁ ⊕ A₁,
    T₂.graph.Adj (Equiv.sumCongr vertEquiv arrowEquiv x)
      (Equiv.sumCongr vertEquiv arrowEquiv y) ↔ T₁.graph.Adj x y
  /-- Preservation of arrow decorations. -/
  f_map : ∀ α : A₁, T₂.f (arrowEquiv α) = T₁.f α
  /-- Preservation of edge-endpoint decorations. -/
  adjDec_map : ∀ {x y : V₁ ⊕ A₁} (h₁ : T₁.graph.Adj x y)
    (h₂ : T₂.graph.Adj (Equiv.sumCongr vertEquiv arrowEquiv x)
      (Equiv.sumCongr vertEquiv arrowEquiv y)),
    T₂.adjDec h₂ = T₁.adjDec h₁

namespace Iso

section BasicOps

variable {V₁ A₁ : Type u} {V₂ A₂ : Type v} {V₃ A₃ : Type w}
  [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂] [Fintype V₃] [Fintype A₃]
  {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂} {T₃ : DecoratedTree V₃ A₃}

/-- The induced bijection on `0`-cells `V₁ ⊕ A₁ ≃ V₂ ⊕ A₂`. -/
abbrev cellEquiv (φ : T₁.Iso T₂) : (V₁ ⊕ A₁) ≃ (V₂ ⊕ A₂) :=
  Equiv.sumCongr φ.vertEquiv φ.arrowEquiv

@[simp] theorem cellEquiv_inl (φ : T₁.Iso T₂) (v : V₁) :
    φ.cellEquiv (.inl v) = .inl (φ.vertEquiv v) := rfl

@[simp] theorem cellEquiv_inr (φ : T₁.Iso T₂) (α : A₁) :
    φ.cellEquiv (.inr α) = .inr (φ.arrowEquiv α) := rfl

theorem map_adj_iff (φ : T₁.Iso T₂) (x y : V₁ ⊕ A₁) :
    T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv y) ↔ T₁.graph.Adj x y := φ.adj_iff x y

/-- The induced graph isomorphism `T₁.graph ≃g T₂.graph`. -/
def graphIso (φ : T₁.Iso T₂) : T₁.graph ≃g T₂.graph where
  toEquiv := φ.cellEquiv
  map_rel_iff' := φ.adj_iff _ _

@[simp] theorem graphIso_apply (φ : T₁.Iso T₂) (x : V₁ ⊕ A₁) : φ.graphIso x = φ.cellEquiv x := rfl

theorem graphIso_toHom_coe (φ : T₁.Iso T₂) :
    (φ.graphIso.toHom : V₁ ⊕ A₁ → V₂ ⊕ A₂) = φ.cellEquiv := rfl

@[simp] theorem f_apply (φ : T₁.Iso T₂) (α : A₁) : T₂.f (φ.arrowEquiv α) = T₁.f α := φ.f_map α

@[simp] theorem adjDec_apply (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (h₁ : T₁.graph.Adj x y)
    (h₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv y)) : T₂.adjDec h₂ = T₁.adjDec h₁ :=
  φ.adjDec_map h₁ h₂

/-- Identity isomorphism of a decorated tree. -/
def refl (T : DecoratedTree V₁ A₁) : T.Iso T where
  vertEquiv := Equiv.refl V₁
  arrowEquiv := Equiv.refl A₁
  adj_iff x y := by simp
  f_map _ := rfl
  adjDec_map h₁ h₂ := adjDec_congr T (by simp) (by simp) h₂ h₁

/-- Inverse of a decorated tree isomorphism. -/
def symm (φ : T₁.Iso T₂) : T₂.Iso T₁ where
  vertEquiv := φ.vertEquiv.symm
  arrowEquiv := φ.arrowEquiv.symm
  adj_iff x y := by
    have heq := (φ.adj_iff (φ.cellEquiv.symm x) (φ.cellEquiv.symm y)).symm
    simpa [cellEquiv, Equiv.sumCongr_symm] using heq
  f_map α := (φ.f_map (φ.arrowEquiv.symm α)).symm.trans (by simp)
  adjDec_map {x y} h₂ h₁ := by
    have h2' : T₂.graph.Adj (φ.cellEquiv (φ.cellEquiv.symm x))
        (φ.cellEquiv (φ.cellEquiv.symm y)) := by
      simpa [cellEquiv, Equiv.sumCongr_symm] using h₂
    exact (φ.adjDec_map h₁ h2').symm.trans
      (adjDec_congr T₂ (φ.cellEquiv.apply_symm_apply x) (φ.cellEquiv.apply_symm_apply y) h2' h₂)

/-- Composition of two decorated tree isomorphisms. -/
def trans (φ : T₁.Iso T₂) (ψ : T₂.Iso T₃) : T₁.Iso T₃ where
  vertEquiv := φ.vertEquiv.trans ψ.vertEquiv
  arrowEquiv := φ.arrowEquiv.trans ψ.arrowEquiv
  adj_iff x y := by
    simpa [cellEquiv, Equiv.sumCongr_trans] using
      (ψ.adj_iff (φ.cellEquiv x) (φ.cellEquiv y)).trans (φ.adj_iff x y)
  f_map α := (ψ.f_map (φ.arrowEquiv α)).trans (φ.f_map α)
  adjDec_map {x y} h₁ h₃ := by
    have h₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv y) := (φ.adj_iff x y).mpr h₁
    have h3' : T₃.graph.Adj (ψ.cellEquiv (φ.cellEquiv x))
        (ψ.cellEquiv (φ.cellEquiv y)) := by
      simpa [cellEquiv, Equiv.sumCongr_trans] using h₃
    exact ((adjDec_congr T₃ (by simp) (by simp) h₃ h3').trans
      (ψ.adjDec_map h₂ h3')).trans (φ.adjDec_map h₁ h₂)

end BasicOps

section Invariance

variable {V₁ A₁ : Type u} {V₂ A₂ : Type v} [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
  {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂}

private theorem map_edgeSet_iff (φ : T₁.Iso T₂) (e : Sym2 (V₁ ⊕ A₁)) :
    e.map φ.cellEquiv ∈ T₂.graph.edgeSet ↔ e ∈ T₁.graph.edgeSet := by
  induction e with | h a b => simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, φ.map_adj_iff]

private theorem symm_map_edgeSet_iff (φ : T₁.Iso T₂) (e : Sym2 (V₂ ⊕ A₂)) :
    e.map φ.cellEquiv.symm ∈ T₁.graph.edgeSet ↔ e ∈ T₂.graph.edgeSet := by
  have h := φ.map_edgeSet_iff (e.map φ.cellEquiv.symm)
  simpa [Sym2.map_map] using h.symm

theorem incDec_eq (φ : T₁.Iso T₂) {e : Sym2 (V₁ ⊕ A₁)} {x : V₁ ⊕ A₁}
    (he₁ : e ∈ T₁.graph.edgeSet) (hx₁ : x ∈ e)
    (he₂ : e.map φ.cellEquiv ∈ T₂.graph.edgeSet) (hx₂ : φ.cellEquiv x ∈ e.map φ.cellEquiv) :
    T₂.incDec he₂ hx₂ = T₁.incDec he₁ hx₁ := by
  rw [T₂.incDec_eq_adjDec_other he₂ hx₂, T₁.incDec_eq_adjDec_other he₁ hx₁]
  have hother : Sym2.Mem.other hx₂ = φ.cellEquiv (Sym2.Mem.other hx₁) := by
    have h3 : (s(x, Sym2.Mem.other hx₁) : Sym2 (V₁ ⊕ A₁)).map φ.cellEquiv =
        s(φ.cellEquiv x, Sym2.Mem.other hx₂) :=
      (Sym2.other_spec hx₁).symm ▸ (Sym2.other_spec hx₂).symm
    rw [Sym2.map_mk] at h3
    rcases Sym2.eq_iff.mp h3 with ⟨_, h⟩ | ⟨h1', h2'⟩ <;> [exact h.symm; exact (h2'.trans h1').symm]
  have hadj₁ : T₁.graph.Adj x (Sym2.Mem.other hx₁) :=
    T₁.graph.mem_edgeSet.mp ((Sym2.other_spec hx₁).symm ▸ he₁)
  have hadj₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv (Sym2.Mem.other hx₁)) :=
    (φ.adj_iff x (Sym2.Mem.other hx₁)).mpr hadj₁
  exact (adjDec_congr T₂ rfl hother _ hadj₂).trans (φ.adjDec_apply hadj₁ hadj₂)

theorem valency_eq (φ : T₁.Iso T₂) (x : V₁ ⊕ A₁) :
    T₂.valency (φ.cellEquiv x) = T₁.valency x := by
  rw [T₁.valency_eq_ncard_neighborSet, T₂.valency_eq_ncard_neighborSet]
  refine (Set.ncard_congr'
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.cellEquiv y,
        by rw [SimpleGraph.mem_neighborSet, φ.adj_iff]; exact hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨φ.cellEquiv.symm z, by
        rw [SimpleGraph.mem_neighborSet, ← φ.adj_iff, φ.cellEquiv.apply_symm_apply]; exact hz⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.cellEquiv.symm_apply_apply y)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (φ.cellEquiv.apply_symm_apply z) }).symm

theorem mem_zeroArrows_iff (φ : T₁.Iso T₂) (α : A₁) :
    φ.arrowEquiv α ∈ T₂.zeroArrows ↔ α ∈ T₁.zeroArrows := by
  simp [T₁.mem_zeroArrows, T₂.mem_zeroArrows]

theorem mem_nonZeroArrows_iff (φ : T₁.Iso T₂) (α : A₁) :
    φ.arrowEquiv α ∈ T₂.nonZeroArrows ↔ α ∈ T₁.nonZeroArrows := by
  simp [T₁.mem_nonZeroArrows, T₂.mem_nonZeroArrows]

theorem isZeroCell_iff (φ : T₁.Iso T₂) (x : V₁ ⊕ A₁) :
    T₂.IsZeroCell (φ.cellEquiv x) ↔ T₁.IsZeroCell x := by
  cases x <;> simp [T₁.isZeroCell_inl, T₂.isZeroCell_inl, T₁.isZeroCell_inr, T₂.isZeroCell_inr]

private theorem isPath_map_iff (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (p : T₁.graph.Walk x y) :
    (p.map φ.graphIso.toHom).IsPath ↔ p.IsPath := by
  simp only [SimpleGraph.Walk.isPath_def]
  rw [SimpleGraph.Walk.support_map]
  change (p.support.map φ.cellEquiv).Nodup ↔ p.support.Nodup
  exact List.nodup_map_iff φ.cellEquiv.injective

theorem uniquePath_map (φ : T₁.Iso T₂) (x y : V₁ ⊕ A₁) :
    T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y) =
      (T₁.uniquePath x y).map φ.graphIso.toHom :=
  T₂.uniquePath_eq_of_isPath
    ((isPath_map_iff φ (T₁.uniquePath x y)).mpr (T₁.uniquePath_isPath x y))

private theorem uniquePath_edges_map (φ : T₁.Iso T₂) (x y : V₁ ⊕ A₁) :
    (T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y)).edges =
      (T₁.uniquePath x y).edges.map (Sym2.map φ.cellEquiv) := by
  have h := congrArg SimpleGraph.Walk.edges (φ.uniquePath_map x y)
  exact h.trans (SimpleGraph.Walk.edges_map φ.graphIso.toHom (T₁.uniquePath x y))

private theorem uniquePath_length_map (φ : T₁.Iso T₂) (x y : V₁ ⊕ A₁) :
    (T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y)).length = (T₁.uniquePath x y).length :=
  (congrArg SimpleGraph.Walk.length (φ.uniquePath_map x y)).trans
    (SimpleGraph.Walk.length_map φ.graphIso.toHom (T₁.uniquePath x y))

private theorem uniquePath_getVert_map (φ : T₁.Iso T₂) (x y : V₁ ⊕ A₁) (i : ℕ) :
    (T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y)).getVert i =
      φ.cellEquiv ((T₁.uniquePath x y).getVert i) :=
  (congrArg (fun w ↦ SimpleGraph.Walk.getVert w i) (φ.uniquePath_map x y)).trans
    (SimpleGraph.Walk.getVert_map φ.graphIso.toHom (T₁.uniquePath x y) i)

private theorem prod_incEdge_eq (φ : T₁.Iso T₂) (x : V₁ ⊕ A₁)
    (P₁ : Sym2 (V₁ ⊕ A₁) → Prop) (P₂ : Sym2 (V₂ ⊕ A₂) → Prop)
    (hP : ∀ e : Sym2 (V₁ ⊕ A₁), P₂ (e.map φ.cellEquiv) ↔ P₁ e) :
    (∏ ε ∈ (Set.toFinite { ε : { ε : Sym2 (V₂ ⊕ A₂) // ε ∈ T₂.graph.edgeSet ∧ φ.cellEquiv x ∈ ε } |
        P₂ ε.1 }).toFinset, T₂.incDec ε.2.1 ε.2.2) =
      ∏ ε ∈ (Set.toFinite { ε : { ε : Sym2 (V₁ ⊕ A₁) // ε ∈ T₁.graph.edgeSet ∧ x ∈ ε } |
        P₁ ε.1 }).toFinset, T₁.incDec ε.2.1 ε.2.2 := by
  classical
  symm
  refine Finset.prod_bij
    (fun e' _ ↦ ⟨e'.1.map φ.cellEquiv,
      (φ.map_edgeSet_iff e'.1).mpr e'.2.1, (sym2_mem_map_iff φ.cellEquiv.injective).mpr e'.2.2⟩)
    (fun e' he' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he' ⊢
      exact (hP e'.1).mpr he')
    (fun _ _ _ _ heq ↦ Subtype.ext
      (sym2_map_injective φ.cellEquiv.injective (congrArg Subtype.val heq)))
    (fun e' he' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he'
      let e0 := e'.1.map φ.cellEquiv.symm
      have he0_map : e0.map φ.cellEquiv = e'.1 := by simp [e0, Sym2.map_map]
      have hx0 : x ∈ e0 := by
        rw [← φ.cellEquiv.symm_apply_apply x]
        exact (sym2_mem_map_iff φ.cellEquiv.symm.injective).mpr e'.2.2
      refine ⟨⟨e0, (φ.symm_map_edgeSet_iff e'.1).mpr e'.2.1, hx0⟩, ?_, Subtype.ext he0_map⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (hP e0).mp (he0_map ▸ he'))
    (fun e' _ ↦ (φ.incDec_eq e'.2.1 e'.2.2 _ _).symm)

theorem bigQ_eq (φ : T₁.Iso T₂) {e : Sym2 (V₁ ⊕ A₁)} {x : V₁ ⊕ A₁}
    (he₁ : e ∈ T₁.graph.edgeSet) (hx₁ : x ∈ e)
    (he₂ : e.map φ.cellEquiv ∈ T₂.graph.edgeSet) (hx₂ : φ.cellEquiv x ∈ e.map φ.cellEquiv) :
    T₂.bigQ he₂ hx₂ = T₁.bigQ he₁ hx₁ := by
  rw [T₁.bigQ_def, T₂.bigQ_def]
  exact φ.prod_incEdge_eq x (· ≠ e) (· ≠ e.map φ.cellEquiv) fun e0 ↦
    not_congr (sym2_map_injective φ.cellEquiv.injective).eq_iff

theorem adjBigQ_eq (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁}
    (h₁ : T₁.graph.Adj x y) (h₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv y)) :
    T₂.adjBigQ h₂ = T₁.adjBigQ h₁ := by
  rw [← T₂.bigQ_mk h₂, ← T₁.bigQ_mk h₁]
  exact φ.bigQ_eq (T₁.graph.mem_edgeSet.mpr h₁) (Sym2.mem_mk_left x y)
    (T₂.graph.mem_edgeSet.mpr h₂) (Sym2.mem_mk_left (φ.cellEquiv x) (φ.cellEquiv y))

theorem adjDet_eq (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁}
    (h₁ : T₁.graph.Adj x y) (h₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv y)) :
    T₂.adjDet h₂ = T₁.adjDet h₁ := by
  rw [T₁.adjDet_def, T₂.adjDet_def, φ.adjDec_apply h₁ h₂, φ.adjDec_apply h₁.symm h₂.symm,
    φ.adjBigQ_eq h₁ h₂, φ.adjBigQ_eq h₁.symm h₂.symm]

theorem edgeDet_eq (φ : T₁.Iso T₂) {e : Sym2 (V₁ ⊕ A₁)}
    (he₁ : e ∈ T₁.graph.edgeSet) (he₂ : e.map φ.cellEquiv ∈ T₂.graph.edgeSet) :
    T₂.edgeDet he₂ = T₁.edgeDet he₁ := by
  induction e with | h a b =>
  have h₁ : T₁.graph.Adj a b := T₁.graph.mem_edgeSet.mp he₁
  have h₂ : T₂.graph.Adj (φ.cellEquiv a) (φ.cellEquiv b) := (φ.adj_iff a b).mpr h₁
  change T₂.edgeDet (T₂.graph.mem_edgeSet.mpr h₂) = T₁.edgeDet (T₁.graph.mem_edgeSet.mpr h₁)
  rw [T₂.edgeDet_mk h₂, T₁.edgeDet_mk h₁]
  exact φ.adjDet_eq h₁ h₂

theorem pathBigQ_eq (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (p : T₁.graph.Walk x y) (u : V₁ ⊕ A₁) :
    T₂.pathBigQ (p.map φ.graphIso.toHom) (φ.cellEquiv u) = T₁.pathBigQ p u := by
  rw [T₁.pathBigQ_def, T₂.pathBigQ_def]
  exact φ.prod_incEdge_eq u (· ∉ p.edges) (· ∉ (p.map φ.graphIso.toHom).edges) fun e0 ↦ by
    rw [SimpleGraph.Walk.edges_map, graphIso_toHom_coe, List.mem_map]
    exact not_congr ⟨fun ⟨e', he', heq⟩ ↦ sym2_map_injective φ.cellEquiv.injective heq ▸ he',
      fun hm ↦ ⟨e0, hm, rfl⟩⟩

private theorem pathBigQ_uniquePath_eq (φ : T₁.Iso T₂) (x y u : V₁ ⊕ A₁) :
    T₂.pathBigQ (T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y)) (φ.cellEquiv u) =
      T₁.pathBigQ (T₁.uniquePath x y) u := by
  rw [T₁.pathBigQ_def, T₂.pathBigQ_def]
  exact φ.prod_incEdge_eq u (· ∉ (T₁.uniquePath x y).edges)
    (· ∉ (T₂.uniquePath (φ.cellEquiv x) (φ.cellEquiv y)).edges) fun e0 ↦ by
      rw [φ.uniquePath_edges_map, List.mem_map]
      exact not_congr ⟨fun ⟨e', he', heq⟩ ↦ sym2_map_injective φ.cellEquiv.injective heq ▸ he',
        fun hm ↦ ⟨e0, hm, rfl⟩⟩

theorem pathQStar_eq (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (p : T₁.graph.Walk x y) :
    T₂.pathQStar (p.map φ.graphIso.toHom) = T₁.pathQStar p := by
  rw [T₁.pathQStar_def, T₂.pathQStar_def, SimpleGraph.Walk.length_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv : (p.map φ.graphIso.toHom).getVert i = φ.cellEquiv (p.getVert i) := by
    rw [SimpleGraph.Walk.getVert_map]; rfl
  rw [hv]
  exact φ.pathBigQ_eq p (p.getVert i)

theorem xHatVal_eq (φ : T₁.Iso T₂) (v : V₁ ⊕ A₁) (α : A₁)
    (hne₁ : v ≠ .inr α) (hne₂ : φ.cellEquiv v ≠ .inr (φ.arrowEquiv α)) :
    T₂.xHatVal (φ.cellEquiv v) (φ.arrowEquiv α) hne₂ = T₁.xHatVal v α hne₁ := by
  rw [T₁.xHatVal_eq_f_mul_pathQStar, T₂.xHatVal_eq_f_mul_pathQStar, φ.f_apply]
  congr 1
  change T₂.pathQStar (T₂.uniquePath (φ.cellEquiv v) (φ.cellEquiv (.inr α))) = _
  rw [T₁.pathQStar_def, T₂.pathQStar_def, φ.uniquePath_length_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [φ.uniquePath_getVert_map, φ.pathBigQ_uniquePath_eq]

theorem xVal_eq (φ : T₁.Iso T₂) (v : V₁ ⊕ A₁) (α : A₁)
    (hne₁ : v ≠ .inr α) (hne₂ : φ.cellEquiv v ≠ .inr (φ.arrowEquiv α)) :
    T₂.xVal (φ.cellEquiv v) (φ.arrowEquiv α) hne₂ = T₁.xVal v α hne₁ := by
  have hnil₁ : ¬(T₁.uniquePath v (.inr α)).Nil := SimpleGraph.Walk.not_nil_of_ne hne₁
  have hnil₂ : ¬(T₂.uniquePath (φ.cellEquiv v) (.inr (φ.arrowEquiv α))).Nil :=
    SimpleGraph.Walk.not_nil_of_ne hne₂
  rw [T₁.xVal_eq_adjBigQ_mul_xHatVal, T₂.xVal_eq_adjBigQ_mul_xHatVal, φ.xHatVal_eq v α hne₁ hne₂]
  congr 1
  have hsnd : (T₂.uniquePath (φ.cellEquiv v) (.inr (φ.arrowEquiv α))).snd =
      φ.cellEquiv (T₁.uniquePath v (.inr α)).snd := φ.uniquePath_getVert_map v (.inr α) 1
  have hadj₁ := (T₁.uniquePath v (.inr α)).adj_snd hnil₁
  have hadj₂ := (T₂.uniquePath (φ.cellEquiv v) (.inr (φ.arrowEquiv α))).adj_snd hnil₂
  have hgen : ∀ (z : V₂ ⊕ A₂) (hz : T₂.graph.Adj (φ.cellEquiv v) z),
      z = φ.cellEquiv (T₁.uniquePath v (.inr α)).snd → T₂.adjBigQ hz = T₁.adjBigQ hadj₁ := by
    rintro z hz rfl; exact φ.adjBigQ_eq hadj₁ hz
  exact hgen _ hadj₂ hsnd

theorem mult_eq (φ : T₁.Iso T₂) (v : V₁ ⊕ A₁) :
    T₂.mult (φ.cellEquiv v) = T₁.mult v := by
  classical
  rw [T₁.mult_eq_sum_all_arrows_ne, T₂.mult_eq_sum_all_arrows_ne]
  symm
  refine Finset.sum_bij
    (fun α _ ↦ ⟨φ.arrowEquiv α.1, fun heq ↦ α.2 (φ.cellEquiv.injective heq)⟩)
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ heq ↦ Subtype.ext (φ.arrowEquiv.injective (congrArg Subtype.val heq)))
    (fun β _ ↦ ⟨⟨φ.arrowEquiv.symm β.1, fun heq ↦
      β.2 (by simpa using congrArg φ.cellEquiv heq)⟩, by simp, Subtype.ext (by simp)⟩)
    (fun α _ ↦ (φ.xVal_eq v α.1 α.2 _).symm)

theorem M_eq (φ : T₁.Iso T₂) : T₂.M = T₁.M := by
  classical
  rw [T₁.M_def, T₂.M_def]; congr 1; symm
  refine Finset.sum_bij (fun x _ ↦ φ.cellEquiv x)
    (fun x hx ↦ by rw [T₁.mem_zeroCells] at hx; rw [T₂.mem_zeroCells, φ.isZeroCell_iff]; exact hx)
    (fun _ _ _ _ heq ↦ φ.cellEquiv.injective heq)
    (fun y hy ↦ by
      rw [T₂.mem_zeroCells] at hy
      exact ⟨φ.cellEquiv.symm y,
        by rw [T₁.mem_zeroCells, ← φ.isZeroCell_iff, φ.cellEquiv.apply_symm_apply]; exact hy,
        φ.cellEquiv.apply_symm_apply y⟩)
    (fun x _ ↦ by rw [φ.mult_eq x, φ.valency_eq x])

theorem pVal_eq (φ : T₁.Iso T₂) (u : V₁ ⊕ A₁) (e : Sym2 (V₁ ⊕ A₁)) :
    T₂.pVal (φ.cellEquiv u) (e.map φ.cellEquiv) = T₁.pVal u e := by
  classical
  rw [T₁.pVal_def, T₂.pVal_def]; symm
  have hmem_iff : ∀ α : A₁, φ.arrowEquiv α ∈ T₂.arrowDir (φ.cellEquiv u) (e.map φ.cellEquiv) ↔
      α ∈ T₁.arrowDir u e := fun α ↦ by
    rw [T₁.mem_arrowDir, T₂.mem_arrowDir, φ.mem_nonZeroArrows_iff]
    refine and_congr_right fun _ ↦ ?_
    change e.map φ.cellEquiv ∈
      (T₂.uniquePath (φ.cellEquiv u) (φ.cellEquiv (.inr α))).edges ↔ _
    rw [φ.uniquePath_edges_map, List.mem_map]
    exact ⟨fun ⟨_, he0, heq⟩ ↦ (sym2_map_injective φ.cellEquiv.injective heq) ▸ he0,
      fun hm ↦ ⟨e, hm, rfl⟩⟩
  refine Finset.sum_bij
    (fun α _ ↦ ⟨φ.arrowEquiv α.1, (hmem_iff α.1).mpr α.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ Subtype.ext (φ.arrowEquiv.injective (congrArg Subtype.val heq)))
    (fun β _ ↦ ⟨⟨φ.arrowEquiv.symm β.1,
      (hmem_iff (φ.arrowEquiv.symm β.1)).mp (by simpa using β.2)⟩, Finset.mem_attach _ _,
      Subtype.ext (by simp)⟩)
    (fun α _ ↦ (φ.xHatVal_eq u α.1 (T₁.ne_inr_of_mem_arrowDir α.2) _).symm)

theorem arrowF_eq (φ : T₁.Iso T₂) (α : A₁) :
    T₂.arrowF (φ.arrowEquiv α) = T₁.arrowF α := by
  rw [T₁.arrowF_def, T₂.arrowF_def, φ.f_apply]
  have hedge : T₂.arrowEdge (φ.arrowEquiv α) = (T₁.arrowEdge α).map φ.cellEquiv := by
    have h1 := (T₁.arrowEdge_spec α).1
    exact ((T₂.mem_incidenceSet_inr_iff).mp
      ⟨(φ.map_edgeSet_iff _).mpr h1.1, (sym2_mem_map_iff φ.cellEquiv.injective).mpr h1.2⟩).symm
  rw [hedge, ← φ.cellEquiv_inr α, φ.pVal_eq]

theorem F_eq (φ : T₁.Iso T₂) : T₂.F = T₁.F := by
  classical
  rw [T₁.F_def, T₂.F_def]; symm
  refine Finset.sum_bij (fun α _ ↦ φ.arrowEquiv α)
    (fun α hα ↦ (φ.mem_nonZeroArrows_iff α).mpr hα)
    (fun _ _ _ _ heq ↦ φ.arrowEquiv.injective heq)
    (fun β hβ ↦ ⟨φ.arrowEquiv.symm β,
      (φ.mem_nonZeroArrows_iff (φ.arrowEquiv.symm β)).mp (by simpa using hβ), by simp⟩)
    (fun α _ ↦ by rw [φ.arrowF_eq α])

theorem not_nil_map (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} {p : T₁.graph.Walk x y}
    (hnil : ¬p.Nil) : ¬(p.map φ.graphIso.toHom).Nil := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    intro h
    have hpos : 0 < (SimpleGraph.Walk.map φ.graphIso.toHom (.cons hadj q)).length := by
      rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_cons]
      exact Nat.succ_pos _
    exact (SimpleGraph.Walk.not_nil_iff_lt_length.mpr hpos) h

private theorem pathStartDec_map (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (p : T₁.graph.Walk x y)
    (hnil : ¬p.Nil) :
    T₂.pathStartDec (p.map φ.graphIso.toHom) (not_nil_map φ hnil) =
      T₁.pathStartDec p hnil := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rename_i u
    rw [T₁.pathStartDec_def, T₂.pathStartDec_def]
    have hsnd2 : (SimpleGraph.Walk.map φ.graphIso.toHom (.cons hadj q)).snd =
        φ.cellEquiv u := by
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.snd_cons]; rfl
    have hadj₂ : T₂.graph.Adj (φ.cellEquiv x) (φ.cellEquiv u) := (φ.adj_iff x u).mpr hadj
    have heq2 : T₂.adjDec ((SimpleGraph.Walk.map φ.graphIso.toHom (.cons hadj q)).adj_snd
        (not_nil_map φ hnil)) = T₂.adjDec hadj₂ :=
      adjDec_congr T₂ rfl hsnd2 _ hadj₂
    have heq1 : T₁.adjDec ((SimpleGraph.Walk.cons hadj q).adj_snd hnil) = T₁.adjDec hadj :=
      adjDec_congr T₁ rfl (SimpleGraph.Walk.snd_cons _ _) _ hadj
    exact heq2.trans ((φ.adjDec_apply hadj hadj₂).trans heq1.symm)

theorem pathDet_eq (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁}
    (p : T₁.graph.Walk x y) (hnil : ¬p.Nil) :
    T₂.pathDet (p.map φ.graphIso.toHom) (not_nil_map φ hnil) =
      T₁.pathDet p hnil := by
  rw [T₁.pathDet_def, T₂.pathDet_def, φ.pathQStar_eq p]
  have hpx : T₂.pathBigQ (p.map φ.graphIso.toHom) (φ.graphIso.toHom x) = T₁.pathBigQ p x :=
    φ.pathBigQ_eq p x
  have hpy : T₂.pathBigQ (p.map φ.graphIso.toHom) (φ.graphIso.toHom y) = T₁.pathBigQ p y :=
    φ.pathBigQ_eq p y
  have h1 := φ.pathStartDec_map p hnil
  have h2 : T₂.pathEndDec (p.map φ.graphIso.toHom) (not_nil_map φ hnil) =
      T₁.pathEndDec p hnil := by
    rw [← T₁.pathStartDec_reverse p hnil, ← T₂.pathStartDec_reverse (p.map φ.graphIso.toHom)]
    have hgen : ∀ (q : T₂.graph.Walk (φ.graphIso.toHom y) (φ.graphIso.toHom x)) (hq : ¬q.Nil),
        q = p.reverse.map φ.graphIso.toHom →
        T₂.pathStartDec q hq = T₁.pathStartDec p.reverse (by simp [hnil]) := by
      rintro q hq rfl; exact φ.pathStartDec_map p.reverse (by simp [hnil])
    exact hgen _ _ (SimpleGraph.Walk.reverse_map _ _)
  rw [hpx, hpy, h1, h2]

theorem isLinearPath_iff (φ : T₁.Iso T₂) {x y : V₁ ⊕ A₁} (p : T₁.graph.Walk x y) :
    T₂.IsLinearPath (p.map φ.graphIso.toHom) ↔ T₁.IsLinearPath p := by
  rw [T₁.isLinearPath_iff, T₂.isLinearPath_iff, SimpleGraph.Walk.length_map]
  refine forall₃_congr fun i _ _ ↦ ?_
  have hv : (p.map φ.graphIso.toHom).getVert i = φ.cellEquiv (p.getVert i) := by
    rw [SimpleGraph.Walk.getVert_map]; rfl
  rw [hv, φ.valency_eq (p.getVert i)]

private theorem isPseudoRoot_mp (φ : T₁.Iso T₂) (v₀ : V₁) :
    T₂.IsPseudoRoot (φ.vertEquiv v₀) → T₁.IsPseudoRoot v₀ := by
  rw [T₁.isPseudoRoot_iff, T₂.isPseudoRoot_iff]
  rintro ⟨h1, h2⟩
  refine ⟨fun e he hv₀ ↦ ?_, fun v hv e₁ e₂ he₁ he₂ hv₁ hv₂ hnot₁ hnot₂ hq₁ hq₂ ↦ ?_⟩
  · have he' := (φ.map_edgeSet_iff e).mpr he
    have hm : φ.cellEquiv (.inl v₀) ∈ e.map φ.cellEquiv :=
      (sym2_mem_map_iff φ.cellEquiv.injective).mpr hv₀
    rw [← φ.incDec_eq he hv₀ he' hm]
    exact h1 (e.map φ.cellEquiv) he' hm
  · have he₁' := (φ.map_edgeSet_iff e₁).mpr he₁
    have he₂' := (φ.map_edgeSet_iff e₂).mpr he₂
    have hm₁ : φ.cellEquiv (.inl v) ∈ e₁.map φ.cellEquiv :=
      (sym2_mem_map_iff φ.cellEquiv.injective).mpr hv₁
    have hm₂ : φ.cellEquiv (.inl v) ∈ e₂.map φ.cellEquiv :=
      (sym2_mem_map_iff φ.cellEquiv.injective).mpr hv₂
    have hedge : ∀ (e : Sym2 (V₁ ⊕ A₁)),
        e ∉ (T₁.uniquePath (.inl v₀) (.inl v)).edges →
        e.map φ.cellEquiv ∉
          (T₂.uniquePath (.inl (φ.vertEquiv v₀)) (.inl (φ.vertEquiv v))).edges := by
      intro e hnot
      change e.map φ.cellEquiv ∉
        (T₂.uniquePath (φ.cellEquiv (.inl v₀)) (φ.cellEquiv (.inl v))).edges
      rw [φ.uniquePath_edges_map, List.mem_map]
      rintro ⟨e0, he0, heq⟩
      exact hnot ((sym2_map_injective φ.cellEquiv.injective heq) ▸ he0)
    have hq₁' : T₂.incDec he₁' hm₁ ≠ 1 := by rwa [φ.incDec_eq he₁ hv₁ he₁' hm₁]
    have hq₂' : T₂.incDec he₂' hm₂ ≠ 1 := by rwa [φ.incDec_eq he₂ hv₂ he₂' hm₂]
    exact sym2_map_injective φ.cellEquiv.injective
      (h2 (φ.vertEquiv v) (φ.vertEquiv.injective.ne hv) _ _ he₁' he₂' hm₁ hm₂
        (hedge e₁ hnot₁) (hedge e₂ hnot₂) hq₁' hq₂')

theorem isPseudoRoot_iff (φ : T₁.Iso T₂) (v₀ : V₁) :
    T₂.IsPseudoRoot (φ.vertEquiv v₀) ↔ T₁.IsPseudoRoot v₀ :=
  ⟨φ.isPseudoRoot_mp v₀, fun h ↦ by
    have h' := φ.symm.isPseudoRoot_mp (φ.vertEquiv v₀)
    have heq : φ.symm.vertEquiv (φ.vertEquiv v₀) = v₀ := φ.vertEquiv.symm_apply_apply v₀
    rw [heq] at h'; exact h' h⟩

private theorem isRoot_mp (φ : T₁.Iso T₂) (v₀ : V₁) :
    T₂.IsRoot (φ.vertEquiv v₀) → T₁.IsRoot v₀ := by
  rw [T₁.isRoot_iff, T₂.isRoot_iff, φ.isPseudoRoot_iff v₀]
  rintro ⟨hp, h⟩
  refine ⟨hp, fun v hv e he hv_mem hnot ↦ ?_⟩
  have he' := (φ.map_edgeSet_iff e).mpr he
  have hm : φ.cellEquiv (.inl v) ∈ e.map φ.cellEquiv :=
    (sym2_mem_map_iff φ.cellEquiv.injective).mpr hv_mem
  have hnot' : e.map φ.cellEquiv ∉
      (T₂.uniquePath (.inl (φ.vertEquiv v₀)) (.inl (φ.vertEquiv v))).edges := by
    change e.map φ.cellEquiv ∉
      (T₂.uniquePath (φ.cellEquiv (.inl v₀)) (φ.cellEquiv (.inl v))).edges
    rw [φ.uniquePath_edges_map, List.mem_map]
    rintro ⟨e0, he0, heq⟩
    exact hnot ((sym2_map_injective φ.cellEquiv.injective heq) ▸ he0)
  rw [← φ.incDec_eq he hv_mem he' hm]
  exact h (φ.vertEquiv v) (φ.vertEquiv.injective.ne hv) _ he' hm hnot'

theorem isRoot_iff (φ : T₁.Iso T₂) (v₀ : V₁) :
    T₂.IsRoot (φ.vertEquiv v₀) ↔ T₁.IsRoot v₀ :=
  ⟨φ.isRoot_mp v₀, fun h ↦ by
    have h' := φ.symm.isRoot_mp (φ.vertEquiv v₀)
    have heq : φ.symm.vertEquiv (φ.vertEquiv v₀) = v₀ := φ.vertEquiv.symm_apply_apply v₀
    rw [heq] at h'; exact h' h⟩

end Invariance

end Iso

end DecoratedTree

section RootedIsos

/-- An isomorphism between two decorated pseudo-rooted trees `P₁` and `P₂`. -/
structure PseudoRootedTree.Iso {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    (P₁ : PseudoRootedTree V₁ A₁) (P₂ : PseudoRootedTree V₂ A₂) where
  /-- The underlying isomorphism of decorated trees. -/
  toTreeIso : P₁.tree.Iso P₂.tree
  /-- Preservation of the designated pseudo-root. -/
  root_map : toTreeIso.vertEquiv P₁.root = P₂.root

namespace PseudoRootedTree.Iso
variable {V₁ A₁ : Type u} {V₂ A₂ : Type v} {V₃ A₃ : Type w}
  [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂] [Fintype V₃] [Fintype A₃]
/-- Identity isomorphism of a pseudo-rooted decorated tree. -/
def refl (P : PseudoRootedTree V₁ A₁) : PseudoRootedTree.Iso P P :=
  ⟨DecoratedTree.Iso.refl P.tree, rfl⟩
/-- Inverse of a pseudo-rooted decorated tree isomorphism. -/
def symm {P₁ : PseudoRootedTree V₁ A₁} {P₂ : PseudoRootedTree V₂ A₂}
    (φ : PseudoRootedTree.Iso P₁ P₂) : PseudoRootedTree.Iso P₂ P₁ :=
  ⟨φ.toTreeIso.symm, φ.toTreeIso.vertEquiv.symm_apply_eq.mpr φ.root_map.symm⟩
/-- Composition of two pseudo-rooted decorated tree isomorphisms. -/
def trans {P₁ : PseudoRootedTree V₁ A₁} {P₂ : PseudoRootedTree V₂ A₂}
    {P₃ : PseudoRootedTree V₃ A₃} (φ : PseudoRootedTree.Iso P₁ P₂)
    (ψ : PseudoRootedTree.Iso P₂ P₃) : PseudoRootedTree.Iso P₁ P₃ :=
  ⟨φ.toTreeIso.trans ψ.toTreeIso, by simp [DecoratedTree.Iso.trans, φ.root_map, ψ.root_map]⟩
end PseudoRootedTree.Iso

/-- An isomorphism between two decorated rooted trees `R₁` and `R₂`. -/
structure RootedTree.Iso {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    (R₁ : RootedTree V₁ A₁) (R₂ : RootedTree V₂ A₂) where
  /-- The underlying isomorphism of decorated trees. -/
  toTreeIso : R₁.tree.Iso R₂.tree
  /-- Preservation of the designated root. -/
  root_map : toTreeIso.vertEquiv R₁.root = R₂.root

namespace RootedTree.Iso
variable {V₁ A₁ : Type u} {V₂ A₂ : Type v} {V₃ A₃ : Type w}
  [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂] [Fintype V₃] [Fintype A₃]
/-- Identity isomorphism of a rooted decorated tree. -/
def refl (R : RootedTree V₁ A₁) : RootedTree.Iso R R := ⟨DecoratedTree.Iso.refl R.tree, rfl⟩
/-- Inverse of a rooted decorated tree isomorphism. -/
def symm {R₁ : RootedTree V₁ A₁} {R₂ : RootedTree V₂ A₂}
    (φ : RootedTree.Iso R₁ R₂) : RootedTree.Iso R₂ R₁ :=
  ⟨φ.toTreeIso.symm, φ.toTreeIso.vertEquiv.symm_apply_eq.mpr φ.root_map.symm⟩
/-- Composition of two rooted decorated tree isomorphisms. -/
def trans {R₁ : RootedTree V₁ A₁} {R₂ : RootedTree V₂ A₂} {R₃ : RootedTree V₃ A₃}
    (φ : RootedTree.Iso R₁ R₂) (ψ : RootedTree.Iso R₂ R₃) : RootedTree.Iso R₁ R₃ :=
  ⟨φ.toTreeIso.trans ψ.toTreeIso, by simp [DecoratedTree.Iso.trans, φ.root_map, ψ.root_map]⟩
/-- Forgetfulness of rooted tree isomorphisms to pseudo-rooted tree isomorphisms. -/
def toPseudoRootedIso {R₁ : RootedTree V₁ A₁} {R₂ : RootedTree V₂ A₂}
    (φ : RootedTree.Iso R₁ R₂) :
    PseudoRootedTree.Iso R₁.toPseudoRootedTree R₂.toPseudoRootedTree :=
  ⟨φ.toTreeIso, φ.root_map⟩
end RootedTree.Iso

end RootedIsos

end Papers.arxiv_2409_11559
