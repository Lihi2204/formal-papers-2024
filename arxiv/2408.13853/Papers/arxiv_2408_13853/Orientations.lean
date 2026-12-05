module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2408_13853.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# $(2,3)$-Cordial Digraphs and $(2,3)$-Orientable Graphs

Formalizes the directed cordiality and $(2,3)$-orientability definitions from Section 2 and the
isolated-vertex remark for $3K_2$ from Section 3.3.1 of *Graph Cordiality -- Extremes and
Preservers* (`arXiv:2408.13853`), including isomorphism and embedding invariance and the
monochromatic/bichromatic edge-counting characterization of $(2,3)$-orientability.

## Main declarations

- `digraphSupport`, `digraphSupport_of_isOrientationOf`
- `IsDigraphCordial`, `twoThreeArcOp`, `IsTwoThreeCordial`, `IsTwoThreeOrientable`
- `digraphIso_isTwoThreeCordial_iff`, `iso_isTwoThreeOrientable_iff`,
  `map_isTwoThreeOrientable_iff`, `induce_support_isTwoThreeOrientable_iff`
- `isTwoThreeOrientable_iff_counts`
- `threeDisjointArcs6`, `not_isTwoThreeCordial_threeK2_fin6`, `threeDisjointArcs7`,
  `exists_allVertsFriendly_threeK2_fin7`

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex:148-156`): `IsDigraphCordial`, `twoThreeArcOp`, `IsTwoThreeCordial`,
    `IsTwoThreeOrientable`.
  - Section 3.3.1 (`main.tex:187`): `not_isTwoThreeCordial_threeK2_fin6`,
    `exists_allVertsFriendly_threeK2_fin7`.

## Formalization Notes

None in Section 2 or the `3K₂` isolated-vertex remark.
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function

/-! ### 1. $(2,3)$-Cordial Digraphs and $(2,3)$-Orientable Graphs -/

section DigraphAndOrientable

variable {V W A B : Type*}

/-- Non-isolated vertices of a digraph `D`: vertices incident to at least one incoming or
outgoing arc. -/
def digraphSupport (D : Digraph V) : Set V := {v | ∃ w, D.Adj v w ∨ D.Adj w v}

/-- Definitional unfolding of `digraphSupport`. -/
theorem digraphSupport_def (D : Digraph V) :
    digraphSupport D = {v | ∃ w, D.Adj v w ∨ D.Adj w v} := by rfl

/-- Membership characterization for `digraphSupport`. -/
@[simp] theorem mem_digraphSupport {D : Digraph V} {v : V} :
    v ∈ digraphSupport D ↔ ∃ w, D.Adj v w ∨ D.Adj w v := by rfl

/-- An orientation `D` of a simple graph `G` has the same non-isolated vertices as `G`. -/
theorem digraphSupport_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) : digraphSupport D = G.support := by
  ext v
  rw [mem_digraphSupport, SimpleGraph.mem_support]
  constructor
  · rintro ⟨w, hvw | hwv⟩
    · exact ⟨w, hD.adj_of_adj hvw⟩
    · exact ⟨w, (hD.adj_of_adj hwv).symm⟩
  · rintro ⟨w, hvw⟩
    exact ⟨w, hD.adj_or_adj_of_adj hvw⟩

/-- A digraph `D` is `(A, B, op)`-cordial if `V` is finite and there is a labeling `f : V → A`
friendly on `digraphSupport D` whose induced arc labeling `op (f u) (f v)` on `D.arcSet` is
`B`-friendly. -/
def IsDigraphCordial (D : Digraph V) (op : A → A → B) : Prop :=
  Finite V ∧ ∃ f : V → A,
    IsFriendly (fun v : digraphSupport D ↦ f v.1) ∧
      IsFriendly (fun a : D.arcSet ↦ op (f a.1.1) (f a.1.2))

/-- Definitional unfolding of `IsDigraphCordial`. -/
theorem isDigraphCordial_def (D : Digraph V) (op : A → A → B) :
    IsDigraphCordial D op =
      (Finite V ∧ ∃ f : V → A,
        IsFriendly (fun v : digraphSupport D ↦ f v.1) ∧
          IsFriendly (fun a : D.arcSet ↦ op (f a.1.1) (f a.1.2))) := by rfl

/-- Vertex finiteness implied by `IsDigraphCordial`. -/
theorem IsDigraphCordial.finite {D : Digraph V} {op : A → A → B}
    (h : IsDigraphCordial D op) : Finite V := h.1

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- The `(2,3)`-cordial arc operation `f(v) - f(u)` in `ZMod 3` for `0, 1`-labels `ZMod 2`. -/
@[expose] def twoThreeArcOp (a b : ZMod 2) : ZMod 3 := (b.val : ZMod 3) - (a.val : ZMod 3)

/-- Definitional unfolding of `twoThreeArcOp`. -/
theorem twoThreeArcOp_def (a b : ZMod 2) :
    twoThreeArcOp a b = (b.val : ZMod 3) - (a.val : ZMod 3) := by rfl

/-- Antisymmetry of `twoThreeArcOp`. -/
theorem twoThreeArcOp_swap (a b : ZMod 2) :
    twoThreeArcOp b a = - twoThreeArcOp a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- `twoThreeArcOp a b = 0` iff `a = b`. -/
@[simp] theorem twoThreeArcOp_eq_zero_iff (a b : ZMod 2) :
    twoThreeArcOp a b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact iff_of_true (by decide) rfl
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_true (by decide) rfl

/-- A digraph `D` is `(2,3)`-cordial if it is `(ZMod 2, ZMod 3, twoThreeArcOp)`-cordial. -/
def IsTwoThreeCordial (D : Digraph V) : Prop :=
  IsDigraphCordial D twoThreeArcOp

/-- Definitional unfolding of `IsTwoThreeCordial`. -/
theorem isTwoThreeCordial_def (D : Digraph V) :
    IsTwoThreeCordial D = IsDigraphCordial D twoThreeArcOp := by rfl

/-- An undirected simple graph `G` is `(2,3)`-orientable if some orientation of `G` is
`(2,3)`-cordial. -/
def IsTwoThreeOrientable (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordial D

/-- Definitional unfolding of `IsTwoThreeOrientable`. -/
theorem isTwoThreeOrientable_def (G : SimpleGraph V) :
    IsTwoThreeOrientable G = ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordial D := by rfl

/-- Vertex finiteness implied by `IsTwoThreeOrientable`. -/
theorem IsTwoThreeOrientable.finite {G : SimpleGraph V}
    (h : IsTwoThreeOrientable G) : Finite V := by
  rcases h with ⟨_, _, hDC⟩
  exact hDC.finite

/-- The empty digraph `⊥` is `(2,3)`-cordial. -/
@[simp] theorem isTwoThreeCordial_bot [Finite V] : IsTwoThreeCordial (⊥ : Digraph V) := by
  rw [isTwoThreeCordial_def, isDigraphCordial_def]
  refine ⟨‹_›, fun _ ↦ 0, ?_, ?_⟩
  · have : IsEmpty (digraphSupport (⊥ : Digraph V)) := by
      simp [digraphSupport]
    exact isFriendly_of_isEmpty _
  · have : IsEmpty (⊥ : Digraph V).arcSet := by
      simp only [Digraph.arcSet_bot]
      infer_instance
    exact isFriendly_of_isEmpty _

/-- The edgeless graph `⊥` is `(2,3)`-orientable. -/
@[simp] theorem isTwoThreeOrientable_bot [Finite V] :
    IsTwoThreeOrientable (⊥ : SimpleGraph V) := by
  rw [isTwoThreeOrientable_def]
  exact ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, isTwoThreeCordial_bot⟩

private theorem isTwoThreeCordial_of_iso {D : Digraph V} {E : Digraph W}
    (ψ : D.Iso E) (hE : IsTwoThreeCordial E) : IsTwoThreeCordial D := by
  rw [isTwoThreeCordial_def, isDigraphCordial_def] at hE ⊢
  rcases hE with ⟨hFinW, f, hfv, hfa⟩
  refine ⟨ψ.toEquiv.finite_iff.mpr hFinW, f ∘ ψ, ?_, ?_⟩
  · let eV : digraphSupport D ≃ digraphSupport E :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨ψ x, by
          rcases hx with ⟨y, hxy | hyx⟩
          · exact ⟨ψ y, .inl (ψ.map_rel_iff.mpr hxy)⟩
          · exact ⟨ψ y, .inr (ψ.map_rel_iff.mpr hyx)⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨ψ.symm y, by
          rcases hy with ⟨z, hyz | hzy⟩
          · exact ⟨ψ.symm z, .inl (ψ.symm.map_rel_iff.mpr hyz)⟩
          · exact ⟨ψ.symm z, .inr (ψ.symm.map_rel_iff.mpr hzy)⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply y) }
    exact (isFriendly_comp_equiv_iff eV (fun y : digraphSupport E ↦ f y.1)).mpr hfv
  · let eA : D.arcSet ≃ E.arcSet :=
      { toFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨⟨ψ u, ψ v⟩, ψ.map_rel_iff.mpr huv⟩
        invFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨⟨ψ.symm u, ψ.symm v⟩, ψ.symm.map_rel_iff.mpr huv⟩
        left_inv := fun ⟨⟨u, v⟩, _⟩ ↦
          Subtype.ext (Prod.ext (ψ.symm_apply_apply u) (ψ.symm_apply_apply v))
        right_inv := fun ⟨⟨u, v⟩, _⟩ ↦
          Subtype.ext (Prod.ext (ψ.apply_symm_apply u) (ψ.apply_symm_apply v)) }
    exact (isFriendly_comp_equiv_iff eA
      (fun a : E.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2))).mpr hfa

/-- Digraph isomorphism preserves `(2,3)`-cordiality. -/
theorem digraphIso_isTwoThreeCordial_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : IsTwoThreeCordial D ↔ IsTwoThreeCordial E :=
  ⟨isTwoThreeCordial_of_iso φ.symm, isTwoThreeCordial_of_iso φ⟩

private theorem isTwoThreeOrientable_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (ψ : G ≃g H) (hG : IsTwoThreeOrientable G) : IsTwoThreeOrientable H := by
  rw [isTwoThreeOrientable_def] at hG ⊢
  rcases hG with ⟨D, hD, hDC⟩
  let D' : Digraph W := ⟨fun u v ↦ D.Adj (ψ.symm u) (ψ.symm v)⟩
  let eD : D.Iso D' :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := by
        intro a b
        change D.Adj (ψ.symm (ψ a)) (ψ.symm (ψ b)) ↔ D.Adj a b
        simp }
  refine ⟨D', ?_, (digraphIso_isTwoThreeCordial_iff eD).mp hDC⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  have hD' := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD
  constructor
  · ext u v
    have := congrArg (fun E : Digraph V ↦ E.Adj (ψ.symm u) (ψ.symm v)) hD'.1
    simpa [D'] using this
  · ext u v
    have := congrArg (fun E : Digraph V ↦ E.Adj (ψ.symm u) (ψ.symm v)) hD'.2
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj] at this ⊢
    rw [this]
    exact ⟨fun h ↦ ψ.symm.map_adj_iff.mp h, fun h ↦ ψ.symm.map_adj_iff.mpr h⟩

/-- Graph isomorphism preserves `(2,3)`-orientability. -/
theorem iso_isTwoThreeOrientable_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : IsTwoThreeOrientable G ↔ IsTwoThreeOrientable H :=
  ⟨isTwoThreeOrientable_of_iso φ, isTwoThreeOrientable_of_iso φ.symm⟩

/-- Embedding a graph via `e : V ↪ W` (adding isolated vertices) preserves and reflects
`(2,3)`-orientability on finite target types. -/
theorem map_isTwoThreeOrientable_iff [Finite W] (e : V ↪ W) (G : SimpleGraph V) :
    IsTwoThreeOrientable (G.map e) ↔ IsTwoThreeOrientable G := by
  classical
  have _ : Finite V := Finite.of_injective e e.injective
  rw [isTwoThreeOrientable_def, isTwoThreeOrientable_def]
  constructor
  · rintro ⟨D', hD', _, f, hfv, hfa⟩
    let D : Digraph V := ⟨fun u v ↦ D'.Adj (e u) (e v)⟩
    have hD : D.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      have hD'o := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD'
      constructor
      · ext u v
        have h := congrArg (fun E : Digraph W ↦ E.Adj (e u) (e v)) hD'o.1
        simpa [D] using h
      · ext u v
        have h := congrArg (fun E : Digraph W ↦ E.Adj (e u) (e v)) hD'o.2
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
          SimpleGraph.map_adj] at h ⊢
        rw [h]
        exact ⟨fun ⟨u', v', huv, hu, hv⟩ ↦ (e.injective hu ▸ e.injective hv ▸ huv),
          fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩
    have hsup : digraphSupport D' = e '' digraphSupport D := by
      rw [digraphSupport_of_isOrientationOf hD', digraphSupport_of_isOrientationOf hD,
        G.support_map e]
    let eV : digraphSupport D ≃ digraphSupport D' :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hsup.symm ▸ ⟨v, hv, rfl⟩⟩
        invFun := fun ⟨w, hw⟩ ↦
          let h : ∃ v ∈ digraphSupport D, e v = w := hsup.subset hw
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          have h : ∃ u ∈ digraphSupport D, e u = e v := hsup.subset (hsup.symm ▸ ⟨v, hv, rfl⟩)
          exact Subtype.ext (e.injective h.choose_spec.2)
        right_inv := fun ⟨w, hw⟩ ↦ by
          dsimp only
          have h : ∃ v ∈ digraphSupport D, e v = w := hsup.subset hw
          exact Subtype.ext h.choose_spec.2 }
    have harc : ∀ p ∈ D'.arcSet, ∃ q ∈ D.arcSet, e q.1 = p.1 ∧ e q.2 = p.2 := by
      rintro ⟨x, y⟩ hxy
      have hG := hD'.adj_of_adj hxy
      rw [SimpleGraph.map_adj] at hG
      rcases hG with ⟨u, v, _, rfl, rfl⟩
      exact ⟨(u, v), hxy, rfl, rfl⟩
    let eA : D.arcSet ≃ D'.arcSet :=
      { toFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨(e u, e v), huv⟩
        invFun := fun ⟨p, hp⟩ ↦
          let h := harc p hp
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
          dsimp only
          have h := harc (e u, e v) huv
          exact Subtype.ext (Prod.ext (e.injective h.choose_spec.2.1)
            (e.injective h.choose_spec.2.2))
        right_inv := fun ⟨p, hp⟩ ↦ by
          dsimp only
          have h := harc p hp
          exact Subtype.ext (Prod.ext h.choose_spec.2.1 h.choose_spec.2.2) }
    refine ⟨D, hD, ‹_›, f ∘ e, ?_, ?_⟩
    · have hcomp :
          (fun v : digraphSupport D ↦ (f ∘ e) v.1) =
            (fun w : digraphSupport D' ↦ f w.1) ∘ eV := rfl
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eV (fun w : digraphSupport D' ↦ f w.1)).mpr hfv
    · have hcomp :
          (fun a : D.arcSet ↦ twoThreeArcOp ((f ∘ e) a.1.1) ((f ∘ e) a.1.2)) =
            (fun a : D'.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)) ∘ eA := rfl
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eA
        (fun a : D'.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2))).mpr hfa
  · rintro ⟨D, hD, _, f, hfv, hfa⟩
    let D' : Digraph W := ⟨fun x y ↦ ∃ u v, D.Adj u v ∧ e u = x ∧ e v = y⟩
    have hD' : D'.IsOrientationOf (G.map e) := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      constructor
      · ext x y
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, D']
        rintro ⟨⟨u₁, v₁, h₁, rfl, rfl⟩, ⟨u₂, v₂, h₂, hu₂, hv₂⟩⟩
        have hu := e.injective hu₂
        have hv := e.injective hv₂
        subst hu hv
        exact hD.isOriented.not_adj_symm h₁ h₂
      · ext x y
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
          SimpleGraph.map_adj, D']
        constructor
        · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
          · exact ⟨u, v, hD.adj_of_adj huv, rfl, rfl⟩
          · exact ⟨v, u, (hD.adj_of_adj huv).symm, rfl, rfl⟩
        · rintro ⟨u, v, huv, rfl, rfl⟩
          rcases hD.adj_or_adj_of_adj huv with h | h
          · exact Or.inl ⟨u, v, h, rfl, rfl⟩
          · exact Or.inr ⟨v, u, h, rfl, rfl⟩
    have hsup : digraphSupport D' = e '' digraphSupport D := by
      rw [digraphSupport_of_isOrientationOf hD', digraphSupport_of_isOrientationOf hD,
        G.support_map e]
    let eV : digraphSupport D' ≃ digraphSupport D :=
      { toFun := fun ⟨w, hw⟩ ↦
          let h : ∃ v ∈ digraphSupport D, e v = w := hsup.subset hw
          ⟨h.choose, h.choose_spec.1⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨e v, hsup.symm ▸ ⟨v, hv, rfl⟩⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          dsimp only
          have h : ∃ v ∈ digraphSupport D, e v = w := hsup.subset hw
          exact Subtype.ext h.choose_spec.2
        right_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          have h : ∃ u ∈ digraphSupport D, e u = e v := hsup.subset (hsup.symm ▸ ⟨v, hv, rfl⟩)
          exact Subtype.ext (e.injective h.choose_spec.2) }
    let eA : D'.arcSet ≃ D.arcSet :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨(hp.choose, hp.choose_spec.choose), hp.choose_spec.choose_spec.1⟩
        invFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨(e u, e v), ⟨u, v, huv, rfl, rfl⟩⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          dsimp only
          exact Subtype.ext (Prod.ext hp.choose_spec.choose_spec.2.1
            hp.choose_spec.choose_spec.2.2)
        right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
          dsimp only
          have h : ∃ u' v', D.Adj u' v' ∧ e u' = e u ∧ e v' = e v := ⟨u, v, huv, rfl, rfl⟩
          exact Subtype.ext (Prod.ext (e.injective h.choose_spec.choose_spec.2.1)
            (e.injective h.choose_spec.choose_spec.2.2)) }
    let g : W → ZMod 2 := fun w ↦ if h : ∃ v, e v = w then f h.choose else 0
    have hge : ∀ v, g (e v) = f v := fun v ↦ by
      have hex : ∃ u, e u = e v := ⟨v, rfl⟩
      dsimp only [g]
      rw [dite_eq_left hex]
      exact congrArg f (e.injective hex.choose_spec)
    refine ⟨D', hD', ‹_›, g, ?_, ?_⟩
    · have hcomp :
          (fun w : digraphSupport D' ↦ g w.1) =
            (fun v : digraphSupport D ↦ f v.1) ∘ eV := by
        funext w
        have hw : e (eV w).1 = w.1 := by
          have h : ∃ v ∈ digraphSupport D, e v = w.1 := hsup.subset w.2
          exact h.choose_spec.2
        change g w.1 = f (eV w).1
        rw [← hw, hge]
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eV _).mpr hfv
    · have hcomp :
          (fun a : D'.arcSet ↦ twoThreeArcOp (g a.1.1) (g a.1.2)) =
            (fun a : D.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)) ∘ eA := by
        funext ⟨p, hp⟩
        change twoThreeArcOp (g p.1) (g p.2) =
          twoThreeArcOp (f hp.choose) (f hp.choose_spec.choose)
        have h1 : p.1 = e hp.choose := hp.choose_spec.choose_spec.2.1.symm
        have h2 : p.2 = e hp.choose_spec.choose := hp.choose_spec.choose_spec.2.2.symm
        calc
          twoThreeArcOp (g p.1) (g p.2)
              = twoThreeArcOp (g (e hp.choose)) (g (e hp.choose_spec.choose)) :=
                congrArg₂ twoThreeArcOp (congrArg g h1) (congrArg g h2)
          _ = twoThreeArcOp (f hp.choose) (f hp.choose_spec.choose) := by rw [hge, hge]
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eA
        (fun a : D.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2))).mpr hfa

/-- Restricting a graph to its non-isolated support preserves `(2,3)`-orientability. -/
theorem induce_support_isTwoThreeOrientable_iff [Finite V] (G : SimpleGraph V) :
    IsTwoThreeOrientable (G.induce G.support) ↔ IsTwoThreeOrientable G := by
  calc
    IsTwoThreeOrientable (G.induce G.support) ↔
        IsTwoThreeOrientable (G.induce G.support).spanningCoe :=
      (map_isTwoThreeOrientable_iff (Function.Embedding.subtype _) (G.induce G.support)).symm
    _ ↔ IsTwoThreeOrientable G := by rw [G.spanningCoe_induce_support]

/-- Commutativity of boolean equality on `ZMod 2`. -/
theorem sym2_zmod2_beq_comm (a b : ZMod 2) : (a == b) = (b == a) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Combinatorial characterization of `(2,3)`-orientability: a finite simple graph `G` is
`(2,3)`-orientable iff there is a vertex labeling `f : V → ZMod 2` friendly on `G.support`
such that the numbers `s` of monochromatic edges and `d = |E(G)| - s` of bichromatic edges
satisfy `(d + 1) / 2 ≤ s + 1` and `s ≤ d / 2 + 1`. -/
theorem isTwoThreeOrientable_iff_counts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoThreeOrientable G ↔
      ∃ f : V → ZMod 2,
        IsFriendly (fun v : G.support ↦ f v.1) ∧
          let s := #(G.edgeFinset.filter fun e ↦
            Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f))
          let d := #G.edgeFinset - s
          (d + 1) / 2 ≤ s + 1 ∧ s ≤ d / 2 + 1 := by
  classical
  rw [isTwoThreeOrientable_def]
  constructor
  · rintro ⟨D, hD, hDC⟩
    rw [isTwoThreeCordial_def, isDigraphCordial_def] at hDC
    rcases hDC with ⟨_, f, hfv, hfa⟩
    have hfv' : IsFriendly (fun v : G.support ↦ f v.1) := by
      have hsup := digraphSupport_of_isOrientationOf hD
      let eS : G.support ≃ digraphSupport D :=
        ⟨fun v ↦ ⟨v.1, (Set.ext_iff.mp hsup v.1).mpr v.2⟩,
          fun v ↦ ⟨v.1, (Set.ext_iff.mp hsup v.1).mp v.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (isFriendly_comp_equiv_iff eS (fun v : digraphSupport D ↦ f v.1)).mpr hfv
    refine ⟨f, hfv', ?_⟩
    let g := fun a : D.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)
    change IsFriendly g at hfa
    have hc0 :
        labelCount g 0 =
          #(G.edgeFinset.filter fun e ↦
            Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) := by
      rw [labelCount_eq_card_filter]
      refine Finset.card_bij (fun a _ ↦ s(a.1.1, a.1.2)) (fun a ha ↦ ?_) ?_ ?_
      · rw [Finset.mem_filter] at ha ⊢
        refine ⟨G.mem_edgeFinset.mpr (hD.adj_of_adj a.2), ?_⟩
        have h0 : twoThreeArcOp (f a.1.1) (f a.1.2) = 0 := ha.2
        rw [twoThreeArcOp_eq_zero_iff] at h0
        simp [h0]
      · rintro ⟨⟨u₁, v₁⟩, h₁⟩ _ ⟨⟨u₂, v₂⟩, h₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h₂ (hD.isOriented.not_adj_symm h₁)
      · intro e he
        rw [Finset.mem_filter] at he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he.1
          have hbeq : (f u == f v) = true := he.2
          have hfeq : f u = f v := by simpa using hbeq
          rcases hD.adj_or_adj_of_adj huv with h | h
          · refine ⟨⟨(u, v), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact (twoThreeArcOp_eq_zero_iff _ _).mpr hfeq
          · refine ⟨⟨(v, u), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.eq_swap⟩
            exact (twoThreeArcOp_eq_zero_iff _ _).mpr hfeq.symm
    have hsum := labelCount_zmod3_sum g
    have hcard : Fintype.card D.arcSet = #G.edgeFinset := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← D.arcCount_eq_ncard,
        hD.arcCount_eq_card_edgeFinset]
    rw [isFriendly_zmod3_iff] at hfa
    rw [hcard, hc0] at hsum
    dsimp only
    have hsle :
        #(G.edgeFinset.filter fun e ↦
          Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) ≤ #G.edgeFinset :=
      Finset.card_filter_le _ _
    omega
  · rintro ⟨f, hfv, hs_le⟩
    dsimp only at hs_le
    let diffEdges : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e ↦ !Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)
    have hdiffCard :
        #diffEdges = #G.edgeFinset -
          #(G.edgeFinset.filter fun e ↦
            Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := G.edgeFinset)
        (p := fun e ↦ (Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = true))
      have heq :
          diffEdges = G.edgeFinset.filter
            (fun e ↦ ¬(Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = true)) := by
        ext e; simp [diffEdges]
      rw [heq]; omega
    have hsub_le : (#diffEdges + 1) / 2 ≤ #diffEdges := by omega
    obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hsub_le
    let D : Digraph V :=
      { Adj := fun u v ↦
          G.Adj u v ∧
            ((f u = f v ∧ WellOrderingRel u v) ∨
              (f u ≠ f v ∧ ((s(u, v) ∈ S1 ∧ f u = 0) ∨ (s(u, v) ∉ S1 ∧ f u = 1)))) }
    have hD : D.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      constructor
      · ext u v
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, D]
        rintro ⟨⟨_, ⟨hfeq1, hwo1⟩ | ⟨hne1, hs1⟩⟩, ⟨_, ⟨hfeq2, hwo2⟩ | ⟨hne2, hs2⟩⟩⟩
        · exact asymm hwo1 hwo2
        · exact hne2 hfeq1.symm
        · exact hne1 hfeq2.symm
        · rcases hs1 with ⟨hs1', hfu0⟩ | ⟨hs1', hfu1⟩ <;>
            rcases hs2 with ⟨hs2', hfv0⟩ | ⟨hs2', hfv1⟩
          · exact hne1 (hfu0.trans hfv0.symm)
          · rw [Sym2.eq_swap] at hs2'; exact hs2' hs1'
          · rw [Sym2.eq_swap] at hs1'; exact hs1' hs2'
          · exact hne1 (hfu1.trans hfv1.symm)
      · ext u v
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D]
        constructor
        · rintro (⟨huv, _⟩ | ⟨hvu, _⟩); exacts [huv, hvu.symm]
        · intro huv
          by_cases hfeq : f u = f v
          · rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
            · exact Or.inl ⟨huv, Or.inl ⟨hfeq, hlt⟩⟩
            · exact absurd huv (G.loopless.irrefl u)
            · exact Or.inr ⟨huv.symm, Or.inl ⟨hfeq.symm, hgt⟩⟩
          · have hcases : (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := by
              rcases zmod2_cases (f u) with hu0 | hu1 <;>
                rcases zmod2_cases (f v) with hv0 | hv1
              · exact absurd (hu0.trans hv0.symm) hfeq
              · exact Or.inl ⟨hu0, hv1⟩
              · exact Or.inr ⟨hu1, hv0⟩
              · exact absurd (hu1.trans hv1.symm) hfeq
            by_cases hs : s(u, v) ∈ S1
            · rcases hcases with ⟨h0, _⟩ | ⟨_, h0⟩
              · exact Or.inl ⟨huv, Or.inr ⟨hfeq, Or.inl ⟨hs, h0⟩⟩⟩
              · rw [Sym2.eq_swap] at hs
                exact Or.inr ⟨huv.symm, Or.inr ⟨Ne.symm hfeq, Or.inl ⟨hs, h0⟩⟩⟩
            · rcases hcases with ⟨_, h1⟩ | ⟨h1, _⟩
              · rw [Sym2.eq_swap] at hs
                exact Or.inr ⟨huv.symm, Or.inr ⟨Ne.symm hfeq, Or.inr ⟨hs, h1⟩⟩⟩
              · exact Or.inl ⟨huv, Or.inr ⟨hfeq, Or.inr ⟨hs, h1⟩⟩⟩
    refine ⟨D, hD, ?_⟩
    rw [isTwoThreeCordial_def, isDigraphCordial_def]
    refine ⟨inferInstance, f, ?_, ?_⟩
    · have hsup := digraphSupport_of_isOrientationOf hD
      let eS : digraphSupport D ≃ G.support :=
        ⟨fun v ↦ ⟨v.1, (Set.ext_iff.mp hsup v.1).mp v.2⟩,
          fun v ↦ ⟨v.1, (Set.ext_iff.mp hsup v.1).mpr v.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (isFriendly_comp_equiv_iff eS (fun v : G.support ↦ f v.1)).mpr hfv
    · let g : D.arcSet → ZMod 3 := fun a ↦ twoThreeArcOp (f a.1.1) (f a.1.2)
      change IsFriendly g
      rw [isFriendly_zmod3_iff]
      have hg0 :
          labelCount g 0 =
            #(G.edgeFinset.filter fun e ↦
              Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) := by
        rw [labelCount_eq_card_filter]
        refine Finset.card_bij (fun a _ ↦ s(a.1.1, a.1.2)) (fun a ha ↦ ?_) ?_ ?_
        · rw [Finset.mem_filter] at ha ⊢
          have h0 : twoThreeArcOp (f a.1.1) (f a.1.2) = 0 := ha.2
          rw [twoThreeArcOp_eq_zero_iff] at h0
          refine ⟨G.mem_edgeFinset.mpr (hD.adj_of_adj a.2), ?_⟩
          simp [h0]
        · rintro ⟨⟨u₁, v₁⟩, h₁⟩ _ ⟨⟨u₂, v₂⟩, h₂⟩ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd h₂ (hD.isOriented.not_adj_symm h₁)
        · intro e he
          rw [Finset.mem_filter] at he
          induction e using Sym2.inductionOn with
          | _ u v =>
            have huv : G.Adj u v := G.mem_edgeFinset.mp he.1
            have hbeq : (f u == f v) = true := he.2
            have hfeq : f u = f v := by simpa using hbeq
            rcases hD.adj_or_adj_of_adj huv with h | h
            · refine ⟨⟨(u, v), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              exact (twoThreeArcOp_eq_zero_iff _ _).mpr hfeq
            · refine ⟨⟨(v, u), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.eq_swap⟩
              exact (twoThreeArcOp_eq_zero_iff _ _).mpr hfeq.symm
      have hg1 : labelCount g 1 = #S1 := by
        rw [labelCount_eq_card_filter]
        refine Finset.card_bij (fun a _ ↦ s(a.1.1, a.1.2)) (fun a ha ↦ ?_) ?_ ?_
        · rw [Finset.mem_filter] at ha
          rcases a with ⟨⟨u, v⟩, huv⟩
          have h1 : twoThreeArcOp (f u) (f v) = 1 := ha.2
          have hfu0 : f u = 0 ∧ f v = 1 := by
            rcases zmod2_cases (f u) with hu0 | hu1 <;>
              rcases zmod2_cases (f v) with hv0 | hv1
            · rw [hu0, hv0] at h1; exact absurd h1 (by decide)
            · exact ⟨hu0, hv1⟩
            · rw [hu1, hv0] at h1; exact absurd h1 (by decide)
            · rw [hu1, hv1] at h1; exact absurd h1 (by decide)
          rcases huv.2 with ⟨hfeq, _⟩ | ⟨_, ⟨hs, _⟩ | ⟨_, hfu1⟩⟩
          · exact absurd hfeq (by rw [hfu0.1, hfu0.2]; decide)
          · exact hs
          · exact absurd hfu1 (by rw [hfu0.1]; decide)
        · rintro ⟨⟨u₁, v₁⟩, h₁⟩ _ ⟨⟨u₂, v₂⟩, h₂⟩ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd h₂ (hD.isOriented.not_adj_symm h₁)
        · intro e he
          have heDiff := hS1_sub he
          rw [Finset.mem_filter] at heDiff
          induction e using Sym2.inductionOn with
          | _ u v =>
            have huv : G.Adj u v := G.mem_edgeFinset.mp heDiff.1
            have hne : f u ≠ f v := by
              have hb : Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (s(u, v).map f) = false := by
                simpa using heDiff.2
              intro heq; simp [heq] at hb
            have hcases : (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := by
              rcases zmod2_cases (f u) with hu0 | hu1 <;>
                rcases zmod2_cases (f v) with hv0 | hv1
              · exact absurd (hu0.trans hv0.symm) hne
              · exact Or.inl ⟨hu0, hv1⟩
              · exact Or.inr ⟨hu1, hv0⟩
              · exact absurd (hu1.trans hv1.symm) hne
            rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
            · refine ⟨⟨(u, v), ⟨huv, Or.inr ⟨hne, Or.inl ⟨he, hu0⟩⟩⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              dsimp only [g]; rw [hu0, hv1]; decide
            · rw [Sym2.eq_swap] at he
              refine ⟨⟨(v, u), ⟨huv.symm, Or.inr ⟨hne.symm, Or.inl ⟨he, hv0⟩⟩⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.eq_swap⟩
              dsimp only [g]; rw [hv0, hu1]; decide
      have hcard : Fintype.card D.arcSet = #G.edgeFinset := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← D.arcCount_eq_ncard,
          hD.arcCount_eq_card_edgeFinset]
      have hsum := labelCount_zmod3_sum g
      rw [hcard, hg0, hg1, hS1_card, hdiffCard] at hsum
      omega

end DigraphAndOrientable

/-! ### 2. Section 3.3.1 Remark (`3K₂` on 6 vs. 7 vertices) -/

section ThreeK2Remark

private lemma labelCount_arcSet_twoThreeArcOp {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (f : V → ZMod 2) (c : ZMod 3) :
    labelCount (fun a : D.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)) c =
      #((Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).filter
        fun p ↦ twoThreeArcOp (f p.1) (f p.2) = c) := by
  classical
  let ft : Fintype D.arcSet := Subtype.fintype _
  rw [@labelCount_eq_card_filter _ _ ft _]
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, ha.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, (Finset.mem_filter.mp hp.1).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩)

/-- Digraph of three mutually non-incident arcs `(0,1), (2,3), (4,5)` on `Fin 6`. -/
@[expose] def threeDisjointArcs6 : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5)

/-- Decidable adjacency for `threeDisjointArcs6`. -/
instance instDecidableRelThreeDisjointArcs6Adj :
    DecidableRel threeDisjointArcs6.Adj :=
  inferInstanceAs (DecidableRel fun u v : Fin 6 ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5))

private lemma threeDisjointArcs6_support : digraphSupport threeDisjointArcs6 = Set.univ := by
  ext i
  simp only [mem_digraphSupport, Set.mem_univ, iff_true]
  fin_cases i
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨4, Or.inr (by decide)⟩

private lemma fin6_threeArcs_exhaust :
    ∀ a0 a1 a2 a3 a4 a5 : ZMod 2,
      let f : Fin 6 → ZMod 2 := ![a0, a1, a2, a3, a4, a5]
      let arcs := Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ threeDisjointArcs6.Adj p.1 p.2
      let c0 := #(arcs.filter fun p ↦ twoThreeArcOp (f p.1) (f p.2) = 0)
      let c1 := #(arcs.filter fun p ↦ twoThreeArcOp (f p.1) (f p.2) = 1)
      let c2 := #(arcs.filter fun p ↦ twoThreeArcOp (f p.1) (f p.2) = 2)
      (#(Finset.univ.filter fun z : Fin 6 ↦ f z = 0) ≤
          #(Finset.univ.filter fun z : Fin 6 ↦ f z = 1) + 1 ∧
        #(Finset.univ.filter fun z : Fin 6 ↦ f z = 1) ≤
          #(Finset.univ.filter fun z : Fin 6 ↦ f z = 0) + 1) →
        ¬(c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1 ∧ c0 ≤ c2 + 1 ∧ c2 ≤ c0 + 1 ∧
          c1 ≤ c2 + 1 ∧ c2 ≤ c1 + 1) := by
  decide

/-- Section 3.3.1 remark: the digraph of three mutually non-incident arcs on `Fin 6` is not
`(2,3)`-cordial. -/
theorem not_isTwoThreeCordial_threeK2_fin6 : ¬ IsTwoThreeCordial threeDisjointArcs6 := by
  rw [isTwoThreeCordial_def, isDigraphCordial_def]
  rintro ⟨_, f, hfv, hfa⟩
  have hf_all : IsFriendly f := by
    let eS : Fin 6 ≃ digraphSupport threeDisjointArcs6 :=
      { toFun := fun i ↦ ⟨i, (Set.ext_iff.mp threeDisjointArcs6_support i).mpr (Set.mem_univ i)⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (isFriendly_comp_equiv_iff eS (fun v : digraphSupport threeDisjointArcs6 ↦ f v.1)).mpr hfv
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter] at hf_all
  rw [isFriendly_zmod3_iff, labelCount_arcSet_twoThreeArcOp,
    labelCount_arcSet_twoThreeArcOp, labelCount_arcSet_twoThreeArcOp] at hfa
  have hf_eq : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by
    ext i; fin_cases i <;> rfl
  rw [hf_eq] at hf_all hfa
  exact fin6_threeArcs_exhaust (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hf_all hfa

/-- Digraph of three mutually non-incident arcs `(0,1), (2,3), (4,5)` on `Fin 7` with
isolated vertex `6`. -/
@[expose] def threeDisjointArcs7 : Digraph (Fin 7) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5)

/-- Decidable adjacency for `threeDisjointArcs7`. -/
instance instDecidableRelThreeDisjointArcs7Adj :
    DecidableRel threeDisjointArcs7.Adj :=
  inferInstanceAs (DecidableRel fun u v : Fin 7 ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5))

/-- Section 3.3.1 remark: on `Fin 7` (with one isolated vertex), three mutually non-incident
arcs admit an all-vertex friendly labeling that is `(2,3)`-cordial on arcs. -/
theorem exists_allVertsFriendly_threeK2_fin7 :
    ∃ f : Fin 7 → ZMod 2,
      IsFriendly f ∧
        IsFriendly (fun a : threeDisjointArcs7.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)) := by
  let f : Fin 7 → ZMod 2 := ![0, 0, 0, 1, 1, 0, 1]
  refine ⟨f, ?_, ?_⟩
  · rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]
    decide
  · rw [isFriendly_zmod3_iff, labelCount_arcSet_twoThreeArcOp,
      labelCount_arcSet_twoThreeArcOp, labelCount_arcSet_twoThreeArcOp]
    decide

end ThreeK2Remark

end Papers.arxiv_2408_13853
