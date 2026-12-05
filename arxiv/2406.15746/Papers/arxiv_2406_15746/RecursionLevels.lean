module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2406_15746.ChromaticallyLabelled

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Levels of Recursion: Addition–Identification and Clique Base Cases

Formalization of Section 6 (`\label{sec:levels}`, lines 1660–1760) of Graham Farr and Kerri
Morgan, *Graph polynomials: some questions on the edge* (`arXiv:2406.15746v1`), under standard Lean
axioms.

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 6, lines 1660–1760).

## Formalization Notes

* **Addition–identification (Section 6, line 1700)**: identifying $u, v \in C$ decreases both $|V|$
  and $|\mathrm{dom}\,f|$ by $1$, giving factor $p$ on the identified term
  (`labeledExtendableColoringFun_add_identify_unscaled_ne`).
* **Totally labelled clique evaluation (Section 6, line 1721)**: omits $(1 - \lambda p)^{|U|}$
  when $U \ne \emptyset$ (`labeledExtendableColoringFun_clique_uncolored_ne`).
-/

public section

open Set Function
open scoped BigOperators

namespace Papers.arxiv_2406_15746

universe u v w

/-! ### 1. Levels of Recursion: Addition–Identification and Clique Base Cases -/

section LevelsOfRecursion

variable {V : Type u} {Λ : Type v} {Λ' : Type w}

/-- Add an edge `{u, v}` to `L.graph` while preserving `L.colored` and `L.uncolored`. -/
def ChromaticallyLabeledGraph.addEdge (L : ChromaticallyLabeledGraph V) (u v : V)
    (_hne : u ≠ v) : ChromaticallyLabeledGraph V where
  graph := L.graph ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)}
  colored := L.colored; uncolored := L.uncolored; disjoint := L.disjoint

/-- Unfolding characterization of `ChromaticallyLabeledGraph.addEdge`. -/
theorem ChromaticallyLabeledGraph.addEdge_def (L : ChromaticallyLabeledGraph V) (u v : V)
    (hne : u ≠ v) : L.addEdge u v hne =
      ⟨L.graph ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)}, L.colored, L.uncolored, L.disjoint⟩ :=
  by rfl

/-- Underlying graph of `L.addEdge u v hne`. -/
@[simp] theorem ChromaticallyLabeledGraph.graph_addEdge (L : ChromaticallyLabeledGraph V)
    (u v : V) (hne : u ≠ v) :
    (L.addEdge u v hne).graph = L.graph ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)} := by rfl

/-- `addEdge` preserves `colored`. -/
@[simp] theorem ChromaticallyLabeledGraph.colored_addEdge (L : ChromaticallyLabeledGraph V)
    (u v : V) (hne : u ≠ v) : (L.addEdge u v hne).colored = L.colored := by rfl

/-- `addEdge` preserves `uncolored`. -/
@[simp] theorem ChromaticallyLabeledGraph.uncolored_addEdge (L : ChromaticallyLabeledGraph V)
    (u v : V) (hne : u ≠ v) : (L.addEdge u v hne).uncolored = L.uncolored := by rfl

/-- Identify two vertices `u, v ∈ L.colored`, forming `L.graph.contractEdge s(u, v)`. -/
def ChromaticallyLabeledGraph.identifyColored (L : ChromaticallyLabeledGraph V) (u v : V)
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) :
    ChromaticallyLabeledGraph (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) where
  graph := L.graph.contractEdge s(u, v)
  colored := _root_.SimpleGraph.contractProj s(u, v) '' L.colored
  uncolored := _root_.SimpleGraph.contractProj s(u, v) '' L.uncolored
  disjoint := disjoint_left.mpr fun _ ⟨_, hxC, hx⟩ ⟨_, hyU, hy⟩ ↦ by
    rcases _root_.SimpleGraph.contractProj_eq_iff.mp (hx.trans hy.symm) with rfl | hpair
    · exact disjoint_left.mp L.disjoint hxC hyU
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact disjoint_left.mp L.disjoint hv hyU
      · exact disjoint_left.mp L.disjoint hu hyU

/-- Unfolding characterization of `ChromaticallyLabeledGraph.identifyColored`. -/
theorem ChromaticallyLabeledGraph.identifyColored_def (L : ChromaticallyLabeledGraph V)
    (u v : V) (hu : u ∈ L.colored) (hv : v ∈ L.colored) :
    (L.identifyColored u v hu hv).graph = L.graph.contractEdge s(u, v) ∧
      (L.identifyColored u v hu hv).colored =
        _root_.SimpleGraph.contractProj s(u, v) '' L.colored ∧
      (L.identifyColored u v hu hv).uncolored =
        _root_.SimpleGraph.contractProj s(u, v) '' L.uncolored := by
  exact ⟨rfl, rfl, rfl⟩

/-- Underlying graph of `L.identifyColored u v hu hv`. -/
@[simp] theorem ChromaticallyLabeledGraph.graph_identifyColored
    (L : ChromaticallyLabeledGraph V) (u v : V) (hu : u ∈ L.colored) (hv : v ∈ L.colored) :
    (L.identifyColored u v hu hv).graph = L.graph.contractEdge s(u, v) := by rfl

/-- `colored` label set of `L.identifyColored u v hu hv`. -/
@[simp] theorem ChromaticallyLabeledGraph.colored_identifyColored
    (L : ChromaticallyLabeledGraph V) (u v : V) (hu : u ∈ L.colored) (hv : v ∈ L.colored) :
    (L.identifyColored u v hu hv).colored =
      _root_.SimpleGraph.contractProj s(u, v) '' L.colored := by rfl

/-- `uncolored` label set of `L.identifyColored u v hu hv`. -/
@[simp] theorem ChromaticallyLabeledGraph.uncolored_identifyColored
    (L : ChromaticallyLabeledGraph V) (u v : V) (hu : u ∈ L.colored) (hv : v ∈ L.colored) :
    (L.identifyColored u v hu hv).uncolored =
      _root_.SimpleGraph.contractProj s(u, v) '' L.uncolored := by rfl

section AddIdentify

variable {q : ℕ}

private theorem isExtendable_addEdge_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) :
    IsExtendable (L.addEdge u v hne).graph f ↔
      IsExtendable L.graph f ∧
        f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ ≠
          f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩ := by
  have hL := (isLabeledAssignment_iff.mp hLf).1
  rw [ChromaticallyLabeledGraph.graph_addEdge, isExtendable_iff_exists_coloring,
    isExtendable_iff_exists_coloring]
  refine ⟨fun ⟨col, hfcol⟩ ↦ ?_, fun ⟨⟨col, hfcol⟩, hne_f⟩ ↦ ?_⟩
  · have hadj : (L.graph ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by simp [hne]
    have h1 : (PartialAssignment.total col).assign ⟨u, mem_univ u⟩ = f.assign ⟨u, hL hu⟩ :=
      hfcol.2 ⟨u, hL hu⟩
    have h2 : (PartialAssignment.total col).assign ⟨v, mem_univ v⟩ = f.assign ⟨v, hL hv⟩ :=
      hfcol.2 ⟨v, hL hv⟩
    simp only [PartialAssignment.assign_total] at h1 h2
    exact ⟨⟨_root_.SimpleGraph.Coloring.mk col fun h ↦
      col.valid ((_root_.SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)), hfcol⟩,
      by rw [← h1, ← h2]; exact col.valid hadj⟩
  · refine ⟨_root_.SimpleGraph.Coloring.mk col fun {x y} hadj ↦ ?_, hfcol⟩
    rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.fromEdgeSet_adj, mem_singleton_iff,
      Sym2.eq_iff] at hadj
    have h1 : f.assign ⟨u, hL hu⟩ = col u :=
      (hfcol.2 ⟨u, hL hu⟩).symm.trans (PartialAssignment.assign_total _ _)
    have h2 : f.assign ⟨v, hL hv⟩ = col v :=
      (hfcol.2 ⟨v, hL hv⟩).symm.trans (PartialAssignment.assign_total _ _)
    rcases hadj with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact col.valid hG
    · rw [← h1, ← h2]; exact hne_f
    · rw [← h2, ← h1]; exact hne_f.symm

private theorem neighborColors_addEdge_eq {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f g : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) (hfg : f ≤ g)
    {z : V} (hz : z ∉ g.dom) :
    neighborColors (L.addEdge u v hne).graph g z = neighborColors L.graph g z := by
  have hL := (isLabeledAssignment_iff.mp hLf).1
  have hzu : z ≠ u := fun h ↦ hz (hfg.1 (h ▸ hL hu))
  have hzv : z ≠ v := fun h ↦ hz (hfg.1 (h ▸ hL hv))
  ext c; simp only [mem_neighborColors_iff, ChromaticallyLabeledGraph.graph_addEdge,
    _root_.SimpleGraph.sup_adj, _root_.SimpleGraph.fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff]
  refine exists_congr fun w ↦ and_congr_left fun _ ↦ ⟨?_, fun h ↦ Or.inl h⟩
  rintro (h | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩)
  · exact h
  · exact (hzu rfl).elim
  · exact (hzv rfl).elim

private theorem isImmediatelyForced_addEdge_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f g : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) (hfg : f ≤ g) (z : V) :
    IsImmediatelyForced (L.addEdge u v hne).graph g z ↔ IsImmediatelyForced L.graph g z := by
  by_cases hzg : z ∈ g.dom
  · simp [isImmediatelyForced_def, hzg]
  · rw [isImmediatelyForced_def, isImmediatelyForced_def,
      neighborColors_addEdge_eq hu hv hne hLf hfg hzg]

private theorem forceStep_addEdge_eq {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f g : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) (hfg : f ≤ g)
    {z : V} (hfz : IsImmediatelyForced L.graph g z) :
    forceStep (L.addEdge u v hne).graph g z = forceStep L.graph g z := by
  have hfz' := (isImmediatelyForced_addEdge_iff hu hv hne hLf hfg z).mpr hfz
  refine PartialAssignment.ext_assign
    ((dom_forceStep_of_forced hfz').trans (dom_forceStep_of_forced hfz).symm) fun x hx ↦ ?_
  by_cases hxg : x ∈ g.dom
  · exact ((le_forceStep _ g z).2 ⟨x, hxg⟩).trans ((le_forceStep _ g z).2 ⟨x, hxg⟩).symm
  · have hxz : x = z := by
      rw [dom_forceStep_of_forced hfz'] at hx; exact (mem_insert_iff.mp hx).resolve_right hxg
    subst hxz
    have hs := forceStep_assign_self_notMem_neighborColors hfz'
    rw [neighborColors_addEdge_eq hu hv hne hLf hfg hfz.2.1] at hs
    exact (forceStep_assign_self_eq_of_notMem hfz hs).symm

private theorem forcesTo_addEdge_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f g : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) :
    ForcesTo (L.addEdge u v hne).graph f g ↔ ForcesTo L.graph f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact ForcesTo.refl _
    | @step g' z hfg' hfz ih =>
      have hfz' := (isImmediatelyForced_addEdge_iff hu hv hne hLf hfg'.le z).mp hfz
      rw [forceStep_addEdge_eq hu hv hne hLf hfg'.le hfz']
      exact ForcesTo.step ih hfz'
  · induction h with
    | refl => exact ForcesTo.refl _
    | @step g' z hfg' hfz ih =>
      rw [← forceStep_addEdge_eq hu hv hne hLf hfg'.le hfz]
      exact ForcesTo.step ih ((isImmediatelyForced_addEdge_iff hu hv hne hLf hfg'.le z).mpr hfz)

private theorem forcesColoring_addEdge_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v)
    {f : PartialColorAssignment V q} (hLf : IsLabeledAssignment L f) :
    ForcesColoring (L.addEdge u v hne).graph f ↔
      ForcesColoring L.graph f ∧
        f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ ≠
          f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩ := by
  have hL := (isLabeledAssignment_iff.mp hLf).1
  refine ⟨fun h ↦ ?_, fun ⟨⟨g, hfg, hgtot, hgcol⟩, hne_f⟩ ↦ ?_⟩
  · have hext := (isExtendable_addEdge_iff hu hv hne hLf).mp h.isExtendable
    rcases h with ⟨g, hfg, hgtot, hgcol⟩
    refine ⟨⟨g, (forcesTo_addEdge_iff hu hv hne hLf).mp hfg, hgtot,
      SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ hadj hx hy ↦
        SimpleGraph.isPartialColoring_iff_adj_ne.mp hgcol
          ((_root_.SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl hadj)) hx hy⟩, hext.2⟩
  · refine ⟨g, (forcesTo_addEdge_iff hu hv hne hLf).mpr hfg, hgtot, ?_⟩
    rw [SimpleGraph.isPartialColoring_iff_adj_ne]
    have hgu : g.assign ⟨u, hfg.le.1 (hL hu)⟩ = f.assign ⟨u, hL hu⟩ := hfg.le.2 ⟨u, hL hu⟩
    have hgv : g.assign ⟨v, hfg.le.1 (hL hv)⟩ = f.assign ⟨v, hL hv⟩ := hfg.le.2 ⟨v, hL hv⟩
    intro x y hadj hx hy
    rw [ChromaticallyLabeledGraph.graph_addEdge, _root_.SimpleGraph.sup_adj,
      _root_.SimpleGraph.fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hgcol hG hx hy
    · rw [hgu, hgv]; exact hne_f
    · rw [hgv, hgu]; exact hne_f.symm

private def pullBackAssign (u v : V) {q : ℕ}
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q) :
    PartialColorAssignment V q where
  dom := _root_.SimpleGraph.contractProj s(u, v) ⁻¹' g.dom
  assign x := g.assign ⟨_root_.SimpleGraph.contractProj s(u, v) x.1, x.2⟩

private theorem toOptionEquiv_pullBackAssign (u v : V)
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (x : V) :
    PartialAssignment.toOptionEquiv V (Fin q) (pullBackAssign u v g) x =
      PartialAssignment.toOptionEquiv
        (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) (Fin q) g
        (_root_.SimpleGraph.contractProj s(u, v) x) := by
  by_cases hx : x ∈ (pullBackAssign u v g).dom
  · have hqx : _root_.SimpleGraph.contractProj s(u, v) x ∈ g.dom := hx
    rw [PartialAssignment.toOptionEquiv_apply_of_mem hx,
      PartialAssignment.toOptionEquiv_apply_of_mem hqx]; rfl
  · have hqx : _root_.SimpleGraph.contractProj s(u, v) x ∉ g.dom := hx
    rw [PartialAssignment.toOptionEquiv_apply_of_notMem hx,
      PartialAssignment.toOptionEquiv_apply_of_notMem hqx]

private noncomputable def identifyAssignEquiv (L : ChromaticallyLabeledGraph V) (u v : V)
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (q : ℕ) :
    {f : PartialColorAssignment V q // ∃ hLf : IsLabeledAssignment L f,
      f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
        f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩} ≃
      {f : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q //
        IsLabeledAssignment (L.identifyColored u v hu hv) f} where
  toFun f :=
    let e := PartialAssignment.toOptionEquiv V (Fin q)
    let eQ := PartialAssignment.toOptionEquiv
      (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) (Fin q)
    let hL := isLabeledAssignment_iff.mp f.2.1
    let φ : Quotient (_root_.SimpleGraph.edgeSetoid s(u, v)) → Option (Fin q) :=
      Quotient.lift (e f.1) fun _ _ hab ↦ by
        rcases _root_.SimpleGraph.edgeSetoid_rel_iff.mp hab with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [PartialAssignment.toOptionEquiv_apply_of_mem (hL.1 hu),
              PartialAssignment.toOptionEquiv_apply_of_mem (hL.1 hv), f.2.2]
          · rw [PartialAssignment.toOptionEquiv_apply_of_mem (hL.1 hv),
              PartialAssignment.toOptionEquiv_apply_of_mem (hL.1 hu), f.2.2]
    ⟨eQ.symm φ, by
      rw [isLabeledAssignment_iff, ChromaticallyLabeledGraph.colored_identifyColored,
        ChromaticallyLabeledGraph.uncolored_identifyColored]
      refine ⟨fun _ ⟨x, hxC, hx⟩ ↦ ?_, fun a ha ↦ ⟨mem_univ a, fun ⟨y, hyU, hy⟩ ↦ ?_⟩⟩
      · subst hx; change (e f.1 x).isSome = true
        rw [PartialAssignment.toOptionEquiv_apply_of_mem (hL.1 hxC)]; rfl
      · subst hy; have hy : (e f.1 y).isSome = true := ha
        have hyf : y ∈ f.1.dom := by
          by_contra hny; rw [PartialAssignment.toOptionEquiv_apply_of_notMem hny] at hy; simp at hy
        exact (hL.2 hyf).2 hyU⟩
  invFun g :=
    let hgL := isLabeledAssignment_iff.mp g.2
    ⟨pullBackAssign u v g.1,
      ⟨isLabeledAssignment_iff.mpr ⟨fun x hxC ↦ hgL.1 ⟨x, hxC, rfl⟩,
        fun x hxg ↦ ⟨mem_univ x, fun hxU ↦ (hgL.2 hxg).2 ⟨x, hxU, rfl⟩⟩⟩,
        by have hq : _root_.SimpleGraph.contractProj s(u, v) u =
               _root_.SimpleGraph.contractProj s(u, v) v :=
             _root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
           change g.1.assign ⟨_root_.SimpleGraph.contractProj s(u, v) u, _⟩ =
             g.1.assign ⟨_root_.SimpleGraph.contractProj s(u, v) v, _⟩
           congr 1; exact Subtype.ext hq⟩⟩
  left_inv f := by
    apply Subtype.ext; apply (PartialAssignment.toOptionEquiv V (Fin q)).injective; funext x
    rw [toOptionEquiv_pullBackAssign, Equiv.apply_symm_apply,
      _root_.SimpleGraph.contractProj_def]; rfl
  right_inv g := by
    apply Subtype.ext; apply (PartialAssignment.toOptionEquiv _ (Fin q)).injective; funext a
    induction a using Quotient.ind with | _ x =>
      dsimp; rw [Equiv.apply_symm_apply]; exact toOptionEquiv_pullBackAssign u v g.1 x

private theorem pullBackAssign_dom_ncard [Finite V] {u v : V} (hne : u ≠ v)
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hu : _root_.SimpleGraph.contractProj s(u, v) u ∈ g.dom) :
    (pullBackAssign u v g).dom.ncard = g.dom.ncard + 1 := by
  let π := _root_.SimpleGraph.contractProj s(u, v)
  have hpi : ∀ y : V, π y = ⟦y⟧ := congrFun (_root_.SimpleGraph.contractProj_def s(u, v))
  let D := (pullBackAssign u v g).dom
  have huv_q : π u = π v := _root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
  have hvD : v ∈ D := by change π v ∈ g.dom; rw [← huv_q]; exact hu
  have himg : π '' (D \ {v}) = g.dom := by
    ext a; refine ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx.1, fun ha ↦ ?_⟩
    rcases Quotient.exists_rep a with ⟨x, rfl⟩
    by_cases hx : x = v
    · exact ⟨u, ⟨hu, hne⟩, huv_q.trans (hx ▸ hpi v)⟩
    · exact ⟨x, ⟨by change π x ∈ g.dom; rw [hpi]; exact ha, hx⟩, hpi x⟩
  have hinj : Set.InjOn π (D \ {v}) := fun x hx y hy hxy ↦ by
    rcases _root_.SimpleGraph.contractProj_eq_iff.mp hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hy.2 h).elim
      · exact (hx.2 h).elim
  have h1 := ncard_insert_of_notMem (a := v) (s := D \ {v}) (fun h ↦ h.2 rfl)
    ((Set.toFinite D).sdiff)
  rw [insert_sdiff_self_of_mem hvD] at h1
  rw [show (pullBackAssign u v g).dom = D from rfl, h1, ← himg, hinj.ncard_image]

private theorem isExtendable_pullBackAssign_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hnadj : ¬ L.graph.Adj u v)
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hgL : IsLabeledAssignment (L.identifyColored u v hu hv) g) :
    IsExtendable L.graph (pullBackAssign u v g) ↔
      IsExtendable (L.identifyColored u v hu hv).graph g := by
  have hgC := (isLabeledAssignment_iff.mp hgL).1
  rw [isExtendable_iff_exists_coloring, isExtendable_iff_exists_coloring,
    ChromaticallyLabeledGraph.graph_identifyColored]
  refine ⟨fun ⟨col, hcol⟩ ↦ ?_, fun ⟨col, hcol⟩ ↦ ?_⟩
  · have huv : col u = col v := by
      have hu' : u ∈ (pullBackAssign u v g).dom := hgC ⟨u, hu, rfl⟩
      have hv' : v ∈ (pullBackAssign u v g).dom := hgC ⟨v, hv, rfl⟩
      have h1 : (pullBackAssign u v g).assign ⟨u, hu'⟩ = col u :=
        (hcol.2 ⟨u, hu'⟩).symm.trans (PartialAssignment.assign_total _ _)
      have h2 : (pullBackAssign u v g).assign ⟨v, hv'⟩ = col v :=
        (hcol.2 ⟨v, hv'⟩).symm.trans (PartialAssignment.assign_total _ _)
      rw [← h1, ← h2]
      change g.assign ⟨_root_.SimpleGraph.contractProj s(u, v) u, hu'⟩ =
        g.assign ⟨_root_.SimpleGraph.contractProj s(u, v) v, hv'⟩
      congr 1
      exact Subtype.ext (_root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl))
    refine ⟨_root_.SimpleGraph.Coloring.mk
      (Quotient.lift col fun _ _ hab ↦ by
        rcases _root_.SimpleGraph.edgeSetoid_rel_iff.mp hab with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm)
      fun {a b} hadj ↦ ?_,
      ⟨fun _ _ ↦ mem_univ _, fun ⟨a, ha⟩ ↦ Quotient.inductionOn a (fun x hx ↦ by
        rw [PartialAssignment.assign_total]
        exact ((hcol.2 ⟨x, hx⟩).symm.trans (PartialAssignment.assign_total _ _)).symm) ha⟩⟩
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := _root_.SimpleGraph.contractEdge_adj_iff.mp hadj
    exact col.valid hxy
  · refine ⟨_root_.SimpleGraph.Coloring.mk
      (fun x ↦ col (_root_.SimpleGraph.contractProj s(u, v) x)) fun {x y} hxy ↦ ?_,
      ⟨fun _ _ ↦ mem_univ _, fun ⟨x, hx⟩ ↦ by
        rw [PartialAssignment.assign_total]
        exact ((hcol.2 ⟨_root_.SimpleGraph.contractProj s(u, v) x, hx⟩).symm.trans
          (PartialAssignment.assign_total _ _)).symm⟩⟩
    have hqne : _root_.SimpleGraph.contractProj s(u, v) x ≠
        _root_.SimpleGraph.contractProj s(u, v) y := fun hq ↦ by
      rcases _root_.SimpleGraph.contractProj_eq_iff.mp hq with rfl | hpair
      · exact L.graph.ne_of_adj hxy rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj hxy
        · exact hnadj hxy.symm
    exact col.valid (_root_.SimpleGraph.contractEdge_adj_iff.mpr ⟨hqne, x, y, hxy, rfl, rfl⟩)

private theorem neighborColors_pullBackAssign_eq (G : _root_.SimpleGraph V) {u v : V}
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hu_dom : _root_.SimpleGraph.contractProj s(u, v) u ∈ g.dom)
    {z : V} (hzg : _root_.SimpleGraph.contractProj s(u, v) z ∉ g.dom) :
    neighborColors G (pullBackAssign u v g) z =
      neighborColors (G.contractEdge s(u, v)) g (_root_.SimpleGraph.contractProj s(u, v) z) := by
  have huv_q : _root_.SimpleGraph.contractProj s(u, v) u =
      _root_.SimpleGraph.contractProj s(u, v) v :=
    _root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
  have hv_dom : _root_.SimpleGraph.contractProj s(u, v) v ∈ g.dom := huv_q ▸ hu_dom
  have hzu : z ≠ u := fun h ↦ hzg (h ▸ hu_dom)
  have hzv : z ≠ v := fun h ↦ hzg (h ▸ hv_dom)
  ext c; simp only [mem_neighborColors_iff, _root_.SimpleGraph.contractEdge_adj_iff]
  refine ⟨fun ⟨w, hadj, hw, hcw⟩ ↦ ?_, fun ⟨_, ⟨_, x, y, hxy, hxz, rfl⟩, hy, hcy⟩ ↦ ?_⟩
  · have hqne : _root_.SimpleGraph.contractProj s(u, v) z ≠
        _root_.SimpleGraph.contractProj s(u, v) w := fun hq ↦ by
      rcases _root_.SimpleGraph.contractProj_eq_iff.mp hq with rfl | hpair
      · exact G.ne_of_adj hadj rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨hz', _⟩ | ⟨hz', _⟩
        · exact absurd hz' hzu
        · exact absurd hz' hzv
    exact ⟨_root_.SimpleGraph.contractProj s(u, v) w, ⟨hqne, z, w, hadj, rfl, rfl⟩, hw, hcw⟩
  · rcases _root_.SimpleGraph.contractProj_eq_iff.mp hxz with rfl | hpair
    · exact ⟨y, hxy, hy, hcy⟩
    · rcases Sym2.eq_iff.mp hpair with ⟨_, hzv'⟩ | ⟨_, hzu'⟩
      · exact absurd hzv' hzv
      · exact absurd hzu' hzu

private theorem isImmediatelyForced_pullBackAssign_iff (G : _root_.SimpleGraph V) {u v : V}
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hu_dom : _root_.SimpleGraph.contractProj s(u, v) u ∈ g.dom) (z : V) :
    IsImmediatelyForced G (pullBackAssign u v g) z ↔
      IsImmediatelyForced (G.contractEdge s(u, v)) g
        (_root_.SimpleGraph.contractProj s(u, v) z) := by
  by_cases hzg : _root_.SimpleGraph.contractProj s(u, v) z ∈ g.dom
  · have hz' : z ∈ (pullBackAssign u v g).dom := hzg
    simp [isImmediatelyForced_def, hzg, hz']
  · have hz' : z ∉ (pullBackAssign u v g).dom := hzg
    simp [isImmediatelyForced_def, hzg, hz', neighborColors_pullBackAssign_eq G g hu_dom hzg]

private theorem pullBackAssign_forceStep (G : _root_.SimpleGraph V) {u v : V}
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hu_dom : _root_.SimpleGraph.contractProj s(u, v) u ∈ g.dom) {z : V}
    (hfz : IsImmediatelyForced G (pullBackAssign u v g) z) :
    pullBackAssign u v
        (forceStep (G.contractEdge s(u, v)) g (_root_.SimpleGraph.contractProj s(u, v) z)) =
      forceStep G (pullBackAssign u v g) z := by
  have hfz' := (isImmediatelyForced_pullBackAssign_iff G g hu_dom z).mp hfz
  have hv_dom : _root_.SimpleGraph.contractProj s(u, v) v ∈ g.dom :=
    (_root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl) :
      _root_.SimpleGraph.contractProj s(u, v) u =
        _root_.SimpleGraph.contractProj s(u, v) v) ▸ hu_dom
  have hz : z ∉ (pullBackAssign u v g).dom := hfz.2.1
  have hzu : z ≠ u := fun h ↦ hz (h ▸ hu_dom)
  have hzv : z ≠ v := fun h ↦ hz (h ▸ hv_dom)
  have hnb := neighborColors_pullBackAssign_eq G g hu_dom hz
  refine PartialAssignment.ext_assign ?_ fun x hx ↦ ?_
  · ext w
    change _root_.SimpleGraph.contractProj s(u, v) w ∈
        (forceStep (G.contractEdge s(u, v)) g
          (_root_.SimpleGraph.contractProj s(u, v) z)).dom ↔
      w ∈ (forceStep G (pullBackAssign u v g) z).dom
    rw [dom_forceStep_of_forced hfz', dom_forceStep_of_forced hfz, mem_insert_iff, mem_insert_iff]
    refine or_congr_left ⟨fun hq ↦ ?_, fun h ↦ h ▸ rfl⟩
    rcases _root_.SimpleGraph.contractProj_eq_iff.mp hq with hqz | hpair
    · exact hqz
    · rcases Sym2.eq_iff.mp hpair with ⟨_, hzv'⟩ | ⟨_, hzu'⟩
      · exact absurd hzv' hzv
      · exact absurd hzu' hzu
  · have hx' : x ∈ (forceStep G (pullBackAssign u v g) z).dom := by
      change _root_.SimpleGraph.contractProj s(u, v) x ∈
        (forceStep (G.contractEdge s(u, v)) g (_root_.SimpleGraph.contractProj s(u, v) z)).dom at hx
      rw [dom_forceStep_of_forced hfz', mem_insert_iff] at hx
      rw [dom_forceStep_of_forced hfz, mem_insert_iff]
      rcases hx with hq | hxg
      · rcases _root_.SimpleGraph.contractProj_eq_iff.mp hq with hqz | hpair
        · exact Or.inl hqz
        · rcases Sym2.eq_iff.mp hpair with ⟨_, hzv'⟩ | ⟨_, hzu'⟩
          · exact absurd hzv' hzv
          · exact absurd hzu' hzu
      · exact Or.inr hxg
    change (forceStep (G.contractEdge s(u, v)) g
        (_root_.SimpleGraph.contractProj s(u, v) z)).assign
        ⟨_root_.SimpleGraph.contractProj s(u, v) x, hx⟩ =
      (forceStep G (pullBackAssign u v g) z).assign ⟨x, hx'⟩
    by_cases hxg : x ∈ (pullBackAssign u v g).dom
    · exact ((le_forceStep (G.contractEdge s(u, v)) g
          (_root_.SimpleGraph.contractProj s(u, v) z)).2
          ⟨_root_.SimpleGraph.contractProj s(u, v) x, hxg⟩).trans
        ((le_forceStep G (pullBackAssign u v g) z).2 ⟨x, hxg⟩).symm
    · have hxz : x = z := by
        rw [dom_forceStep_of_forced hfz] at hx'; exact (mem_insert_iff.mp hx').resolve_right hxg
      subst hxz
      have hs1 := forceStep_assign_self_notMem_neighborColors hfz'
      rw [← hnb] at hs1
      exact (forceStep_assign_self_eq_of_notMem hfz hs1).symm

private theorem isPartialColoring_pullBackAssign_iff (G : _root_.SimpleGraph V) {u v : V}
    (hnadj : ¬ G.Adj u v)
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q) :
    SimpleGraph.IsPartialColoring G (pullBackAssign u v g) ↔
      SimpleGraph.IsPartialColoring (G.contractEdge s(u, v)) g := by
  rw [SimpleGraph.isPartialColoring_iff_adj_ne, SimpleGraph.isPartialColoring_iff_adj_ne]
  refine ⟨fun h ↦ by
      rintro a b hadj ha hb
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ := _root_.SimpleGraph.contractEdge_adj_iff.mp hadj
      exact h hxy ha hb,
    fun h x y hxy hx hy ↦ ?_⟩
  have hqne : _root_.SimpleGraph.contractProj s(u, v) x ≠
      _root_.SimpleGraph.contractProj s(u, v) y := fun hq ↦ by
    rcases _root_.SimpleGraph.contractProj_eq_iff.mp hq with rfl | hpair
    · exact G.ne_of_adj hxy rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj hxy
      · exact hnadj hxy.symm
  exact h (_root_.SimpleGraph.contractEdge_adj_iff.mpr ⟨hqne, x, y, hxy, rfl, rfl⟩) hx hy

private theorem forcesColoring_pullBackAssign_iff {L : ChromaticallyLabeledGraph V} {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hnadj : ¬ L.graph.Adj u v)
    (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q)
    (hgL : IsLabeledAssignment (L.identifyColored u v hu hv) g) :
    ForcesColoring L.graph (pullBackAssign u v g) ↔
      ForcesColoring (L.identifyColored u v hu hv).graph g := by
  have hu_dom : _root_.SimpleGraph.contractProj s(u, v) u ∈ g.dom :=
    (isLabeledAssignment_iff.mp hgL).1 ⟨u, hu, rfl⟩
  rw [ChromaticallyLabeledGraph.graph_identifyColored]
  refine ⟨fun ⟨k, hgk, hktot, hkcol⟩ ↦ ?_, fun ⟨k, hgk, hktot, hkcol⟩ ↦ ?_⟩
  · suffices h : ∃ k', pullBackAssign u v k' = k ∧ ForcesTo (L.graph.contractEdge s(u, v)) g k' by
      obtain ⟨k', rfl, hgk'⟩ := h
      refine ⟨k', hgk', ?_, (isPartialColoring_pullBackAssign_iff L.graph hnadj k').mp hkcol⟩
      rw [PartialAssignment.isTotal_iff]; ext a
      rcases Quotient.exists_rep a with ⟨x, rfl⟩
      have hx : x ∈ (pullBackAssign u v k').dom := hktot.symm ▸ mem_univ x
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hx⟩
    clear hktot hkcol
    induction hgk with
    | refl => exact ⟨g, rfl, ForcesTo.refl g⟩
    | @step m z hgm hmz ih =>
      obtain ⟨m', rfl, hgm'⟩ := ih
      have hu_m' : _root_.SimpleGraph.contractProj s(u, v) u ∈ m'.dom := hgm'.le.1 hu_dom
      exact ⟨forceStep (L.graph.contractEdge s(u, v)) m'
          (_root_.SimpleGraph.contractProj s(u, v) z),
        pullBackAssign_forceStep L.graph m' hu_m' hmz,
        ForcesTo.step hgm' ((isImmediatelyForced_pullBackAssign_iff L.graph m' hu_m' z).mp hmz)⟩
  · suffices h : ForcesTo L.graph (pullBackAssign u v g) (pullBackAssign u v k) by
      refine ⟨pullBackAssign u v k, h, ?_,
        (isPartialColoring_pullBackAssign_iff L.graph hnadj k).mpr hkcol⟩
      rw [PartialAssignment.isTotal_iff]; ext x
      have hx : _root_.SimpleGraph.contractProj s(u, v) x ∈ k.dom := hktot.symm ▸ mem_univ _
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hx⟩
    clear hktot hkcol
    induction hgk with
    | refl => exact ForcesTo.refl _
    | @step m a hgm hma ih =>
      rcases Quotient.exists_rep a with ⟨z, rfl⟩
      have hu_m : _root_.SimpleGraph.contractProj s(u, v) u ∈ m.dom := hgm.le.1 hu_dom
      have hmz := (isImmediatelyForced_pullBackAssign_iff L.graph m hu_m z).mpr
        (by simpa [_root_.SimpleGraph.contractProj_def] using hma)
      rw [show (⟦z⟧ : Quotient _) = _root_.SimpleGraph.contractProj s(u, v) z from
          (congrFun (_root_.SimpleGraph.contractProj_def s(u, v)) z).symm,
        pullBackAssign_forceStep L.graph m hu_m hmz]
      exact ForcesTo.step ih hmz

private theorem weightedPoly_addEdge_identifyColored [Finite V]
    {L : ChromaticallyLabeledGraph V} {u v : V} (hu : u ∈ L.colored) (hv : v ∈ L.colored)
    (hne : u ≠ v) (q : ℕ) (P : _root_.SimpleGraph V → PartialColorAssignment V q → Prop)
    (PQ : _root_.SimpleGraph (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) →
      PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q → Prop)
    (hAdd : ∀ (f : PartialColorAssignment V q) (hLf : IsLabeledAssignment L f),
      P (L.addEdge u v hne).graph f ↔ P L.graph f ∧
        f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ ≠
          f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩)
    (hId : ∀ (g : PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q),
      IsLabeledAssignment (L.identifyColored u v hu hv) g →
        (P L.graph (pullBackAssign u v g) ↔ PQ (L.identifyColored u v hu hv).graph g)) :
    weightedPoly q (fun f ↦ P L.graph f ∧ IsLabeledAssignment L f) =
      weightedPoly q (fun f ↦ P (L.addEdge u v hne).graph f ∧
        IsLabeledAssignment (L.addEdge u v hne) f) +
        Polynomial.X * weightedPoly q (fun g ↦ PQ (L.identifyColored u v hu hv).graph g ∧
          IsLabeledAssignment (L.identifyColored u v hu hv) g) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  let Q := Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))
  have _ : Finite Q := Finite.of_surjective _ Quotient.exists_rep
  cases nonempty_fintype Q; cases nonempty_fintype (PartialColorAssignment Q q)
  let P_ne : PartialColorAssignment V q → Prop := fun f ↦ ∃ hLf : IsLabeledAssignment L f,
    P L.graph f ∧ f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ ≠
      f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩
  let P_eq : PartialColorAssignment V q → Prop := fun f ↦ ∃ hLf : IsLabeledAssignment L f,
    P L.graph f ∧ f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
      f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩
  have hpart : weightedPoly q (fun f ↦ P L.graph f ∧ IsLabeledAssignment L f) =
      weightedPoly q P_ne + weightedPoly q P_eq := by
    refine weightedPoly_eq_add_of_partition q (fun f ↦ ?_) (fun f ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ ↦ h1 h2)
    refine ⟨fun ⟨hP, hLf⟩ ↦ if h : f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
          f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩
        then Or.inr ⟨hLf, hP, h⟩ else Or.inl ⟨hLf, hP, h⟩,
      fun h ↦ h.elim (fun ⟨hLf, hP, _⟩ ↦ ⟨hP, hLf⟩) (fun ⟨hLf, hP, _⟩ ↦ ⟨hP, hLf⟩)⟩
  have haddL : ∀ f : PartialColorAssignment V q,
      IsLabeledAssignment (L.addEdge u v hne) f ↔ IsLabeledAssignment L f := fun f ↦ by
    simp [isLabeledAssignment_iff]
  have hne_eq : weightedPoly q P_ne = weightedPoly q (fun f ↦
      P (L.addEdge u v hne).graph f ∧ IsLabeledAssignment (L.addEdge u v hne) f) :=
    congr_arg (weightedPoly q) (funext fun f ↦ propext
      ⟨fun ⟨hLf, hP, hnf⟩ ↦ ⟨(hAdd f hLf).mpr ⟨hP, hnf⟩, (haddL f).mpr hLf⟩,
        fun ⟨hP, hLf⟩ ↦ ⟨(haddL f).mp hLf, (hAdd f ((haddL f).mp hLf)).mp hP⟩⟩)
  have heq_mul : weightedPoly q P_eq = Polynomial.X *
      weightedPoly q (fun g ↦ PQ (L.identifyColored u v hu hv).graph g ∧
        IsLabeledAssignment (L.identifyColored u v hu hv) g) := by
    let e := identifyAssignEquiv L u v hu hv q
    rw [weightedPoly_def, weightedPoly_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    have h1 : (∑ f : PartialColorAssignment V q,
        {f | P_eq f}.indicator (assignPolyWeight (Nat.card V) q) f) =
        ∑ f : {f : PartialColorAssignment V q // ∃ hLf : IsLabeledAssignment L f,
          f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
            f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩},
          {g | P L.graph g}.indicator (assignPolyWeight (Nat.card V) q) f.1 := by
      let S₁ : Finset (PartialColorAssignment V q) :=
        Finset.univ.filter fun f : PartialColorAssignment V q ↦
          ∃ hLf : IsLabeledAssignment L f, f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
            f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩
      have heq1 : (∑ f ∈ S₁, {g | P L.graph g}.indicator (assignPolyWeight (Nat.card V) q) f) =
          ∑ f : {f : PartialColorAssignment V q // ∃ hLf : IsLabeledAssignment L f,
            f.assign ⟨u, (isLabeledAssignment_iff.mp hLf).1 hu⟩ =
              f.assign ⟨v, (isLabeledAssignment_iff.mp hLf).1 hv⟩},
            {g | P L.graph g}.indicator (assignPolyWeight (Nat.card V) q) f.1 := by
        rw [← Finset.sum_coe_sort S₁]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp [S₁]) _ _ fun _ ↦ rfl
      rw [← heq1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs with h
      · by_cases hP : P L.graph f
        · rw [Set.indicator_of_mem (s := {g | P L.graph g}) hP,
            Set.indicator_of_mem (s := {f | P_eq f}) ⟨h.1, hP, h.2⟩]
        · rw [Set.indicator_of_notMem (s := {g | P L.graph g}) hP,
            Set.indicator_of_notMem (s := {f | P_eq f}) fun ⟨_, hp, _⟩ ↦ hP hp]
      · rw [Set.indicator_of_notMem (s := {f | P_eq f}) fun ⟨hLf, _, heq⟩ ↦ h ⟨hLf, heq⟩]
    have h2 : (∑ g : PartialColorAssignment Q q,
        Polynomial.X * {g | PQ (L.identifyColored u v hu hv).graph g ∧
          IsLabeledAssignment (L.identifyColored u v hu hv) g}.indicator
            (assignPolyWeight (Nat.card Q) q) g) =
        ∑ g : {g : PartialColorAssignment Q q //
          IsLabeledAssignment (L.identifyColored u v hu hv) g},
          Polynomial.X * {k | PQ (L.identifyColored u v hu hv).graph k}.indicator
            (assignPolyWeight (Nat.card Q) q) g.1 := by
      let S₂ : Finset (PartialColorAssignment Q q) :=
        Finset.univ.filter fun g : PartialColorAssignment Q q ↦
          IsLabeledAssignment (L.identifyColored u v hu hv) g
      have heq2 : (∑ g ∈ S₂, Polynomial.X *
            {k | PQ (L.identifyColored u v hu hv).graph k}.indicator
              (assignPolyWeight (Nat.card Q) q) g) =
          ∑ g : {g : PartialColorAssignment Q q //
            IsLabeledAssignment (L.identifyColored u v hu hv) g},
            Polynomial.X * {k | PQ (L.identifyColored u v hu hv).graph k}.indicator
              (assignPolyWeight (Nat.card Q) q) g.1 := by
        rw [← Finset.sum_coe_sort S₂]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp [S₂]) _ _ fun _ ↦ rfl
      rw [← heq2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      let T₁ : Set (PartialColorAssignment Q q) :=
        {k | PQ (L.identifyColored u v hu hv).graph k}
      let T₂ : Set (PartialColorAssignment Q q) :=
        {g | PQ (L.identifyColored u v hu hv).graph g ∧
          IsLabeledAssignment (L.identifyColored u v hu hv) g}
      split_ifs with hL
      · by_cases hP : PQ (L.identifyColored u v hu hv).graph g
        · rw [Set.indicator_of_mem (s := T₁) hP, Set.indicator_of_mem (s := T₂) ⟨hP, hL⟩]
        · rw [Set.indicator_of_notMem (s := T₁) hP,
            Set.indicator_of_notMem (s := T₂) fun h ↦ hP h.1]
      · rw [Set.indicator_of_notMem (s := T₂) fun h ↦ hL h.2, mul_zero]
    rw [h1, h2, ← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hwt : assignPolyWeight (Nat.card V) q (pullBackAssign u v g.1) =
        Polynomial.X * assignPolyWeight (Nat.card Q) q g.1 := by
      have hcardV :=
        ((_root_.SimpleGraph.top_adj u v).mpr hne).natCard_quotient_edgeSetoid_add_one.symm
      rw [assignPolyWeight_def, assignPolyWeight_def, hcardV,
        pullBackAssign_dom_ncard hne g.1 ((isLabeledAssignment_iff.mp g.2).1 ⟨u, hu, rfl⟩),
        show g.1.dom.ncard + 1 = 1 + g.1.dom.ncard by omega, pow_add, pow_one,
        show Nat.card Q + 1 - (1 + g.1.dom.ncard) = Nat.card Q - g.1.dom.ncard by omega]
      ring
    change {f | P L.graph f}.indicator (assignPolyWeight (Nat.card V) q) (pullBackAssign u v g.1) =
      _
    by_cases hPQ : PQ (L.identifyColored u v hu hv).graph g.1
    · rw [Set.indicator_of_mem ((hId g.1 g.2).mpr hPQ), Set.indicator_of_mem hPQ, hwt]
    · rw [Set.indicator_of_notMem (fun h ↦ hPQ ((hId g.1 g.2).mp h)), Set.indicator_of_notMem hPQ,
        mul_zero]
  rw [hpart, hne_eq, heq_mul]

/-- **Section 6 Addition–Identification Recurrence for `EC` (polynomial form)**. -/
theorem labeledExtendableColoringPoly_eq_addEdge_add_X_mul_identifyColored
    (L : ChromaticallyLabeledGraph V) [Finite V] {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v) (hnadj : ¬ L.graph.Adj u v)
    (q : ℕ) :
    labeledExtendableColoringPoly L q =
      labeledExtendableColoringPoly (L.addEdge u v hne) q +
        Polynomial.X * labeledExtendableColoringPoly (L.identifyColored u v hu hv) q := by
  have hiff : ∀ M : ChromaticallyLabeledGraph V,
      (IsLabeledExtendable M : PartialColorAssignment V q → Prop) =
        fun f ↦ IsExtendable M.graph f ∧ IsLabeledAssignment M f :=
    fun _ ↦ funext fun f ↦ propext isLabeledExtendable_iff
  have hiffQ : (IsLabeledExtendable (L.identifyColored u v hu hv) :
      PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q → Prop) =
        fun g ↦ IsExtendable (L.identifyColored u v hu hv).graph g ∧
          IsLabeledAssignment (L.identifyColored u v hu hv) g :=
    funext fun g ↦ propext isLabeledExtendable_iff
  rw [labeledExtendableColoringPoly_def, labeledExtendableColoringPoly_def,
    labeledExtendableColoringPoly_def, hiff L, hiff _, hiffQ]
  exact weightedPoly_addEdge_identifyColored hu hv hne q IsExtendable IsExtendable
    (fun _ hLf ↦ isExtendable_addEdge_iff hu hv hne hLf)
    (fun g hgL ↦ isExtendable_pullBackAssign_iff hu hv hnadj g hgL)

/-- **Section 6 Addition–Identification Recurrence for `EC`** (line 1699, with factor $p$). -/
theorem labeledExtendableColoringFun_eq_addEdge_add_mul_identifyColored
    (L : ChromaticallyLabeledGraph V) [Finite V] {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v) (hnadj : ¬ L.graph.Adj u v)
    (p : ℝ) (q : ℕ) :
    labeledExtendableColoringFun L p q =
      labeledExtendableColoringFun (L.addEdge u v hne) p q +
        p * labeledExtendableColoringFun (L.identifyColored u v hu hv) p q := by
  rw [← aeval_labeledExtendableColoringPoly,
    labeledExtendableColoringPoly_eq_addEdge_add_X_mul_identifyColored L hu hv hne hnadj q,
    map_add, map_mul, Polynomial.aeval_X, aeval_labeledExtendableColoringPoly,
    aeval_labeledExtendableColoringPoly]

/-- **Section 6 Addition–Identification Recurrence for `FC` (polynomial form)**. -/
theorem labeledForcedColoringPoly_eq_addEdge_add_X_mul_identifyColored
    (L : ChromaticallyLabeledGraph V) [Finite V] {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v) (hnadj : ¬ L.graph.Adj u v)
    (q : ℕ) :
    labeledForcedColoringPoly L q =
      labeledForcedColoringPoly (L.addEdge u v hne) q +
        Polynomial.X * labeledForcedColoringPoly (L.identifyColored u v hu hv) q := by
  have hiff : ∀ M : ChromaticallyLabeledGraph V,
      (LabeledForcesColoring M : PartialColorAssignment V q → Prop) =
        fun f ↦ ForcesColoring M.graph f ∧ IsLabeledAssignment M f :=
    fun _ ↦ funext fun f ↦ propext labeledForcesColoring_iff
  have hiffQ : (LabeledForcesColoring (L.identifyColored u v hu hv) :
      PartialColorAssignment (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) q → Prop) =
        fun g ↦ ForcesColoring (L.identifyColored u v hu hv).graph g ∧
          IsLabeledAssignment (L.identifyColored u v hu hv) g :=
    funext fun g ↦ propext labeledForcesColoring_iff
  rw [labeledForcedColoringPoly_def, labeledForcedColoringPoly_def,
    labeledForcedColoringPoly_def, hiff L, hiff _, hiffQ]
  exact weightedPoly_addEdge_identifyColored hu hv hne q ForcesColoring ForcesColoring
    (fun _ hLf ↦ forcesColoring_addEdge_iff hu hv hne hLf)
    (fun g hgL ↦ forcesColoring_pullBackAssign_iff hu hv hnadj g hgL)

/-- **Section 6 Addition–Identification Recurrence for `FC`** (line 1745, with factor $p$). -/
theorem labeledForcedColoringFun_eq_addEdge_add_mul_identifyColored
    (L : ChromaticallyLabeledGraph V) [Finite V] {u v : V}
    (hu : u ∈ L.colored) (hv : v ∈ L.colored) (hne : u ≠ v) (hnadj : ¬ L.graph.Adj u v)
    (p : ℝ) (q : ℕ) :
    labeledForcedColoringFun L p q =
      labeledForcedColoringFun (L.addEdge u v hne) p q +
        p * labeledForcedColoringFun (L.identifyColored u v hu hv) p q := by
  rw [← aeval_labeledForcedColoringPoly,
    labeledForcedColoringPoly_eq_addEdge_add_X_mul_identifyColored L hu hv hne hnadj q,
    map_add, map_mul, Polynomial.aeval_X, aeval_labeledForcedColoringPoly,
    aeval_labeledForcedColoringPoly]

end AddIdentify

section CliqueBaseCases

variable {q : ℕ}

private lemma exists_perm_comp_embedding {S : Type*} [Finite S] {q : ℕ}
    (φ₁ φ₂ : S ↪ Fin q) : ∃ σ : Equiv.Perm (Fin q), ∀ x : S, σ (φ₁ x) = φ₂ x := by
  classical
  cases nonempty_fintype S
  let eOn : Set.range φ₁ ≃ Set.range φ₂ :=
    (Equiv.ofInjective φ₁ φ₁.injective).symm.trans (Equiv.ofInjective φ₂ φ₂.injective)
  have hcardOff : Fintype.card ↑(Set.range φ₁)ᶜ = Fintype.card ↑(Set.range φ₂)ᶜ := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr eOn]
  let σ : Equiv.Perm (Fin q) :=
    (Equiv.Set.sumCompl (Set.range φ₁)).symm.trans
      ((Equiv.sumCongr eOn (Fintype.equivOfCardEq hcardOff)).trans
        (Equiv.Set.sumCompl (Set.range φ₂)))
  refine ⟨σ, fun x ↦ ?_⟩
  have hx : φ₁ x ∈ Set.range φ₁ := ⟨x, rfl⟩
  have hon : eOn ⟨φ₁ x, hx⟩ = ⟨φ₂ x, ⟨x, rfl⟩⟩ := by simp [eOn, Equiv.ofInjective_symm_apply]
  simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem hx, hon]

private theorem not_isLabeledPartialColoring_of_isClique_of_lt
    {L : ChromaticallyLabeledGraph V} (hclique : L.graph.IsClique L.colored)
    {q : ℕ} (hq : q < L.colored.ncard) (f : PartialColorAssignment V q) :
    ¬ IsLabeledPartialColoring L f := by
  rw [isLabeledPartialColoring_iff]
  rintro ⟨hcol, hLf⟩
  have hC := (isLabeledAssignment_iff.mp hLf).1
  have hinj : Injective (fun x : L.colored ↦ f.assign ⟨x.1, hC x.2⟩) := fun x y hxy ↦ by
    by_contra hne
    exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hcol
      (hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) (hC x.2) (hC y.2) hxy
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hle; omega

/-- **Large-clique vanishing for `EC` (polynomial form)** (lines 1703–1704). -/
theorem labeledExtendableColoringPoly_eq_zero_of_isClique_of_lt
    (L : ChromaticallyLabeledGraph V) (hclique : L.graph.IsClique L.colored)
    {q : ℕ} (hq : q < L.colored.ncard) :
    labeledExtendableColoringPoly L q = 0 := by
  rw [labeledExtendableColoringPoly_def, weightedPoly_def, finsum_congr fun f ↦
    Set.indicator_of_notMem (fun (h : IsLabeledExtendable L f) ↦
      let ⟨h1, h2⟩ := isLabeledExtendable_iff.mp h
      not_isLabeledPartialColoring_of_isClique_of_lt hclique hq f
        (isLabeledPartialColoring_iff.mpr ⟨h1.isPartialColoring, h2⟩)) _, finsum_zero]

/-- **Large-clique vanishing for `EC`** (lines 1703–1704). -/
theorem labeledExtendableColoringFun_eq_zero_of_isClique_of_lt
    (L : ChromaticallyLabeledGraph V) [Finite V] (hclique : L.graph.IsClique L.colored)
    (p : ℝ) {q : ℕ} (hq : q < L.colored.ncard) :
    labeledExtendableColoringFun L p q = 0 := by
  rw [← aeval_labeledExtendableColoringPoly,
    labeledExtendableColoringPoly_eq_zero_of_isClique_of_lt L hclique hq, map_zero]

/-- **Large-clique vanishing for `FC` (polynomial form)** (line 1746). -/
theorem labeledForcedColoringPoly_eq_zero_of_isClique_of_lt
    (L : ChromaticallyLabeledGraph V) (hclique : L.graph.IsClique L.colored)
    {q : ℕ} (hq : q < L.colored.ncard) :
    labeledForcedColoringPoly L q = 0 := by
  rw [labeledForcedColoringPoly_def, weightedPoly_def, finsum_congr fun f ↦
    Set.indicator_of_notMem (fun (h : LabeledForcesColoring L f) ↦
      let ⟨h1, h2⟩ := labeledForcesColoring_iff.mp h
      not_isLabeledPartialColoring_of_isClique_of_lt hclique hq f
        (isLabeledPartialColoring_iff.mpr ⟨h1.isPartialColoring, h2⟩)) _, finsum_zero]

/-- **Large-clique vanishing for `FC`** (line 1746). -/
theorem labeledForcedColoringFun_eq_zero_of_isClique_of_lt
    (L : ChromaticallyLabeledGraph V) [Finite V] (hclique : L.graph.IsClique L.colored)
    (p : ℝ) {q : ℕ} (hq : q < L.colored.ncard) :
    labeledForcedColoringFun L p q = 0 := by
  rw [← aeval_labeledForcedColoringPoly,
    labeledForcedColoringPoly_eq_zero_of_isClique_of_lt L hclique hq, map_zero]

/-- **Clique extendability characterization** (lines 1707–1708). -/
theorem isExtendable_iff_colorable_of_isClique_of_isTotallyLabeled
    {L : ChromaticallyLabeledGraph V} (htot : L.IsTotallyLabeled)
    (hclique : L.graph.IsClique L.colored) {q : ℕ} {f : PartialColorAssignment V q}
    (hf : IsLabeledPartialColoring L f) :
    IsExtendable L.graph f ↔ Nonempty (L.graph.Coloring (Fin q)) := by
  refine ⟨fun hext ↦ let ⟨col, _⟩ := (isExtendable_iff_exists_coloring L.graph f).mp hext; ⟨col⟩,
    fun ⟨col⟩ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := isLabeledPartialColoring_iff.mp hf
  have hdom : f.dom = L.colored := (isLabeledAssignment_of_isTotallyLabeled htot f).mp hf2
  let φ₁ : L.colored ↪ Fin q := ⟨fun x ↦ col x.1, fun x y hxy ↦ by
    by_contra hne; exact col.valid (hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) hxy⟩
  let φ₂ : L.colored ↪ Fin q := ⟨fun x ↦ f.assign ⟨x.1, hdom.symm ▸ x.2⟩, fun x y hxy ↦ by
    by_contra hne
    exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hf1
      (hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) (hdom.symm ▸ x.2) (hdom.symm ▸ y.2) hxy⟩
  have _ : Finite L.colored := Finite.of_injective φ₁ φ₁.injective
  obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding φ₁ φ₂
  refine (isExtendable_iff_exists_coloring L.graph f).mpr
    ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ σ (col v)) fun hadj ↦ σ.injective.ne (col.valid hadj),
      ⟨fun _ _ ↦ mem_univ _, fun ⟨v, hv⟩ ↦ by
        rw [PartialAssignment.assign_total]; exact hσ ⟨v, hdom ▸ hv⟩⟩⟩

/-- **Clique evaluation of `EC` (polynomial form)** (lines 1710–1724). -/
theorem labeledExtendableColoringPoly_of_isClique_of_isTotallyLabeled
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hclique : L.graph.IsClique L.colored) (q : ℕ)
    [Decidable (Nonempty (L.graph.Coloring (Fin q)))] :
    labeledExtendableColoringPoly L q =
      (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ L.uncolored.ncard *
        Polynomial.X ^ L.colored.ncard *
        Polynomial.C ((descPochhammer ℤ L.colored.ncard).eval (q : ℤ)) *
        (if Nonempty (L.graph.Coloring (Fin q)) then 1 else 0) := by
  have hU : Nat.card V - L.colored.ncard = L.uncolored.ncard := by
    rw [L.uncolored_eq_compl_of_isTotallyLabeled htot]
    have hsplit := ncard_sdiff_add_ncard_of_subset (subset_univ L.colored) (Set.toFinite _)
    rw [ncard_univ] at hsplit; omega
  by_cases hcol : Nonempty (L.graph.Coloring (Fin q))
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcol).elim), mul_one, labeledExtendableColoringPoly_def,
      weightedPoly_of_dom_eq_isPartialColoring L.graph L.colored q (IsLabeledExtendable L)
        (fun f ↦ ⟨fun (h : IsLabeledExtendable L f) ↦
            let ⟨h1, h2⟩ := isLabeledExtendable_iff.mp h
            ⟨(isLabeledAssignment_of_isTotallyLabeled htot f).mp h2, h1.isPartialColoring⟩,
          fun ⟨hdom, hp⟩ ↦ by
            have hLf := (isLabeledAssignment_of_isTotallyLabeled htot f).mpr hdom
            exact isLabeledExtendable_iff.mpr
              ⟨(isExtendable_iff_colorable_of_isClique_of_isTotallyLabeled htot hclique
                (isLabeledPartialColoring_iff.mpr ⟨hp, hLf⟩)).mpr hcol, hLf⟩⟩),
      hU, _root_.SimpleGraph.induce_eq_top.mpr hclique,
      _root_.SimpleGraph.chromaticPolynomial_top_natCard, Nat.card_coe_set_eq]
  · rw [ite_eq_right_iff.mpr (fun hh ↦ (hcol hh).elim), mul_zero,
      labeledExtendableColoringPoly_def, weightedPoly_def, finsum_congr fun f ↦
        Set.indicator_of_notMem (fun (h : IsLabeledExtendable L f) ↦
          let ⟨col, _⟩ :=
            (isExtendable_iff_exists_coloring L.graph f).mp (isLabeledExtendable_iff.mp h).1
          hcol ⟨col⟩) _, finsum_zero]

/-- **Clique evaluation of `EC`** (lines 1710–1724, with $(1 - q p)^{|U|}$ factor). -/
theorem labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hclique : L.graph.IsClique L.colored) (p : ℝ) (q : ℕ)
    [Decidable (Nonempty (L.graph.Coloring (Fin q)))] :
    labeledExtendableColoringFun L p q =
      (1 - (q : ℝ) * p) ^ L.uncolored.ncard * p ^ L.colored.ncard *
        (((descPochhammer ℤ L.colored.ncard).eval (q : ℤ) : ℤ) : ℝ) *
        (if Nonempty (L.graph.Coloring (Fin q)) then 1 else 0) := by
  rw [← aeval_labeledExtendableColoringPoly,
    labeledExtendableColoringPoly_of_isClique_of_isTotallyLabeled L htot hclique q,
    map_mul, map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
  split_ifs <;> simp

/-- When `L.uncolored = ∅`, recovers $p^{|D|} (q)_{|D|} \llbracket H \text{ is } q\text{-col.}
\rrbracket$ (line 1721). -/
theorem labeledExtendableColoringFun_of_isClique_of_uncolored_empty
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hu : L.uncolored = ∅) (hclique : L.graph.IsClique L.colored) (p : ℝ) (q : ℕ)
    [Decidable (Nonempty (L.graph.Coloring (Fin q)))] :
    labeledExtendableColoringFun L p q =
      p ^ L.colored.ncard * (((descPochhammer ℤ L.colored.ncard).eval (q : ℤ) : ℤ) : ℝ) *
        (if Nonempty (L.graph.Coloring (Fin q)) then 1 else 0) := by
  rw [labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled L htot hclique p q, hu,
    ncard_empty, pow_zero, one_mul]

/-- **Counterexample to the unscaled addition–identification formula** (line 1700). -/
theorem labeledExtendableColoringFun_add_identify_unscaled_ne :
    let L : ChromaticallyLabeledGraph (Fin 2) := ⟨⊥, Set.univ, ∅, disjoint_empty Set.univ⟩
    let hu : (0 : Fin 2) ∈ L.colored := mem_univ 0
    let hv : (1 : Fin 2) ∈ L.colored := mem_univ 1
    let hne : (0 : Fin 2) ≠ 1 := by decide
    labeledExtendableColoringFun L (1 / 4 : ℝ) 2 ≠
      labeledExtendableColoringFun (L.addEdge 0 1 hne) (1 / 4 : ℝ) 2 +
        labeledExtendableColoringFun (L.identifyColored 0 1 hu hv) (1 / 4 : ℝ) 2 := by
  intro L hu hv hne
  have hadd_tot : (L.addEdge 0 1 hne).IsTotallyLabeled := by
    simp [L, ChromaticallyLabeledGraph.isTotallyLabeled_iff]
  have hadd_clq : (L.addEdge 0 1 hne).graph.IsClique (L.addEdge 0 1 hne).colored := by
    intro x _ y _ hxy; fin_cases x <;> fin_cases y <;> simp_all [L]
  have hadd_col : Nonempty ((L.addEdge 0 1 hne).graph.Coloring (Fin 2)) :=
    ⟨_root_.SimpleGraph.Coloring.mk (fun x ↦ x) fun {x y} hadj ↦ by
      simp only [L, ChromaticallyLabeledGraph.graph_addEdge, _root_.SimpleGraph.sup_adj,
        _root_.SimpleGraph.bot_adj, _root_.SimpleGraph.fromEdgeSet_adj, false_or] at hadj
      exact hadj.2⟩
  have hadd_val : labeledExtendableColoringFun (L.addEdge 0 1 hne) (1 / 4 : ℝ) 2 = 1 / 8 := by
    classical
    rw [labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled _ hadd_tot hadd_clq _ 2,
      ite_eq_left_iff.mpr (fun hn ↦ (hn hadd_col).elim)]
    have hcC : (L.addEdge 0 1 hne).colored.ncard = 2 := by simp [L]
    have hcU : (L.addEdge 0 1 hne).uncolored.ncard = 0 := by simp [L]
    rw [hcC, hcU, descPochhammer_succ_right, descPochhammer_one]; norm_num
  have hid_tot : (L.identifyColored 0 1 hu hv).IsTotallyLabeled := by
    rw [ChromaticallyLabeledGraph.isTotallyLabeled_iff]
    ext a; rcases Quotient.exists_rep a with ⟨x, rfl⟩
    simp [L, _root_.SimpleGraph.contractProj_def]
  have hid_clq : (L.identifyColored 0 1 hu hv).graph.IsClique
      (L.identifyColored 0 1 hu hv).colored := by
    intro a _ b _ hab
    rcases Quotient.exists_rep a with ⟨x, rfl⟩; rcases Quotient.exists_rep b with ⟨y, rfl⟩
    fin_cases x <;> fin_cases y
    · exact (hab rfl).elim
    · exact (hab (_root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl))).elim
    · exact (hab (_root_.SimpleGraph.contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))).elim
    · exact (hab rfl).elim
  have hid_col : Nonempty ((L.identifyColored 0 1 hu hv).graph.Coloring (Fin 2)) :=
    ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {a b} hadj ↦ by
      obtain ⟨_, x, y, hxy, _, _⟩ := _root_.SimpleGraph.contractEdge_adj_iff.mp hadj
      exact False.elim hxy⟩
  have hid_val : labeledExtendableColoringFun (L.identifyColored 0 1 hu hv) (1 / 4 : ℝ) 2 =
      1 / 2 := by
    classical
    have hcC : (L.identifyColored 0 1 hu hv).colored.ncard = 1 := by
      have hcard :
          Nat.card (Quotient (_root_.SimpleGraph.edgeSetoid s((0 : Fin 2), 1))) = 1 := by
        have h :=
          ((_root_.SimpleGraph.top_adj (0 : Fin 2) 1).mpr hne).natCard_quotient_edgeSetoid_add_one
        rw [Nat.card_fin] at h; omega
      have hcov : (L.identifyColored 0 1 hu hv).colored = Set.univ := by
        ext a; rcases Quotient.exists_rep a with ⟨x, rfl⟩
        simp [L, _root_.SimpleGraph.contractProj_def]
      rw [hcov, ncard_univ, hcard]
    have hcU : (L.identifyColored 0 1 hu hv).uncolored.ncard = 0 := by simp [L]
    rw [labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled _ hid_tot hid_clq _ 2,
      ite_eq_left_iff.mpr (fun hn ↦ (hn hid_col).elim), hcC, hcU, descPochhammer_one]; norm_num
  have hL_val : labeledExtendableColoringFun L (1 / 4 : ℝ) 2 = 1 / 4 := by
    rw [labeledExtendableColoringFun_eq_addEdge_add_mul_identifyColored L hu hv hne
        (fun h ↦ False.elim h), hadd_val, hid_val]; norm_num
  rw [hL_val, hadd_val, hid_val]; norm_num

/-- **Counterexample to omitting $(1 - q p)^{|U|}$ in line 1721**. -/
theorem labeledExtendableColoringFun_clique_uncolored_ne :
    let L : ChromaticallyLabeledGraph (Fin 1) := ⟨⊥, ∅, Set.univ, empty_disjoint Set.univ⟩
    let _ : Decidable (Nonempty (L.graph.Coloring (Fin 1))) :=
      isTrue ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h⟩
    labeledExtendableColoringFun L (1 / 2 : ℝ) 1 ≠
      (1 / 2 : ℝ) ^ L.colored.ncard *
        (((descPochhammer ℤ L.colored.ncard).eval (1 : ℤ) : ℤ) : ℝ) *
        (if Nonempty (L.graph.Coloring (Fin 1)) then 1 else 0) := by
  intro L hdec
  have htot : L.IsTotallyLabeled := by simp [L]
  have hclq : L.graph.IsClique L.colored := by simp [L]
  have hcol : Nonempty (L.graph.Coloring (Fin 1)) :=
    ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h⟩
  rw [@labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled _ L _ htot hclq (1 / 2 : ℝ) 1
      hdec, ite_eq_left_iff.mpr (fun hn ↦ (hn hcol).elim)]
  have hcC : L.colored.ncard = 0 := by simp [L]
  have hcU : L.uncolored.ncard = 1 := by simp [L]
  rw [hcC, hcU, descPochhammer_zero]; norm_num

/-- Transport the colours of a partial $\Lambda$-assignment along `σ : Λ → Λ'`. -/
def PartialAssignment.mapColors (σ : Λ → Λ') (f : PartialAssignment V Λ) :
    PartialAssignment V Λ' where dom := f.dom; assign v := σ (f.assign v)

/-- Unfolding characterization of `PartialAssignment.mapColors`. -/
theorem PartialAssignment.mapColors_def (σ : Λ → Λ') (f : PartialAssignment V Λ) :
    f.mapColors σ = ⟨f.dom, fun v ↦ σ (f.assign v)⟩ := by rfl

/-- `PartialAssignment.mapColors` preserves `dom`. -/
@[simp] theorem PartialAssignment.dom_mapColors (σ : Λ → Λ') (f : PartialAssignment V Λ) :
    (f.mapColors σ).dom = f.dom := by rfl

/-- Evaluation of `(f.mapColors σ).assign`. -/
@[simp] theorem PartialAssignment.assign_mapColors (σ : Λ → Λ') (f : PartialAssignment V Λ)
    (v : (f.mapColors σ).dom) :
    (f.mapColors σ).assign v = σ (f.assign ⟨v.1, (dom_mapColors σ f) ▸ v.2⟩) := by rfl

/-- `PartialAssignment.mapColors id f = f`. -/
@[simp] theorem PartialAssignment.mapColors_id (f : PartialAssignment V Λ) :
    f.mapColors id = f := by rfl

/-- Composition law for `PartialAssignment.mapColors`. -/
theorem PartialAssignment.mapColors_comp {Λ'' : Type*} (τ : Λ' → Λ'') (σ : Λ → Λ')
    (f : PartialAssignment V Λ) :
    (f.mapColors σ).mapColors τ = f.mapColors (τ ∘ σ) := by rfl

/-- Applying an equivalence `σ : Λ ≃ Λ'` and its inverse recovers `f`. -/
@[simp] theorem PartialAssignment.mapColors_symm_mapColors (σ : Λ ≃ Λ')
    (f : PartialAssignment V Λ) :
    (f.mapColors σ).mapColors σ.symm = f :=
  PartialAssignment.ext_assign (by rw [dom_mapColors, dom_mapColors]) fun v hv ↦ by
    rw [assign_mapColors, assign_mapColors]; exact σ.symm_apply_apply _

/-- `PartialAssignment.mapColors` is monotone with respect to extension `≤`. -/
theorem PartialAssignment.mapColors_le_mapColors (σ : Λ → Λ') {f g : PartialAssignment V Λ}
    (hfg : f ≤ g) : f.mapColors σ ≤ g.mapColors σ :=
  ⟨by simpa [dom_mapColors] using hfg.1, fun v ↦ by
    rw [assign_mapColors, assign_mapColors]; exact congr_arg σ (hfg.2 _)⟩

/-- Neighbour colour sets transform by `Finset.map σ.toEmbedding` under palette permutations. -/
theorem neighborColors_mapColors (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) (v : V) :
    neighborColors G (f.mapColors σ) v = (neighborColors G f v).map σ.toEmbedding := by
  ext c; simp only [mem_neighborColors_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨w, hadj, hw, hcw⟩ ↦ ⟨f.assign ⟨w, hw⟩, ⟨w, hadj, hw, rfl⟩, ?_⟩,
    fun ⟨_, ⟨w, hadj, hw, rfl⟩, hc⟩ ↦
      ⟨w, hadj, hw, hc ▸ PartialAssignment.assign_mapColors σ f _⟩⟩
  rw [← hcw, PartialAssignment.assign_mapColors]

/-- Immediate $q$-forcing is invariant under palette permutations. -/
theorem isImmediatelyForced_mapColors_iff (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) (v : V) :
    IsImmediatelyForced G (f.mapColors σ) v ↔ IsImmediatelyForced G f v := by
  rw [isImmediatelyForced_def, isImmediatelyForced_def, PartialAssignment.dom_mapColors,
    neighborColors_mapColors, Finset.card_map]

/-- Single-step forcing commutes with palette permutations. -/
theorem forceStep_mapColors_of_isImmediatelyForced (σ : Equiv.Perm (Fin q))
    (G : _root_.SimpleGraph V) {f : PartialColorAssignment V q} {v : V}
    (hfv : IsImmediatelyForced G f v) :
    (forceStep G f v).mapColors σ = forceStep G (f.mapColors σ) v := by
  have hfv' : IsImmediatelyForced G (f.mapColors σ) v :=
    (isImmediatelyForced_mapColors_iff σ G f v).mpr hfv
  refine PartialAssignment.ext_assign ?_ fun x hx ↦ ?_
  · rw [PartialAssignment.dom_mapColors, dom_forceStep_of_forced hfv,
      dom_forceStep_of_forced hfv', PartialAssignment.dom_mapColors]
  · have hx1 : x ∈ (forceStep G f v).dom := hx
    have hx2 : x ∈ (forceStep G (f.mapColors σ) v).dom := by
      rw [dom_forceStep_of_forced hfv']; simpa [dom_forceStep_of_forced hfv] using hx1
    by_cases hxf : x ∈ f.dom
    · rw [PartialAssignment.assign_mapColors]
      exact (congr_arg σ ((le_forceStep G f v).2 ⟨x, hxf⟩)).trans
        ((le_forceStep G (f.mapColors σ) v).2 ⟨x, hxf⟩).symm
    · have hxv : x = v := by
        rw [PartialAssignment.dom_mapColors, dom_forceStep_of_forced hfv] at hx
        exact (mem_insert_iff.mp hx).resolve_right hxf
      subst hxv
      have hs : σ ((forceStep G f x).assign
          ⟨x, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩) ∉
          neighborColors G (f.mapColors σ) x := by
        rw [neighborColors_mapColors, Finset.mem_map, not_exists]
        intro c ⟨hc, hce⟩
        exact forceStep_assign_self_notMem_neighborColors hfv ((σ.injective hce) ▸ hc)
      rw [PartialAssignment.assign_mapColors]
      exact (forceStep_assign_self_eq_of_notMem hfv' hs).symm

/-- Forcing derivations are invariant under palette permutations. -/
theorem forcesTo_mapColors_iff (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f g : PartialColorAssignment V q) :
    ForcesTo G (f.mapColors σ) (g.mapColors σ) ↔ ForcesTo G f g := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin q)) (a b : PartialColorAssignment V q),
      ForcesTo G a b → ForcesTo G (a.mapColors τ) (b.mapColors τ) := fun τ a b h ↦ by
    induction h with
    | refl => exact ForcesTo.refl _
    | @step m z _ hmz ih =>
      rw [forceStep_mapColors_of_isImmediatelyForced τ G hmz]
      exact ForcesTo.step ih ((isImmediatelyForced_mapColors_iff τ G m z).mpr hmz)
  refine ⟨fun h ↦ ?_, fun h ↦ hfwd σ f g h⟩
  simpa using hfwd σ.symm (f.mapColors σ) (g.mapColors σ) h

/-- Partial proper colouring is invariant under palette permutations. -/
theorem isPartialColoring_mapColors_iff (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    SimpleGraph.IsPartialColoring G (f.mapColors σ) ↔ SimpleGraph.IsPartialColoring G f := by
  rw [SimpleGraph.isPartialColoring_iff_adj_ne, SimpleGraph.isPartialColoring_iff_adj_ne]
  refine ⟨fun h u v hadj hu hv heq ↦ h hadj hu hv (by
      rw [PartialAssignment.assign_mapColors, PartialAssignment.assign_mapColors]
      exact congr_arg σ heq),
    fun h u v hadj hu hv heq ↦ h hadj hu hv (σ.injective (by
      rw [PartialAssignment.assign_mapColors, PartialAssignment.assign_mapColors] at heq
      exact heq))⟩

/-- $q$-extendability is invariant under palette permutations. -/
theorem isExtendable_mapColors_iff (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    IsExtendable G (f.mapColors σ) ↔ IsExtendable G f := by
  refine ⟨fun ⟨g, hfg, hgtot, hgcol⟩ ↦ ?_, fun ⟨g, hfg, hgtot, hgcol⟩ ↦ ?_⟩
  · refine ⟨g.mapColors σ.symm, ?_, hgtot, (isPartialColoring_mapColors_iff σ.symm G g).mpr hgcol⟩
    simpa using PartialAssignment.mapColors_le_mapColors σ.symm hfg
  · exact ⟨g.mapColors σ, PartialAssignment.mapColors_le_mapColors σ hfg, hgtot,
      (isPartialColoring_mapColors_iff σ G g).mpr hgcol⟩

/-- **Palette-permutation invariance of `ForcesColoring`** (lines 1740–1750). -/
theorem forcesColoring_mapColors_iff (σ : Equiv.Perm (Fin q)) (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    ForcesColoring G (f.mapColors σ) ↔ ForcesColoring G f := by
  refine ⟨fun ⟨g, hfg, hgtot, hgcol⟩ ↦ ?_, fun ⟨g, hfg, hgtot, hgcol⟩ ↦ ?_⟩
  · refine ⟨g.mapColors σ.symm, ?_, hgtot, (isPartialColoring_mapColors_iff σ.symm G g).mpr hgcol⟩
    have h' : ForcesTo G ((f.mapColors σ).mapColors σ.symm) (g.mapColors σ.symm) :=
      (forcesTo_mapColors_iff σ.symm G (f.mapColors σ) g).mpr hfg
    simpa using h'
  · exact ⟨g.mapColors σ, (forcesTo_mapColors_iff σ G f g).mpr hfg, hgtot,
      (isPartialColoring_mapColors_iff σ G g).mpr hgcol⟩

/-- **Clique-domain invariance of `ForcesColoring`** (lines 1746–1750). -/
theorem forcesColoring_iff_of_isClique_of_eq_dom {G : _root_.SimpleGraph V} {D : Set V}
    (hclique : G.IsClique D) {q : ℕ} {f₁ f₂ : PartialColorAssignment V q}
    (hf₁ : SimpleGraph.IsPartialColoring G f₁) (hf₂ : SimpleGraph.IsPartialColoring G f₂)
    (hd₁ : f₁.dom = D) (hd₂ : f₂.dom = D) :
    ForcesColoring G f₁ ↔ ForcesColoring G f₂ := by
  let φ₁ : D ↪ Fin q := ⟨fun x ↦ f₁.assign ⟨x.1, hd₁.symm ▸ x.2⟩, fun x y hxy ↦ by
    by_contra hne
    exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hf₁
      (hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) (hd₁.symm ▸ x.2) (hd₁.symm ▸ y.2) hxy⟩
  let φ₂ : D ↪ Fin q := ⟨fun x ↦ f₂.assign ⟨x.1, hd₂.symm ▸ x.2⟩, fun x y hxy ↦ by
    by_contra hne
    exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hf₂
      (hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) (hd₂.symm ▸ x.2) (hd₂.symm ▸ y.2) hxy⟩
  have _ : Finite D := Finite.of_injective φ₁ φ₁.injective
  obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding φ₁ φ₂
  have hmap : f₁.mapColors σ = f₂ :=
    PartialAssignment.ext_assign (hd₁.trans hd₂.symm) fun v hv ↦ by
      rw [PartialAssignment.assign_mapColors]; exact hσ ⟨v, hd₁ ▸ hv⟩
  rw [← hmap, forcesColoring_mapColors_iff]

/-- **Clique evaluation of `FC` (polynomial form)** (lines 1744–1750). -/
theorem labeledForcedColoringPoly_of_isClique_of_isTotallyLabeled
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hclique : L.graph.IsClique L.colored) (q : ℕ)
    [Decidable (∃ f : PartialColorAssignment V q,
      f.dom = L.colored ∧ ForcesColoring L.graph f)] :
    labeledForcedColoringPoly L q =
      (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ L.uncolored.ncard *
        Polynomial.X ^ L.colored.ncard *
        Polynomial.C ((descPochhammer ℤ L.colored.ncard).eval (q : ℤ)) *
        (if ∃ f : PartialColorAssignment V q, f.dom = L.colored ∧ ForcesColoring L.graph f
          then 1 else 0) := by
  have hU : Nat.card V - L.colored.ncard = L.uncolored.ncard := by
    rw [L.uncolored_eq_compl_of_isTotallyLabeled htot]
    have hsplit := ncard_sdiff_add_ncard_of_subset (subset_univ L.colored) (Set.toFinite _)
    rw [ncard_univ] at hsplit; omega
  by_cases hex : ∃ f : PartialColorAssignment V q, f.dom = L.colored ∧ ForcesColoring L.graph f
  · obtain ⟨f₀, hd₀, hf₀⟩ := hex
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨f₀, hd₀, hf₀⟩).elim), mul_one,
      labeledForcedColoringPoly_def,
      weightedPoly_of_dom_eq_isPartialColoring L.graph L.colored q (LabeledForcesColoring L)
        (fun f ↦ ⟨fun (h : LabeledForcesColoring L f) ↦
            let ⟨h1, h2⟩ := labeledForcesColoring_iff.mp h
            ⟨(isLabeledAssignment_of_isTotallyLabeled htot f).mp h2, h1.isPartialColoring⟩,
          fun ⟨hdom, hp⟩ ↦ labeledForcesColoring_iff.mpr
            ⟨(forcesColoring_iff_of_isClique_of_eq_dom hclique hp hf₀.isPartialColoring
              hdom hd₀).mpr hf₀, (isLabeledAssignment_of_isTotallyLabeled htot f).mpr hdom⟩⟩),
      hU, _root_.SimpleGraph.induce_eq_top.mpr hclique,
      _root_.SimpleGraph.chromaticPolynomial_top_natCard, Nat.card_coe_set_eq]
  · rw [ite_eq_right_iff.mpr (fun hh ↦ (hex hh).elim), mul_zero,
      labeledForcedColoringPoly_def, weightedPoly_def, finsum_congr fun f ↦
        Set.indicator_of_notMem (fun (h : LabeledForcesColoring L f) ↦
          let ⟨h1, h2⟩ := labeledForcesColoring_iff.mp h
          hex ⟨f, (isLabeledAssignment_of_isTotallyLabeled htot f).mp h2, h1⟩) _, finsum_zero]

/-- **Clique evaluation of `FC`** (lines 1744–1750). -/
theorem labeledForcedColoringFun_of_isClique_of_isTotallyLabeled
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hclique : L.graph.IsClique L.colored) (p : ℝ) (q : ℕ)
    [Decidable (∃ f : PartialColorAssignment V q,
      f.dom = L.colored ∧ ForcesColoring L.graph f)] :
    labeledForcedColoringFun L p q =
      (1 - (q : ℝ) * p) ^ L.uncolored.ncard * p ^ L.colored.ncard *
        (((descPochhammer ℤ L.colored.ncard).eval (q : ℤ) : ℤ) : ℝ) *
        (if ∃ f : PartialColorAssignment V q, f.dom = L.colored ∧ ForcesColoring L.graph f
          then 1 else 0) := by
  rw [← aeval_labeledForcedColoringPoly,
    labeledForcedColoringPoly_of_isClique_of_isTotallyLabeled L htot hclique q,
    map_mul, map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
  split_ifs <;> simp

/-- When `L.uncolored = ∅`, the $(1 - q p)^{|U|}$ factor equals `1`. -/
theorem labeledForcedColoringFun_of_isClique_of_uncolored_empty
    (L : ChromaticallyLabeledGraph V) [Finite V] (htot : L.IsTotallyLabeled)
    (hu : L.uncolored = ∅) (hclique : L.graph.IsClique L.colored) (p : ℝ) (q : ℕ)
    [Decidable (∃ f : PartialColorAssignment V q,
      f.dom = L.colored ∧ ForcesColoring L.graph f)] :
    labeledForcedColoringFun L p q =
      p ^ L.colored.ncard * (((descPochhammer ℤ L.colored.ncard).eval (q : ℤ) : ℤ) : ℝ) *
        (if ∃ f : PartialColorAssignment V q, f.dom = L.colored ∧ ForcesColoring L.graph f
          then 1 else 0) := by
  rw [labeledForcedColoringFun_of_isClique_of_isTotallyLabeled L htot hclique p q, hu,
    ncard_empty, pow_zero, one_mul]

end CliqueBaseCases

end LevelsOfRecursion

end Papers.arxiv_2406_15746
