module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2407_16766.Defs
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Groupoid Diagrams, Configurations, and Lemma 2.3

Formalizes Definitions 2.1, 2.2, and 2.4 and Lemma 2.3 of Section 2 of
`anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23): groupoid diagrams
on linearly ordered vertex sets, diagram equivalence, `Fin` normalization, enumeration of
perfect-matching diagrams via `TauCeti.PerfectMatching`, $k$-configurations, disjoint sums, and
Lemma 2.3 characterizing disjoint configurations via perfect matchings.

## Main declarations

- `Papers.arxiv_2407_16766.GroupoidDiagram`, `Papers.arxiv_2407_16766.GroupoidDiagram.Equiv`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.toFinDiagram`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.nonempty_equiv_iff_eq_fin`: labelled diagrams without
  isolated vertices, diagram equivalence, and `Fin` normalization.
- `Papers.arxiv_2407_16766.pmDiagramEquiv`,
  `Papers.arxiv_2407_16766.card_perfectMatchingDiagram`:
  bijection with `TauCeti.PerfectMatching (Fin (2 * k)) × (Fin k → Fin 7)` and count
  $7^k (2k - 1)!!$.
- `Papers.arxiv_2407_16766.Config`, `Papers.arxiv_2407_16766.Config.Realizes`,
  `Papers.arxiv_2407_16766.Config.disjointSum`, `Papers.arxiv_2407_16766.Config.diagram`,
  `Papers.arxiv_2407_16766.Config.diagram_k_eq`,
  `Papers.arxiv_2407_16766.Config.diagram_isPerfectMatching_iff_isDisjoint`,
  `Papers.arxiv_2407_16766.configSetoid`, `Papers.arxiv_2407_16766.disjointConfigSetoid`,
  `Papers.arxiv_2407_16766.nonDisjointConfigSetoid`: realizable $k$-configurations, Lemma 2.3, and
  diagram equivalence relations.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 2, Definition 2.1 (lines 171--176): `Papers.arxiv_2407_16766.Config`,
  `Config.IsDisjoint`, `Config.disjointSum`.
- Section 2, Definition 2.2 (lines 197--208): `Papers.arxiv_2407_16766.GroupoidDiagram`,
  `GroupoidDiagram.IsPerfectMatching`, `GroupoidDiagram.Equiv`, `card_perfectMatchingDiagram`.
- Section 2, Lemma 2.3 (lines 209--212): `Config.diagram`, `Config.diagram_k_eq`,
  `Config.diagram_isPerfectMatching_iff_isDisjoint`.
- Section 2, Definition 2.4 (lines 214--215): `configSetoid`, `disjointConfigSetoid`.

## Formalization Notes

None for the definitions and Lemma 2.3 formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Finset Function
open scoped Nat

/-! ### Helper lemmas on pairs and finite linear orders -/

private lemma pair_mem_eq_pair_eq {A : Type*} [DecidableEq A] {a b c d : A}
    (hab : a ≠ b) (heq : ({a, b} : Finset A) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset A) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset A) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact False.elim (hab (h1.trans h2.symm))
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact False.elim (hab (h1.trans h2.symm))

private lemma strictMono_id_le_fin {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (i : Fin m) :
    i ≤ f i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with | ind n ih =>
  change n ≤ (f ⟨n, hn⟩).val; by_contra hlt
  have hfn : (f ⟨n, hn⟩).val < n := Nat.lt_of_not_le hlt
  exact Nat.lt_irrefl _ (lt_of_le_of_lt (ih _ hfn (hfn.trans hn))
    (hf (show (⟨(f ⟨n, hn⟩).val, hfn.trans hn⟩ : Fin m) < ⟨n, hn⟩ from hfn)))

private lemma orderIso_fin_eq_refl {m : ℕ} (e : Fin m ≃o Fin m) : e = OrderIso.refl (Fin m) := by
  ext i
  refine le_antisymm ?_ (strictMono_id_le_fin e.strictMono i)
  have h := strictMono_id_le_fin e.symm.strictMono (e i)
  rwa [e.symm_apply_apply] at h

/-! ### Groupoid diagrams and equivalences -/

/-- A groupoid diagram on a linearly ordered vertex set `V` consists of a simple graph without
isolated vertices together with an edge labelling into the seven proper types $T_1, \dots, T_7$. -/
structure GroupoidDiagram (V : Type*) [LinearOrder V] where
  /-- Underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Every vertex is incident to at least one edge. -/
  no_isolated : ∀ v : V, ∃ w : V, graph.Adj v w
  /-- Edge labelling by proper types $T_1, \dots, T_7$. -/
  label : graph.edgeSet → Fin 7

namespace GroupoidDiagram

/-- Extensionality for groupoid diagrams: agreeing underlying graphs and labels on corresponding
edges yield equal diagrams. -/
@[ext]
theorem ext {V : Type*} [LinearOrder V] {G₁ G₂ : GroupoidDiagram V}
    (hgraph : G₁.graph = G₂.graph)
    (hlabel : ∀ (e : Sym2 V) (h₁ : e ∈ G₁.graph.edgeSet) (h₂ : e ∈ G₂.graph.edgeSet),
      G₁.label ⟨e, h₁⟩ = G₂.label ⟨e, h₂⟩) : G₁ = G₂ := by
  rcases G₁ with ⟨g₁, _, _⟩; rcases G₂ with ⟨g₂, _, _⟩
  dsimp only at hgraph hlabel; subst hgraph; congr; funext ⟨e, he⟩; exact hlabel e he he

/-- Classical decidable equality on `GroupoidDiagram V`. -/
noncomputable instance instDecidableEq {V : Type*} [LinearOrder V] :
    DecidableEq (GroupoidDiagram V) := by
  classical
  exact inferInstance

/-- Finiteness of `GroupoidDiagram V` for finite vertex types `V`. -/
noncomputable instance instFintype {V : Type*} [LinearOrder V] [Fintype V] :
    Fintype (GroupoidDiagram V) := by
  classical
  exact Fintype.ofEquiv (Σ g : {g : SimpleGraph V // ∀ v : V, ∃ w : V, g.Adj v w},
      (g.1.edgeSet → Fin 7))
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun G ↦ ⟨⟨G.graph, G.no_isolated⟩, G.label⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- Number of vertices $v(G)$ of a groupoid diagram. -/
noncomputable def v {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : ℕ :=
  let _ := G; Nat.card V

/-- Number of edges $k(G)$ of a groupoid diagram. -/
noncomputable def k {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : ℕ :=
  Nat.card G.graph.edgeSet

/-- Number of connected components $c(G)$ of a groupoid diagram. -/
noncomputable def c {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : ℕ :=
  Nat.card G.graph.ConnectedComponent

/-- A groupoid diagram is a perfect matching when every vertex has a unique neighbor. -/
def IsPerfectMatching {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : Prop :=
  ∀ x : V, ∃! y : V, G.graph.Adj x y

/-- Classical decidability of `GroupoidDiagram.IsPerfectMatching`. -/
noncomputable instance instDecidablePredIsPerfectMatching {V : Type*} [LinearOrder V] :
    DecidablePred (IsPerfectMatching (V := V)) := by
  classical
  exact inferInstance

/-- Unfolding identity for `GroupoidDiagram.v`. -/
theorem v_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : G.v = Nat.card V := rfl

/-- Unfolding identity for `GroupoidDiagram.k`. -/
theorem k_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    G.k = Nat.card G.graph.edgeSet := rfl

/-- Unfolding identity for `GroupoidDiagram.c`. -/
theorem c_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    G.c = Nat.card G.graph.ConnectedComponent := rfl

/-- Unfolding identity for `GroupoidDiagram.IsPerfectMatching`. -/
theorem isPerfectMatching_iff {V : Type*} [LinearOrder V] {G : GroupoidDiagram V} :
    G.IsPerfectMatching ↔ ∀ x : V, ∃! y : V, G.graph.Adj x y := Iff.rfl

/-- On a finite vertex type, `G.v` equals `Fintype.card V`. -/
theorem v_eq_card {V : Type*} [LinearOrder V] [Fintype V] (G : GroupoidDiagram V) :
    G.v = Fintype.card V := Nat.card_eq_fintype_card

/-- On a finite edge set, `G.k` equals `Fintype.card G.graph.edgeSet`. -/
theorem k_eq_card_edgeSet {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    [Fintype G.graph.edgeSet] : G.k = Fintype.card G.graph.edgeSet := Nat.card_eq_fintype_card

/-- On a finite vertex type with decidable adjacency, `G.k` equals `G.graph.edgeFinset.card`. -/
theorem k_eq_edgeFinset_card {V : Type*} [LinearOrder V] [Fintype V]
    (G : GroupoidDiagram V) [DecidableRel G.graph.Adj] : G.k = G.graph.edgeFinset.card := by
  rw [k_eq_card_edgeSet, SimpleGraph.card_edgeSet]

/-- On a finite connected-component type, `G.c` equals `Fintype.card G.graph.ConnectedComponent`. -/
theorem c_eq_card {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    [Fintype G.graph.ConnectedComponent] :
    G.c = Fintype.card G.graph.ConnectedComponent := Nat.card_eq_fintype_card

/-- Because a groupoid diagram has no isolated vertices, $v(G) \le 2 k(G)$. -/
theorem v_le_two_mul_k {V : Type*} [LinearOrder V] [Finite V] (G : GroupoidDiagram V) :
    G.v ≤ 2 * G.k := by
  classical
  have := Fintype.ofFinite V; rw [v_eq_card, k_eq_edgeFinset_card]
  have hdeg : ∀ x : V, 1 ≤ G.graph.degree x := fun x ↦
    SimpleGraph.degree_pos_iff_nonempty.mpr (G.no_isolated x)
  calc Fintype.card V = ∑ _x : V, 1 := by simp
    _ ≤ ∑ x : V, G.graph.degree x := Finset.sum_le_sum fun x _ ↦ hdeg x
    _ = 2 * G.graph.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G.graph

/-- Any finite groupoid diagram has at most $\binom{v(G)}{2}$ edges. -/
theorem k_le_v_choose_two {V : Type*} [LinearOrder V] [Finite V] (G : GroupoidDiagram V) :
    G.k ≤ G.v.choose 2 := by
  classical
  have := Fintype.ofFinite V; rw [k_eq_edgeFinset_card, v_eq_card]
  exact G.graph.card_edgeFinset_le_card_choose_two

/-- Equivalence of groupoid diagrams: an order isomorphism of vertices that preserves graph
adjacency and edge labels. -/
@[ext]
structure Equiv {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : GroupoidDiagram V₁) (G₂ : GroupoidDiagram V₂) where
  /-- Order isomorphism between the vertex sets. -/
  toOrderIso : V₁ ≃o V₂
  /-- The order isomorphism preserves graph adjacency in both directions. -/
  map_adj_iff : ∀ u v : V₁, G₂.graph.Adj (toOrderIso u) (toOrderIso v) ↔ G₁.graph.Adj u v
  /-- The induced edge bijection preserves edge labels. -/
  map_label : ∀ (e : Sym2 V₁) (he : e ∈ G₁.graph.edgeSet),
    G₂.label ⟨e.map toOrderIso,
      Sym2.ind (fun u v huv ↦ (map_adj_iff u v).mpr (G₁.graph.mem_edgeSet.mp huv)) e he⟩ =
      G₁.label ⟨e, he⟩

/-- Underlying simple-graph isomorphism induced by an equivalence of groupoid diagrams. -/
def Equiv.graphIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) :
    G₁.graph ≃g G₂.graph where
  toEquiv := eqv.toOrderIso.toEquiv
  map_rel_iff' := eqv.map_adj_iff _ _

/-- Identity equivalence of a groupoid diagram. -/
def Equiv.refl {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : G.Equiv G where
  toOrderIso := OrderIso.refl V
  map_adj_iff _ _ := Iff.rfl
  map_label _ _ := congrArg G.label (Subtype.ext (by simp [Sym2.map_id]))

/-- Inverse of a groupoid-diagram equivalence. -/
def Equiv.symm {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) : G₂.Equiv G₁ where
  toOrderIso := eqv.toOrderIso.symm
  map_adj_iff u v := by
    have h := (eqv.map_adj_iff (eqv.toOrderIso.symm u) (eqv.toOrderIso.symm v)).symm
    simpa [eqv.toOrderIso.apply_symm_apply] using h
  map_label e he := by
    have he₁ : e.map eqv.toOrderIso.symm ∈ G₁.graph.edgeSet :=
      Sym2.ind (fun u v huv ↦ by
        rw [← eqv.toOrderIso.apply_symm_apply u, ← eqv.toOrderIso.apply_symm_apply v] at huv
        exact (eqv.map_adj_iff _ _).mp (G₂.graph.mem_edgeSet.mp huv)) e he
    have hmap : (e.map eqv.toOrderIso.symm).map eqv.toOrderIso = e := by
      rw [Sym2.map_map]; induction e with | _ a b => simp
    exact (eqv.map_label (e.map eqv.toOrderIso.symm) he₁).symm.trans
      (congrArg G₂.label (Subtype.ext hmap))

/-- Composition of groupoid-diagram equivalences. -/
def Equiv.trans {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} {G₃ : GroupoidDiagram V₃}
    (eqv : G₁.Equiv G₂) (psi : G₂.Equiv G₃) : G₁.Equiv G₃ where
  toOrderIso := eqv.toOrderIso.trans psi.toOrderIso
  map_adj_iff u v := (psi.map_adj_iff _ _).trans (eqv.map_adj_iff u v)
  map_label e he := by
    have he₂ : e.map eqv.toOrderIso ∈ G₂.graph.edgeSet :=
      Sym2.ind (fun u v huv ↦ (eqv.map_adj_iff u v).mpr (G₁.graph.mem_edgeSet.mp huv)) e he
    have hcomp : e.map (eqv.toOrderIso.trans psi.toOrderIso) =
        (e.map eqv.toOrderIso).map psi.toOrderIso := by rw [Sym2.map_map]; rfl
    have he₃ : (e.map eqv.toOrderIso).map psi.toOrderIso ∈ G₃.graph.edgeSet :=
      Sym2.ind (fun u v huv ↦ (psi.map_adj_iff u v).mpr (G₂.graph.mem_edgeSet.mp huv))
        (e.map eqv.toOrderIso) he₂
    calc G₃.label ⟨e.map (eqv.toOrderIso.trans psi.toOrderIso), _⟩
        = G₃.label ⟨(e.map eqv.toOrderIso).map psi.toOrderIso, he₃⟩ :=
          congrArg G₃.label (Subtype.ext hcomp)
      _ = G₂.label ⟨e.map eqv.toOrderIso, he₂⟩ := psi.map_label _ he₂
      _ = G₁.label ⟨e, he⟩ := eqv.map_label e he

/-- Equivalent groupoid diagrams have the same number of vertices. -/
theorem Equiv.v_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) : G₁.v = G₂.v :=
  Nat.card_congr eqv.toOrderIso.toEquiv

/-- Equivalent groupoid diagrams have the same number of edges. -/
theorem Equiv.k_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) : G₁.k = G₂.k :=
  Nat.card_congr eqv.graphIso.mapEdgeSet

/-- Equivalent groupoid diagrams have the same number of connected components. -/
theorem Equiv.c_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) : G₁.c = G₂.c :=
  Nat.card_congr eqv.graphIso.connectedComponentEquiv

/-- Being a perfect matching is invariant under diagram equivalence. -/
theorem Equiv.isPerfectMatching_iff {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂) :
    G₁.IsPerfectMatching ↔ G₂.IsPerfectMatching := by
  constructor
  · intro h y; obtain ⟨w, hw, hu⟩ := h (eqv.toOrderIso.symm y)
    refine ⟨eqv.toOrderIso w, ?_, fun w' hw' ↦ ?_⟩
    · simpa using (eqv.map_adj_iff (eqv.toOrderIso.symm y) w).mpr hw
    · exact eqv.toOrderIso.symm_apply_eq.mp (hu (eqv.toOrderIso.symm w')
        ((eqv.map_adj_iff _ _).mp (by simpa using hw')))
  · intro h x; obtain ⟨w, hw, hu⟩ := h (eqv.toOrderIso x)
    exact ⟨eqv.toOrderIso.symm w,
      (eqv.map_adj_iff x (eqv.toOrderIso.symm w)).mp (by simpa using hw),
      fun w' hw' ↦ eqv.toOrderIso.eq_symm_apply.mpr (hu _ ((eqv.map_adj_iff x w').mpr hw'))⟩

/-- Transport a groupoid diagram along an order isomorphism of vertex sets. -/
def transport {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (G : GroupoidDiagram V₁) (e : V₁ ≃o V₂) : GroupoidDiagram V₂ where
  graph := G.graph.comap e.symm
  no_isolated v := by obtain ⟨w, hw⟩ := G.no_isolated (e.symm v); exact ⟨e w, by simpa using hw⟩
  label f := G.label ⟨f.1.map e.symm, Sym2.ind (fun _ _ h ↦ G.graph.mem_edgeSet.mp h) f.1 f.2⟩

/-- Transporting a diagram along `e : V₁ ≃o V₂` yields an equivalent diagram. -/
def equivTransport {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (G : GroupoidDiagram V₁) (e : V₁ ≃o V₂) : G.Equiv (G.transport e) where
  toOrderIso := e
  map_adj_iff u v := by simp [transport]
  map_label f hf := by
    dsimp only [transport]; refine congrArg G.label (Subtype.ext ?_); dsimp only
    rw [Sym2.map_map]; induction f with | _ a b => simp

/-- Canonical transport of a finite groupoid diagram to `Fin m` given `Fintype.card V = m`. -/
noncomputable def toFinDiagramOfCardEq {V : Type*} [LinearOrder V] [Fintype V] {m : ℕ}
    (h : Fintype.card V = m) (G : GroupoidDiagram V) : GroupoidDiagram (Fin m) :=
  G.transport (Fintype.orderIsoFinOfCardEq V h).symm

/-- Canonical transport of a finite groupoid diagram to `Fin (Fintype.card V)`. -/
noncomputable def toFinDiagram {V : Type*} [LinearOrder V] [Fintype V] (G : GroupoidDiagram V) :
    GroupoidDiagram (Fin (Fintype.card V)) := G.toFinDiagramOfCardEq rfl

/-- Any finite groupoid diagram is canonically equivalent to `G.toFinDiagramOfCardEq h`. -/
noncomputable def equivToFinDiagramOfCardEq {V : Type*} [LinearOrder V] [Fintype V] {m : ℕ}
    (h : Fintype.card V = m) (G : GroupoidDiagram V) :
    G.Equiv (G.toFinDiagramOfCardEq h) :=
  G.equivTransport (Fintype.orderIsoFinOfCardEq V h).symm

/-- Any finite groupoid diagram is canonically equivalent to `G.toFinDiagram`. -/
noncomputable def equivToFinDiagram {V : Type*} [LinearOrder V] [Fintype V]
    (G : GroupoidDiagram V) : G.Equiv G.toFinDiagram :=
  G.equivToFinDiagramOfCardEq rfl

/-- Any equivalence between groupoid diagrams on `Fin m` forces equality. -/
theorem Equiv.eq_of_fin {m : ℕ} {G₁ G₂ : GroupoidDiagram (Fin m)} (eqv : G₁.Equiv G₂) :
    G₁ = G₂ := by
  have hid : eqv.toOrderIso = OrderIso.refl (Fin m) := orderIso_fin_eq_refl eqv.toOrderIso
  refine GroupoidDiagram.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ?_)) ?_
  · simpa [hid] using (eqv.map_adj_iff u v).symm
  · intro e h₁ _
    have hmap : e.map eqv.toOrderIso = e := by rw [hid]; exact congrFun Sym2.map_id e
    exact (eqv.map_label e h₁).symm.trans (congrArg G₂.label (Subtype.ext hmap))

/-- Two groupoid diagrams on `Fin m` are equivalent iff they are equal. -/
@[simp]
theorem nonempty_equiv_iff_eq_fin {m : ℕ} {G₁ G₂ : GroupoidDiagram (Fin m)} :
    Nonempty (G₁.Equiv G₂) ↔ G₁ = G₂ :=
  ⟨fun ⟨eqv⟩ ↦ eqv.eq_of_fin, fun h ↦ h ▸ ⟨Equiv.refl G₁⟩⟩

/-- Canonical `Fin m` normal forms of two finite diagrams agree iff the diagrams are equivalent. -/
theorem toFinDiagramOfCardEq_eq_iff {V₁ V₂ : Type*} [LinearOrder V₁] [Fintype V₁]
    [LinearOrder V₂] [Fintype V₂] {m : ℕ} (h₁ : Fintype.card V₁ = m)
    (h₂ : Fintype.card V₂ = m) (G₁ : GroupoidDiagram V₁) (G₂ : GroupoidDiagram V₂) :
    G₁.toFinDiagramOfCardEq h₁ = G₂.toFinDiagramOfCardEq h₂ ↔ Nonempty (G₁.Equiv G₂) := by
  rw [← nonempty_equiv_iff_eq_fin]
  exact ⟨fun ⟨eqv⟩ ↦ ⟨((G₁.equivToFinDiagramOfCardEq h₁).trans eqv).trans
      (G₂.equivToFinDiagramOfCardEq h₂).symm⟩,
    fun ⟨psi⟩ ↦ ⟨((G₁.equivToFinDiagramOfCardEq h₁).symm.trans psi).trans
      (G₂.equivToFinDiagramOfCardEq h₂)⟩⟩

end GroupoidDiagram

/-! ### Perfect-matching diagrams and enumeration via `TauCeti.PerfectMatching` -/

section PerfectMatchingBijection

/-- Simple graph on `V` induced by a `TauCeti.PerfectMatching V`, joining `x` to `M.val x`. -/
def pmGraph {V : Type*} (M : TauCeti.PerfectMatching V) : SimpleGraph V where
  Adj u v := M.val u = v
  symm := ⟨fun _ _ h ↦ M.apply_eq_of_apply_eq h⟩
  loopless := ⟨fun _ h ↦ M.apply_ne _ h⟩

/-- Adjacency characterization for `pmGraph`. -/
@[simp]
theorem pmGraph_adj {V : Type*} (M : TauCeti.PerfectMatching V) (u v : V) :
    (pmGraph M).Adj u v ↔ M.val u = v := Iff.rfl

/-- Extract the underlying `TauCeti.PerfectMatching` from a perfect-matching diagram. -/
noncomputable def toPerfectMatching {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    (hG : G.IsPerfectMatching) : TauCeti.PerfectMatching V :=
  let f : V → V := fun x ↦ (G.isPerfectMatching_iff.mp hG x).exists.choose
  let hinv : Function.Involutive f := fun x ↦ by
    have hadj : G.graph.Adj x (f x) := (G.isPerfectMatching_iff.mp hG x).exists.choose_spec
    have hadj' : G.graph.Adj (f x) (f (f x)) :=
      (G.isPerfectMatching_iff.mp hG (f x)).exists.choose_spec
    exact ((hG (f x)).choose_spec.2 _ hadj').trans ((hG (f x)).choose_spec.2 x hadj.symm).symm
  TauCeti.PerfectMatching.ofInvolutive (f := f) hinv
    (fun x hfx ↦ G.graph.ne_of_adj (G.isPerfectMatching_iff.mp hG x).exists.choose_spec hfx.symm)

/-- A perfect-matching diagram's induced matching sends `u` to `v` iff `u` and `v` are adjacent. -/
theorem toPerfectMatching_val_eq_iff {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    (hG : G.IsPerfectMatching) (u v : V) :
    (toPerfectMatching G hG).val u = v ↔ G.graph.Adj u v := by
  have hval : (toPerfectMatching G hG).val u =
      (G.isPerfectMatching_iff.mp hG u).exists.choose :=
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ u
  rw [hval]
  have hadj := (G.isPerfectMatching_iff.mp hG u).exists.choose_spec
  exact ⟨fun h ↦ h ▸ hadj,
    fun h ↦ ((hG u).choose_spec.2 _ hadj).trans ((hG u).choose_spec.2 v h).symm⟩

/-- Reconstructing `pmGraph` from `toPerfectMatching G hG` recovers `G.graph`. -/
theorem pmGraph_toPerfectMatching {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    (hG : G.IsPerfectMatching) : pmGraph (toPerfectMatching G hG) = G.graph := by
  ext u v; rw [pmGraph_adj, toPerfectMatching_val_eq_iff]

/-- Extracting the perfect matching from a diagram whose graph is `pmGraph M` recovers `M`. -/
theorem toPerfectMatching_pmGraph {V : Type*} [LinearOrder V] (M : TauCeti.PerfectMatching V)
    (G : GroupoidDiagram V) (hgraph : G.graph = pmGraph M) (hG : G.IsPerfectMatching) :
    toPerfectMatching G hG = M := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  have hadj : G.graph.Adj x ((toPerfectMatching G hG).val x) :=
    (toPerfectMatching_val_eq_iff G hG x _).mp rfl
  rw [hgraph, pmGraph_adj] at hadj; exact hadj.symm

/-- Bijection between edges of `pmGraph M` and smaller endpoints `{x : V // x < M.val x}`. -/
def pmGraphEdgeEquiv {V : Type*} [LinearOrder V] (M : TauCeti.PerfectMatching V) :
    (pmGraph M).edgeSet ≃ {x : V // x < M.val x} where
  toFun e := ⟨Sym2.lift ⟨fun a b ↦ min a b, fun a b ↦ min_comm a b⟩ e.1, by
    rcases e with ⟨e, he⟩; induction e with | _ a b =>
    have hab : M.val a = b := he; have hba : M.val b = a := M.apply_eq_of_apply_eq hab
    rcases lt_or_gt_of_ne (fun h ↦ M.apply_ne a (hab.trans h.symm)) with h | h <;>
      [simpa [min_eq_left h.le, hab] using h; simpa [min_eq_right h.le, hba] using h]⟩
  invFun x := ⟨s(x.1, M.val x.1), rfl⟩
  left_inv e := by
    rcases e with ⟨e, he⟩; ext1; induction e with | _ a b =>
    have hab : M.val a = b := he; have hba : M.val b = a := M.apply_eq_of_apply_eq hab
    rcases lt_or_gt_of_ne (fun h ↦ M.apply_ne a (hab.trans h.symm)) with h | h <;>
      [simp [min_eq_left h.le, hab]; simp [min_eq_right h.le, hba, Sym2.eq_swap]]
  right_inv x := by ext1; simp [min_eq_left x.2.le]

/-- Half of the vertices in a `2 * k`-element perfect matching are strictly smaller than their
partners. -/
theorem card_lt_partner_of_even {V : Type*} [LinearOrder V] [Fintype V]
    (M : TauCeti.PerfectMatching V) {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    Fintype.card {x : V // x < M.val x} = k := by
  classical
  let eSwap : {x : V // x < M.val x} ≃ {x : V // M.val x < x} :=
    ⟨fun x ↦ ⟨M.val x.1, by simpa using x.2⟩, fun x ↦ ⟨M.val x.1, by simpa using x.2⟩,
      fun x ↦ Subtype.ext (M.apply_apply x.1), fun x ↦ Subtype.ext (M.apply_apply x.1)⟩
  let eSum : {x : V // x < M.val x} ⊕ {x : V // M.val x < x} ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x < M.val x then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, lt_of_le_of_ne (not_lt.mp hx) (M.apply_ne x)⟩
      left_inv := fun s ↦ by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx, not_lt_of_gt]
      right_inv := fun x ↦ by dsimp only; split_ifs <;> rfl }
  have h1 := Fintype.card_congr eSwap; have h2 := Fintype.card_congr eSum
  rw [Fintype.card_sum, ← h1, hcard] at h2; omega

/-- Canonical bijection between perfect-matching diagrams on `Fin (2 * k)` and pairs of a
`TauCeti.PerfectMatching (Fin (2 * k))` together with edge labels `Fin k → Fin 7`. -/
noncomputable def pmDiagramEquiv (k : ℕ) :
    {G : GroupoidDiagram (Fin (2 * k)) // G.IsPerfectMatching} ≃
      TauCeti.PerfectMatching (Fin (2 * k)) × (Fin k → Fin 7) := by
  classical
  let edgeIso (M : TauCeti.PerfectMatching (Fin (2 * k))) : Fin k ≃ (pmGraph M).edgeSet :=
    (Fintype.orderIsoFinOfCardEq {x : Fin (2 * k) // x < M.val x}
      (card_lt_partner_of_even M (Fintype.card_fin (2 * k)))).toEquiv.trans
        (pmGraphEdgeEquiv M).symm
  refine
    { toFun := fun ⟨G, hG⟩ ↦
        let M := toPerfectMatching G hG
        ⟨M, fun i ↦ G.label ⟨(edgeIso M i).1, (pmGraph_toPerfectMatching G hG) ▸ (edgeIso M i).2⟩⟩
      invFun := fun ⟨M, lbl⟩ ↦
        ⟨⟨pmGraph M, fun x ↦ ⟨M.val x, rfl⟩, fun e ↦ lbl ((edgeIso M).symm e)⟩,
         fun x ↦ ⟨M.val x, rfl, fun _ hy ↦ (pmGraph_adj M x _).mp hy |>.symm⟩⟩
      left_inv := fun ⟨G, hG⟩ ↦ by
        apply Subtype.ext; let M := toPerfectMatching G hG
        have hgraph : pmGraph M = G.graph := pmGraph_toPerfectMatching G hG
        refine GroupoidDiagram.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ?_)) ?_
        · exact (hgraph ▸ Iff.rfl : (pmGraph M).Adj u v ↔ G.graph.Adj u v)
        · intro e _ h₂; have hmem : e ∈ (pmGraph M).edgeSet := hgraph.symm ▸ h₂
          have hsub : (edgeIso M ((edgeIso M).symm ⟨e, hmem⟩)).1 = e :=
            congrArg Subtype.val ((edgeIso M).apply_symm_apply ⟨e, hmem⟩)
          exact congrArg G.label (Subtype.ext hsub)
      right_inv := fun ⟨M, lbl⟩ ↦ by
        dsimp only
        let G : GroupoidDiagram (Fin (2 * k)) :=
          ⟨pmGraph M, fun x ↦ ⟨M.val x, rfl⟩, fun e ↦ lbl ((edgeIso M).symm e)⟩
        have hG : G.IsPerfectMatching :=
          fun x ↦ ⟨M.val x, rfl, fun _ hy ↦ (pmGraph_adj M x _).mp hy |>.symm⟩
        have hM : toPerfectMatching G hG = M := toPerfectMatching_pmGraph M G rfl hG
        refine Prod.ext hM (funext fun i ↦ ?_)
        have hsymm : ∀ (M' : TauCeti.PerfectMatching (Fin (2 * k))) (hEq : M' = M) (hp),
            (edgeIso M).symm ⟨(edgeIso M' i).1, hp⟩ = i := by
          rintro M' rfl hp; exact (edgeIso M').symm_apply_apply i
        exact congrArg lbl (hsymm _ hM _) }

/-- Exact count of perfect-matching groupoid diagrams on `2 * k` vertices:
$7^k (2k - 1)!!$. -/
theorem card_perfectMatchingDiagram (k : ℕ) :
    Fintype.card {G : GroupoidDiagram (Fin (2 * k)) // G.IsPerfectMatching} =
      7 ^ k * (2 * k - 1)‼ := by
  rw [Fintype.card_congr (pmDiagramEquiv k), Fintype.card_prod,
    TauCeti.card_perfectMatching (Fin (2 * k)) (Fintype.card_fin (2 * k)),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Any perfect-matching groupoid diagram on `Fin (2 * k)` has `k` edges. -/
theorem GroupoidDiagram.IsPerfectMatching.k_eq_half_card {k : ℕ}
    {G : GroupoidDiagram (Fin (2 * k))} (hG : G.IsPerfectMatching) : G.k = k := by
  classical
  let M := toPerfectMatching G hG
  rw [GroupoidDiagram.k_eq_card_edgeSet, ← pmGraph_toPerfectMatching G hG,
    Fintype.card_congr (pmGraphEdgeEquiv M),
    card_lt_partner_of_even M (Fintype.card_fin (2 * k))]

end PerfectMatchingBijection

/-! ### $k$-configurations, configuration diagrams, Lemma 1, and equivalence classes -/

/-- A realizable $k$-configuration of 2-element deficient sets of proper types $T_1, \dots, T_7$
on `Fin n`. -/
structure Config (k n : ℕ) where
  /-- The $k$ 2-element subsets forming the configuration. -/
  edges : Finset (Finset (Fin n))
  /-- Exact cardinality $k$ of the configuration. -/
  card_edges : edges.card = k
  /-- Each subset has cardinality 2. -/
  edge_card_two : ∀ D ∈ edges, D.card = 2
  /-- Proper-type assignment $T_1, \dots, T_7$ for each 2-element subset. -/
  label : edges → Fin 7
  /-- Existence of a groupoid operation on `Fin n` realizing all assigned types. -/
  realizable : ∃ op : Fin n → Fin n → Fin n,
    ∀ D (hD : D ∈ edges), HasProperType op D (label ⟨D, hD⟩)

namespace Config

/-- Extensionality for $k$-configurations: equal underlying edge finsets and agreeing labels on
corresponding edges imply equality. -/
@[ext]
theorem ext {k n : ℕ} {C₁ C₂ : Config k n}
    (hedges : C₁.edges = C₂.edges)
    (hlabel : ∀ (D : Finset (Fin n)) (h₁ : D ∈ C₁.edges) (h₂ : D ∈ C₂.edges),
      C₁.label ⟨D, h₁⟩ = C₂.label ⟨D, h₂⟩) : C₁ = C₂ := by
  rcases C₁ with ⟨e₁, _, _, _, _⟩; rcases C₂ with ⟨e₂, _, _, _, _⟩
  dsimp only at hedges hlabel; subst hedges; congr; funext ⟨D, hD⟩; exact hlabel D hD hD

/-- Classical decidable equality on `Config k n`. -/
noncomputable instance instDecidableEq {k n : ℕ} : DecidableEq (Config k n) := by
  classical
  exact inferInstance

/-- Finiteness of `Config k n`. -/
noncomputable instance instFintype {k n : ℕ} : Fintype (Config k n) := by
  classical
  exact Fintype.ofEquiv
    {p : Σ s : Finset (Finset (Fin n)), (s → Fin 7) //
      p.1.card = k ∧ (∀ D ∈ p.1, D.card = 2) ∧
        ∃ op : Fin n → Fin n → Fin n, ∀ D (hD : D ∈ p.1), HasProperType op D (p.2 ⟨D, hD⟩)}
    ⟨fun p ↦ ⟨p.1.1, p.2.1, p.2.2.1, p.1.2, p.2.2.2⟩,
     fun C ↦ ⟨⟨C.edges, C.label⟩, C.card_edges, C.edge_card_two, C.realizable⟩,
     fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩

/-- Predicate asserting that `op : Fin n → Fin n → Fin n` realizes the configuration `C`. -/
def Realizes {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) : Prop :=
  ∀ D (hD : D ∈ C.edges), HasProperType op D (C.label ⟨D, hD⟩)

/-- Unfolding characterization for `Config.Realizes`. -/
theorem realizes_iff {k n : ℕ} {op : Fin n → Fin n → Fin n} {C : Config k n} :
    C.Realizes op ↔ ∀ D (hD : D ∈ C.edges), HasProperType op D (C.label ⟨D, hD⟩) := Iff.rfl

/-- Underlying vertex set $\bigcup C$ of a configuration `C`. -/
def support {k n : ℕ} (C : Config k n) : Finset (Fin n) := C.edges.biUnion id

/-- Number of vertices $\gamma(C) = |\bigcup C|$ of a configuration `C`. -/
def gamma {k n : ℕ} (C : Config k n) : ℕ := C.support.card

/-- A configuration is *disjoint* if any two distinct sets in `C.edges` are disjoint. -/
def IsDisjoint {k n : ℕ} (C : Config k n) : Prop :=
  ∀ D₁ ∈ C.edges, ∀ D₂ ∈ C.edges, D₁ ≠ D₂ → Disjoint D₁ D₂

/-- Decidability of `Config.IsDisjoint`. -/
instance instDecidablePredIsDisjoint {k n : ℕ} : DecidablePred (IsDisjoint (k := k) (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ D₁ ∈ _, ∀ D₂ ∈ _, _))

/-- Unfolding identity for `Config.support`. -/
theorem support_def {k n : ℕ} (C : Config k n) : C.support = C.edges.biUnion id := rfl

/-- Unfolding identity for `Config.gamma`. -/
theorem gamma_def {k n : ℕ} (C : Config k n) : C.gamma = C.support.card := rfl

/-- Unfolding identity for `Config.IsDisjoint`. -/
theorem isDisjoint_iff {k n : ℕ} {C : Config k n} :
    C.IsDisjoint ↔ ∀ D₁ ∈ C.edges, ∀ D₂ ∈ C.edges, D₁ ≠ D₂ → Disjoint D₁ D₂ := Iff.rfl

/-- Membership characterization for `Config.support`. -/
@[simp, grind =]
theorem mem_support_iff {k n : ℕ} {C : Config k n} {x : Fin n} :
    x ∈ C.support ↔ ∃ D ∈ C.edges, x ∈ D := by simp [support_def]

private lemma hasProperType_congr {A : Type*} [LinearOrder A]
    {op₁ op₂ : A → A → A} {D : Finset A} {t : Fin 7}
    (h : ∀ x ∈ D, ∀ y ∈ D, op₁ x y = op₂ x y) :
    HasProperType op₁ D t ↔ HasProperType op₂ D t := by
  simp only [hasProperType_iff]
  constructor
  · rintro ⟨i, j, hij, rfl, x, y, hxy, h00, h01, h10, h11⟩
    exact ⟨i, j, hij, rfl, x, y, hxy, (h i (by simp) i (by simp)).symm.trans h00,
      (h i (by simp) j (by simp)).symm.trans h01, (h j (by simp) i (by simp)).symm.trans h10,
      (h j (by simp) j (by simp)).symm.trans h11⟩
  · rintro ⟨i, j, hij, rfl, x, y, hxy, h00, h01, h10, h11⟩
    exact ⟨i, j, hij, rfl, x, y, hxy, (h i (by simp) i (by simp)).trans h00,
      (h i (by simp) j (by simp)).trans h01, (h j (by simp) i (by simp)).trans h10,
      (h j (by simp) j (by simp)).trans h11⟩

/-- Disjoint sum $C_1 \oplus C_2$ of two vertex-disjoint configurations on `Fin n`. -/
def disjointSum {k₁ k₂ n : ℕ} (C₁ : Config k₁ n) (C₂ : Config k₂ n)
    (hdisj : ∀ D₁ ∈ C₁.edges, ∀ D₂ ∈ C₂.edges, Disjoint D₁ D₂) : Config (k₁ + k₂) n where
  edges := C₁.edges ∪ C₂.edges
  card_edges := by
    have hdisjE : Disjoint C₁.edges C₂.edges := Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
      have hcard := C₁.edge_card_two D hD₁
      have hemp : D = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
        Finset.disjoint_left.mp (hdisj D hD₁ D hD₂) hx hx
      simp [hemp] at hcard
    rw [Finset.card_union_of_disjoint hdisjE, C₁.card_edges, C₂.card_edges]
  edge_card_two D hD := (Finset.mem_union.mp hD).elim (C₁.edge_card_two D) (C₂.edge_card_two D)
  label D := if h₁ : D.1 ∈ C₁.edges then C₁.label ⟨D.1, h₁⟩
    else C₂.label ⟨D.1, (Finset.mem_union.mp D.2).resolve_left h₁⟩
  realizable := by
    obtain ⟨op₁, hop₁⟩ := C₁.realizable; obtain ⟨op₂, hop₂⟩ := C₂.realizable
    refine ⟨fun a b ↦ if a ∈ C₁.support ∧ b ∈ C₁.support then op₁ a b else op₂ a b, fun D hD ↦ ?_⟩
    dsimp only; split_ifs with h₁
    · exact (hasProperType_congr fun x hx y hy ↦ by
        simp [mem_support_iff.mpr ⟨D, h₁, hx⟩, mem_support_iff.mpr ⟨D, h₁, hy⟩]).mp (hop₁ D h₁)
    · have h₂ : D ∈ C₂.edges := (Finset.mem_union.mp hD).resolve_left h₁
      refine (hasProperType_congr fun x hx _ _ ↦ ?_).mp (hop₂ D h₂)
      have hx' : x ∉ C₁.support := fun hsup ↦ by
        obtain ⟨D₁, hD₁, hx₁⟩ := mem_support_iff.mp hsup
        exact Finset.disjoint_left.mp (hdisj D₁ hD₁ D h₂) hx₁ hx
      simp [hx']

/-- Convert an unordered pair `Sym2 ↥s` into its underlying 2-or-1-element `Finset V`. -/
def sym2PairToFinset {V : Type*} [DecidableEq V] (s : Finset V) (e : Sym2 ↥s) : Finset V :=
  Sym2.lift ⟨fun u v ↦ ({u.1, v.1} : Finset V), fun u v ↦ Finset.pair_comm u.1 v.1⟩ e

/-- Evaluation of `sym2PairToFinset` on an ordered pair. -/
@[simp]
theorem sym2PairToFinset_mk {V : Type*} [DecidableEq V] (s : Finset V) (u v : ↥s) :
    sym2PairToFinset s s(u, v) = ({u.1, v.1} : Finset V) := rfl

/-- Groupoid diagram $\mathrm{Diagr}(C)$ associated to a $k$-configuration `C`. -/
def diagram {k n : ℕ} (C : Config k n) : GroupoidDiagram ↥C.support where
  graph :=
    { Adj := fun u v ↦ ({u.1, v.1} : Finset (Fin n)) ∈ C.edges
      symm := ⟨fun u v h ↦ by simpa [Finset.pair_comm] using h⟩
      loopless := ⟨fun v h ↦ by have hc := C.edge_card_two {v.1, v.1} h; simp at hc⟩ }
  no_isolated := fun v ↦ by
    obtain ⟨D, hD, hvD⟩ := mem_support_iff.mp v.2
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (C.edge_card_two D hD)
    rcases Finset.mem_insert.mp hvD with h | h
    · exact ⟨⟨b, mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩⟩, by simpa [h] using hD⟩
    · rw [Finset.mem_singleton] at h
      exact ⟨⟨a, mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩⟩, by
        simpa [h, Finset.pair_comm] using hD⟩
  label := fun e ↦ C.label ⟨sym2PairToFinset C.support e.1,
    Sym2.ind (fun _ _ h ↦ by simpa [sym2PairToFinset_mk] using h) e.1 e.2⟩

/-- Adjacency characterization for `Config.diagram`. -/
@[simp]
theorem diagram_adj_iff {k n : ℕ} (C : Config k n) (u v : ↥C.support) :
    C.diagram.graph.Adj u v ↔ ({u.1, v.1} : Finset (Fin n)) ∈ C.edges := Iff.rfl

/-- Edge-label characterization for `Config.diagram`. -/
@[simp]
theorem diagram_label_mk {k n : ℕ} (C : Config k n) {u v : ↥C.support}
    (h : C.diagram.graph.Adj u v) :
    C.diagram.label ⟨s(u, v), h⟩ = C.label ⟨{u.1, v.1}, h⟩ := rfl

/-- Bijection between the graph edges of `C.diagram` and the edge set `C.edges`. -/
def diagramEdgeEquiv {k n : ℕ} (C : Config k n) : C.diagram.graph.edgeSet ≃ C.edges where
  toFun e := ⟨sym2PairToFinset C.support e.1,
    Sym2.ind (fun _ _ h ↦ by simpa [sym2PairToFinset_mk] using h) e.1 e.2⟩
  invFun D :=
    let iso := D.1.orderIsoOfFin (C.edge_card_two D.1 D.2)
    have hpair : ({(iso 0).1, (iso 1).1} : Finset (Fin n)) = D.1 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ (iso 0).2) (fun hx ↦ hx ▸ (iso 1).2), fun hx ↦ ?_⟩
      obtain ⟨i, hi⟩ := iso.surjective ⟨x, hx⟩
      fin_cases i <;> [exact Or.inl (congrArg Subtype.val hi.symm);
        exact Or.inr (congrArg Subtype.val hi.symm)]
    ⟨s(⟨(iso 0).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 0).2⟩⟩,
       ⟨(iso 1).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 1).2⟩⟩),
      by rw [SimpleGraph.mem_edgeSet, diagram_adj_iff, hpair]; exact D.2⟩
  left_inv e := by
    rcases e with ⟨e, he⟩; ext1; induction e with | _ u v =>
    dsimp only; set D : C.edges := ⟨{u.1, v.1}, he⟩
    let iso := D.1.orderIsoOfFin (C.edge_card_two D.1 D.2)
    have h01 : (iso 0).1 ≠ (iso 1).1 := fun h ↦ by
      have h' : (0 : Fin 2) = 1 := iso.injective (Subtype.ext h); cases h'
    have hpair : ({(iso 0).1, (iso 1).1} : Finset (Fin n)) = D.1 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ (iso 0).2) (fun hx ↦ hx ▸ (iso 1).2), fun hx ↦ ?_⟩
      obtain ⟨i, hi⟩ := iso.surjective ⟨x, hx⟩
      fin_cases i <;> [exact Or.inl (congrArg Subtype.val hi.symm);
        exact Or.inr (congrArg Subtype.val hi.symm)]
    rcases pair_mem_eq_pair_eq h01 hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : (⟨(iso 0).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 0).2⟩⟩ : ↥C.support) = u :=
        Subtype.ext h1
      have hs2 : (⟨(iso 1).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 1).2⟩⟩ : ↥C.support) = v :=
        Subtype.ext h2
      change s(⟨(iso 0).1, _⟩, ⟨(iso 1).1, _⟩) = s(u, v); rw [hs1, hs2]
    · have hs1 : (⟨(iso 0).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 0).2⟩⟩ : ↥C.support) = v :=
        Subtype.ext h1
      have hs2 : (⟨(iso 1).1, mem_support_iff.mpr ⟨D.1, D.2, (iso 1).2⟩⟩ : ↥C.support) = u :=
        Subtype.ext h2
      change s(⟨(iso 0).1, _⟩, ⟨(iso 1).1, _⟩) = s(u, v); rw [hs1, hs2, Sym2.eq_swap]
  right_inv D := by
    apply Subtype.ext
    dsimp only [sym2PairToFinset_mk]
    let iso := D.1.orderIsoOfFin (C.edge_card_two D.1 D.2)
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ (iso 0).2) (fun hx ↦ hx ▸ (iso 1).2), fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := iso.surjective ⟨x, hx⟩
    fin_cases i <;> [exact Or.inl (congrArg Subtype.val hi.symm);
      exact Or.inr (congrArg Subtype.val hi.symm)]

/-- The diagram of a $k$-configuration has $k$ edges. -/
theorem diagram_k_eq {k n : ℕ} (C : Config k n) : C.diagram.k = k := by
  rw [GroupoidDiagram.k_def, Nat.card_congr (diagramEdgeEquiv C), Nat.card_eq_fintype_card,
    Fintype.card_coe, C.card_edges]

private lemma pair_other_of_mem {k n : ℕ} {C : Config k n} {D : Finset (Fin n)} (hD : D ∈ C.edges)
    {x : Fin n} (hx : x ∈ D) :
    ∃ y : Fin n, y ∈ C.support ∧ x ≠ y ∧ ({x, y} : Finset (Fin n)) = D := by
  obtain ⟨a, b, hab, hDab⟩ := Finset.card_eq_two.mp (C.edge_card_two D hD); subst hDab
  rcases Finset.mem_insert.mp hx with rfl | hxb
  · exact ⟨b, mem_support_iff.mpr ⟨{x, b}, hD, by simp⟩, hab, rfl⟩
  · rw [Finset.mem_singleton] at hxb; subst hxb
    exact ⟨a, mem_support_iff.mpr ⟨{a, x}, hD, by simp⟩, hab.symm, Finset.pair_comm _ _⟩

/-- A configuration is disjoint iff its diagram is a perfect matching. -/
theorem diagram_isPerfectMatching_iff_isDisjoint {k n : ℕ} (C : Config k n) :
    C.diagram.IsPerfectMatching ↔ C.IsDisjoint := by
  constructor
  · intro h D₁ hD₁ D₂ hD₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨y₁, hy₁, _, heq₁⟩ := pair_other_of_mem hD₁ hx₁
    obtain ⟨y₂, hy₂, _, heq₂⟩ := pair_other_of_mem hD₂ hx₂
    have hxsup : x ∈ C.support := mem_support_iff.mpr ⟨D₁, hD₁, hx₁⟩
    obtain ⟨w, -, hwuniq⟩ := h ⟨x, hxsup⟩
    have hy : y₁ = y₂ := congrArg Subtype.val
      ((hwuniq ⟨y₁, hy₁⟩ (by simpa [diagram_adj_iff, heq₁] using hD₁)).trans
        (hwuniq ⟨y₂, hy₂⟩ (by simpa [diagram_adj_iff, heq₂] using hD₂)).symm)
    rw [hy] at heq₁; exact hne (heq₁.symm.trans heq₂)
  · intro h ⟨x, hx⟩
    obtain ⟨D, hD, hxD⟩ := mem_support_iff.mp hx; obtain ⟨y, hy, _, heq⟩ := pair_other_of_mem hD hxD
    have hyadj : C.diagram.graph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by simpa [diagram_adj_iff, heq] using hD
    refine ⟨⟨y, hy⟩, hyadj, fun z hz ↦ ?_⟩; by_contra hne
    have hdisj : Disjoint ({x, y} : Finset (Fin n)) {x, z.1} := by
      refine h _ hyadj _ hz fun heq' ↦ hne (Subtype.ext ?_)
      have hxy : x ≠ y := Subtype.val_injective.ne (C.diagram.graph.ne_of_adj hyadj)
      have hxz : x ≠ z.1 := Subtype.val_injective.ne (C.diagram.graph.ne_of_adj hz)
      rcases pair_mem_eq_pair_eq hxy heq' with ⟨_, hyz⟩ | ⟨hxz', _⟩
      · exact hyz.symm
      · exact False.elim (hxz hxz')
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x _) (Finset.mem_insert_self x _)

/-- The vertex count of `C.diagram` equals `C.gamma`. -/
theorem gamma_eq_diagram_v {k n : ℕ} (C : Config k n) : C.gamma = C.diagram.v := by
  rw [gamma_def, GroupoidDiagram.v_eq_card, Fintype.card_coe]

/-- Any $k$-configuration uses at most $2k$ vertices: $\gamma(C) \le 2k$. -/
theorem gamma_le_two_mul {k n : ℕ} (C : Config k n) : C.gamma ≤ 2 * k := by
  rw [gamma_eq_diagram_v]; have hle := C.diagram.v_le_two_mul_k; rwa [C.diagram_k_eq] at hle

/-- A disjoint $k$-configuration uses exactly $2k$ vertices: $\gamma(C) = 2k$. -/
theorem IsDisjoint.gamma_eq {k n : ℕ} {C : Config k n} (h : C.IsDisjoint) : C.gamma = 2 * k := by
  rw [gamma_def, support_def, Finset.card_biUnion (t := id)
    (fun D₁ h₁ D₂ h₂ hne ↦ h D₁ h₁ D₂ h₂ hne)]
  calc ∑ D ∈ C.edges, (id D).card
      = ∑ _D ∈ C.edges, 2 := Finset.sum_congr rfl fun D hD ↦ C.edge_card_two D hD
    _ = 2 * k := by rw [Finset.sum_const, C.card_edges, smul_eq_mul, mul_comm]

end Config

/-- Equivalence relation on $k$-configurations induced by equivalence of their diagrams. -/
def configSetoid (k n : ℕ) : Setoid (Config k n) where
  r C₁ C₂ := Nonempty (C₁.diagram.Equiv C₂.diagram)
  iseqv := ⟨fun C ↦ ⟨.refl C.diagram⟩, fun ⟨eqv⟩ ↦ ⟨eqv.symm⟩,
    fun ⟨eqv⟩ ⟨psi⟩ ↦ ⟨eqv.trans psi⟩⟩

/-- Equivalence relation on disjoint $k$-configurations induced by equivalence of their diagrams. -/
def disjointConfigSetoid (k n : ℕ) : Setoid {C : Config k n // C.IsDisjoint} where
  r C₁ C₂ := Nonempty (C₁.1.diagram.Equiv C₂.1.diagram)
  iseqv := ⟨fun C ↦ ⟨.refl C.1.diagram⟩, fun ⟨eqv⟩ ↦ ⟨eqv.symm⟩,
    fun ⟨eqv⟩ ⟨psi⟩ ↦ ⟨eqv.trans psi⟩⟩

/-- Equivalence relation on non-disjoint $k$-configurations induced by equivalence of diagrams. -/
def nonDisjointConfigSetoid (k n : ℕ) : Setoid {C : Config k n // ¬ C.IsDisjoint} where
  r C₁ C₂ := Nonempty (C₁.1.diagram.Equiv C₂.1.diagram)
  iseqv := ⟨fun C ↦ ⟨.refl C.1.diagram⟩, fun ⟨eqv⟩ ↦ ⟨eqv.symm⟩,
    fun ⟨eqv⟩ ⟨psi⟩ ↦ ⟨eqv.trans psi⟩⟩

/-- Equivalence characterization for `configSetoid`. -/
@[simp]
theorem configSetoid_iff {k n : ℕ} {C₁ C₂ : Config k n} :
    configSetoid k n C₁ C₂ ↔ Nonempty (C₁.diagram.Equiv C₂.diagram) := Iff.rfl

/-- Equivalence characterization for `disjointConfigSetoid`. -/
@[simp]
theorem disjointConfigSetoid_iff {k n : ℕ} {C₁ C₂ : {C : Config k n // C.IsDisjoint}} :
    disjointConfigSetoid k n C₁ C₂ ↔ Nonempty (C₁.1.diagram.Equiv C₂.1.diagram) := Iff.rfl

/-- Equivalence characterization for `nonDisjointConfigSetoid`. -/
@[simp]
theorem nonDisjointConfigSetoid_iff {k n : ℕ} {C₁ C₂ : {C : Config k n // ¬ C.IsDisjoint}} :
    nonDisjointConfigSetoid k n C₁ C₂ ↔ Nonempty (C₁.1.diagram.Equiv C₂.1.diagram) := Iff.rfl

/-- Classical decidability of `configSetoid`. -/
noncomputable instance instDecidableRelConfigSetoid {k n : ℕ} :
    DecidableRel (configSetoid k n).r := by
  classical
  exact inferInstance

/-- Classical decidability of `disjointConfigSetoid`. -/
noncomputable instance instDecidableRelDisjointConfigSetoid {k n : ℕ} :
    DecidableRel (disjointConfigSetoid k n).r := by
  classical
  exact inferInstance

/-- Classical decidability of `nonDisjointConfigSetoid`. -/
noncomputable instance instDecidableRelNonDisjointConfigSetoid {k n : ℕ} :
    DecidableRel (nonDisjointConfigSetoid k n).r := by
  classical
  exact inferInstance

/-- Equivalent configurations have the same support cardinality $\gamma(C)$. -/
theorem Config.gamma_eq_of_equiv {k n : ℕ} {C₁ C₂ : Config k n}
    (h : configSetoid k n C₁ C₂) : C₁.gamma = C₂.gamma := by
  obtain ⟨eqv⟩ := h; rw [C₁.gamma_eq_diagram_v, C₂.gamma_eq_diagram_v]; exact eqv.v_eq

/-- Disjointness of configurations is invariant under configuration equivalence. -/
theorem Config.isDisjoint_iff_of_equiv {k n : ℕ} {C₁ C₂ : Config k n}
    (h : configSetoid k n C₁ C₂) : C₁.IsDisjoint ↔ C₂.IsDisjoint := by
  obtain ⟨eqv⟩ := h
  rw [← C₁.diagram_isPerfectMatching_iff_isDisjoint,
    ← C₂.diagram_isPerfectMatching_iff_isDisjoint]
  exact eqv.isPerfectMatching_iff

end Papers.arxiv_2407_16766
