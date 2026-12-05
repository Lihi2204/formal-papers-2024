module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Combinatorics.SimpleGraph.BranchComponents
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Misère Tree Search Game: Graph Deletions, Tree Recursion, and Move Expectations

Foundational graph-theoretic deletion reductions for paths and stars, handshaking degree
identities for finite trees, well-founded strong recursion on finite trees by vertex cardinality,
and single-move uniform conditioning formulas.

## Main declarations

- `isTree_pathGraph`, `card_connectedComponent_induce_compl_lt`,
  `sum_card_connectedComponent_induce_compl`, `card_connectedComponent_induce_compl_eq_degree`,
  `sum_degrees_isTree`: cardinality, component-count, and degree-sum identities for finite trees.
- `induceComplIso`, `connectedComponentIsoOfIso`, `pathGraphInduceComplIso`,
  `induce_compl_starGraph_center`, `induce_compl_starGraph_ne`, `starGraphIsoFin`:
  vertex-deletion graph isomorphisms for general graphs, paths, and stars.
- `treeRecGen`, `treeRecGen_eq`, `treeRecGen_iso`, `treeRec`, `treeRec_eq`, `treeRec_iso`:
  well-founded strong recursion on finite trees and cross-universe isomorphism invariance.
- `uniformOfFintype_expectation_split_vertex`, `moveProbOf`, `moveProbOf_pathGraph`,
  `moveProbOf_starGraph_center`, `moveProbOf_starGraph_ne`: uniform conditioning and branch
  expectation reductions.

## Source correspondence

Formalizes the graph-reduction and recursive expectation framework of Ben Andrews, *Strategies in a
misère two-player tree search game* (`arXiv:2411.10502`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open SimpleGraph
open scoped BigOperators ENNReal

universe u u₁ u₂ v

/-! ### 1. Tree cardinalities, degree sums, and vertex-deletion reductions -/

/-- The path graph on `n` vertices is a tree whenever `n ≠ 0`. -/
theorem isTree_pathGraph (n : ℕ) [NeZero n] : (SimpleGraph.pathGraph n).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (NeZero.ne n)

/-- Every connected component of a finite graph has nonempty vertex subtype. -/
scoped instance instNonemptyConnectedComponent {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) : Nonempty ↥C :=
  C.nonempty_supp.to_subtype

/-- Every connected component of a finite graph has a `Fintype` vertex subtype. -/
noncomputable scoped instance instFintypeConnectedComponent {V : Type*} {G : SimpleGraph V}
    [Fintype V] (C : G.ConnectedComponent) : Fintype ↥C :=
  Fintype.ofFinite _

/-- Every connected component of a finite graph has nonzero vertex cardinality. -/
scoped instance instNeZeroCardSupp {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype ↥C] : NeZero (Fintype.card ↥C) :=
  ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr C.nonempty_supp.to_subtype)⟩

/-- Every connected component of `G ∖ {x}` has strictly fewer vertices than `G`. -/
theorem card_connectedComponent_induce_compl_lt {V : Type u} [Fintype V] {G : SimpleGraph V}
    (x : V) (C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent) [Fintype ↥C] :
    Fintype.card ↥C < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem (fun w ↦ w.1.1)
    (fun _ _ hab ↦ Subtype.ext (Subtype.ext hab)) (fun ⟨w, hw⟩ ↦ w.1.2 hw)

private lemma card_compl_singleton {V : Type*} [Fintype V] (x : V) [Fintype ↥({x}ᶜ : Set V)] :
    Fintype.card ↥({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  let e : ↥({x}ᶜ : Set V) ≃ ↥(Finset.univ.erase x) :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ]

/-- The cardinalities of the connected components of `G ∖ {x}` sum to `Fintype.card V - 1`. -/
theorem sum_card_connectedComponent_induce_compl {V : Type u} [Fintype V] {G : SimpleGraph V}
    (x : V) [Fintype (G.induce ({x}ᶜ : Set V)).ConnectedComponent]
    [∀ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, Fintype ↥C] :
    ∑ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, Fintype.card ↥C = Fintype.card V - 1 := by
  classical
  have hsum := SimpleGraph.sum_connectedComponent_ncard_supp (G.induce ({x}ᶜ : Set V))
  simpa [Nat.card_eq_fintype_card, card_compl_singleton x] using hsum

/-- Deleting a vertex `x` from a finite tree leaves `T.degree x` connected components. -/
theorem card_connectedComponent_induce_compl_eq_degree {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (x : V)
    [Fintype (T.induce ({x}ᶜ : Set V)).ConnectedComponent] :
    Fintype.card (T.induce ({x}ᶜ : Set V)).ConnectedComponent = T.degree x := by
  classical
  rw [← Fintype.card_congr (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x)]
  exact T.card_neighborSet_eq_degree x

/-- The sum of vertex degrees in a finite tree on `V` equals `2 * (Fintype.card V - 1)`. -/
theorem sum_degrees_isTree {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
  classical
  rw [T.sum_degrees_eq_twice_card_edges]
  have he := hT.card_edgeFinset
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  omega

/-- A graph isomorphism `e : G₁ ≃g G₂` restricts to `G₁ ∖ {x} ≃g G₂ ∖ {e x}`. -/
def induceComplIso {V₁ : Type u₁} {V₂ : Type u₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (x : V₁) : G₁.induce ({x}ᶜ : Set V₁) ≃g G₂.induce ({e x}ᶜ : Set V₂) where
  toFun w := ⟨e w.1, fun h ↦ w.2 (e.injective h)⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (e.symm_apply_eq.mp h)⟩
  left_inv w := Subtype.ext (e.symm_apply_apply w.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := e.map_rel_iff

/-- A graph isomorphism restricts to an isomorphism between corresponding connected components. -/
def connectedComponentIsoOfIso {W₁ : Type u₁} {W₂ : Type u₂} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) (C : H₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := SimpleGraph.ConnectedComponent.isoEquivSupp φ C
  map_rel_iff' := φ.map_rel_iff

/-- Deleting vertex `x` from `pathGraph n` yields `pathGraph x.val ⊕g pathGraph (n - 1 - x.val)`.
-/
def pathGraphInduceComplIso (n : ℕ) (x : Fin n) :
    (SimpleGraph.pathGraph n).induce ({x}ᶜ : Set (Fin n)) ≃g
      SimpleGraph.pathGraph x.val ⊕g SimpleGraph.pathGraph (n - 1 - x.val) where
  toFun w :=
    if h : w.1.val < x.val then Sum.inl ⟨w.1.val, h⟩
    else Sum.inr ⟨w.1.val - (x.val + 1), by
      have hwne : w.1.val ≠ x.val := fun heq ↦ w.2 (Fin.ext heq)
      omega⟩
  invFun
    | Sum.inl i =>
        ⟨⟨i.val, Nat.lt_trans i.isLt x.isLt⟩,
          Fin.ne_of_lt (Fin.lt_def.mpr i.isLt : (⟨i.val, _⟩ : Fin n) < x)⟩
    | Sum.inr j =>
        have hj : x.val < x.val + 1 + j.val := by omega
        ⟨⟨x.val + 1 + j.val, by omega⟩, Fin.ne_of_gt (Fin.lt_def.mpr hj)⟩
  left_inv w := by
    rcases w with ⟨⟨w, hwn⟩, hw⟩
    have hwne : w ≠ x.val := fun heq ↦ hw (Fin.ext heq)
    dsimp only
    split_ifs with h
    · rfl
    · ext; simp only; omega
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · have hnot : ¬ (x.val + 1 + j < x.val) := by omega
      simp [hnot]
  map_rel_iff' := by
    rintro ⟨⟨a, han⟩, ha⟩ ⟨⟨b, hbn⟩, hb⟩
    have hane : a ≠ x.val := fun heq ↦ ha (Fin.ext heq)
    have hbne : b ≠ x.val := fun heq ↦ hb (Fin.ext heq)
    change (SimpleGraph.pathGraph x.val ⊕g SimpleGraph.pathGraph (n - 1 - x.val)).Adj
      (if h : a < x.val then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a - (x.val + 1), by omega⟩)
      (if h : b < x.val then Sum.inl ⟨b, h⟩ else Sum.inr ⟨b - (x.val + 1), by omega⟩) ↔
      (SimpleGraph.pathGraph n).Adj ⟨a, han⟩ ⟨b, hbn⟩
    have hx : x.val < n := x.isLt
    by_cases ha' : a < x.val <;> by_cases hb' : b < x.val
    · simp only [ha', hb', ↓reduceDIte, SimpleGraph.sum_adj_inl, SimpleGraph.pathGraph_adj]
    · simp only [ha', hb', ↓reduceDIte, SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj, false_iff]
      omega
    · simp only [ha', hb', ↓reduceDIte, SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj, false_iff]
      omega
    · simp only [ha', hb', ↓reduceDIte, SimpleGraph.sum_adj_inr, SimpleGraph.pathGraph_adj]
      omega

/-- Deleting the center vertex `r` from `starGraph r` leaves the edgeless graph `⊥`. -/
theorem induce_compl_starGraph_center {V : Type*} (r : V) :
    (SimpleGraph.starGraph r).induce ({r}ᶜ : Set V) = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.starGraph_adj,
    SimpleGraph.bot_adj]
  tauto

/-- Deleting a non-center vertex `w ≠ r` from `starGraph r` leaves `starGraph ⟨r, hw.symm⟩`. -/
theorem induce_compl_starGraph_ne {V : Type*} {r w : V} (hw : w ≠ r) :
    (SimpleGraph.starGraph r).induce ({w}ᶜ : Set V) = SimpleGraph.starGraph ⟨r, hw.symm⟩ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp [SimpleGraph.starGraph_adj, Subtype.ext_iff]

/-- Any star graph `starGraph r` on a finite nonempty type `V` is isomorphic to
`starGraph (0 : Fin (Fintype.card V))`. -/
noncomputable def starGraphIsoFin {V : Type*} [Fintype V] [NeZero (Fintype.card V)] (r : V) :
    SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (0 : Fin (Fintype.card V)) :=
  let decV : DecidableEq V := Classical.decEq V
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ r) 0)
  { toEquiv := e
    map_rel_iff' := by
      intro x y
      have her : e r = 0 := by simp [e]
      simp only [SimpleGraph.starGraph_adj, ne_eq, e.apply_eq_iff_eq, ← her] }

/-- Component isomorphism after deleting the center vertex of a star graph. -/
noncomputable def starGraphCenterComponentIso {V : Type*} (r : V)
    (C : ((SimpleGraph.starGraph r).induce ({r}ᶜ : Set V)).ConnectedComponent) :
    C.toSimpleGraph ≃g SimpleGraph.starGraph (0 : Fin 1) where
  toEquiv :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨C.out, C.out_eq⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases ConnectedComponent.exact (ha.trans C.out_eq.symm) with ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ => rw [induce_compl_starGraph_center r] at hadj; exact False.elim hadj
      right_inv := fun i ↦ Fin.ext (by omega) }
  map_rel_iff' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hadj : ¬ C.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun h ↦ by
      change ((SimpleGraph.starGraph r).induce ({r}ᶜ : Set V)).Adj a b at h
      rw [induce_compl_starGraph_center r] at h; exact h
    simp [hadj]

/-- Component isomorphism after deleting a non-center vertex `w ≠ r` of a star graph. -/
noncomputable def starGraphNeComponentIso {V : Type*} [Fintype V] {r w : V} (hw : w ≠ r)
    (C : ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).ConnectedComponent) :
    C.toSimpleGraph ≃g SimpleGraph.starGraph
      (⟨0, Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩)⟩ :
        Fin (Fintype.card V - 1)) :=
  let decV : DecidableEq V := Classical.decEq V
  let _ : Fintype ↥({w}ᶜ : Set V) := Subtype.fintype _
  let eCompl : ↥({w}ᶜ : Set V) ≃ ↥(Finset.univ.erase w) :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let hcard : Fintype.card ↥({w}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_congr eCompl, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ]
  let _ : NeZero (Fintype.card ↥({w}ᶜ : Set V)) :=
    ⟨by rw [hcard]; exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩))⟩
  let isoUniv : C.toSimpleGraph ≃g (SimpleGraph.starGraph r).induce ({w}ᶜ : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ x.1
          invFun := fun y ↦ ⟨y, by
            have hconn : ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).Connected := by
              rw [induce_compl_starGraph_ne hw]; exact SimpleGraph.connected_starGraph _
            change ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).connectedComponentMk y = C
            rw [← C.out_eq]; exact ConnectedComponent.sound (hconn y C.out)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by intro _ _; rfl }
  let isoStar : (SimpleGraph.starGraph r).induce ({w}ᶜ : Set V) ≃g
      SimpleGraph.starGraph (⟨r, hw.symm⟩ : ↥({w}ᶜ : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro _ _; rw [induce_compl_starGraph_ne hw]; rfl }
  let isoCast : SimpleGraph.starGraph (0 : Fin (Fintype.card ↥({w}ᶜ : Set V))) ≃g
      SimpleGraph.starGraph (⟨0, Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩)⟩ :
        Fin (Fintype.card V - 1)) :=
    { toEquiv := finCongr hcard
      map_rel_iff' := by intro _ _; simp only [SimpleGraph.starGraph_adj, ne_eq, Fin.ext_iff]; rfl }
  (isoUniv.trans isoStar).trans ((starGraphIsoFin ⟨r, hw.symm⟩).trans isoCast)

/-! ### 2. Strong recursion on finite trees and uniform conditioning -/

/-- Strong recursion on finite trees by vertex cardinality, with values in `α`. -/
noncomputable def treeRecGen {α : Type v}
    (step : ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → α) → α)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) : α :=
  (Nat.strongRecOn (motive := fun n ↦
    ∀ {W : Type u} [Fintype W] {U : SimpleGraph W}, Fintype.card W = n → U.IsTree → α)
    (Fintype.card V)
    (fun _ ih {_} _ {_} hcard hU ↦ step hU fun x C ↦
      let _ : Fintype ↥C := Fintype.ofFinite _
      ih (Fintype.card ↥C) (hcard ▸ card_connectedComponent_induce_compl_lt x C) rfl
        (hU.isAcyclic.induce _ |>.isTree_connectedComponent C))) rfl hT

/-- Unfolding equation for `treeRecGen`. -/
theorem treeRecGen_eq {α : Type v}
    (step : ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → α) → α)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    treeRecGen step hT = step hT fun _ C ↦
      let _ : Fintype ↥C := Fintype.ofFinite _
      treeRecGen step (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) := by
  dsimp only [treeRecGen, Nat.strongRecOn]
  rw [WellFounded.fix_eq]

/-- Cross-universe graph-isomorphism invariance of `treeRecGen`. -/
theorem treeRecGen_iso {α : Type v}
    (step₁ : ∀ {V : Type u₁} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → α) → α)
    (step₂ : ∀ {V : Type u₂} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → α) → α)
    (hstep : ∀ {W₁ : Type u₁} {W₂ : Type u₂} [Fintype W₁] [Fintype W₂]
      {U₁ : SimpleGraph W₁} {U₂ : SimpleGraph W₂} (hU₁ : U₁.IsTree) (hU₂ : U₂.IsTree)
      (φ : U₁ ≃g U₂)
      (f₁ : ∀ x : W₁, (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent → α)
      (f₂ : ∀ x : W₂, (SimpleGraph.induce ({x}ᶜ : Set W₂) U₂).ConnectedComponent → α),
      (∀ x C, f₁ x C = f₂ (φ x) ((induceComplIso φ x).connectedComponentEquiv C)) →
      step₁ hU₁ f₁ = step₂ hU₂ f₂)
    {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : treeRecGen step₁ hT₁ = treeRecGen step₂ hT₂ := by
  suffices h : ∀ n : ℕ, ∀ {W₁ : Type u₁} {W₂ : Type u₂} [Fintype W₁] [Fintype W₂]
      {U₁ : SimpleGraph W₁} {U₂ : SimpleGraph W₂},
      Fintype.card W₁ = n → U₁.IsTree → U₂.IsTree → U₁ ≃g U₂ →
      ∀ (hU₁ : U₁.IsTree) (hU₂ : U₂.IsTree), treeRecGen step₁ hU₁ = treeRecGen step₂ hU₂ from
    h (Fintype.card V₁) rfl hT₁ hT₂ e hT₁ hT₂
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    intro W₁ W₂ _ _ U₁ U₂ hcard _ _ φ hU₁ hU₂
    rw [treeRecGen_eq, treeRecGen_eq]
    refine hstep (W₁ := W₁) (W₂ := W₂) (U₁ := U₁) (U₂ := U₂) hU₁ hU₂ φ _ _ fun x C ↦ ?_
    let _ : Fintype ↥C := Fintype.ofFinite _
    let D := (induceComplIso φ x).connectedComponentEquiv C
    let _ : Fintype ↥D := Fintype.ofFinite _
    exact ih (Fintype.card ↥C) (hcard ▸ card_connectedComponent_induce_compl_lt x C) rfl
      (hU₁.isAcyclic.induce _ |>.isTree_connectedComponent C)
      (hU₂.isAcyclic.induce _ |>.isTree_connectedComponent D)
      (connectedComponentIsoOfIso (induceComplIso φ x) C) _ _

/-- Well-founded strong recursion on finite trees by vertex cardinality. -/
noncomputable def treeRec
    (step : ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ) → ℝ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) : ℝ :=
  treeRecGen step hT

/-- Unfolding equation for `treeRec`. -/
theorem treeRec_eq
    (step : ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ) → ℝ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    treeRec step hT = step hT fun _ C ↦
      let _ : Fintype ↥C := Fintype.ofFinite _
      treeRec step (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) :=
  treeRecGen_eq step hT

/-- Cross-universe graph-isomorphism invariance of `treeRec`. -/
theorem treeRec_iso
    (step₁ : ∀ {V : Type u₁} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ) → ℝ)
    (step₂ : ∀ {V : Type u₂} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      (∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ) → ℝ)
    (hstep : ∀ {W₁ : Type u₁} {W₂ : Type u₂} [Fintype W₁] [Fintype W₂]
      {U₁ : SimpleGraph W₁} {U₂ : SimpleGraph W₂} (hU₁ : U₁.IsTree) (hU₂ : U₂.IsTree)
      (φ : U₁ ≃g U₂)
      (f₁ : ∀ x : W₁, (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent → ℝ)
      (f₂ : ∀ x : W₂, (SimpleGraph.induce ({x}ᶜ : Set W₂) U₂).ConnectedComponent → ℝ),
      (∀ x C, f₁ x C = f₂ (φ x) ((induceComplIso φ x).connectedComponentEquiv C)) →
      step₁ hU₁ f₁ = step₂ hU₂ f₂)
    {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : treeRec step₁ hT₁ = treeRec step₂ hT₂ :=
  treeRecGen_iso step₁ step₂ hstep hT₁ hT₂ e

/-- Conditioning decomposition of the expectation under `ProbabilityTheory.uniformPMF V` around
a vertex `x`. -/
theorem uniformOfFintype_expectation_split_vertex {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (x : V) (g : V → ℝ)
    [Fintype (G.induce ({x}ᶜ : Set V)).ConnectedComponent]
    [∀ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, Fintype ↥C] :
    ∑ m : V, (ProbabilityTheory.uniformPMF V m).toReal * g m = (Fintype.card V : ℝ)⁻¹ * g x +
      ∑ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) *
          ∑ m : ↥C, (ProbabilityTheory.uniformPMF ↥C m).toReal * g m.1.1 := by
  classical
  let _ : Fintype ↥({x}ᶜ : Set V) := Subtype.fintype _
  have htoReal : ∀ m : V, (ProbabilityTheory.uniformPMF V m).toReal = (Fintype.card V : ℝ)⁻¹ :=
    fun m ↦ ProbabilityTheory.toReal_uniformPMF_apply m
  simp_rw [htoReal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  congr 1
  let eCompl : ↥({x}ᶜ : Set V) ≃ ↥(Finset.univ.erase x) :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h1 : ∑ m ∈ Finset.univ.erase x, (Fintype.card V : ℝ)⁻¹ * g m =
      ∑ y : ↥({x}ᶜ : Set V), (Fintype.card V : ℝ)⁻¹ * g y.1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase x)]
    exact (Equiv.sum_comp eCompl fun y : ↥(Finset.univ.erase x) ↦
      (Fintype.card V : ℝ)⁻¹ * g y.1).symm
  have h2 : ∑ y : ↥({x}ᶜ : Set V), (Fintype.card V : ℝ)⁻¹ * g y.1 =
      ∑ p : Σ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, ↥C,
        (Fintype.card V : ℝ)⁻¹ * g p.2.1.1 :=
    Fintype.sum_equiv
      (SimpleGraph.verticesEquivSigmaConnectedComponent (G.induce ({x}ᶜ : Set V)))
      (fun y : ↥({x}ᶜ : Set V) ↦ (Fintype.card V : ℝ)⁻¹ * g y.1)
      (fun p : Σ C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, ↥C ↦
        (Fintype.card V : ℝ)⁻¹ * g p.2.1.1)
      (fun _ ↦ rfl)
  rw [h1, h2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hCpos : (Fintype.card ↥C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmReal : (ProbabilityTheory.uniformPMF ↥C m).toReal = (Fintype.card ↥C : ℝ)⁻¹ :=
    ProbabilityTheory.toReal_uniformPMF_apply m
  rw [hmReal, ← mul_assoc]
  congr 1
  field_simp

private def connectedComponentSumLeftIso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} (hG₁ : G₁.Preconnected) (G₂ : SimpleGraph V₂) (v₀ : V₁) :
    ((G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀)).toSimpleGraph ≃g G₁ where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl a => a
        | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
      invFun := fun a ↦ ⟨Sum.inl a, ConnectedComponent.sound
        ((hG₁ a v₀).map SimpleGraph.Embedding.sumInl.toHom)⟩
      left_inv := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl _ => rfl
        | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨a₁ | b₁, h₁⟩ ⟨a₂ | b₂, h₂⟩
    · exact @SimpleGraph.sum_adj_inl V₁ V₂ G₁ G₂ a₁ a₂
    · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₂
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₂).symm))
    · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₁
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm))
    · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₁
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm))

/-- Expected continuation value when guessing vertex `x` in tree `T`, weighted by component
sizes. -/
noncomputable def moveProbOf
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (x : V) : ℝ :=
  @Finset.sum (T.induce ({x}ᶜ : Set V)).ConnectedComponent ℝ _
    (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
      ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card V : ℝ)) *
        @g ↥C (Fintype.ofFinite _) _
          (@SimpleGraph.IsAcyclic.isTree_connectedComponent _ _
            (hT.isAcyclic.induce ({x}ᶜ : Set V)) C)

/-- Definitional formula for `moveProbOf`. -/
theorem moveProbOf_def
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (x : V) :
    moveProbOf g hT x =
      @Finset.sum (T.induce ({x}ᶜ : Set V)).ConnectedComponent ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
          ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card V : ℝ)) *
            @g ↥C (Fintype.ofFinite _) _
              (@SimpleGraph.IsAcyclic.isTree_connectedComponent _ _
                (hT.isAcyclic.induce ({x}ᶜ : Set V)) C) := rfl

/-- Rewriting lemma for `moveProbOf` with arbitrary `Fintype` instances. -/
theorem moveProbOf_eq
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    [instCC : Fintype (T.induce ({x}ᶜ : Set V)).ConnectedComponent]
    [instSupp : ∀ {C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent}, Fintype ↥C] :
    moveProbOf g hT x = ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
      ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) *
        g (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) := by
  unfold moveProbOf
  have hcc : Fintype.ofFinite (T.induce ({x}ᶜ : Set V)).ConnectedComponent = instCC :=
    Subsingleton.elim _ _
  rw [hcc]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hinst : Fintype.ofFinite ↥C = @instSupp C := Subsingleton.elim _ _
  rw [hinst]

/-- Nonnegativity of `moveProbOf` when branch values are nonnegative. -/
lemma moveProbOf_nonneg_of
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    (hg : ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
      0 ≤ g (hT.isAcyclic.induce _ |>.isTree_connectedComponent C)) :
    0 ≤ moveProbOf g hT x := by
  classical
  rw [moveProbOf_eq]
  exact Finset.sum_nonneg fun C _ ↦ mul_nonneg (by positivity) (hg C)

/-- Upper bound `(|V| - 1) / |V|` on `moveProbOf` when branch values are at most `1`. -/
lemma moveProbOf_le_pred_div_of
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    (hg : ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
      g (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤ 1) :
    moveProbOf g hT x ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  rw [moveProbOf_eq]
  calc ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) *
          g (hT.isAcyclic.induce _ |>.isTree_connectedComponent C)
      ≤ ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
          ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) * 1 :=
        Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left (hg C) (by positivity)
    _ = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
        simp_rw [mul_one, ← Finset.sum_div, ← Nat.cast_sum,
          sum_card_connectedComponent_induce_compl x,
          Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩), Nat.cast_one]

/-- Component-sum invariance under graph isomorphism. -/
lemma sum_connectedComponent_iso_congr
    {W₁ : Type u₁} {W₂ : Type u₂} [Fintype W₁] [Fintype W₂]
    {U₁ : SimpleGraph W₁} {U₂ : SimpleGraph W₂} (φ : U₁ ≃g U₂) (x : W₁)
    (g₁ : (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent → ℝ)
    (g₂ : (SimpleGraph.induce ({φ x}ᶜ : Set W₂) U₂).ConnectedComponent → ℝ)
    (hg : ∀ C, g₁ C = g₂ ((induceComplIso φ x).connectedComponentEquiv C))
    [Fintype (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent]
    [∀ C : (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent, Fintype ↥C]
    [Fintype (SimpleGraph.induce ({φ x}ᶜ : Set W₂) U₂).ConnectedComponent]
    [∀ D : (SimpleGraph.induce ({φ x}ᶜ : Set W₂) U₂).ConnectedComponent, Fintype ↥D] :
    (∑ C : (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent,
      ((Fintype.card ↥C : ℝ) / (Fintype.card W₁ : ℝ)) * g₁ C) =
    (∑ D : (SimpleGraph.induce ({φ x}ᶜ : Set W₂) U₂).ConnectedComponent,
      ((Fintype.card ↥D : ℝ) / (Fintype.card W₂ : ℝ)) * g₂ D) := by
  classical
  let ψ := (induceComplIso φ x).connectedComponentEquiv
  have hcardW : Fintype.card W₂ = Fintype.card W₁ := Fintype.card_congr φ.toEquiv.symm
  rw [← Equiv.sum_comp ψ.symm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  obtain ⟨C, rfl⟩ := ψ.surjective D
  simp only [Equiv.symm_apply_apply]
  have hcardC : Fintype.card ↥(ψ C) = Fintype.card ↥C :=
    (Fintype.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp
      (induceComplIso φ x) C)).symm
  rw [hcardC, hcardW, hg C]

/-- Equivariance of `moveProbOf` under graph isomorphism. -/
lemma moveProbOf_iso
    (g₁ : ∀ {W : Type u₁} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (g₂ : ∀ {W : Type u₂} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (hg : ∀ {W₁ : Type u₁} {W₂ : Type u₂} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g₁ hK₁ = g₂ hK₂)
    {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) (x : V₁) : moveProbOf g₁ hT₁ x = moveProbOf g₂ hT₂ (e x) := by
  classical
  rw [moveProbOf_eq, moveProbOf_eq]
  exact sum_connectedComponent_iso_congr e x _ _ fun C ↦
    hg _ _ (connectedComponentIsoOfIso (induceComplIso e x) C)

/-- Summing a function over connected components weighted by component sizes equals summing over
vertices. -/
lemma sum_cc_mul_card {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : H.ConnectedComponent → ℝ) [Fintype H.ConnectedComponent]
    [∀ C : H.ConnectedComponent, Fintype ↥C] :
    ∑ C : H.ConnectedComponent, (Fintype.card ↥C : ℝ) * f C =
      ∑ w : W, f (H.connectedComponentMk w) := by
  classical
  have hconst : ∀ C : H.ConnectedComponent,
      (Fintype.card ↥C : ℝ) * f C = ∑ _w : ↥C, f C := fun C ↦ by simp [nsmul_eq_mul]
  simp_rw [hconst, ← Fintype.sum_sigma (f := fun p : Σ C : H.ConnectedComponent, ↥C ↦ f p.1)]
  exact (Equiv.sum_comp H.verticesEquivSigmaConnectedComponent
    (fun p : Σ C : H.ConnectedComponent, ↥C ↦ f p.1)).symm

private def sumInlCCIso {W V₁ V₂ : Type} {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₁ : G₁.Preconnected) (ψ : H ≃g G₁ ⊕g G₂) (i : V₁) :
    ((H.connectedComponentMk (ψ.symm (Sum.inl i))).toSimpleGraph) ≃g G₁ :=
  have hmk : ψ.connectedComponentEquiv (H.connectedComponentMk (ψ.symm (Sum.inl i))) =
      (G₁ ⊕g G₂).connectedComponentMk (Sum.inl i) := by
    classical
    change (H.connectedComponentMk (ψ.symm (Sum.inl i))).map ψ.toHom = _
    rw [ConnectedComponent.map_mk]
    simp
  let isoEq : (ψ.connectedComponentEquiv _).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (Sum.inl i)).toSimpleGraph :=
    { toEquiv :=
        { toFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk ▸ ha⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk.symm ▸ ha⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by intro _ _; rfl }
  ((connectedComponentIsoOfIso ψ _).trans isoEq).trans (connectedComponentSumLeftIso hG₁ G₂ i)

private lemma sum_fin_pathGraph_branch {W V₂ : Type} {H : SimpleGraph W}
    [instSupp : ∀ C : H.ConnectedComponent, Fintype ↥C]
    (hA : H.IsAcyclic) (k : ℕ) {G₂ : SimpleGraph V₂} (ψ : H ≃g SimpleGraph.pathGraph k ⊕g G₂)
    (g : ∀ {U : Type} [Fintype U] {K : SimpleGraph U}, K.IsTree → ℝ)
    (hg : ∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
      {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g hK₁ = g hK₂) :
    (∑ i : Fin k,
      @g ↥(H.connectedComponentMk (ψ.symm (Sum.inl i)))
        (instSupp (H.connectedComponentMk (ψ.symm (Sum.inl i)))) _
        (hA.isTree_connectedComponent (H.connectedComponentMk (ψ.symm (Sum.inl i))))) =
      if hk : 0 < k then
        let _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
        (k : ℝ) * g (isTree_pathGraph k)
      else 0 := by
  by_cases hk : 0 < k
  · let _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
    have hterm : ∀ i : Fin k,
        @g ↥(H.connectedComponentMk (ψ.symm (Sum.inl i)))
          (instSupp (H.connectedComponentMk (ψ.symm (Sum.inl i)))) _
          (hA.isTree_connectedComponent (H.connectedComponentMk (ψ.symm (Sum.inl i)))) =
          g (isTree_pathGraph k) :=
      fun i ↦ hg _ _ (sumInlCCIso (SimpleGraph.preconnected_pathGraph k) ψ i)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    rfl
  · split_ifs
    exact Finset.sum_eq_zero fun i _ ↦ absurd (Nat.zero_lt_of_lt i.isLt) hk

/-- Path-graph vertex deletion formula for any graph-isomorphism-invariant tree functional. -/
lemma moveProbOf_pathGraph
    (g : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (hg : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g hK₁ = g hK₂)
    (n : ℕ) [NeZero n] (x : Fin n) :
    moveProbOf g (isTree_pathGraph n) x =
      (if hx : 0 < x.val then
        let _ : NeZero x.val := ⟨Nat.pos_iff_ne_zero.mp hx⟩
        ((x.val : ℝ) / (n : ℝ)) * g (isTree_pathGraph x.val)
      else 0) +
      (if hy : 0 < n - 1 - x.val then
        let _ : NeZero (n - 1 - x.val) := ⟨Nat.pos_iff_ne_zero.mp hy⟩
        (((n - 1 - x.val : ℕ) : ℝ) / (n : ℝ)) * g (isTree_pathGraph (n - 1 - x.val))
      else 0) := by
  classical
  rw [moveProbOf_eq]
  simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_cc_mul_card]
  let φ := pathGraphInduceComplIso n x
  have hA := (isTree_pathGraph n).isAcyclic.induce ({x}ᶜ : Set (Fin n))
  rw [← Equiv.sum_comp φ.toEquiv.symm, Fintype.sum_sum_type]
  rw [Fintype.card_fin, mul_add]
  congr 1
  · trans (n : ℝ)⁻¹ * (if hx : 0 < x.val then
        let _ : NeZero x.val := ⟨Nat.pos_iff_ne_zero.mp hx⟩
        (x.val : ℝ) * g (isTree_pathGraph x.val)
      else 0)
    · congr 1
      exact sum_fin_pathGraph_branch hA x.val φ g hg
    · split_ifs <;> ring
  · trans (n : ℝ)⁻¹ * (if hy : 0 < n - 1 - x.val then
        let _ : NeZero (n - 1 - x.val) := ⟨Nat.pos_iff_ne_zero.mp hy⟩
        ((n - 1 - x.val : ℕ) : ℝ) * g (isTree_pathGraph (n - 1 - x.val))
      else 0)
    · congr 1
      exact sum_fin_pathGraph_branch hA (n - 1 - x.val) (φ.trans SimpleGraph.Iso.sumComm) g hg
    · split_ifs <;> ring

/-- Star-center deletion formula for any graph-isomorphism-invariant tree functional. -/
lemma moveProbOf_starGraph_center
    {g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ}
    {g₀ : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ}
    (hg : ∀ {W : Type u} {W' : Type} [Fintype W] [Fintype W']
      {K : SimpleGraph W} {K' : SimpleGraph W'} (hK : K.IsTree) (hK' : K'.IsTree),
      K ≃g K' → g hK = g₀ hK')
    {V : Type u} [Fintype V] (r : V) :
    moveProbOf g (SimpleGraph.isTree_starGraph r) r =
      (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) *
        g₀ (SimpleGraph.isTree_starGraph (0 : Fin 1)) := by
  classical
  rw [moveProbOf_eq]
  have hterm : ∀ C : ((SimpleGraph.starGraph r).induce ({r}ᶜ : Set V)).ConnectedComponent,
      g (((SimpleGraph.isTree_starGraph r).isAcyclic.induce _).isTree_connectedComponent C) =
        g₀ (SimpleGraph.isTree_starGraph (0 : Fin 1)) :=
    fun C ↦ hg _ _ (starGraphCenterComponentIso r C)
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
    sum_card_connectedComponent_induce_compl r,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]

/-- Star-leaf deletion formula for any graph-isomorphism-invariant tree functional. -/
lemma moveProbOf_starGraph_ne
    {g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ}
    {g₀ : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ}
    (hg : ∀ {W : Type u} {W' : Type} [Fintype W] [Fintype W']
      {K : SimpleGraph W} {K' : SimpleGraph W'} (hK : K.IsTree) (hK' : K'.IsTree),
      K ≃g K' → g hK = g₀ hK')
    {V : Type u} [Fintype V] {r w : V} (hw : w ≠ r) :
    moveProbOf g (SimpleGraph.isTree_starGraph r) w =
      (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) *
        g₀ (SimpleGraph.isTree_starGraph
          (⟨0, Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩)⟩ :
            Fin (Fintype.card V - 1))) := by
  classical
  rw [moveProbOf_eq]
  have hconn : ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).Connected := by
    rw [induce_compl_starGraph_ne hw]
    exact SimpleGraph.connected_starGraph _
  let C₀ : ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).ConnectedComponent :=
    ((SimpleGraph.starGraph r).induce ({w}ᶜ : Set V)).connectedComponentMk ⟨r, hw.symm⟩
  rw [Fintype.sum_eq_single C₀
    (fun C hC ↦ False.elim (hC (C.ind fun y ↦ ConnectedComponent.sound (hconn y ⟨r, hw.symm⟩))))]
  have hiso := starGraphNeComponentIso hw C₀
  have hcardC : Fintype.card ↥C₀ = Fintype.card V - 1 :=
    (Fintype.card_congr hiso.toEquiv).trans (Fintype.card_fin _)
  rw [hcardC, hg _ _ hiso]

/-- Equality characterization for positively weighted finite sums bounded above termwise. -/
lemma sum_pos_mul_eq_iff {ι : Type*} [Fintype ι] {w f g : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfg : ∀ i, f i ≤ g i) :
    ∑ i, w i * f i = ∑ i, w i * g i ↔ ∀ i, f i = g i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i _ ↦ by rw [h i]⟩
  have hzero : ∑ j : ι, w j * (g j - f j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (le_of_lt (hw j)) (sub_nonneg.mpr (hfg j))).mp hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hwi | hdiff
  · exact False.elim ((ne_of_gt (hw i)) hwi)
  · exact (sub_eq_zero.mp hdiff).symm

/-- Equality characterization for `PMF` expectations bounded above by `M`. -/
lemma pmf_sum_mul_eq_iff {α : Type*} [Fintype α] (p : PMF α)
    {f : α → ℝ} {M : ℝ} (hf : ∀ x, f x ≤ M) :
    ∑ x, (p x).toReal * f x = M ↔ ∀ x ∈ p.support, f x = M := by
  have hM : ∑ x : α, (p x).toReal * M = M := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hiff : ∑ x : α, (p x).toReal * f x = M ↔ ∑ x : α, (p x).toReal * (M - f x) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hM, sub_eq_zero, eq_comm]
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hf x))]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have hpx : (p x).toReal ≠ 0 := fun h0 ↦ by
      rw [ENNReal.toReal_eq_zero_iff] at h0
      exact h0.elim hx (p.apply_ne_top x)
    rcases mul_eq_zero.mp (h x (Finset.mem_univ x)) with h0 | hdiff
    · exact False.elim (hpx h0)
    · exact (sub_eq_zero.mp hdiff).symm
  · by_cases hx : x ∈ p.support
    · simp [h x hx]
    · have hp0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [hp0]

end Papers.arxiv_2411_10502
