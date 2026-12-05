module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Mednykh, I. A. Mednykh, G. K.
   Sokolova, "One can hear a discrete rectangular torus", arXiv:2411.18120 (v1),
   https://arxiv.org/abs/2411.18120v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CartesianProduct.Basic
public import PaperLib.Combinatorics.Graph.CartesianProduct.Indexed
public import PaperLib.Combinatorics.Graph.CartesianProduct.PrimeFactorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Cyclic Multigraphs `C_m` and Primeness Outside `m = 4`

Formalization of the cyclic multigraph carrier `C_m` (`m ≥ 2`) and its structural, degree,
simple-graph bridge, and Cartesian primeness properties from Sections 2.4–2.5 of
A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova,
"One can hear a discrete rectangular torus" (`arXiv:2411.18120v1`):

1. **Cyclic multigraphs `cycleMultigraph m` (`m ≥ 2`)**:
   - The `2`-regular cyclic multigraph `C_m` on `Fin m` with `m` edges `{i, i + 1}` (which is the
     simple `m`-cycle `SimpleGraph.cycleGraph m` for `m ≥ 3` via `cycleMultigraphIsoSimpleCycle`,
     and the `2`-vertex `2`-edge cyclic multigraph for `m = 2`).
   - Looplessness (`loopless_cycleMultigraph`), connectedness (`connected_cycleMultigraph`),
     `2`-regularity (`degree_cycleMultigraph`), `C₄ ≃g K₂ □ K₂` (`cycleMultigraphFourIso`),
     primeness of `C_m` for every `m ≥ 2` with `m ≠ 4` (`isPrime_cycleMultigraph`), and
     non-primeness of `C₄` (`not_isPrime_cycleMultigraph_four`).

## Main declarations

* `Papers.arxiv_2411_18120.cycleNext`,
  `Papers.arxiv_2411_18120.cycleMultigraph`,
  `Papers.arxiv_2411_18120.loopless_cycleMultigraph`,
  `Papers.arxiv_2411_18120.connected_cycleMultigraph`,
  `Papers.arxiv_2411_18120.degree_cycleMultigraph`,
  `Papers.arxiv_2411_18120.cycleMultigraphFourIso`,
  `Papers.arxiv_2411_18120.isPrime_cycleMultigraph`,
  `Papers.arxiv_2411_18120.not_isPrime_cycleMultigraph_four`,
  `Papers.arxiv_2411_18120.cycleMultigraphIsoSimpleCycle`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2411_18120

/-- Successor vertex `(e + 1) mod m` on `Fin m` without requiring `[NeZero m]`. -/
def cycleNext {m : ℕ} (e : Fin m) : Fin m :=
  ⟨(e.val + 1) % m, Nat.mod_lt _ e.pos⟩

@[simp] theorem cycleNext_val {m : ℕ} (e : Fin m) :
    (cycleNext e).val = (e.val + 1) % m := rfl

theorem cycleNext_eq_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (e : Fin m) :
    cycleNext e = e + 1 := by
  ext
  simp [cycleNext, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- The cyclic multigraph `C_m` on `Fin m` whose `m` edges link `e` and `e + 1` for each
`e : Fin m`. For `m ≥ 3` this is isomorphic to `Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)`,
and for `m = 2` it is the `2`-vertex `2`-edge cyclic multigraph (every vertex has valency `2`). -/
def cycleMultigraph (m : ℕ) : Graph (Fin m) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = cycleNext e) ∨ (x = cycleNext e ∧ y = e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h2 with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl (hx.trans hv.symm)
    · exact Or.inr (hx.trans hw.symm)
    · exact Or.inr (hx.trans hw.symm)
    · exact Or.inl (hx.trans hv.symm)
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e, cycleNext e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Definitional unfolding of `cycleMultigraph`. -/
theorem cycleMultigraph_def (m : ℕ) :
    cycleMultigraph m =
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦ (x = e ∧ y = cycleNext e) ∨ (x = cycleNext e ∧ y = e)
        isLink_symm := (cycleMultigraph m).isLink_symm
        eq_or_eq_of_isLink_of_isLink := (cycleMultigraph m).eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := (cycleMultigraph m).edge_mem_iff_exists_isLink
        left_mem_of_isLink := (cycleMultigraph m).left_mem_of_isLink } := rfl

@[simp] theorem cycleMultigraph_vertexSet (m : ℕ) :
    V(cycleMultigraph m) = (Set.univ : Set (Fin m)) := rfl

@[simp] theorem cycleMultigraph_edgeSet (m : ℕ) :
    E(cycleMultigraph m) = (Set.univ : Set (Fin m)) := rfl

@[simp] theorem cycleMultigraph_isLink (m : ℕ) (e x y : Fin m) :
    (cycleMultigraph m).IsLink e x y ↔
      (x = e ∧ y = cycleNext e) ∨ (x = cycleNext e ∧ y = e) :=
  Iff.rfl

/-- Canonical `Fintype` instance on `V(cycleMultigraph m)`. -/
instance instFintypeVertexSetCycleMultigraph (m : ℕ) : Fintype V(cycleMultigraph m) :=
  Fintype.ofEquiv (Fin m)
    { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Canonical `Fintype` instance on `E(cycleMultigraph m)`. -/
instance instFintypeEdgeSetCycleMultigraph (m : ℕ) : Fintype E(cycleMultigraph m) :=
  Fintype.ofEquiv (Fin m)
    { toFun := fun e ↦ ⟨e, Set.mem_univ e⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The cyclic multigraph `cycleMultigraph m` has `m` vertices. -/
theorem card_vertexSet_cycleMultigraph (m : ℕ) :
    Nat.card V(cycleMultigraph m) = m := by
  rw [Nat.card_coe_set_eq, cycleMultigraph_vertexSet, Set.ncard_univ, Nat.card_fin]

/-- The cyclic multigraph `cycleMultigraph m` has `Fintype.card = m`. -/
theorem fintype_card_vertexSet_cycleMultigraph (m : ℕ) :
    Fintype.card V(cycleMultigraph m) = m := by
  rw [← Nat.card_eq_fintype_card, card_vertexSet_cycleMultigraph]

/-- The cyclic multigraph `cycleMultigraph m` has `m` edges. -/
theorem card_edgeSet_cycleMultigraph (m : ℕ) :
    Nat.card E(cycleMultigraph m) = m := by
  rw [Nat.card_coe_set_eq, cycleMultigraph_edgeSet, Set.ncard_univ, Nat.card_fin]

private lemma cycleNext_ne_self {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : cycleNext x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycleNext_val] at hv
  have hx := x.isLt
  by_cases hlast : x.val + 1 = m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- For every `m ≥ 2`, `cycleMultigraph m` is loopless. -/
theorem loopless_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleMultigraph m).Loopless := by
  refine ⟨?_⟩
  rintro e x (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact cycleNext_ne_self hm e (h2.symm.trans h1)
  · exact cycleNext_ne_self hm e (h1.symm.trans h2)

/-- For every `m ≥ 2`, `cycleMultigraph m` is connected. -/
theorem connected_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleMultigraph m).Connected := by
  let pt : ℕ → Fin m := fun k ↦ ⟨k % m, Nat.mod_lt k (by omega)⟩
  have hreach : ∀ k : ℕ, (cycleMultigraph m).Reachable (pt 0) (pt k) := by
    intro k
    induction k with
    | zero => exact Graph.Reachable.refl (G := cycleMultigraph m) (Set.mem_univ (pt 0))
    | succ k ih =>
      have hadj : (cycleMultigraph m).IsLink (pt k) (pt k) (pt (k + 1)) :=
        Or.inl ⟨rfl, by ext; simp [pt, cycleNext, Nat.add_mod]⟩
      exact ih.trans hadj.reachable
  rw [Graph.connected_iff_toSimpleGraph_connected]
  have : Nonempty V(cycleMultigraph m) := ⟨⟨pt 0, Set.mem_univ _⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hx : (cycleMultigraph m).Reachable (pt 0) x.1 := by
    simpa [pt, Nat.mod_eq_of_lt x.1.isLt] using hreach x.1.val
  have hy : (cycleMultigraph m).Reachable (pt 0) y.1 := by
    simpa [pt, Nat.mod_eq_of_lt y.1.isLt] using hreach y.1.val
  exact (hx.symm.trans hy).toSimpleGraph_reachable

private lemma degree_eq_ncard_incidenceSet_of_loopless {α β : Type*} (G : Graph α β)
    [Finite E(G)] [G.Loopless] (x : α) :
    G.degree x = (G.incidenceSet x).ncard := by
  have hloop : G.loopSet x = ∅ := by
    ext e; simp only [Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
    exact G.not_isLoopAt e x
  rw [G.degree_eq_ncard_add_ncard_of_finite x, hloop, Set.ncard_empty, add_zero]

/-- Every vertex of `cycleMultigraph m` (`m ≥ 2`) has valency `2`. -/
theorem degree_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) (v : Fin m) :
    (cycleMultigraph m).degree v = 2 := by
  have : NeZero m := ⟨by omega⟩
  have := loopless_cycleMultigraph hm
  rw [degree_eq_ncard_incidenceSet_of_loopless]
  have hinc : (cycleMultigraph m).incidenceSet v = {v, v - 1} := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, cycleMultigraph_isLink, cycleNext_eq_add_one hm,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
      · exact Or.inl h1.symm
      · exact Or.inr (eq_sub_of_add_eq h1.symm)
    · rintro (he | he)
      · rw [he]; exact ⟨v + 1, Or.inl ⟨rfl, rfl⟩⟩
      · rw [he]; exact ⟨v - 1, Or.inr ⟨(sub_add_cancel v 1).symm, rfl⟩⟩
  have hne : v ≠ v - 1 := by
    intro h
    have h1 : (1 : Fin m) = 0 := by simpa using sub_eq_zero.mpr h.symm
    have hv := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
  rw [hinc, Set.ncard_pair hne]

/-- For `m ≥ 3`, `cycleMultigraph m` is simple (no loops and no parallel edges). -/
theorem simple_cycleMultigraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleMultigraph m).Simple := by
  let _ : NeZero m := ⟨by omega⟩
  have _ := loopless_cycleMultigraph (by omega : 2 ≤ m)
  refine ⟨fun {e₁ e₂ x y} h₁ h₂ ↦ ?_⟩
  simp only [cycleMultigraph_isLink, cycleNext_eq_add_one (by omega : 2 ≤ m)] at h₁ h₂
  rcases h₁ with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases h₂ with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · exact hx1.symm.trans hx2
  · exfalso
    have hstep : (e₂ + 1) + 1 = e₂ := by rw [← hx2, hx1, ← hy1, hy2]
    have hv := congrArg Fin.val hstep
    have he2 := e₂.isLt
    simp only [Fin.val_add, Nat.mod_add_mod, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
    by_cases hlt : e₂.val + 1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · exfalso
    have hstep : (e₁ + 1) + 1 = e₁ := by rw [← hx1, hx2, ← hy2, hy1]
    have hv := congrArg Fin.val hstep
    have he1 := e₁.isLt
    simp only [Fin.val_add, Nat.mod_add_mod, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
    by_cases hlt : e₁.val + 1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · exact hy1.symm.trans hy2

/-- Bridge to Mathlib's `SimpleGraph.cycleGraph m` for `m ≥ 3`:
`cycleMultigraph m ≃g Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)`. -/
noncomputable def cycleMultigraphIsoSimpleCycle {m : ℕ} (hm : 3 ≤ m) :
    cycleMultigraph m ≃g Graph.ofSimpleGraph (SimpleGraph.cycleGraph m) := by
  let _ : NeZero m := ⟨by omega⟩
  have _ := simple_cycleMultigraph hm
  refine Graph.isoOfSimpleVertexEquiv _ _
    { toFun := fun x ↦ ⟨x.1, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨y.1, Set.mem_univ _⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl } ?_
  rintro ⟨u, _⟩ ⟨v, _⟩
  dsimp only
  rw [Graph.ofSimpleGraph_adj_iff, Graph.Adj]
  simp only [cycleMultigraph_isLink, cycleNext_eq_add_one (by omega : 2 ≤ m)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  constructor
  · rintro (h | h)
    · exact ⟨v, Or.inr ⟨sub_eq_iff_eq_add'.mp h, rfl⟩⟩
    · exact ⟨u, Or.inl ⟨rfl, sub_eq_iff_eq_add'.mp h⟩⟩
  · rintro ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inr (add_sub_cancel_left _ 1)
    · exact Or.inl (add_sub_cancel_left _ 1)

private lemma sym2_fin2_eq_of_adj {a b : Fin 2} (h : (⊤ : SimpleGraph (Fin 2)).Adj a b) :
    s(a, b) = s((0 : Fin 2), 1) := by
  fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

private lemma mem_k2_edgeSet_01 :
    s((0 : Fin 2), 1) ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) := by
  rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.edgeSet_top]
  decide

private lemma cycleFour_isLink_boxProd_iff (e x y : Fin 4) :
    (cycleMultigraph 4).IsLink e x y ↔
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) □
        Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsLink
        (match e with
          | 0 => .inl (s(0, 1), 0)
          | 1 => .inr (1, s(0, 1))
          | 2 => .inl (s(0, 1), 1)
          | 3 => .inr (0, s(0, 1)))
        (match x with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1))
        (match y with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)) := by
  fin_cases e <;> fin_cases x <;> fin_cases y <;>
    simp only [Graph.boxProd_isLink_inl, Graph.boxProd_isLink_inr, Graph.ofSimpleGraph_isLink,
      Graph.vertexSet_ofSimpleGraph, Set.mem_univ, Sym2.eq_iff, Fin.mk.injEq,
      cycleMultigraph_isLink, cycleNext, and_true, true_and] <;>
    decide

/-- Canonical isomorphism `C₄ ≃g K₂ □ K₂` between the `4`-cycle multigraph and the Cartesian box
product of two copies of `K₂`. -/
noncomputable def cycleMultigraphFourIso :
    cycleMultigraph 4 ≃g
      Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) □
        Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨match x.1 with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1),
          ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
      invFun := fun y ↦
        ⟨match y.1 with | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3,
          Set.mem_univ _⟩
      left_inv := by rintro ⟨x, _⟩; fin_cases x <;> rfl
      right_inv := by rintro ⟨⟨a, b⟩, _⟩; fin_cases a <;> fin_cases b <;> rfl }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨match e.1 with
          | 0 => .inl (s(0, 1), 0)
          | 1 => .inr (1, s(0, 1))
          | 2 => .inl (s(0, 1), 1)
          | 3 => .inr (0, s(0, 1)),
          by
            rcases e with ⟨e, _⟩
            fin_cases e
            · exact Or.inl ⟨(s(0, 1), 0), ⟨mem_k2_edgeSet_01, Set.mem_univ _⟩, rfl⟩
            · exact Or.inr ⟨(1, s(0, 1)), ⟨Set.mem_univ _, mem_k2_edgeSet_01⟩, rfl⟩
            · exact Or.inl ⟨(s(0, 1), 1), ⟨mem_k2_edgeSet_01, Set.mem_univ _⟩, rfl⟩
            · exact Or.inr ⟨(0, s(0, 1)), ⟨Set.mem_univ _, mem_k2_edgeSet_01⟩, rfl⟩⟩
      invFun := fun
        | ⟨.inl (_, 0), _⟩ => ⟨0, Set.mem_univ _⟩
        | ⟨.inr (1, _), _⟩ => ⟨1, Set.mem_univ _⟩
        | ⟨.inl (_, 1), _⟩ => ⟨2, Set.mem_univ _⟩
        | ⟨.inr (0, _), _⟩ => ⟨3, Set.mem_univ _⟩
      left_inv := by rintro ⟨e, _⟩; fin_cases e <;> rfl
      right_inv := by
        rintro ⟨⟨s, b⟩ | ⟨a, s⟩, hs⟩
        · obtain ⟨hs1, _⟩ := (Graph.mem_edgeSet_boxProd_inl _ _ _ _).mp hs
          rcases s with ⟨u, v⟩
          have huv : (⊤ : SimpleGraph (Fin 2)).Adj u v := hs1
          have hseq := sym2_fin2_eq_of_adj huv
          fin_cases b <;> exact Subtype.ext (congrArg Sum.inl (Prod.ext hseq.symm rfl))
        · obtain ⟨_, hs2⟩ := (Graph.mem_edgeSet_boxProd_inr _ _ _ _).mp hs
          rcases s with ⟨u, v⟩
          have huv : (⊤ : SimpleGraph (Fin 2)).Adj u v := hs2
          have hseq := sym2_fin2_eq_of_adj huv
          fin_cases a <;> exact Subtype.ext (congrArg Sum.inr (Prod.ext rfl hseq.symm)) }
  map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
    exact (cycleFour_isLink_boxProd_iff e x y).symm

private lemma one_le_degree_of_connected_two_le {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) (h2 : 2 ≤ Nat.card V(G))
    {x : α} (hx : x ∈ V(G)) : 1 ≤ G.degree x := by
  classical
  by_contra hlt
  have hdeg0 : G.degree x = 0 := by omega
  rw [G.degree_eq_zero_iff (G.finite_incidenceSet x)] at hdeg0
  have hsub : V(G).Subsingleton := by
    intro y hy z hz
    obtain ⟨-, ⟨w1⟩⟩ := Graph.reachable_def.mp (hconn.reachable hx hy)
    obtain ⟨-, ⟨w2⟩⟩ := Graph.reachable_def.mp (hconn.reachable hx hz)
    have hw1 : y = x := by
      cases w1 with
      | nil => rfl
      | cons _ hstep _ =>
        have hmem : _ ∈ G.incidenceSet x := hstep.inc_left
        rw [hdeg0] at hmem; exact False.elim hmem
    have hw2 : z = x := by
      cases w2 with
      | nil => rfl
      | cons _ hstep _ =>
        have hmem : _ ∈ G.incidenceSet x := hstep.inc_left
        rw [hdeg0] at hmem; exact False.elim hmem
    exact hw1.trans hw2.symm
  have hle1 : Nat.card V(G) ≤ 1 :=
    Nat.card_coe_set_eq V(G) ▸ Set.ncard_le_one_iff_subsingleton.mpr hsub
  omega

private lemma card_eq_two_of_connected_loopless_one_regular {α β : Type*} (G : Graph α β)
    [Finite E(G)] (hconn : G.Connected) [G.Loopless]
    (hreg : ∀ v ∈ V(G), G.degree v = 1) : Nat.card V(G) = 2 := by
  classical
  obtain ⟨u, hu⟩ := hconn.nonempty
  have hdegu : (G.incidenceSet u).ncard = 1 := by
    rw [← degree_eq_ncard_incidenceSet_of_loopless]; exact hreg u hu
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hdegu
  have heinc : G.Inc e u := by
    have : e ∈ G.incidenceSet u := by rw [he]; exact Set.mem_singleton e
    exact this
  obtain ⟨w, huw⟩ := heinc
  have hw : w ∈ V(G) := huw.right_mem
  have huw_ne : u ≠ w := huw.ne
  have hew : G.incidenceSet w = {e} := by
    have hdegw : (G.incidenceSet w).ncard = 1 := by
      rw [← degree_eq_ncard_incidenceSet_of_loopless]; exact hreg w hw
    obtain ⟨e', he'⟩ := Set.ncard_eq_one.mp hdegw
    have hew_mem : e ∈ G.incidenceSet w := huw.inc_right
    rw [he', Set.mem_singleton_iff] at hew_mem
    subst hew_mem; exact he'
  have hwalk : ∀ {a b : α}, G.Walk a b → a = u ∨ a = w → b = u ∨ b = w := by
    intro a b W ha
    induction W with
    | nil => exact ha
    | @cons x y z f hxy _ ih =>
      apply ih
      rcases ha with hx | hx
      · rw [hx] at hxy
        have hf : f = e := by
          have : f ∈ G.incidenceSet u := hxy.inc_left
          rwa [he, Set.mem_singleton_iff] at this
        subst hf
        exact hxy.right_eq_or_eq huw
      · rw [hx] at hxy
        have hf : f = e := by
          have : f ∈ G.incidenceSet w := hxy.inc_left
          rwa [hew, Set.mem_singleton_iff] at this
        subst hf
        exact (hxy.right_eq_or_eq huw.symm).symm
  have hV : V(G) = {u, w} := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨-, ⟨W⟩⟩ := Graph.reachable_def.mp (hconn.reachable hu hz)
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hwalk W (Or.inl rfl)
    · rintro (rfl | rfl) <;> assumption
  rw [Nat.card_coe_set_eq, hV, Set.ncard_pair huw_ne]

private lemma connected_of_iso {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (Φ : G₁ ≃g G₂) (h1 : G₁.Connected) : G₂.Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected, ← (Graph.isoToSimpleGraphIso Φ).connected_iff,
    ← Graph.connected_iff_toSimpleGraph_connected]
  exact h1

/-- For every `m ≥ 2` with `m ≠ 4`, the cyclic multigraph `cycleMultigraph m` is prime with
respect to the Cartesian box product. -/
theorem isPrime_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) (hne4 : m ≠ 4) :
    (cycleMultigraph m).IsPrime := by
  refine ⟨by rw [card_vertexSet_cycleMultigraph]; exact hm, fun G₁ G₂ ⟨Φ⟩ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hne1, hne2⟩ := hnot
  have hprod : Nat.card V(G₁) * Nat.card V(G₂) = m := by
    rw [← Nat.card_prod, ← Nat.card_congr (Graph.boxProdVertexEquiv G₁ G₂),
      ← Φ.card_vertexSet_eq, card_vertexSet_cycleMultigraph]
  have hpos1 : 0 < Nat.card V(G₁) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hprod; omega
  have hpos2 : 0 < Nat.card V(G₂) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
  have h2_1 : 2 ≤ Nat.card V(G₁) := by omega
  have h2_2 : 2 ≤ Nat.card V(G₂) := by omega
  have hposm : 0 < Nat.card V(cycleMultigraph m) := by rw [card_vertexSet_cycleMultigraph]; omega
  obtain ⟨_, _, _, _⟩ := Graph.finite_factors_of_iso_boxProd hposm Φ
  have hc12 : (G₁ □ G₂).Connected := connected_of_iso Φ (connected_cycleMultigraph hm)
  obtain ⟨hc1, hc2⟩ := (Graph.connected_boxProd_iff G₁ G₂).mp hc12
  have _ := loopless_cycleMultigraph hm
  have _ : (G₁ □ G₂).Loopless := (Graph.isoLooplessIff Φ).mp inferInstance
  have _ : G₁.Loopless := by
    refine ⟨fun e₁ x hx ↦ ?_⟩
    obtain ⟨b, hb⟩ := hc2.nonempty
    exact (G₁ □ G₂).not_isLoopAt (.inl (e₁, b)) (x, b) ⟨rfl, rfl, hb, hx⟩
  have _ : G₂.Loopless := by
    refine ⟨fun e₂ y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := hc1.nonempty
    exact (G₁ □ G₂).not_isLoopAt (.inr (a, e₂)) (a, y) ⟨rfl, rfl, ha, hy⟩
  have hdeg_sum : ∀ {x₁ x₂}, x₁ ∈ V(G₁) → x₂ ∈ V(G₂) → G₁.degree x₁ + G₂.degree x₂ = 2 := by
    intro x₁ x₂ hx₁ hx₂
    have h1 := Graph.degree_boxProd G₁ G₂ hx₁ hx₂
    have h2 := Φ.symm.degree_eq ⟨(x₁, x₂), ⟨hx₁, hx₂⟩⟩
    dsimp only at h2
    rw [← h2, degree_cycleMultigraph hm] at h1
    exact h1.symm
  have hreg1 : ∀ x₁ ∈ V(G₁), G₁.degree x₁ = 1 := by
    intro x₁ hx₁
    obtain ⟨x₂, hx₂⟩ := hc2.nonempty
    have hd1 := one_le_degree_of_connected_two_le G₁ hc1 h2_1 hx₁
    have hd2 := one_le_degree_of_connected_two_le G₂ hc2 h2_2 hx₂
    have hsum := hdeg_sum hx₁ hx₂
    omega
  have hreg2 : ∀ x₂ ∈ V(G₂), G₂.degree x₂ = 1 := by
    intro x₂ hx₂
    obtain ⟨x₁, hx₁⟩ := hc1.nonempty
    have hd1 := one_le_degree_of_connected_two_le G₁ hc1 h2_1 hx₁
    have hd2 := one_le_degree_of_connected_two_le G₂ hc2 h2_2 hx₂
    have hsum := hdeg_sum hx₁ hx₂
    omega
  have hcV1 : Nat.card V(G₁) = 2 := card_eq_two_of_connected_loopless_one_regular G₁ hc1 hreg1
  have hcV2 : Nat.card V(G₂) = 2 := card_eq_two_of_connected_loopless_one_regular G₂ hc2 hreg2
  rw [hcV1, hcV2] at hprod
  exact hne4 hprod.symm

/-- The `4`-cycle `cycleMultigraph 4` is not prime since `cycleMultigraph 4 ≃g K₂ □ K₂`. -/
theorem not_isPrime_cycleMultigraph_four : ¬ (cycleMultigraph 4).IsPrime := by
  intro hp
  rcases hp.eq_one_or_eq_one_of_iso ⟨cycleMultigraphFourIso⟩ with h | h <;>
    · have hcard : Nat.card V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = 2 := by
        rw [Graph.vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
      omega

end Papers.arxiv_2411_18120
