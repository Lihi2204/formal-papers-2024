module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron D.C. Angel, John Rafael M. Antalan,
   John Loureynz F. Gamurot, Richard P. Tagle, "Edge-graceful usual fan graphs",
   arXiv:2412.08338, https://arxiv.org/abs/2412.08338. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Edge-Graceful Labelings, Fan Graphs, and Lo's Theorem

This module formalizes the foundational definitions and preliminary results from Section 2 of
*Edge-graceful usual fan graphs* (`arXiv:2412.08338`): edge-graceful graph labelings on
canonical `SimpleGraph` and `SimpleGraph.EdgeLabeling` carriers, the cyclic graph witness $C_5$,
fan graphs $F_{m,n} = K_m + P_n$ (using the paper's convention where $K_m$ is the empty graph on
$m$ vertices) and usual fan graphs $F_{1,n}$, elementary congruence properties, and Lo's necessary
condition (`Lo's Theorem`).

## Main declarations

* `Papers.arxiv_2412_08338.inducedVertexLabel`,
  `Papers.arxiv_2412_08338.IsEdgeGracefulLabeling`, `Papers.arxiv_2412_08338.IsEdgeGraceful`
* `Papers.arxiv_2412_08338.fanGraph`, `Papers.arxiv_2412_08338.usualFanGraph`
* `Papers.arxiv_2412_08338.card_verts_usualFanGraph`,
  `Papers.arxiv_2412_08338.card_edges_usualFanGraph`
* `Papers.arxiv_2412_08338.cycleGraphFiveLabeling`,
  `Papers.arxiv_2412_08338.isEdgeGraceful_cycleGraph_five`
* `Papers.arxiv_2412_08338.int_modEq_symm`, `Papers.arxiv_2412_08338.int_modEq_add`
* `Papers.arxiv_2412_08338.lo_theorem`, `Papers.arxiv_2412_08338.lo_theorem_mul_two`

## Source correspondence

* `Definition 2.1`: `inducedVertexLabel`, `IsEdgeGracefulLabeling`, `IsEdgeGraceful`
* `Figure 1`: `cycleGraphFiveLabeling`, `isEdgeGraceful_cycleGraph_five`
* `Definition 2.2`: `fanGraph`, `usualFanGraph`
* `Theorem 2.5`: `int_modEq_symm`
* `Theorem 2.6`: `int_modEq_add`
* `Theorem 2.8` (Lo's Theorem): `lo_theorem`, `lo_theorem_mul_two`
-/

@[expose] public section

namespace Papers.arxiv_2412_08338

open Finset SimpleGraph

/-! ### Edge-graceful labelings (Definition 2.1) -/

section EdgeGraceful

variable {V : Type*} [Fintype V]

/-- The induced vertex label `f⁺(u) ∈ ZMod |V|` of an edge labeling `f : G.EdgeLabeling ℕ`,
obtained by summing `f(u v)` over all neighbors `v ∈ N(u)` modulo `|V|`. -/
def inducedVertexLabel (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (u : V) : ZMod (Fintype.card V) :=
  ∑ v : G.neighborSet u, (f.get u v.1 v.2 : ZMod (Fintype.card V))

/-- Definitional unfolding of `inducedVertexLabel`. -/
theorem inducedVertexLabel_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (u : V) :
    inducedVertexLabel G f u =
      ∑ v : G.neighborSet u, (f.get u v.1 v.2 : ZMod (Fintype.card V)) := rfl

/-- Characterization of `inducedVertexLabel` as a sum over all vertices filtered by adjacency. -/
theorem inducedVertexLabel_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (u : V) :
    inducedVertexLabel G f u =
      ∑ v : V, if h : G.Adj u v then (f.get u v h : ZMod (Fintype.card V)) else 0 := by
  rw [inducedVertexLabel_def]
  have hflt :
      (∑ v : V, if h : G.Adj u v then (f.get u v h : ZMod (Fintype.card V)) else 0) =
        ∑ v ∈ G.neighborFinset u,
          if h : G.Adj u v then (f.get u v h : ZMod (Fintype.card V)) else 0 := by
    rw [neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : G.Adj u v <;> simp [h]
  rw [hflt, ← Finset.sum_coe_sort (G.neighborFinset u)]
  let eqv : G.neighborSet u ≃ G.neighborFinset u :=
    Equiv.subtypeEquivRight fun v ↦ (mem_neighborFinset G u v).symm
  refine Fintype.sum_equiv (M := ZMod (Fintype.card V)) eqv
    (fun v : G.neighborSet u ↦ (f.get u v.1 v.2 : ZMod (Fintype.card V)))
    (fun v : G.neighborFinset u ↦
      if h : G.Adj u v.1 then (f.get u v.1 h : ZMod (Fintype.card V)) else 0)
    fun v ↦ ?_
  have hv : G.Adj u v.1 := v.2
  change (f.get u v.1 hv : ZMod (Fintype.card V)) =
    if h : G.Adj u v.1 then (f.get u v.1 h : ZMod (Fintype.card V)) else 0
  rw [dite_eq_left hv]

/-- Characterization of `inducedVertexLabel` as a sum over incident edges `G.incidenceSet u`. -/
theorem inducedVertexLabel_eq_sum_incidenceSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (u : V) :
    inducedVertexLabel G f u =
      ∑ e : G.incidenceSet u, (f ⟨e.1, e.2.1⟩ : ZMod (Fintype.card V)) := by
  have := Classical.decEq V
  rw [inducedVertexLabel_def]
  exact Fintype.sum_equiv (M := ZMod (Fintype.card V))
    (G.incidenceSetEquivNeighborSet u).symm
    (fun v : G.neighborSet u ↦ (f.get u v.1 v.2 : ZMod (Fintype.card V)))
    (fun e : G.incidenceSet u ↦ (f ⟨e.1, e.2.1⟩ : ZMod (Fintype.card V)))
    fun _ ↦ rfl

/-- Predicate stating that an edge labeling `f : G.EdgeLabeling ℕ` induces a bijection from
`G.edgeSet` onto `{1, ..., |E(G)|}` and a bijection `inducedVertexLabel G f : V → ZMod |V|`. -/
def IsEdgeGracefulLabeling (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) : Prop :=
  (∃ hf : ∀ e : G.edgeSet, f e ∈ Set.Icc 1 (Fintype.card G.edgeSet),
      Function.Bijective
        (fun e : G.edgeSet ↦ (⟨f e, hf e⟩ : Set.Icc 1 (Fintype.card G.edgeSet)))) ∧
    Function.Bijective (inducedVertexLabel G f)

/-- Definitional unfolding of `IsEdgeGracefulLabeling`. -/
theorem isEdgeGracefulLabeling_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) :
    IsEdgeGracefulLabeling G f =
      ((∃ hf : ∀ e : G.edgeSet, f e ∈ Set.Icc 1 (Fintype.card G.edgeSet),
          Function.Bijective
            (fun e : G.edgeSet ↦ (⟨f e, hf e⟩ : Set.Icc 1 (Fintype.card G.edgeSet)))) ∧
        Function.Bijective (inducedVertexLabel G f)) := rfl

/-- Equivalence characterization of `IsEdgeGracefulLabeling`: `f` maps edges injectively into
`Set.Icc 1 |E(G)|` and `inducedVertexLabel G f` is injective. -/
@[simp]
theorem isEdgeGracefulLabeling_iff (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (f : G.EdgeLabeling ℕ) :
    IsEdgeGracefulLabeling G f ↔
      Function.Injective f ∧
      (∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ Fintype.card G.edgeSet) ∧
      Function.Injective (inducedVertexLabel G f) := by
  classical
  constructor
  · rintro ⟨⟨hf, hfbij⟩, hvbij⟩
    refine ⟨fun e₁ e₂ he ↦ hfbij.1 (Subtype.ext he), ?_, hvbij.1⟩
    intro e
    simpa only [Set.mem_Icc] using hf e
  · rintro ⟨hinj, hbounds, hvinj⟩
    have hf : ∀ e : G.edgeSet, f e ∈ Set.Icc 1 (Fintype.card G.edgeSet) :=
      fun e ↦ Set.mem_Icc.mpr (hbounds e)
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · intro e₁ e₂ he
        exact hinj (congrArg Subtype.val he)
      · rw [Fintype.card_of_subtype (Icc 1 (Fintype.card G.edgeSet)) (by simp),
          Nat.card_Icc, add_tsub_cancel_right]
    · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hvinj, ?_⟩
      rw [ZMod.card]

/-- A finite simple graph `G` is *edge-graceful* (Definition 2.1) if it admits an
edge-graceful labeling `f : G.EdgeLabeling ℕ`. -/
def IsEdgeGraceful (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsEdgeGracefulLabeling G f

/-- Definitional unfolding of `IsEdgeGraceful`. -/
theorem isEdgeGraceful_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeGraceful G = (∃ f : G.EdgeLabeling ℕ, IsEdgeGracefulLabeling G f) := rfl

/-- Graph isomorphisms preserve `IsEdgeGraceful`. -/
theorem isEdgeGraceful_of_iso {W : Type*} [Fintype W] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] [Nonempty V]
    (e : G ≃g H) (hG : IsEdgeGraceful G) : IsEdgeGraceful H := by
  obtain ⟨f, hf⟩ := hG
  rw [isEdgeGracefulLabeling_iff] at hf
  obtain ⟨hinj, hbounds, hvinj⟩ := hf
  have hcardV : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  have hcardE : Fintype.card H.edgeSet = Fintype.card G.edgeSet :=
    Fintype.card_congr e.symm.mapEdgeSet
  let fH : H.EdgeLabeling ℕ := f.pullback e.symm.toHom
  refine ⟨fH, (isEdgeGracefulLabeling_iff H fH).mpr ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    exact e.symm.mapEdgeSet.injective (hinj hxy)
  · intro x
    rw [hcardE]
    exact hbounds (e.symm.mapEdgeSet x)
  · have hcast_sum :
        ∀ {n m : ℕ} (hnm : n = m) (g₁ : W → ZMod n) (g₂ : V → ZMod m),
          (∀ w : W, g₁ w = cast (congrArg ZMod hnm.symm) (g₂ (e.symm w))) →
          Function.Injective g₂ → Function.Injective g₁ := by
      rintro n _ rfl g₁ g₂ hgl hinj₂ w₁ w₂ hw
      rw [hgl w₁, hgl w₂] at hw
      exact e.symm.injective (hinj₂ hw)
    refine hcast_sum hcardV _ _ (fun w ↦ ?_) hvinj
    rw [inducedVertexLabel_eq_sum_ite, inducedVertexLabel_eq_sum_ite]
    have hsum_eq :
        (∑ v : W, if h : H.Adj w v then (fH.get w v h : ZMod (Fintype.card W)) else 0) =
          ∑ v : V, if h : G.Adj (e.symm w) v then
            (f.get (e.symm w) v h : ZMod (Fintype.card W)) else 0 := by
      refine Fintype.sum_equiv (M := ZMod (Fintype.card W)) e.symm.toEquiv
        (fun v : W ↦ if h : H.Adj w v then (fH.get w v h : ZMod (Fintype.card W)) else 0)
        (fun v : V ↦ if h : G.Adj (e.symm w) v then
          (f.get (e.symm w) v h : ZMod (Fintype.card W)) else 0)
        fun v ↦ ?_
      change (if h : H.Adj w v then (fH.get w v h : ZMod (Fintype.card W)) else 0) =
        if h : G.Adj (e.symm w) (e.symm v) then
          (f.get (e.symm w) (e.symm v) h : ZMod (Fintype.card W)) else 0
      by_cases hadj : H.Adj w v
      · have hadj' : G.Adj (e.symm w) (e.symm v) := e.symm.map_adj_iff.mpr hadj
        rw [dite_eq_left hadj, dite_eq_left hadj']
        rfl
      · have hnadj' : ¬ G.Adj (e.symm w) (e.symm v) := by
          simpa [e.symm.map_adj_iff] using hadj
        rw [dite_eq_right hadj, dite_eq_right hnadj']
    rw [hsum_eq]
    revert hsum_eq
    generalize Fintype.card W = n, Fintype.card V = m at hcardV ⊢
    subst hcardV
    intro _
    rfl

end EdgeGraceful

/-! ### Cycle graph `C_5` edge-graceful witness (Figure 1) -/

section CycleFive

/-- Explicit edge-graceful labeling of the 5-cycle `cycleGraph 5` from Figure 1:
edge `(i, i + 1)` receives label `i.val + 1` (`1, 2, 3, 4, 5`), inducing vertex labels
`1, 3, 0, 2, 4` in `ZMod 5`. -/
def cycleGraphFiveLabeling : (cycleGraph 5).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦
      if y = x + 1 then x.val + 1
      else if x = y + 1 then y.val + 1
      else 0)
    (fun x y _ ↦ by
      fin_cases x <;> fin_cases y <;> decide)

/-- Evaluation of `cycleGraphFiveLabeling` on consecutive vertices `i` and `i + 1`. -/
@[simp]
theorem cycleGraphFiveLabeling_get_succ (i : Fin 5)
    (h : (cycleGraph 5).Adj i (i + 1)) :
    cycleGraphFiveLabeling.get i (i + 1) h = i.val + 1 := by
  simp only [cycleGraphFiveLabeling, EdgeLabeling.get_mk, ↓reduceIte]

/-- `cycleGraph 5` is edge-graceful (Figure 1). -/
theorem isEdgeGraceful_cycleGraph_five : IsEdgeGraceful (cycleGraph 5) := by
  refine ⟨cycleGraphFiveLabeling, (isEdgeGracefulLabeling_iff _ _).mpr ?_⟩
  have hcard : Fintype.card (cycleGraph 5).edgeSet = 5 := by decide
  rw [hcard]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    rw [← mem_edgeFinset] at he₁ he₂
    apply Subtype.ext
    revert e₁ e₂ he₁ he₂ h
    decide
  · rintro ⟨e, he⟩
    rw [← mem_edgeFinset] at he
    revert e he
    decide
  · suffices ∀ u v : Fin 5,
        inducedVertexLabel (cycleGraph 5) cycleGraphFiveLabeling u =
          inducedVertexLabel (cycleGraph 5) cycleGraphFiveLabeling v → u = v from
      fun u v h ↦ this u v h
    decide

end CycleFive

/-! ### Fan graphs and usual fan graphs (Definition 2.2) -/

section FanGraph

/-- The *fan graph* $F_{m,n} = K_m + P_n$ (Definition 2.2), where $K_m$ denotes the empty graph
`(⊥ : SimpleGraph (Fin m))` on $m$ isolated vertices and $P_n = \mathrm{pathGraph}\ n$ is the
path graph on $n$ vertices. -/
def fanGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) :=
  (⊥ : SimpleGraph (Fin m)).join (pathGraph n)

/-- Definitional unfolding of `fanGraph`. -/
theorem fanGraph_def (m n : ℕ) :
    fanGraph m n = (⊥ : SimpleGraph (Fin m)).join (pathGraph n) := rfl

instance instDecidableRelFanGraphAdj (m n : ℕ) : DecidableRel (fanGraph m n).Adj :=
  inferInstanceAs <| DecidableRel ((⊥ : SimpleGraph (Fin m)).join (pathGraph n)).Adj

/-- The *usual fan graph* $F_{1,n} = K_1 + P_n$ (Definition 2.2), with hub `Sum.inl 0` joined to
every path vertex `Sum.inr i` (`i : Fin n`). -/
abbrev usualFanGraph (n : ℕ) : SimpleGraph (Fin 1 ⊕ Fin n) :=
  fanGraph 1 n

/-- Adjacency characterization for `usualFanGraph n`. -/
@[simp]
theorem usualFanGraph_adj {n : ℕ} {u v : Fin 1 ⊕ Fin n} :
    (usualFanGraph n).Adj u v ↔
      (∃ i j : Fin n, u = Sum.inr i ∧ v = Sum.inr j ∧ (pathGraph n).Adj i j) ∨
      (∃ i : Fin n, (u = Sum.inl 0 ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl 0)) := by
  dsimp only [usualFanGraph, fanGraph]
  cases u with
  | inl a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    cases v <;> simp
  | inr i =>
    cases v with
    | inl b =>
      have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      simp
    | inr j => simp

/-- Number of vertices of `usualFanGraph n`: `p = n + 1`. -/
theorem card_verts_usualFanGraph (n : ℕ) :
    Fintype.card (Fin 1 ⊕ Fin n) = n + 1 := by
  simp [add_comm]

/-- Degree of each vertex in `usualFanGraph n`. -/
private theorem degree_usualFanGraph (n : ℕ) (u : Fin 1 ⊕ Fin n) :
    (usualFanGraph n).degree u =
      match u with
      | .inl _ => n
      | .inr i => 1 + (pathGraph n).degree i := by
  cases u with
  | inl a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    rw [degree, neighborFinset_eq_filter]
    have heq :
        univ.filter (fun w : Fin 1 ⊕ Fin n ↦ (usualFanGraph n).Adj (.inl 0) w) =
          univ.image Sum.inr := by
      ext w
      cases w <;> simp
    rw [heq, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  | inr i =>
    simp only [degree, neighborFinset_eq_filter]
    have heq :
        univ.filter (fun w : Fin 1 ⊕ Fin n ↦ (usualFanGraph n).Adj (.inr i) w) =
          insert (.inl 0)
            ((univ.filter (fun j : Fin n ↦ (pathGraph n).Adj i j)).image Sum.inr) := by
      ext w
      cases w with
      | inl a =>
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        simp
      | inr j =>
        simp [Sum.inr.injEq]
    have hnotmem :
        (.inl 0 : Fin 1 ⊕ Fin n) ∉
          (univ.filter (fun j : Fin n ↦ (pathGraph n).Adj i j)).image Sum.inr := by
      simp
    rw [heq, card_insert_of_notMem hnotmem, card_image_of_injective _ Sum.inr_injective, add_comm]

/-- Number of edges of `pathGraph n`: `n - 1`. -/
private theorem card_edgeFinset_pathGraph (n : ℕ) :
    #(pathGraph n).edgeFinset = n - 1 := by
  rcases n with _ | _ | k
  · simp [Subsingleton.elim (pathGraph 0) ⊥]
  · simp [Subsingleton.elim (pathGraph 1) ⊥]
  · have hsum := (pathGraph (k + 2)).sum_degrees_eq_twice_card_edges
    have hdeg (i : Fin (k + 2)) :
        (pathGraph (k + 2)).degree i = if i.val = 0 ∨ i.val = k + 1 then 1 else 2 := by
      rw [degree, neighborFinset_eq_filter]
      have hmem (j : Fin (k + 2)) :
          j ∈ univ.filter (fun w ↦ (pathGraph (k + 2)).Adj i w) ↔
            i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        simp [pathGraph_adj]
      by_cases h0 : i.val = 0
      · have heq : univ.filter (fun w ↦ (pathGraph (k + 2)).Adj i w) = {⟨1, by omega⟩} := by
          ext j
          rw [Finset.mem_singleton, hmem, h0, Fin.ext_iff]
          dsimp only
          omega
        simp [h0, heq]
      · by_cases hlast : i.val = k + 1
        · have heq : univ.filter (fun w ↦ (pathGraph (k + 2)).Adj i w) = {⟨k, by omega⟩} := by
            ext j
            rw [Finset.mem_singleton, hmem, hlast, Fin.ext_iff]
            dsimp only
            omega
          simp [hlast, heq]
        · have heq :
              univ.filter (fun w ↦ (pathGraph (k + 2)).Adj i w) =
                {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
            ext j
            rw [Finset.mem_insert, Finset.mem_singleton, hmem, Fin.ext_iff, Fin.ext_iff]
            dsimp only
            omega
          have hne : (⟨i.val - 1, by omega⟩ : Fin (k + 2)) ≠ ⟨i.val + 1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [heq, Finset.card_pair hne]
          simp [h0, hlast]
    have hsum_deg : ∑ i : Fin (k + 2), (pathGraph (k + 2)).degree i = 2 * (k + 1) := by
      rw [Finset.sum_congr rfl (fun i _ ↦ hdeg i)]
      have hsum_split :
          ∑ i : Fin (k + 2), (if i.val = 0 ∨ i.val = k + 1 then 1 else 2) +
            ∑ i : Fin (k + 2), (if i.val = 0 ∨ i.val = k + 1 then 1 else 0) =
              2 * (k + 2) := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ i : Fin (k + 2),
              ((if i.val = 0 ∨ i.val = k + 1 then 1 else 2) +
                (if i.val = 0 ∨ i.val = k + 1 then 1 else 0)) =
              ∑ _i : Fin (k + 2), 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> omega
          _ = 2 * (k + 2) := by simp [mul_comm]
      have hbd :
          ∑ i : Fin (k + 2), (if i.val = 0 ∨ i.val = k + 1 then 1 else 0) = 2 := by
        have hid :
            ∑ i : Fin (k + 2), (if i.val = 0 ∨ i.val = k + 1 then 1 else 0) =
              ∑ i ∈ ({0, Fin.last (k + 1)} : Finset (Fin (k + 2))), 1 := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]
        have hpair : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        rw [hid, Finset.sum_const, Finset.card_pair hpair, smul_eq_mul, mul_one]
      omega
    rw [hsum_deg] at hsum
    change #(pathGraph (k + 2)).edgeFinset = k + 2 - 1
    omega

/-- Number of edges of `usualFanGraph n` for `1 ≤ n`: `2 * n - 1`. -/
theorem card_edges_usualFanGraph {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (usualFanGraph n).edgeSet = 2 * n - 1 := by
  have hsum := (usualFanGraph n).sum_degrees_eq_twice_card_edges
  have hdeg_sum :
      ∑ u : Fin 1 ⊕ Fin n, (usualFanGraph n).degree u =
        n + ∑ i : Fin n, (1 + (pathGraph n).degree i) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [degree_usualFanGraph]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, (pathGraph n).sum_degrees_eq_twice_card_edges,
    card_edgeFinset_pathGraph] at hdeg_sum
  rw [hdeg_sum, SimpleGraph.edgeFinset_card] at hsum
  omega

end FanGraph

/-! ### Elementary congruence lemmas -/

section Congruences

/-- Symmetry of integer congruence modulo `p`. -/
theorem int_modEq_symm {a b : ℤ} {p : ℕ} (h : a ≡ b [ZMOD p]) : b ≡ a [ZMOD p] :=
  h.symm

/-- Addition compatibility of integer congruence modulo `p`. -/
theorem int_modEq_add {a b c d : ℤ} {p : ℕ} (h₁ : a ≡ b [ZMOD p]) (h₂ : c ≡ d [ZMOD p]) :
    a + c ≡ b + d [ZMOD p] :=
  h₁.add h₂

end Congruences

/-! ### Lo's Theorem -/

section LoTheorem

/-- Sum of `1, ..., q` in `ℕ` times `2`: `2 * ∑ k ∈ Icc 1 q, k = q * (q + 1)`. -/
private theorem two_mul_sum_Icc_one (q : ℕ) :
    2 * (∑ k ∈ Icc 1 q, k) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1), mul_add, ih]
    ring

/-- Sum of `ZMod.val` over `ZMod p` for `0 < p`: `2 * ∑ x : ZMod p, x.val = p * (p - 1)`. -/
private theorem two_mul_sum_zmod_val (p : ℕ) [NeZero p] :
    2 * (∑ x : ZMod p, x.val) = p * (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have hval : ∑ x : ZMod (m + 1), x.val = ∑ i ∈ range (m + 1), i := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hval, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]

/-- Twice the sum of all edge labels over vertex incidences equals twice the sum of `f` over all
edges: every edge `{u, v}` is counted once at `u` and once at `v`. -/
private theorem sum_sum_induced_nat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.EdgeLabeling ℕ) :
    ∑ u : V, ∑ v : G.neighborSet u, f.get u v.1 v.2 = 2 * ∑ e : G.edgeSet, f e := by
  classical
  have h_dart_left :
      ∑ u : V, ∑ v : G.neighborSet u, f.get u v.1 v.2 =
        ∑ d : G.Dart, f ⟨d.edge, d.edge_mem⟩ := by
    let eDart : (Σ u : V, G.neighborSet u) ≃ G.Dart :=
      { toFun := fun ⟨u, v⟩ ↦ G.dartOfNeighborSet u v
        invFun := fun d ↦ ⟨d.fst, d.snd, d.adj⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_sigma (fun p : Σ u : V, G.neighborSet u ↦ f.get p.1 p.2.1 p.2.2)]
    exact Fintype.sum_equiv eDart _ _ fun ⟨u, v⟩ ↦ rfl
  have h_dart_fiber :
      ∑ d : G.Dart, f ⟨d.edge, d.edge_mem⟩ =
        ∑ e : G.edgeSet, ∑ d : {d : G.Dart // d.edge = e.1}, f e := by
    let proj : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, d.edge_mem⟩
    rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv proj)
      (fun p ↦ f p.1) (fun d ↦ f (proj d)) (fun p ↦ congrArg f p.2.2.symm),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    let fibEqv : {d : G.Dart // proj d = e} ≃ {d : G.Dart // d.edge = e.1} :=
      Equiv.subtypeEquivRight fun d ↦ by simp [proj, Subtype.ext_iff]
    exact Fintype.sum_equiv (M := ℕ) fibEqv
      (fun _ ↦ f e) (fun _ ↦ f e) fun _ ↦ rfl
  rw [h_dart_left, h_dart_fiber, Finset.mul_sum univ (fun e : G.edgeSet ↦ f e) 2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul,
    G.dart_edge_fiber_card e.1 e.2]

/-- **Lo's Theorem**: if a finite nonempty simple graph `G` with `p = |V|` vertices and
`q = |E|` edges is edge-graceful, then `p ∣ q ^ 2 + q - p * (p - 1) / 2` in `ℤ`. -/
theorem lo_theorem {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsEdgeGraceful G) :
    (Fintype.card V : ℤ) ∣
      (Fintype.card G.edgeSet : ℤ) ^ 2 + (Fintype.card G.edgeSet : ℤ) -
        ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℤ) := by
  classical
  obtain ⟨f, hf⟩ := hG
  set p := Fintype.card V
  set q := Fintype.card G.edgeSet
  have hp : 0 < p := Fintype.card_pos
  have : NeZero p := ⟨hp.ne'⟩
  rcases hf with ⟨⟨hbounds, hfbij⟩, hvbij⟩
  have hsum_edges : ∑ e : G.edgeSet, f e = ∑ k ∈ Icc 1 q, k := by
    refine (Fintype.sum_bijective (fun e : G.edgeSet ↦ (⟨f e, hbounds e⟩ : Set.Icc 1 q))
      hfbij f (fun k ↦ (k : ℕ)) (fun _ ↦ rfl)).trans ?_
    exact Finset.sum_bij (fun (x : Set.Icc 1 q) _ ↦ (x : ℕ))
      (fun x _ ↦ Finset.mem_Icc.mpr x.2)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_Icc.mp hb⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_verts :
      ∑ u : V, (inducedVertexLabel G f u).val = ∑ x : ZMod p, x.val :=
    Fintype.sum_bijective (inducedVertexLabel G f) hvbij
      (fun u ↦ (inducedVertexLabel G f u).val) ZMod.val (fun _ ↦ rfl)
  have hmod_vert :
      ((∑ u : V, (inducedVertexLabel G f u).val : ℕ) : ZMod p) =
        ((∑ u : V, ∑ v : G.neighborSet u, f.get u v.1 v.2 : ℕ) : ZMod p) := by
    rw [Nat.cast_sum]
    calc
      ∑ u : V, ((inducedVertexLabel G f u).val : ZMod p) =
          ∑ u : V, inducedVertexLabel G f u := by
        refine Finset.sum_congr rfl fun u _ ↦ ZMod.natCast_zmod_val _
      _ = ∑ u : V, ∑ v : G.neighborSet u, (f.get u v.1 v.2 : ZMod p) := rfl
      _ = ((∑ u : V, ∑ v : G.neighborSet u, f.get u v.1 v.2 : ℕ) : ZMod p) := by
        simp only [Nat.cast_sum]
  rw [hsum_verts, sum_sum_induced_nat, hsum_edges, two_mul_sum_Icc_one] at hmod_vert
  have hsum_zmod : ∑ x : ZMod p, x.val = p * (p - 1) / 2 := by
    have h2 := two_mul_sum_zmod_val p
    omega
  rw [hsum_zmod] at hmod_vert
  have hsub_zmod :
      (((q * (q + 1) : ℕ) : ℤ) - ((p * (p - 1) / 2 : ℕ) : ℤ) : ZMod p) = 0 := by
    rw [sub_eq_zero]
    exact_mod_cast hmod_vert.symm
  have hdvd : (p : ℤ) ∣ ((q * (q + 1) : ℕ) : ℤ) - ((p * (p - 1) / 2 : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hsub_zmod
  convert hdvd using 1
  push_cast
  ring

/-- Multiplicative integer form of Lo's Theorem: if a finite nonempty simple graph `G` with
`p = |V|` vertices and `q = |E|` edges is edge-graceful, then
`(2 * p : ℤ) ∣ 2 * (q ^ 2 + q) - p * (p - 1)` in `ℤ`. -/
theorem lo_theorem_mul_two {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsEdgeGraceful G) :
    ((2 * Fintype.card V : ℕ) : ℤ) ∣
      2 * ((Fintype.card G.edgeSet : ℤ) ^ 2 + (Fintype.card G.edgeSet : ℤ)) -
        (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  set p := Fintype.card V
  set q := Fintype.card G.edgeSet
  have hp : 1 ≤ p := Fintype.card_pos
  obtain ⟨k, hk⟩ := lo_theorem G hG
  refine ⟨k, ?_⟩
  have htwo_div : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
    have heven : 2 ∣ p * (p - 1) := by
      rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (p - 1), by rw [hr]; ring⟩
      · exact ⟨p * r, by rw [hr, Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' heven
  have htwo_div_z : (2 : ℤ) * ((p * (p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    have hcast : ((2 * (p * (p - 1) / 2) : ℕ) : ℤ) = ((p * (p - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast htwo_div
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one] at hcast
    exact hcast
  calc
    2 * ((q : ℤ) ^ 2 + (q : ℤ)) - (p : ℤ) * ((p : ℤ) - 1) =
        2 * ((q : ℤ) ^ 2 + (q : ℤ) - ((p * (p - 1) / 2 : ℕ) : ℤ)) := by
      linarith [htwo_div_z]
    _ = 2 * ((p : ℤ) * k) := by rw [hk]
    _ = ((2 * p : ℕ) : ℤ) * k := by push_cast; ring

end LoTheorem

end Papers.arxiv_2412_08338
