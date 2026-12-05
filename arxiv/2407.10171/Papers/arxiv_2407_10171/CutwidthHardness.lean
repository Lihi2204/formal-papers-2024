module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2407_10171.GraphWidths
public import Papers.arxiv_2407_10171.SimpleMaxCut

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Cutwidth and Fixed-Endvertices Cutwidth (Theorem 3)

This module proves Theorem 3 (`\label{thm:cutwidth_np_hard}`, `main.tex:503-516`) unconditionally
under standard Lean axioms:

1. **`SimpleMaxCut ≤_p Cutwidth`** (Gavril 1977): for a simple graph `G` on `n` vertices and `m`
   edges with threshold `k ≤ m`, set `h = n + m + 1` and build `H = K_{2h} \ E(G)` on `2h`
   vertices; then `cw(H) ≤ h² - k ↔ SimpleMaxCut(G, k)`. Combined with `simpleMaxCut_npHard`, this
   proves `Cutwidth` is NP-hard (`cutwidth_npHard`).
2. **`Cutwidth ≤_p FixedEndverticesCutwidth`** (Theorem 3):
   - **Equation (13) disjunctive truth-table / Turing reduction** (`main.tex:511-515`): querying all
     pairs `(u, w)` of distinct declared vertices via `cutwidth_le_iff_exists_fixedEndvertices`,
     giving `polyTimeDTTReducible_Cutwidth_FixedEndverticesCutwidth` and
     `fixedEndverticesCutwidth_npTuringHard`.
   - **Many-one Karp reduction**: adding two isolated endvertices `u*, w*`, proving the stronger
     `fixedEndverticesCutwidth_npHard` (`Cslib.Complexity.NPHard`).

## Main definitions

* `Papers.arxiv_2407_10171.CutwidthInstance`, `encCutwidth`, `Cutwidth`.
* `Papers.arxiv_2407_10171.FixedEndverticesCutwidthInstance`, `encFixedEndverticesCutwidth`,
  `FixedEndverticesCutwidth`.
* `Papers.arxiv_2407_10171.simpleMaxCutToCutwidth`,
  `Papers.arxiv_2407_10171.cutwidthToFixedEndvertices`.

## Main results

* `Papers.arxiv_2407_10171.cutwidth_npHard`: `Cutwidth` is NP-hard.
* `Papers.arxiv_2407_10171.polyTimeDTTReducible_Cutwidth_FixedEndverticesCutwidth`:
  Equation `(13)` polynomial-time disjunctive truth-table reduction (`main.tex:511-515`).
* `Papers.arxiv_2407_10171.fixedEndverticesCutwidth_npHard` and
  `Papers.arxiv_2407_10171.fixedEndverticesCutwidth_npTuringHard`: Theorem 3
  (`main.tex:503-505`).
-/

public section

namespace Papers.arxiv_2407_10171

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Cutwidth and Fixed-Endvertices Cutwidth decision problems -/

/-- An instance `(graph, bound)` of the **Cutwidth** decision problem (`main.tex:439`). -/
@[ext]
structure CutwidthInstance where
  /-- The undirected simple graph `G`. -/
  graph : Graph
  /-- Upper bound `k` on `cw(G)`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CutwidthInstance`. -/
enc_structure encCutwidth : CutwidthInstance where
  graph : encGraph,
  bound : encNat

attribute [local fun_prop] encCutwidth_graph_polyTime encCutwidth_bound_polyTime
  encCutwidth_mk_polyTime

/-- Decision language for **Cutwidth** (`main.tex:439`): graphs `G` with `cw(G) ≤ bound`. -/
def Cutwidth : Set CutwidthInstance :=
  {x | cutwidth x.graph.induced ≤ x.bound}

/-- Membership characterization for `Cutwidth`. -/
theorem mem_cutwidth_iff {x : CutwidthInstance} :
    x ∈ Cutwidth ↔ cutwidth x.graph.induced ≤ x.bound :=
  Iff.rfl

/-- An instance `(graph, firstVertex, lastVertex, bound)` of **Fixed-endvertices cutwidth**
(Problem 2, `main.tex:451-454`). -/
@[ext]
structure FixedEndverticesCutwidthInstance where
  /-- The undirected simple graph `G`. -/
  graph : Graph
  /-- Fixed first vertex `u`. -/
  firstVertex : ℕ
  /-- Fixed last vertex `w`. -/
  lastVertex : ℕ
  /-- Upper bound `k` on the fixed-endvertices cutwidth. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `FixedEndverticesCutwidthInstance`. -/
enc_structure encFixedEndverticesCutwidth : FixedEndverticesCutwidthInstance where
  graph : encGraph,
  firstVertex : encNat,
  lastVertex : encNat,
  bound : encNat

attribute [local fun_prop] encFixedEndverticesCutwidth_graph_polyTime
  encFixedEndverticesCutwidth_firstVertex_polyTime encFixedEndverticesCutwidth_lastVertex_polyTime
  encFixedEndverticesCutwidth_bound_polyTime encFixedEndverticesCutwidth_mk_polyTime

/-- Decision language for **Problem (Fixed-endvertices cutwidth)** (`main.tex:451-454`):
instances with distinct declared vertices `u, w` and `fixedEndverticesCutwidth G u w ≤ bound`. -/
def FixedEndverticesCutwidth : Set FixedEndverticesCutwidthInstance :=
  {x | ∃ (hu : x.firstVertex ∈ x.graph.vertices) (hw : x.lastVertex ∈ x.graph.vertices),
    x.firstVertex ≠ x.lastVertex ∧
    fixedEndverticesCutwidth x.graph.induced ⟨x.firstVertex, hu⟩ ⟨x.lastVertex, hw⟩ ≤ x.bound}

/-! ### Step 2: `SimpleMaxCut ≤_p Cutwidth` (Gavril 1977 via `K_{2h} \ E(G)`) -/

section SimpleMaxCutToCutwidth

/-- Given a `SimpleMaxCutInstance` `(G, k)` with `n` distinct vertices and `m` edges:
if `k > m`, return a fixed NO-instance (`K_2`, bound `0`); otherwise set `h = n + m + 1` and
return the simple graph `H = K_{2h} \ E(G)` on `2h` vertices with cutwidth bound `h² - k`. -/
def simpleMaxCutToCutwidth (x : SimpleMaxCutInstance) : CutwidthInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let m := x.graph.edges.length
  if decide (x.bound ≤ m) then
    let h := n + m + 1
    let N := 2 * h
    let edges :=
      (List.range N).flatMap fun i ↦
        (List.range N).flatMap fun j ↦
          if decide (i < j) && !(decide (i < n) && decide (j < n) &&
              x.graph.adjBool (V.getD i 0) (V.getD j 0))
          then [(i, j)] else []
    ⟨⟨List.range N, edges⟩, h * h - x.bound⟩
  else
    ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

private theorem cutwidthAt_eq_simpleCutSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : VertexOrdering V) (v : V) :
    cutwidthAt G f v = simpleCutSize G (Finset.univ.filter fun u ↦ f u ≤ f v) := by
  classical
  rw [cutwidthAt_eq_card, simpleCutSize_eq_card]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

private theorem cut_complement_eq {h n : ℕ} (hn : n ≤ 2 * h) (G : SimpleGraph (Fin n))
    (P : Finset (Fin (2 * h))) :
    let H : SimpleGraph (Fin (2 * h)) :=
      { Adj := fun a b ↦ a ≠ b ∧ ¬ ∃ (ha : a.val < n) (hb : b.val < n),
          G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        symm := ⟨fun _ _ ⟨hne, hnot⟩ ↦ ⟨hne.symm, fun ⟨hb, ha, hadj⟩ ↦ hnot ⟨ha, hb, hadj.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
      (⟨u.val, by omega⟩ : Fin (2 * h)) ∈ P
    simpleCutSize H P + simpleCutSize G S = P.card * (2 * h - P.card) := by
  classical
  intro H S
  rw [simpleCutSize_eq_card, simpleCutSize_eq_card]
  let allCross : Finset (Fin (2 * h) × Fin (2 * h)) :=
    Finset.univ.filter fun p ↦ p.1 ∈ P ∧ p.2 ∉ P
  let inG : Finset (Fin (2 * h) × Fin (2 * h)) :=
    allCross.filter fun p ↦ ∃ (h1 : p.1.val < n) (h2 : p.2.val < n),
      G.Adj ⟨p.1.val, h1⟩ ⟨p.2.val, h2⟩
  let inH : Finset (Fin (2 * h) × Fin (2 * h)) :=
    allCross.filter fun p ↦ ¬ ∃ (h1 : p.1.val < n) (h2 : p.2.val < n),
      G.Adj ⟨p.1.val, h1⟩ ⟨p.2.val, h2⟩
  have hH_eq : (Finset.univ.filter fun p : Fin (2 * h) × Fin (2 * h) ↦
      p.1 ∈ P ∧ p.2 ∉ P ∧ H.Adj p.1 p.2) = inH := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inH, allCross, H]
    constructor
    · rintro ⟨h1, h2, _, hnot⟩; exact ⟨⟨h1, h2⟩, hnot⟩
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      exact ⟨h1, h2, fun heq ↦ h2 (heq ▸ h1), hnot⟩
  have hG_card : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card = inG.card := by
    refine Finset.card_bij (fun p _ ↦ (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, inG, allCross] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, p.1.isLt, p.2.isLt, hp.2.2⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inG, allCross] at hq
      obtain ⟨⟨hq1, hq2⟩, h1, h2, hadj⟩ := hq
      refine ⟨(⟨q.1.val, h1⟩, ⟨q.2.val, h2⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      simp [S, hq1, hq2, hadj]
  have hcard_all : allCross.card = P.card * (2 * h - P.card) := by
    have heq : allCross = P ×ˢ Pᶜ := by
      ext p; simp [allCross]
    rw [heq, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  rw [hH_eq, hG_card, ← hcard_all, ← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [inH, inG, Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private theorem simpleCutSize_iso_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    simpleCutSize H (S.map e.toEquiv.toEmbedding) = simpleCutSize G S := by
  classical
  rw [simpleCutSize_eq_card, simpleCutSize_eq_card]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    obtain ⟨⟨a, ha, hae⟩, hnot, hadj⟩ := hp
    refine ⟨by simpa [← hae] using ha, ?_, (e.symm.map_rel_iff).mpr hadj⟩
    intro hmem
    exact hnot ⟨e.symm p.2, hmem, e.apply_symm_apply p.2⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (e.symm.injective heq.1) (e.symm.injective heq.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, Prod.ext (e.symm_apply_apply q.1) (e.symm_apply_apply q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨⟨q.1, hq.1, rfl⟩, ?_, e.map_rel_iff.mpr hq.2.2⟩
    rintro ⟨a, ha, hae⟩
    exact hq.2.1 (e.injective hae ▸ ha)

private theorem cutwidth_k2_pos : 1 ≤ cutwidth (⟨[0, 1], [(0, 1)]⟩ : Graph).induced := by
  classical
  let K2 : Graph := ⟨[0, 1], [(0, 1)]⟩
  let u0 : {v // v ∈ K2.vertices} := ⟨0, by simp [K2]⟩
  let u1 : {v // v ∈ K2.vertices} := ⟨1, by simp [K2]⟩
  have hadj : K2.induced.Adj u0 u1 := by
    rw [induced_adj, toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [K2, u0, u1])⟩
  obtain ⟨f, hf⟩ := exists_cutwidthOfOrdering_eq_cutwidth K2.induced
  rw [← hf]
  rcases lt_or_gt_of_ne (f.injective.ne (show u0 ≠ u1 by decide)) with hlt | hlt
  · have hpos : 0 < cutwidthAt K2.induced f u0 := by
      rw [cutwidthAt_eq_card]
      exact Finset.card_pos.mpr ⟨(u0, u1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, hlt, hadj⟩⟩
    exact hpos.trans_le (cutwidthAt_le_cutwidthOfOrdering K2.induced f u0)
  · have hpos : 0 < cutwidthAt K2.induced f u1 := by
      rw [cutwidthAt_eq_card]
      exact Finset.card_pos.mpr ⟨(u1, u0), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, hlt, hadj.symm⟩⟩
    exact hpos.trans_le (cutwidthAt_le_cutwidthOfOrdering K2.induced f u1)

/-- Correctness of `simpleMaxCutToCutwidth`:
`simpleMaxCutToCutwidth x ∈ Cutwidth ↔ x ∈ SimpleMaxCut`. -/
theorem simpleMaxCutToCutwidth_mem_iff (x : SimpleMaxCutInstance) :
    simpleMaxCutToCutwidth x ∈ Cutwidth ↔ x ∈ SimpleMaxCut := by
  classical
  rw [simpleMaxCutToCutwidth]
  set V := x.graph.distinctVertices
  set n := V.length
  set m := x.graph.edges.length
  by_cases hkm : x.bound ≤ m
  · simp only [hkm, decide_true, ↓reduceIte]
    set h := n + m + 1
    set N := 2 * h
    let edges : List (ℕ × ℕ) :=
      (List.range N).flatMap fun i ↦
        (List.range N).flatMap fun j ↦
          if decide (i < j) && !(decide (i < n) && decide (j < n) &&
              x.graph.adjBool (V.getD i 0) (V.getD j 0))
          then [(i, j)] else []
    let Hg : Graph := ⟨List.range N, edges⟩
    -- Build isomorphic graphs on `Fin n` and `Fin (2 * h)`
    let eG_eq : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
    let Gfin : SimpleGraph (Fin n) :=
      { Adj := fun a b ↦ x.graph.induced.Adj (eG_eq a) (eG_eq b)
        symm := ⟨fun _ _ hab ↦ hab.symm⟩
        loopless := ⟨fun _ hab ↦ x.graph.induced.loopless.irrefl _ hab⟩ }
    let eG : Gfin ≃g x.graph.induced :=
      { toEquiv := eG_eq
        map_rel_iff' := Iff.rfl }
    let Hfin : SimpleGraph (Fin (2 * h)) :=
      { Adj := fun a b ↦ a ≠ b ∧ ¬ ∃ (ha : a.val < n) (hb : b.val < n),
          Gfin.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        symm := ⟨fun _ _ ⟨hne, hnot⟩ ↦ ⟨hne.symm, fun ⟨hb, ha, hadj⟩ ↦ hnot ⟨ha, hb, hadj.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hmem_edges : ∀ i j : ℕ, (i, j) ∈ edges ↔
        i < N ∧ j < N ∧ i < j ∧ ¬ (i < n ∧ j < n ∧
          x.graph.adjBool (V.getD i 0) (V.getD j 0) = true) := by
      intro i j
      simp only [edges, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨a, ha, b, hb, hmem⟩
        by_cases hc : (decide (a < b) && !(decide (a < n) && decide (b < n) &&
            x.graph.adjBool (V.getD a 0) (V.getD b 0))) = true
        · simp only [hc, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
          refine ⟨ha, hb, hc.1, ?_⟩
          rintro ⟨hin, hjn, hadj⟩
          rcases hc.2 with (h1 | h2) | h3
          · exact h1 hin
          · exact h2 hjn
          · rw [h3] at hadj; exact Bool.noConfusion hadj
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
      · rintro ⟨hiN, hjN, hij, hnot⟩
        refine ⟨i, hiN, j, hjN, ?_⟩
        have hc : (decide (i < j) && !(decide (i < n) && decide (j < n) &&
            x.graph.adjBool (V.getD i 0) (V.getD j 0))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not]
          refine ⟨hij, ?_⟩
          by_cases hin : i < n
          · by_cases hjn : j < n
            · right
              cases hb : x.graph.adjBool (V.getD i 0) (V.getD j 0)
              · rfl
              · exact absurd ⟨hin, hjn, hb⟩ hnot
            · left; right; exact hjn
          · left; left; exact hin
        simp only [hc, ↓reduceIte, List.mem_singleton]
    have hadj_Gfin : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
        x.graph.adjBool (V.getD i 0) (V.getD j 0) = true ↔ Gfin.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro i j hi hj
      rw [adjBool_eq_true_iff]
      change x.graph.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0) ↔
        x.graph.toSimpleGraph.Adj (eG_eq ⟨i, hi⟩ : ℕ) (eG_eq ⟨j, hj⟩ : ℕ)
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
    let eH_eq : Fin (2 * h) ≃ {v // v ∈ Hg.vertices} :=
      { toFun := fun i ↦ ⟨i.val, List.mem_range.mpr i.isLt⟩
        invFun := fun v ↦ ⟨v.val, List.mem_range.mp v.2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    let eH : Hfin ≃g Hg.induced :=
      { toEquiv := eH_eq
        map_rel_iff' := by
          intro a b
          rw [induced_adj, toSimpleGraph_adj]
          simp only [eH_eq, Equiv.coe_fn_mk, Hfin, Hg, hmem_edges]
          constructor
          · rintro ⟨hne, ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩⟩
            · refine ⟨fun heq ↦ hne (congrArg Fin.val heq), ?_⟩
              rintro ⟨ha, hb, hadj⟩
              exact hnot ⟨ha, hb, (hadj_Gfin a.1 b.1 ha hb).mpr hadj⟩
            · refine ⟨fun heq ↦ hne (congrArg Fin.val heq), ?_⟩
              rintro ⟨ha, hb, hadj⟩
              exact hnot ⟨hb, ha, (hadj_Gfin b.1 a.1 hb ha).mpr hadj.symm⟩
          · rintro ⟨hne, hnot⟩
            have hne' : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
            refine ⟨hne', ?_⟩
            rcases lt_or_gt_of_ne hne' with hlt | hlt
            · left
              refine ⟨a.isLt, b.isLt, hlt, ?_⟩
              rintro ⟨ha, hb, hadj⟩
              exact hnot ⟨ha, hb, (hadj_Gfin a.1 b.1 ha hb).mp hadj⟩
            · right
              refine ⟨b.isLt, a.isLt, hlt, ?_⟩
              rintro ⟨hb, ha, hadj⟩
              exact hnot ⟨ha, hb, ((hadj_Gfin b.1 a.1 hb ha).mp hadj).symm⟩ }
    rw [mem_cutwidth_iff, mem_simpleMaxCut_iff]
    change cutwidth Hg.induced ≤ h * h - x.bound ↔
      ∃ S : Finset {v // v ∈ x.graph.vertices}, x.bound ≤ simpleCutSize x.graph.induced S
    rw [← cutwidth_iso_eq eH]
    -- Translate `SimpleMaxCut` to `Gfin`
    have hmc_iff : (∃ S : Finset {v // v ∈ x.graph.vertices},
        x.bound ≤ simpleCutSize x.graph.induced S) ↔
        ∃ S : Finset (Fin n), x.bound ≤ simpleCutSize Gfin S := by
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨S.map eG.symm.toEquiv.toEmbedding, ?_⟩
        rwa [simpleCutSize_iso_eq eG.symm S]
      · rintro ⟨S, hS⟩
        refine ⟨S.map eG.toEquiv.toEmbedding, ?_⟩
        rwa [simpleCutSize_iso_eq eG S]
    rw [hmc_iff]
    constructor
    · intro hcw
      obtain ⟨f, hf⟩ := cutwidth_le_iff.mp hcw
      have hcardH : Fintype.card (Fin (2 * h)) = 2 * h := Fintype.card_fin (2 * h)
      let v : Fin (2 * h) := f.symm ⟨h - 1, by omega⟩
      let P : Finset (Fin (2 * h)) := Finset.univ.filter fun u ↦ f u ≤ f v
      have hP_card : P.card = h := by
        have hbij : P.card = (Finset.univ.filter fun j : Fin (Fintype.card (Fin (2 * h))) ↦
            j.1 ≤ h - 1).card := by
          refine Finset.card_bij (fun u _ ↦ f u) ?_ ?_ ?_
          · intro u hu
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hfv : (f v).1 = h - 1 := by simp [v]
            exact hfv ▸ hu
          · intro u₁ _ u₂ _ heq; exact f.injective heq
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨f.symm j, ?_, f.apply_symm_apply j⟩
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, f.apply_symm_apply]
            have hfv : (f v).1 = h - 1 := by simp [v]
            change j.1 ≤ (f v).1; omega
        rw [hbij]
        have hrange : (Finset.univ.filter fun j : Fin (Fintype.card (Fin (2 * h))) ↦
            j.1 ≤ h - 1).card = (Finset.range h).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ heq; exact Fin.ext heq
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            refine ⟨⟨r, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hrange, Finset.card_range]
      let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
        (⟨u.val, by omega⟩ : Fin (2 * h)) ∈ P
      have hcomp := cut_complement_eq (h := h) (by omega) Gfin P
      change simpleCutSize Hfin P + simpleCutSize Gfin S = P.card * (2 * h - P.card) at hcomp
      rw [hP_card, show 2 * h - h = h by omega] at hcomp
      have hcut_le : simpleCutSize Hfin P ≤ h * h - x.bound := by
        rw [← cutwidthAt_eq_simpleCutSize Hfin f v]
        exact (cutwidthAt_le_cutwidthOfOrdering Hfin f v).trans hf
      refine ⟨S, ?_⟩
      have hxb : x.bound ≤ h * h := by
        have hmle : m ≤ h := by omega
        have hmh : m ≤ h * h := by nlinarith
        omega
      omega
    · rintro ⟨S, hS⟩
      let key : Fin (2 * h) → ℕ := fun a ↦
        if ha : a.1 < n then (if ⟨a.1, ha⟩ ∈ S then 0 else 2) else 1
      obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
      have hcw_le : cutwidth Hfin ≤ cutwidthOfOrdering Hfin f :=
        cutwidth_le_cutwidthOfOrdering Hfin f
      refine hcw_le.trans ?_
      rw [cutwidthOfOrdering_le_iff]
      intro v
      rw [cutwidthAt_eq_simpleCutSize]
      let P : Finset (Fin (2 * h)) := Finset.univ.filter fun u ↦ f u ≤ f v
      let SP : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
        (⟨u.val, by omega⟩ : Fin (2 * h)) ∈ P
      have hcomp := cut_complement_eq (h := h) (by omega) Gfin P
      change simpleCutSize Hfin P + simpleCutSize Gfin SP = P.card * (2 * h - P.card) at hcomp
      have hP_le : P.card ≤ 2 * h := by
        simpa [Fintype.card_fin] using Finset.card_le_univ P
      have hcard_n : (Finset.univ.filter fun a : Fin (2 * h) ↦ a.1 < n).card = n := by
        have hbij : (Finset.univ.filter fun a : Fin (2 * h) ↦ a.1 < n).card =
            (Finset.range n).card := by
          refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
          · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
          · intro a₁ _ a₂ _ heq; exact Fin.ext heq
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      -- Case split on `key v ∈ {0, 1, 2}`
      by_cases hv1 : key v = 1
      · have hSP_eq : SP = S := by
          ext u
          simp only [SP, P, Finset.mem_filter, Finset.mem_univ, true_and]
          let au : Fin (2 * h) := ⟨u.1, by omega⟩
          constructor
          · intro hle
            by_contra huS
            have hkey_au : key au = 2 := by simp [key, au, u.isLt, huS]
            have hlt : f v < f au := hf_mono v au (by omega)
            exact not_lt_of_ge hle hlt
          · intro huS
            have hkey_au : key au = 0 := by simp [key, au, u.isLt, huS]
            exact le_of_lt (hf_mono au v (by omega))
        rw [hSP_eq] at hcomp
        have hprod_le : P.card * (2 * h - P.card) ≤ h * h := by
          zify [hP_le]
          nlinarith [sq_nonneg ((P.card : ℤ) - (h : ℤ))]
        change simpleCutSize Hfin P ≤ h * h - x.bound
        omega
      · by_cases hv0 : key v = 0
        · have hsub_n : P.card ≤ n := by
            have hsub : P ⊆ Finset.univ.filter fun a : Fin (2 * h) ↦ a.1 < n := by
              intro a ha
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              by_contra hge
              have hkey_a : key a = 1 := by simp [key, hge]
              exact not_lt_of_ge ha (hf_mono v a (by omega))
            exact (Finset.card_le_card hsub).trans (le_of_eq hcard_n)
          have hprod_le : P.card * (2 * h - P.card) ≤ h * h - x.bound := by
            have hsq : P.card * (2 * h - P.card) + (h - P.card) * (h - P.card) = h * h := by
              zify [hP_le, show P.card ≤ h by omega]; ring
            have hdiff : m + 1 ≤ h - P.card := by omega
            have hbound_le : x.bound ≤ (h - P.card) * (h - P.card) := by nlinarith
            omega
          change simpleCutSize Hfin P ≤ h * h - x.bound
          omega
        · have hv2 : key v = 2 := by
            unfold key at hv1 hv0 ⊢
            split_ifs at hv1 hv0 ⊢ <;> omega
          have hcompl_le : 2 * h - P.card ≤ n := by
            have hsub : Pᶜ ⊆ Finset.univ.filter fun a : Fin (2 * h) ↦ a.1 < n := by
              intro a ha
              simp only [Finset.mem_compl, P, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at ha ⊢
              by_contra hge
              have hkey_a : key a = 1 := by simp [key, hge]
              exact not_lt_of_gt ha (hf_mono a v (by omega))
            have hc : Pᶜ.card = 2 * h - P.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            rw [← hc]
            exact (Finset.card_le_card hsub).trans (le_of_eq hcard_n)
          have hprod_le : P.card * (2 * h - P.card) ≤ h * h - x.bound := by
            have hsq : P.card * (2 * h - P.card) + (P.card - h) * (P.card - h) = h * h := by
              zify [hP_le, show h ≤ P.card by omega]; ring
            have hdiff : m + 1 ≤ P.card - h := by omega
            have hbound_le : x.bound ≤ (P.card - h) * (P.card - h) := by nlinarith
            omega
          change simpleCutSize Hfin P ≤ h * h - x.bound
          omega
  · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [mem_cutwidth_iff, mem_simpleMaxCut_iff]
    constructor
    · intro hcw
      dsimp only at hcw
      have := cutwidth_k2_pos
      omega
    · rintro ⟨S, hS⟩
      have := simpleCutSize_induced_le_edges x.graph S
      omega

/-- `simpleMaxCutToCutwidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simpleMaxCutToCutwidth :
    ComputableInPolyTime simpleMaxCutToCutwidth encSimpleMaxCut encCutwidth := by
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph)
      encSimpleMaxCut encGraph := encSimpleMaxCut_graph_polyTime (by fun_prop)
  have hV : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (length_list encNat).comp hV
  have hm : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.edges.length)
      encSimpleMaxCut encUnary :=
    (length_list (encPair encNat encNat)).comp (encGraph_edges_polyTime hG)
  have hh : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length + x.graph.edges.length + 1)
      encSimpleMaxCut encUnary :=
    unary_add.comp ((unary_add.comp (hn.prod hm)).prod (const 1))
  have hN : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        2 * (x.graph.distinctVertices.length + x.graph.edges.length + 1))
      encSimpleMaxCut encUnary :=
    unary_mul.comp ((const 2).prod hh)
  have hverts : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        List.range (2 * (x.graph.distinctVertices.length + x.graph.edges.length + 1)))
      encSimpleMaxCut (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hN)).of_enc_eq fun _ ↦
      congrArg (encList encNat) (List.map_id' _).symm
  have hedges : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let V := x.graph.distinctVertices
        let n := V.length
        let m := x.graph.edges.length
        let N := 2 * (n + m + 1)
        (List.range N).flatMap fun i ↦
          (List.range N).flatMap fun j ↦
            if decide (i < j) && !(decide (i < n) && decide (j < n) &&
                x.graph.adjBool (V.getD i 0) (V.getD j 0))
            then [(i, j)] else [])
      encSimpleMaxCut (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hN) ?_
    refine flatMapWithInput (range.comp (hN.comp (fst _ _))) ?_
    let E3 := encPair (encPair encSimpleMaxCut encUnary) encUnary
    have hx : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.1.1) E3 encSimpleMaxCut :=
      (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.1.2) E3 encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.2) E3 encUnary := snd _ _
    have h1 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ decide (q.1.2 < q.2)) E3 encBool :=
      unary_lt.comp (hi.prod hj)
    have h2 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦
          decide (q.1.2 < q.1.1.graph.distinctVertices.length)) E3 encBool :=
      unary_lt.comp (hi.prod (hn.comp hx))
    have h3 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦
          decide (q.2 < q.1.1.graph.distinctVertices.length)) E3 encBool :=
      unary_lt.comp (hj.prod (hn.comp hx))
    have hVi : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.1.2 0)
        E3 encNat := listGetDWithInput (hV.comp hx) hi 0
    have hVj : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
        E3 encNat := listGetDWithInput (hV.comp hx) hj 0
    have hadj : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦
          q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.1.2 0)
            (q.1.1.graph.distinctVertices.getD q.2 0)) E3 encBool :=
      computableInPolyTime_adjBool_comp (hG.comp hx) hVi hVj
    have hboolAnd : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
        (encPair encBool encBool) encBool := of_finite _
    have hboolNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
    have hcond : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦
          decide (q.1.2 < q.2) && !(decide (q.1.2 < q.1.1.graph.distinctVertices.length) &&
            decide (q.2 < q.1.1.graph.distinctVertices.length) &&
            q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.1.2 0)
              (q.1.1.graph.distinctVertices.getD q.2 0))) E3 encBool :=
      hboolAnd.comp (h1.prod (hboolNot.comp
        (hboolAnd.comp ((hboolAnd.comp (h2.prod h3)).prod hadj))))
    have hpair : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ [(q.1.2, q.2)]) E3
        (encList (encPair encNat encNat)) :=
      (cons _).comp ((((unary_to_binary.comp hi).prod (unary_to_binary.comp hj))).prod (const []))
    exact hcond.ite hpair (const [])
  have hbd : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.bound)
      encSimpleMaxCut encNat := encSimpleMaxCut_bound_polyTime (by fun_prop)
  have hbound_out : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        (x.graph.distinctVertices.length + x.graph.edges.length + 1) *
          (x.graph.distinctVertices.length + x.graph.edges.length + 1) - x.bound)
      encSimpleMaxCut encNat :=
    binary_sub.comp ((unary_to_binary.comp (unary_mul.comp (hh.prod hh))).prod hbd)
  have htest : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ decide (x.bound ≤ x.graph.edges.length))
      encSimpleMaxCut encBool :=
    binary_le.comp (hbd.prod (unary_to_binary.comp hm))
  exact htest.ite (encCutwidth_mk_polyTime (encGraph_mk_polyTime hverts hedges) hbound_out)
    (const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : CutwidthInstance))

/-- Polynomial-time many-one reduction from `SimpleMaxCut` to `Cutwidth`. -/
theorem polyTimeReducible_SimpleMaxCut_Cutwidth :
    PolyTimeReducible encSimpleMaxCut encCutwidth SimpleMaxCut Cutwidth :=
  ⟨simpleMaxCutToCutwidth, computableInPolyTime_simpleMaxCutToCutwidth,
    fun x ↦ (simpleMaxCutToCutwidth_mem_iff x).symm⟩

/-- **Cutwidth is NP-hard** (Gavril 1977; cited at `main.tex:440, 515`). -/
theorem cutwidth_npHard : NPHard encCutwidth Cutwidth :=
  simpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_Cutwidth

end SimpleMaxCutToCutwidth

/-! ### Step 3: `Cutwidth ≤_p FixedEndverticesCutwidth` (Theorem 3, `main.tex:503-516`) -/

section CutwidthToFixedEndvertices

/-- Many-one reduction from `Cutwidth` to `FixedEndverticesCutwidth`: re-index the `n` distinct
vertices of `G` as `0, …, n - 1` and adjoin two isolated fixed endvertices `n` and `n + 1`. -/
def cutwidthToFixedEndvertices (x : CutwidthInstance) : FixedEndverticesCutwidthInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let edges :=
    (List.range n).flatMap fun i ↦
      (List.range n).flatMap fun j ↦
        if decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)
        then [(i, j)] else []
  ⟨⟨List.range (n + 2), edges⟩, n, n + 1, x.bound⟩

private theorem fixedEndverticesCutwidth_addTwoIsolated {n : ℕ} (G : SimpleGraph (Fin n)) :
    let G' : SimpleGraph (Fin (n + 2)) :=
      { Adj := fun a b ↦ ∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨ha, _, hadj⟩ ↦ G.loopless.irrefl ⟨_, ha⟩ hadj⟩ }
    fixedEndverticesCutwidth G' ⟨n, by omega⟩ ⟨n + 1, by omega⟩ = cutwidth G := by
  classical
  intro G'
  have hne_u : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only at hval; omega
  apply le_antisymm
  · -- `fixedEndverticesCutwidth G' u w ≤ cutwidth G`
    obtain ⟨f, hf_eq⟩ := exists_cutwidthOfOrdering_eq_cutwidth G
    rw [fixedEndverticesCutwidth_le_iff hne_u, ← hf_eq]
    have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
    let key : Fin (n + 2) → ℕ := fun a ↦
      if ha : a.1 < n then (f ⟨a.1, ha⟩).1 + 1 else if a.1 = n then 0 else n + 1
    have hkey_inj : Function.Injective key := by
      intro a b heq
      dsimp only [key] at heq
      by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hf_eq' : f ⟨a.1, ha⟩ = f ⟨b.1, hb⟩ := Fin.ext (by omega)
        exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) (f.injective hf_eq'))
      · have hlt : (f ⟨a.1, ha⟩).1 < n := by have := (f ⟨a.1, ha⟩).isLt; omega
        simp only [ha, hb, ↓reduceDIte] at heq; split_ifs at heq; omega
      · have hlt : (f ⟨b.1, hb⟩).1 < n := by have := (f ⟨b.1, hb⟩).isLt; omega
        simp only [ha, hb, ↓reduceDIte] at heq; split_ifs at heq; omega
      · simp only [ha, hb, ↓reduceDIte] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
    obtain ⟨f', hf'_mono⟩ := exists_vertexOrdering_monotone key
    have hf'_lt : ∀ a b : Fin (n + 2), f' a < f' b ↔ key a < key b := by
      intro a b; constructor
      · intro hlt; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · exact not_lt_of_gt hlt (hf'_mono b a hgt)
        · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
      · exact fun hlt ↦ hf'_mono a b hlt
    have hf'_le : ∀ a b : Fin (n + 2), f' a ≤ f' b ↔ key a ≤ key b := fun a b ↦ by
      rw [← not_lt, ← not_lt, hf'_lt]
    have hfix : IsFixedEndverticesOrdering ⟨n, by omega⟩ ⟨n + 1, by omega⟩ f' := by
      rw [isFixedEndverticesOrdering_iff]
      intro v
      rw [hf'_le, hf'_le]
      have hk0 : key ⟨n, by omega⟩ = 0 := by simp [key]
      have hk1 : key ⟨n + 1, by omega⟩ = n + 1 := by simp [key]
      rw [hk0, hk1]
      refine ⟨Nat.zero_le _, ?_⟩
      dsimp only [key]
      split_ifs with hv
      · have := (f ⟨v.1, hv⟩).isLt; omega
      · omega
      · omega
    refine ⟨f', hfix, ?_⟩
    rw [cutwidthOfOrdering_le_iff]
    intro v
    by_cases hv : v.1 < n
    · have hcut : cutwidthAt G' f' v = cutwidthAt G f ⟨v.1, hv⟩ := by
        rw [cutwidthAt_eq_card, cutwidthAt_eq_card]
        refine Finset.card_bij (fun p _ ↦
          if hp : p.1.1 < n ∧ p.2.1 < n then (⟨p.1.1, hp.1⟩, ⟨p.2.1, hp.2⟩)
          else (⟨v.1, hv⟩, ⟨v.1, hv⟩)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hp ⊢
          obtain ⟨hle, hlt, ha, hb, hadj⟩ := hp
          simp only [ha, hb, and_self, ↓reduceDIte]
          rw [hf'_le] at hle; rw [hf'_lt] at hlt
          simp only [key, ha, hb, hv, ↓reduceDIte] at hle hlt
          exact ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega), hadj⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨_, _, ha₁, hb₁, _⟩ := (Finset.mem_filter.mp hp₁).2
          obtain ⟨_, _, ha₂, hb₂, _⟩ := (Finset.mem_filter.mp hp₂).2
          simp only [ha₁, hb₁, ha₂, hb₂, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', hf'_le, hf'_lt]
            refine ⟨?_, ?_, q.1.isLt, q.2.isLt, hq.2.2⟩
            · simp only [key, q.1.isLt, hv, ↓reduceDIte]
              exact Nat.add_le_add_right hq.1 1
            · simp only [key, hv, q.2.isLt, ↓reduceDIte]
              exact Nat.add_lt_add_right hq.2.1 1
          · simp [q.1.isLt, q.2.isLt]
      rw [hcut]
      exact cutwidthAt_le_cutwidthOfOrdering G f ⟨v.1, hv⟩
    · have hzero : cutwidthAt G' f' v = 0 := by
        rw [cutwidthAt_eq_card]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _
        rintro ⟨hle, hlt, ha, hb, _⟩
        rw [hf'_le] at hle; rw [hf'_lt] at hlt
        by_cases hvn : v.1 = n
        · simp only [key, ha, hv, ↓reduceDIte] at hle
          simp only [hvn, ↓reduceIte] at hle; omega
        · have hltb : (f ⟨p.2.1, hb⟩).1 < n := by have := (f ⟨p.2.1, hb⟩).isLt; omega
          simp only [key, hb, hv, ↓reduceDIte, hvn, ↓reduceIte] at hlt; omega
      rw [hzero]; exact Nat.zero_le _
  · -- `cutwidth G ≤ fixedEndverticesCutwidth G' u w`
    obtain ⟨f', _, hf'_le⟩ := (fixedEndverticesCutwidth_le_iff hne_u).mp le_rfl
    obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone (fun a : Fin n ↦ (f' ⟨a.1, by omega⟩).1)
    have hf_iff : ∀ a b : Fin n, f a < f b ↔ f' ⟨a.1, by omega⟩ < f' ⟨b.1, by omega⟩ := by
      intro a b
      constructor
      · intro hlt
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · exact not_lt_of_gt hlt (hf_mono b a hgt)
        · have hfin : (⟨b.1, by omega⟩ : Fin (n + 2)) = ⟨a.1, by omega⟩ := f'.injective heq
          have hab : b = a := Fin.ext (congrArg (fun x : Fin (n + 2) ↦ x.val) hfin)
          exact lt_irrefl _ (hab ▸ hlt)
      · exact fun hlt ↦ hf_mono a b hlt
    refine (cutwidth_le_cutwidthOfOrdering G f).trans (le_trans ?_ hf'_le)
    rw [cutwidthOfOrdering_le_iff]
    intro v
    have hcut : cutwidthAt G f v = cutwidthAt G' f' ⟨v.1, by omega⟩ := by
      rw [cutwidthAt_eq_card, cutwidthAt_eq_card]
      refine Finset.card_bij (fun p _ ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hp ⊢
        refine ⟨?_, (hf_iff v p.2).mp hp.2.1, p.1.isLt, p.2.isLt, hp.2.2⟩
        rcases lt_or_eq_of_le hp.1 with hlt | heq
        · exact le_of_lt ((hf_iff p.1 v).mp hlt)
        · have hpv : (⟨p.1.1, by omega⟩ : Fin (n + 2)) = ⟨v.1, by omega⟩ :=
            Fin.ext (congrArg (fun x : Fin n ↦ x.val) (f.injective heq))
          rw [hpv]
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hq
        obtain ⟨hle, hlt, ha, hb, hadj⟩ := hq
        refine ⟨(⟨q.1.1, ha⟩, ⟨q.2.1, hb⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, (hf_iff v ⟨q.2.1, hb⟩).mpr hlt, hadj⟩
        rcases lt_or_eq_of_le hle with hlt' | heq
        · exact le_of_lt ((hf_iff ⟨q.1.1, ha⟩ v).mpr hlt')
        · have hq1 : q.1 = ⟨v.1, by omega⟩ := f'.injective heq
          have hqv : (⟨q.1.1, ha⟩ : Fin n) = v :=
            Fin.ext (congrArg (fun x : Fin (n + 2) ↦ x.val) hq1)
          rw [hqv]
    rw [hcut]
    exact cutwidthAt_le_cutwidthOfOrdering G' f' ⟨v.1, by omega⟩

/-- Correctness of the many-one reduction `cutwidthToFixedEndvertices`. -/
theorem cutwidthToFixedEndvertices_mem_iff (x : CutwidthInstance) :
    cutwidthToFixedEndvertices x ∈ FixedEndverticesCutwidth ↔ x ∈ Cutwidth := by
  classical
  rw [cutwidthToFixedEndvertices, FixedEndverticesCutwidth, Cutwidth, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq]
  set V := x.graph.distinctVertices
  set n := V.length
  let edges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i ↦
      (List.range n).flatMap fun j ↦
        if decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)
        then [(i, j)] else []
  let Gg : Graph := ⟨List.range (n + 2), edges⟩
  have hmem_edges : ∀ i j : ℕ, (i, j) ∈ edges ↔
      i < n ∧ j < n ∧ i < j ∧ x.graph.adjBool (V.getD i 0) (V.getD j 0) = true := by
    intro i j
    simp only [edges, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨a, ha, b, hb, hmem⟩
      by_cases hc : (decide (a < b) && x.graph.adjBool (V.getD a 0) (V.getD b 0)) = true
      · simp only [hc, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨ha, hb, hc.1, hc.2⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
    · rintro ⟨hi, hj, hij, hadj⟩
      refine ⟨i, hi, j, hj, ?_⟩
      simp only [hij, decide_true, hadj, Bool.and_self, ↓reduceIte, List.mem_singleton]
  let eG_eq : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
  let Gfin : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ x.graph.induced.Adj (eG_eq a) (eG_eq b)
      symm := ⟨fun _ _ hab ↦ hab.symm⟩
      loopless := ⟨fun _ hab ↦ x.graph.induced.loopless.irrefl _ hab⟩ }
  let eG : Gfin ≃g x.graph.induced := { toEquiv := eG_eq, map_rel_iff' := Iff.rfl }
  let G' : SimpleGraph (Fin (n + 2)) :=
    { Adj := fun a b ↦ ∃ (ha : a.val < n) (hb : b.val < n), Gfin.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
      symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨ha, _, hadj⟩ ↦ Gfin.loopless.irrefl ⟨_, ha⟩ hadj⟩ }
  have hadj_Gfin : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      x.graph.adjBool (V.getD i 0) (V.getD j 0) = true ↔ Gfin.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    rw [adjBool_eq_true_iff]
    change x.graph.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0) ↔
      x.graph.toSimpleGraph.Adj (eG_eq ⟨i, hi⟩ : ℕ) (eG_eq ⟨j, hj⟩ : ℕ)
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
  let eH_eq : Fin (n + 2) ≃ {v // v ∈ Gg.vertices} :=
    { toFun := fun i ↦ ⟨i.val, List.mem_range.mpr i.isLt⟩
      invFun := fun v ↦ ⟨v.val, List.mem_range.mp v.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eH : G' ≃g Gg.induced :=
    { toEquiv := eH_eq
      map_rel_iff' := by
        intro a b
        rw [induced_adj, toSimpleGraph_adj]
        simp only [eH_eq, Equiv.coe_fn_mk, G', Gg, hmem_edges]
        constructor
        · rintro ⟨_, ⟨ha, hb, _, hadj⟩ | ⟨hb, ha, _, hadj⟩⟩
          · exact ⟨ha, hb, (hadj_Gfin a.1 b.1 ha hb).mp hadj⟩
          · exact ⟨ha, hb, ((hadj_Gfin b.1 a.1 hb ha).mp hadj).symm⟩
        · rintro ⟨ha, hb, hadj⟩
          have hne : a.1 ≠ b.1 := fun h ↦
            have hfin : (⟨a.1, ha⟩ : Fin n) = ⟨b.1, hb⟩ := Fin.ext h
            Gfin.loopless.irrefl ⟨a.1, ha⟩ (hfin ▸ hadj)
          refine ⟨hne, ?_⟩
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inl ⟨ha, hb, hlt, (hadj_Gfin a.1 b.1 ha hb).mpr hadj⟩
          · exact Or.inr ⟨hb, ha, hlt, (hadj_Gfin b.1 a.1 hb ha).mpr hadj.symm⟩ }
  have hu : n ∈ Gg.vertices := List.mem_range.mpr (by omega)
  have hw : n + 1 ∈ Gg.vertices := List.mem_range.mpr (by omega)
  have hfe_iso : fixedEndverticesCutwidth Gg.induced ⟨n, hu⟩ ⟨n + 1, hw⟩ =
      fixedEndverticesCutwidth G' ⟨n, by omega⟩ ⟨n + 1, by omega⟩ := by
    have hne1 : (⟨n, hu⟩ : {v // v ∈ Gg.vertices}) ≠ ⟨n + 1, hw⟩ := fun h ↦ by
      have hval := congrArg Subtype.val h; dsimp only at hval; omega
    have hne2 : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp only at hval; omega
    apply le_antisymm
    · obtain ⟨f, hfix, hle⟩ := (fixedEndverticesCutwidth_le_iff (G := G') hne2).mp le_rfl
      refine (fixedEndverticesCutwidth_le_iff (G := Gg.induced) hne1).mpr
        ⟨f.congr eH.toEquiv, ?_, ?_⟩
      · rw [isFixedEndverticesOrdering_iff]
        intro v
        have h1 := isFixedEndverticesOrdering_iff.mp hfix (eH.symm v)
        rw [VertexOrdering.congr_le_iff, VertexOrdering.congr_le_iff]
        simpa [eH, eH_eq] using h1
      · rwa [cutwidthOfOrdering_congr_iso eH f]
    · obtain ⟨f, hfix, hle⟩ := (fixedEndverticesCutwidth_le_iff (G := Gg.induced) hne1).mp le_rfl
      refine (fixedEndverticesCutwidth_le_iff (G := G') hne2).mpr
        ⟨f.congr eH.symm.toEquiv, ?_, ?_⟩
      · rw [isFixedEndverticesOrdering_iff]
        intro v
        rw [VertexOrdering.congr_le_iff, VertexOrdering.congr_le_iff]
        exact isFixedEndverticesOrdering_iff.mp hfix (eH v)
      · rwa [cutwidthOfOrdering_congr_iso eH.symm f]
  have hcw_eq : cutwidth x.graph.induced = cutwidth Gfin := (cutwidth_iso_eq eG).symm
  constructor
  · rintro ⟨_, _, _, hle⟩
    change fixedEndverticesCutwidth Gg.induced ⟨n, hu⟩ ⟨n + 1, hw⟩ ≤ x.bound at hle
    rw [hfe_iso, fixedEndverticesCutwidth_addTwoIsolated Gfin] at hle
    rwa [hcw_eq]
  · intro hle
    refine ⟨hu, hw, show n ≠ n + 1 by omega, ?_⟩
    change fixedEndverticesCutwidth Gg.induced ⟨n, hu⟩ ⟨n + 1, hw⟩ ≤ x.bound
    rw [hfe_iso, fixedEndverticesCutwidth_addTwoIsolated Gfin, ← hcw_eq]
    exact hle

/-- `cutwidthToFixedEndvertices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cutwidthToFixedEndvertices :
    ComputableInPolyTime cutwidthToFixedEndvertices encCutwidth encFixedEndverticesCutwidth := by
  have hG : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph) encCutwidth encGraph := by
    fun_prop
  have hV : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices)
      encCutwidth (encList encNat) := computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices.length)
      encCutwidth encUnary := (length_list encNat).comp hV
  have hn2 : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices.length + 2)
      encCutwidth encUnary := unary_add.comp (hn.prod (const 2))
  have hverts : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ List.range (x.graph.distinctVertices.length + 2))
      encCutwidth (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hn2)).of_enc_eq fun _ ↦
      congrArg (encList encNat) (List.map_id' _).symm
  have hedges : ComputableInPolyTime
      (fun x : CutwidthInstance ↦
        let V := x.graph.distinctVertices
        let n := V.length
        (List.range n).flatMap fun i ↦
          (List.range n).flatMap fun j ↦
            if decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)
            then [(i, j)] else [])
      encCutwidth (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine flatMapWithInput (range.comp (hn.comp (fst _ _))) ?_
    let E3 := encPair (encPair encCutwidth encUnary) encUnary
    have hx : ComputableInPolyTime (fun q : (CutwidthInstance × ℕ) × ℕ ↦ q.1.1) E3 encCutwidth :=
      (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (CutwidthInstance × ℕ) × ℕ ↦ q.1.2) E3 encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime (fun q : (CutwidthInstance × ℕ) × ℕ ↦ q.2) E3 encUnary :=
      snd _ _
    have hlt : ComputableInPolyTime (fun q : (CutwidthInstance × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        E3 encBool := unary_lt.comp (hi.prod hj)
    have hVi : ComputableInPolyTime
        (fun q : (CutwidthInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.1.2 0)
        E3 encNat := listGetDWithInput (hV.comp hx) hi 0
    have hVj : ComputableInPolyTime
        (fun q : (CutwidthInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
        E3 encNat := listGetDWithInput (hV.comp hx) hj 0
    have hadj : ComputableInPolyTime
        (fun q : (CutwidthInstance × ℕ) × ℕ ↦
          q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.1.2 0)
            (q.1.1.graph.distinctVertices.getD q.2 0)) E3 encBool :=
      computableInPolyTime_adjBool_comp (hG.comp hx) hVi hVj
    have hboolAnd : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
        (encPair encBool encBool) encBool := of_finite _
    have hcond : ComputableInPolyTime
        (fun q : (CutwidthInstance × ℕ) × ℕ ↦
          decide (q.1.2 < q.2) && q.1.1.graph.adjBool
            (q.1.1.graph.distinctVertices.getD q.1.2 0)
            (q.1.1.graph.distinctVertices.getD q.2 0)) E3 encBool :=
      hboolAnd.comp (hlt.prod hadj)
    have hpair : ComputableInPolyTime (fun q : (CutwidthInstance × ℕ) × ℕ ↦ [(q.1.2, q.2)])
        E3 (encList (encPair encNat encNat)) :=
      (cons _).comp ((((unary_to_binary.comp hi).prod (unary_to_binary.comp hj))).prod (const []))
    exact hcond.ite hpair (const [])
  have hn_bin : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices.length)
      encCutwidth encNat := unary_to_binary.comp hn
  have hn1_bin : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ x.graph.distinctVertices.length + 1)
      encCutwidth encNat := unary_to_binary.comp (unary_add.comp (hn.prod (const 1)))
  exact encFixedEndverticesCutwidth_mk_polyTime (encGraph_mk_polyTime hverts hedges)
    hn_bin hn1_bin (by fun_prop)

/-- Polynomial-time many-one reduction from `Cutwidth` to `FixedEndverticesCutwidth`. -/
theorem polyTimeReducible_Cutwidth_FixedEndverticesCutwidth :
    PolyTimeReducible encCutwidth encFixedEndverticesCutwidth Cutwidth FixedEndverticesCutwidth :=
  ⟨cutwidthToFixedEndvertices, computableInPolyTime_cutwidthToFixedEndvertices,
    fun x ↦ (cutwidthToFixedEndvertices_mem_iff x).symm⟩

/-- **Theorem 3 (Many-one NP-hardness, `main.tex:503-505`)**:
The fixed-endvertices cutwidth problem is NP-hard (under polynomial-time many-one reductions). -/
theorem fixedEndverticesCutwidth_npHard :
    NPHard encFixedEndverticesCutwidth FixedEndverticesCutwidth :=
  cutwidth_npHard.trans polyTimeReducible_Cutwidth_FixedEndverticesCutwidth

/-- **Equation (13) reduction (`main.tex:511-515`)**:
`Cutwidth` reduces to `FixedEndverticesCutwidth` via a polynomial-time disjunctive truth-table
reduction querying all ordered pairs `(u, w)` of distinct declared vertices. -/
theorem polyTimeDTTReducible_Cutwidth_FixedEndverticesCutwidth :
    PolyTimeDTTReducible encCutwidth encFixedEndverticesCutwidth Cutwidth
      FixedEndverticesCutwidth := by
  let pairs : CutwidthInstance → List (ℕ × ℕ) := fun x ↦
    let V := x.graph.distinctVertices
    V.flatMap fun u ↦ V.map fun w ↦ (u, w)
  let r : CutwidthInstance → ℕ := fun x ↦
    if decide (2 ≤ x.graph.distinctVertices.length) then (pairs x).length else 1
  let yesInst : FixedEndverticesCutwidthInstance := ⟨⟨[0, 1], []⟩, 0, 1, 0⟩
  let q : CutwidthInstance × ℕ → FixedEndverticesCutwidthInstance := fun p ↦
    if decide (2 ≤ p.1.graph.distinctVertices.length) then
      let uw := (pairs p.1).getD p.2 (0, 0)
      ⟨p.1.graph, uw.1, uw.2, p.1.bound⟩
    else
      yesInst
  have hV : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices)
      encCutwidth (encList encNat) :=
    computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hpairs : ComputableInPolyTime pairs encCutwidth (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hV ?_
    refine mapWithInput (hV.comp (fst _ _)) ?_
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  have hge2 : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ decide (2 ≤ x.graph.distinctVertices.length))
      encCutwidth encBool :=
    unary_le.comp ((const 2).prod ((length_list encNat).comp hV))
  have hr : ComputableInPolyTime r encCutwidth encUnary :=
    hge2.ite ((length_list (encPair encNat encNat)).comp hpairs) (const 1)
  have hq : ComputableInPolyTime q (encPair encCutwidth encUnary) encFixedEndverticesCutwidth := by
    have huw : ComputableInPolyTime (fun p : CutwidthInstance × ℕ ↦ (pairs p.1).getD p.2 (0, 0))
        (encPair encCutwidth encUnary) (encPair encNat encNat) :=
      listGetDWithInput (hpairs.comp (fst _ _)) (snd _ _) (0, 0)
    have hbr : ComputableInPolyTime
        (fun p : CutwidthInstance × ℕ ↦
          let uw := (pairs p.1).getD p.2 (0, 0)
          (⟨p.1.graph, uw.1, uw.2, p.1.bound⟩ : FixedEndverticesCutwidthInstance))
        (encPair encCutwidth encUnary) encFixedEndverticesCutwidth :=
      encFixedEndverticesCutwidth_mk_polyTime
        (encCutwidth_graph_polyTime (fst _ _))
        ((fst _ _).comp huw) ((snd _ _).comp huw)
        (encCutwidth_bound_polyTime (fst _ _))
    exact (hge2.comp (fst _ _)).ite hbr (const yesInst)
  refine ⟨r, q, ⟨hr, hq⟩, fun x ↦ ?_⟩
  classical
  rw [Cutwidth, Set.mem_ofPred_eq]
  by_cases h2 : 2 ≤ x.graph.distinctVertices.length
  · have hcard : 2 ≤ Fintype.card {v // v ∈ x.graph.vertices} := by
      rwa [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    rw [cutwidth_le_iff_exists_fixedEndvertices (G := x.graph.induced) hcard]
    simp only [r, q, h2, decide_true, ↓reduceIte, FixedEndverticesCutwidth, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, w, huw, hle⟩
      have hu_mem : u.1 ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr u.2
      have hw_mem : w.1 ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr w.2
      have hp_mem : (u.1, w.1) ∈ pairs x := by
        simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        exact ⟨u.1, hu_mem, w.1, hw_mem, rfl, rfl⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp_mem
      refine ⟨i, hi, ?_⟩
      have hgd : (pairs x).getD i (0, 0) = (u.1, w.1) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]
      rw [hgd]
      exact ⟨u.2, w.2, fun h ↦ huw (Subtype.ext h), hle⟩
    · rintro ⟨i, hi, hu, hw, hne, hle⟩
      exact ⟨⟨((pairs x).getD i (0, 0)).1, hu⟩, ⟨((pairs x).getD i (0, 0)).2, hw⟩,
        fun h ↦ hne (congrArg Subtype.val h), hle⟩
  · have hcard : Fintype.card {v // v ∈ x.graph.vertices} < 2 := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]; omega
    have hcw0 : cutwidth x.graph.induced = 0 := by
      let _ : Subsingleton {v // v ∈ x.graph.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hf0 : cutwidthOfOrdering x.graph.induced (Fintype.equivFin _) = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [cutwidthOfOrdering_le_iff]
        intro v
        rw [cutwidthAt_eq_card, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨_, _, hadj⟩
        exact x.graph.induced.loopless.irrefl p.1 (Subsingleton.elim p.2 p.1 ▸ hadj)
      exact Nat.eq_zero_of_le_zero ((cutwidth_le_cutwidthOfOrdering _ _).trans (le_of_eq hf0))
    simp only [r, q, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hcw0, Nat.zero_le, true_iff]
    refine ⟨0, by omega, ?_⟩
    rw [FixedEndverticesCutwidth, Set.mem_ofPred_eq]
    refine ⟨by simp [yesInst], by simp [yesInst], by decide, ?_⟩
    let G0 : Graph := ⟨[0, 1], []⟩
    let u0 : {v // v ∈ G0.vertices} := ⟨0, by simp [G0]⟩
    let u1 : {v // v ∈ G0.vertices} := ⟨1, by simp [G0]⟩
    let key : {v // v ∈ G0.vertices} → ℕ := fun v ↦ v.1
    obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone key
    have hfix : IsFixedEndverticesOrdering u0 u1 f := by
      rw [isFixedEndverticesOrdering_iff]
      intro v
      have hv : v.1 = 0 ∨ v.1 = 1 := by simpa [G0] using v.2
      rcases hv with h | h
      · have hveq : v = u0 := Subtype.ext h
        subst hveq; exact ⟨le_rfl, le_of_lt (hf u0 u1 (by decide))⟩
      · have hveq : v = u1 := Subtype.ext h
        subst hveq; exact ⟨le_of_lt (hf u0 u1 (by decide)), le_rfl⟩
    have hzero : cutwidthOfOrdering G0.induced f = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [cutwidthOfOrdering_le_iff]
      intro v
      rw [cutwidthAt_eq_card, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨_, _, hadj⟩
      rw [induced_adj, toSimpleGraph_adj] at hadj
      simp [G0] at hadj
    exact (fixedEndverticesCutwidth_le_iff (by decide : u0 ≠ u1)).mpr ⟨f, hfix, le_of_eq hzero⟩

/-- **Theorem 3 (Turing NP-hardness via Equation (13), `main.tex:503-516`)**:
The fixed-endvertices cutwidth problem is NP-hard under polynomial-time Turing reductions,
obtained directly from Equation `(13)` via `polyTimeDTTReducible_Cutwidth_FixedEndverticesCutwidth`.
-/
theorem fixedEndverticesCutwidth_npTuringHard :
    NPTuringHard encFixedEndverticesCutwidth FixedEndverticesCutwidth :=
  cutwidth_npHard.polyTimeTuringHard_of_turing
    polyTimeDTTReducible_Cutwidth_FixedEndverticesCutwidth.polyTimeTuringReducible

/-- Concrete non-vacuity witness: the 3-vertex path `0 — 1 — 2` has fixed-endvertices cutwidth
at most `1` between endpoints `0` and `2`. -/
theorem fixedEndverticesCutwidth_path3_witness :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 2, 1⟩ : FixedEndverticesCutwidthInstance) ∈
      FixedEndverticesCutwidth := by
  classical
  let P3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  refine ⟨by simp, by simp, by decide, ?_⟩
  obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone (fun v : {v // v ∈ P3.vertices} ↦ v.1)
  have hf_lt : ∀ a b : {v // v ∈ P3.vertices}, f a < f b ↔ a.1 < b.1 := by
    intro a b; constructor
    · intro hlt; by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · exact not_lt_of_gt hlt (hf b a hgt)
      · exact lt_irrefl _ ((Subtype.ext heq) ▸ hlt)
    · exact fun hlt ↦ hf a b hlt
  have hf_le : ∀ a b : {v // v ∈ P3.vertices}, f a ≤ f b ↔ a.1 ≤ b.1 := fun a b ↦ by
    rw [← not_lt, ← not_lt, hf_lt]
  have hfix : IsFixedEndverticesOrdering (⟨0, by simp [P3]⟩ : {v // v ∈ P3.vertices})
      ⟨2, by simp [P3]⟩ f := by
    rw [isFixedEndverticesOrdering_iff]
    intro v
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [P3] using v.2
    rw [hf_le, hf_le]; change 0 ≤ v.1 ∧ v.1 ≤ 2; omega
  refine (fixedEndverticesCutwidth_le_iff (by decide)).mpr ⟨f, hfix, ?_⟩
  rw [cutwidthOfOrdering_le_iff]
  intro v
  rw [cutwidthAt_eq_card]
  have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [P3] using v.2
  rcases hv with hv0 | hv1 | hv2
  · have hsub : (Finset.univ.filter fun p : {v // v ∈ P3.vertices} × {v // v ∈ P3.vertices} ↦
        f p.1 ≤ f v ∧ f v < f p.2 ∧ P3.induced.Adj p.1 p.2) ⊆
        {(⟨0, by simp [P3]⟩, ⟨1, by simp [P3]⟩)} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_le, hf_lt, induced_adj,
        toSimpleGraph_adj, P3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rw [Finset.mem_singleton]
      rcases hp.2.2.2 with (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
      · omega
      · omega
      · omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun p : {v // v ∈ P3.vertices} × {v // v ∈ P3.vertices} ↦
        f p.1 ≤ f v ∧ f v < f p.2 ∧ P3.induced.Adj p.1 p.2) ⊆
        {(⟨1, by simp [P3]⟩, ⟨2, by simp [P3]⟩)} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_le, hf_lt, induced_adj,
        toSimpleGraph_adj, P3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rw [Finset.mem_singleton]
      rcases hp.2.2.2 with (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · omega
      · exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
      · omega
      · omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hemp : (Finset.univ.filter fun p : {v // v ∈ P3.vertices} × {v // v ∈ P3.vertices} ↦
        f p.1 ≤ f v ∧ f v < f p.2 ∧ P3.induced.Adj p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ ⟨_, hlt, _⟩
      have h2 : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.1 = 2 := by simpa [P3] using p.2.2
      rw [hf_lt] at hlt; omega
    rw [hemp, Finset.card_empty]; omega

end CutwidthToFixedEndvertices

end Papers.arxiv_2407_10171
