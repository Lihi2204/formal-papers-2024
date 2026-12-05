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
public import Papers.arxiv_2407_10171.CutwidthHardness
public import Papers.arxiv_2407_10171.GraphWidths

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_10171.CutwidthToPathwidthGadget

/-!
# NP-Hardness of Pathwidth and Fixed-Endbags Pathwidth (Theorem 6)

This module proves Theorem 6 (`main.tex:724-737`) unconditionally under standard Lean axioms:

1. **`Cutwidth ≤_p Pathwidth`**: given a `CutwidthInstance (G, k)` on `n` distinct vertices and
   `m` simple undirected edges with `k < m`, set `W = 2m + 1` and `B = W + m + k`, and construct
   `G_hat` from two cliques `L, R` of size `B` (each hosting one vertex `e_L, e_R` per edge
   `e ∈ E(G)` plus `W + k` dummies) and `n` vertex cliques `C_v` of size `W` completely joined to
   `e_L` and `e_R` for every incident edge `e`. Then `G_hat.pathwidth ≤ B - 1 ↔ cw(G) ≤ k`.
   Combined with `cutwidth_npHard`, this yields `pathwidth_npHard`.
2. **`Pathwidth ≤_p FixedEndbagsPathwidth`** (Theorem 6):
   - **Equation (15) disjunctive truth-table / Turing reduction** (`main.tex:732-736`): querying
     all singleton endbag pairs `({u}, {w})` via `vertexSeparation_le_iff_exists_fixedEndbags`,
     giving `polyTimeDTTReducible_Pathwidth_FixedEndbagsPathwidth` and
     `fixedEndbagsPathwidth_npTuringHard`.
   - **Many-one Karp reduction**: adjoining two isolated singleton endbags `{n}, {n + 1}`, proving
     the stronger `fixedEndbagsPathwidth_npHard` (`Cslib.Complexity.NPHard`).

## Main definitions

* `Papers.arxiv_2407_10171.PathwidthInstance`, `encPathwidth`, `Pathwidth`.
* `Papers.arxiv_2407_10171.FixedEndbagsPathwidthInstance`, `encFixedEndbagsPathwidth`,
  `FixedEndbagsPathwidth`.
* `Papers.arxiv_2407_10171.cutwidthToPathwidth`,
  `Papers.arxiv_2407_10171.pathwidthToFixedEndbags`.

## Main results

* `Papers.arxiv_2407_10171.pathwidth_npHard`: `Pathwidth` is NP-hard.
* `Papers.arxiv_2407_10171.polyTimeDTTReducible_Pathwidth_FixedEndbagsPathwidth`:
  Equation `(15)` polynomial-time disjunctive truth-table reduction (`main.tex:732-736`).
* `Papers.arxiv_2407_10171.fixedEndbagsPathwidth_npHard` and
  `Papers.arxiv_2407_10171.fixedEndbagsPathwidth_npTuringHard`: Theorem 6 (`main.tex:724-726`).
-/

public section

namespace Papers.arxiv_2407_10171

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Pathwidth and Fixed-Endbags Pathwidth decision problems -/

/-- An instance `(graph, bound)` of the **Pathwidth** decision problem (`main.tex:556`). -/
@[ext]
structure PathwidthInstance where
  /-- The undirected simple graph `G`. -/
  graph : Graph
  /-- Upper bound `k` on `pw(G)`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `PathwidthInstance`. -/
enc_structure encPathwidth : PathwidthInstance where
  graph : encGraph,
  bound : encNat

attribute [local fun_prop] encPathwidth_graph_polyTime encPathwidth_bound_polyTime
  encPathwidth_mk_polyTime

/-- Decision language for **Pathwidth** (`main.tex:556`): graphs `G` with `pw(G) ≤ bound`. -/
def Pathwidth : Set PathwidthInstance :=
  {x | x.graph.induced.pathwidth ≤ x.bound}

/-- Characterization of `Pathwidth` in terms of `vertexSeparation` via Kinnersley's theorem. -/
theorem mem_Pathwidth_iff_vertexSeparation {x : PathwidthInstance} :
    x ∈ Pathwidth ↔ vertexSeparation x.graph.induced ≤ x.bound := by
  rw [Pathwidth, Set.mem_ofPred_eq, vertexSeparation_eq_pathwidth]

/-- An instance `(graph, firstBag, lastBag, bound)` of **Fixed-endbags pathwidth**
(Problem 3, `main.tex:602-605`). -/
@[ext]
structure FixedEndbagsPathwidthInstance where
  /-- The undirected simple graph `G`. -/
  graph : Graph
  /-- Fixed first bag `U ⊆ V`. -/
  firstBag : List ℕ
  /-- Fixed last bag `W ⊆ V`. -/
  lastBag : List ℕ
  /-- Upper bound `k` on the fixed-endbags pathwidth. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `FixedEndbagsPathwidthInstance`. -/
enc_structure encFixedEndbagsPathwidth : FixedEndbagsPathwidthInstance where
  graph : encGraph,
  firstBag : (encList encNat),
  lastBag : (encList encNat),
  bound : encNat

attribute [local fun_prop] encFixedEndbagsPathwidth_graph_polyTime
  encFixedEndbagsPathwidth_firstBag_polyTime encFixedEndbagsPathwidth_lastBag_polyTime
  encFixedEndbagsPathwidth_bound_polyTime encFixedEndbagsPathwidth_mk_polyTime

/-- Decision language for **Problem (Fixed-endbags pathwidth)** (`main.tex:602-605`):
disjoint declared vertex subsets `U, W ⊆ V` with `fixedEndbagsPathwidth G U W ≤ bound`. -/
def FixedEndbagsPathwidth : Set FixedEndbagsPathwidthInstance :=
  {x | (∀ u ∈ x.firstBag, u ∈ x.graph.vertices) ∧
       (∀ w ∈ x.lastBag, w ∈ x.graph.vertices) ∧
       (∀ v, ¬ (v ∈ x.firstBag ∧ v ∈ x.lastBag)) ∧
       fixedEndbagsPathwidth x.graph.induced
         {v | v.1 ∈ x.firstBag} {v | v.1 ∈ x.lastBag} ≤ x.bound}

/-! ### Step 1: `Cutwidth ≤_p Pathwidth` -/

section CutwidthToPathwidth

/-- Canonical list of simple undirected edges `(i, j)` (`i < j < n`) of `G` indexed by
`G.distinctVertices`. -/
private def simpleUndirEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    (List.range n).flatMap fun j ↦
      if decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0) then [(i, j)] else []

/-- All edges `(base + a, base + b)` with `0 ≤ a < b < sz` forming a clique on `[base, base+sz)`. -/
private def cliqueEdges (base sz : ℕ) : List (ℕ × ℕ) :=
  (List.range sz).flatMap fun a ↦
    (List.range sz).flatMap fun b ↦
      if decide (a < b) then [(base + a, base + b)] else []

/-- Clique edges for all `n` vertex cliques `C_v` (`v < n`) starting at offset `2 * B`. -/
private def vertexCliqueEdges (B n W : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v ↦ cliqueEdges (2 * B + v * W) W

/-- Cross-edges joining edge-vertex `e` (`e_L`) and `B + e` (`e_R`) to every vertex in
`C_u` and `C_v` for the `e`-th edge `(u, v)` of `E`. -/
private def crossEdgeBlock (B W e u v : ℕ) : List (ℕ × ℕ) :=
  (List.range W).flatMap fun r ↦
    [(e, 2 * B + u * W + r), (e, 2 * B + v * W + r),
      (B + e, 2 * B + u * W + r), (B + e, 2 * B + v * W + r)]

private def allCrossEdges (E : List (ℕ × ℕ)) (B W : ℕ) : List (ℕ × ℕ) :=
  (List.range E.length).flatMap fun e ↦
    let uv := E.getD e (0, 0)
    crossEdgeBlock B W e uv.1 uv.2

/-- Polynomial-time many-one reduction from `Cutwidth` to `Pathwidth`. -/
def cutwidthToPathwidth (x : CutwidthInstance) : PathwidthInstance :=
  let n := x.graph.distinctVertices.length
  let E := simpleUndirEdges x.graph
  let m := E.length
  if decide (m ≤ x.bound) then
    ⟨⟨[], []⟩, 0⟩
  else
    let k := min m x.bound
    let W := 2 * m + 1
    let B := W + m + k
    let verts := List.range (2 * B + n * W)
    let edges := cliqueEdges 0 B ++ cliqueEdges B B ++
      vertexCliqueEdges B n W ++ allCrossEdges E B W
    ⟨⟨verts, edges⟩, B - 1⟩

private theorem mem_cliqueEdges_iff {base sz a b : ℕ} :
    (a, b) ∈ cliqueEdges base sz ↔
      base ≤ a ∧ a < base + sz ∧ base ≤ b ∧ b < base + sz ∧ a < b := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, hmem⟩
    by_cases hxy : decide (x < y) = true
    · simp only [hxy, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rw [decide_eq_true_eq] at hxy
      omega
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
  · rintro ⟨ha1, ha2, hb1, hb2, hab⟩
    refine ⟨a - base, by omega, b - base, by omega, ?_⟩
    simp only [show a - base < b - base by omega, decide_true, ↓reduceIte, List.mem_singleton,
      Prod.mk.injEq]
    omega

private theorem mem_vertexCliqueEdges_iff {B n W a b : ℕ} :
    (a, b) ∈ vertexCliqueEdges B n W ↔
      ∃ v < n, 2 * B + v * W ≤ a ∧ a < 2 * B + (v + 1) * W ∧
        2 * B + v * W ≤ b ∧ b < 2 * B + (v + 1) * W ∧ a < b := by
  simp only [vertexCliqueEdges, List.mem_flatMap, List.mem_range, mem_cliqueEdges_iff]
  constructor
  · rintro ⟨v, hv, h1, h2, h3, h4, h5⟩
    have hmul : (v + 1) * W = v * W + W := by ring
    exact ⟨v, hv, h1, by omega, h3, by omega, h5⟩
  · rintro ⟨v, hv, h1, h2, h3, h4, h5⟩
    have hmul : (v + 1) * W = v * W + W := by ring
    exact ⟨v, hv, h1, by omega, h3, by omega, h5⟩

private theorem mem_allCrossEdges_iff {E : List (ℕ × ℕ)} {B W a b : ℕ} :
    (a, b) ∈ allCrossEdges E B W ↔
      ∃ e : Fin E.length, let uv := E.getD e.1 (0, 0)
        (a = e.1 ∨ a = B + e.1) ∧
        ∃ r < W, b = 2 * B + uv.1 * W + r ∨ b = 2 * B + uv.2 * W + r := by
  simp only [allCrossEdges, crossEdgeBlock, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, r, hr, h⟩
    refine ⟨⟨e, he⟩, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, r, hr, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, r, hr, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, r, hr, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, r, hr, Or.inr rfl⟩
  · rintro ⟨⟨e, he⟩, ha, r, hr, hb⟩
    refine ⟨e, he, r, hr, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem mem_simpleUndirEdges_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ simpleUndirEdges G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
      G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) = true := by
  simp only [simpleUndirEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hmem⟩
    by_cases hc : (decide (a < b) &&
        G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)) = true
    · simp only [hc, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨ha, hb, hc.1, hc.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨i, hi, j, hj, ?_⟩
    simp only [hij, decide_true, hadj, Bool.and_self, ↓reduceIte, List.mem_singleton]

private theorem nodup_simpleUndirEdges (G : Graph) : (simpleUndirEdges G).Nodup := by
  unfold simpleUndirEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · split_ifs <;> simp
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab x hxa hxb
      simp only [List.getElem_range] at hxa hxb
      split_ifs at hxa <;> split_ifs at hxb <;> simp_all
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab x hxa hxb
    simp only [List.getElem_range, List.mem_flatMap, List.mem_range] at hxa hxb
    obtain ⟨j₁, _, h1⟩ := hxa
    obtain ⟨j₂, _, h2⟩ := hxb
    split_ifs at h1 <;> split_ifs at h2 <;> simp_all

/-- Correctness of `cutwidthToPathwidth`:
`cutwidthToPathwidth x ∈ Pathwidth ↔ x ∈ Cutwidth`. -/
theorem cutwidthToPathwidth_mem_iff (x : CutwidthInstance) :
    cutwidthToPathwidth x ∈ Pathwidth ↔ x ∈ Cutwidth := by
  classical
  rw [mem_cutwidth_iff]
  set V := x.graph.distinctVertices
  set n := V.length
  set E := simpleUndirEdges x.graph
  set m := E.length
  let eG_eq : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
  let Gfin : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ x.graph.induced.Adj (eG_eq a) (eG_eq b)
      symm := ⟨fun _ _ hab ↦ hab.symm⟩
      loopless := ⟨fun _ hab ↦ x.graph.induced.loopless.irrefl _ hab⟩ }
  let eG : Gfin ≃g x.graph.induced := { toEquiv := eG_eq, map_rel_iff' := Iff.rfl }
  have hcw_eq : cutwidth x.graph.induced = cutwidth Gfin := (cutwidth_iso_eq eG).symm
  have hadj_Gfin : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      x.graph.adjBool (V.getD i 0) (V.getD j 0) = true ↔ Gfin.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    rw [adjBool_eq_true_iff]
    change x.graph.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0) ↔
      x.graph.toSimpleGraph.Adj (eG_eq ⟨i, hi⟩ : ℕ) (eG_eq ⟨j, hj⟩ : ℕ)
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
  have hE_mem : ∀ e : Fin m, (E[e.1]).1 < n ∧ (E[e.1]).2 < n ∧ (E[e.1]).1 < (E[e.1]).2 ∧
      Gfin.Adj ⟨(E[e.1]).1, (mem_simpleUndirEdges_iff.mp (List.getElem_mem e.isLt)).1⟩
               ⟨(E[e.1]).2, (mem_simpleUndirEdges_iff.mp (List.getElem_mem e.isLt)).2.1⟩ := by
    intro e
    have h := mem_simpleUndirEdges_iff.mp (List.getElem_mem e.isLt)
    exact ⟨h.1, h.2.1, h.2.2.1, (hadj_Gfin _ _ h.1 h.2.1).mp h.2.2.2⟩
  let Efin : Fin m → Fin n × Fin n := fun e ↦
    (⟨(E[e.1]).1, (hE_mem e).1⟩, ⟨(E[e.1]).2, (hE_mem e).2.1⟩)
  by_cases hmk : m ≤ x.bound
  · have hcw_inst : cutwidthToPathwidth x = ⟨⟨[], []⟩, 0⟩ := by
      simp [cutwidthToPathwidth, hmk, E, m]
    rw [hcw_inst, Pathwidth, Set.mem_ofPred_eq]
    have hpw0 : (⟨[], []⟩ : Graph).induced.pathwidth = 0 := by
      have hle : (⟨[], []⟩ : Graph).induced.HasPathwidthLe 0 :=
        ⟨1, fun _ ↦ Set.univ, SimpleGraph.isPathDecomposition_trivial _,
          fun _ ↦ ⟨Set.finite_univ, by
            have h0 : Nat.card {v // v ∈ ([] : List ℕ)} = 0 := by
              rw [Nat.card_eq_fintype_card]
              have : IsEmpty {v // v ∈ ([] : List ℕ)} := ⟨fun ⟨_, h⟩ ↦ List.not_mem_nil h⟩
              exact Fintype.card_eq_zero
            rw [Set.ncard_univ, h0]; omega⟩⟩
      exact Nat.eq_zero_of_le_zero (SimpleGraph.pathwidth_le_iff.mpr hle)
    change (⟨[], []⟩ : Graph).induced.pathwidth ≤ 0 ↔ cutwidth x.graph.induced ≤ x.bound
    rw [hpw0, hcw_eq]
    have hcw_le_m : cutwidth Gfin ≤ m := by
      obtain ⟨f⟩ := nonempty_vertexOrdering (Fin n)
      refine (cutwidth_le_cutwidthOfOrdering Gfin f).trans ?_
      rw [cutwidthOfOrdering_le_iff]
      intro v
      rw [cutwidthAt_eq_card]
      have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦
          f p.1 ≤ f v ∧ f v < f p.2 ∧ Gfin.Adj p.1 p.2).card ≤ E.toFinset.card := by
        refine Finset.card_le_card_of_injOn
          (fun p ↦ if p.1 < p.2 then (p.1.1, p.2.1) else (p.2.1, p.1.1)) ?_ ?_
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_coe, List.mem_toFinset]
          dsimp only
          split_ifs with hlt
          · exact mem_simpleUndirEdges_iff.mpr ⟨p.1.isLt, p.2.isLt, hlt,
              (hadj_Gfin _ _ p.1.isLt p.2.isLt).mpr hp'.2.2⟩
          · have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Gfin.ne_of_adj hp'.2.2).symm
            exact mem_simpleUndirEdges_iff.mpr ⟨p.2.isLt, p.1.isLt, hgt,
              (hadj_Gfin _ _ p.2.isLt p.1.isLt).mpr hp'.2.2.symm⟩
        · intro p hp q hq heq
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          dsimp only at heq
          split_ifs at heq with h1 h2 h2
          · rw [Prod.mk.injEq] at heq; exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
          · rw [Prod.mk.injEq] at heq
            have hpq : p.1 = q.2 := Fin.ext heq.1
            have hle := hp'.1; rw [hpq] at hle; exact absurd hle (not_le_of_gt hq'.2.1)
          · rw [Prod.mk.injEq] at heq
            have hqp : q.1 = p.2 := Fin.ext heq.1.symm
            have hle := hq'.1; rw [hqp] at hle; exact absurd hle (not_le_of_gt hp'.2.1)
          · rw [Prod.mk.injEq] at heq; exact Prod.ext (Fin.ext heq.2) (Fin.ext heq.1)
      exact hcard.trans (List.toFinset_card_le E)
    omega
  · have hkm : x.bound < m := by omega
    have hmin : min m x.bound = x.bound := Nat.min_eq_right hkm.le
    set k := min m x.bound
    set W := 2 * m + 1
    set B := W + m + k
    let Hg : Graph := ⟨List.range (2 * B + n * W),
      cliqueEdges 0 B ++ cliqueEdges B B ++ vertexCliqueEdges B n W ++ allCrossEdges E B W⟩
    have hcw_inst : cutwidthToPathwidth x = ⟨Hg, B - 1⟩ := by
      simp [cutwidthToPathwidth, Hg, B, W, k, m, n, E, V, hmk]
    rw [hcw_inst, Pathwidth, Set.mem_ofPred_eq]
    let Hfin := cwHatGraph (W := W) (B := B) (by omega) Efin
    let eH_eq : Fin (2 * B + n * W) ≃ {v // v ∈ Hg.vertices} :=
      { toFun := fun i ↦ ⟨i.1, List.mem_range.mpr i.isLt⟩
        invFun := fun v ↦ ⟨v.1, List.mem_range.mp v.2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hW_pos : 0 < W := by omega
    have hgetD_E : ∀ e : Fin m, E.getD e.1 (0, 0) = ((Efin e).1.1, (Efin e).2.1) := fun e ↦ by
      simp [Efin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt]
    let eH : Hfin ≃g Hg.induced :=
      { toEquiv := eH_eq
        map_rel_iff' := by
          intro a b
          rw [induced_adj, toSimpleGraph_adj]
          simp only [eH_eq, Equiv.coe_fn_mk, Hg, List.mem_append, mem_cliqueEdges_iff,
            mem_vertexCliqueEdges_iff, mem_allCrossEdges_iff, Hfin, cwHatGraph_adj_iff]
          have hblock_rng : ∀ (u : Fin n) (x : ℕ),
              (∃ r < W, x = 2 * B + u.1 * W + r) ↔
                2 * B + u.1 * W ≤ x ∧ x < 2 * B + (u.1 + 1) * W := by
            intro u x
            have h1 : (u.1 + 1) * W = u.1 * W + W := by ring
            constructor
            · rintro ⟨r, hr, rfl⟩; omega
            · rintro ⟨h2, h3⟩; exact ⟨x - (2 * B + u.1 * W), by omega, by omega⟩
          constructor
          · rintro ⟨hne, h⟩
            refine ⟨fun heq ↦ hne (congrArg Fin.val heq), ?_⟩
            rcases h with (((h1 | h2) | h3) | h4) | (((h1 | h2) | h3) | h4)
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            · obtain ⟨v, hv, h1, h2, h3, h4, _⟩ := h3
              exact Or.inr (Or.inr (Or.inl ⟨⟨v, hv⟩, h1, h2, h3, h4⟩))
            · obtain ⟨e, ha, r, hr, hb⟩ := h4
              rw [hgetD_E e] at hb
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ha, ?_⟩)))
              rcases hb with hb | hb
              · exact Or.inl ((hblock_rng (Efin e).1 b.1).mp ⟨r, hr, hb⟩)
              · exact Or.inr ((hblock_rng (Efin e).2 b.1).mp ⟨r, hr, hb⟩)
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            · obtain ⟨v, hv, h1, h2, h3, h4, _⟩ := h3
              exact Or.inr (Or.inr (Or.inl ⟨⟨v, hv⟩, h3, h4, h1, h2⟩))
            · obtain ⟨e, hb, r, hr, ha⟩ := h4
              rw [hgetD_E e] at ha
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hb, ?_⟩)))
              rcases ha with ha | ha
              · exact Or.inl ((hblock_rng (Efin e).1 a.1).mp ⟨r, hr, ha⟩)
              · exact Or.inr ((hblock_rng (Efin e).2 a.1).mp ⟨r, hr, ha⟩)
          · rintro ⟨hne, h⟩
            have hne_val : a.1 ≠ b.1 := fun heq ↦ hne (Fin.ext heq)
            refine ⟨hne_val, ?_⟩
            by_cases hab : a.1 < b.1
            · rcases h with ⟨ha, hb⟩ | ⟨ha1, ha2, hb1, hb2⟩ | ⟨v, ha1, ha2, hb1, hb2⟩ |
                ⟨e, ha, hb⟩ | ⟨e, hb, ha⟩
              · exact Or.inl (Or.inl (Or.inl (Or.inl
                  ⟨by omega, by omega, by omega, by omega, hab⟩)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha1, by omega, hb1, by omega, hab⟩)))
              · exact Or.inl (Or.inl (Or.inr ⟨v.1, v.isLt, ha1, ha2, hb1, hb2, hab⟩))
              · refine Or.inl (Or.inr ⟨e, ha, ?_⟩)
                rcases hb with hb | hb
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).1 b.1).mpr hb
                  exact ⟨r, hr, Or.inl (by rw [hgetD_E e]; exact hreq)⟩
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).2 b.1).mpr hb
                  exact ⟨r, hr, Or.inr (by rw [hgetD_E e]; exact hreq)⟩
              · refine Or.inr (Or.inr ⟨e, hb, ?_⟩)
                rcases ha with ha | ha
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).1 a.1).mpr ha
                  exact ⟨r, hr, Or.inl (by rw [hgetD_E e]; exact hreq)⟩
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).2 a.1).mpr ha
                  exact ⟨r, hr, Or.inr (by rw [hgetD_E e]; exact hreq)⟩
            · have hba : b.1 < a.1 := by omega
              rcases h with ⟨ha, hb⟩ | ⟨ha1, ha2, hb1, hb2⟩ | ⟨v, ha1, ha2, hb1, hb2⟩ |
                ⟨e, ha, hb⟩ | ⟨e, hb, ha⟩
              · exact Or.inr (Or.inl (Or.inl (Or.inl
                  ⟨by omega, by omega, by omega, by omega, hba⟩)))
              · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hb1, by omega, ha1, by omega, hba⟩)))
              · exact Or.inr (Or.inl (Or.inr ⟨v.1, v.isLt, hb1, hb2, ha1, ha2, hba⟩))
              · refine Or.inl (Or.inr ⟨e, ha, ?_⟩)
                rcases hb with hb | hb
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).1 b.1).mpr hb
                  exact ⟨r, hr, Or.inl (by rw [hgetD_E e]; exact hreq)⟩
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).2 b.1).mpr hb
                  exact ⟨r, hr, Or.inr (by rw [hgetD_E e]; exact hreq)⟩
              · refine Or.inr (Or.inr ⟨e, hb, ?_⟩)
                rcases ha with ha | ha
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).1 a.1).mpr ha
                  exact ⟨r, hr, Or.inl (by rw [hgetD_E e]; exact hreq)⟩
                · obtain ⟨r, hr, hreq⟩ := (hblock_rng (Efin e).2 a.1).mpr ha
                  exact ⟨r, hr, Or.inr (by rw [hgetD_E e]; exact hreq)⟩ }
    change Hg.induced.pathwidth ≤ B - 1 ↔ cutwidth x.graph.induced ≤ x.bound
    rw [SimpleGraph.pathwidth_le_iff, ← eH.hasPathwidthLe_iff, hcw_eq, ← hmin]
    refine cwHatGraph_hasPathwidthLe_iff Gfin Efin (by omega)
      (fun e ↦ Fin.lt_def.mpr (hE_mem e).2.2.1) ?_ ?_
    · intro e₁ e₂ heq
      have hpair : E[e₁.1] = E[e₂.1] := Prod.ext (congrArg (fun p ↦ p.1.1) heq)
        (congrArg (fun p ↦ p.2.1) heq)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_simpleUndirEdges x.graph)).mp hpair)
    · intro u v huv
      constructor
      · intro hadj
        have hmem : (u.1, v.1) ∈ E := mem_simpleUndirEdges_iff.mpr
          ⟨u.isLt, v.isLt, huv, (hadj_Gfin _ _ u.isLt v.isLt).mpr hadj⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, hidx⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
        · change (E[idx]).1 = u.1; rw [hget]
        · change (E[idx]).2 = v.1; rw [hget]
      · rintro ⟨e, heq⟩
        have h1 : (Efin e).1 = u := congrArg Prod.fst heq
        have h2 : (Efin e).2 = v := congrArg Prod.snd heq
        rw [← h1, ← h2]
        exact (hE_mem e).2.2.2

private theorem computableInPolyTime_simpleUndirEdges :
    ComputableInPolyTime simpleUndirEdges encGraph (encList (encPair encNat encNat)) := by
  unfold simpleUndirEdges
  have hV : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices) encGraph (encList encNat) :=
    computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  refine flatMapWithInput (range.comp hn) ?_
  refine flatMapWithInput (range.comp (hn.comp (fst _ _))) ?_
  let E3 := encPair (encPair encGraph encUnary) encUnary
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1) E3 encGraph :=
    (fst _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) E3 encUnary :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) E3 encUnary := snd _ _
  have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2)) E3 encBool :=
    unary_lt.comp (hi.prod hj)
  have hVi : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0) E3 encNat :=
    listGetDWithInput (hV.comp hG) hi 0
  have hVj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0) E3 encNat :=
    listGetDWithInput (hV.comp hG) hj 0
  have hadj := computableInPolyTime_adjBool_comp hG hVi hVj
  have hboolAnd : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := of_finite _
  have hpair : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ [(q.1.2, q.2)]) E3
      (encList (encPair encNat encNat)) :=
    (cons _).comp (((unary_to_binary.comp hi).prod (unary_to_binary.comp hj)).prod (const []))
  exact (hboolAnd.comp (hlt.prod hadj)).ite hpair (const [])

private theorem computableInPolyTime_cliqueEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cliqueEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold cliqueEdges
  refine flatMapWithInput (range.comp (snd encUnary encUnary)) ?_
  refine flatMapWithInput (range.comp ((snd encUnary encUnary).comp (fst _ _))) ?_
  let E3 := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1) E3 encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) E3 encUnary :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) E3 encUnary := snd _ _
  have hlt : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (q.1.2 < q.2)) E3 encBool :=
    unary_lt.comp (ha.prod hb)
  have hpa : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 + q.1.2) E3 encNat :=
    unary_to_binary.comp (unary_add.comp (hbase.prod ha))
  have hpb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 + q.2) E3 encNat :=
    unary_to_binary.comp (unary_add.comp (hbase.prod hb))
  exact hlt.ite ((cons _).comp ((hpa.prod hpb).prod (const []))) (const [])

private theorem computableInPolyTime_vertexCliqueEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ vertexCliqueEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  unfold vertexCliqueEdges
  refine flatMapWithInput (range.comp ((snd encUnary encUnary).comp (fst _ _))) ?_
  let E4 := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hB : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1) E4 encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hW : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) E4 encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) E4 encUnary := snd _ _
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ 2 * q.1.1.1 + q.2 * q.1.2)
      E4 encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hB)).prod (unary_mul.comp (hv.prod hW)))
  exact computableInPolyTime_cliqueEdges.comp (hbase.prod hW)

private theorem computableInPolyTime_crossEdgeBlock :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ crossEdgeBlock p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  unfold crossEdgeBlock
  let E0 := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat)
  have hW0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ p.1.1.2) E0 encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  refine flatMapWithInput (range.comp hW0) ?_
  let E1 := encPair E0 encUnary
  have hB : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.1.1.1) E1 encNat :=
    unary_to_binary.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hW : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.1.1.2) E1 encNat :=
    unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have he : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.1.2) E1 encNat :=
    unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hu : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.2.1) E1 encNat :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.2.2) E1 encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hr : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.2) E1 encNat :=
    unary_to_binary.comp (snd _ _)
  have h2B := binary_mul.comp ((const 2).prod hB)
  have hBe := binary_add.comp (hB.prod he)
  have hbu := binary_add.comp ((binary_add.comp (h2B.prod (binary_mul.comp (hu.prod hW)))).prod hr)
  have hbv := binary_add.comp ((binary_add.comp (h2B.prod (binary_mul.comp (hv.prod hW)))).prod hr)
  exact (cons _).comp ((he.prod hbu).prod
    ((cons _).comp ((he.prod hbv).prod
      ((cons _).comp ((hBe.prod hbu).prod
        ((cons _).comp ((hBe.prod hbv).prod (const []))))))))

private theorem computableInPolyTime_allCrossEdges :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ allCrossEdges p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  unfold allCrossEdges
  let E0 := encPair (encPair (encList (encPair encNat encNat)) encUnary) encUnary
  have hE : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1) E0
      (encList (encPair encNat encNat)) := (fst _ _).comp (fst _ _)
  refine flatMapWithInput (range.comp ((length_list (encPair encNat encNat)).comp hE)) ?_
  let E1 := encPair E0 encUnary
  have hB : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) E1 encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hW : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) E1 encUnary :=
    (snd _ _).comp (fst _ _)
  have he : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) E1 encUnary :=
    snd _ _
  have huv : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD q.2 (0, 0))
      E1 (encPair encNat encNat) := listGetDWithInput (hE.comp (fst _ _)) he (0, 0)
  exact computableInPolyTime_crossEdgeBlock.comp (((hB.prod hW).prod he).prod huv)

/-- `cutwidthToPathwidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cutwidthToPathwidth :
    ComputableInPolyTime cutwidthToPathwidth encCutwidth encPathwidth := by
  have hG : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph) encCutwidth encGraph :=
    encCutwidth_graph_polyTime (by fun_prop)
  have hbd : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.bound) encCutwidth encNat :=
    encCutwidth_bound_polyTime (by fun_prop)
  have hn : ComputableInPolyTime (fun x : CutwidthInstance ↦ x.graph.distinctVertices.length)
      encCutwidth encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctVertices.comp hG)
  have hE : ComputableInPolyTime (fun x : CutwidthInstance ↦ simpleUndirEdges x.graph)
      encCutwidth (encList (encPair encNat encNat)) :=
    computableInPolyTime_simpleUndirEdges.comp hG
  have hm : ComputableInPolyTime (fun x : CutwidthInstance ↦ (simpleUndirEdges x.graph).length)
      encCutwidth encUnary := (length_list (encPair encNat encNat)).comp hE
  have hk : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ min (simpleUndirEdges x.graph).length x.bound)
      encCutwidth encUnary := binary_min_unary' hm hbd
  have hW : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ 2 * (simpleUndirEdges x.graph).length + 1)
      encCutwidth encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hm)).prod (const 1))
  have hB : ComputableInPolyTime
      (fun x : CutwidthInstance ↦
        2 * (simpleUndirEdges x.graph).length + 1 + (simpleUndirEdges x.graph).length +
          min (simpleUndirEdges x.graph).length x.bound)
      encCutwidth encUnary :=
    unary_add.comp ((unary_add.comp (hW.prod hm)).prod hk)
  have hN : ComputableInPolyTime
      (fun x : CutwidthInstance ↦
        let m := (simpleUndirEdges x.graph).length
        let W := 2 * m + 1
        let B := W + m + min m x.bound
        2 * B + x.graph.distinctVertices.length * W)
      encCutwidth encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hB)).prod (unary_mul.comp (hn.prod hW)))
  have hverts : ComputableInPolyTime
      (fun x : CutwidthInstance ↦
        let m := (simpleUndirEdges x.graph).length
        let W := 2 * m + 1
        let B := W + m + min m x.bound
        List.range (2 * B + x.graph.distinctVertices.length * W))
      encCutwidth (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hN)).of_enc_eq fun _ ↦
      congrArg (encList encNat) (List.map_id' _).symm
  have heL := computableInPolyTime_cliqueEdges.comp ((const 0).prod hB)
  have heR := computableInPolyTime_cliqueEdges.comp (hB.prod hB)
  have heV := computableInPolyTime_vertexCliqueEdges.comp ((hB.prod hn).prod hW)
  have heC := computableInPolyTime_allCrossEdges.comp ((hE.prod hB).prod hW)
  have hedges := (listAppend _).comp
    (((listAppend _).comp (((listAppend _).comp (heL.prod heR)).prod heV)).prod heC)
  have hbound := unary_to_binary.comp (unary_sub.comp (hB.prod (const 1)))
  have htest : ComputableInPolyTime
      (fun x : CutwidthInstance ↦ decide ((simpleUndirEdges x.graph).length ≤ x.bound))
      encCutwidth encBool :=
    binary_le.comp ((unary_to_binary.comp hm).prod hbd)
  exact htest.ite (const (⟨⟨[], []⟩, 0⟩ : PathwidthInstance))
    (encPathwidth_mk_polyTime (encGraph_mk_polyTime hverts hedges) hbound)

/-- Polynomial-time many-one reduction from `Cutwidth` to `Pathwidth`. -/
theorem polyTimeReducible_Cutwidth_Pathwidth :
    PolyTimeReducible encCutwidth encPathwidth Cutwidth Pathwidth :=
  ⟨cutwidthToPathwidth, computableInPolyTime_cutwidthToPathwidth,
    fun x ↦ (cutwidthToPathwidth_mem_iff x).symm⟩

/-- **Pathwidth is NP-hard** (Kashiwabara–Fujisawa / Ohtsuki et al. 1979; `main.tex:557, 736`). -/
theorem pathwidth_npHard : NPHard encPathwidth Pathwidth :=
  cutwidth_npHard.trans polyTimeReducible_Cutwidth_Pathwidth

end CutwidthToPathwidth

/-! ### Step 2: `Pathwidth ≤_p FixedEndbagsPathwidth` (Theorem 6, `main.tex:724-737`) -/

section PathwidthToFixedEndbags

/-- Many-one reduction from `Pathwidth` to `FixedEndbagsPathwidth`: re-index the `n` distinct
vertices of `G` as `0, …, n - 1` and adjoin two isolated singleton endbags `{n}` and `{n + 1}`. -/
def pathwidthToFixedEndbags (x : PathwidthInstance) : FixedEndbagsPathwidthInstance :=
  let n := x.graph.distinctVertices.length
  ⟨⟨List.range (n + 2), simpleUndirEdges x.graph⟩, [n], [n + 1], x.bound⟩

private theorem fixedEndbagsPathwidth_addTwoIsolated {n : ℕ} (G : SimpleGraph (Fin n)) :
    let G' : SimpleGraph (Fin (n + 2)) :=
      { Adj := fun a b ↦ ∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨ha, _, hadj⟩ ↦ G.loopless.irrefl ⟨_, ha⟩ hadj⟩ }
    fixedEndbagsPathwidth G' {⟨n, by omega⟩} {⟨n + 1, by omega⟩} = vertexSeparation G := by
  classical
  intro G'
  have hne_u : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only at hval; omega
  have hdisj : Disjoint ({⟨n, by omega⟩} : Set (Fin (n + 2))) {⟨n + 1, by omega⟩} :=
    Set.disjoint_singleton.mpr hne_u
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  apply le_antisymm
  · obtain ⟨f, hf_eq⟩ := exists_pathwidthOfOrdering_eq_vertexSeparation G
    rw [fixedEndbagsPathwidth_le_iff hdisj, ← hf_eq]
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
    have hfix : IsFixedEndbagsOrdering {⟨n, by omega⟩} {⟨n + 1, by omega⟩} f' := by
      rw [isFixedEndbagsOrdering_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hvU _
        rw [Set.mem_singleton_iff] at hu; subst hu
        rw [hf'_lt]
        have hk0 : key ⟨n, by omega⟩ = 0 := by simp [key]
        have hne : v.1 ≠ n := fun h ↦ hvU (Fin.ext h)
        rw [hk0]; dsimp only [key]; split_ifs <;> omega
      · intro v _ hvW w hw
        rw [Set.mem_singleton_iff] at hw; subst hw
        rw [hf'_lt]
        have hk1 : key ⟨n + 1, by omega⟩ = n + 1 := by simp [key]
        have hne : v.1 ≠ n + 1 := fun h ↦ hvW (Fin.ext h)
        rw [hk1]; dsimp only [key]
        split_ifs with hv
        · have := (f ⟨v.1, hv⟩).isLt; omega
        · omega
        · omega
      · intro u hu w hw
        rw [Set.mem_singleton_iff] at hu hw; subst hu; subst hw
        rw [hf'_lt]; simp [key]
    refine ⟨f', hfix, pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
    by_cases hv : v.1 < n
    · have hpw : pathwidthAt G' f' v = pathwidthAt G f ⟨v.1, hv⟩ := by
        rw [pathwidthAt_eq_card, pathwidthAt_eq_card]
        refine Finset.card_bij (fun u _ ↦
          if hu : u.1 < n then ⟨u.1, hu⟩ else ⟨v.1, hv⟩) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hu ⊢
          obtain ⟨hle, w, hlt, ha, hb, hadj⟩ := hu
          simp only [ha, ↓reduceDIte]
          rw [hf'_le] at hle; rw [hf'_lt] at hlt
          simp only [key, ha, hb, hv, ↓reduceDIte] at hle hlt
          exact ⟨Fin.le_def.mpr (by omega), ⟨w.1, hb⟩, Fin.lt_def.mpr (by omega), hadj⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨_, _, _, ha₁, _, _⟩ := (Finset.mem_filter.mp hu₁).2
          obtain ⟨_, _, _, ha₂, _, _⟩ := (Finset.mem_filter.mp hu₂).2
          simp only [ha₁, ha₂, ↓reduceDIte, Fin.mk.injEq] at heq
          exact Fin.ext heq
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨hle, w, hlt, hadj⟩ := hu
          refine ⟨⟨u.1, by omega⟩, ?_, by simp [u.isLt]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', hf'_le, hf'_lt]
          refine ⟨?_, ⟨w.1, by omega⟩, ?_, u.isLt, w.isLt, hadj⟩
          · simp only [key, u.isLt, hv, ↓reduceDIte]; exact Nat.add_le_add_right hle 1
          · simp only [key, hv, w.isLt, ↓reduceDIte]; exact Nat.add_lt_add_right hlt 1
      rw [hpw]; exact pathwidthAt_le_pathwidthOfOrdering G f ⟨v.1, hv⟩
    · have hzero : pathwidthAt G' f' v = 0 := by
        rw [pathwidthAt_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hle, w, hlt, ha, hb, _⟩
        rw [hf'_le] at hle; rw [hf'_lt] at hlt
        by_cases hvn : v.1 = n
        · simp only [key, ha, hv, ↓reduceDIte] at hle
          simp only [hvn, ↓reduceIte] at hle; omega
        · have hltb : (f ⟨w.1, hb⟩).1 < n := by have := (f ⟨w.1, hb⟩).isLt; omega
          simp only [key, hb, hv, ↓reduceDIte, hvn, ↓reduceIte] at hlt; omega
      rw [hzero]; exact Nat.zero_le _
  · obtain ⟨f', _, hf'_le⟩ := (fixedEndbagsPathwidth_le_iff (G := G') hdisj).mp le_rfl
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
    refine (vertexSeparation_le_pathwidthOfOrdering G f).trans (le_trans ?_ hf'_le)
    rw [pathwidthOfOrdering_le_iff]
    intro v
    have hpw : pathwidthAt G f v = pathwidthAt G' f' ⟨v.1, by omega⟩ := by
      rw [pathwidthAt_eq_card, pathwidthAt_eq_card]
      refine Finset.card_bij (fun u _ ↦ ⟨u.1, by omega⟩) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hu ⊢
        obtain ⟨hle, w, hlt, hadj⟩ := hu
        refine ⟨?_, ⟨w.1, by omega⟩, (hf_iff v w).mp hlt, u.isLt, w.isLt, hadj⟩
        rcases lt_or_eq_of_le hle with h | heq
        · exact le_of_lt ((hf_iff u v).mp h)
        · have huv : (⟨u.1, by omega⟩ : Fin (n + 2)) = ⟨v.1, by omega⟩ :=
            Fin.ext (congrArg (fun x : Fin n ↦ x.val) (f.injective heq))
          rw [huv]
      · intro _ _ _ _ heq; exact Fin.ext (congrArg (fun x : Fin (n + 2) ↦ x.val) heq)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hu
        obtain ⟨hle, w, hlt, ha, hb, hadj⟩ := hu
        refine ⟨⟨u.1, ha⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ⟨w.1, hb⟩, (hf_iff v ⟨w.1, hb⟩).mpr hlt, hadj⟩
        rcases lt_or_eq_of_le hle with h | heq
        · exact le_of_lt ((hf_iff ⟨u.1, ha⟩ v).mpr h)
        · have hu1 : u = ⟨v.1, by omega⟩ := f'.injective heq
          have huv : (⟨u.1, ha⟩ : Fin n) = v :=
            Fin.ext (congrArg (fun x : Fin (n + 2) ↦ x.val) hu1)
          rw [huv]
    rw [hpw]; exact pathwidthAt_le_pathwidthOfOrdering G' f' ⟨v.1, by omega⟩

/-- Correctness of the many-one reduction `pathwidthToFixedEndbags`. -/
theorem pathwidthToFixedEndbags_mem_iff (x : PathwidthInstance) :
    pathwidthToFixedEndbags x ∈ FixedEndbagsPathwidth ↔ x ∈ Pathwidth := by
  classical
  rw [pathwidthToFixedEndbags, FixedEndbagsPathwidth, mem_Pathwidth_iff_vertexSeparation,
    Set.mem_ofPred_eq]
  set V := x.graph.distinctVertices
  set n := V.length
  let Gg : Graph := ⟨List.range (n + 2), simpleUndirEdges x.graph⟩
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
        simp only [eH_eq, Equiv.coe_fn_mk, G', Gg, mem_simpleUndirEdges_iff]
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
  have hfe_iso : fixedEndbagsPathwidth Gg.induced {v | v.1 ∈ [n]} {v | v.1 ∈ [n + 1]} =
      fixedEndbagsPathwidth G' {⟨n, by omega⟩} {⟨n + 1, by omega⟩} := by
    have hdisj1 : Disjoint ({v : {v // v ∈ Gg.vertices} | v.1 ∈ [n]})
        {v : {v // v ∈ Gg.vertices} | v.1 ∈ [n + 1]} := by
      rw [Set.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    have hdisj2 : Disjoint ({⟨n, by omega⟩} : Set (Fin (n + 2))) {⟨n + 1, by omega⟩} :=
      Set.disjoint_singleton.mpr (fun h ↦ by have hval := congrArg Fin.val h; dsimp at hval; omega)
    apply le_antisymm
    · obtain ⟨f, hfix, hle⟩ := (fixedEndbagsPathwidth_le_iff (G := G') hdisj2).mp le_rfl
      obtain ⟨h1, h2, h3⟩ := isFixedEndbagsOrdering_iff.mp hfix
      refine (fixedEndbagsPathwidth_le_iff (G := Gg.induced) hdisj1).mpr
        ⟨f.congr eH.toEquiv, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u hu v hvU hvW
        rw [VertexOrdering.congr_lt_iff]
        exact h1 (eH.symm u) (by simpa [eH, eH_eq, Fin.ext_iff] using hu) (eH.symm v)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvU)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvW)
      · intro v hvU hvW w hw
        rw [VertexOrdering.congr_lt_iff]
        exact h2 (eH.symm v) (by simpa [eH, eH_eq, Fin.ext_iff] using hvU)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvW) (eH.symm w)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hw)
      · intro u hu w hw
        rw [VertexOrdering.congr_lt_iff]
        exact h3 (eH.symm u) (by simpa [eH, eH_eq, Fin.ext_iff] using hu) (eH.symm w)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hw)
      · rwa [pathwidthOfOrdering_congr_iso eH f]
    · obtain ⟨f, hfix, hle⟩ := (fixedEndbagsPathwidth_le_iff (G := Gg.induced) hdisj1).mp le_rfl
      obtain ⟨h1, h2, h3⟩ := isFixedEndbagsOrdering_iff.mp hfix
      refine (fixedEndbagsPathwidth_le_iff (G := G') hdisj2).mpr
        ⟨f.congr eH.symm.toEquiv, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u hu v hvU hvW
        rw [VertexOrdering.congr_lt_iff]
        exact h1 (eH u) (by simpa [eH, eH_eq] using congrArg Fin.val hu) (eH v)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvU)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvW)
      · intro v hvU hvW w hw
        rw [VertexOrdering.congr_lt_iff]
        exact h2 (eH v) (by simpa [eH, eH_eq, Fin.ext_iff] using hvU)
          (by simpa [eH, eH_eq, Fin.ext_iff] using hvW) (eH w)
          (by simpa [eH, eH_eq] using congrArg Fin.val hw)
      · intro u hu w hw
        rw [VertexOrdering.congr_lt_iff]
        exact h3 (eH u) (by simpa [eH, eH_eq] using congrArg Fin.val hu) (eH w)
          (by simpa [eH, eH_eq] using congrArg Fin.val hw)
      · rwa [pathwidthOfOrdering_congr_iso eH.symm f]
  have hvs_eq : vertexSeparation x.graph.induced = vertexSeparation Gfin :=
    (vertexSeparation_iso_eq eG).symm
  constructor
  · rintro ⟨_, _, _, hle⟩
    change fixedEndbagsPathwidth Gg.induced {v | v.1 ∈ [n]} {v | v.1 ∈ [n + 1]} ≤ x.bound at hle
    rw [hfe_iso, fixedEndbagsPathwidth_addTwoIsolated Gfin] at hle
    rwa [hvs_eq]
  · intro hle
    refine ⟨fun u hu ↦ List.mem_range.mpr (by simp only [List.mem_singleton] at hu; omega),
      fun w hw ↦ List.mem_range.mpr (by simp only [List.mem_singleton] at hw; omega),
      fun v ⟨h1, h2⟩ ↦ by simp only [List.mem_singleton] at h1 h2; omega, ?_⟩
    change fixedEndbagsPathwidth Gg.induced {v | v.1 ∈ [n]} {v | v.1 ∈ [n + 1]} ≤ x.bound
    rw [hfe_iso, fixedEndbagsPathwidth_addTwoIsolated Gfin, ← hvs_eq]
    exact hle

private theorem computableInPolyTime_singleton {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun x ↦ [f x]) encA (encList encNat) :=
  (cons encNat).comp (hf.prod (const (encOut := encList encNat) []))

/-- `pathwidthToFixedEndbags` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pathwidthToFixedEndbags :
    ComputableInPolyTime pathwidthToFixedEndbags encPathwidth encFixedEndbagsPathwidth := by
  have hG : ComputableInPolyTime (fun x : PathwidthInstance ↦ x.graph) encPathwidth encGraph := by
    fun_prop
  have hn : ComputableInPolyTime (fun x : PathwidthInstance ↦ x.graph.distinctVertices.length)
      encPathwidth encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctVertices.comp hG)
  have hverts : ComputableInPolyTime
      (fun x : PathwidthInstance ↦ List.range (x.graph.distinctVertices.length + 2))
      encPathwidth (encList encNat) :=
    ((map unary_to_binary).comp (range.comp (unary_add.comp (hn.prod (const 2))))).of_enc_eq
      fun _ ↦ congrArg (encList encNat) (List.map_id' _).symm
  have hedges := computableInPolyTime_simpleUndirEdges.comp hG
  have hU : ComputableInPolyTime (fun x : PathwidthInstance ↦ [x.graph.distinctVertices.length])
      encPathwidth (encList encNat) :=
    computableInPolyTime_singleton (unary_to_binary.comp hn)
  have hW : ComputableInPolyTime
      (fun x : PathwidthInstance ↦ [x.graph.distinctVertices.length + 1])
      encPathwidth (encList encNat) :=
    computableInPolyTime_singleton (unary_to_binary.comp (unary_add.comp (hn.prod (const 1))))
  exact encFixedEndbagsPathwidth_mk_polyTime (encGraph_mk_polyTime hverts hedges)
    hU hW (by fun_prop)

/-- Polynomial-time many-one reduction from `Pathwidth` to `FixedEndbagsPathwidth`. -/
theorem polyTimeReducible_Pathwidth_FixedEndbagsPathwidth :
    PolyTimeReducible encPathwidth encFixedEndbagsPathwidth Pathwidth FixedEndbagsPathwidth :=
  ⟨pathwidthToFixedEndbags, computableInPolyTime_pathwidthToFixedEndbags,
    fun x ↦ (pathwidthToFixedEndbags_mem_iff x).symm⟩

/-- **Theorem 6 (Many-one NP-hardness, `main.tex:724-726`)**:
The fixed-endbags pathwidth problem is NP-hard (under polynomial-time many-one reductions). -/
theorem fixedEndbagsPathwidth_npHard :
    NPHard encFixedEndbagsPathwidth FixedEndbagsPathwidth :=
  pathwidth_npHard.trans polyTimeReducible_Pathwidth_FixedEndbagsPathwidth

/-- **Equation (15) reduction (`main.tex:732-736`)**:
`Pathwidth` reduces to `FixedEndbagsPathwidth` via a polynomial-time disjunctive truth-table
reduction querying all singleton endbag pairs `({u}, {w})` of distinct declared vertices. -/
theorem polyTimeDTTReducible_Pathwidth_FixedEndbagsPathwidth :
    PolyTimeDTTReducible encPathwidth encFixedEndbagsPathwidth Pathwidth
      FixedEndbagsPathwidth := by
  let pairs : PathwidthInstance → List (ℕ × ℕ) := fun x ↦
    let V := x.graph.distinctVertices
    V.flatMap fun u ↦ V.map fun w ↦ (u, w)
  let r : PathwidthInstance → ℕ := fun x ↦
    if decide (2 ≤ x.graph.distinctVertices.length) then (pairs x).length else 1
  let yesInst : FixedEndbagsPathwidthInstance := ⟨⟨[0, 1], []⟩, [0], [1], 0⟩
  let q : PathwidthInstance × ℕ → FixedEndbagsPathwidthInstance := fun p ↦
    if decide (2 ≤ p.1.graph.distinctVertices.length) then
      let uw := (pairs p.1).getD p.2 (0, 0)
      ⟨p.1.graph, [uw.1], [uw.2], p.1.bound⟩
    else
      yesInst
  have hV : ComputableInPolyTime (fun x : PathwidthInstance ↦ x.graph.distinctVertices)
      encPathwidth (encList encNat) :=
    computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hpairs : ComputableInPolyTime pairs encPathwidth (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hV ?_
    refine mapWithInput (hV.comp (fst _ _)) ?_
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  have hge2 : ComputableInPolyTime
      (fun x : PathwidthInstance ↦ decide (2 ≤ x.graph.distinctVertices.length))
      encPathwidth encBool :=
    unary_le.comp ((const 2).prod ((length_list encNat).comp hV))
  have hr : ComputableInPolyTime r encPathwidth encUnary :=
    hge2.ite ((length_list (encPair encNat encNat)).comp hpairs) (const 1)
  have hq : ComputableInPolyTime q (encPair encPathwidth encUnary) encFixedEndbagsPathwidth := by
    have huw : ComputableInPolyTime (fun p : PathwidthInstance × ℕ ↦ (pairs p.1).getD p.2 (0, 0))
        (encPair encPathwidth encUnary) (encPair encNat encNat) :=
      listGetDWithInput (hpairs.comp (fst _ _)) (snd _ _) (0, 0)
    have hU : ComputableInPolyTime
        (fun p : PathwidthInstance × ℕ ↦ [((pairs p.1).getD p.2 (0, 0)).1])
        (encPair encPathwidth encUnary) (encList encNat) :=
      computableInPolyTime_singleton ((fst encNat encNat).comp huw)
    have hW : ComputableInPolyTime
        (fun p : PathwidthInstance × ℕ ↦ [((pairs p.1).getD p.2 (0, 0)).2])
        (encPair encPathwidth encUnary) (encList encNat) :=
      computableInPolyTime_singleton ((snd encNat encNat).comp huw)
    have hbr := encFixedEndbagsPathwidth_mk_polyTime
      (encPathwidth_graph_polyTime (fst _ _)) hU hW
      (encPathwidth_bound_polyTime (fst _ _))
    exact (hge2.comp (fst _ _)).ite hbr (const yesInst)
  refine ⟨r, q, ⟨hr, hq⟩, fun x ↦ ?_⟩
  classical
  rw [mem_Pathwidth_iff_vertexSeparation]
  by_cases h2 : 2 ≤ x.graph.distinctVertices.length
  · have hcard : 2 ≤ Fintype.card {v // v ∈ x.graph.vertices} := by
      rwa [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    rw [vertexSeparation_le_iff_exists_fixedEndbags (G := x.graph.induced) hcard]
    simp only [r, q, h2, decide_true, ↓reduceIte, FixedEndbagsPathwidth, Set.mem_ofPred_eq]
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
      refine ⟨fun a ha ↦ (List.mem_singleton.mp ha) ▸ u.2,
        fun a ha ↦ (List.mem_singleton.mp ha) ▸ w.2,
        fun v ⟨h1, h2⟩ ↦ huw (Subtype.ext (by simp only [List.mem_singleton] at h1 h2; omega)), ?_⟩
      have hsu : {v : {v // v ∈ x.graph.vertices} | v.1 ∈ [u.1]} = {u} := by
        ext v; simp [Subtype.ext_iff]
      have hsw : {v : {v // v ∈ x.graph.vertices} | v.1 ∈ [w.1]} = {w} := by
        ext v; simp [Subtype.ext_iff]
      rwa [hsu, hsw]
    · rintro ⟨i, hi, hU, hW, hdisj, hle⟩
      let u0 := ((pairs x).getD i (0, 0)).1
      let w0 := ((pairs x).getD i (0, 0)).2
      have hu_mem : u0 ∈ x.graph.vertices := hU u0 (List.mem_singleton_self _)
      have hw_mem : w0 ∈ x.graph.vertices := hW w0 (List.mem_singleton_self _)
      have hne : (⟨u0, hu_mem⟩ : {v // v ∈ x.graph.vertices}) ≠ ⟨w0, hw_mem⟩ := fun heq ↦
        hdisj u0 ⟨List.mem_singleton_self _, by
          have h : u0 = w0 := congrArg Subtype.val heq
          rw [h]; exact List.mem_singleton_self _⟩
      refine ⟨⟨u0, hu_mem⟩, ⟨w0, hw_mem⟩, hne, ?_⟩
      have hsu : {v : {v // v ∈ x.graph.vertices} | v.1 ∈ [u0]} = {⟨u0, hu_mem⟩} := by
        ext v; simp [Subtype.ext_iff]
      have hsw : {v : {v // v ∈ x.graph.vertices} | v.1 ∈ [w0]} = {⟨w0, hw_mem⟩} := by
        ext v; simp [Subtype.ext_iff]
      rwa [hsu, hsw] at hle
  · have hcard : Fintype.card {v // v ∈ x.graph.vertices} < 2 := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]; omega
    have hvs0 : vertexSeparation x.graph.induced = 0 := by
      let _ : Subsingleton {v // v ∈ x.graph.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hf0 : pathwidthOfOrdering x.graph.induced (Fintype.equivFin _) ≤ 0 := by
        rw [pathwidthOfOrdering_le_iff]
        intro v
        rw [pathwidthAt_eq_card, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨_, w, _, hadj⟩
        exact x.graph.induced.loopless.irrefl u (Subsingleton.elim w u ▸ hadj)
      exact Nat.eq_zero_of_le_zero ((vertexSeparation_le_pathwidthOfOrdering _ _).trans hf0)
    simp only [r, q, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hvs0, Nat.zero_le, true_iff]
    refine ⟨0, by omega, ?_⟩
    rw [FixedEndbagsPathwidth, Set.mem_ofPred_eq]
    refine ⟨fun u hu ↦ by simp [yesInst] at hu ⊢; omega,
      fun w hw ↦ by simp [yesInst] at hw ⊢; omega,
      fun v ⟨h1, h2⟩ ↦ by simp [yesInst] at h1 h2; omega, ?_⟩
    let G0 : Graph := ⟨[0, 1], []⟩
    let u0 : {v // v ∈ G0.vertices} := ⟨0, by simp [G0]⟩
    let u1 : {v // v ∈ G0.vertices} := ⟨1, by simp [G0]⟩
    have hsu : {v : {v // v ∈ G0.vertices} | v.1 ∈ [0]} = {u0} := by
      ext v; simp [Subtype.ext_iff, u0]
    have hsw : {v : {v // v ∈ G0.vertices} | v.1 ∈ [1]} = {u1} := by
      ext v; simp [Subtype.ext_iff, u1]
    change fixedEndbagsPathwidth G0.induced _ _ ≤ 0
    rw [hsu, hsw, fixedEndbagsPathwidth_le_iff (Set.disjoint_singleton.mpr (by decide : u0 ≠ u1))]
    obtain ⟨f, hfix⟩ :=
      exists_fixedEndbagsOrdering (Set.disjoint_singleton.mpr (by decide : u0 ≠ u1))
    refine ⟨f, hfix, pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
    rw [pathwidthAt_eq_card, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ ⟨_, w, _, hadj⟩
    rw [induced_adj, toSimpleGraph_adj] at hadj; simp [G0] at hadj

/-- **Theorem 6 (Turing NP-hardness via Equation (15), `main.tex:724-737`)**:
The fixed-endbags pathwidth problem is NP-hard under polynomial-time Turing reductions,
obtained directly from Equation `(15)` via `polyTimeDTTReducible_Pathwidth_FixedEndbagsPathwidth`.
-/
theorem fixedEndbagsPathwidth_npTuringHard :
    NPTuringHard encFixedEndbagsPathwidth FixedEndbagsPathwidth :=
  pathwidth_npHard.polyTimeTuringHard_of_turing
    polyTimeDTTReducible_Pathwidth_FixedEndbagsPathwidth.polyTimeTuringReducible

/-- Concrete non-vacuity witness: the 3-vertex path `0 — 1 — 2` has fixed-endbags pathwidth at
most `1` between singleton endbags `{0}` and `{2}`. -/
theorem fixedEndbagsPathwidth_path3_witness :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, [0], [2], 1⟩ : FixedEndbagsPathwidthInstance) ∈
      FixedEndbagsPathwidth := by
  classical
  let P3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  refine ⟨fun u hu ↦ by simp at hu ⊢; omega,
    fun w hw ↦ by simp at hw ⊢; omega,
    fun v ⟨h1, h2⟩ ↦ by simp at h1 h2; omega, ?_⟩
  let u0 : {v // v ∈ P3.vertices} := ⟨0, by simp [P3]⟩
  let u2 : {v // v ∈ P3.vertices} := ⟨2, by simp [P3]⟩
  have hsu : {v : {v // v ∈ P3.vertices} | v.1 ∈ [0]} = {u0} := by
    ext v; simp [Subtype.ext_iff, u0]
  have hsw : {v : {v // v ∈ P3.vertices} | v.1 ∈ [2]} = {u2} := by
    ext v; simp [Subtype.ext_iff, u2]
  change fixedEndbagsPathwidth P3.induced _ _ ≤ 1
  rw [hsu, hsw, fixedEndbagsPathwidth_le_iff (Set.disjoint_singleton.mpr (by decide : u0 ≠ u2))]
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
  refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩,
    pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
  · intro u hu v hvU _
    rw [Set.mem_singleton_iff] at hu; subst hu
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [P3] using v.2
    have hne : v.1 ≠ 0 := fun h ↦ hvU (Subtype.ext h)
    rw [hf_lt]; change 0 < v.1; omega
  · intro v _ hvW w hw
    rw [Set.mem_singleton_iff] at hw; subst hw
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [P3] using v.2
    have hne : v.1 ≠ 2 := fun h ↦ hvW (Subtype.ext h)
    rw [hf_lt]; change v.1 < 2; omega
  · intro u hu w hw
    rw [Set.mem_singleton_iff] at hu hw; subst hu; subst hw
    rw [hf_lt]; decide
  · exact (pathwidthAt_le_cutwidthAt P3.induced f v).trans (by
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [P3] using v.2
      rw [cutwidthAt_eq_card]
      rcases hv with hv0 | hv1 | hv2
      · have hsub : (Finset.univ.filter fun p : {v // v ∈ P3.vertices} × {v // v ∈ P3.vertices} ↦
            f p.1 ≤ f v ∧ f v < f p.2 ∧ P3.induced.Adj p.1 p.2) ⊆
            {(u0, ⟨1, by simp [P3]⟩)} := by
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
            {(⟨1, by simp [P3]⟩, u2)} := by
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
        rw [hemp, Finset.card_empty]; omega)

end PathwidthToFixedEndbags

end Papers.arxiv_2407_10171
