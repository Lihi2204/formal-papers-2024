module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.TrianglePacking.Hitting
public import Papers.arxiv_2405_11409.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edwards' Max-Cut Lower Bound and Triangle-Hitting Upper Bound

Formalization of the Bollobás–Scott / Edwards max-cut lower bound for connected graphs and
Proposition 10 from Luis Chahua and Juan Gutiérrez, *On Tuza's Conjecture in Dense Graphs*
(`arXiv:2405.11409`), together with the disconnected counterexample $K_3 \sqcup K_3$ to the
unqualified statement of Proposition 10 and the connectedness lemma for split graphs of positive
minimum degree.

## Main declarations

- `Papers.arxiv_2405_11409.four_mul_maxCutSize_ge_of_connected`: Edwards' / Bollobás–Scott
  lower bound $4\,\mathrm{maxCut}(G) \ge 2|E(G)| + |V(G)| - 1$ for every finite connected graph
  $G$, strengthened to $4\,\mathrm{maxCut}(G) \ge 2|E(G)| + |V(G)|$ when $G$ has an odd-degree
  vertex.
- `Papers.arxiv_2405_11409.minTriangleHitting_le_bipartiteDist`: $\tau(G) \le d_{\mathrm{bip}}(G)$
  for every finite simple graph $G$.
- `Papers.arxiv_2405_11409.four_mul_minTriangleHitting_add_card_le_of_connected`,
  `Papers.arxiv_2405_11409.minTriangleHitting_le_half_edges_sub_of_connected`: Proposition 10
  ($\tau(G) \le \frac{|E(G)|}{2} - \frac{|V(G)| - 1}{4}$) for finite connected simple graphs.
- `Papers.arxiv_2405_11409.connected_of_isSplitGraphPartition_of_minDegree_pos`,
  `Papers.arxiv_2405_11409.connected_of_isSplit_of_minDegree_pos`: connectedness of split graphs
  with minimum degree at least $1$.
- `Papers.arxiv_2405_11409.k3DisjointUnionK3`,
  `Papers.arxiv_2405_11409.not_prop10_for_k3DisjointUnionK3`: disconnected counterexample
  $K_3 \sqcup K_3$ ($|V| = 6$, $|E| = 6$, $\tau = 2 > 7/4$) showing that connectedness is
  necessary in Proposition 10.

## Source correspondence

- `\label{prop:tau(G)leqfracE(G)2-frac|V(G)|-14}` (`split2.tex`, lines 68–75):
  `four_mul_maxCutSize_ge_of_connected`, `minTriangleHitting_le_bipartiteDist`,
  `four_mul_minTriangleHitting_add_card_le_of_connected`,
  `minTriangleHitting_le_half_edges_sub_of_connected`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Edwards' / Bollobás–Scott max-cut lower bound -/

section EdwardsBound

private lemma card_coe_finset {V : Type*} (U : Finset V) :
    Fintype.card (U : Set V) = #U := by
  convert Fintype.card_coe U

private lemma degreeIn_singleton_self {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.degreeIn {u} u = 0 := by
  classical
  rw [← G.degreeIn_erase_self {u} u, Finset.erase_singleton, G.degreeIn_empty]

private lemma degreeIn_singleton_of_adj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) : G.degreeIn {u} w = 1 := by
  have hfilt : G.neighborFinsetIn {u} w = {u} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hadj.symm⟩⟩
  rw [G.degreeIn_def, hfilt, Finset.card_singleton]

private lemma isBipartition_singleton_erase {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    SimpleGraph.IsBipartition ({u} : Finset V) (Finset.univ.erase u) :=
  ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _),
    Finset.insert_erase (Finset.mem_univ u)⟩

private lemma degree_add_card_edgeFinset_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u + #(G.induce ((Finset.univ.erase u : Finset V) : Set V)).edgeFinset =
      #G.edgeFinset := by
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset (isBipartition_singleton_erase u)
  have hsing : #(G.induce (({u} : Finset V) : Set V)).edgeFinset = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    have hab : a.1 = b.1 :=
      (Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm
    exact G.loopless.irrefl a.1 (hab ▸ he)
  have hcut : G.cutEdgeCount {u} (Finset.univ.erase u) = G.degree u := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_singleton,
      G.degreeIn_erase_self Finset.univ u, G.degreeIn_univ u]
  omega

private lemma degree_induce_erase_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u w : V}
    (hw : w ∈ (Finset.univ.erase u : Finset V)) (hadj : G.Adj u w) :
    (G.induce ((Finset.univ.erase u : Finset V) : Set V)).degree ⟨w, hw⟩ + 1 = G.degree w := by
  rw [← G.degreeIn_eq_degree_induce hw]
  have hsum := (isBipartition_singleton_erase u).degreeIn_add_degreeIn (G := G) w
  rw [degreeIn_singleton_of_adj G hadj] at hsum
  omega

private lemma cutEdgeCount_map_subtype {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (A₀ B₀ : Finset (U : Set V)) :
    G.cutEdgeCount (A₀.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B₀.map ⟨Subtype.val, Subtype.val_injective⟩) =
      (G.induce (U : Set V)).cutEdgeCount A₀ B₀ := by
  let valEmb : (U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  change G.cutEdgeCount (A₀.map valEmb) (B₀.map valEmb) =
    (G.induce (U : Set V)).cutEdgeCount A₀ B₀
  rw [G.cutEdgeCount_eq_sum_degreeIn_left,
    (G.induce (U : Set V)).cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_map]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  have hnei : G.neighborFinsetIn (B₀.map valEmb) (valEmb a₀) =
      ((G.induce (U : Set V)).neighborFinsetIn B₀ a₀).map valEmb := by
    ext w
    simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_map, valEmb,
      Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
    exact ⟨fun ⟨⟨b₀, hb₀, hbw⟩, hadj⟩ ↦ ⟨b₀, ⟨hb₀, hbw ▸ hadj⟩, hbw⟩,
      fun ⟨b₀, ⟨hb₀, hadj⟩, hbw⟩ ↦ ⟨⟨b₀, hb₀, hbw⟩, hbw ▸ hadj⟩⟩
  rw [G.degreeIn_def, (G.induce (U : Set V)).degreeIn_def, hnei, Finset.card_map]

private lemma map_isBipartition_subtype {V : Type*} [DecidableEq V] (U : Finset V)
    {A₀ B₀ : Finset (U : Set V)} (hbip : SimpleGraph.IsBipartition A₀ B₀) :
    let valEmb : (U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    Disjoint (A₀.map valEmb) (B₀.map valEmb) ∧ A₀.map valEmb ∪ B₀.map valEmb = U := by
  intro valEmb
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp hbip.1 ha (Subtype.ext hba ▸ hb)
  · ext x; simp only [Finset.mem_union, Finset.mem_map, valEmb, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) <;> exact Subtype.prop _
    · rcases hbip.mem_or_mem ⟨x, hx⟩ with ha | hb
      · exact Or.inl ⟨⟨x, hx⟩, ha, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, hb, rfl⟩

private lemma le_maxCutSize_of_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ.erase u ∧
      G.degreeIn A u + G.degreeIn B u = G.degree u ∧
      (G.induce ((Finset.univ.erase u : Finset V) : Set V)).maxCutSize +
        max (G.degreeIn A u) (G.degreeIn B u) ≤ G.maxCutSize := by
  let U : Finset V := Finset.univ.erase u
  let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
  let valEmb : (U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨A₀, B₀, hmax₀⟩ := H.exists_isMaxCut
  let A : Finset V := A₀.map valEmb
  let B : Finset V := B₀.map valEmb
  obtain ⟨hdisj, hAB⟩ := map_isBipartition_subtype U hmax₀.1
  have huU : u ∉ U := Finset.notMem_erase u Finset.univ
  have huA : u ∉ A := fun h ↦ huU (hAB ▸ Finset.mem_union_left B h)
  have huB : u ∉ B := fun h ↦ huU (hAB ▸ Finset.mem_union_right A h)
  have hdeg : G.degreeIn A u + G.degreeIn B u = G.degree u := by
    rw [← G.degreeIn_union hdisj, hAB, G.degreeIn_erase_self Finset.univ u, G.degreeIn_univ u]
  have hcutAB : G.cutEdgeCount A B = H.maxCutSize := by
    rw [cutEdgeCount_map_subtype G U A₀ B₀]
    exact ((H.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmax₀).2
  have hbip1 : SimpleGraph.IsBipartition (insert u A) B :=
    ⟨Finset.disjoint_insert_left.mpr ⟨huB, hdisj⟩, by
      rw [Finset.insert_union, hAB, Finset.insert_erase (Finset.mem_univ u)]⟩
  have hbip2 : SimpleGraph.IsBipartition A (insert u B) :=
    ⟨Finset.disjoint_insert_right.mpr ⟨huA, hdisj⟩, by
      rw [Finset.union_insert, hAB, Finset.insert_erase (Finset.mem_univ u)]⟩
  have hle1 : H.maxCutSize + G.degreeIn B u ≤ G.maxCutSize := by
    have h1 := G.cutEdgeCount_le_maxCutSize hbip1
    rw [Finset.insert_eq u A,
      G.cutEdgeCount_union_left (Finset.disjoint_singleton_left.mpr huA) B,
      G.cutEdgeCount_eq_sum_degreeIn_left {u} B, Finset.sum_singleton, hcutAB] at h1
    omega
  have hle2 : H.maxCutSize + G.degreeIn A u ≤ G.maxCutSize := by
    have h2 := G.cutEdgeCount_le_maxCutSize hbip2
    rw [Finset.insert_eq u B, Finset.union_comm {u} B,
      G.cutEdgeCount_union_right A (Finset.disjoint_singleton_right.mpr huB),
      G.cutEdgeCount_eq_sum_degreeIn_right A {u}, Finset.sum_singleton, hcutAB] at h2
    omega
  dsimp only [H, U] at hle1 hle2 ⊢
  exact ⟨A, B, hdisj, hAB, hdeg, by omega⟩

private lemma connected_induce_insert_of_no_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {u : V} {S T : Finset V}
    (hunion : S ∪ T = Finset.univ.erase u)
    (hno : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    (G.induce ((insert u S : Finset V) : Set V)).Connected := by
  let V₁ : Finset V := insert u S
  let G₁ : SimpleGraph (V₁ : Set V) := G.induce (V₁ : Set V)
  have hu₁ : u ∈ (V₁ : Set V) := Finset.mem_coe.mpr (Finset.mem_insert_self u S)
  have : Nonempty (V₁ : Set V) := ⟨⟨u, hu₁⟩⟩
  let r : V → (V₁ : Set V) := fun z ↦ if hz : z ∈ (V₁ : Set V) then ⟨z, hz⟩ else ⟨u, hu₁⟩
  have hnot_V₁ : ∀ {z : V}, z ∉ (V₁ : Set V) → z ∈ T := fun {z} hz ↦ by
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hz
    exact (Finset.mem_union.mp (hunion.symm ▸
      Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ z⟩)).resolve_left hz.2
  have hstep : ∀ {x y : V}, G.Adj x y → G₁.Reachable (r x) (r y) := by
    intro x y hadj
    by_cases hx : x ∈ (V₁ : Set V) <;> by_cases hy : y ∈ (V₁ : Set V)
    · simp only [r, hx, hy, ↓reduceDIte]
      exact SimpleGraph.Adj.reachable hadj
    · have hxu : x = u := (Finset.mem_insert.mp (Finset.mem_coe.mp hx)).resolve_right
        fun hxS ↦ hno x hxS y (hnot_V₁ hy) hadj
      simp only [r, hx, hy, ↓reduceDIte]
      rw [show (⟨x, hx⟩ : (V₁ : Set V)) = ⟨u, hu₁⟩ from Subtype.ext hxu]
    · have hyu : y = u := (Finset.mem_insert.mp (Finset.mem_coe.mp hy)).resolve_right
        fun hyS ↦ hno y hyS x (hnot_V₁ hx) hadj.symm
      simp only [r, hx, hy, ↓reduceDIte]
      rw [show (⟨y, hy⟩ : (V₁ : Set V)) = ⟨u, hu₁⟩ from Subtype.ext hyu]
    · simp only [r, hx, hy, ↓reduceDIte, SimpleGraph.Reachable.rfl]
  have hwalk : ∀ {x y : V}, G.Walk x y → G₁.Reachable (r x) (r y) := by
    intro x y p
    induction p with
    | nil => exact .rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  refine ⟨fun (a b : (V₁ : Set V)) ↦ ?_⟩
  obtain ⟨p⟩ := hconn a.1 b.1
  have ha : r a.1 = a := by simp only [r, a.2, ↓reduceDIte]
  have hb : r b.1 = b := by simp only [r, b.2, ↓reduceDIte]
  rw [← ha, ← hb]
  exact hwalk p

private lemma exists_isMaxCut_mem_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∃ A B : Finset V, G.IsMaxCut A B ∧ u ∈ A := by
  obtain ⟨A₀, B₀, hmax₀⟩ := G.exists_isMaxCut
  by_cases hu : u ∈ A₀
  · exact ⟨A₀, B₀, hmax₀, hu⟩
  · exact ⟨B₀, A₀, hmax₀.symm, (hmax₀.1.mem_or_mem u).resolve_left hu⟩

private lemma map_isMaxCut_insert_props {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {S T : Finset V}
    (hno : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y)
    {A' B' : Finset ((insert u S : Finset V) : Set V)}
    (hmax' : (G.induce ((insert u S : Finset V) : Set V)).IsMaxCut A' B')
    (huA' : (⟨u, Finset.mem_insert_self u S⟩ : ((insert u S : Finset V) : Set V)) ∈ A') :
    ∃ A₁' B₁' : Finset V, A₁' ⊆ insert u S ∧ B₁' ⊆ S ∧ Disjoint A₁' B₁' ∧
      A₁' ∪ B₁' = insert u S ∧ ∀ C' : Finset V, C' ⊆ insert u T →
        G.cutEdgeCount (A₁' ∪ C') B₁' =
          (G.induce ((insert u S : Finset V) : Set V)).maxCutSize := by
  let V' : Finset V := insert u S
  let val' : (V' : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨hdisj', hAB'⟩ := map_isBipartition_subtype V' hmax'.1
  have hu_mem : u ∈ A'.map val' :=
    Finset.mem_map.mpr ⟨⟨u, Finset.mem_insert_self u S⟩, huA', rfl⟩
  have hA_sub : A'.map val' ⊆ V' := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
  have hB_sub : B'.map val' ⊆ S := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp b.2) with hbu | hbS
    · have hb_eq : b = ⟨u, Finset.mem_insert_self u S⟩ := Subtype.ext hbu
      exact (Finset.disjoint_left.mp hmax'.1.1 huA' (hb_eq ▸ hb)).elim
    · exact hbS
  refine ⟨A'.map val', B'.map val', hA_sub, hB_sub, hdisj', hAB', fun C' hC' ↦ ?_⟩
  rw [G.cutEdgeCount_eq_sum_degreeIn_right (A'.map val' ∪ C') (B'.map val')]
  have hcongr : ∀ y ∈ B'.map val',
      G.degreeIn (A'.map val' ∪ C') y = G.degreeIn (A'.map val') y := by
    intro y hy
    have hnei : G.neighborFinsetIn (A'.map val' ∪ C') y = G.neighborFinsetIn (A'.map val') y := by
      ext x
      simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_union]
      refine ⟨fun ⟨hxAC, hadj⟩ ↦ ⟨hxAC.elim id fun hxC ↦ ?_, hadj⟩,
        fun ⟨hxA, hadj⟩ ↦ ⟨Or.inl hxA, hadj⟩⟩
      rcases Finset.mem_insert.mp (hC' hxC) with rfl | hxT
      · exact hu_mem
      · exact (hno y (hB_sub hy) x hxT hadj).elim
    rw [G.degreeIn_def, G.degreeIn_def, hnei]
  rw [Finset.sum_congr rfl hcongr,
    ← G.cutEdgeCount_eq_sum_degreeIn_right (A'.map val') (B'.map val'),
    cutEdgeCount_map_subtype G V' A' B',
    (((G.induce (V' : Set V)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmax').2]

private lemma cutVertex_split_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {u : V}
    (hnot : ¬ (G.induce ((Finset.univ.erase u : Finset V) : Set V)).Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ (V₁ V₂ : Finset V) (u₁ : (V₁ : Set V)) (u₂ : (V₂ : Set V)),
      #V₁ < Fintype.card V ∧ #V₂ < Fintype.card V ∧ #V₁ + #V₂ = Fintype.card V + 1 ∧
      (G.induce (V₁ : Set V)).Connected ∧ (G.induce (V₂ : Set V)).Connected ∧
      #(G.induce (V₁ : Set V)).edgeFinset + #(G.induce (V₂ : Set V)).edgeFinset =
        #G.edgeFinset ∧
      (G.induce (V₁ : Set V)).degree u₁ + (G.induce (V₂ : Set V)).degree u₂ = G.degree u ∧
      (G.induce (V₁ : Set V)).maxCutSize + (G.induce (V₂ : Set V)).maxCutSize ≤
        G.maxCutSize := by
  let U : Finset V := Finset.univ.erase u
  let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
  let valEmb : (U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hU_card : #U = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  obtain ⟨w₀, hw₀U⟩ := Finset.card_pos.mp (by omega : 0 < #U)
  let w₀' : (U : Set V) := ⟨w₀, hw₀U⟩
  let decR : DecidablePred (H.Reachable w₀') := Classical.decPred _
  let S₀ : Finset (U : Set V) := @Finset.filter _ (H.Reachable w₀') decR Finset.univ
  let S : Finset V := S₀.map valEmb
  let T : Finset V := U \ S
  have hSU : S ⊆ U := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
  have hST_union : S ∪ T = U := Finset.union_sdiff_of_subset hSU
  have hST_disj : Disjoint S T := Finset.disjoint_sdiff
  have hS_ne : S.Nonempty := ⟨w₀, Finset.mem_map.mpr
    ⟨w₀', (@Finset.mem_filter _ _ decR _ _).mpr ⟨Finset.mem_univ w₀', .refl w₀'⟩, rfl⟩⟩
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hT0
    have hUS : U ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hT0
    have hreach : ∀ x : (U : Set V), H.Reachable w₀' x := fun x ↦ by
      rcases Finset.mem_map.mp (hUS x.2) with ⟨a, ha, hax⟩
      have hax' : a = x := Subtype.ext hax; subst hax'
      exact ((@Finset.mem_filter _ _ decR _ _).mp ha).2
    have : Nonempty (U : Set V) := ⟨w₀'⟩
    exact hnot ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  have hno_edge : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    let b : (U : Set V) := ⟨y, (Finset.mem_sdiff.mp hy).1⟩
    have hb_mem : b ∈ S₀ := (@Finset.mem_filter _ _ decR _ _).mpr
      ⟨Finset.mem_univ b,
        ((@Finset.mem_filter _ _ decR _ _).mp ha).2.trans (SimpleGraph.Adj.reachable hadj)⟩
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_map.mpr ⟨b, hb_mem, rfl⟩)
  let V₁ : Finset V := insert u S
  let V₂ : Finset V := insert u T
  let G₁ : SimpleGraph (V₁ : Set V) := G.induce (V₁ : Set V)
  let G₂ : SimpleGraph (V₂ : Set V) := G.induce (V₂ : Set V)
  let u₁ : (V₁ : Set V) := ⟨u, Finset.mem_insert_self u S⟩
  let u₂ : (V₂ : Set V) := ⟨u, Finset.mem_insert_self u T⟩
  have huU : u ∉ U := Finset.notMem_erase u Finset.univ
  have huS : u ∉ S := fun h ↦ huU (hSU h)
  have huT : u ∉ T := fun h ↦ huU (Finset.sdiff_subset h)
  have hV₁_card : #V₁ = #S + 1 := Finset.card_insert_of_notMem huS
  have hV₂_card : #V₂ = #T + 1 := Finset.card_insert_of_notMem huT
  have hST_card : #S + #T = #U := by
    rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
  have hS_pos : 0 < #S := Finset.card_pos.mpr hS_ne
  have hT_pos : 0 < #T := Finset.card_pos.mpr hT_ne
  have hconn₁ : G₁.Connected := connected_induce_insert_of_no_cross hconn hST_union hno_edge
  have hconn₂ : G₂.Connected :=
    connected_induce_insert_of_no_cross hconn (by rw [Finset.union_comm, hST_union])
      (fun y hy x hx hadj ↦ hno_edge x hx y hy hadj.symm)
  have hbip₁ : SimpleGraph.IsBipartition V₁ T :=
    ⟨Finset.disjoint_insert_left.mpr ⟨huT, hST_disj⟩, by
      rw [Finset.insert_union, hST_union, Finset.insert_erase (Finset.mem_univ u)]⟩
  have hbip₂ : SimpleGraph.IsBipartition S V₂ :=
    ⟨Finset.disjoint_insert_right.mpr ⟨huS, hST_disj⟩, by
      rw [Finset.union_insert, hST_union, Finset.insert_erase (Finset.mem_univ u)]⟩
  have hdeg_S : ∀ v ∈ S, G.degreeIn V₁ v = G.degree v := fun v hv ↦ by
    have h0 : G.degreeIn T v = 0 := by
      rw [G.degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact hno_edge v hv y (G.mem_neighborFinsetIn.mp hy).1 (G.mem_neighborFinsetIn.mp hy).2
    have hsum := hbip₁.degreeIn_add_degreeIn (G := G) v; omega
  have hdeg_T : ∀ v ∈ T, G.degreeIn V₂ v = G.degree v := fun v hv ↦ by
    have h0 : G.degreeIn S v = 0 := by
      rw [G.degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hno_edge x (G.mem_neighborFinsetIn.mp hx).1 v hv
        (G.mem_neighborFinsetIn.mp hx).2.symm
    have hsum := hbip₂.degreeIn_add_degreeIn (G := G) v; omega
  have hdeg_u₁ : G₁.degree u₁ = G.degreeIn S u := by
    rw [← G.degreeIn_eq_degree_induce u₁.2]
    change G.degreeIn (insert u S) u = G.degreeIn S u
    rw [Finset.insert_eq u S, G.degreeIn_union (Finset.disjoint_singleton_left.mpr huS),
      degreeIn_singleton_self G u, zero_add]
  have hdeg_u₂ : G₂.degree u₂ = G.degreeIn T u := by
    rw [← G.degreeIn_eq_degree_induce u₂.2]
    change G.degreeIn (insert u T) u = G.degreeIn T u
    rw [Finset.insert_eq u T, G.degreeIn_union (Finset.disjoint_singleton_left.mpr huT),
      degreeIn_singleton_self G u, zero_add]
  have hdeg_u : G₁.degree u₁ + G₂.degree u₂ = G.degree u := by
    rw [hdeg_u₁, hdeg_u₂, ← G.degreeIn_union hST_disj, hST_union,
      G.degreeIn_erase_self Finset.univ u, G.degreeIn_univ u]
  have hedge : #G₁.edgeFinset + #G₂.edgeFinset = #G.edgeFinset := by
    have hsum₁ := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce V₁
    have hsum₂ := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce V₂
    have hsumG := G.sum_degrees_eq_twice_card_edges
    dsimp only [G₁, G₂] at hsum₁ hsum₂ ⊢
    have hs₁ : ∑ v ∈ V₁, G.degreeIn V₁ v = G₁.degree u₁ + ∑ v ∈ S, G.degree v := by
      rw [Finset.sum_insert huS, ← G.degreeIn_eq_degree_induce u₁.2, Finset.sum_congr rfl hdeg_S]
    have hs₂ : ∑ v ∈ V₂, G.degreeIn V₂ v = G₂.degree u₂ + ∑ v ∈ T, G.degree v := by
      rw [Finset.sum_insert huT, ← G.degreeIn_eq_degree_induce u₂.2, Finset.sum_congr rfl hdeg_T]
    have hsG : ∑ v : V, G.degree v = G.degree u + ∑ v ∈ S, G.degree v + ∑ v ∈ T, G.degree v := by
      rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert huU, ← hST_union,
        Finset.sum_union hST_disj, add_assoc]
    dsimp only [G₁, G₂] at hs₁ hs₂ hdeg_u
    omega
  obtain ⟨A₁, B₁, hmax₁, hu₁A⟩ := exists_isMaxCut_mem_left G₁ u₁
  obtain ⟨A₂, B₂, hmax₂, hu₂A⟩ := exists_isMaxCut_mem_left G₂ u₂
  have hcut : G₁.maxCutSize + G₂.maxCutSize ≤ G.maxCutSize := by
    obtain ⟨A₁', B₁', hA₁_V₁, hB₁_S, hdisj₁, hAB₁, hcut₁_fn⟩ :=
      map_isMaxCut_insert_props G hno_edge hmax₁ hu₁A
    obtain ⟨A₂', B₂', hA₂_V₂, hB₂_T, hdisj₂, hAB₂, hcut₂_fn⟩ :=
      map_isMaxCut_insert_props G (fun y hy x hx hadj ↦ hno_edge x hx y hy hadj.symm) hmax₂ hu₂A
    have hbip : SimpleGraph.IsBipartition (A₁' ∪ A₂') (B₁' ∪ B₂') := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]; intro x hxA hxB
        rcases Finset.mem_union.mp hxA with hxA₁ | hxA₂ <;>
          rcases Finset.mem_union.mp hxB with hxB₁ | hxB₂
        · exact Finset.disjoint_left.mp hdisj₁ hxA₁ hxB₁
        · have hxS : x ∈ S := (Finset.mem_insert.mp (hA₁_V₁ hxA₁)).resolve_left
            (fun h ↦ huT (h ▸ hB₂_T hxB₂))
          exact Finset.disjoint_left.mp hST_disj hxS (hB₂_T hxB₂)
        · have hxT : x ∈ T := (Finset.mem_insert.mp (hA₂_V₂ hxA₂)).resolve_left
            (fun h ↦ huS (h ▸ hB₁_S hxB₁))
          exact Finset.disjoint_left.mp hST_disj (hB₁_S hxB₁) hxT
        · exact Finset.disjoint_left.mp hdisj₂ hxA₂ hxB₂
      · ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxu : x = u
        · subst hxu
          rcases Finset.mem_union.mp (hAB₁ ▸ Finset.mem_insert_self x S) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩
          rcases Finset.mem_union.mp (hST_union.symm ▸ hxU) with hxS | hxT
          · rcases Finset.mem_union.mp (hAB₁ ▸ Finset.mem_insert_of_mem hxS) with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
          · rcases Finset.mem_union.mp (hAB₂ ▸ Finset.mem_insert_of_mem hxT) with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
    have hcut_tot : G.cutEdgeCount (A₁' ∪ A₂') (B₁' ∪ B₂') ≤ G.maxCutSize :=
      G.cutEdgeCount_le_maxCutSize hbip
    rw [G.cutEdgeCount_union_right (A₁' ∪ A₂') (hST_disj.mono hB₁_S hB₂_T),
      hcut₁_fn A₂' hA₂_V₂, Finset.union_comm A₁' A₂', hcut₂_fn A₁' hA₁_V₁] at hcut_tot
    exact hcut_tot
  exact ⟨V₁, V₂, u₁, u₂, by omega, by omega, by omega, hconn₁, hconn₂, hedge, hdeg_u, hcut⟩

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (p : G.Walk u v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons _ _ => simp

private lemma connected_induce_erase_max_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, 1 ≤ G.degree v ∧
      (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Connected := by
  have : Nonempty V := hconn.nonempty
  let r : V := Classical.arbitrary V
  obtain ⟨v, _, hv_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x ↦ G.dist r x) Finset.univ_nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyr⟩ := exists_ne r
  have hdist_pos : 0 < G.dist r v :=
    lt_of_lt_of_le (hconn.pos_dist_of_ne hyr.symm) (hv_max y (Finset.mem_univ y))
  have hvr : v ≠ r := fun h ↦ by simp [h] at hdist_pos
  have hdeg_pos : 1 ≤ G.degree v := by
    by_contra! h0
    have hnei0 : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree]; omega
    obtain ⟨p⟩ := hconn v r
    cases p with
    | nil => exact hvr rfl
    | @cons _ w _ hadj _ =>
      exact Finset.notMem_empty w (hnei0 ▸ (G.mem_neighborFinset v w).mpr hadj)
  let U : Finset V := Finset.univ.erase v
  let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
  have hrU : r ∈ (U : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvr.symm, Finset.mem_univ r⟩)
  have : Nonempty (U : Set V) := ⟨⟨r, hrU⟩⟩
  have hreach_r : ∀ x : (U : Set V), H.Reachable ⟨r, hrU⟩ x := fun x ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r x.1
    have hnot_v : ∀ z ∈ p.support, z ∈ (U : Set V) := by
      intro z hz
      by_contra hzv
      have hzv' : z = v := by simpa [U] using hzv
      subst hzv'
      have hspec : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, p.take_spec hz]
      have hd1 : G.dist r z ≤ (p.takeUntil z hz).length := SimpleGraph.dist_le _
      have hd2 : 1 ≤ (p.dropUntil z hz).length :=
        walk_length_pos_of_ne (fun h ↦ (Finset.mem_erase.mp x.2).1 h.symm) (p.dropUntil z hz)
      have hmax_x := hv_max x.1 (Finset.mem_univ x.1)
      omega
    exact ⟨p.induce (U : Set V) hnot_v⟩
  exact ⟨v, hdeg_pos, ⟨fun a b ↦ (hreach_r a).symm.trans (hreach_r b)⟩⟩

private lemma four_mul_maxCutSize_ge_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected →
      (2 * #G.edgeFinset + n - 1 ≤ 4 * G.maxCutSize) ∧
        ((∃ v : V, Odd (G.degree v)) → 2 * #G.edgeFinset + n ≤ 4 * G.maxCutSize) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ hn hconn
    have : Nonempty V := hconn.nonempty
    have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos
    by_cases hn1 : n ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hn1)
      have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Subsingleton.elim v w] at hw
        exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hw)
      have hedge0 : #G.edgeFinset = 0 := by
        have hsum := G.sum_degrees_eq_twice_card_edges
        have hzero : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ ↦ hdeg0 v
        omega
      refine ⟨by omega, ?_⟩
      rintro ⟨v, hv⟩
      rw [hdeg0 v] at hv
      exact absurd hv (by decide)
    · have hn2 : 2 ≤ n := by omega
      by_cases hodd : ∃ u : V, Odd (G.degree u)
      · obtain ⟨u, hu_odd⟩ := hodd
        let U : Finset V := Finset.univ.erase u
        let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
        have hU_card : Fintype.card (U : Set V) = n - 1 := by
          rw [card_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
        by_cases hH_conn : H.Connected
        · have hIH : 2 * #H.edgeFinset + (n - 1) - 1 ≤ 4 * H.maxCutSize :=
            (ih (n - 1) (by omega) H hU_card hH_conn).1
          obtain ⟨A, B, _, _, hdeg_sum, hcut_le⟩ := le_maxCutSize_of_induce_erase G u
          have hedge_sum := degree_add_card_edgeFinset_induce_erase G u
          have hu_mod : G.degree u % 2 = 1 := Nat.odd_iff.mp hu_odd
          have hmax_deg : G.degree u + 1 ≤ 2 * max (G.degreeIn A u) (G.degreeIn B u) := by
            omega
          dsimp only [H, U] at hIH hedge_sum
          have hbound : 2 * #G.edgeFinset + n ≤ 4 * G.maxCutSize := by omega
          exact ⟨by omega, fun _ ↦ hbound⟩
        · obtain ⟨V₁, V₂, u₁, u₂, hV₁_lt, hV₂_lt, hV_sum, hconn₁, hconn₂, hedge, hdeg_u, hcut⟩ :=
            cutVertex_split_bounds G hconn hH_conn (hn ▸ hn2)
          let G₁ : SimpleGraph (V₁ : Set V) := G.induce (V₁ : Set V)
          let G₂ : SimpleGraph (V₂ : Set V) := G.induce (V₂ : Set V)
          have hIH₁ := ih (Fintype.card (V₁ : Set V)) (by simpa [hn] using hV₁_lt) G₁ rfl hconn₁
          have hIH₂ := ih (Fintype.card (V₂ : Set V)) (by simpa [hn] using hV₂_lt) G₂ rfl hconn₂
          have hodd_or : Odd (G₁.degree u₁) ∨ Odd (G₂.degree u₂) := by
            by_contra! hneither
            exact Nat.not_odd_iff_even.mpr (hdeg_u ▸ hneither.1.add hneither.2) hu_odd
          have hbound : 2 * #G.edgeFinset + n ≤ 4 * G.maxCutSize := by
            rcases hodd_or with ho₁ | ho₂
            · have hb₁ := hIH₁.2 ⟨u₁, ho₁⟩; have hb₂ := hIH₂.1
              rw [card_coe_finset] at hb₁ hb₂; dsimp only [G₁, G₂] at hb₁ hb₂; omega
            · have hb₁ := hIH₁.1; have hb₂ := hIH₂.2 ⟨u₂, ho₂⟩
              rw [card_coe_finset] at hb₁ hb₂; dsimp only [G₁, G₂] at hb₁ hb₂; omega
          exact ⟨by omega, fun _ ↦ hbound⟩
      · obtain ⟨v, hv_pos, hH_conn⟩ := connected_induce_erase_max_dist G hconn (hn ▸ hn2)
        let U : Finset V := Finset.univ.erase v
        let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
        have hU_card : Fintype.card (U : Set V) = n - 1 := by
          rw [card_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
        have hv_mod : G.degree v % 2 = 0 :=
          Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun ho ↦ hodd ⟨v, ho⟩)
        have hv_ge2 : 2 ≤ G.degree v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega :
          0 < #(G.neighborFinset v))
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hvw.ne', Finset.mem_univ w⟩
        have hw_odd_H : Odd (H.degree ⟨w, hwU⟩) := by
          have hw_mod : G.degree w % 2 = 0 :=
            Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun ho ↦ hodd ⟨w, ho⟩)
          have hdeg_rel := degree_induce_erase_of_adj G hwU hvw
          dsimp only [H, U] at hdeg_rel ⊢
          rw [Nat.odd_iff]
          omega
        have hIH : 2 * #H.edgeFinset + (n - 1) ≤ 4 * H.maxCutSize :=
          (ih (n - 1) (by omega) H hU_card hH_conn).2 ⟨⟨w, hwU⟩, hw_odd_H⟩
        obtain ⟨A, B, _, _, hdeg_sum, hcut_le⟩ := le_maxCutSize_of_induce_erase G v
        have hedge_sum := degree_add_card_edgeFinset_induce_erase G v
        have hmax_deg : G.degree v ≤ 2 * max (G.degreeIn A v) (G.degreeIn B v) := by omega
        dsimp only [H, U] at hIH hedge_sum
        exact ⟨by omega, fun hex ↦ (hodd hex).elim⟩

/-- **Edwards' / Bollobás–Scott Max-Cut Lower Bound**: in every finite connected simple graph `G`
with `n = Fintype.card V` vertices and `m = #G.edgeFinset` edges,
`2 * m + n - 1 ≤ 4 * G.maxCutSize`, and if `G` has an odd-degree vertex then
`2 * m + n ≤ 4 * G.maxCutSize`. -/
theorem four_mul_maxCutSize_ge_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (2 * #G.edgeFinset + Fintype.card V - 1 ≤ 4 * G.maxCutSize) ∧
      ((∃ v : V, Odd (G.degree v)) → 2 * #G.edgeFinset + Fintype.card V ≤ 4 * G.maxCutSize) :=
  four_mul_maxCutSize_ge_aux (Fintype.card V) G rfl hconn

end EdwardsBound

/-! ### Triangle-hitting bound (Proposition 10) and split-graph connectedness -/

section TriangleHittingBound

/-- For every finite simple graph `G`, `G.minTriangleHitting ≤ G.bipartiteDist`. -/
theorem minTriangleHitting_le_bipartiteDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleHitting ≤ G.bipartiteDist := by
  obtain ⟨s, hs, hbip⟩ := G.isCloseToBipartite_bipartiteDist
  exact (SimpleGraph.minTriangleHitting_le_card_of_cliqueFree_deleteEdges
    (hbip.cliqueFree (by decide))).trans hs

/-- Natural-number triangle-hitting bound for connected graphs: for every finite connected simple
graph `G`, `4 * G.minTriangleHitting + Fintype.card V ≤ 2 * #G.edgeFinset + 1`. -/
theorem four_mul_minTriangleHitting_add_card_le_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    4 * G.minTriangleHitting + Fintype.card V ≤ 2 * #G.edgeFinset + 1 := by
  have hhit : G.minTriangleHitting ≤ G.bipartiteDist := minTriangleHitting_le_bipartiteDist G
  have hdist : G.bipartiteDist + G.maxCutSize = #G.edgeFinset := G.bipartiteDist_add_maxCutSize
  have hcut : 2 * #G.edgeFinset + Fintype.card V - 1 ≤ 4 * G.maxCutSize :=
    (four_mul_maxCutSize_ge_of_connected G hconn).1
  omega

/-- Real-valued triangle-hitting bound for connected graphs: for every finite connected simple
graph `G`,
`(G.minTriangleHitting : ℝ) ≤ (#G.edgeFinset : ℝ) / 2 - ((Fintype.card V : ℝ) - 1) / 4`. -/
theorem minTriangleHitting_le_half_edges_sub_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.minTriangleHitting : ℝ) ≤ (#G.edgeFinset : ℝ) / 2 - ((Fintype.card V : ℝ) - 1) / 4 := by
  have hnat : (4 * G.minTriangleHitting + Fintype.card V : ℝ) ≤ (2 * #G.edgeFinset + 1 : ℝ) := by
    exact_mod_cast four_mul_minTriangleHitting_add_card_le_of_connected G hconn
  linarith

/-- Every finite split graph with partition `(K, S)` and minimum degree at least `1` is
connected. -/
theorem connected_of_isSplitGraphPartition_of_minDegree_pos {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) (hdeg : 1 ≤ G.minDegree) : G.Connected := by
  obtain ⟨_, hunion, hK, hS⟩ := isSplitGraphPartition_iff.mp hKS
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with hemp | hne
    · have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
      omega
    · exact hne
  have hmem_or : ∀ v : V, v ∈ K ∨ v ∈ S :=
    fun v ↦ Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)
  have hadj_of_deg : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hpos : 0 < #(G.neighborFinset v) := by
      rw [G.card_neighborFinset_eq_degree]
      exact lt_of_lt_of_le Nat.zero_lt_one (hdeg.trans (G.minDegree_le_degree v))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : V, k₀ ∈ K := by
    let v₀ : V := Classical.arbitrary V
    rcases hmem_or v₀ with hv₀ | hv₀
    · exact ⟨v₀, hv₀⟩
    · obtain ⟨w, hvw⟩ := hadj_of_deg v₀
      rcases hmem_or w with hw | hw
      · exact ⟨w, hw⟩
      · exact (hS hv₀ hw hvw.ne hvw).elim
  have hreach_K : ∀ x ∈ K, G.Reachable k₀ x := fun x hx ↦ by
    by_cases hxk : k₀ = x
    · exact hxk ▸ SimpleGraph.Reachable.refl k₀
    · exact (hK hk₀ hx hxk).reachable
  have hreach_all : ∀ x : V, G.Reachable k₀ x := fun x ↦ by
    rcases hmem_or x with hx | hx
    · exact hreach_K x hx
    · obtain ⟨y, hxy⟩ := hadj_of_deg x
      rcases hmem_or y with hy | hy
      · exact (hreach_K y hy).trans hxy.symm.reachable
      · exact (hS hx hy hxy.ne hxy).elim
  exact ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y)⟩

/-- Every finite split graph with minimum degree at least `1` is connected. -/
theorem connected_of_isSplit_of_minDegree_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hsplit : G.IsSplit) (hdeg : 1 ≤ G.minDegree) :
    G.Connected := by
  classical
  obtain ⟨K, S, hKS⟩ := hsplit
  have hKS' : IsSplitGraphPartition G K.toFinset S.toFinset := by
    rw [isSplitGraphPartition_iff_isSplitPartition, Set.coe_toFinset, Set.coe_toFinset]
    exact hKS
  exact connected_of_isSplitGraphPartition_of_minDegree_pos G hKS' hdeg

end TriangleHittingBound

/-! ### Disconnected counterexample to unqualified Proposition 10 ($K_3 \sqcup K_3$) -/

section DisconnectedCounterexample

/-- The `6`-vertex disjoint union $K_3 \sqcup K_3$ of two triangles. -/
def k3DisjointUnionK3 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))

/-- Definitional expansion of `k3DisjointUnionK3`. -/
theorem k3DisjointUnionK3_def :
    k3DisjointUnionK3 = ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) := by
  unfold k3DisjointUnionK3; rfl

/-- Decidable adjacency instance for `k3DisjointUnionK3`. -/
instance instDecidableRelK3DisjointUnionK3 : DecidableRel k3DisjointUnionK3.Adj
  | .inl u, .inl v => decidable_of_iff (u ≠ v) (by simp [k3DisjointUnionK3_def])
  | .inr u, .inr v => decidable_of_iff (u ≠ v) (by simp [k3DisjointUnionK3_def])
  | .inl u, .inr v =>
      isFalse (by rw [k3DisjointUnionK3_def]; exact SimpleGraph.not_adj_sum_inl_inr u v)
  | .inr u, .inl v => isFalse (by
      rw [k3DisjointUnionK3_def]
      exact fun h ↦ SimpleGraph.not_adj_sum_inl_inr v u h.symm)

@[simp]
theorem k3DisjointUnionK3_adj_inl {u v : Fin 3} :
    k3DisjointUnionK3.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [k3DisjointUnionK3_def]

@[simp]
theorem k3DisjointUnionK3_adj_inr {u v : Fin 3} :
    k3DisjointUnionK3.Adj (.inr u) (.inr v) ↔ u ≠ v := by
  simp [k3DisjointUnionK3_def]

@[simp]
theorem not_k3DisjointUnionK3_adj_inl_inr (u v : Fin 3) :
    ¬ k3DisjointUnionK3.Adj (.inl u) (.inr v) := by
  rw [k3DisjointUnionK3_def]
  exact SimpleGraph.not_adj_sum_inl_inr u v

@[simp]
theorem not_k3DisjointUnionK3_adj_inr_inl (u v : Fin 3) :
    ¬ k3DisjointUnionK3.Adj (.inr u) (.inl v) := by
  rw [k3DisjointUnionK3_def]
  exact fun h ↦ SimpleGraph.not_adj_sum_inl_inr v u h.symm

/-- `k3DisjointUnionK3` is disconnected. -/
theorem not_connected_k3DisjointUnionK3 : ¬ k3DisjointUnionK3.Connected := by
  rw [k3DisjointUnionK3_def]
  exact SimpleGraph.not_connected_sum

/-- `k3DisjointUnionK3` has exactly `6` edges. -/
theorem card_edgeFinset_k3DisjointUnionK3 : #k3DisjointUnionK3.edgeFinset = 6 := by
  have hdeg : ∀ x : Fin 3 ⊕ Fin 3, k3DisjointUnionK3.degree x = 2 := by decide
  have hsum := k3DisjointUnionK3.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  omega

/-- `k3DisjointUnionK3` has minimum triangle hitting number at least `2`. -/
theorem two_le_minTriangleHitting_k3DisjointUnionK3 :
    2 ≤ k3DisjointUnionK3.minTriangleHitting := by
  let t₁ : Finset (Fin 3 ⊕ Fin 3) := {.inl 0, .inl 1, .inl 2}
  let t₂ : Finset (Fin 3 ⊕ Fin 3) := {.inr 0, .inr 1, .inr 2}
  let 𝒯 : Finset (Finset (Fin 3 ⊕ Fin 3)) := {t₁, t₂}
  have ht₁ : k3DisjointUnionK3.IsNClique 3 t₁ := by
    rw [SimpleGraph.is3Clique_triple_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp
  have ht₂ : k3DisjointUnionK3.IsNClique 3 t₂ := by
    rw [SimpleGraph.is3Clique_triple_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp
  have hdisj : Disjoint t₁ t₂ := by decide
  have hne : t₁ ≠ t₂ := by decide
  have hfam : k3DisjointUnionK3.IsEdgeDisjointTriangleFamily 𝒯 := by
    refine ⟨fun s hs ↦ ?_, fun s hs t ht hst ↦ ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ht₁
      · exact Finset.mem_singleton.mp hs' ▸ ht₂
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | ht'
      · exact (hst rfl).elim
      · rw [Finset.mem_singleton.mp ht', Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
      · rw [Finset.mem_singleton.mp hs', Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm]; simp
      · exact (hst ((Finset.mem_singleton.mp hs').trans (Finset.mem_singleton.mp ht').symm)).elim
  calc 2 = #𝒯 := (Finset.card_pair hne).symm
    _ ≤ k3DisjointUnionK3.maxEdgeDisjointTriangles := hfam.card_le_maxEdgeDisjointTriangles
    _ ≤ k3DisjointUnionK3.minTriangleHitting :=
        k3DisjointUnionK3.maxEdgeDisjointTriangles_le_minTriangleHitting

/-- Without connectedness, the triangle-hitting bound fails for $G = K_3 \sqcup K_3$
(`k3DisjointUnionK3`), where $|V(G)| = 6$, $|E(G)| = 6$, and
$\tau(G) \ge 2 > 7/4 = |E(G)|/2 - (|V(G)| - 1)/4$. -/
theorem not_prop10_for_k3DisjointUnionK3 :
    (#k3DisjointUnionK3.edgeFinset : ℝ) / 2 -
        ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 1) / 4 <
      (k3DisjointUnionK3.minTriangleHitting : ℝ) := by
  have he : (#k3DisjointUnionK3.edgeFinset : ℝ) = 6 := by
    exact_mod_cast card_edgeFinset_k3DisjointUnionK3
  have hv : (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) = 6 := by
    exact_mod_cast (by decide : Fintype.card (Fin 3 ⊕ Fin 3) = 6)
  have htau : (2 : ℝ) ≤ (k3DisjointUnionK3.minTriangleHitting : ℝ) := by
    exact_mod_cast two_le_minTriangleHitting_k3DisjointUnionK3
  linarith

end DisconnectedCounterexample

end Papers.arxiv_2405_11409
