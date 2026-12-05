module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarCycles
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases

/-!
# Circular Ladder Graphs, Planar Rotation Scheme, and Nonzero $\mathbb{F}_3$ Spin Sums

This module formalizes the circular ladder graph $CL_n = C_n \square P_2$ (`circularLadder n`), its
degree regularity, vertex and edge counts, connectedness, $2$-vertex-connectivity, bipartiteness
criterion, explicit genus-$0$ combinatorial rotation scheme (`circularLadderRot`), complete facial
cycle classification into $n$ quadrilaterals and $2$ opposite $n$-gons, and the exact enumeration of
everywhere-nonzero $\mathbb{F}_3$-sequences with prescribed sum (`nonzeroSpinSeqCount`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15992.circularLadder`: the circular ladder graph
  `SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2` on `Fin n × Fin 2`.
* `Papers.arxiv_2411_15992.neighborFinset_circularLadder`,
  `Papers.arxiv_2411_15992.isRegularOfDegree_three_circularLadder`,
  `Papers.arxiv_2411_15992.card_verts_circularLadder`,
  `Papers.arxiv_2411_15992.card_dart_circularLadder`,
  `Papers.arxiv_2411_15992.card_edgeSet_circularLadder`: explicit neighborhoods, cubic
  regularity, and vertex/dart/edge counts for $2 < n$.
* `Papers.arxiv_2411_15992.connected_circularLadder`,
  `Papers.arxiv_2411_15992.isVertexConnected_two_circularLadder`,
  `Papers.arxiv_2411_15992.isBipartite_circularLadder_iff_even`,
  `Papers.arxiv_2411_15992.not_isBipartite_circularLadder_iff_odd`: connectedness,
  biconnectivity, and parity criterion for bipartiteness of $CL_n$.
* `Papers.arxiv_2411_15992.circularLadderRot`,
  `Papers.arxiv_2411_15992.clQuadDart`,
  `Papers.arxiv_2411_15992.clInnerDart`,
  `Papers.arxiv_2411_15992.clOuterDart`,
  `Papers.arxiv_2411_15992.faceCount_circularLadderRot`,
  `Papers.arxiv_2411_15992.isPlanarMap_circularLadderRot`: concentric planar rotation scheme on
  $CL_n$, its $n + 2$ facial cycle representatives, vertex sets of each face, and genus-$0$
  planarity.
* `Papers.arxiv_2411_15992.nonzeroSpinSeqCount`,
  `Papers.arxiv_2411_15992.nonzeroSpinSeqCount_zero_of_even`,
  `Papers.arxiv_2411_15992.nonzeroSpinSeqCount_zero_of_odd`: exact counts of everywhere-nonzero
  `ZMod 3`-sequences of length $n$ with prescribed residue sum, together with the induced face-sum
  solution counts on $CL_n$.

## Source correspondence

* Section 1 (lines 116–128) and Figure 1 (lines 135–166) of `arXiv:2411.15992v1`: definition of the
  circular ladder graph $CL_n = C_n \square P_2$ for $n > 2$, bipartiteness for even $n$ and
  non-bipartiteness for odd $n$, and the prism example $CL_3$.
* Section 2.4 (lines 258–269) of `arXiv:2411.15992v1`: facial structure of $CL_n$ ($n$
  four-vertex faces and $2$ $n$-vertex faces) and inductive count of sequences in
  $(\mathbb{F}_3^\times)^n$ summing to $0$, $1$, or $2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset

/-! ### 1. Circular Ladder Graph Definition, Neighborhoods, and Counts -/

/-- The circular ladder graph `CL_n` on `Fin n × Fin 2`, defined as the Cartesian (box) product of
the `n`-vertex cycle graph and the two-vertex path graph. -/
def circularLadder (n : ℕ) : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2

lemma circularLadder_def (n : ℕ) :
    circularLadder n = SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2 := by
  unfold circularLadder; rfl

@[simp, grind =]
lemma circularLadder_adj {n : ℕ} {x y : Fin n × Fin 2} :
    (circularLadder n).Adj x y ↔
      (SimpleGraph.cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (SimpleGraph.pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1 := by
  unfold circularLadder; rfl

instance instDecidableRelCircularLadderAdj (n : ℕ) : DecidableRel (circularLadder n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ circularLadder_adj

/-- Number of vertices of the circular ladder graph `CL_n`. -/
theorem card_verts_circularLadder (n : ℕ) : Fintype.card (Fin n × Fin 2) = 2 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

private theorem natCard_verts_circularLadder (n : ℕ) : Nat.card (Fin n × Fin 2) = 2 * n := by
  rw [Nat.card_eq_fintype_card, card_verts_circularLadder]

private lemma fin2_adj_iff (a b : Fin 2) :
    (SimpleGraph.pathGraph 2).Adj a b ↔ b = 1 - a := by
  rw [SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_ne_one_sub (b : Fin 2) : b ≠ 1 - b := by fin_cases b <;> decide

private lemma fin2_eq_one_sub_iff_ne {a b : Fin 2} : b = 1 - a ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma mk_one_eq_one {n : ℕ} [NeZero n] (hn : 2 < n) :
    (⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩ : Fin n) = 1 :=
  Fin.ext (Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 2) hn)).symm

private lemma mk_zero_eq_zero {n : ℕ} [NeZero n] (hn : 2 < n) :
    (⟨0, Nat.lt_trans (by decide : 0 < 2) hn⟩ : Fin n) = 0 := rfl

private lemma nsmul_one_val {n : ℕ} [NeZero n] (m : ℕ) :
    (m • (1 : Fin n)).val = m % n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]

private lemma nsmul_one_self {n : ℕ} [NeZero n] : n • (1 : Fin n) = 0 :=
  Fin.ext (by rw [nsmul_one_val, Nat.mod_self, Fin.val_zero])

private lemma val_nsmul_one {n : ℕ} [NeZero n] (j : Fin n) :
    j.val • (1 : Fin n) = j :=
  Fin.ext (by rw [nsmul_one_val, Nat.mod_eq_of_lt j.isLt])

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hval := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero] at hval
  omega

private lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = (i + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt hn, Fin.val_zero] at hval
  omega

private lemma cycleGraph_adj_iff_step {n : ℕ} [NeZero n] (hn : 2 < n) {i j : Fin n} :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have hval_iff : ∀ z : Fin n, z.val = 1 ↔ z = 1 := fun z ↦
    ⟨fun hz ↦ Fin.ext (by rw [hz, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]),
      fun hz ↦ by rw [hz, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]⟩
  rw [hval_iff, hval_iff, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor
  · rintro (rfl | rfl)
    · right; abel
    · left; abel
  · rintro (rfl | rfl)
    · right; abel
    · left; abel

/-- Explicit adjacency characterization in `circularLadder n` for `2 < n`: a vertex `(i, b)` is
adjacent precisely to `(i + 1, b)`, `(i - 1, b)`, and `(i, 1 - b)`. -/
theorem circularLadder_adj_iff {n : ℕ} [NeZero n] (hn : 2 < n) {x y : Fin n × Fin 2} :
    (circularLadder n).Adj x y ↔
      y = (x.1 + 1, x.2) ∨ y = (x.1 - 1, x.2) ∨ y = (x.1, 1 - x.2) := by
  rcases x with ⟨i, b⟩; rcases y with ⟨j, c⟩
  rw [circularLadder_adj, cycleGraph_adj_iff_step hn, fin2_adj_iff]
  simp only [Prod.mk.injEq]; tauto

/-- Explicit neighbor set of `(i, b)` in `circularLadder n` for `2 < n`. -/
theorem neighborSet_circularLadder {n : ℕ} [NeZero n] (hn : 2 < n) (x : Fin n × Fin 2) :
    (circularLadder n).neighborSet x = {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, 1 - x.2)} := by
  ext y; rw [SimpleGraph.mem_neighborSet, circularLadder_adj_iff hn]; simp

/-- Explicit neighbor finset of `(i, b)` in `circularLadder n` for `2 < n`. -/
theorem neighborFinset_circularLadder {n : ℕ} [NeZero n] (hn : 2 < n) (x : Fin n × Fin 2) :
    (circularLadder n).neighborFinset x = {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, 1 - x.2)} := by
  ext y; rw [SimpleGraph.mem_neighborFinset, circularLadder_adj_iff hn]; simp

/-- Every vertex of `circularLadder n` (`2 < n`) has degree `3`. -/
@[simp]
theorem degree_circularLadder {n : ℕ} (hn : 2 < n) (x : Fin n × Fin 2) :
    (circularLadder n).degree x = 3 := by
  have : NeZero n := ⟨by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_circularLadder hn]
  have h12 : (x.1 + 1, x.2) ≠ (x.1 - 1, x.2) := fun h ↦
    fin_add_one_ne_sub_one hn x.1 (congrArg Prod.fst h)
  have h13 : (x.1 + 1, x.2) ≠ (x.1, 1 - x.2) := fun h ↦
    fin2_ne_one_sub x.2 (congrArg Prod.snd h)
  have h23 : (x.1 - 1, x.2) ≠ (x.1, 1 - x.2) := fun h ↦
    fin2_ne_one_sub x.2 (congrArg Prod.snd h)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [h23]
  · simp [h12, h13]

/-- For `2 < n`, `circularLadder n` is a cubic (`3`-regular) simple graph. -/
theorem isRegularOfDegree_three_circularLadder {n : ℕ} (hn : 2 < n) :
    (circularLadder n).IsRegularOfDegree 3 :=
  degree_circularLadder hn

/-- Number of darts (oriented edges) of `circularLadder n` for `2 < n`. -/
theorem card_dart_circularLadder {n : ℕ} (hn : 2 < n) :
    Nat.card (circularLadder n).Dart = 6 * n := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  simp only [degree_circularLadder hn, sum_const, card_univ, card_verts_circularLadder,
    smul_eq_mul]
  ring

/-- Number of edges in the edge finset of `circularLadder n` for `2 < n`. -/
@[simp]
theorem card_edgeFinset_circularLadder {n : ℕ} (hn : 2 < n) :
    #(circularLadder n).edgeFinset = 3 * n := by
  have h := (circularLadder n).dart_card_eq_twice_card_edges
  have hd : Fintype.card (circularLadder n).Dart = 6 * n := by
    rw [← Nat.card_eq_fintype_card, card_dart_circularLadder hn]
  omega

/-- Number of undirected edges of `circularLadder n` for `2 < n`. -/
theorem card_edgeSet_circularLadder {n : ℕ} (hn : 2 < n) :
    Nat.card (circularLadder n).edgeSet = 3 * n := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, card_edgeFinset_circularLadder hn]

/-! ### 2. Connectedness, Biconnectivity, and Bipartiteness -/

/-- For `2 < n`, `circularLadder n` is connected. -/
theorem connected_circularLadder {n : ℕ} (hn : 2 < n) : (circularLadder n).Connected := by
  rw [circularLadder_def, SimpleGraph.connected_boxProd]
  refine ⟨?_, SimpleGraph.connected_pathGraph_add_one 1⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- `circularLadder n` (`2 < n`) has no isolated vertices. -/
@[simp]
theorem isoCount_circularLadder {n : ℕ} (hn : 2 < n) :
    SimpleGraph.isoCount (circularLadder n) = 0 := by
  have : NeZero n := ⟨by omega⟩
  change Nat.card {v : Fin n × Fin 2 // ∀ w, ¬ (circularLadder n).Adj v w} = 0
  have : IsEmpty {v : Fin n × Fin 2 // ∀ w, ¬ (circularLadder n).Adj v w} :=
    ⟨fun ⟨v, hv⟩ ↦ hv (v.1, 1 - v.2) ((circularLadder_adj_iff hn).mpr (Or.inr (Or.inr rfl)))⟩
  exact Nat.card_of_isEmpty

/-- `circularLadder n` (`2 < n`) has exactly one connected component. -/
@[simp]
theorem compCount_circularLadder {n : ℕ} (hn : 2 < n) :
    SimpleGraph.compCount (circularLadder n) = 1 := by
  change Nat.card (circularLadder n).ConnectedComponent = 1
  have hconn := connected_circularLadder hn
  have : Subsingleton (circularLadder n).ConnectedComponent :=
    ⟨fun c₁ c₂ ↦ c₁.ind fun u ↦ c₂.ind fun v ↦
      SimpleGraph.ConnectedComponent.sound (hconn.preconnected u v)⟩
  have : Nonempty (circularLadder n).ConnectedComponent :=
    ⟨(circularLadder n).connectedComponentMk (⟨0, by omega⟩, 0)⟩
  exact Nat.card_unique

/-- For `2 < n`, `circularLadder n` is `2`-vertex-connected (biconnected). -/
theorem isVertexConnected_two_circularLadder {n : ℕ} (hn : 2 < n) :
    (circularLadder n).IsVertexConnected 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, natCard_verts_circularLadder]
    exact_mod_cast (by omega : 2 + 1 ≤ 2 * n)
  · classical
    have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hs1
    let b₁ : Fin 2 := if h : ∃ z, z ∈ s then 1 - h.choose.2 else 0
    have hb₁ : ∀ i : Fin n, (i, b₁) ∉ s := by
      intro i his; dsimp only [b₁] at his; split_ifs at his with h
      · exact fin2_ne_one_sub h.choose.2 (congrArg Prod.snd (hsub his h.choose_spec)).symm
      · exact h ⟨(i, 0), his⟩
    have hring_reach : ∀ i j : Fin n,
        ((circularLadder n).induce sᶜ).Reachable ⟨(i, b₁), hb₁ i⟩ ⟨(j, b₁), hb₁ j⟩ := by
      intro i j
      obtain ⟨w⟩ := SimpleGraph.preconnected_cycleGraph i j
      let wL : (circularLadder n).Walk (i, b₁) (j, b₁) :=
        w.boxProdLeft (SimpleGraph.pathGraph 2) b₁
      have hw_mem : ∀ x ∈ wL.support, x ∈ sᶜ := by
        intro x hx
        have hmap : wL.support = w.support.map (fun k ↦ (k, b₁)) := by
          unfold wL SimpleGraph.Walk.boxProdLeft
          exact SimpleGraph.Walk.support_map _ w
        rw [hmap, List.mem_map] at hx
        obtain ⟨k, _, rfl⟩ := hx; exact hb₁ k
      exact ⟨wL.induce sᶜ hw_mem⟩
    have hto_ring : ∀ u : ↑(sᶜ : Set (Fin n × Fin 2)),
        ((circularLadder n).induce sᶜ).Reachable u ⟨(u.1.1, b₁), hb₁ u.1.1⟩ := by
      rintro ⟨⟨i, b⟩, _⟩
      by_cases hb : b = b₁
      · subst hb; exact SimpleGraph.Reachable.rfl
      · apply SimpleGraph.Adj.reachable
        change (circularLadder n).Adj (i, b) (i, b₁)
        rw [circularLadder_adj_iff hn]
        exact Or.inr (Or.inr (Prod.ext rfl (fin2_eq_one_sub_iff_ne.mpr hb)))
    intro u v
    exact (hto_ring u).trans ((hring_reach u.1.1 v.1.1).trans (hto_ring v).symm)

/-- For `2 < n`, `circularLadder n` is bipartite if and only if `n` is even. -/
theorem isBipartite_circularLadder_iff_even {n : ℕ} (hn : 2 < n) :
    (circularLadder n).IsBipartite ↔ Even n := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨c⟩
    let g : ℕ → Fin 2 := fun k ↦ c (⟨k % n, Nat.mod_lt _ (by omega)⟩, 0)
    have hstep : ∀ k < n, g k ≠ g (k + 1) := by
      intro k _; apply c.valid; rw [circularLadder_adj_iff hn]; left
      refine Prod.ext (Fin.ext ?_) rfl
      change (k + 1) % n = (k % n + (1 : Fin n).val) % n
      rw [Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
    have hpar : ∀ k ≤ n, ((g k).val + k) % 2 = (g 0).val := fun k ↦ by
      induction k with
      | zero => intro _; have := (g 0).isLt; omega
      | succ k ih =>
        intro hk
        have := ih (by omega)
        have : (g k).val ≠ (g (k + 1)).val := fun h ↦ hstep k (by omega) (Fin.ext h)
        have := (g k).isLt; have := (g (k + 1)).isLt; omega
    have hfinal := hpar n le_rfl
    have hn_eq : g n = g 0 := by simp only [g, Nat.mod_self, Nat.zero_mod]
    rw [hn_eq] at hfinal
    have := (g 0).isLt; rw [Nat.even_iff]; omega
  · rintro ⟨m, rfl⟩
    let col : Fin (m + m) × Fin 2 → Fin 2 :=
      fun x ↦ ⟨(x.1.val + x.2.val) % 2, Nat.mod_lt _ (by omega)⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hadj heq
    rw [circularLadder_adj_iff hn] at hadj; dsimp only at hadj
    have hval1 : ((1 : Fin (m + m))).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hx1 : x₁.val < m + m := x₁.isLt
    have hmod : (x₁.val + x₂.val) % 2 = (y₁.val + y₂.val) % 2 := congrArg Fin.val heq
    have hstep_mod : ∀ a : Fin (m + m), (a + 1).val % 2 ≠ a.val % 2 := fun a ↦ by
      have ha := a.isLt
      by_cases hlt : a.val + 1 < m + m
      · rw [Fin.val_add, hval1, Nat.mod_eq_of_lt hlt]; omega
      · have : a.val + 1 = m + m := by omega
        rw [Fin.val_add, hval1, this, Nat.mod_self]; omega
    rcases hadj with h | h | h <;> cases h
    · have h1 := hstep_mod x₁; omega
    · have h1 := hstep_mod (x₁ - 1)
      rw [sub_add_cancel] at h1; omega
    · fin_cases x₂
      · change (x₁.val + 0) % 2 = (x₁.val + 1) % 2 at hmod; omega
      · change (x₁.val + 1) % 2 = (x₁.val + 0) % 2 at hmod; omega

/-- For `2 < n`, `circularLadder n` is non-bipartite if and only if `n` is odd. -/
theorem not_isBipartite_circularLadder_iff_odd {n : ℕ} (hn : 2 < n) :
    ¬ (circularLadder n).IsBipartite ↔ Odd n := by
  rw [isBipartite_circularLadder_iff_even hn, Nat.not_even_iff_odd]

/-! ### 3. Concentric Planar Rotation Scheme and Face Classification -/

private def clTarget {n : ℕ} (hn : 2 < n) (v : Fin n × Fin 2) (k : Fin 3) : Fin n × Fin 2 :=
  let u₁ : Fin n := ⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩
  match k with
  | ⟨0, _⟩ => (v.1, 1 - v.2)
  | ⟨1, _⟩ => if v.2 = 0 then (v.1 + u₁, 0) else (v.1 - u₁, 1)
  | ⟨2, _⟩ => if v.2 = 0 then (v.1 - u₁, 0) else (v.1 + u₁, 1)

private lemma clTarget_adj {n : ℕ} (hn : 2 < n) (v : Fin n × Fin 2) (k : Fin 3) :
    (circularLadder n).Adj v (clTarget hn v k) := by
  have : NeZero n := ⟨by omega⟩
  rcases v with ⟨i, b⟩; rw [circularLadder_adj_iff hn]
  fin_cases b <;> fin_cases k <;> simp [clTarget, mk_one_eq_one hn]

private def clDir {n : ℕ} (hn : 2 < n) (d : (circularLadder n).Dart) : Fin 3 :=
  let u₁ : Fin n := ⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩
  if d.fst.2 ≠ d.snd.2 then 0
  else if d.fst.2 = 0 then (if d.snd.1 = d.fst.1 + u₁ then 1 else 2)
  else (if d.snd.1 = d.fst.1 - u₁ then 1 else 2)

private def clDartEquiv {n : ℕ} (hn : 2 < n) :
    ((Fin n × Fin 2) × Fin 3) ≃ (circularLadder n).Dart where
  toFun p := ⟨(p.1, clTarget hn p.1 p.2), clTarget_adj hn p.1 p.2⟩
  invFun d := (d.fst, clDir hn d)
  left_inv := by
    rintro ⟨⟨i, b⟩, k⟩; have : NeZero n := ⟨by omega⟩; refine Prod.ext rfl ?_
    have hadd_ne : i - 1 ≠ i + 1 := (fin_add_one_ne_sub_one hn i).symm
    have hsub_ne : i + 1 ≠ i - 1 := fin_add_one_ne_sub_one hn i
    fin_cases b <;> fin_cases k <;>
      simp [clDir, clTarget, mk_one_eq_one hn, hadd_ne, hsub_ne]
  right_inv := by
    intro d; have : NeZero n := ⟨by omega⟩; apply SimpleGraph.Dart.ext
    rcases d with ⟨⟨⟨i, b⟩, ⟨j, c⟩⟩, hadj⟩
    rw [circularLadder_adj_iff hn] at hadj; dsimp only at hadj
    have hadd_ne : i - 1 ≠ i + 1 := (fin_add_one_ne_sub_one hn i).symm
    have hsub_ne : i + 1 ≠ i - 1 := fin_add_one_ne_sub_one hn i
    rcases hadj with h | h | h <;> cases h
    · fin_cases b <;> simp [clDir, clTarget, mk_one_eq_one hn, hsub_ne]
    · fin_cases b <;> simp [clDir, clTarget, mk_one_eq_one hn, hadd_ne]
    · simp [clDir, clTarget, fin2_ne_one_sub b]

/-- Concentric planar rotation scheme on `circularLadder n` (`2 < n`), orienting outgoing darts
counterclockwise around each inner (`b = 0`) and outer (`b = 1`) vertex. -/
def circularLadderRot {n : ℕ} (hn : 2 < n) : (circularLadder n).RotationScheme where
  rot := (clDartEquiv hn).permCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
  fst_rot d := by
    obtain ⟨⟨v, k⟩, rfl⟩ := (clDartEquiv hn).surjective d
    simp [Equiv.permCongr_apply, clDartEquiv]
  sameCycle_of_fst_eq {d₁ d₂} h := by
    obtain ⟨⟨v₁, k₁⟩, rfl⟩ := (clDartEquiv hn).surjective d₁
    obtain ⟨⟨v₂, k₂⟩, rfl⟩ := (clDartEquiv hn).surjective d₂
    have hv : v₁ = v₂ := h; subst hv
    let s : Equiv.Perm ((Fin n × Fin 2) × Fin 3) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
    have hs_pow : ∀ m : ℕ, (s ^ m) (v₁, k₁) = (v₁, k₁ + m • 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, succ_nsmul]; simp [s, add_assoc]
    refine ⟨((k₂ - k₁).val : ℤ), ?_⟩
    let φ := Equiv.permCongrHom (clDartEquiv hn)
    change ((φ s) ^ ((k₂ - k₁).val : ℤ)) (clDartEquiv hn (v₁, k₁)) = clDartEquiv hn (v₁, k₂)
    rw [← map_zpow φ s, zpow_natCast]
    change (clDartEquiv hn) ((s ^ (k₂ - k₁).val) ((clDartEquiv hn).symm (clDartEquiv hn (v₁, k₁))))
      = clDartEquiv hn (v₁, k₂)
    rw [Equiv.symm_apply_apply, hs_pow]
    have hk : ∀ z : Fin 3, z.val • (1 : Fin 3) = z := fun z ↦ by fin_cases z <;> decide
    rw [hk (k₂ - k₁), add_sub_cancel]

private lemma circularLadderRot_rot_clDartEquiv {n : ℕ} (hn : 2 < n)
    (v : Fin n × Fin 2) (k : Fin 3) :
    (circularLadderRot hn).rot (clDartEquiv hn (v, k)) = clDartEquiv hn (v, k + 1) := by
  simp [circularLadderRot, Equiv.permCongr_apply]

private def clCoordSymm {n : ℕ} (hn : 2 < n) :
    (Fin n × Fin 2) × Fin 3 → (Fin n × Fin 2) × Fin 3 :=
  let u₁ : Fin n := ⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩
  fun
  | ((i, ⟨0, _⟩), ⟨0, _⟩) => ((i, 1), 0)
  | ((i, ⟨0, _⟩), ⟨1, _⟩) => ((i + u₁, 0), 2)
  | ((i, ⟨0, _⟩), ⟨2, _⟩) => ((i - u₁, 0), 1)
  | ((i, ⟨1, _⟩), ⟨0, _⟩) => ((i, 0), 0)
  | ((i, ⟨1, _⟩), ⟨1, _⟩) => ((i - u₁, 1), 2)
  | ((i, ⟨1, _⟩), ⟨2, _⟩) => ((i + u₁, 1), 1)

private lemma symm_clDartEquiv {n : ℕ} (hn : 2 < n) (p : (Fin n × Fin 2) × Fin 3) :
    (clDartEquiv hn p).symm = clDartEquiv hn (clCoordSymm hn p) := by
  have : NeZero n := ⟨by omega⟩; rcases p with ⟨⟨i, b⟩, k⟩; apply SimpleGraph.Dart.ext
  fin_cases b <;> fin_cases k <;>
    simp [clDartEquiv, clCoordSymm, clTarget, add_sub_cancel_right, sub_add_cancel]

private def clCoordFaceStep {n : ℕ} (hn : 2 < n) :
    (Fin n × Fin 2) × Fin 3 → (Fin n × Fin 2) × Fin 3 :=
  let u₁ : Fin n := ⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩
  fun
  | ((i, ⟨0, _⟩), ⟨0, _⟩) => ((i, 1), 1)
  | ((i, ⟨0, _⟩), ⟨1, _⟩) => ((i + u₁, 0), 0)
  | ((i, ⟨0, _⟩), ⟨2, _⟩) => ((i - u₁, 0), 2)
  | ((i, ⟨1, _⟩), ⟨0, _⟩) => ((i, 0), 1)
  | ((i, ⟨1, _⟩), ⟨1, _⟩) => ((i - u₁, 1), 0)
  | ((i, ⟨1, _⟩), ⟨2, _⟩) => ((i + u₁, 1), 2)

private lemma facePerm_clDartEquiv {n : ℕ} (hn : 2 < n) (p : (Fin n × Fin 2) × Fin 3) :
    (circularLadderRot hn).facePerm (clDartEquiv hn p) =
      clDartEquiv hn (clCoordFaceStep hn p) := by
  rw [SimpleGraph.RotationScheme.facePerm_apply, symm_clDartEquiv]
  rcases p with ⟨⟨i, b⟩, k⟩
  fin_cases b <;> fin_cases k <;>
    simp [clCoordSymm, clCoordFaceStep, circularLadderRot_rot_clDartEquiv]

/-- Representative dart `(i, 0) → (i + 1, 0)` of the `i`-th quadrilateral face of
`circularLadderRot hn`. -/
def clQuadDart {n : ℕ} (hn : 2 < n) (i : Fin n) : (circularLadder n).Dart :=
  clDartEquiv hn ((i, 0), 1)

/-- Representative dart `(0, 0) → (-1, 0)` of the inner `n`-gon face of `circularLadderRot hn`. -/
def clInnerDart {n : ℕ} (hn : 2 < n) : (circularLadder n).Dart :=
  clDartEquiv hn ((⟨0, Nat.lt_trans (by decide : 0 < 2) hn⟩, 0), 2)

/-- Representative dart `(0, 1) → (1, 1)` of the outer `n`-gon face of `circularLadderRot hn`. -/
def clOuterDart {n : ℕ} (hn : 2 < n) : (circularLadder n).Dart :=
  clDartEquiv hn ((⟨0, Nat.lt_trans (by decide : 0 < 2) hn⟩, 1), 2)

@[simp]
theorem fst_clQuadDart {n : ℕ} (hn : 2 < n) (i : Fin n) :
    (clQuadDart hn i).fst = (i, 0) := by
  unfold clQuadDart clDartEquiv; rfl

@[simp]
theorem snd_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    (clQuadDart hn i).snd = (i + 1, 0) := by
  unfold clQuadDart; simp [clDartEquiv, clTarget, mk_one_eq_one hn]

@[simp]
theorem fst_clInnerDart {n : ℕ} [NeZero n] (hn : 2 < n) :
    (clInnerDart hn).fst = (0, 0) := by
  unfold clInnerDart clDartEquiv; rfl

@[simp]
theorem fst_clOuterDart {n : ℕ} [NeZero n] (hn : 2 < n) :
    (clOuterDart hn).fst = (0, 1) := by
  unfold clOuterDart clDartEquiv; rfl

private def clCoordFaceIdx {n : ℕ} (hn : 2 < n) :
    (Fin n × Fin 2) × Fin 3 → Fin n ⊕ Fin 2 :=
  let u₁ : Fin n := ⟨1, Nat.lt_trans (by decide : 1 < 2) hn⟩
  fun
  | ((i, ⟨0, _⟩), ⟨0, _⟩) => Sum.inl (i - u₁)
  | ((i, ⟨0, _⟩), ⟨1, _⟩) => Sum.inl i
  | ((_, ⟨0, _⟩), ⟨2, _⟩) => Sum.inr 0
  | ((i, ⟨1, _⟩), ⟨0, _⟩) => Sum.inl i
  | ((i, ⟨1, _⟩), ⟨1, _⟩) => Sum.inl (i - u₁)
  | ((_, ⟨1, _⟩), ⟨2, _⟩) => Sum.inr 1

private def clFaceIdx {n : ℕ} (hn : 2 < n) (d : (circularLadder n).Dart) : Fin n ⊕ Fin 2 :=
  clCoordFaceIdx hn ((clDartEquiv hn).symm d)

private def clFaceRep {n : ℕ} (hn : 2 < n) : Fin n ⊕ Fin 2 → (circularLadder n).Dart
  | Sum.inl i => clQuadDart hn i
  | Sum.inr ⟨0, _⟩ => clInnerDart hn
  | Sum.inr ⟨1, _⟩ => clOuterDart hn

private lemma clFaceIdx_clFaceRep {n : ℕ} (hn : 2 < n) (idx : Fin n ⊕ Fin 2) :
    clFaceIdx hn (clFaceRep hn idx) = idx := by
  rcases idx with i | b
  · simp [clFaceRep, clQuadDart, clFaceIdx, clCoordFaceIdx]
  · fin_cases b <;> simp [clFaceRep, clInnerDart, clOuterDart, clFaceIdx, clCoordFaceIdx]

private lemma clFaceIdx_facePerm {n : ℕ} (hn : 2 < n) (d : (circularLadder n).Dart) :
    clFaceIdx hn ((circularLadderRot hn).facePerm d) = clFaceIdx hn d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨⟨i, b⟩, k⟩, rfl⟩ := (clDartEquiv hn).surjective d
  rw [facePerm_clDartEquiv]; simp only [clFaceIdx, Equiv.symm_apply_apply]
  fin_cases b <;> fin_cases k <;>
    simp [clCoordFaceStep, clCoordFaceIdx, add_sub_cancel_right]

private lemma clFaceIdx_eq_of_sameCycle {n : ℕ} (hn : 2 < n)
    {d₁ d₂ : (circularLadder n).Dart}
    (hsc : (circularLadderRot hn).facePerm.SameCycle d₁ d₂) :
    clFaceIdx hn d₁ = clFaceIdx hn d₂ := by
  have hnat : ∀ m : ℕ, ∀ x, clFaceIdx hn (((circularLadderRot hn).facePerm ^ m) x) =
      clFaceIdx hn x := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, clFaceIdx_facePerm, ih]
  rcases hsc with ⟨k, rfl⟩
  cases k with
  | ofNat m => exact (hnat m d₁).symm
  | negSucc m =>
    have hinv : (((circularLadderRot hn).facePerm ^ (m + 1))
        (((circularLadderRot hn).facePerm ^ Int.negSucc m) d₁)) = d₁ := by
      change ((circularLadderRot hn).facePerm ^ ((m + 1 : ℕ) : ℤ))
        (((circularLadderRot hn).facePerm ^ (-(m + 1 : ℤ))) d₁) = d₁
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
    have h1 := hnat (m + 1) (((circularLadderRot hn).facePerm ^ Int.negSucc m) d₁)
    rwa [hinv] at h1

private lemma pow_facePerm_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    (((circularLadderRot hn).facePerm ^ 0) (clQuadDart hn i) = clDartEquiv hn ((i, 0), 1)) ∧
    (((circularLadderRot hn).facePerm ^ 1) (clQuadDart hn i) = clDartEquiv hn ((i + 1, 0), 0)) ∧
    (((circularLadderRot hn).facePerm ^ 2) (clQuadDart hn i) = clDartEquiv hn ((i + 1, 1), 1)) ∧
    (((circularLadderRot hn).facePerm ^ 3) (clQuadDart hn i) = clDartEquiv hn ((i, 1), 0)) ∧
    (((circularLadderRot hn).facePerm ^ 4) (clQuadDart hn i) = clQuadDart hn i) := by
  let φ := (circularLadderRot hn).facePerm
  have h0 : (φ ^ 0) (clQuadDart hn i) = clDartEquiv hn ((i, 0), 1) := rfl
  have h1 : (φ ^ 1) (clQuadDart hn i) = clDartEquiv hn ((i + 1, 0), 0) := by
    rw [pow_one, clQuadDart, facePerm_clDartEquiv]; simp [clCoordFaceStep, mk_one_eq_one hn]
  have h2 : (φ ^ 2) (clQuadDart hn i) = clDartEquiv hn ((i + 1, 1), 1) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h1, facePerm_clDartEquiv]; simp [clCoordFaceStep]
  have h3 : (φ ^ 3) (clQuadDart hn i) = clDartEquiv hn ((i, 1), 0) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h2, facePerm_clDartEquiv]
    simp [clCoordFaceStep, mk_one_eq_one hn]
  have h4 : (φ ^ 4) (clQuadDart hn i) = clQuadDart hn i := by
    rw [pow_succ', Equiv.Perm.mul_apply, h3, facePerm_clDartEquiv]; rfl
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma pow_facePerm_clInnerDart {n : ℕ} [NeZero n] (hn : 2 < n) (m : ℕ) :
    ((circularLadderRot hn).facePerm ^ m) (clInnerDart hn) =
      clDartEquiv hn ((-(m • (1 : Fin n)), 0), 2) := by
  induction m with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, zero_smul, neg_zero]
    unfold clInnerDart; rw [mk_zero_eq_zero hn]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, facePerm_clDartEquiv, succ_nsmul]
    simp only [clCoordFaceStep, mk_one_eq_one hn]; congr 2; abel_nf

private lemma pow_facePerm_clOuterDart {n : ℕ} [NeZero n] (hn : 2 < n) (m : ℕ) :
    ((circularLadderRot hn).facePerm ^ m) (clOuterDart hn) =
      clDartEquiv hn ((m • (1 : Fin n), 1), 2) := by
  induction m with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, zero_smul]
    unfold clOuterDart; rw [mk_zero_eq_zero hn]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, facePerm_clDartEquiv, succ_nsmul]
    simp [clCoordFaceStep, mk_one_eq_one hn]

private lemma sameCycle_clFaceRep {n : ℕ} (hn : 2 < n) (d : (circularLadder n).Dart) :
    (circularLadderRot hn).facePerm.SameCycle (clFaceRep hn (clFaceIdx hn d)) d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨⟨i, b⟩, k⟩, rfl⟩ := (clDartEquiv hn).surjective d
  simp only [clFaceIdx, Equiv.symm_apply_apply]
  fin_cases b <;> fin_cases k
  · simp only [clCoordFaceIdx, clFaceRep, mk_one_eq_one hn]
    have hq := (pow_facePerm_clQuadDart hn (i - 1)).2.1
    simp only [sub_add_cancel] at hq; exact ⟨1, by simpa using hq⟩
  · exact Equiv.Perm.SameCycle.rfl
  · simp only [clCoordFaceIdx, clFaceRep]
    refine ⟨((-i).val : ℤ), ?_⟩
    rw [zpow_natCast, pow_facePerm_clInnerDart hn, val_nsmul_one (-i), neg_neg]; rfl
  · simp only [clCoordFaceIdx, clFaceRep]
    exact ⟨3, by simpa using (pow_facePerm_clQuadDart hn i).2.2.2.1⟩
  · simp only [clCoordFaceIdx, clFaceRep, mk_one_eq_one hn]
    have hq := (pow_facePerm_clQuadDart hn (i - 1)).2.2.1
    simp only [sub_add_cancel] at hq; exact ⟨2, by simpa using hq⟩
  · simp only [clCoordFaceIdx, clFaceRep]
    refine ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, pow_facePerm_clOuterDart hn, val_nsmul_one i]; rfl

private lemma facePerm_sameCycle_iff_clFaceIdx {n : ℕ} (hn : 2 < n)
    {d₁ d₂ : (circularLadder n).Dart} :
    (circularLadderRot hn).facePerm.SameCycle d₁ d₂ ↔ clFaceIdx hn d₁ = clFaceIdx hn d₂ :=
  ⟨clFaceIdx_eq_of_sameCycle hn,
    fun h ↦ (sameCycle_clFaceRep hn d₁).symm.trans (h ▸ sameCycle_clFaceRep hn d₂)⟩

/-- Equivalence between the `facePerm`-orbit quotient of `circularLadderRot hn` and `Fin n ⊕ Fin 2`
(`n` quadrilateral faces plus `2` opposite `n`-gon faces). -/
def clFaceQuotEquiv {n : ℕ} (hn : 2 < n) :
    Quotient (Equiv.Perm.SameCycle.setoid (circularLadderRot hn).facePerm) ≃ Fin n ⊕ Fin 2 where
  toFun := Quotient.lift (clFaceIdx hn) (fun _ _ h ↦ clFaceIdx_eq_of_sameCycle hn h)
  invFun idx := ⟦clFaceRep hn idx⟧
  left_inv q := Quotient.inductionOn q (fun d ↦ Quotient.sound (sameCycle_clFaceRep hn d))
  right_inv idx := clFaceIdx_clFaceRep hn idx

/-- Distinct quadrilateral face representatives lie in distinct `facePerm`-orbits. -/
theorem not_sameCycle_clQuadDart {n : ℕ} (hn : 2 < n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) (clQuadDart hn j) := by
  rw [facePerm_sameCycle_iff_clFaceIdx]
  change clFaceIdx hn (clFaceRep hn (Sum.inl i)) ≠ clFaceIdx hn (clFaceRep hn (Sum.inl j))
  rw [clFaceIdx_clFaceRep, clFaceIdx_clFaceRep]
  exact fun h ↦ hij (Sum.inl.inj h)

/-- No quadrilateral face representative lies in the `facePerm`-orbit of `clInnerDart`. -/
theorem not_sameCycle_clQuadDart_clInnerDart {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ¬ (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) (clInnerDart hn) := by
  rw [facePerm_sameCycle_iff_clFaceIdx]
  change clFaceIdx hn (clFaceRep hn (Sum.inl i)) ≠ clFaceIdx hn (clFaceRep hn (Sum.inr 0))
  rw [clFaceIdx_clFaceRep, clFaceIdx_clFaceRep]; exact Sum.inl_ne_inr

/-- No quadrilateral face representative lies in the `facePerm`-orbit of `clOuterDart`. -/
theorem not_sameCycle_clQuadDart_clOuterDart {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ¬ (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) (clOuterDart hn) := by
  rw [facePerm_sameCycle_iff_clFaceIdx]
  change clFaceIdx hn (clFaceRep hn (Sum.inl i)) ≠ clFaceIdx hn (clFaceRep hn (Sum.inr 1))
  rw [clFaceIdx_clFaceRep, clFaceIdx_clFaceRep]; exact Sum.inl_ne_inr

/-- The inner and outer `n`-gon representatives lie in distinct `facePerm`-orbits. -/
theorem not_sameCycle_clInnerDart_clOuterDart {n : ℕ} (hn : 2 < n) :
    ¬ (circularLadderRot hn).facePerm.SameCycle (clInnerDart hn) (clOuterDart hn) := by
  rw [facePerm_sameCycle_iff_clFaceIdx]
  change clFaceIdx hn (clFaceRep hn (Sum.inr 0)) ≠ clFaceIdx hn (clFaceRep hn (Sum.inr 1))
  rw [clFaceIdx_clFaceRep, clFaceIdx_clFaceRep]
  exact fun h ↦ absurd (Sum.inr.inj h) (by decide)

/-- Every dart of `circularLadder n` lies in the `facePerm`-orbit of a unique canonical
representative among `clQuadDart hn i` (`i : Fin n`), `clInnerDart hn`, and `clOuterDart hn`. -/
theorem existsUnique_faceRep_circularLadderRot {n : ℕ} (hn : 2 < n)
    (d : (circularLadder n).Dart) :
    ∃! idx : Fin n ⊕ Fin 2,
      (circularLadderRot hn).facePerm.SameCycle
        (match idx with
          | Sum.inl i => clQuadDart hn i
          | Sum.inr ⟨0, _⟩ => clInnerDart hn
          | Sum.inr ⟨1, _⟩ => clOuterDart hn) d := by
  refine ⟨clFaceIdx hn d, ?_, fun idx h ↦ ?_⟩
  · have hs := sameCycle_clFaceRep hn d
    rcases hidx : clFaceIdx hn d with i | b
    · rw [hidx] at hs; exact hs
    · rw [hidx] at hs; fin_cases b <;> exact hs
  · have hrep : (circularLadderRot hn).facePerm.SameCycle (clFaceRep hn idx) d := by
      rcases idx with i | b
      · exact h
      · fin_cases b <;> exact h
    have heq := (facePerm_sameCycle_iff_clFaceIdx hn).mp hrep
    rwa [clFaceIdx_clFaceRep] at heq

/-- Every dart of `circularLadder n` lies in the `facePerm`-cycle of one of `clQuadDart hn i`,
`clInnerDart hn`, or `clOuterDart hn`. -/
theorem sameCycle_circularLadderRot_cases {n : ℕ} (hn : 2 < n)
    (d : (circularLadder n).Dart) :
    (∃ i : Fin n, (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) d) ∨
      (circularLadderRot hn).facePerm.SameCycle (clInnerDart hn) d ∨
      (circularLadderRot hn).facePerm.SameCycle (clOuterDart hn) d := by
  have h := sameCycle_clFaceRep hn d
  rcases hidx : clFaceIdx hn d with i | b
  · rw [hidx] at h; exact Or.inl ⟨i, h⟩
  · rw [hidx] at h
    fin_cases b
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Total face count of `circularLadderRot hn` equals `n + 2`. -/
@[simp]
theorem faceCount_circularLadderRot {n : ℕ} (hn : 2 < n) :
    (circularLadderRot hn).faceCount = n + 2 := by
  change SimpleGraph.permOrbitCount (circularLadderRot hn).facePerm +
    SimpleGraph.isoCount (circularLadder n) = n + 2
  rw [SimpleGraph.permOrbitCount_def, isoCount_circularLadder hn, add_zero,
    Nat.card_congr (clFaceQuotEquiv hn), Nat.card_sum, Nat.card_fin, Nat.card_fin]

/-- Euler characteristic of `circularLadderRot hn` equals `2`. -/
@[simp]
theorem eulerChar_circularLadderRot {n : ℕ} (hn : 2 < n) :
    (circularLadderRot hn).eulerChar = 2 := by
  change (Nat.card (Fin n × Fin 2) : ℤ) - (Nat.card (circularLadder n).edgeSet : ℤ) +
    ((circularLadderRot hn).faceCount : ℤ) = 2
  rw [natCard_verts_circularLadder, card_edgeSet_circularLadder hn, faceCount_circularLadderRot hn]
  push_cast; ring

/-- `circularLadderRot hn` is a genus-`0` planar map on `circularLadder n`. -/
theorem isPlanarMap_circularLadderRot {n : ℕ} (hn : 2 < n) :
    SimpleGraph.IsPlanarMap (circularLadderRot hn) := by
  rw [SimpleGraph.isPlanarMap_iff, eulerChar_circularLadderRot hn, compCount_circularLadder hn]
  norm_num

/-! ### 4. Vertex Sets and Facial Walks of Each Face of `circularLadderRot` -/

/-- Exact vertex set `{d'.fst | facePerm.SameCycle (clQuadDart hn i) d'}` of the `i`-th
quadrilateral face of `circularLadderRot hn`. -/
theorem faceVertSet_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    ((fun d' : (circularLadder n).Dart ↦ d'.fst) ''
      {d' | (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) d'}) =
      {(i, 0), (i + 1, 0), (i + 1, 1), (i, 1)} := by
  ext ⟨j, b⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨d', hsc, hfst⟩
    rw [facePerm_sameCycle_iff_clFaceIdx] at hsc
    have hi : clFaceIdx hn (clQuadDart hn i) = Sum.inl i := clFaceIdx_clFaceRep hn (Sum.inl i)
    rw [hi] at hsc
    obtain ⟨⟨⟨j', b'⟩, k⟩, rfl⟩ := (clDartEquiv hn).surjective d'
    have hj : j' = j := congrArg Prod.fst hfst
    have hb : b' = b := congrArg Prod.snd hfst
    subst hj; subst hb
    simp only [clFaceIdx, Equiv.symm_apply_apply] at hsc
    fin_cases b' <;> fin_cases k
    · right; left
      have heq : i = j' - 1 := by
        simpa only [clCoordFaceIdx, mk_one_eq_one hn] using Sum.inl.inj hsc
      exact ⟨by rw [heq]; abel, rfl⟩
    · left
      exact ⟨(Sum.inl.inj hsc).symm, rfl⟩
    · exact absurd hsc Sum.inl_ne_inr
    · right; right; right
      exact ⟨(Sum.inl.inj hsc).symm, rfl⟩
    · right; right; left
      have heq : i = j' - 1 := by
        simpa only [clCoordFaceIdx, mk_one_eq_one hn] using Sum.inl.inj hsc
      exact ⟨by rw [heq]; abel, rfl⟩
    · exact absurd hsc Sum.inl_ne_inr
  · have hpow := pow_facePerm_clQuadDart hn i
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]; exact ⟨clQuadDart hn i, Equiv.Perm.SameCycle.rfl, fst_clQuadDart hn i⟩
    · rw [h1, h2]
      exact ⟨((circularLadderRot hn).facePerm ^ 1) (clQuadDart hn i), ⟨1, rfl⟩,
        (congrArg (fun d ↦ d.fst) hpow.2.1).trans rfl⟩
    · rw [h1, h2]
      exact ⟨((circularLadderRot hn).facePerm ^ 2) (clQuadDart hn i), ⟨2, rfl⟩,
        (congrArg (fun d ↦ d.fst) hpow.2.2.1).trans rfl⟩
    · rw [h1, h2]
      exact ⟨((circularLadderRot hn).facePerm ^ 3) (clQuadDart hn i), ⟨3, rfl⟩,
        (congrArg (fun d ↦ d.fst) hpow.2.2.2.1).trans rfl⟩

/-- Exact vertex set of the inner `n`-gon face of `circularLadderRot hn`. -/
theorem faceVertSet_clInnerDart {n : ℕ} (hn : 2 < n) :
    ((fun d' : (circularLadder n).Dart ↦ d'.fst) ''
      {d' | (circularLadderRot hn).facePerm.SameCycle (clInnerDart hn) d'}) =
      {x : Fin n × Fin 2 | x.2 = 0} := by
  ext ⟨j, b⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d', hsc, hfst⟩
    rw [facePerm_sameCycle_iff_clFaceIdx] at hsc
    have hi : clFaceIdx hn (clInnerDart hn) = Sum.inr 0 := clFaceIdx_clFaceRep hn (Sum.inr 0)
    rw [hi] at hsc
    obtain ⟨⟨⟨j', b'⟩, k⟩, rfl⟩ := (clDartEquiv hn).surjective d'
    have hb : b' = b := congrArg Prod.snd hfst
    subst hb
    simp only [clFaceIdx, Equiv.symm_apply_apply] at hsc
    fin_cases b' <;> fin_cases k <;> simp [clCoordFaceIdx] at hsc
    rfl
  · intro hb; subst hb
    refine ⟨clDartEquiv hn ((j, 0), 2), ?_, rfl⟩
    rw [facePerm_sameCycle_iff_clFaceIdx]
    have hi : clFaceIdx hn (clInnerDart hn) = Sum.inr 0 := clFaceIdx_clFaceRep hn (Sum.inr 0)
    rw [hi]; simp [clFaceIdx, clCoordFaceIdx]

/-- Exact vertex set of the outer `n`-gon face of `circularLadderRot hn`. -/
theorem faceVertSet_clOuterDart {n : ℕ} (hn : 2 < n) :
    ((fun d' : (circularLadder n).Dart ↦ d'.fst) ''
      {d' | (circularLadderRot hn).facePerm.SameCycle (clOuterDart hn) d'}) =
      {x : Fin n × Fin 2 | x.2 = 1} := by
  ext ⟨j, b⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d', hsc, hfst⟩
    rw [facePerm_sameCycle_iff_clFaceIdx] at hsc
    have hi : clFaceIdx hn (clOuterDart hn) = Sum.inr 1 := clFaceIdx_clFaceRep hn (Sum.inr 1)
    rw [hi] at hsc
    obtain ⟨⟨⟨j', b'⟩, k⟩, rfl⟩ := (clDartEquiv hn).surjective d'
    have hb : b' = b := congrArg Prod.snd hfst
    subst hb
    simp only [clFaceIdx, Equiv.symm_apply_apply] at hsc
    fin_cases b' <;> fin_cases k <;> simp [clCoordFaceIdx] at hsc
    rfl
  · intro hb; subst hb
    refine ⟨clDartEquiv hn ((j, 1), 2), ?_, rfl⟩
    rw [facePerm_sameCycle_iff_clFaceIdx]
    have hi : clFaceIdx hn (clOuterDart hn) = Sum.inr 1 := clFaceIdx_clFaceRep hn (Sum.inr 1)
    rw [hi]; simp [clFaceIdx, clCoordFaceIdx]

/-- Finset of vertices of the `i`-th quadrilateral face of `circularLadderRot hn`. -/
theorem faceVertFinset_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    (Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) d' ∧ d'.fst = v) =
      {(i, 0), (i + 1, 0), (i + 1, 1), (i, 1)} := by
  ext v
  have h := Set.ext_iff.mp (faceVertSet_clQuadDart hn i) v
  simpa [Finset.mem_filter] using h

/-- Each quadrilateral face of `circularLadderRot hn` contains exactly `4` vertices. -/
theorem card_faceVertFinset_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    #(Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clQuadDart hn i) d' ∧ d'.fst = v) = 4 := by
  rw [faceVertFinset_clQuadDart hn i]
  have hne : i + 1 ≠ i := fin_add_one_ne_self hn i
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · intro h; rw [Finset.mem_singleton, Prod.mk.injEq] at h; exact hne h.1
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h01 h2
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact h01 h2
    · exact h01 h2

/-- Finset of vertices of the inner `n`-gon face of `circularLadderRot hn`. -/
theorem faceVertFinset_clInnerDart {n : ℕ} (hn : 2 < n) :
    (Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clInnerDart hn) d' ∧ d'.fst = v) =
      Finset.univ.filter (fun x : Fin n × Fin 2 ↦ x.2 = 0) := by
  ext v
  have h := Set.ext_iff.mp (faceVertSet_clInnerDart hn) v
  simpa [Finset.mem_filter] using h

/-- The inner `n`-gon face of `circularLadderRot hn` contains exactly `n` vertices. -/
theorem card_faceVertFinset_clInnerDart {n : ℕ} (hn : 2 < n) :
    #(Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clInnerDart hn) d' ∧ d'.fst = v) = n := by
  rw [faceVertFinset_clInnerDart hn]
  have heq : Finset.univ.filter (fun x : Fin n × Fin 2 ↦ x.2 = 0) =
      Finset.univ.image (fun i : Fin n ↦ (i, (0 : Fin 2))) := by
    ext ⟨i, b⟩; fin_cases b
    · simp
    · simp [show (1 : Fin 2) ≠ 0 by decide]
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_univ, Fintype.card_fin]

/-- Finset of vertices of the outer `n`-gon face of `circularLadderRot hn`. -/
theorem faceVertFinset_clOuterDart {n : ℕ} (hn : 2 < n) :
    (Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clOuterDart hn) d' ∧ d'.fst = v) =
      Finset.univ.filter (fun x : Fin n × Fin 2 ↦ x.2 = 1) := by
  ext v
  have h := Set.ext_iff.mp (faceVertSet_clOuterDart hn) v
  simpa [Finset.mem_filter] using h

/-- The outer `n`-gon face of `circularLadderRot hn` contains exactly `n` vertices. -/
theorem card_faceVertFinset_clOuterDart {n : ℕ} (hn : 2 < n) :
    #(Finset.univ.filter fun v ↦
      ∃ d', (circularLadderRot hn).facePerm.SameCycle (clOuterDart hn) d' ∧ d'.fst = v) = n := by
  rw [faceVertFinset_clOuterDart hn]
  have heq : Finset.univ.filter (fun x : Fin n × Fin 2 ↦ x.2 = 1) =
      Finset.univ.image (fun i : Fin n ↦ (i, (1 : Fin 2))) := by
    ext ⟨i, b⟩; fin_cases b
    · simp [show (0 : Fin 2) ≠ 1 by decide]
    · simp
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_univ, Fintype.card_fin]

private lemma faceLen_eq_of_minimal_period {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d : G.Dart) {L : ℕ} (hL : 0 < L)
    (hfix : (R.facePerm ^ L) d = d)
    (hmin : ∀ k : ℕ, 0 < k → k < L → (R.facePerm ^ k) d ≠ d) :
    R.faceLen d = L := by
  have hfin := R.hasFiniteFace_of_finite d
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin (R.faceLen d) (R.faceLen_pos hfin) hlt (R.pow_faceLen_facePerm hfin)
  · exact R.pow_ne_self_of_lt_faceLen hfin hL hgt hfix

/-- Facial walk length of every quadrilateral face of `circularLadderRot hn` is `4`. -/
@[simp]
theorem faceLen_clQuadDart {n : ℕ} (hn : 2 < n) (i : Fin n) :
    (circularLadderRot hn).faceLen (clQuadDart hn i) = 4 := by
  have : NeZero n := ⟨by omega⟩
  have hpow := pow_facePerm_clQuadDart hn i
  refine faceLen_eq_of_minimal_period (circularLadderRot hn) (clQuadDart hn i)
    (by omega) hpow.2.2.2.2 (fun k hk0 hk4 hfix ↦ ?_)
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rw [hpow.2.1] at hfix
    have h01 : (0 : Fin 3) = 1 := congrArg Prod.snd ((clDartEquiv hn).injective hfix)
    exact absurd h01 (by decide)
  · rw [hpow.2.2.1] at hfix
    have h10 : (1 : Fin 2) = 0 := congrArg (fun p ↦ p.1.2) ((clDartEquiv hn).injective hfix)
    exact absurd h10 (by decide)
  · rw [hpow.2.2.2.1] at hfix
    have h10 : (1 : Fin 2) = 0 := congrArg (fun p ↦ p.1.2) ((clDartEquiv hn).injective hfix)
    exact absurd h10 (by decide)

/-- Explicit facial walk of `clQuadDart hn i`. -/
theorem faceWalk_clQuadDart {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    (circularLadderRot hn).faceWalk (clQuadDart hn i) =
      [(i, 0), (i + 1, 0), (i + 1, 1), (i, 1)] := by
  have hpow := pow_facePerm_clQuadDart hn i
  refine List.ext_getElem (by simp [faceLen_clQuadDart hn i]) (fun k hk1 hk2 ↦ ?_)
  rw [(circularLadderRot hn).getElem_faceWalk]
  simp only [List.length_cons, List.length_nil] at hk2
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hpow.1]; rfl
  · rw [hpow.2.1]; rfl
  · rw [hpow.2.2.1]; rfl
  · rw [hpow.2.2.2.1]; rfl

/-- Facial walk length of the inner `n`-gon face of `circularLadderRot hn` is `n`. -/
@[simp]
theorem faceLen_clInnerDart {n : ℕ} (hn : 2 < n) :
    (circularLadderRot hn).faceLen (clInnerDart hn) = n := by
  have : NeZero n := ⟨by omega⟩
  have hfix_n : ((circularLadderRot hn).facePerm ^ n) (clInnerDart hn) = clInnerDart hn := by
    rw [pow_facePerm_clInnerDart hn n, nsmul_one_self, neg_zero]
    unfold clInnerDart; rw [mk_zero_eq_zero hn]
  refine faceLen_eq_of_minimal_period (circularLadderRot hn) (clInnerDart hn)
    (by omega) hfix_n (fun k hk0 hkn hfix ↦ ?_)
  rw [pow_facePerm_clInnerDart hn k] at hfix
  have h0 : -(k • (1 : Fin n)) = 0 := by
    have h1 := congrArg (fun p ↦ p.1.1) ((clDartEquiv hn).injective hfix)
    rwa [mk_zero_eq_zero hn] at h1
  have hval := congrArg Fin.val (neg_eq_zero.mp h0)
  rw [nsmul_one_val, Nat.mod_eq_of_lt hkn, Fin.val_zero] at hval; omega

/-- Facial walk length of the outer `n`-gon face of `circularLadderRot hn` is `n`. -/
@[simp]
theorem faceLen_clOuterDart {n : ℕ} (hn : 2 < n) :
    (circularLadderRot hn).faceLen (clOuterDart hn) = n := by
  have : NeZero n := ⟨by omega⟩
  have hfix_n : ((circularLadderRot hn).facePerm ^ n) (clOuterDart hn) = clOuterDart hn := by
    rw [pow_facePerm_clOuterDart hn n, nsmul_one_self]
    unfold clOuterDart; rw [mk_zero_eq_zero hn]
  refine faceLen_eq_of_minimal_period (circularLadderRot hn) (clOuterDart hn)
    (by omega) hfix_n (fun k hk0 hkn hfix ↦ ?_)
  rw [pow_facePerm_clOuterDart hn k] at hfix
  have h0 : k • (1 : Fin n) = 0 := by
    have h1 := congrArg (fun p ↦ p.1.1) ((clDartEquiv hn).injective hfix)
    rwa [mk_zero_eq_zero hn] at h1
  have hval := congrArg Fin.val h0
  rw [nsmul_one_val, Nat.mod_eq_of_lt hkn, Fin.val_zero] at hval; omega

/-- Every facial walk of `circularLadderRot hn` is duplicate-free (`List.Nodup`), i.e., every face
boundary of `CL_n` is a simple vertex cycle. -/
theorem nodup_faceWalk_circularLadderRot {n : ℕ} (hn : 2 < n) (d : (circularLadder n).Dart) :
    ((circularLadderRot hn).faceWalk d).Nodup := by
  have : NeZero n := ⟨by omega⟩
  have hrot_step : ∀ {x : (circularLadder n).Dart},
      ((circularLadderRot hn).faceWalk x).Nodup →
      ((circularLadderRot hn).faceWalk ((circularLadderRot hn).facePerm x)).Nodup := by
    intro x hnd
    rw [(circularLadderRot hn).faceWalk_facePerm ((circularLadderRot hn).hasFiniteFace_of_finite x)]
    rcases hL : (circularLadderRot hn).faceWalk x with _ | ⟨a, rest⟩
    · exact List.nodup_nil
    · rw [hL] at hnd; rw [SimpleGraph.rotateSeqWalk_cons]
      obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hnd
      exact List.nodup_append.mpr ⟨hrest, List.nodup_singleton a,
        fun y hy z hz hyz ↦ ha_not (List.mem_singleton.mp hz ▸ hyz ▸ hy)⟩
  have hrot_nodup : ∀ {d₀ d₁ : (circularLadder n).Dart},
      (circularLadderRot hn).facePerm.SameCycle d₀ d₁ →
      ((circularLadderRot hn).faceWalk d₀).Nodup →
      ((circularLadderRot hn).faceWalk d₁).Nodup := by
    intro d₀ d₁ hsc hnd; obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
    induction m with
    | zero => simpa using hnd
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hrot_step (ih ⟨(m : ℤ), rfl⟩)
  rcases sameCycle_circularLadderRot_cases hn d with ⟨i, hsc⟩ | hsc | hsc
  · refine hrot_nodup hsc ?_
    rw [faceWalk_clQuadDart hn i]
    have hne : i + 1 ≠ i := fin_add_one_ne_self hn i
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp [hne, hne.symm, h01]
  · refine hrot_nodup hsc (List.nodup_iff_getElem?_ne_getElem?.mpr fun a b hab hb heq ↦ ?_)
    have hb' : b < n := by
      have := hb; rwa [SimpleGraph.RotationScheme.length_faceWalk, faceLen_clInnerDart hn] at this
    have ha : a < ((circularLadderRot hn).faceWalk (clInnerDart hn)).length := Nat.lt_trans hab hb
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at heq
    have hget := Option.some.inj heq
    rw [(circularLadderRot hn).getElem_faceWalk, (circularLadderRot hn).getElem_faceWalk,
      pow_facePerm_clInnerDart hn, pow_facePerm_clInnerDart hn] at hget
    have hfst : -(a • (1 : Fin n)) = -(b • (1 : Fin n)) := congrArg Prod.fst hget
    have hval := congrArg Fin.val (neg_inj.mp hfst)
    rw [nsmul_one_val, nsmul_one_val, Nat.mod_eq_of_lt (Nat.lt_trans hab hb'),
      Nat.mod_eq_of_lt hb'] at hval; omega
  · refine hrot_nodup hsc (List.nodup_iff_getElem?_ne_getElem?.mpr fun a b hab hb heq ↦ ?_)
    have hb' : b < n := by
      have := hb; rwa [SimpleGraph.RotationScheme.length_faceWalk, faceLen_clOuterDart hn] at this
    have ha : a < ((circularLadderRot hn).faceWalk (clOuterDart hn)).length := Nat.lt_trans hab hb
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at heq
    have hget := Option.some.inj heq
    rw [(circularLadderRot hn).getElem_faceWalk, (circularLadderRot hn).getElem_faceWalk,
      pow_facePerm_clOuterDart hn, pow_facePerm_clOuterDart hn] at hget
    have hfst : a • (1 : Fin n) = b • (1 : Fin n) := congrArg Prod.fst hget
    have hval := congrArg Fin.val hfst
    rw [nsmul_one_val, nsmul_one_val, Nat.mod_eq_of_lt (Nat.lt_trans hab hb'),
      Nat.mod_eq_of_lt hb'] at hval; omega

/-! ### 5. Nonzero $\mathbb{F}_3$-Sequence Sum Counting and $CL_n$ Face-Sum Solutions -/

/-- Number of everywhere-nonzero `ZMod 3`-valued sequences of length `n` whose sum equals `r`. -/
def nonzeroSpinSeqCount (n : ℕ) (r : ZMod 3) : ℕ :=
  Fintype.card {x : Fin n → ZMod 3 // (∀ i, x i ≠ 0) ∧ ∑ i, x i = r}

lemma nonzeroSpinSeqCount_def (n : ℕ) (r : ZMod 3) :
    nonzeroSpinSeqCount n r =
      Fintype.card {x : Fin n → ZMod 3 // (∀ i, x i ≠ 0) ∧ ∑ i, x i = r} := by
  unfold nonzeroSpinSeqCount; rfl

private lemma zmod3_eq_one_or_two {a : ZMod 3} (ha : a ≠ 0) : a = 1 ∨ a = 2 := by
  fin_cases a
  · exact (ha rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem nonzeroSpinSeqCount_zero_zero : nonzeroSpinSeqCount 0 0 = 1 := by
  unfold nonzeroSpinSeqCount
  have : Unique {x : Fin 0 → ZMod 3 // (∀ i, x i ≠ 0) ∧ ∑ i, x i = 0} :=
    { default := ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  exact Fintype.card_unique

@[simp]
theorem nonzeroSpinSeqCount_zero_of_ne {r : ZMod 3} (hr : r ≠ 0) :
    nonzeroSpinSeqCount 0 r = 0 := by
  unfold nonzeroSpinSeqCount
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, _, hsum⟩ ↦ hr ?_⟩
  simpa using hsum.symm

/-- No empty `ZMod 3`-sequence has residue sum `1`. -/
theorem nonzeroSpinSeqCount_zero_one : nonzeroSpinSeqCount 0 1 = 0 :=
  nonzeroSpinSeqCount_zero_of_ne (by decide)

/-- No empty `ZMod 3`-sequence has residue sum `2`. -/
theorem nonzeroSpinSeqCount_zero_two : nonzeroSpinSeqCount 0 2 = 0 :=
  nonzeroSpinSeqCount_zero_of_ne (by decide)

/-- One-step recurrence splitting off `x 0 ∈ {1, 2}` from a nonzero `ZMod 3`-sequence of length
`n + 1`. -/
theorem nonzeroSpinSeqCount_succ (n : ℕ) (r : ZMod 3) :
    nonzeroSpinSeqCount (n + 1) r =
      nonzeroSpinSeqCount n (r - 1) + nonzeroSpinSeqCount n (r - 2) := by
  unfold nonzeroSpinSeqCount
  rw [← Fintype.card_sum]
  have h1_ne : (1 : ZMod 3) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 3) ≠ 0 := by decide
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx0, hsum⟩ ↦
        if h1 : x 0 = 1 then
          Sum.inl ⟨Fin.tail x, fun j ↦ hx0 j.succ, by
            have hs := Fin.sum_univ_succ x
            rw [hsum, h1] at hs; exact eq_sub_iff_add_eq'.mpr hs.symm⟩
        else
          Sum.inr ⟨Fin.tail x, fun j ↦ hx0 j.succ, by
            have h2 : x 0 = 2 := (zmod3_eq_one_or_two (hx0 0)).resolve_left h1
            have hs := Fin.sum_univ_succ x
            rw [hsum, h2] at hs; exact eq_sub_iff_add_eq'.mpr hs.symm⟩
      invFun := Sum.elim
        (fun ⟨y, hy0, hsum⟩ ↦ ⟨Fin.cons 1 y, Fin.forall_fin_succ.mpr ⟨h1_ne, hy0⟩, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          change (1 : ZMod 3) + ∑ j, y j = r; rw [hsum, add_sub_cancel]⟩)
        (fun ⟨y, hy0, hsum⟩ ↦ ⟨Fin.cons 2 y, Fin.forall_fin_succ.mpr ⟨h2_ne, hy0⟩, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          change (2 : ZMod 3) + ∑ j, y j = r; rw [hsum, add_sub_cancel]⟩)
      left_inv := fun ⟨x, hx0, _⟩ ↦ by
        by_cases h1 : x 0 = 1
        · simp only [h1, ↓reduceDIte, Sum.elim_inl]
          exact Subtype.ext ((congrFun (congrArg Fin.cons h1.symm) (Fin.tail x)).trans
            (Fin.cons_self_tail x))
        · have h2 : x 0 = 2 := (zmod3_eq_one_or_two (hx0 0)).resolve_left h1
          simp only [h1, ↓reduceDIte, Sum.elim_inr]
          exact Subtype.ext ((congrFun (congrArg Fin.cons h2.symm) (Fin.tail x)).trans
            (Fin.cons_self_tail x))
      right_inv := by
        rintro (⟨y, _, _⟩ | ⟨y, _, _⟩)
        · simp [Fin.tail_cons]
        · have h21 : ((2 : ZMod 3) = 1) ↔ False := by decide
          simp [Fin.tail_cons, h21] }

private theorem three_mul_nonzeroSpinSeqCount_aux (n : ℕ) :
    (Even n →
      3 * nonzeroSpinSeqCount n 0 = 2 ^ n + 2 ∧
      3 * nonzeroSpinSeqCount n 1 = 2 ^ n - 1 ∧
      3 * nonzeroSpinSeqCount n 2 = 2 ^ n - 1) ∧
    (Odd n →
      3 * nonzeroSpinSeqCount n 0 = 2 ^ n - 2 ∧
      3 * nonzeroSpinSeqCount n 1 = 2 ^ n + 1 ∧
      3 * nonzeroSpinSeqCount n 2 = 2 ^ n + 1) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ by simp [nonzeroSpinSeqCount_zero_two], fun h ↦ (Nat.not_odd_zero h).elim⟩
  | succ n ih =>
    have h01 : (0 : ZMod 3) - 1 = 2 := by decide
    have h02 : (0 : ZMod 3) - 2 = 1 := by decide
    have h11 : (1 : ZMod 3) - 1 = 0 := by decide
    have h12 : (1 : ZMod 3) - 2 = 2 := by decide
    have h21 : (2 : ZMod 3) - 1 = 1 := by decide
    have h22 : (2 : ZMod 3) - 2 = 0 := by decide
    have hc0 := nonzeroSpinSeqCount_succ n 0
    have hc1 := nonzeroSpinSeqCount_succ n 1
    have hc2 := nonzeroSpinSeqCount_succ n 2
    rw [h01, h02] at hc0; rw [h11, h12] at hc1; rw [h21, h22] at hc2
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · obtain ⟨k, rfl⟩ : Odd n := by
        rw [← Nat.not_even_iff_odd]; intro hen; obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := hen; omega
      have hpow2 : 2 ≤ 2 ^ (2 * k + 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 2 * k + 1)
      obtain ⟨ih0, ih1, ih2⟩ := ih.2 ⟨k, rfl⟩; omega
    · have hen : Even n := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      obtain ⟨ih0, ih1, ih2⟩ := ih.1 hen; omega

/-- Exact identity `3 * nonzeroSpinSeqCount n 0 = 2 ^ n + 2` for even `n`. -/
theorem three_mul_nonzeroSpinSeqCount_zero_of_even {n : ℕ} (hn : Even n) :
    3 * nonzeroSpinSeqCount n 0 = 2 ^ n + 2 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).1 hn).1

/-- Exact identity `3 * nonzeroSpinSeqCount n 1 = 2 ^ n - 1` for even `n`. -/
theorem three_mul_nonzeroSpinSeqCount_one_of_even {n : ℕ} (hn : Even n) :
    3 * nonzeroSpinSeqCount n 1 = 2 ^ n - 1 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).1 hn).2.1

/-- Exact identity `3 * nonzeroSpinSeqCount n 2 = 2 ^ n - 1` for even `n`. -/
theorem three_mul_nonzeroSpinSeqCount_two_of_even {n : ℕ} (hn : Even n) :
    3 * nonzeroSpinSeqCount n 2 = 2 ^ n - 1 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).1 hn).2.2

/-- Exact identity `3 * nonzeroSpinSeqCount n 0 = 2 ^ n - 2` for odd `n`. -/
theorem three_mul_nonzeroSpinSeqCount_zero_of_odd {n : ℕ} (hn : Odd n) :
    3 * nonzeroSpinSeqCount n 0 = 2 ^ n - 2 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).2 hn).1

/-- Exact identity `3 * nonzeroSpinSeqCount n 1 = 2 ^ n + 1` for odd `n`. -/
theorem three_mul_nonzeroSpinSeqCount_one_of_odd {n : ℕ} (hn : Odd n) :
    3 * nonzeroSpinSeqCount n 1 = 2 ^ n + 1 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).2 hn).2.1

/-- Exact identity `3 * nonzeroSpinSeqCount n 2 = 2 ^ n + 1` for odd `n`. -/
theorem three_mul_nonzeroSpinSeqCount_two_of_odd {n : ℕ} (hn : Odd n) :
    3 * nonzeroSpinSeqCount n 2 = 2 ^ n + 1 :=
  ((three_mul_nonzeroSpinSeqCount_aux n).2 hn).2.2

/-- For even `n`, `nonzeroSpinSeqCount n 0 = (2 ^ n + 2) / 3`. -/
theorem nonzeroSpinSeqCount_zero_of_even {n : ℕ} (hn : Even n) :
    nonzeroSpinSeqCount n 0 = (2 ^ n + 2) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_zero_of_even hn; omega

/-- For even `n`, `nonzeroSpinSeqCount n 1 = (2 ^ n - 1) / 3`. -/
theorem nonzeroSpinSeqCount_one_of_even {n : ℕ} (hn : Even n) :
    nonzeroSpinSeqCount n 1 = (2 ^ n - 1) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_one_of_even hn; omega

/-- For even `n`, `nonzeroSpinSeqCount n 2 = (2 ^ n - 1) / 3`. -/
theorem nonzeroSpinSeqCount_two_of_even {n : ℕ} (hn : Even n) :
    nonzeroSpinSeqCount n 2 = (2 ^ n - 1) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_two_of_even hn; omega

/-- For odd `n`, `nonzeroSpinSeqCount n 0 = (2 ^ n - 2) / 3`. -/
theorem nonzeroSpinSeqCount_zero_of_odd {n : ℕ} (hn : Odd n) :
    nonzeroSpinSeqCount n 0 = (2 ^ n - 2) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_zero_of_odd hn; omega

/-- For odd `n`, `nonzeroSpinSeqCount n 1 = (2 ^ n + 1) / 3`. -/
theorem nonzeroSpinSeqCount_one_of_odd {n : ℕ} (hn : Odd n) :
    nonzeroSpinSeqCount n 1 = (2 ^ n + 1) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_one_of_odd hn; omega

/-- For odd `n`, `nonzeroSpinSeqCount n 2 = (2 ^ n + 1) / 3`. -/
theorem nonzeroSpinSeqCount_two_of_odd {n : ℕ} (hn : Odd n) :
    nonzeroSpinSeqCount n 2 = (2 ^ n + 1) / 3 := by
  have := three_mul_nonzeroSpinSeqCount_two_of_odd hn; omega

@[simp]
theorem nonzeroSpinSeqCount_one_zero : nonzeroSpinSeqCount 1 0 = 0 := by
  rw [nonzeroSpinSeqCount_zero_of_odd (by decide)]; norm_num

/-- Everywhere-nonzero `ZMod 3` spin assignments on `Fin n × Fin 2` whose sums vanish on all `n`
quadrilateral faces and both `n`-gon faces of `circularLadder n`. -/
def IsCircularLadderProperSpin {n : ℕ} [NeZero n] (σ : Fin n × Fin 2 → ZMod 3) : Prop :=
  (∀ x, σ x ≠ 0) ∧
    (∀ i : Fin n, σ (i, 0) + σ (i + 1, 0) + σ (i + 1, 1) + σ (i, 1) = 0) ∧
    (∑ i : Fin n, σ (i, 0) = 0) ∧
    (∑ i : Fin n, σ (i, 1) = 0)

lemma isCircularLadderProperSpin_def {n : ℕ} [NeZero n] (σ : Fin n × Fin 2 → ZMod 3) :
    IsCircularLadderProperSpin σ ↔
      (∀ x, σ x ≠ 0) ∧
        (∀ i : Fin n, σ (i, 0) + σ (i + 1, 0) + σ (i + 1, 1) + σ (i, 1) = 0) ∧
        (∑ i : Fin n, σ (i, 0) = 0) ∧
        (∑ i : Fin n, σ (i, 1) = 0) := by
  unfold IsCircularLadderProperSpin; rfl

instance instDecidablePredIsCircularLadderProperSpin {n : ℕ} [NeZero n] :
    DecidablePred (@IsCircularLadderProperSpin n _) :=
  fun _ ↦ decidable_of_iff' _ (isCircularLadderProperSpin_def _)

private lemma zmod3_two_mul_ne_zero {a : ZMod 3} (ha : a ≠ 0) : a + a ≠ 0 := by
  rcases zmod3_eq_one_or_two ha with rfl | rfl <;> decide

private lemma zmod3_eq_or_eq_neg {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    b = a ∨ b = -a := by
  rcases zmod3_eq_one_or_two ha with rfl | rfl <;>
    rcases zmod3_eq_one_or_two hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl rfl

private lemma zmod3_quad_step {a b c d : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (_hd : d ≠ 0) (hsum : a + b + c + d = 0) (had : a = d) :
    b = -a ∧ c = -a := by
  subst had
  rcases zmod3_eq_one_or_two ha with rfl | rfl <;>
    rcases zmod3_eq_one_or_two hb with rfl | rfl <;>
      rcases zmod3_eq_one_or_two hc with rfl | rfl
  all_goals first | (exfalso; revert hsum; decide) | decide

private lemma zmod3_triple_sum_zero {a b c : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c = 0) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = -1 ∧ b = -1 ∧ c = -1) := by
  rcases zmod3_eq_one_or_two ha with rfl | rfl <;>
    rcases zmod3_eq_one_or_two hb with rfl | rfl <;>
      rcases zmod3_eq_one_or_two hc with rfl | rfl
  all_goals first | (exfalso; revert hsum; decide) | decide

/-- Classification of proper spin assignments on `CL_n` (`2 < n`): either every rung carries
opposite spins (`σ (i, 1) = -σ (i, 0)`), or `n` is even and every rung carries equal spins
alternating in sign around the `n`-cycle. -/
theorem isCircularLadderProperSpin_iff_cases {n : ℕ} [NeZero n] (hn : 2 < n)
    (σ : Fin n × Fin 2 → ZMod 3) :
    IsCircularLadderProperSpin σ ↔
      ((∀ i, σ (i, 0) ≠ 0) ∧ (∀ i, σ (i, 1) = -σ (i, 0)) ∧ ∑ i, σ (i, 0) = 0) ∨
        (Even n ∧ σ (0, 0) ≠ 0 ∧
          ∀ (j : Fin n) (b : Fin 2),
            σ (j, b) = if Even j.val then σ (0, 0) else -σ (0, 0)) := by
  rw [isCircularLadderProperSpin_def]
  constructor
  · rintro ⟨hnz, hquad, hsum0, _⟩
    by_cases hopp : ∀ i : Fin n, σ (i, 1) = -σ (i, 0)
    · exact Or.inl ⟨fun i ↦ hnz (i, 0), hopp, hsum0⟩
    · push Not at hopp
      obtain ⟨i₀, hi₀_ne⟩ := hopp
      have hi₀_eq : σ (i₀, 0) = σ (i₀, 1) :=
        ((zmod3_eq_or_eq_neg (hnz (i₀, 0)) (hnz (i₀, 1))).resolve_right hi₀_ne).symm
      have hnext : ∀ i : Fin n, σ (i, 0) = σ (i, 1) →
          σ (i + 1, 0) = -σ (i, 0) ∧ σ (i + 1, 1) = -σ (i, 0) := fun i hi ↦
        zmod3_quad_step (hnz (i, 0)) (hnz (i + 1, 0)) (hnz (i + 1, 1)) (hnz (i, 1))
          (hquad i) hi
      have hall_eq : ∀ j : Fin n, σ (j, 0) = σ (j, 1) := by
        have hstep_k : ∀ k : ℕ, σ (i₀ + k • 1, 0) = σ (i₀ + k • 1, 1) := fun k ↦ by
          induction k with
          | zero => simpa using hi₀_eq
          | succ k ih =>
            rw [succ_nsmul, ← add_assoc]
            exact (hnext (i₀ + k • 1) ih).1.trans (hnext (i₀ + k • 1) ih).2.symm
        intro j
        have hj : i₀ + (j - i₀).val • 1 = j := by rw [val_nsmul_one, add_sub_cancel]
        simpa [hj] using hstep_k (j - i₀).val
      have hnat_alt : ∀ k : ℕ,
          σ (k • 1, 0) = if Even k then σ (0, 0) else -σ (0, 0) := fun k ↦ by
        induction k with
        | zero => simp [Even.zero]
        | succ k ih =>
          rw [succ_nsmul, (hnext (k • 1) (hall_eq _)).1, ih]
          by_cases hk : Even k
          · have hodd : ¬ Even (k + 1) := fun h ↦ by
              obtain ⟨a, ha⟩ := hk; obtain ⟨b, hb⟩ := h; omega
            simp [hk, hodd]
          · have hev : Even (k + 1) := by
              rw [Nat.not_even_iff_odd] at hk; obtain ⟨a, ha⟩ := hk; exact ⟨a + 1, by omega⟩
            simp [hk, hev]
      have hev_n : Even n := by
        by_contra hnot_ev
        have h_at_n := hnat_alt n
        rw [nsmul_one_self, ite_eq_right_iff.mpr fun h ↦ (hnot_ev h).elim] at h_at_n
        exact zmod3_two_mul_ne_zero (hnz (0, 0)) (eq_neg_iff_add_eq_zero.mp h_at_n)
      refine Or.inr ⟨hev_n, hnz (0, 0), fun j b ↦ ?_⟩
      have hj0 := hnat_alt j.val
      rw [val_nsmul_one j] at hj0
      fin_cases b
      · exact hj0
      · exact (hall_eq j).symm.trans hj0
  · rintro (⟨hnz0, hopp, hsum0⟩ | ⟨hev_n, hnz0, hform⟩)
    · refine ⟨?_, fun i ↦ by rw [hopp (i + 1), hopp i]; abel, hsum0, ?_⟩
      · rintro ⟨i, b⟩
        fin_cases b
        · exact hnz0 i
        · change σ (i, 1) ≠ 0; rw [hopp i, neg_ne_zero]; exact hnz0 i
      · simp_rw [hopp, Finset.sum_neg_distrib, hsum0, neg_zero]
    · have hval1 : ((1 : Fin n)).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      let s₀ : ZMod 3 := σ (0, 0)
      have hsum_alt : ∑ i : Fin n, (if Even i.val then s₀ else -s₀) = 0 := by
        obtain ⟨m, hm⟩ := hev_n
        have hsum_range : ∀ k : ℕ, ∑ r ∈ Finset.range (2 * k),
            (if Even r then s₀ else -s₀) = 0 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            have hr : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
            rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
            have he : Even (2 * k) := ⟨k, by ring⟩
            have ho : ¬ Even (2 * k + 1) := fun ⟨a, ha⟩ ↦ by omega
            simp [he, ho]
        have hbij := Fin.sum_univ_eq_sum_range (fun r ↦ if Even r then s₀ else -s₀) n
        rw [hbij, hm, ← two_mul]
        exact hsum_range m
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨j, b⟩; rw [hform j b]; split_ifs
        · exact hnz0
        · exact neg_ne_zero.mpr hnz0
      · intro i
        rw [hform i 0, hform (i + 1) 0, hform (i + 1) 1, hform i 1]
        have hadd_par : Even (i + 1).val ↔ ¬ Even i.val := by
          have hi := i.isLt; obtain ⟨m, hm⟩ := hev_n
          by_cases hlt : i.val + 1 < n
          · rw [Fin.val_add, hval1, Nat.mod_eq_of_lt hlt]
            exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by omega, fun hne ↦ by
              rw [Nat.not_even_iff_odd] at hne; obtain ⟨a, ha⟩ := hne; exact ⟨a + 1, by omega⟩⟩
          · have heq : i.val + 1 = n := by omega
            rw [Fin.val_add, hval1, heq, Nat.mod_self]
            exact ⟨fun _ ⟨a, ha⟩ ↦ by omega, fun _ ↦ Even.zero⟩
        by_cases hi : Even i.val
        · have hni : ¬ Even (i + 1).val := fun h ↦ (hadd_par.mp h) hi
          simp only [hi, hni, ↓reduceIte]; abel
        · have hpi : Even (i + 1).val := hadd_par.mpr hi
          simp only [hi, hpi, ↓reduceIte]; abel
      · have h0 : ∀ i : Fin n, σ (i, 0) = if Even i.val then s₀ else -s₀ := fun i ↦ hform i 0
        simp_rw [h0]; exact hsum_alt
      · have h1 : ∀ i : Fin n, σ (i, 1) = if Even i.val then s₀ else -s₀ := fun i ↦ hform i 1
        simp_rw [h1]; exact hsum_alt

/-- For even `n > 2`, the number of proper everywhere-nonzero `ZMod 3` spin assignments on `CL_n`
equals `nonzeroSpinSeqCount n 0 + 2` (so `3` times this count equals `2 ^ n + 8`). -/
theorem card_circularLadderProperSpin_of_even {n : ℕ} [NeZero n] (hn : 2 < n) (hev : Even n) :
    Fintype.card {σ : Fin n × Fin 2 → ZMod 3 // IsCircularLadderProperSpin σ} =
      nonzeroSpinSeqCount n 0 + 2 := by
  classical
  let S₁ : Finset (Fin n × Fin 2 → ZMod 3) := Finset.univ.filter fun σ ↦
    (∀ i, σ (i, 0) ≠ 0) ∧ (∀ i, σ (i, 1) = -σ (i, 0)) ∧ ∑ i, σ (i, 0) = 0
  let S₂ : Finset (Fin n × Fin 2 → ZMod 3) := Finset.univ.filter fun σ ↦
    σ (0, 0) ≠ 0 ∧ ∀ (j : Fin n) (b : Fin 2),
      σ (j, b) = if Even j.val then σ (0, 0) else -σ (0, 0)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h01_eq : σ (0, 1) = σ (0, 0) := by simpa [Even.zero] using h2.2 0 1
    exact zmod3_two_mul_ne_zero h2.1 (eq_neg_iff_add_eq_zero.mp (h01_eq.symm.trans (h1.2.1 0)))
  have hunion : (Finset.univ.filter IsCircularLadderProperSpin) = S₁ ∪ S₂ := by
    ext σ; simp [S₁, S₂, isCircularLadderProperSpin_iff_cases hn, hev]
  have hcard1 : #S₁ = nonzeroSpinSeqCount n 0 := by
    rw [← Fintype.card_coe, nonzeroSpinSeqCount_def]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦
          ⟨fun i ↦ σ (i, 0), (Finset.mem_filter.mp hσ).2.1, (Finset.mem_filter.mp hσ).2.2.2⟩
        invFun := fun ⟨x, hx0, hsum⟩ ↦ ⟨fun p ↦ if p.2 = 0 then x p.1 else -x p.1, by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx0, fun _ ↦ by simp, hsum⟩⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (funext fun ⟨i, b⟩ ↦ by
          have hopp := (Finset.mem_filter.mp hσ).2.2.1
          fin_cases b <;> simp [hopp i])
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hcard2 : #S₂ = 2 := by
    let mkAlt : ZMod 3 → (Fin n × Fin 2 → ZMod 3) := fun s p ↦ if Even p.1.val then s else -s
    have hmk_zero : ∀ s : ZMod 3, mkAlt s (0, 0) = s := fun s ↦ by simp [mkAlt, Even.zero]
    have hS₂_eq : S₂ = {mkAlt 1, mkAlt 2} := by
      ext σ
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hnz0, hform⟩ ↦ ?_, ?_⟩
      · rcases zmod3_eq_one_or_two hnz0 with h1 | h2
        · left; ext ⟨j, b⟩; rw [hform j b, h1]
        · right; ext ⟨j, b⟩; rw [hform j b, h2]
      · rintro (rfl | rfl)
        · exact ⟨by rw [hmk_zero]; decide, fun _ _ ↦ by rw [hmk_zero]⟩
        · exact ⟨by rw [hmk_zero]; decide, fun _ _ ↦ by rw [hmk_zero]⟩
    rw [hS₂_eq, card_pair]
    intro h12
    have h00 : (1 : ZMod 3) = 2 := by
      have := congrFun h12 (0, 0)
      rwa [hmk_zero, hmk_zero] at this
    exact absurd h00 (by decide)
  rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

/-- Three times the number of proper everywhere-nonzero `ZMod 3` spin assignments on `CL_n` equals
`2 ^ n + 8` when `n > 2` is even. -/
theorem three_mul_card_circularLadderProperSpin_of_even {n : ℕ} [NeZero n] (hn : 2 < n)
    (hev : Even n) :
    3 * Fintype.card {σ : Fin n × Fin 2 → ZMod 3 // IsCircularLadderProperSpin σ} =
      2 ^ n + 8 := by
  rw [card_circularLadderProperSpin_of_even hn hev, Nat.mul_add,
    three_mul_nonzeroSpinSeqCount_zero_of_even hev]

/-- For odd `n > 2`, the number of proper everywhere-nonzero `ZMod 3` spin assignments on `CL_n`
equals `nonzeroSpinSeqCount n 0` (so `3` times this count equals `2 ^ n - 2`). -/
theorem card_circularLadderProperSpin_of_odd {n : ℕ} [NeZero n] (hn : 2 < n) (hodd : Odd n) :
    Fintype.card {σ : Fin n × Fin 2 → ZMod 3 // IsCircularLadderProperSpin σ} =
      nonzeroSpinSeqCount n 0 := by
  have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hodd_iff : ∀ σ : Fin n × Fin 2 → ZMod 3, IsCircularLadderProperSpin σ ↔
      (∀ i, σ (i, 0) ≠ 0) ∧ (∀ i, σ (i, 1) = -σ (i, 0)) ∧ ∑ i, σ (i, 0) = 0 := fun σ ↦ by
    rw [isCircularLadderProperSpin_iff_cases hn σ]
    simp [hnev]
  rw [nonzeroSpinSeqCount_def]
  refine Fintype.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦
        ⟨fun i ↦ σ (i, 0), ((hodd_iff σ).mp hσ).1, ((hodd_iff σ).mp hσ).2.2⟩
      invFun := fun ⟨x, hx0, hsum⟩ ↦
        ⟨fun p ↦ if p.2 = 0 then x p.1 else -x p.1,
          (hodd_iff _).mpr ⟨hx0, fun _ ↦ by simp, hsum⟩⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (funext fun ⟨i, b⟩ ↦ by
        have hopp := ((hodd_iff σ).mp hσ).2.1
        fin_cases b <;> simp [hopp i])
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- Three times the number of proper everywhere-nonzero `ZMod 3` spin assignments on `CL_n` equals
`2 ^ n - 2` when `n > 2` is odd. -/
theorem three_mul_card_circularLadderProperSpin_of_odd {n : ℕ} [NeZero n] (hn : 2 < n)
    (hodd : Odd n) :
    3 * Fintype.card {σ : Fin n × Fin 2 → ZMod 3 // IsCircularLadderProperSpin σ} =
      2 ^ n - 2 := by
  rw [card_circularLadderProperSpin_of_odd hn hodd,
    three_mul_nonzeroSpinSeqCount_zero_of_odd hodd]

/-- On `CL_3`, there are exactly `2` proper everywhere-nonzero `ZMod 3` spin assignments: constant
`1` on the inner triangle and `-1` on the outer triangle, or `-1` on the inner triangle and `1` on
the outer triangle. -/
theorem isCircularLadderProperSpin_three_iff (σ : Fin 3 × Fin 2 → ZMod 3) :
    IsCircularLadderProperSpin σ ↔
      (∀ i : Fin 3, σ (i, 0) = 1 ∧ σ (i, 1) = -1) ∨
        (∀ i : Fin 3, σ (i, 0) = -1 ∧ σ (i, 1) = 1) := by
  rw [isCircularLadderProperSpin_iff_cases (by decide : 2 < 3)]
  have hnev : ¬ Even 3 := by decide
  simp only [hnev, false_and, or_false]
  constructor
  · rintro ⟨hnz, hopp, hsum⟩
    rw [Fin.sum_univ_three] at hsum
    rcases zmod3_triple_sum_zero (hnz 0) (hnz 1) (hnz 2) hsum with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · left; intro i; fin_cases i <;> simp [hopp, ha, hb, hc]
    · right; intro i; fin_cases i <;> simp [hopp, ha, hb, hc]
  · rintro (h | h)
    · refine ⟨fun i ↦ by rw [(h i).1]; decide, fun i ↦ by rw [(h i).1, (h i).2], ?_⟩
      rw [Fin.sum_univ_three, (h 0).1, (h 1).1, (h 2).1]; decide
    · refine ⟨fun i ↦ by rw [(h i).1]; decide, fun i ↦ by rw [(h i).1, (h i).2]; simp, ?_⟩
      rw [Fin.sum_univ_three, (h 0).1, (h 1).1, (h 2).1]; decide

end Papers.arxiv_2411_15992
