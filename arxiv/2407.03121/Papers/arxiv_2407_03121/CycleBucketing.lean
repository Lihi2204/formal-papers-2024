module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density

import Papers.arxiv_2407_03121.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unoriented Cycles Through a Vertex and Geometric Degree Bucketing

This module formalizes the cycle-counting and geometric degree-bucketing machinery of Section 3
(Lemma 1, lines 263–302) of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers
functions for arbitrary pairs of graphs* (`arXiv:2407.03121v1`):

1. **Unoriented $k$-cycles through a fixed vertex (`cyclesThrough`)**: finite set of unoriented
   $k$-cycle edge sets in a finite simple graph $G$ passing through $v_0$, together with its
   canonical bijection onto $k$-cycle subgraphs of $G$ containing $v_0$
   (`cyclesThroughSubgraphEquiv`, `card_cyclesThrough_eq_natCard_subgraph`).
2. **Dense vertex pairs from many $k$-cycles through $v_0$**:
   `exists_dense_edgeFinset_of_cyclesThrough_ge` (the literal unordered-edge bound of Lemma 1)
   and `exists_dense_interedges_of_cyclesThrough_ge` (the ordered-pair `G.interedges X Y`
   bound used in `CycleCliques.lean`), proving that if $v_0$ lies in at least $\delta d^{k - 1}$
   unoriented $k$-cycles of a graph of maximum degree at most $d \ge 2$, iterated geometric degree
   bucketing yields vertex subsets $X, Y$ (not necessarily disjoint) of size at least
   $\delta d / (\log_2 d)^{k - 3}$ with $e(X, Y) \ge \delta |X| |Y| / (2 \log_2 d)^k$.

## Main declarations

- `cyclesThrough`, `cyclesThrough_def`, `cyclesThrough_of_lt_three`, `mem_cyclesThrough_iff`,
  `cyclesThrough_eq_empty_of_forall_degree_le_one`, `cyclesThroughSubgraphEquiv`,
  `card_cyclesThrough_eq_natCard_subgraph`
- `nbIn`, `nbIn_def`, `mem_nbIn`, `card_interedges_eq_sum_left`, `card_interedges_eq_sum_right`,
  `card_interedges_le_mul_left`, `card_interedges_le_mul_right`,
  `card_interedges_le_two_mul_card_edgeFinset_filter`
- `exists_dense_edgeFinset_of_cyclesThrough_ge`, `exists_dense_interedges_of_cyclesThrough_ge`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 3):
  - Lemma 1 (lines 260–302):
    `exists_dense_edgeFinset_of_cyclesThrough_ge` (literal unordered edges $e(X, Y)$) and
    `exists_dense_interedges_of_cyclesThrough_ge` (ordered pairs `G.interedges X Y`).

## Formalization Notes

- Lemma 1 (`arXiv:2407.03121v1`, lines 260–267): explicitly requires `2 ≤ d` (so that
  `Real.logb 2 d ≥ 1` and $(\log_2 d)^{k-3}$ is positive; by
  `cyclesThrough_eq_empty_of_forall_degree_le_one`, graphs of maximum degree `d ≤ 1` contain no
  $k$-cycles for `k ≥ 3`, while `d = 0` would make $\log_2 d$ ill-defined) and `3 ≤ k` (the
  minimum length of a simple cycle, matching the natural-number subtraction `k - 3`). Moreover,
  the constructed sets `X, Y` are not guaranteed to be disjoint; both the literal unordered-edge
  bound (`exists_dense_edgeFinset_of_cyclesThrough_ge`) and the ordered-pair `G.interedges X Y`
  bound (`exists_dense_interedges_of_cyclesThrough_ge`) hold because the geometric bucketing
  proof yields `(2 * log₂ d) ^ (k - 3)` in the denominator for ordered pairs, leaving a factor
  of `(2 * log₂ d) ^ 3 / 2 ≥ 4` to spare when passing to unordered edges.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset SimpleGraph

/-! ### 1. Unoriented $k$-Cycles Through a Fixed Vertex -/

section CyclesThrough

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of unoriented $k$-cycles (represented by their edge sets in `Finset (Sym2 V)`)
in a finite simple graph `G` that pass through `v₀` (`∅` when `k < 3`). -/
noncomputable def cyclesThrough (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v₀ : V) :
    Finset (Finset (Sym2 V)) :=
  if 3 ≤ k then
    Finset.image (fun f : Fin k ↪ V ↦ (cycleGraph k).edgeFinset.image (Sym2.map f))
      ((univ : Finset (Fin k ↪ V)).filter fun f ↦
        v₀ ∈ (univ : Finset (Fin k)).image f ∧
          ∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (f u) (f w))
  else ∅

/-- Definitional unfolding of `cyclesThrough`. -/
lemma cyclesThrough_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v₀ : V) :
    cyclesThrough G k v₀ =
      if 3 ≤ k then
        Finset.image (fun f : Fin k ↪ V ↦ (cycleGraph k).edgeFinset.image (Sym2.map f))
          ((univ : Finset (Fin k ↪ V)).filter fun f ↦
            v₀ ∈ (univ : Finset (Fin k)).image f ∧
              ∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (f u) (f w))
      else ∅ := by rfl

/-- When `k < 3`, `cyclesThrough G k v₀` is empty. -/
@[simp]
lemma cyclesThrough_of_lt_three (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k < 3)
    (v₀ : V) : cyclesThrough G k v₀ = ∅ := by
  rw [cyclesThrough_def, ite_eq_right]
  intro h; omega

/-- Characterization of membership in `cyclesThrough G k v₀` for `3 ≤ k`. -/
lemma mem_cyclesThrough_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    {v₀ : V} {E : Finset (Sym2 V)} :
    E ∈ cyclesThrough G k v₀ ↔
      ∃ f : Fin k ↪ V,
        v₀ ∈ (univ : Finset (Fin k)).image f ∧
        (∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (f u) (f w)) ∧
        (cycleGraph k).edgeFinset.image (Sym2.map f) = E := by
  rw [cyclesThrough_def, ite_eq_left]
  · rw [mem_image]
    simp only [mem_filter, mem_univ, true_and, and_assoc]
  · exact hk

/-- Every vertex of a $k$-cycle ($k \ge 3$) has degree at least $2$, so a graph of maximum degree
at most $1$ contains no $k$-cycles through any vertex. -/
theorem cyclesThrough_eq_empty_of_forall_degree_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 1) (k : ℕ) (v₀ : V) :
    cyclesThrough G k v₀ = ∅ := by
  by_cases hk : 3 ≤ k
  · rw [eq_empty_iff_forall_notMem]
    intro E hE
    obtain ⟨f, -, hadj, -⟩ := (mem_cyclesThrough_iff hk).mp hE
    have : NeZero k := ⟨by omega⟩
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    have ha₁ : (cycleGraph k).Adj i₀ i₁ := by
      have h01 : i₀ + 1 = i₁ := by
        ext; simp [i₀, i₁, Nat.mod_eq_of_lt (by omega : 1 < k)]
      rw [← h01]; exact TauCeti.cycleGraph_adj_add_one hk i₀
    have ha₂ : (cycleGraph k).Adj i₂ i₀ := by
      have h20 : i₂ + 1 = i₀ := by
        ext; simp [i₂, i₀, Fin.val_add, show k - 1 + 1 = k by omega]
      rw [← h20]; exact TauCeti.cycleGraph_adj_add_one hk i₂
    have hn₁ : f i₁ ∈ G.neighborFinset (f i₀) := (mem_neighborFinset G _ _).mpr (hadj _ _ ha₁)
    have hn₂ : f i₂ ∈ G.neighborFinset (f i₀) :=
      (mem_neighborFinset G _ _).mpr (hadj _ _ ha₂).symm
    have hne : f i₁ ≠ f i₂ := f.injective.ne (by
      intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega)
    have hcard : 2 ≤ #(G.neighborFinset (f i₀)) := by
      simpa [card_pair hne] using
        card_le_card (insert_subset_iff.mpr ⟨hn₁, singleton_subset_iff.mpr hn₂⟩)
    rw [card_neighborFinset_eq_degree] at hcard
    have := hdeg (f i₀)
    omega
  · exact cyclesThrough_of_lt_three G (by omega) v₀

omit [Fintype V] in
private lemma mem_edgeFinset_image_sym2_map_iff {G : SimpleGraph V}
    {k : ℕ} {f : Fin k ↪ V}
    (hadj : ∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (f u) (f w)) {a b : V} :
    s(a, b) ∈ (cycleGraph k).edgeFinset.image (Sym2.map f) ↔
      ((Copy.mk ⟨f, fun {u w} h ↦ hadj u w h⟩ f.injective : Copy (cycleGraph k) G).toSubgraph).Adj
        a b := by
  simp only [mem_image, mem_edgeFinset, Copy.toSubgraph, Subgraph.map_adj]
  constructor
  · rintro ⟨e, he, hEq⟩
    induction e using Sym2.ind with
    | _ u w =>
      change s(f u, f w) = s(a, b) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, w, he, rfl, rfl⟩
      · exact ⟨w, u, he.symm, rfl, rfl⟩
  · rintro ⟨u, w, huw, rfl, rfl⟩
    exact ⟨s(u, w), huw, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma verts_eq_of_isCycleSubgraph {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {G' : G.Subgraph} (hiso : Nonempty (cycleGraph k ≃g G'.coe)) (v : V) :
    v ∈ G'.verts ↔ ∃ w : V, G'.Adj v w := by
  refine ⟨fun hv ↦ ?_, fun ⟨_, hvw⟩ ↦ G'.edge_vert hvw⟩
  obtain ⟨φ⟩ := hiso
  have : NeZero k := ⟨by omega⟩
  let u : Fin k := φ.symm ⟨v, hv⟩
  have hu : φ u = ⟨v, hv⟩ := φ.apply_symm_apply ⟨v, hv⟩
  have hadj : (cycleGraph k).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hk u
  have hadj' : G'.coe.Adj (φ u) (φ (u + 1)) := φ.map_rel_iff.mpr hadj
  rw [hu] at hadj'
  exact ⟨(φ (u + 1)).1, hadj'⟩

/-- Canonical equivalence between `cyclesThrough G k v₀` (`3 ≤ k`) and subgraphs of `G` isomorphic
to `cycleGraph k` that contain `v₀`. -/
noncomputable def cyclesThroughSubgraphEquiv (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (v₀ : V) :
    {E // E ∈ cyclesThrough G k v₀} ≃
      {G' : G.Subgraph // Nonempty (cycleGraph k ≃g G'.coe) ∧ v₀ ∈ G'.verts} := by
  classical
  let toEdgeSet : {G' : G.Subgraph // Nonempty (cycleGraph k ≃g G'.coe) ∧ v₀ ∈ G'.verts} →
      {E // E ∈ cyclesThrough G k v₀} := fun ⟨G', hiso, hv₀⟩ ↦
    ⟨G.edgeFinset.filter fun e ↦ e ∈ G'.edgeSet, by
      have hmem : G' ∈ Set.range (Copy.toSubgraph (H := cycleGraph k) (G := G)) := by
        rw [Copy.range_toSubgraph]; exact hiso
      rcases hmem with ⟨c, rfl⟩
      rw [mem_cyclesThrough_iff hk]
      refine ⟨c.toEmbedding, ?_, fun u w h ↦ c.toHom.map_adj h, ?_⟩
      · simp only [Copy.toSubgraph, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
          Set.mem_range] at hv₀
        rcases hv₀ with ⟨u, rfl⟩
        exact mem_image_of_mem _ (mem_univ u)
      · ext e
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset_image_sym2_map_iff (fun u w h ↦ c.toHom.map_adj h)]
          simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Subgraph.mem_edgeSet]
          exact ⟨fun h ↦ ⟨c.toSubgraph.adj_sub h, h⟩, fun h ↦ h.2⟩⟩
  have hbij : Function.Bijective toEdgeSet := by
    refine ⟨?_, ?_⟩
    · rintro ⟨G₁, hiso₁, hv₁⟩ ⟨G₂, hiso₂, hv₂⟩ hEq
      have hEq' : G.edgeFinset.filter (· ∈ G₁.edgeSet) = G.edgeFinset.filter (· ∈ G₂.edgeSet) :=
        Subtype.mk.inj hEq
      have hadj_iff : ∀ a b : V, G₁.Adj a b ↔ G₂.Adj a b := by
        intro a b
        have h1 : G₁.Adj a b ↔ s(a, b) ∈ G.edgeFinset.filter (· ∈ G₁.edgeSet) := by
          simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Subgraph.mem_edgeSet]
          exact ⟨fun h ↦ ⟨G₁.adj_sub h, h⟩, fun h ↦ h.2⟩
        have h2 : G₂.Adj a b ↔ s(a, b) ∈ G.edgeFinset.filter (· ∈ G₂.edgeSet) := by
          simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Subgraph.mem_edgeSet]
          exact ⟨fun h ↦ ⟨G₂.adj_sub h, h⟩, fun h ↦ h.2⟩
        rw [h1, hEq', ← h2]
      apply Subtype.ext
      ext a b
      · rw [verts_eq_of_isCycleSubgraph hk hiso₁, verts_eq_of_isCycleSubgraph hk hiso₂]
        exact exists_congr fun w ↦ hadj_iff a w
      · exact hadj_iff a b
    · rintro ⟨E, hE⟩
      obtain ⟨f, hv₀, hadj, rfl⟩ := (mem_cyclesThrough_iff hk).mp hE
      let c : Copy (cycleGraph k) G := ⟨⟨f, fun {u w} h ↦ hadj u w h⟩, f.injective⟩
      have hv₀' : v₀ ∈ c.toSubgraph.verts := by
        rcases mem_image.mp hv₀ with ⟨u, -, rfl⟩
        exact ⟨u, Set.mem_univ u, rfl⟩
      refine ⟨⟨c.toSubgraph, ⟨c.isoToSubgraph⟩, hv₀'⟩, Subtype.ext ?_⟩
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset_image_sym2_map_iff (G := G) (k := k) (f := f) hadj (a := a) (b := b)]
        simp only [toEdgeSet, mem_filter, mem_edgeFinset, mem_edgeSet, Subgraph.mem_edgeSet]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨c.toSubgraph.adj_sub h, h⟩⟩
  exact (Equiv.ofBijective toEdgeSet hbij).symm

/-- For `3 ≤ k`, `#(cyclesThrough G k v₀)` equals the number of subgraphs of `G` isomorphic to
`cycleGraph k` that contain `v₀`. -/
theorem card_cyclesThrough_eq_natCard_subgraph (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (v₀ : V) :
    #(cyclesThrough G k v₀) =
      Nat.card {G' : G.Subgraph // Nonempty (cycleGraph k ≃g G'.coe) ∧ v₀ ∈ G'.verts} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (cyclesThroughSubgraphEquiv G hk v₀)

end CyclesThrough

/-! ### 2. Dense Vertex Pairs from Many $k$-Cycles Through $v_0$ -/

section CycleBucketing

private lemma rpow_two_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ u ≤ 1 + u := by
  have hw := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - u) hu0
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) (by ring : (1 - u) + u = 1)
  have h1 : (1 : ℝ) ^ (1 - u) * (2 : ℝ) ^ u = (2 : ℝ) ^ u := by simp
  have h2 : (1 - u) * (1 : ℝ) + u * (2 : ℝ) = 1 + u := by ring
  linarith

private lemma exists_mem_range_pow_bucket {α : ℝ} :
    ∀ {B : ℕ}, 1 ≤ B → ∀ {x : ℝ}, 1 ≤ x → x ≤ α ^ B →
      ∃ j ∈ range B, α ^ j ≤ x ∧ x ≤ α ^ (j + 1) := by
  intro B _
  induction B with
  | zero => omega
  | succ b ih =>
    intro x hx1 hxb
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · refine ⟨0, mem_range.mpr (by omega), by simpa using hx1, by simpa using hxb⟩
    · by_cases hle : x ≤ α ^ b
      · obtain ⟨j, hj, hj1, hj2⟩ := ih hbpos hx1 hle
        exact ⟨j, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)), hj1, hj2⟩
      · push Not at hle
        exact ⟨b, mem_range.mpr (Nat.lt_succ_self b), hle.le, hxb⟩

private lemma exists_rooted_cycle_embedding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {v₀ : V}
    {E : Finset (Sym2 V)} (hE : E ∈ cyclesThrough G k v₀) :
    ∃ σ : Fin k ↪ V,
      σ ⟨0, by omega⟩ = v₀ ∧
      (∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (σ u) (σ w)) ∧
      (cycleGraph k).edgeFinset.image (Sym2.map σ) = E := by
  obtain ⟨f, hv₀, hadj, rfl⟩ := (mem_cyclesThrough_iff hk).mp hE
  rcases mem_image.mp hv₀ with ⟨r, -, rfl⟩
  have : NeZero k := ⟨by omega⟩
  let rot : Fin k ≃ Fin k := Equiv.addRight r
  let σ : Fin k ↪ V := rot.toEmbedding.trans f
  have hrot_adj : ∀ u w : Fin k, (cycleGraph k).Adj (rot u) (rot w) ↔ (cycleGraph k).Adj u w := by
    intro u w
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [rot, Equiv.coe_addRight, cycleGraph_adj]
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  refine ⟨σ, ?_, fun u w huw ↦ hadj _ _ ((hrot_adj u w).mpr huw), ?_⟩
  · change f (⟨0, by omega⟩ + r) = f r
    have h0 : (⟨0, by omega⟩ : Fin k) = 0 := rfl
    rw [h0, zero_add]
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ u w =>
          exact ⟨s(rot u, rot w), (hrot_adj u w).mpr he', hEq⟩
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ u w =>
          refine ⟨s(rot.symm u, rot.symm w), ?_, ?_⟩
          · have huw : (cycleGraph k).Adj (rot (rot.symm u)) (rot (rot.symm w)) := by
              simpa using he'
            exact (hrot_adj _ _).mp huw
          · simpa [σ] using hEq

/-- The finite subset of vertices in `X` adjacent to `v` in `G`. -/
def nbIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    Finset V := X.filter (G.Adj v)

/-- Definitional unfolding of `nbIn`. -/
lemma nbIn_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    nbIn G X v = X.filter (G.Adj v) := by rfl

/-- Characterization of membership in `nbIn G X v`. -/
@[simp]
lemma mem_nbIn {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v w : V} :
    w ∈ nbIn G X v ↔ w ∈ X ∧ G.Adj v w := mem_filter

/-- Counting `G.interedges X Y` by left degrees into `Y`. -/
theorem card_interedges_eq_sum_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : #(G.interedges X Y) = ∑ v ∈ X, #(nbIn G Y v) := by
  rw [G.interedges_def, card_filter, sum_product]
  exact sum_congr rfl fun _ _ ↦ by rw [nbIn, card_filter]

/-- Counting `G.interedges X Y` by right degrees into `X`. -/
theorem card_interedges_eq_sum_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : #(G.interedges X Y) = ∑ v ∈ Y, #(nbIn G X v) := by
  have : Std.Symm G.Adj := ⟨fun _ _ h ↦ G.adj_symm h⟩
  have hcomm : #(G.interedges X Y) = #(G.interedges Y X) :=
    Rel.card_interedges_comm (r := G.Adj) X Y
  rw [hcomm, card_interedges_eq_sum_left]

/-- Upper bound `#(G.interedges X Y) ≤ d * #X` when every vertex has degree at most `d`. -/
theorem card_interedges_le_mul_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} [Fintype V] (hdeg : ∀ v : V, G.degree v ≤ d) (X Y : Finset V) :
    #(G.interedges X Y) ≤ d * #X := by
  rw [card_interedges_eq_sum_left]
  calc ∑ v ∈ X, #(nbIn G Y v)
      ≤ ∑ v ∈ X, G.degree v := sum_le_sum fun v _ ↦ by
        rw [← G.card_neighborFinset_eq_degree]
        exact card_le_card fun w hw ↦ (mem_neighborFinset G v w).mpr (mem_filter.mp hw).2
    _ ≤ ∑ _v ∈ X, d := sum_le_sum fun v _ ↦ hdeg v
    _ = d * #X := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Upper bound `#(G.interedges X Y) ≤ d * #Y` when every vertex has degree at most `d`. -/
theorem card_interedges_le_mul_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} [Fintype V] (hdeg : ∀ v : V, G.degree v ≤ d) (X Y : Finset V) :
    #(G.interedges X Y) ≤ d * #Y := by
  have : Std.Symm G.Adj := ⟨fun _ _ h ↦ G.adj_symm h⟩
  have hcomm : #(G.interedges X Y) = #(G.interedges Y X) :=
    Rel.card_interedges_comm (r := G.Adj) X Y
  rw [hcomm]
  exact card_interedges_le_mul_left G hdeg Y X

/-- For any vertex subsets `X` and `Y` of a finite simple graph `G`, the number of ordered pairs
in `G.interedges X Y` is at most twice the number of unordered edges `{x, y} ∈ G.edgeFinset`
with `x ∈ X` and `y ∈ Y`. -/
theorem card_interedges_le_two_mul_card_edgeFinset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    #(G.interedges X Y) ≤
      2 * #(G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) := by
  let E := G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)
  have hmem : ∀ p ∈ G.interedges X Y, s(p.1, p.2) ∈ E := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hadj⟩ := G.mem_interedges_iff.mp hp
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, x, hx, y, hy, rfl⟩
  rw [card_eq_sum_card_fiberwise hmem]
  calc ∑ e ∈ E, #{p ∈ G.interedges X Y | s(p.1, p.2) = e}
      ≤ ∑ _e ∈ E, 2 := by
        refine sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hsub : {p ∈ G.interedges X Y | s(p.1, p.2) = s(a, b)} ⊆
              ({(a, b), (b, a)} : Finset (V × V)) := by
            rintro ⟨x, y⟩ hp
            have hEq : s(x, y) = s(a, b) := (mem_filter.mp hp).2
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    _ = 2 * #E := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma exists_dense_interedges_strong {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} {δ : ℝ} {v₀ : V}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d) (hk : 3 ≤ k) (_hδ : 0 < δ)
    (hcyc : δ * (d : ℝ) ^ (k - 1) ≤ (#(cyclesThrough G k v₀) : ℝ)) :
    ∃ X Y : Finset V,
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#X : ℝ) ∧
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#Y : ℝ) ∧
      δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ (k - 3) ≤
        (#(G.interedges X Y) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set L : ℝ := Real.logb 2 (d : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd_ge2
  have hL_pos : 0 < L := by linarith
  set B : ℕ := ⌊L⌋₊
  have hB_ge1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hL_ge1).ne'
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_le_L : (B : ℝ) ≤ L := Nat.floor_le hL_pos.le
  have hL_lt_B1 : L < (B : ℝ) + 1 := Nat.lt_floor_add_one L
  set α : ℝ := (d : ℝ) ^ ((1 : ℝ) / (B : ℝ))
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow (by linarith) (by positivity)
  have hα_pos : 0 < α := by linarith
  have hα_pow_B : α ^ B = (d : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hB_pos.ne',
      Real.rpow_one]
  have hαB_le_two_L : α * (B : ℝ) ≤ 2 * L := by
    set θ : ℝ := L - (B : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
    have hθ_leB : θ ≤ (B : ℝ) := hθ_lt1.le.trans (by exact_mod_cast hB_ge1)
    have hθB_le1 : θ / (B : ℝ) ≤ 1 := (div_le_one hB_pos).mpr hθ_leB
    have hd_eq : (d : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
    have hα_eq : α = 2 * (2 : ℝ) ^ (θ / (B : ℝ)) := by
      dsimp [α]
      rw [hd_eq, ← Real.rpow_mul (by norm_num)]
      have hexp : L * (1 / (B : ℝ)) = 1 + θ / (B : ℝ) := by
        dsimp [θ]; field_simp; ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one]
    have hle := rpow_two_le_one_add (div_nonneg hθ0 hB_pos.le) hθB_le1
    have hmul : α * (B : ℝ) ≤ 2 * (1 + θ / (B : ℝ)) * (B : ℝ) := by
      rw [hα_eq]; nlinarith
    have hid : 2 * (1 + θ / (B : ℝ)) * (B : ℝ) = 2 * L := by
      dsimp [θ]; field_simp; ring
    linarith
  -- Choose one rooted cycle embedding `σ` with `σ 0 = v₀` for each cycle in `cyclesThrough G k v₀`
  let C₀ := cyclesThrough G k v₀
  let pick (x : {E // E ∈ C₀}) : Fin k ↪ V :=
    (exists_rooted_cycle_embedding hk x.2).choose
  have hpick_spec (x : {E // E ∈ C₀}) :=
    (exists_rooted_cycle_embedding hk x.2).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro x₁ x₂ hEq
    apply Subtype.ext
    have h1 := (hpick_spec x₁).2.2
    have h2 := (hpick_spec x₂).2.2
    change (cycleGraph k).edgeFinset.image (Sym2.map (pick x₁)) = x₁.1 at h1
    change (cycleGraph k).edgeFinset.image (Sym2.map (pick x₂)) = x₂.1 at h2
    rw [← h1, ← h2, hEq]
  let 𝒮₀ : Finset (Fin k ↪ V) := C₀.attach.image pick
  have h𝒮₀_card : #𝒮₀ = #C₀ := (card_image_of_injective _ hpick_inj).trans card_attach
  have h𝒮₀_prop : ∀ σ ∈ 𝒮₀, σ ⟨0, by omega⟩ = v₀ ∧
      ∀ u w : Fin k, (cycleGraph k).Adj u w → G.Adj (σ u) (σ w) := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨x, -, rfl⟩
    exact ⟨(hpick_spec x).1, (hpick_spec x).2.1⟩
  have hstep_adj : ∀ {σ : Fin k ↪ V}, σ ∈ 𝒮₀ → ∀ {m : ℕ} (hm : m + 1 < k),
      G.Adj (σ ⟨m, by omega⟩) (σ ⟨m + 1, hm⟩) := by
    intro σ hσ m hm
    have : NeZero k := ⟨by omega⟩
    have hadd : (⟨m, by omega⟩ : Fin k) + 1 = ⟨m + 1, hm⟩ := by
      ext
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ k), Nat.mod_eq_of_lt hm]
    refine (h𝒮₀_prop σ hσ).2 _ _ ?_
    rw [← hadd]
    exact TauCeti.cycleGraph_adj_add_one hk _
  have hlast_adj : ∀ {σ : Fin k ↪ V}, σ ∈ 𝒮₀ → G.Adj (σ ⟨k - 1, by omega⟩) v₀ := by
    intro σ hσ
    have : NeZero k := ⟨by omega⟩
    have hadd : (⟨k - 1, by omega⟩ : Fin k) + 1 = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_add, show k - 1 + 1 = k by omega]
    rw [← (h𝒮₀_prop σ hσ).1, ← hadd]
    exact (h𝒮₀_prop σ hσ).2 _ _ (TauCeti.cycleGraph_adj_add_one hk _)
  let U₀ : Finset V := 𝒮₀.image fun σ ↦ σ ⟨1, by omega⟩
  have hU₀_card : #U₀ ≤ d := by
    have hsub : U₀ ⊆ G.neighborFinset v₀ := by
      intro w hw
      rcases mem_image.mp hw with ⟨σ, hσ, rfl⟩
      rw [mem_neighborFinset, ← (h𝒮₀_prop σ hσ).1]
      exact hstep_adj hσ (by omega)
    exact (card_le_card hsub).trans ((card_neighborFinset_eq_degree G v₀).trans_le (hdeg v₀))
  -- Prefix map of length `r + 2` (`0, 1, ..., r + 1`)
  let pref (r : ℕ) (hr : r + 2 ≤ k) (σ : Fin k ↪ V) : Fin (r + 2) → V :=
    fun i ↦ σ ⟨i.val, by omega⟩
  -- Inductive geometric bucketing over `r ≤ k - 3`
  have hind : ∀ r : ℕ, (hr : r ≤ k - 3) →
      ∃ (𝒮 : Finset (Fin k ↪ V)) (U : Finset V) (P : ℝ),
        𝒮 ⊆ 𝒮₀ ∧
        0 < P ∧
        P ≤ (d : ℝ) ^ r ∧
        (#𝒮₀ : ℝ) ≤ (B : ℝ) ^ r * (#𝒮 : ℝ) ∧
        (∀ σ ∈ 𝒮, σ ⟨r + 1, by omega⟩ ∈ U) ∧
        (∀ x ∈ U,
          (#((𝒮.filter fun σ ↦ σ ⟨r + 1, by omega⟩ = x).image
            (pref r (by omega))) : ℝ) ≤ P) ∧
        P * (#U : ℝ) ≤ (α * (d : ℝ)) ^ r * (#U₀ : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨𝒮₀, U₀, 1, Subset.rfl, one_pos, by simp, by simp,
        fun σ hσ ↦ mem_image_of_mem _ hσ, ?_, by simp⟩
      intro x _
      let p₀ : Fin 2 → V := fun i ↦ if i.val = 0 then v₀ else x
      let Sx := (𝒮₀.filter fun σ ↦ σ ⟨1, by omega⟩ = x).image (pref 0 (by omega))
      have hsub : Sx ⊆ ({p₀} : Finset (Fin 2 → V)) := by
        intro p hp
        rcases mem_image.mp hp with ⟨σ, hσ, rfl⟩
        rcases mem_filter.mp hσ with ⟨hσ0, hσ1⟩
        rw [mem_singleton]
        ext ⟨i, hi⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [pref, p₀, (h𝒮₀_prop σ hσ0).1]
        · simp [pref, p₀, hσ1]
      exact_mod_cast (card_le_card hsub).trans_eq (card_singleton p₀)
    | succ r ih =>
      intro hr1
      obtain ⟨𝒮, U, P, h𝒮_sub, hP_pos, hP_le, h𝒮_card, hU_mem, hpref_le, hPU_le⟩ :=
        ih (by omega)
      let W : Finset V := 𝒮.image fun σ ↦ σ ⟨r + 2, by omega⟩
      have hW_deg : ∀ z ∈ W, 1 ≤ #(nbIn G U z) ∧ #(nbIn G U z) ≤ d := by
        intro z hz
        rcases mem_image.mp hz with ⟨σ, hσ, rfl⟩
        refine ⟨?_, ?_⟩
        · have hadj : G.Adj (σ ⟨r + 2, by omega⟩) (σ ⟨r + 1, by omega⟩) :=
            (hstep_adj (h𝒮_sub hσ) (by omega)).symm
          have hmem : σ ⟨r + 1, by omega⟩ ∈ nbIn G U (σ ⟨r + 2, by omega⟩) :=
            mem_filter.mpr ⟨hU_mem σ hσ, hadj⟩
          exact card_pos.mpr ⟨_, hmem⟩
        · have hsubN : nbIn G U (σ ⟨r + 2, by omega⟩) ⊆ G.neighborFinset (σ ⟨r + 2, by omega⟩) :=
            fun w hw ↦ (mem_neighborFinset G _ _).mpr (mem_filter.mp hw).2
          exact (card_le_card hsubN).trans ((card_neighborFinset_eq_degree G _).trans_le (hdeg _))
      let Uj (j : ℕ) : Finset V :=
        W.filter fun z ↦ α ^ j ≤ (#(nbIn G U z) : ℝ) ∧ (#(nbIn G U z) : ℝ) ≤ α ^ (j + 1)
      let 𝒮j (j : ℕ) : Finset (Fin k ↪ V) :=
        𝒮.filter fun σ ↦ σ ⟨r + 2, by omega⟩ ∈ Uj j
      have hcov : 𝒮 ⊆ (range B).biUnion 𝒮j := by
        intro σ hσ
        have hzW : σ ⟨r + 2, by omega⟩ ∈ W := mem_image_of_mem _ hσ
        obtain ⟨hd1, hd2⟩ := hW_deg _ hzW
        have hd1' : (1 : ℝ) ≤ (#(nbIn G U (σ ⟨r + 2, by omega⟩)) : ℝ) := by exact_mod_cast hd1
        have hd2' : (#(nbIn G U (σ ⟨r + 2, by omega⟩)) : ℝ) ≤ α ^ B := by
          rw [hα_pow_B]; exact_mod_cast hd2
        obtain ⟨j, hj, hj1, hj2⟩ := exists_mem_range_pow_bucket hB_ge1 hd1' hd2'
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hσ, mem_filter.mpr ⟨hzW, hj1, hj2⟩⟩⟩
      have hsum_card : (#𝒮 : ℝ) ≤ ∑ j ∈ range B, (#(𝒮j j) : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans (card_biUnion_le)
      obtain ⟨j, hj, hj_max⟩ : ∃ j ∈ range B, (#𝒮 : ℝ) ≤ (B : ℝ) * (#(𝒮j j) : ℝ) := by
        by_contra! hlt
        have hstrict : ∑ j ∈ range B, (#(𝒮j j) : ℝ) < ∑ _j ∈ range B, (#𝒮 : ℝ) / (B : ℝ) := by
          refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj ↦ ?_
          rw [lt_div_iff₀ hB_pos, mul_comm]
          exact hlt j hj
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hB_pos.ne'] at hstrict
        linarith
      let a : ℝ := α ^ (j + 1)
      have ha_pos : 0 < a := pow_pos hα_pos _
      have ha_le_d : a ≤ (d : ℝ) := by
        rw [← hα_pow_B]
        exact pow_le_pow_right₀ hα_ge1 (by have := mem_range.mp hj; omega)
      refine ⟨𝒮j j, Uj j, P * a, (filter_subset _ _).trans h𝒮_sub, mul_pos hP_pos ha_pos, ?_, ?_,
        fun σ hσ ↦ (mem_filter.mp hσ).2, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul hP_le ha_le_d ha_pos.le (by positivity)
      · calc (#𝒮₀ : ℝ) ≤ (B : ℝ) ^ r * (#𝒮 : ℝ) := h𝒮_card
          _ ≤ (B : ℝ) ^ r * ((B : ℝ) * (#(𝒮j j) : ℝ)) := by gcongr
          _ = (B : ℝ) ^ (r + 1) * (#(𝒮j j) : ℝ) := by rw [pow_succ]; ring
      · intro z hz
        have hz_deg : (#(nbIn G U z) : ℝ) ≤ a := (mem_filter.mp hz).2.2
        let Nz := nbIn G U z
        let PrefZ := ((𝒮j j).filter fun σ ↦ σ ⟨r + 2, by omega⟩ = z).image
          (pref (r + 1) (by omega))
        let PrefY (y : V) := (𝒮.filter fun σ ↦ σ ⟨r + 1, by omega⟩ = y).image
          (pref r (by omega))
        let extMap (y : V) (q : Fin (r + 2) → V) : Fin (r + 3) → V :=
          fun i ↦ if hi : i.val < r + 2 then q ⟨i.val, hi⟩ else z
        have hsub_pref : PrefZ ⊆ Nz.biUnion fun y ↦ (PrefY y).image (extMap y) := by
          intro p hp
          rcases mem_image.mp hp with ⟨σ, hσ, rfl⟩
          rcases mem_filter.mp hσ with ⟨hσj, hσz⟩
          have hσ0 : σ ∈ 𝒮 := (mem_filter.mp hσj).1
          let y := σ ⟨r + 1, by omega⟩
          have hyNz : y ∈ Nz := by
            dsimp [Nz, nbIn]
            rw [mem_filter, ← hσz]
            exact ⟨hU_mem σ hσ0, (hstep_adj (h𝒮_sub hσ0) (by omega)).symm⟩
          refine mem_biUnion.mpr ⟨y, hyNz, mem_image.mpr ⟨pref r (by omega) σ, ?_, ?_⟩⟩
          · exact mem_image_of_mem _ (mem_filter.mpr ⟨hσ0, rfl⟩)
          · ext ⟨i, hi⟩
            by_cases hlt : i < r + 2
            · simp [extMap, hlt, pref]
            · have hi_eq : i = r + 2 := by omega
              subst hi_eq
              simp [extMap, pref, hσz]
        have hcard_pref : (#PrefZ : ℝ) ≤ ∑ y ∈ Nz, (#(PrefY y) : ℝ) := by
          have h1 : #PrefZ ≤ ∑ y ∈ Nz, #((PrefY y).image (extMap y)) :=
            (card_le_card hsub_pref).trans card_biUnion_le
          have h2 : ∑ y ∈ Nz, #((PrefY y).image (extMap y)) ≤ ∑ y ∈ Nz, #(PrefY y) :=
            sum_le_sum fun y _ ↦ card_image_le
          exact_mod_cast h1.trans h2
        calc (#PrefZ : ℝ) ≤ ∑ y ∈ Nz, (#(PrefY y) : ℝ) := hcard_pref
          _ ≤ ∑ _y ∈ Nz, P := sum_le_sum fun y hy ↦ hpref_le y (mem_filter.mp hy).1
          _ = (#Nz : ℝ) * P := by rw [sum_const, nsmul_eq_mul]
          _ ≤ a * P := by gcongr
          _ = P * a := mul_comm a P
      · have hinter_lo : (a / α) * (#(Uj j) : ℝ) ≤ (#(G.interedges (Uj j) U) : ℝ) := by
          have haα : a / α = α ^ j := by
            dsimp [a]; rw [pow_succ, mul_div_cancel_right₀ _ hα_pos.ne']
          rw [haα, card_interedges_eq_sum_left, Nat.cast_sum]
          calc α ^ j * (#(Uj j) : ℝ)
              = ∑ _z ∈ Uj j, α ^ j := by rw [sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ z ∈ Uj j, (#(nbIn G U z) : ℝ) :=
                sum_le_sum fun z hz ↦ (mem_filter.mp hz).2.1
        have hinter_hi : (#(G.interedges (Uj j) U) : ℝ) ≤ (d : ℝ) * (#U : ℝ) := by
          exact_mod_cast card_interedges_le_mul_right G hdeg (Uj j) U
        have haU_le : a * (#(Uj j) : ℝ) ≤ (α * (d : ℝ)) * (#U : ℝ) := by
          have hle := hinter_lo.trans hinter_hi
          have hmul := mul_le_mul_of_nonneg_left hle hα_pos.le
          have hcancel : α * (a / α * (#(Uj j) : ℝ)) = a * (#(Uj j) : ℝ) := by
            field_simp
          linarith
        calc P * a * (#(Uj j) : ℝ) = P * (a * (#(Uj j) : ℝ)) := by ring
          _ ≤ P * ((α * (d : ℝ)) * (#U : ℝ)) := by gcongr
          _ = (α * (d : ℝ)) * (P * (#U : ℝ)) := by ring
          _ ≤ (α * (d : ℝ)) * ((α * (d : ℝ)) ^ r * (#U₀ : ℝ)) := by gcongr
          _ = (α * (d : ℝ)) ^ (r + 1) * (#U₀ : ℝ) := by rw [pow_succ]; ring
  -- Extract the final stage `r = k - 3`
  obtain ⟨𝒮_t, X, P_t, h𝒮_sub, hP_pos, hP_le, h𝒮_card, hX_mem, hpref_le, hPX_le⟩ :=
    hind (k - 3) le_rfl
  let Y : Finset V := 𝒮_t.image fun σ ↦ σ ⟨k - 1, by omega⟩
  have hY_card : #Y ≤ d := by
    have hsub : Y ⊆ G.neighborFinset v₀ := by
      intro y hy
      rcases mem_image.mp hy with ⟨σ, hσ, rfl⟩
      rw [mem_neighborFinset]
      exact (hlast_adj (h𝒮_sub hσ)).symm
    exact (card_le_card hsub).trans ((card_neighborFinset_eq_degree G v₀).trans_le (hdeg v₀))
  -- Double-count `𝒮_t` by its final edge `(σ (k - 2), σ (k - 1)) ∈ G.interedges X Y`
  have hk2 : k - 3 + 1 = k - 2 := by omega
  let endPair (σ : Fin k ↪ V) : V × V := (σ ⟨k - 2, by omega⟩, σ ⟨k - 1, by omega⟩)
  have hend_mem : ∀ σ ∈ 𝒮_t, endPair σ ∈ G.interedges X Y := by
    intro σ hσ
    rw [G.mem_interedges_iff]
    refine ⟨?_, mem_image_of_mem _ hσ, ?_⟩
    · have h := hX_mem σ hσ
      simpa only [Fin.mk_eq_mk, hk2] using h
    · have hlt : (k - 2) + 1 < k := by omega
      have hadj := hstep_adj (h𝒮_sub hσ) hlt
      simpa only [show (⟨(k - 2) + 1, hlt⟩ : Fin k) = ⟨k - 1, by omega⟩ by
        ext; dsimp; omega] using hadj
  have h𝒮_le_inter : (#𝒮_t : ℝ) ≤ (#(G.interedges X Y) : ℝ) * P_t := by
    have hfib_sum : #𝒮_t = ∑ e ∈ G.interedges X Y, #{σ ∈ 𝒮_t | endPair σ = e} :=
      card_eq_sum_card_fiberwise hend_mem
    have hfib_le : ∀ e ∈ G.interedges X Y, (#{σ ∈ 𝒮_t | endPair σ = e} : ℝ) ≤ P_t := by
      rintro ⟨x, y⟩ he
      have hxX : x ∈ X := (G.mem_interedges_iff.mp he).1
      let Fib := {σ ∈ 𝒮_t | endPair σ = (x, y)}
      let PrefX := (𝒮_t.filter fun σ ↦ σ ⟨k - 3 + 1, by omega⟩ = x).image
        (pref (k - 3) (by omega))
      have hinj_on : Set.InjOn (pref (k - 3) (by omega)) (Fib : Set (Fin k ↪ V)) := by
        intro σ₁ hσ₁ σ₂ hσ₂ hEq
        have hy₁ : σ₁ ⟨k - 1, by omega⟩ = y :=
          (Prod.mk.inj (mem_filter.mp hσ₁).2).2
        have hy₂ : σ₂ ⟨k - 1, by omega⟩ = y :=
          (Prod.mk.inj (mem_filter.mp hσ₂).2).2
        ext ⟨i, hi⟩
        by_cases hlt : i < k - 3 + 2
        · exact congrFun hEq ⟨i, hlt⟩
        · have hi_eq : i = k - 1 := by omega
          subst hi_eq
          rw [hy₁, hy₂]
      have hsub_img : Fib.image (pref (k - 3) (by omega)) ⊆ PrefX := by
        refine image_subset_image ?_
        intro σ hσ
        rcases mem_filter.mp hσ with ⟨hσt, hxy⟩
        have hx_eq : σ ⟨k - 2, by omega⟩ = x := (Prod.mk.inj hxy).1
        refine mem_filter.mpr ⟨hσt, ?_⟩
        simpa only [hk2] using hx_eq
      have hle_nat : #Fib ≤ #PrefX :=
        (card_image_of_injOn hinj_on).symm.trans_le (card_le_card hsub_img)
      exact (Nat.cast_le.mpr hle_nat).trans (hpref_le x hxX)
    rw [hfib_sum, Nat.cast_sum]
    calc ∑ e ∈ G.interedges X Y, (#{σ ∈ 𝒮_t | endPair σ = e} : ℝ)
        ≤ ∑ _e ∈ G.interedges X Y, P_t := sum_le_sum hfib_le
      _ = (#(G.interedges X Y) : ℝ) * P_t := by rw [sum_const, nsmul_eq_mul]
  -- Deduce `#(G.interedges X Y) ≥ δ * d ^ 2 / L ^ (k - 3)` and lower bounds on `#X`, `#Y`
  have h𝒮_t_ge : δ * (d : ℝ) ^ (k - 1) / L ^ (k - 3) ≤ (#𝒮_t : ℝ) := by
    have hBL : (B : ℝ) ^ (k - 3) ≤ L ^ (k - 3) :=
      pow_le_pow_left₀ (by positivity) hB_le_L (k - 3)
    rw [div_le_iff₀ (pow_pos hL_pos _)]
    calc δ * (d : ℝ) ^ (k - 1) ≤ (#C₀ : ℝ) := hcyc
      _ = (#𝒮₀ : ℝ) := by rw [h𝒮₀_card]
      _ ≤ (B : ℝ) ^ (k - 3) * (#𝒮_t : ℝ) := h𝒮_card
      _ ≤ L ^ (k - 3) * (#𝒮_t : ℝ) := by gcongr
      _ = (#𝒮_t : ℝ) * L ^ (k - 3) := mul_comm _ _
  have hinter_ge_d2 : δ * (d : ℝ) ^ 2 / L ^ (k - 3) ≤ (#(G.interedges X Y) : ℝ) := by
    have h1 : δ * (d : ℝ) ^ 2 / L ^ (k - 3) * (d : ℝ) ^ (k - 3) =
        δ * (d : ℝ) ^ (k - 1) / L ^ (k - 3) := by
      rw [div_mul_eq_mul_div, mul_assoc, ← pow_add, show 2 + (k - 3) = k - 1 by omega]
    have h2 : (#𝒮_t : ℝ) ≤ (#(G.interedges X Y) : ℝ) * (d : ℝ) ^ (k - 3) :=
      h𝒮_le_inter.trans (mul_le_mul_of_nonneg_left hP_le (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_right (h1.trans_le (h𝒮_t_ge.trans h2)) (pow_pos hd_pos _)
  have hX_ge : δ * (d : ℝ) / L ^ (k - 3) ≤ (#X : ℝ) := by
    have hle : (#(G.interedges X Y) : ℝ) ≤ (#X : ℝ) * (d : ℝ) := by
      rw [mul_comm]; exact_mod_cast card_interedges_le_mul_left G hdeg X Y
    have h1 : δ * (d : ℝ) / L ^ (k - 3) * (d : ℝ) = δ * (d : ℝ) ^ 2 / L ^ (k - 3) := by ring
    exact le_of_mul_le_mul_right (h1.trans_le (hinter_ge_d2.trans hle)) hd_pos
  have hY_ge : δ * (d : ℝ) / L ^ (k - 3) ≤ (#Y : ℝ) := by
    have hle : (#(G.interedges X Y) : ℝ) ≤ (#Y : ℝ) * (d : ℝ) := by
      rw [mul_comm]; exact_mod_cast card_interedges_le_mul_right G hdeg X Y
    have h1 : δ * (d : ℝ) / L ^ (k - 3) * (d : ℝ) = δ * (d : ℝ) ^ 2 / L ^ (k - 3) := by ring
    exact le_of_mul_le_mul_right (h1.trans_le (hinter_ge_d2.trans hle)) hd_pos
  -- Deduce `#(G.interedges X Y) ≥ δ * #X * #Y / (2 * L) ^ k`
  have hPXY_le : P_t * (#X : ℝ) * (#Y : ℝ) ≤ α ^ (k - 3) * (d : ℝ) ^ (k - 1) := by
    have hU₀_le : (#U₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hU₀_card
    have hY_le : (#Y : ℝ) ≤ (d : ℝ) := by exact_mod_cast hY_card
    have h1 : P_t * (#X : ℝ) * (#Y : ℝ) ≤ ((α * (d : ℝ)) ^ (k - 3) * (#U₀ : ℝ)) * (#Y : ℝ) :=
      mul_le_mul_of_nonneg_right hPX_le (Nat.cast_nonneg _)
    have h2 : ((α * (d : ℝ)) ^ (k - 3) * (#U₀ : ℝ)) * (#Y : ℝ) ≤
        ((α * (d : ℝ)) ^ (k - 3) * (d : ℝ)) * (d : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU₀_le (by positivity)) hY_le
        (Nat.cast_nonneg _) (by positivity)
    have h3 : ((α * (d : ℝ)) ^ (k - 3) * (d : ℝ)) * (d : ℝ) =
        α ^ (k - 3) * (d : ℝ) ^ (k - 1) := by
      rw [mul_pow]
      calc α ^ (k - 3) * (d : ℝ) ^ (k - 3) * (d : ℝ) * (d : ℝ)
          = α ^ (k - 3) * ((d : ℝ) ^ (k - 3) * (d : ℝ) ^ 2) := by ring
        _ = α ^ (k - 3) * (d : ℝ) ^ (k - 1) := by
            rw [← pow_add, show k - 3 + 2 = k - 1 by omega]
    exact (h1.trans h2).trans_eq h3
  have hinter_dense : δ * (#X : ℝ) * (#Y : ℝ) / (2 * L) ^ (k - 3) ≤ (#(G.interedges X Y) : ℝ) := by
    have h2L_pos : 0 < 2 * L := by linarith
    have hXY_nonneg : 0 ≤ (#X : ℝ) * (#Y : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hB_pow_nonneg : 0 ≤ (B : ℝ) ^ (k - 3) := pow_nonneg hB_pos.le _
    have hd_pow_nonneg : 0 ≤ (d : ℝ) ^ (k - 1) := pow_nonneg hd_pos.le _
    have hαB_pow_le : (α * (B : ℝ)) ^ (k - 3) ≤ (2 * L) ^ (k - 3) :=
      pow_le_pow_left₀ (mul_nonneg hα_pos.le hB_pos.le) hαB_le_two_L (k - 3)
    rw [div_le_iff₀ (pow_pos h2L_pos _)]
    have h1 : δ * (#X : ℝ) * (#Y : ℝ) * (d : ℝ) ^ (k - 1) ≤
        (#C₀ : ℝ) * ((#X : ℝ) * (#Y : ℝ)) := by
      have hcomm : δ * (#X : ℝ) * (#Y : ℝ) * (d : ℝ) ^ (k - 1) =
          (δ * (d : ℝ) ^ (k - 1)) * ((#X : ℝ) * (#Y : ℝ)) := by ring
      rw [hcomm]
      exact mul_le_mul_of_nonneg_right hcyc hXY_nonneg
    have h2 : (#C₀ : ℝ) * ((#X : ℝ) * (#Y : ℝ)) ≤
        (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) * (P_t * (#X : ℝ) * (#Y : ℝ)) := by
      have hC_le : (#C₀ : ℝ) ≤ (B : ℝ) ^ (k - 3) * ((#(G.interedges X Y) : ℝ) * P_t) := by
        rw [← h𝒮₀_card]
        exact h𝒮_card.trans (mul_le_mul_of_nonneg_left h𝒮_le_inter hB_pow_nonneg)
      calc (#C₀ : ℝ) * ((#X : ℝ) * (#Y : ℝ))
          ≤ ((B : ℝ) ^ (k - 3) * ((#(G.interedges X Y) : ℝ) * P_t)) * ((#X : ℝ) * (#Y : ℝ)) :=
              mul_le_mul_of_nonneg_right hC_le hXY_nonneg
        _ = (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) * (P_t * (#X : ℝ) * (#Y : ℝ)) := by
            ring
    have h3 : (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) * (P_t * (#X : ℝ) * (#Y : ℝ)) ≤
        (#(G.interedges X Y) : ℝ) * (2 * L) ^ (k - 3) * (d : ℝ) ^ (k - 1) := by
      have h3a : (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) * (P_t * (#X : ℝ) * (#Y : ℝ)) ≤
          (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) * (α ^ (k - 3) * (d : ℝ) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hPXY_le
          (mul_nonneg hB_pow_nonneg (Nat.cast_nonneg _))
      have h3b : (B : ℝ) ^ (k - 3) * (#(G.interedges X Y) : ℝ) *
            (α ^ (k - 3) * (d : ℝ) ^ (k - 1)) =
          (#(G.interedges X Y) : ℝ) * ((α * (B : ℝ)) ^ (k - 3) * (d : ℝ) ^ (k - 1)) := by
        rw [mul_pow]; ring
      have h3c : (#(G.interedges X Y) : ℝ) * ((α * (B : ℝ)) ^ (k - 3) * (d : ℝ) ^ (k - 1)) ≤
          (#(G.interedges X Y) : ℝ) * ((2 * L) ^ (k - 3) * (d : ℝ) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hαB_pow_le hd_pow_nonneg) (Nat.cast_nonneg _)
      exact (h3a.trans_eq h3b).trans (h3c.trans_eq (by ring))
    exact le_of_mul_le_mul_right ((h1.trans h2).trans h3) (pow_pos hd_pos _)
  exact ⟨X, Y, hX_ge, hY_ge, hinter_dense⟩

/-- If a vertex `v₀` of a finite graph `G` of maximum degree at most `d ≥ 2` belongs to at least
`δ * d ^ (k - 1)` unoriented `k`-cycles (`3 ≤ k`, `0 < δ`), then there exist vertex subsets
`X, Y ⊆ V` of size at least `δ * d / (log₂ d) ^ (k - 3)` spanning at least
`δ * #X * #Y / (2 * log₂ d) ^ k` ordered pairs in `G.interedges X Y`. -/
theorem exists_dense_interedges_of_cyclesThrough_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} {δ : ℝ} {v₀ : V}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d) (hk : 3 ≤ k) (hδ : 0 < δ)
    (hcyc : δ * (d : ℝ) ^ (k - 1) ≤ (#(cyclesThrough G k v₀) : ℝ)) :
    ∃ X Y : Finset V,
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#X : ℝ) ∧
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#Y : ℝ) ∧
      δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤ (#(G.interedges X Y) : ℝ) := by
  obtain ⟨X, Y, hX, hY, hinter⟩ :=
    exists_dense_interedges_strong G hd hdeg hk hδ hcyc
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_ge1 : 1 ≤ Real.logb 2 (d : ℝ) := by
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd_ge2
  have h2L_ge1 : 1 ≤ 2 * Real.logb 2 (d : ℝ) := by linarith
  have hpow : (2 * Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (2 * Real.logb 2 (d : ℝ)) ^ k :=
    pow_le_pow_right₀ h2L_ge1 (by omega)
  have hinter' : δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤
      δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ (k - 3) :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) hpow
  exact ⟨X, Y, hX, hY, hinter'.trans hinter⟩

/-- **Lemma 1** (`arXiv:2407.03121v1`, lines 263–302, literal unordered-edge form): if a vertex
`v₀` of a finite graph `G` of maximum degree at most `d ≥ 2` belongs to at least
`δ * d ^ (k - 1)` unoriented `k`-cycles (`3 ≤ k`, `0 < δ`), then there exist vertex subsets
`X, Y ⊆ V` of size at least `δ * d / (log₂ d) ^ (k - 3)` such that the number of unordered
edges `{x, y} ∈ G.edgeFinset` with `x ∈ X` and `y ∈ Y` is at least
`δ * #X * #Y / (2 * log₂ d) ^ k`. -/
theorem exists_dense_edgeFinset_of_cyclesThrough_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} {δ : ℝ} {v₀ : V}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d) (hk : 3 ≤ k) (hδ : 0 < δ)
    (hcyc : δ * (d : ℝ) ^ (k - 1) ≤ (#(cyclesThrough G k v₀) : ℝ)) :
    ∃ X Y : Finset V,
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#X : ℝ) ∧
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#Y : ℝ) ∧
      δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤
        (#(G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) : ℝ) := by
  obtain ⟨X, Y, hX, hY, hinter⟩ :=
    exists_dense_interedges_strong G hd hdeg hk hδ hcyc
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_ge1 : 1 ≤ Real.logb 2 (d : ℝ) := by
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd_ge2
  have h2L_ge2 : 2 ≤ 2 * Real.logb 2 (d : ℝ) := by linarith
  have h2L_pos : 0 < 2 * Real.logb 2 (d : ℝ) := by linarith
  have hpow3 : (2 : ℝ) ≤ (2 * Real.logb 2 (d : ℝ)) ^ 3 := by
    have h8 : (2 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    exact h8.trans (pow_le_pow_left₀ (by norm_num) h2L_ge2 3)
  have hpow_le : 2 * (2 * Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (2 * Real.logb 2 (d : ℝ)) ^ k := by
    calc 2 * (2 * Real.logb 2 (d : ℝ)) ^ (k - 3)
        ≤ (2 * Real.logb 2 (d : ℝ)) ^ 3 * (2 * Real.logb 2 (d : ℝ)) ^ (k - 3) :=
          mul_le_mul_of_nonneg_right hpow3 (pow_nonneg h2L_pos.le _)
      _ = (2 * Real.logb 2 (d : ℝ)) ^ (3 + (k - 3)) := (pow_add _ _ _).symm
      _ = (2 * Real.logb 2 (d : ℝ)) ^ k := by rw [show 3 + (k - 3) = k by omega]
  have hcard : (#(G.interedges X Y) : ℝ) ≤
      2 * (#(G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) : ℝ) := by
    exact_mod_cast card_interedges_le_two_mul_card_edgeFinset_filter G X Y
  have hdiv : δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤
      (#(G.interedges X Y) : ℝ) / 2 := by
    have h1 : δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤
        δ * (#X : ℝ) * (#Y : ℝ) / (2 * (2 * Real.logb 2 (d : ℝ)) ^ (k - 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    have h2 : δ * (#X : ℝ) * (#Y : ℝ) / (2 * (2 * Real.logb 2 (d : ℝ)) ^ (k - 3)) =
        (δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ (k - 3)) / 2 := by ring
    linarith
  exact ⟨X, Y, hX, hY, hdiv.trans (by linarith)⟩

end CycleBucketing

end Papers.arxiv_2407_03121

end
