module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simón Piga, Nicolás Sanhueza-Matamala,
and Mathias Schacht, "The codegree Turán density of 3-uniform tight cycles",
arXiv:2408.02588v1, https://arxiv.org/abs/2408.02588v1 (DOI: 10.1016/j.jctb.2025.07.007).
Original paper copyright (c) 2024 Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2408_02588/README.md for full attribution details.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Homomorphic Tight `10`-Cycles Above Codegree Density `1 / 3`

This module formalizes the core extremal structural argument showing that every finite `3`-uniform
hypergraph on at least `9` vertices whose pair codegrees strictly exceed `|V| / 3` admits a
homomorphism from the `3`-uniform tight cycle $C_{10}$ (`tightCycle 3 10`).

Given a `3`-uniform hypergraph `H` on a finite vertex set `V`:
1. **Canonical $K_4^-$ and apex copies**: `k4Minus` is the `3`-uniform hypergraph on `Fin 4`
   obtained by deleting `{1, 2, 3}` from `complete 3 (Fin 4)`, with unique degree-`3` apex `0`, and
   `IsK4MinusAt H a x y z` characterizes embeddings `k4Minus.IsEmbed H ![a, x, y, z]`.
2. **Edge containment in $K_4^-$**: when `|V| < 3 * H.codegree {u, v}` for all distinct `u, v`
   (in particular when `(1 / 3 + ε) * |V| ≤ H.codegree S` for every `2`-set `S` and `0 < ε`),
   every hyperedge of `H` lies in an embedded copy of `k4Minus`.
3. **Apex digraph and base graph**: `apexDigraph H : Digraph V` records directed pairs `(u, v)` in
   a copy of $K_4^-$ with apex `v`, while `baseGraph H : SimpleGraph V` records unordered pairs
   `{u, v}` in a copy of $K_4^-$ whose apex is distinct from both `u` and `v`.
4. **Pair partition and orientation**: when `H` admits no homomorphism from `tightCycle 3 10`, no
   pair is both an apex pair and a base pair, `apexDigraph H` is oriented (no directed `2`-cycles),
   every distinct pair satisfies a strict three-way trichotomy, and
   `(apexDigraph H).outDegree v + (apexDigraph H).inDegree v + (baseGraph H).degree v = |V| - 1`.
5. **Degree bootstrapping and endgame**: positive `baseGraph` degree forces large `apexDigraph`
   outdegree, positive outdegree forces large `baseGraph` degree, and positive indegree forces large
   indegree; at most one vertex has zero outdegree, and two disjoint hyperedges on `|V| ≥ 9`
   produce a vertex with all three degrees positive, contradicting the degree partition.

## Main declarations

- `Papers.arxiv_2408_02588.k4Minus`, `Papers.arxiv_2408_02588.card_edges_k4Minus`,
  `Papers.arxiv_2408_02588.degree_k4Minus_zero`,
  `Papers.arxiv_2408_02588.degree_k4Minus_eq_three_iff`
- `Papers.arxiv_2408_02588.IsK4MinusAt`,
  `Papers.arxiv_2408_02588.isK4MinusAt_iff_isEmbed_k4Minus`
- `Papers.arxiv_2408_02588.exists_isK4MinusAt_of_mem_edges_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.exists_isK4MinusAt_of_mem_edges`,
  `Papers.arxiv_2408_02588.exists_k4Minus_containing_edge_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.exists_k4Minus_containing_edge`
- `Papers.arxiv_2408_02588.IsApexArc`, `Papers.arxiv_2408_02588.apexDigraph`,
  `Papers.arxiv_2408_02588.isLoopless_apexDigraph`,
  `Papers.arxiv_2408_02588.IsApexPair`, `Papers.arxiv_2408_02588.IsBasePair`,
  `Papers.arxiv_2408_02588.baseGraph`
- `Papers.arxiv_2408_02588.not_isApexPair_and_isBasePair`,
  `Papers.arxiv_2408_02588.isApexPair_or_isBasePair_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.isApexPair_or_isBasePair`,
  `Papers.arxiv_2408_02588.isApexPair_xor_isBasePair_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.isApexPair_xor_isBasePair`
- `Papers.arxiv_2408_02588.isOriented_apexDigraph`,
  `Papers.arxiv_2408_02588.not_apexDigraph_adj_and_symm`,
  `Papers.arxiv_2408_02588.apexDigraph_baseGraph_trichotomy_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.apexDigraph_baseGraph_trichotomy`,
  `Papers.arxiv_2408_02588.outDegree_add_inDegree_add_baseGraph_degree_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.outDegree_add_inDegree_add_baseGraph_degree`
- `Papers.arxiv_2408_02588.three_mul_outDegree_gt_of_baseGraph_degree_pos`,
  `Papers.arxiv_2408_02588.three_mul_baseGraph_degree_gt_of_outDegree_pos`,
  `Papers.arxiv_2408_02588.three_mul_inDegree_gt_of_inDegree_pos`,
  `Papers.arxiv_2408_02588.outDegree_ge_of_baseGraph_degree_pos`,
  `Papers.arxiv_2408_02588.baseGraph_degree_ge_of_outDegree_pos`,
  `Papers.arxiv_2408_02588.inDegree_ge_of_inDegree_pos`
- `Papers.arxiv_2408_02588.subsingleton_outDegree_eq_zero_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.subsingleton_outDegree_eq_zero`,
  `Papers.arxiv_2408_02588.exists_isHom_tightCycle_ten_of_three_mul_lt`,
  `Papers.arxiv_2408_02588.exists_isHom_tightCycle_ten_of_codegree_ge`

## Source correspondence

Formalizes Section 2 of Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
*"The codegree Turán density of 3-uniform tight cycles"*, `arXiv:2408.02588v1`
(`CodegC10.tex`, lines 539–650) under standard Lean axioms:

- Lines 479, 567–570, 592–594, 607 ($K_4^-$, apexes, apex pairs, base pairs, auxiliary digraph $D$,
  and base graph $B$): `k4Minus`, `degree_k4Minus_eq_three_iff`, `IsK4MinusAt`,
  `isK4MinusAt_iff_isEmbed_k4Minus`, `IsApexArc`, `apexDigraph`, `IsApexPair`, `IsBasePair`,
  `baseGraph`.
- `\label{clm:manyK4-}` (Claim 1, lines 557–565): `exists_k4Minus_containing_edge`,
  `exists_k4Minus_containing_edge_of_three_mul_lt`, `exists_isK4MinusAt_of_mem_edges`,
  `exists_isK4MinusAt_of_mem_edges_of_three_mul_lt`.
- `\label{clm:redblue}` (Claim 2, lines 571–588): `not_isApexPair_and_isBasePair`,
  `isApexPair_or_isBasePair`, `isApexPair_or_isBasePair_of_three_mul_lt`,
  `isApexPair_xor_isBasePair`, `isApexPair_xor_isBasePair_of_three_mul_lt`.
- `\label{clm:oriented}` (Claim 3, lines 597–605) and trichotomy (lines 607–612):
  `isOriented_apexDigraph`, `not_apexDigraph_adj_and_symm`, `apexDigraph_baseGraph_trichotomy`,
  `apexDigraph_baseGraph_trichotomy_of_three_mul_lt`,
  `outDegree_add_inDegree_add_baseGraph_degree`,
  `outDegree_add_inDegree_add_baseGraph_degree_of_three_mul_lt`.
- `\label{clm:degrees}` (Claim 4, lines 622–637): `outDegree_ge_of_baseGraph_degree_pos`,
  `baseGraph_degree_ge_of_outDegree_pos`, `inDegree_ge_of_inDegree_pos`,
  `three_mul_outDegree_gt_of_baseGraph_degree_pos`,
  `three_mul_baseGraph_degree_gt_of_outDegree_pos`,
  `three_mul_inDegree_gt_of_inDegree_pos`.
- Section 2 endgame (lines 550–552, 639–650): `subsingleton_outDegree_eq_zero`,
  `subsingleton_outDegree_eq_zero_of_three_mul_lt`,
  `exists_isHom_tightCycle_ten_of_three_mul_lt`,
  `exists_isHom_tightCycle_ten_of_codegree_ge`.

-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2408_02588

/-! ### Canonical $K_4^-$ hypergraph and apex copies -/

section K4Minus

/-- The canonical `3`-uniform hypergraph $K_4^-$ on `Fin 4`, obtained from `complete 3 (Fin 4)` by
removing `{1, 2, 3}`, so that `0` is its unique vertex of degree `3`. -/
def k4Minus : UniformHypergraph 3 (Fin 4) where
  edges := ((univ : Finset (Fin 4)).powersetCard 3).erase {1, 2, 3}
  edge_card _ he := (mem_powersetCard.mp (mem_erase.mp he).2).2

/-- Definitional unfolding of `k4Minus`. -/
lemma k4Minus_def :
    k4Minus = ⟨((univ : Finset (Fin 4)).powersetCard 3).erase {1, 2, 3},
      fun _ he ↦ (mem_powersetCard.mp (mem_erase.mp he).2).2⟩ := by rfl

/-- The hyperedge finset of `k4Minus`. -/
lemma edges_k4Minus :
    k4Minus.edges = ((univ : Finset (Fin 4)).powersetCard 3).erase {1, 2, 3} := by rfl

/-- The hyperedges of `k4Minus` are obtained by deleting `{1, 2, 3}` from `complete 3 (Fin 4)`. -/
theorem edges_k4Minus_eq_erase_complete :
    k4Minus.edges = (complete 3 (Fin 4)).edges.erase {1, 2, 3} := by
  ext e
  simp only [edges_k4Minus, mem_erase, mem_powersetCard, subset_univ, true_and, mem_edges_complete]

/-- Membership characterization of `k4Minus.edges`. -/
@[simp, grind =] lemma mem_k4Minus_edges_iff {e : Finset (Fin 4)} :
    e ∈ k4Minus.edges ↔ #e = 3 ∧ e ≠ {1, 2, 3} := by
  rw [edges_k4Minus, mem_erase, mem_powersetCard]
  exact ⟨fun ⟨hne, _, hcard⟩ ↦ ⟨hcard, hne⟩, fun ⟨hcard, hne⟩ ↦ ⟨hne, subset_univ e, hcard⟩⟩

/-- Explicit enumeration of the three hyperedges of `k4Minus`. -/
lemma edges_k4Minus_eq : k4Minus.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by decide

/-- The hypergraph `k4Minus` has exactly `3` hyperedges. -/
theorem card_edges_k4Minus : #k4Minus.edges = 3 := by rw [edges_k4Minus_eq]; decide

/-- Vertex `0` has degree `3` in `k4Minus`. -/
theorem degree_k4Minus_zero : k4Minus.degree 0 = 3 := by
  rw [degree_def, incEdges_def, edges_k4Minus_eq]; decide

/-- Vertex `0` is the unique vertex of degree `3` (the apex) in `k4Minus`. -/
theorem degree_k4Minus_eq_three_iff {i : Fin 4} : k4Minus.degree i = 3 ↔ i = 0 := by
  rw [degree_def, incEdges_def, edges_k4Minus_eq]; fin_cases i <;> decide

/-- Four vertices `a, x, y, z` form a copy of $K_4^-$ in `H` with apex `a` if they are pairwise
distinct and `{a, x, y}`, `{a, x, z}`, and `{a, y, z}` are hyperedges of `H`. -/
def IsK4MinusAt {V : Type*} (H : UniformHypergraph 3 V) (a x y z : V) : Prop := by
  classical
  exact a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    {a, x, y} ∈ H.edges ∧ {a, x, z} ∈ H.edges ∧ {a, y, z} ∈ H.edges

/-- Equality characterization of `IsK4MinusAt H a x y z` under `[DecidableEq V]`. -/
lemma isK4MinusAt_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (a x y z : V) :
    IsK4MinusAt H a x y z =
      (a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        {a, x, y} ∈ H.edges ∧ {a, x, z} ∈ H.edges ∧ {a, y, z} ∈ H.edges) := by
  unfold IsK4MinusAt; congr!

/-- Equivalence characterization of `IsK4MinusAt H a x y z` under `[DecidableEq V]`. -/
@[simp, grind =] lemma isK4MinusAt_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {a x y z : V} :
    IsK4MinusAt H a x y z ↔
      a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        {a, x, y} ∈ H.edges ∧ {a, x, z} ∈ H.edges ∧ {a, y, z} ∈ H.edges :=
  (isK4MinusAt_def H a x y z).to_iff

/-- Decidability of `IsK4MinusAt H a x y z` when vertex equality is decidable. -/
instance instDecidableIsK4MinusAt {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (a x y z : V) : Decidable (IsK4MinusAt H a x y z) :=
  decidable_of_iff' _ isK4MinusAt_iff

private lemma triple_perm_12 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, a, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_perm_23 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {a, c, b} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, c, a} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

/-- Swapping the last two base vertices preserves `IsK4MinusAt`. -/
theorem IsK4MinusAt.swap_right {V : Type*} {H : UniformHypergraph 3 V} {a x y z : V}
    (h : IsK4MinusAt H a x y z) : IsK4MinusAt H a x z y := by
  classical
  rcases isK4MinusAt_iff.mp h with ⟨hax, hay, haz, hxy, hxz, hyz, he1, he2, he3⟩
  exact isK4MinusAt_iff.mpr
    ⟨hax, haz, hay, hxz, hxy, hyz.symm, he2, he1, triple_perm_23 a y z ▸ he3⟩

/-- Swapping the first two base vertices preserves `IsK4MinusAt`. -/
theorem IsK4MinusAt.swap_left {V : Type*} {H : UniformHypergraph 3 V} {a x y z : V}
    (h : IsK4MinusAt H a x y z) : IsK4MinusAt H a y x z := by
  classical
  rcases isK4MinusAt_iff.mp h with ⟨hax, hay, haz, hxy, hxz, hyz, he1, he2, he3⟩
  exact isK4MinusAt_iff.mpr
    ⟨hay, hax, haz, hxy.symm, hyz, hxz, triple_perm_23 a x y ▸ he1, he3, he2⟩

/-- Swapping the first and third base vertices preserves `IsK4MinusAt`. -/
theorem IsK4MinusAt.swap_outer {V : Type*} {H : UniformHypergraph 3 V} {a x y z : V}
    (h : IsK4MinusAt H a x y z) : IsK4MinusAt H a z y x :=
  h.swap_right.swap_left.swap_right

/-- Cyclically rotating `(x, y, z)` to `(y, z, x)` preserves `IsK4MinusAt`. -/
theorem IsK4MinusAt.rotate {V : Type*} {H : UniformHypergraph 3 V} {a x y z : V}
    (h : IsK4MinusAt H a x y z) : IsK4MinusAt H a y z x :=
  h.swap_left.swap_right

/-- Cyclically rotating `(x, y, z)` to `(z, x, y)` preserves `IsK4MinusAt`. -/
theorem IsK4MinusAt.rotate_inv {V : Type*} {H : UniformHypergraph 3 V} {a x y z : V}
    (h : IsK4MinusAt H a x y z) : IsK4MinusAt H a z x y :=
  h.swap_right.swap_left

/-- Four vertices `a, x, y, z` satisfy `IsK4MinusAt H a x y z` if and only if `![a, x, y, z]` is an
embedding of `k4Minus` into `H`. -/
theorem isK4MinusAt_iff_isEmbed_k4Minus {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {a x y z : V} :
    IsK4MinusAt H a x y z ↔ k4Minus.IsEmbed H ![a, x, y, z] := by
  rw [isK4MinusAt_iff, isEmbed_iff, isHom_iff, edges_k4Minus_eq]
  have hinj : Function.Injective ![a, x, y, z] ↔
      a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    refine ⟨fun h ↦ ⟨fun e ↦ absurd (@h 0 1 e) (by decide), fun e ↦ absurd (@h 0 2 e) (by decide),
      fun e ↦ absurd (@h 0 3 e) (by decide), fun e ↦ absurd (@h 1 2 e) (by decide),
      fun e ↦ absurd (@h 1 3 e) (by decide), fun e ↦ absurd (@h 2 3 e) (by decide)⟩, ?_⟩
    rintro ⟨hax, hay, haz, hxy, hxz, hyz⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have himg1 : ({0, 1, 2} : Finset (Fin 4)).image ![a, x, y, z] = {a, x, y} := by ext; simp
  have himg2 : ({0, 1, 3} : Finset (Fin 4)).image ![a, x, y, z] = {a, x, z} := by ext; simp
  have himg3 : ({0, 2, 3} : Finset (Fin 4)).image ![a, x, y, z] = {a, y, z} := by ext; simp
  rw [hinj]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, himg1, himg2, himg3,
    and_assoc]

end K4Minus

/-! ### Edge containment in copies of $K_4^-$ -/

section Claim1

/-- A real minimum-codegree bound `(1 / 3 + ε) * |V| ≤ H.codegree S` on all `2`-element subsets
with `0 < ε` implies the strict integer bound `|V| < 3 * H.codegree {u, v}` for all `u ≠ v`. -/
theorem three_mul_codegree_gt_of_codegree_ge {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {u v : V} (huv : u ≠ v) :
    Fintype.card V < 3 * H.codegree {u, v} := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  have hS : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree {u, v} : ℝ) :=
    hdeg {u, v} (card_pair huv)
  have hlt : (Fintype.card V : ℝ) < ((3 * H.codegree {u, v} : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hlt

/-- The codegree neighborhood `{w : V | w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ H.edges}` of two distinct
vertices in a `3`-uniform hypergraph has cardinality `H.codegree {u, v}`. -/
private lemma card_pair_neighbors_eq_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    #{w : V | w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ H.edges} = H.codegree {u, v} := by
  rw [codegree_def]
  refine card_bij (fun w _ ↦ {u, v, w}) ?_ ?_ ?_
  · intro w hw
    rcases (mem_filter.mp hw).2 with ⟨_, _, he⟩
    refine mem_filter.mpr ⟨he, fun z hz ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro w₁ hw₁ w₂ hw₂ hEq
    rcases (mem_filter.mp hw₁).2 with ⟨hw₁u, hw₁v, _⟩
    have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := by
      rw [← hEq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd rfl hw₁u
    · exact absurd rfl hw₁v
    · rfl
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hsub⟩
    have hcard_sdiff : #(e \ {u, v}) = 1 := by
      rw [card_sdiff_of_subset hsub, H.edge_card e heH, card_pair huv]
    rcases card_eq_one.mp hcard_sdiff with ⟨w, hw⟩
    have hw_mem : w ∈ e \ {u, v} := hw ▸ mem_singleton_self w
    rcases mem_sdiff.mp hw_mem with ⟨_, hwnot⟩
    simp only [mem_insert, mem_singleton, not_or] at hwnot
    have he_eq : {u, v, w} = e := by
      calc ({u, v, w} : Finset V)
          = {u, v} ∪ {w} := by ext z; simp
        _ = {u, v} ∪ (e \ {u, v}) := by rw [hw]
        _ = e := union_sdiff_of_subset hsub
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hwnot.1, hwnot.2, he_eq ▸ heH⟩, he_eq⟩

/-- Three-way apex classification for an edge `{x, y, z} ∈ H.edges` under the sharp integer
codegree bound: one of `x`, `y`, `z` is the apex of a copy of $K_4^-$ containing `{x, y, z}`. -/
private lemma exists_apex_choice_of_triple {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v})
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : {x, y, z} ∈ H.edges) :
    (∃ t : V, IsK4MinusAt H x y z t) ∨
      (∃ t : V, IsK4MinusAt H y x z t) ∨
      (∃ t : V, IsK4MinusAt H z x y t) := by
  let Nxy := univ.filter (fun w : V ↦ w ≠ x ∧ w ≠ y ∧ {x, y, w} ∈ H.edges)
  let Nxz := univ.filter (fun w : V ↦ w ≠ x ∧ w ≠ z ∧ {x, z, w} ∈ H.edges)
  let Nyz := univ.filter (fun w : V ↦ w ≠ y ∧ w ≠ z ∧ {y, z, w} ∈ H.edges)
  have hc1 : #Nxy = H.codegree {x, y} := card_pair_neighbors_eq_codegree H hxy
  have hc2 : #Nxz = H.codegree {x, z} := card_pair_neighbors_eq_codegree H hxz
  have hc3 : #Nyz = H.codegree {y, z} := card_pair_neighbors_eq_codegree H hyz
  have hd1 := hdeg x y hxy
  have hd2 := hdeg x z hxz
  have hd3 := hdeg y z hyz
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno_x, hno_y, hno_z⟩
  have hdisj12 : Disjoint Nxy Nxz := by
    refine disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    rcases (mem_filter.mp ht1).2 with ⟨htx, hty, he1⟩
    rcases (mem_filter.mp ht2).2 with ⟨_, htz, he2⟩
    exact hno_x t (isK4MinusAt_iff.mpr
      ⟨hxy, hxz, htx.symm, hyz, hty.symm, htz.symm, he, he1, he2⟩)
  have hdisj13 : Disjoint Nxy Nyz := by
    refine disjoint_left.mpr fun t ht1 ht3 ↦ ?_
    rcases (mem_filter.mp ht1).2 with ⟨htx, hty, he1⟩
    rcases (mem_filter.mp ht3).2 with ⟨_, htz, he3⟩
    exact hno_y t (isK4MinusAt_iff.mpr
      ⟨hxy.symm, hyz, hty.symm, hxz, htx.symm, htz.symm,
        triple_perm_12 x y z ▸ he, triple_perm_12 x y t ▸ he1, he3⟩)
  have hdisj23 : Disjoint Nxz Nyz := by
    refine disjoint_left.mpr fun t ht2 ht3 ↦ ?_
    rcases (mem_filter.mp ht2).2 with ⟨htx, htz, he2⟩
    rcases (mem_filter.mp ht3).2 with ⟨hty, _, he3⟩
    exact hno_z t (isK4MinusAt_iff.mpr
      ⟨hxz.symm, hyz.symm, htz.symm, hxy, htx.symm, hty.symm,
        triple_rot z x y ▸ he, triple_perm_12 x z t ▸ he2, triple_perm_12 y z t ▸ he3⟩)
  have hdisj_union : Disjoint (Nxy ∪ Nxz) Nyz := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
  have hsum : #Nxy + #Nxz + #Nyz ≤ Fintype.card V := by
    calc #Nxy + #Nxz + #Nyz
        = #(Nxy ∪ Nxz) + #Nyz := by rw [card_union_of_disjoint hdisj12]
      _ = #(Nxy ∪ Nxz ∪ Nyz) := (card_union_of_disjoint hdisj_union).symm
      _ ≤ #(univ : Finset V) := card_le_card (subset_univ _)
      _ = Fintype.card V := card_univ
  rw [hc1, hc2, hc3] at hsum
  omega

/-- Every hyperedge `e ∈ H.edges` in a finite `3`-uniform hypergraph satisfying
`Fintype.card V < 3 * H.codegree {u, v}` for all `u ≠ v` has the form `{a, x, y}` for some apex
copy `IsK4MinusAt H a x y z`. -/
theorem exists_isK4MinusAt_of_mem_edges_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v})
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ a x y z : V, IsK4MinusAt H a x y z ∧ e = {a, x, y} := by
  rcases card_eq_three.mp (H.edge_card e he) with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases exists_apex_choice_of_triple hdeg hxy hxz hyz he with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨x, y, z, t, ht, rfl⟩
  · exact ⟨y, x, z, t, ht, triple_perm_12 x y z⟩
  · exact ⟨z, x, y, t, ht, (triple_rot z x y).symm⟩

/-- Every hyperedge `e ∈ H.edges` in a finite `3`-uniform hypergraph whose `2`-element subsets have
codegree at least `(1 / 3 + ε) * |V|` (`0 < ε`) has the form `{a, x, y}` for some apex copy
`IsK4MinusAt H a x y z`. -/
theorem exists_isK4MinusAt_of_mem_edges {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ a x y z : V, IsK4MinusAt H a x y z ∧ e = {a, x, y} :=
  exists_isK4MinusAt_of_mem_edges_of_three_mul_lt
    (fun _ _ huv ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg huv) he

/-- Every hyperedge `e ∈ H.edges` in a finite `3`-uniform hypergraph satisfying
`Fintype.card V < 3 * H.codegree {u, v}` for all `u ≠ v` is contained in an embedded copy of
`k4Minus`. -/
theorem exists_k4Minus_containing_edge_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v})
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ f : Fin 4 → V, k4Minus.IsEmbed H f ∧ e ∈ k4Minus.edges.image (fun s ↦ s.image f) := by
  rcases exists_isK4MinusAt_of_mem_edges_of_three_mul_lt hdeg he with ⟨a, x, y, z, hK, rfl⟩
  refine ⟨![a, x, y, z], isK4MinusAt_iff_isEmbed_k4Minus.mp hK, ?_⟩
  refine mem_image.mpr ⟨{0, 1, 2}, by rw [edges_k4Minus_eq]; simp, ?_⟩
  ext w; simp

/-- Every hyperedge `e ∈ H.edges` in a finite `3`-uniform hypergraph whose `2`-element subsets have
codegree at least `(1 / 3 + ε) * |V|` (`0 < ε`) is contained in an embedded copy of `k4Minus`. -/
theorem exists_k4Minus_containing_edge {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ f : Fin 4 → V, k4Minus.IsEmbed H f ∧ e ∈ k4Minus.edges.image (fun s ↦ s.image f) :=
  exists_k4Minus_containing_edge_of_three_mul_lt
    (fun _ _ huv ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg huv) he

end Claim1

/-! ### Apex arcs, apex digraph, apex pairs, base pairs, and base graph -/

section AuxiliaryGraphs

/-- A directed pair `(u, v)` is an apex arc of `H` if `u` and `v` lie in a copy of $K_4^-$ in `H`
whose apex is `v`. -/
def IsApexArc {V : Type*} (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  ∃ x y : V, IsK4MinusAt H v u x y

/-- Definitional unfolding of `IsApexArc H u v`. -/
lemma isApexArc_def {V : Type*} (H : UniformHypergraph 3 V) (u v : V) :
    IsApexArc H u v = ∃ x y : V, IsK4MinusAt H v u x y := by rfl

/-- Equivalence characterization of `IsApexArc H u v`. -/
@[simp, grind =] lemma isApexArc_iff {V : Type*} {H : UniformHypergraph 3 V} {u v : V} :
    IsApexArc H u v ↔ ∃ x y : V, IsK4MinusAt H v u x y := by rfl

/-- Endpoints of an apex arc are distinct. -/
theorem IsApexArc.ne {V : Type*} {H : UniformHypergraph 3 V} {u v : V} (h : IsApexArc H u v) :
    u ≠ v := by
  classical rcases h with ⟨x, y, hK⟩; exact (isK4MinusAt_iff.mp hK).1.symm

/-- Decidability of `IsApexArc H` on a finite vertex type with decidable equality. -/
instance instDecidableRelIsApexArc {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableRel (IsApexArc H) :=
  fun u v ↦ decidable_of_iff' (∃ x y : V, IsK4MinusAt H v u x y) isApexArc_iff

/-- The auxiliary apex digraph `D` on `V`, with an arc `(u, v)` whenever `u` and `v` lie in a copy
of $K_4^-$ in `H` with apex `v`. -/
def apexDigraph {V : Type*} (H : UniformHypergraph 3 V) : Digraph V where
  Adj := IsApexArc H

/-- Definitional unfolding of `apexDigraph H`. -/
lemma apexDigraph_def {V : Type*} (H : UniformHypergraph 3 V) :
    apexDigraph H = ⟨IsApexArc H⟩ := by rfl

/-- Adjacency in `apexDigraph H` coincides with `IsApexArc H`. -/
@[simp, grind =] lemma apexDigraph_adj {V : Type*} (H : UniformHypergraph 3 V) (u v : V) :
    (apexDigraph H).Adj u v ↔ IsApexArc H u v := by rfl

/-- The auxiliary apex digraph `apexDigraph H` has no self-loops. -/
theorem isLoopless_apexDigraph {V : Type*} (H : UniformHypergraph 3 V) :
    (apexDigraph H).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ hv ↦ hv.ne rfl

/-- Decidability of adjacency in `apexDigraph H` on a finite vertex type with decidable equality. -/
instance instDecidableRelApexDigraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableRel (apexDigraph H).Adj :=
  fun u v ↦ decidable_of_iff' (IsApexArc H u v) (apexDigraph_adj H u v)

/-- Two vertices `u, v` form an apex pair in `H` if they lie in a copy of $K_4^-$ in `H` whose apex
is either `u` or `v`. -/
def IsApexPair {V : Type*} (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  IsApexArc H u v ∨ IsApexArc H v u

/-- Definitional unfolding of `IsApexPair H u v`. -/
lemma isApexPair_def {V : Type*} (H : UniformHypergraph 3 V) (u v : V) :
    IsApexPair H u v = (IsApexArc H u v ∨ IsApexArc H v u) := by rfl

/-- Equivalence characterization of `IsApexPair H u v`. -/
@[simp, grind =] lemma isApexPair_iff {V : Type*} {H : UniformHypergraph 3 V} {u v : V} :
    IsApexPair H u v ↔ IsApexArc H u v ∨ IsApexArc H v u := by rfl

/-- Symmetry of `IsApexPair`. -/
theorem IsApexPair.symm {V : Type*} {H : UniformHypergraph 3 V} {u v : V}
    (h : IsApexPair H u v) : IsApexPair H v u := by
  rw [isApexPair_iff] at h ⊢; exact h.symm

/-- Vertices forming an apex pair are distinct. -/
theorem IsApexPair.ne {V : Type*} {H : UniformHypergraph 3 V} {u v : V}
    (h : IsApexPair H u v) : u ≠ v :=
  (isApexPair_iff.mp h).elim IsApexArc.ne fun hvu ↦ hvu.ne.symm

/-- Decidability of `IsApexPair H` on a finite vertex type with decidable equality. -/
instance instDecidableRelIsApexPair {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableRel (IsApexPair H) :=
  fun u v ↦ decidable_of_iff' (IsApexArc H u v ∨ IsApexArc H v u) isApexPair_iff

/-- Two vertices `u, v` form a base pair in `H` if they lie in a copy of $K_4^-$ in `H` whose apex
is neither `u` nor `v`. -/
def IsBasePair {V : Type*} (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  ∃ a b : V, IsK4MinusAt H a u v b

/-- Definitional unfolding of `IsBasePair H u v`. -/
lemma isBasePair_def {V : Type*} (H : UniformHypergraph 3 V) (u v : V) :
    IsBasePair H u v = ∃ a b : V, IsK4MinusAt H a u v b := by rfl

/-- Equivalence characterization of `IsBasePair H u v`. -/
@[simp, grind =] lemma isBasePair_iff {V : Type*} {H : UniformHypergraph 3 V} {u v : V} :
    IsBasePair H u v ↔ ∃ a b : V, IsK4MinusAt H a u v b := by rfl

/-- Symmetry of `IsBasePair`. -/
theorem IsBasePair.symm {V : Type*} {H : UniformHypergraph 3 V} {u v : V}
    (h : IsBasePair H u v) : IsBasePair H v u := by
  rcases h with ⟨a, b, hK⟩; exact ⟨a, b, hK.swap_left⟩

/-- Vertices forming a base pair are distinct. -/
theorem IsBasePair.ne {V : Type*} {H : UniformHypergraph 3 V} {u v : V}
    (h : IsBasePair H u v) : u ≠ v := by
  classical rcases h with ⟨a, b, hK⟩; exact (isK4MinusAt_iff.mp hK).2.2.2.1

/-- Decidability of `IsBasePair H` on a finite vertex type with decidable equality. -/
instance instDecidableRelIsBasePair {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableRel (IsBasePair H) :=
  fun u v ↦ decidable_of_iff' (∃ a b : V, IsK4MinusAt H a u v b) isBasePair_iff

/-- The auxiliary undirected base graph `B` on `V`, whose edges are the base pairs of `H`. -/
def baseGraph {V : Type*} (H : UniformHypergraph 3 V) : SimpleGraph V where
  Adj := IsBasePair H
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional unfolding of `baseGraph H`. -/
lemma baseGraph_def {V : Type*} (H : UniformHypergraph 3 V) :
    baseGraph H = ⟨IsBasePair H, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ h ↦ h.ne rfl⟩⟩ := by rfl

/-- Adjacency in `baseGraph H` coincides with `IsBasePair H`. -/
@[simp, grind =] lemma baseGraph_adj {V : Type*} (H : UniformHypergraph 3 V) (u v : V) :
    (baseGraph H).Adj u v ↔ IsBasePair H u v := by rfl

/-- Decidability of adjacency in `baseGraph H` on a finite vertex type with decidable equality. -/
instance instDecidableRelBaseGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableRel (baseGraph H).Adj :=
  fun u v ↦ decidable_of_iff' (IsBasePair H u v) (baseGraph_adj H u v)

end AuxiliaryGraphs

/-! ### Disjointness and exhaustion of apex pairs and base pairs -/

section Claim2

private lemma cyclicArcFinset_ten_three (i : Fin 10) :
    cyclicArcFinset 10 3 i =
      {i, ⟨(i.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩,
        ⟨(i.1 + 2) % 10, Nat.mod_lt _ (by decide)⟩} := by
  rw [cyclicArcFinset_def]
  fin_cases i <;> decide

private lemma mem_edges_of_triple_perm {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {a b c x y z : V} (he : {a, b, c} ∈ H.edges)
    (h : ∀ w : V, (w = x ∨ w = y ∨ w = z) ↔ (w = a ∨ w = b ∨ w = c) := by
      simp only [Matrix.cons_val]; tauto) :
    {x, y, z} ∈ H.edges := by
  have hEq : ({x, y, z} : Finset V) = {a, b, c} := by
    ext w
    simpa only [mem_insert, mem_singleton] using h w
  exact hEq.symm ▸ he

/-- Explicit ten-triple criterion for a map `φ : Fin 10 → V` to be a homomorphism from
`tightCycle 3 10` to `H`. -/
private lemma isHom_tightCycle_ten_of_triples {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {φ : Fin 10 → V}
    (h0 : {φ 0, φ 1, φ 2} ∈ H.edges) (h1 : {φ 1, φ 2, φ 3} ∈ H.edges)
    (h2 : {φ 2, φ 3, φ 4} ∈ H.edges) (h3 : {φ 3, φ 4, φ 5} ∈ H.edges)
    (h4 : {φ 4, φ 5, φ 6} ∈ H.edges) (h5 : {φ 5, φ 6, φ 7} ∈ H.edges)
    (h6 : {φ 6, φ 7, φ 8} ∈ H.edges) (h7 : {φ 7, φ 8, φ 9} ∈ H.edges)
    (h8 : {φ 8, φ 9, φ 0} ∈ H.edges) (h9 : {φ 9, φ 0, φ 1} ∈ H.edges) :
    (tightCycle 3 10 (by decide)).IsHom H φ := by
  rw [isHom_iff]
  intro e he
  rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨i, rfl⟩
  rw [cyclicArcFinset_ten_three i]
  fin_cases i <;>
    simpa only [Fin.reduceFinMk, Fin.isValue, image_insert, image_singleton]

private lemma isHom_tightCycle_ten_of_isApexArc_and_isBasePair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V}
    (hap : IsApexArc H u v) (hbp : IsBasePair H u v) :
    ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ := by
  rcases hap with ⟨x, y, hK⟩
  rcases hbp with ⟨a, b, hK'⟩
  rcases isK4MinusAt_iff.mp hK with ⟨_, _, _, _, _, _, hvux, hvuy, hvxy⟩
  rcases isK4MinusAt_iff.mp hK' with ⟨_, _, _, _, _, _, hauv, haub, havb⟩
  refine ⟨![v, u, a, b, v, a, u, v, x, y], ?_⟩
  exact isHom_tightCycle_ten_of_triples
    (mem_edges_of_triple_perm hauv) (mem_edges_of_triple_perm haub)
    (mem_edges_of_triple_perm havb) (mem_edges_of_triple_perm havb)
    (mem_edges_of_triple_perm hauv) hauv
    (mem_edges_of_triple_perm hvux) hvxy
    (mem_edges_of_triple_perm hvxy) (mem_edges_of_triple_perm hvuy)

/-- If `H` admits no homomorphism from `tightCycle 3 10`, no pair of vertices is simultaneously an
apex pair and a base pair. -/
theorem not_isApexPair_and_isBasePair {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ) {u v : V} :
    ¬ (IsApexPair H u v ∧ IsBasePair H u v) := by
  rintro ⟨hap | hap, hbp⟩
  · exact hno (isHom_tightCycle_ten_of_isApexArc_and_isBasePair hap hbp)
  · exact hno (isHom_tightCycle_ten_of_isApexArc_and_isBasePair hap hbp.symm)

/-- Under `Fintype.card V < 3 * H.codegree {x, y}` for all `x ≠ y`, every pair of distinct vertices
is either an apex pair or a base pair. -/
theorem isApexPair_or_isBasePair_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {u v : V} (huv : u ≠ v) :
    IsApexPair H u v ∨ IsBasePair H u v := by
  have hpos : 0 < #{w : V | w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ H.edges} := by
    rw [card_pair_neighbors_eq_codegree H huv]
    have hlt := hdeg u v huv
    omega
  rcases card_pos.mp hpos with ⟨w, hw⟩
  rcases (mem_filter.mp hw).2 with ⟨hwu, hwv, he⟩
  rcases exists_apex_choice_of_triple hdeg huv hwu.symm hwv.symm he with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl (Or.inr ⟨w, t, ht⟩)
  · exact Or.inl (Or.inl ⟨w, t, ht⟩)
  · exact Or.inr ⟨w, t, ht⟩

/-- Under `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all `2`-element subsets `S`, every pair
of distinct vertices is either an apex pair or a base pair. -/
theorem isApexPair_or_isBasePair {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ} (hε : 0 < ε)
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {u v : V} (huv : u ≠ v) :
    IsApexPair H u v ∨ IsBasePair H u v :=
  isApexPair_or_isBasePair_of_three_mul_lt
    (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) huv

/-- If `H` admits no homomorphism from `tightCycle 3 10` and
`Fintype.card V < 3 * H.codegree {x, y}` for all `x ≠ y`, every pair of distinct vertices is either
an apex pair or a base pair, but not both. -/
theorem isApexPair_xor_isBasePair_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {u v : V} (huv : u ≠ v) :
    Xor (IsApexPair H u v) (IsBasePair H u v) :=
  (isApexPair_or_isBasePair_of_three_mul_lt hdeg huv).imp
    (fun h ↦ ⟨h, fun hb ↦ not_isApexPair_and_isBasePair hno ⟨h, hb⟩⟩)
    (fun h ↦ ⟨h, fun ha ↦ not_isApexPair_and_isBasePair hno ⟨ha, h⟩⟩)

/-- If `H` admits no homomorphism from `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S`
(`0 < ε`) for all `2`-element subsets `S`, every pair of distinct vertices is either an apex pair or
a base pair, but not both. -/
theorem isApexPair_xor_isBasePair {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ} (hε : 0 < ε)
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {u v : V} (huv : u ≠ v) :
    Xor (IsApexPair H u v) (IsBasePair H u v) :=
  isApexPair_xor_isBasePair_of_three_mul_lt hno
    (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) huv

end Claim2

/-! ### Orientation of the apex digraph, pair trichotomy, and degree partition -/

section Claim3

/-- If `H` admits no homomorphism from `tightCycle 3 10`, then `apexDigraph H` is oriented (contains
no directed cycle of length `2`). -/
theorem isOriented_apexDigraph {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ) :
    (apexDigraph H).IsOriented := by
  refine Digraph.isOriented_iff.mpr fun a x hax hxa ↦ hno ?_
  rcases hax with ⟨y, z, hK'⟩
  rcases hxa with ⟨b, c, hK⟩
  rcases isK4MinusAt_iff.mp hK' with ⟨_, _, _, _, _, _, hxay, hxaz, hxyz⟩
  rcases isK4MinusAt_iff.mp hK with ⟨_, _, _, _, _, _, haxb, haxc, habc⟩
  refine ⟨![x, a, y, x, z, a, x, b, a, c], ?_⟩
  exact isHom_tightCycle_ten_of_triples
    hxay (mem_edges_of_triple_perm hxay)
    (mem_edges_of_triple_perm hxyz) (mem_edges_of_triple_perm hxaz)
    (mem_edges_of_triple_perm hxaz) haxb
    (mem_edges_of_triple_perm haxb) (mem_edges_of_triple_perm habc)
    (mem_edges_of_triple_perm haxc) (mem_edges_of_triple_perm haxc)

/-- If `H` admits no homomorphism from `tightCycle 3 10`, no two vertices have opposing arcs in
`apexDigraph H`. -/
theorem not_apexDigraph_adj_and_symm {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ) {u v : V} :
    ¬ ((apexDigraph H).Adj u v ∧ (apexDigraph H).Adj v u) :=
  fun ⟨huv, hvu⟩ ↦ (isOriented_apexDigraph hno).not_adj_symm huv hvu

/-- Under no homomorphic `tightCycle 3 10` and `Fintype.card V < 3 * H.codegree {x, y}` for all
`x ≠ y`, every distinct pair `u ≠ v` satisfies exactly one of `(apexDigraph H).Adj u v`,
`(apexDigraph H).Adj v u`, or `(baseGraph H).Adj u v`. -/
theorem apexDigraph_baseGraph_trichotomy_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {u v : V} (huv : u ≠ v) :
    ((apexDigraph H).Adj u v ∧ ¬ (apexDigraph H).Adj v u ∧ ¬ (baseGraph H).Adj u v) ∨
      (¬ (apexDigraph H).Adj u v ∧ (apexDigraph H).Adj v u ∧ ¬ (baseGraph H).Adj u v) ∨
      (¬ (apexDigraph H).Adj u v ∧ ¬ (apexDigraph H).Adj v u ∧ (baseGraph H).Adj u v) := by
  rcases isApexPair_xor_isBasePair_of_three_mul_lt hno hdeg huv with ⟨hap | hap, hnb⟩ | ⟨hb, hnap⟩
  · exact Or.inl ⟨hap, (isOriented_apexDigraph hno).not_adj_symm hap, hnb⟩
  · exact Or.inr (Or.inl ⟨(isOriented_apexDigraph hno).not_adj_symm hap, hap, hnb⟩)
  · rw [isApexPair_iff, not_or] at hnap
    exact Or.inr (Or.inr ⟨hnap.1, hnap.2, hb⟩)

/-- Under no homomorphic `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all
`2`-element subsets `S`, every distinct pair `u ≠ v` satisfies exactly one of
`(apexDigraph H).Adj u v`, `(apexDigraph H).Adj v u`, or `(baseGraph H).Adj u v`. -/
theorem apexDigraph_baseGraph_trichotomy {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {u v : V} (huv : u ≠ v) :
    ((apexDigraph H).Adj u v ∧ ¬ (apexDigraph H).Adj v u ∧ ¬ (baseGraph H).Adj u v) ∨
      (¬ (apexDigraph H).Adj u v ∧ (apexDigraph H).Adj v u ∧ ¬ (baseGraph H).Adj u v) ∨
      (¬ (apexDigraph H).Adj u v ∧ ¬ (apexDigraph H).Adj v u ∧ (baseGraph H).Adj u v) :=
  apexDigraph_baseGraph_trichotomy_of_three_mul_lt hno
    (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) huv

/-- Exact degree partition under no homomorphic `tightCycle 3 10` and
`Fintype.card V < 3 * H.codegree {x, y}`: at every vertex `v`, the outdegree and indegree in
`apexDigraph H` together with the degree in `baseGraph H` sum to `Fintype.card V - 1`. -/
theorem outDegree_add_inDegree_add_baseGraph_degree_of_three_mul_lt
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y}) (v : V) :
    (apexDigraph H).outDegree v + (apexDigraph H).inDegree v + (baseGraph H).degree v =
      Fintype.card V - 1 := by
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter,
    ← (baseGraph H).card_neighborFinset_eq_degree]
  let S₁ := univ.filter (fun w : V ↦ (apexDigraph H).Adj v w)
  let S₂ := univ.filter (fun w : V ↦ (apexDigraph H).Adj w v)
  let S₃ := (baseGraph H).neighborFinset v
  change #S₁ + #S₂ + #S₃ = Fintype.card V - 1
  have h12 : Disjoint S₁ S₂ :=
    disjoint_left.mpr fun w hw1 hw2 ↦
      not_apexDigraph_adj_and_symm hno ⟨(mem_filter.mp hw1).2, (mem_filter.mp hw2).2⟩
  have h13 : Disjoint S₁ S₃ :=
    disjoint_left.mpr fun w hw1 hw3 ↦
      not_isApexPair_and_isBasePair hno
        ⟨Or.inl (mem_filter.mp hw1).2, ((baseGraph H).mem_neighborFinset v w).mp hw3⟩
  have h23 : Disjoint S₂ S₃ :=
    disjoint_left.mpr fun w hw2 hw3 ↦
      not_isApexPair_and_isBasePair hno
        ⟨Or.inr (mem_filter.mp hw2).2, ((baseGraph H).mem_neighborFinset v w).mp hw3⟩
  have hunion : S₁ ∪ S₂ ∪ S₃ = univ.erase v := by
    ext w
    simp only [S₁, S₂, S₃, mem_union, mem_filter, mem_erase, mem_univ, true_and, and_true,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((hvw | hwv) | hbw)
      · exact hvw.ne.symm
      · exact hwv.ne
      · exact hbw.ne.symm
    · intro hwv
      rcases apexDigraph_baseGraph_trichotomy_of_three_mul_lt hno hdeg hwv.symm with
        ⟨hvw, _, _⟩ | ⟨_, hwv', _⟩ | ⟨_, _, hbw⟩
      · exact Or.inl (Or.inl hvw)
      · exact Or.inl (Or.inr hwv')
      · exact Or.inr hbw
  rw [← card_union_of_disjoint h12, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
    hunion, card_erase_of_mem (mem_univ v), card_univ]

/-- Exact degree partition under no homomorphic `tightCycle 3 10` and
`(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`): at every vertex `v`, the outdegree and indegree in
`apexDigraph H` together with the degree in `baseGraph H` sum to `Fintype.card V - 1`. -/
theorem outDegree_add_inDegree_add_baseGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    (v : V) :
    (apexDigraph H).outDegree v + (apexDigraph H).inDegree v + (baseGraph H).degree v =
      Fintype.card V - 1 :=
  outDegree_add_inDegree_add_baseGraph_degree_of_three_mul_lt hno
    (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) v

end Claim3

/-! ### Degree bootstrapping between the base graph and the apex digraph -/

section Claim4

private lemma codegree_le_outDegree_of_baseGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {u v : V} (huv : (baseGraph H).Adj u v) :
    H.codegree {u, v} ≤ (apexDigraph H).outDegree v := by
  have hne : u ≠ v := huv.ne
  rw [← card_pair_neighbors_eq_codegree H hne, Digraph.outDegree_eq_card_filter]
  refine card_le_card fun w hw ↦ ?_
  rcases (mem_filter.mp hw).2 with ⟨hwu, hwv, he⟩
  refine mem_filter.mpr ⟨mem_univ w, ?_⟩
  rcases exists_apex_choice_of_triple hdeg hne hwu.symm hwv.symm he with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact absurd ⟨Or.inr ⟨w, t, ht⟩, huv⟩ (not_isApexPair_and_isBasePair hno)
  · exact absurd ⟨Or.inl ⟨w, t, ht⟩, huv⟩ (not_isApexPair_and_isBasePair hno)
  · exact ⟨u, t, ht.swap_left⟩

private lemma codegree_le_baseGraph_degree_of_apexDigraph_adj {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {v u : V} (hvu : (apexDigraph H).Adj v u) :
    H.codegree {u, v} ≤ (baseGraph H).degree v := by
  have hne : u ≠ v := hvu.ne.symm
  rw [← card_pair_neighbors_eq_codegree H hne, ← (baseGraph H).card_neighborFinset_eq_degree]
  refine card_le_card fun w hw ↦ ?_
  rcases (mem_filter.mp hw).2 with ⟨hwu, hwv, he⟩
  rw [SimpleGraph.mem_neighborFinset, baseGraph_adj]
  rcases exists_apex_choice_of_triple hdeg hne hwu.symm hwv.symm he with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨u, t, ht⟩
  · exact absurd ⟨hvu, ⟨w, t, ht⟩⟩ (not_apexDigraph_adj_and_symm hno)
  · exact absurd ⟨Or.inr hvu, ⟨w, t, ht⟩⟩ (not_isApexPair_and_isBasePair hno)

private lemma codegree_le_inDegree_of_apexDigraph_adj_symm {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {u v : V} (huv : (apexDigraph H).Adj u v) :
    H.codegree {u, v} ≤ (apexDigraph H).inDegree v := by
  have hne : u ≠ v := huv.ne
  rw [← card_pair_neighbors_eq_codegree H hne, Digraph.inDegree_eq_card_filter]
  refine card_le_card fun w hw ↦ ?_
  rcases (mem_filter.mp hw).2 with ⟨hwu, hwv, he⟩
  refine mem_filter.mpr ⟨mem_univ w, ?_⟩
  rcases exists_apex_choice_of_triple hdeg hne hwu.symm hwv.symm he with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact absurd ⟨huv, ⟨w, t, ht⟩⟩ (not_apexDigraph_adj_and_symm hno)
  · exact ⟨u, t, ht.swap_left⟩
  · exact absurd ⟨Or.inl huv, ⟨w, t, ht⟩⟩ (not_isApexPair_and_isBasePair hno)

/-- Under no homomorphic `tightCycle 3 10` and `Fintype.card V < 3 * H.codegree {x, y}` for all
`x ≠ y`, positive degree in `baseGraph H` at `v` forces
`Fintype.card V < 3 * (apexDigraph H).outDegree v`. -/
theorem three_mul_outDegree_gt_of_baseGraph_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {v : V} (hv : 0 < (baseGraph H).degree v) :
    Fintype.card V < 3 * (apexDigraph H).outDegree v := by
  rw [← (baseGraph H).card_neighborFinset_eq_degree, card_pos] at hv
  rcases hv with ⟨u, hu⟩
  have huv : (baseGraph H).Adj u v := (((baseGraph H).mem_neighborFinset v u).mp hu).symm
  have hle := codegree_le_outDegree_of_baseGraph_adj hno hdeg huv
  have hlt := hdeg u v huv.ne
  omega

/-- Under no homomorphic `tightCycle 3 10` and `Fintype.card V < 3 * H.codegree {x, y}` for all
`x ≠ y`, positive outdegree in `apexDigraph H` at `v` forces
`Fintype.card V < 3 * (baseGraph H).degree v`. -/
theorem three_mul_baseGraph_degree_gt_of_outDegree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {v : V} (hv : 0 < (apexDigraph H).outDegree v) :
    Fintype.card V < 3 * (baseGraph H).degree v := by
  rcases Digraph.outDegree_pos_iff.mp hv with ⟨u, hvu⟩
  have hle := codegree_le_baseGraph_degree_of_apexDigraph_adj hno hdeg hvu
  have hlt := hdeg u v hvu.ne.symm
  omega

/-- Under no homomorphic `tightCycle 3 10` and `Fintype.card V < 3 * H.codegree {x, y}` for all
`x ≠ y`, positive indegree in `apexDigraph H` at `v` forces
`Fintype.card V < 3 * (apexDigraph H).inDegree v`. -/
theorem three_mul_inDegree_gt_of_inDegree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ x y : V, x ≠ y → Fintype.card V < 3 * H.codegree {x, y})
    {v : V} (hv : 0 < (apexDigraph H).inDegree v) :
    Fintype.card V < 3 * (apexDigraph H).inDegree v := by
  rcases Digraph.inDegree_pos_iff.mp hv with ⟨u, huv⟩
  have hle := codegree_le_inDegree_of_apexDigraph_adj_symm hno hdeg huv
  have hlt := hdeg u v huv.ne
  omega

/-- Under no homomorphic `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all
`2`-element subsets `S`, `0 < (baseGraph H).degree v` implies
`(1 / 3 + ε) * |V| ≤ (apexDigraph H).outDegree v`. -/
theorem outDegree_ge_of_baseGraph_degree_pos {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {v : V} (hv : 0 < (baseGraph H).degree v) :
    (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ ((apexDigraph H).outDegree v : ℝ) := by
  rw [← (baseGraph H).card_neighborFinset_eq_degree, card_pos] at hv
  rcases hv with ⟨u, hu⟩
  have huv : (baseGraph H).Adj u v := (((baseGraph H).mem_neighborFinset v u).mp hu).symm
  have hle : H.codegree {u, v} ≤ (apexDigraph H).outDegree v :=
    codegree_le_outDegree_of_baseGraph_adj hno
      (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) huv
  exact (hdeg {u, v} (card_pair huv.ne)).trans (by exact_mod_cast hle)

/-- Under no homomorphic `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all
`2`-element subsets `S`, `0 < (apexDigraph H).outDegree v` implies
`(1 / 3 + ε) * |V| ≤ (baseGraph H).degree v`. -/
theorem baseGraph_degree_ge_of_outDegree_pos {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {v : V} (hv : 0 < (apexDigraph H).outDegree v) :
    (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ ((baseGraph H).degree v : ℝ) := by
  rcases Digraph.outDegree_pos_iff.mp hv with ⟨u, hvu⟩
  have hle : H.codegree {u, v} ≤ (baseGraph H).degree v :=
    codegree_le_baseGraph_degree_of_apexDigraph_adj hno
      (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) hvu
  exact (hdeg {u, v} (card_pair hvu.ne.symm)).trans (by exact_mod_cast hle)

/-- Under no homomorphic `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all
`2`-element subsets `S`, `0 < (apexDigraph H).inDegree v` implies
`(1 / 3 + ε) * |V| ≤ (apexDigraph H).inDegree v`. -/
theorem inDegree_ge_of_inDegree_pos {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ} (hε : 0 < ε)
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {v : V} (hv : 0 < (apexDigraph H).inDegree v) :
    (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ ((apexDigraph H).inDegree v : ℝ) := by
  rcases Digraph.inDegree_pos_iff.mp hv with ⟨u, huv⟩
  have hle : H.codegree {u, v} ≤ (apexDigraph H).inDegree v :=
    codegree_le_inDegree_of_apexDigraph_adj_symm hno
      (fun _ _ hxy ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg hxy) huv
  exact (hdeg {u, v} (card_pair huv.ne)).trans (by exact_mod_cast hle)

end Claim4

/-! ### Endgame: existence of a homomorphic tight `10`-cycle -/

section Endgame

/-- Under no homomorphic `tightCycle 3 10` and `Fintype.card V < 3 * H.codegree {u, v}` for all
`u ≠ v`, at most one vertex of `V` has outdegree `0` in `apexDigraph H`. -/
theorem subsingleton_outDegree_eq_zero_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v}) :
    {v : V | (apexDigraph H).outDegree v = 0}.Subsingleton := by
  intro u hu v hv
  by_contra huv
  have hno_uv : ¬ (apexDigraph H).Adj u v := (Digraph.outDegree_eq_zero_iff.mp hu) v
  have hno_vu : ¬ (apexDigraph H).Adj v u := (Digraph.outDegree_eq_zero_iff.mp hv) u
  have hbuv : (baseGraph H).Adj u v := by
    rcases apexDigraph_baseGraph_trichotomy_of_three_mul_lt hno hdeg huv with
      ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
    · exact absurd h hno_uv
    · exact absurd h hno_vu
    · exact h
  have hpos_B : 0 < (baseGraph H).degree u := by
    rw [← (baseGraph H).card_neighborFinset_eq_degree, card_pos]
    exact ⟨v, ((baseGraph H).mem_neighborFinset u v).mpr hbuv⟩
  have hgt := three_mul_outDegree_gt_of_baseGraph_degree_pos hno hdeg hpos_B
  have hu0 : (apexDigraph H).outDegree u = 0 := hu
  omega

/-- Under no homomorphic `tightCycle 3 10` and `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) for all
`2`-element subsets `S`, at most one vertex of `V` has outdegree `0` in `apexDigraph H`. -/
theorem subsingleton_outDegree_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε : 0 < ε) {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) :
    {v : V | (apexDigraph H).outDegree v = 0}.Subsingleton :=
  subsingleton_outDegree_eq_zero_of_three_mul_lt hno
    (fun _ _ huv ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg huv)

private lemma exists_disjoint_edges_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 9 ≤ Fintype.card V)
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v}) :
    ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, Disjoint e₁ e₂ := by
  obtain ⟨x₁, y₁, hne₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hpos₁ : 0 < #{w : V | w ≠ x₁ ∧ w ≠ y₁ ∧ {x₁, y₁, w} ∈ H.edges} := by
    rw [card_pair_neighbors_eq_codegree H hne₁]
    have hlt := hdeg x₁ y₁ hne₁
    omega
  rcases card_pos.mp hpos₁ with ⟨z₁, hz₁⟩
  have he₁ : {x₁, y₁, z₁} ∈ H.edges := (mem_filter.mp hz₁).2.2.2
  let e₁ : Finset V := {x₁, y₁, z₁}
  have hcard_e₁ : #e₁ = 3 := H.edge_card e₁ he₁
  have hcard_compl : 1 < #(univ \ e₁) := by
    rw [card_sdiff_of_subset (subset_univ e₁), card_univ, hcard_e₁]
    omega
  obtain ⟨x₂, hx₂, y₂, hy₂, hne₂⟩ := one_lt_card.mp hcard_compl
  have hx₂_not : x₂ ∉ e₁ := (mem_sdiff.mp hx₂).2
  have hy₂_not : y₂ ∉ e₁ := (mem_sdiff.mp hy₂).2
  let N₂ := univ.filter (fun w : V ↦ w ≠ x₂ ∧ w ≠ y₂ ∧ {x₂, y₂, w} ∈ H.edges)
  have hN₂_gt : #e₁ < #N₂ := by
    rw [hcard_e₁]
    have hc₂ : #N₂ = H.codegree {x₂, y₂} := card_pair_neighbors_eq_codegree H hne₂
    have hlt₂ := hdeg x₂ y₂ hne₂
    omega
  obtain ⟨z₂, hz₂_mem, hz₂_not⟩ := exists_mem_notMem_of_card_lt_card hN₂_gt
  have he₂ : {x₂, y₂, z₂} ∈ H.edges := (mem_filter.mp hz₂_mem).2.2.2
  refine ⟨e₁, he₁, {x₂, y₂, z₂}, he₂, disjoint_right.mpr fun w hw ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hx₂_not
  · exact hy₂_not
  · exact hz₂_not

private lemma exists_mem_edge_inDegree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V}
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v})
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ v ∈ e, 0 < (apexDigraph H).inDegree v := by
  rcases exists_isK4MinusAt_of_mem_edges_of_three_mul_lt hdeg he with ⟨a, x, y, z, hK, rfl⟩
  refine ⟨a, by simp, Digraph.inDegree_pos_iff.mpr ⟨x, y, z, hK⟩⟩

/-- Every finite `3`-uniform hypergraph `H` on at least `9` vertices satisfying the sharp integer
codegree bound `Fintype.card V < 3 * H.codegree {u, v}` for all distinct `u, v : V` admits a
homomorphism from the `3`-uniform tight cycle `tightCycle 3 10`. -/
theorem exists_isHom_tightCycle_ten_of_three_mul_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (hn : 9 ≤ Fintype.card V)
    (hdeg : ∀ u v : V, u ≠ v → Fintype.card V < 3 * H.codegree {u, v}) :
    ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ := by
  by_contra hno
  obtain ⟨e₁, he₁, e₂, he₂, hdisj⟩ := exists_disjoint_edges_of_three_mul_lt hn hdeg
  obtain ⟨v₁, hv₁_mem, hv₁_in⟩ := exists_mem_edge_inDegree_pos hdeg he₁
  obtain ⟨v₂, hv₂_mem, hv₂_in⟩ := exists_mem_edge_inDegree_pos hdeg he₂
  have hv₁₂ : v₁ ≠ v₂ := fun hEq ↦ disjoint_left.mp hdisj hv₁_mem (hEq ▸ hv₂_mem)
  have hvstar : ∃ v : V, 0 < (apexDigraph H).inDegree v ∧ 0 < (apexDigraph H).outDegree v := by
    by_cases hout₁ : 0 < (apexDigraph H).outDegree v₁
    · exact ⟨v₁, hv₁_in, hout₁⟩
    · refine ⟨v₂, hv₂_in, ?_⟩
      by_contra hout₂
      have hz₁ : (apexDigraph H).outDegree v₁ = 0 := by omega
      have hz₂ : (apexDigraph H).outDegree v₂ = 0 := by omega
      exact hv₁₂ (subsingleton_outDegree_eq_zero_of_three_mul_lt hno hdeg hz₁ hz₂)
  rcases hvstar with ⟨v, hvin, hvout⟩
  have hvB_gt := three_mul_baseGraph_degree_gt_of_outDegree_pos hno hdeg hvout
  have hvB : 0 < (baseGraph H).degree v := by omega
  have hvout_gt := three_mul_outDegree_gt_of_baseGraph_degree_pos hno hdeg hvB
  have hvin_gt := three_mul_inDegree_gt_of_inDegree_pos hno hdeg hvin
  have hpart := outDegree_add_inDegree_add_baseGraph_degree_of_three_mul_lt hno hdeg v
  omega

/-- Every finite `3`-uniform hypergraph `H` on at least `9` vertices whose `2`-element vertex
subsets all satisfy `(1 / 3 + ε) * |V| ≤ H.codegree S` (`0 < ε`) admits a homomorphism from the
`3`-uniform tight cycle `tightCycle 3 10`. -/
theorem exists_isHom_tightCycle_ten_of_codegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε : 0 < ε) (H : UniformHypergraph 3 V) (hn : 9 ≤ Fintype.card V)
    (hdeg : ∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) :
    ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ :=
  exists_isHom_tightCycle_ten_of_three_mul_lt H hn
    (fun _ _ huv ↦ three_mul_codegree_gt_of_codegree_ge hε hdeg huv)

end Endgame

end Papers.arxiv_2408_02588
