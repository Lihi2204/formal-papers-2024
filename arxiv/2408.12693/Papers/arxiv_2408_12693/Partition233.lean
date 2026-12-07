module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Neighborhoods

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# `(2, 3, 3)`-Mozhan Partitions for `9`-Vertex-Critical Graphs

Specialization of `SimpleGraph.MozhanPartition` to weight tuple `t233 = ![2, 3, 3]` for finite
`9`-vertex-critical simple graphs with maximum degree `9`, formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Weight tuple and partition types**:
   - `t233`, `t233_def`, `t233_zero`, `t233_one`, `t233_two`, `one_le_t233`, `sum_t233`,
     `t233_eq_two_iff`, `t233_eq_three_iff`, `t233_eq_three_of_ne_zero`.
   - `Partition233`, `ProperPartition233`, `exists_optimal_partition233`,
     `sum_partDegree_partition233`, `le_partDegree_partition233`, `partDegree_eq_of_isProper`.
2. **Vertex degrees and high/low dichotomy (`χ = Δ = 9`)**:
   - `isLowVertex_iff_degree_eq_eight`, `isHighVertex_iff_degree_eq_nine`,
     `isLowVertex_or_isHighVertex`, `degree_eq_eight_or_nine`,
     `not_isLowVertex_iff_degree_eq_nine`, `not_isHighVertex_iff_degree_eq_eight`.
3. **Active components, shared neighborhoods, cycle-swap invariant, and swapping API**:
   - `mem_partCompSet_of_mem_part_adj`, `partCompSet_clique_of_partDegree_eq_three`,
     `partCompSet_clique_of_isProper`, `partCompSet_oddCycle_of_partDegree_eq_two`,
     `partCompSet_oddCycle_of_isProper`, `adj_of_mem_cliquePart`.
   - `shared_neighborhoods233`, `adj_of_shared_neighborhoods`,
     `cycle_swap_shared_neighbors_invariant`.
   - `swap233`, `swap233_special`, `swap233_part_self`, `swap233_part_ne`,
     `swap233_isOptimal`, `swap233_isProper`, `swap233_partCompSet_self`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 ("Mozhan Partitions"): high/low degree characterization for $\chi = \Delta = 9$,
  active component structure for $(2, 3, 3)$-partitions, and shared-neighborhood adjacency.
- Sections 3 and 4: $(2, 3, 3)$-partition swapping wrappers and the cycle-part neighborhood
  invariant across partition sequences preserving $X^* \setminus \{v\}$.

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

public section

open scoped Finset

/-! ### 1. The Weight Tuple `(2, 3, 3)` and Partition Types -/

section WeightTuple

/-- The weight tuple `(2, 3, 3)` used in Mozhan partitions of `9`-vertex-critical graphs. -/
@[expose] def t233 : Fin 3 → ℕ := ![2, 3, 3]

/-- Definitional expansion of `t233`. -/
theorem t233_def : t233 = ![2, 3, 3] := rfl

@[simp]
theorem t233_zero : t233 0 = 2 := rfl

@[simp]
theorem t233_one : t233 1 = 3 := rfl

@[simp]
theorem t233_two : t233 2 = 3 := rfl

@[simp]
theorem one_le_t233 (i : Fin 3) : 1 ≤ t233 i := by
  fin_cases i <;> decide

@[simp]
theorem sum_t233 : 1 + ∑ i : Fin 3, t233 i = 9 := by
  decide

/-- An index `i : Fin 3` has `t233 i = 2` if and only if `i = 0`. -/
theorem t233_eq_two_iff {i : Fin 3} : t233 i = 2 ↔ i = 0 := by
  fin_cases i <;> decide

/-- An index `i : Fin 3` has `t233 i = 3` if and only if `i = 1` or `i = 2`. -/
theorem t233_eq_three_iff {i : Fin 3} : t233 i = 3 ↔ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

/-- Every nonzero index `i : Fin 3` has `t233 i = 3`. -/
theorem t233_eq_three_of_ne_zero {i : Fin 3} (hi : i ≠ 0) : t233 i = 3 := by
  fin_cases i <;> simp_all

/-- A `(2, 3, 3)`-Mozhan partition `(v, X₀, X₁, X₂)` of a simple graph `G`. -/
abbrev Partition233 {V : Type*} (G : SimpleGraph V) :=
  G.MozhanPartition t233

/-- A proper `(2, 3, 3)`-Mozhan partition of `G`: an optimal `(2, 3, 3)`-partition whose special
vertex is low. -/
abbrev ProperPartition233 {V : Type*} (G : SimpleGraph V) :=
  { P : Partition233 G // P.IsProper }

/-- Every `9`-vertex-critical graph admits an optimal `(2, 3, 3)`-partition. -/
theorem exists_optimal_partition233 {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) :
    ∃ P : Partition233 G, P.IsOptimal :=
  SimpleGraph.exists_optimal_mozhanPartition hG one_le_t233 sum_t233

/-- Across any `(2, 3, 3)`-partition `P` of a finite graph `G`, the three part degrees of
`P.special` sum to `G.degree P.special`. -/
theorem sum_partDegree_partition233 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : Partition233 G) :
    G.partDegree P.special (P.part 0) + G.partDegree P.special (P.part 1) +
      G.partDegree P.special (P.part 2) = G.degree P.special := by
  have hsum := P.sum_partDegree_eq_degree
  simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- In any `(2, 3, 3)`-partition `P` of a finite `9`-vertex-critical graph `G`, `P.special` has at
least `t233 i` neighbors in `P.part i`. -/
theorem le_partDegree_partition233 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (i : Fin 3) :
    t233 i ≤ G.partDegree P.special (P.part i) :=
  P.le_partDegree hG one_le_t233 sum_t233 i

/-- In any proper `(2, 3, 3)`-partition `P` of a finite `9`-vertex-critical graph `G`, `P.special`
has exactly `t233 i` neighbors in `P.part i`. -/
theorem partDegree_eq_of_isProper {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper) (i : Fin 3) :
    G.partDegree P.special (P.part i) = t233 i :=
  P.main_mozhan_lemma_two hG one_le_t233 sum_t233 hP.isLowVertex i

end WeightTuple

/-! ### 2. Vertex Degrees and High/Low Dichotomy for `χ = Δ = 9` -/

section DegreeDichotomy

/-- In a finite `9`-vertex-critical graph, a vertex is low if and only if its degree is `8`. -/
theorem isLowVertex_iff_degree_eq_eight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) {u : V} :
    G.IsLowVertex u ↔ G.degree u = 8 := by
  refine ⟨fun hu ↦ hG.degree_eq_sub_one_of_isLowVertex hu, fun hdeg ↦ ?_⟩
  rw [SimpleGraph.isLowVertex_iff_degree_lt_chromaticNumber, hG.chromaticNumber_eq, hdeg]
  decide

/-- In a finite `9`-vertex-critical graph with maximum degree `9`, a vertex is high if and only
if its degree is `9`. -/
theorem isHighVertex_iff_degree_eq_nine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9) {u : V} :
    G.IsHighVertex u ↔ G.degree u = 9 := by
  refine ⟨fun hu ↦ hG.degree_eq_of_isHighVertex_of_maxDegree_eq hΔ hu, fun hdeg ↦ ?_⟩
  rw [SimpleGraph.isHighVertex_iff_chromaticNumber_le_degree, hG.chromaticNumber_eq, hdeg]

/-- Every vertex in any graph is either low or high. -/
theorem isLowVertex_or_isHighVertex {V : Type*} (G : SimpleGraph V) (u : V) :
    G.IsLowVertex u ∨ G.IsHighVertex u :=
  (em (G.IsLowVertex u)).imp_right SimpleGraph.not_isLowVertex_iff_isHighVertex.mp

/-- Every vertex of a finite `9`-vertex-critical graph with maximum degree `9` has degree `8`
or `9`. -/
theorem degree_eq_eight_or_nine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9) (u : V) :
    G.degree u = 8 ∨ G.degree u = 9 :=
  (isLowVertex_or_isHighVertex G u).imp
    (isLowVertex_iff_degree_eq_eight hG).mp
    (isHighVertex_iff_degree_eq_nine hG hΔ).mp

/-- In a finite `9`-vertex-critical graph with maximum degree `9`, a vertex fails to be low if and
only if its degree is `9`. -/
theorem not_isLowVertex_iff_degree_eq_nine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9) {u : V} :
    ¬ G.IsLowVertex u ↔ G.degree u = 9 :=
  SimpleGraph.not_isLowVertex_iff_isHighVertex.trans (isHighVertex_iff_degree_eq_nine hG hΔ)

/-- In a finite `9`-vertex-critical graph, a vertex fails to be high if and only if its degree
is `8`. -/
theorem not_isHighVertex_iff_degree_eq_eight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) {u : V} :
    ¬ G.IsHighVertex u ↔ G.degree u = 8 :=
  SimpleGraph.not_isHighVertex_iff_isLowVertex.trans (isLowVertex_iff_degree_eq_eight hG)

end DegreeDichotomy

/-! ### 3. Active Components, Shared Neighborhoods, and Cycle-Swap Invariant -/

section ActiveComponents

/-- Any neighbor `u` of `P.special` lying in `P.part j` belongs to `P.partCompSet j \ {P.special}`.
-/
theorem mem_partCompSet_of_mem_part_adj {V : Type*} {G : SimpleGraph V}
    (P : Partition233 G) {j : Fin 3} {u : V} (hu : u ∈ P.part j)
    (hadj : G.Adj P.special u) :
    u ∈ P.partCompSet j \ {P.special} :=
  ⟨P.mem_partCompSet_of_adj j (P.special_mem_partCompSet j)
      (Set.mem_insert_of_mem P.special hu) hadj,
    hadj.ne'⟩

/-- If `P : Partition233 G` is optimal, `t233 j = 3`, and `G.partDegree P.special (P.part j) = 3`,
then `P.partCompSet j` is a `4`-clique `{P.special, u₁, u₂, u₃}` whose non-special vertices are
precisely the three neighbors of `P.special` in `P.part j`. -/
theorem partCompSet_clique_of_partDegree_eq_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexCritical 9) (P : Partition233 G)
    (hopt : P.IsOptimal) (j : Fin 3) (hj : t233 j = 3)
    (hdeg : G.partDegree P.special (P.part j) = 3) :
    ∃ u₁ u₂ u₃ : V,
      [P.special, u₁, u₂, u₃].Nodup ∧
      P.partCompSet j = {P.special, u₁, u₂, u₃} ∧
      P.partCompSet j \ {P.special} = {u₁, u₂, u₃} ∧
      G.neighborSet P.special ∩ P.part j = {u₁, u₂, u₃} ∧
      G.IsClique {P.special, u₁, u₂, u₃} := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hcl, hcard⟩ | ⟨ht2, _⟩ :=
    P.main_mozhan_lemma_three hG one_le_t233 sum_t233 hopt j (hdeg.trans hj.symm)
  · have hcard4 : (P.partCompSet j).ncard = 4 := by omega
    let S : Set V := P.partCompSet j \ {P.special}
    have hins : insert P.special S = P.partCompSet j := by
      ext w
      simp only [S, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hw, _⟩)
        · exact P.special_mem_partCompSet j
        · exact hw
      · intro hw
        by_cases hwv : w = P.special
        · exact Or.inl hwv
        · exact Or.inr ⟨hw, hwv⟩
    have hnot : P.special ∉ S := fun h ↦ h.2 rfl
    have hS_ncard : S.ncard = 3 := by
      have hnc := Set.ncard_insert_of_notMem hnot (Set.toFinite S)
      rw [hins, hcard4] at hnc
      omega
    have hF_card : #S.toFinset = 3 := by
      have h1 : S.ncard = #S.toFinset := by simp
      omega
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hF_eq⟩ := Finset.card_eq_three.mp hF_card
    have hS_eq : S = {u₁, u₂, u₃} := by
      ext w
      rw [← Set.mem_toFinset, hF_eq]
      simp
    have hsp_ne : P.special ≠ u₁ ∧ P.special ≠ u₂ ∧ P.special ≠ u₃ := by
      have hmem : P.special ∉ ({u₁, u₂, u₃} : Set V) := hS_eq ▸ hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
    have hnodup : [P.special, u₁, u₂, u₃].Nodup := by
      simp [hsp_ne.1, hsp_ne.2.1, hsp_ne.2.2, h12, h13, h23]
    have hcomp_eq : P.partCompSet j = {P.special, u₁, u₂, u₃} := by
      rw [← hins, hS_eq]
    have hnbr_sub : G.neighborSet P.special ∩ P.part j ⊆ S := fun w ⟨hvw, hw_part⟩ ↦
      mem_partCompSet_of_mem_part_adj P hw_part hvw
    have hnbr_eq_S : G.neighborSet P.special ∩ P.part j = S :=
      Set.eq_of_subset_of_ncard_le hnbr_sub
        (by rw [← SimpleGraph.partDegree_def, hdeg, hS_ncard]) (Set.toFinite S)
    have hnbr_eq : G.neighborSet P.special ∩ P.part j = {u₁, u₂, u₃} :=
      hnbr_eq_S.trans hS_eq
    have hcl' : G.IsClique {P.special, u₁, u₂, u₃} := hcomp_eq ▸ hcl
    exact ⟨u₁, u₂, u₃, hnodup, hcomp_eq, hS_eq, hnbr_eq, hcl'⟩
  · omega

/-- In a proper `(2, 3, 3)`-partition `P`, if `t233 j = 3` then `P.partCompSet j` is a `4`-clique
`{P.special, u₁, u₂, u₃}` whose non-special vertices are the neighbors of `P.special` in
`P.part j`. -/
theorem partCompSet_clique_of_isProper {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexCritical 9) (P : Partition233 G)
    (hP : P.IsProper) (j : Fin 3) (hj : t233 j = 3) :
    ∃ u₁ u₂ u₃ : V,
      [P.special, u₁, u₂, u₃].Nodup ∧
      P.partCompSet j = {P.special, u₁, u₂, u₃} ∧
      P.partCompSet j \ {P.special} = {u₁, u₂, u₃} ∧
      G.neighborSet P.special ∩ P.part j = {u₁, u₂, u₃} ∧
      G.IsClique {P.special, u₁, u₂, u₃} :=
  partCompSet_clique_of_partDegree_eq_three hG P hP.isOptimal j hj
    ((partDegree_eq_of_isProper hG P hP j).trans hj)

/-- If `P : Partition233 G` is optimal and `G.partDegree P.special (P.part 0) = 2`, then
`P.partCompSet 0` is the vertex set of an induced odd cycle `C_{2m+3}` in `G` on which `P.special`
occupies index `1` with neighbors `x₁ = e 0` and `x₂ = e 2` forming `N(P.special) ∩ P.part 0`. -/
theorem partCompSet_oddCycle_of_partDegree_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexCritical 9) (P : Partition233 G)
    (hopt : P.IsOptimal) (hdeg : G.partDegree P.special (P.part 0) = 2) :
    ∃ x₁ x₂ : V, ∃ m : ℕ, ∃ e : SimpleGraph.cycleGraph (2 * m + 3) ↪g G,
      x₁ ≠ x₂ ∧ x₁ ≠ P.special ∧ x₂ ≠ P.special ∧
      e 0 = x₁ ∧ e 1 = P.special ∧ e 2 = x₂ ∧
      Set.range e = P.partCompSet 0 ∧
      G.neighborSet P.special ∩ P.part 0 = {x₁, x₂} := by
  have := Fintype.ofFinite V
  classical
  have hex : ∃ m : ℕ, Nonempty (SimpleGraph.cycleGraph (2 * m + 3) ≃g P.partComp 0) := by
    rcases P.main_mozhan_lemma_three hG one_le_t233 sum_t233 hopt 0
        (hdeg.trans t233_zero.symm) with
      ⟨hcl, hcard⟩ | ⟨_, m, hm⟩
    · have hcard3 : Fintype.card (P.partCompSet 0) = 3 := by
        have h1 : #(P.partCompSet 0).toFinset = (P.partCompSet 0).ncard := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        have h2 := Set.toFinset_card (P.partCompSet 0)
        have h3 : t233 0 = 2 := t233_zero
        omega
      let eqv : Fin (2 * 0 + 3) ≃ P.partCompSet 0 :=
        Fintype.equivOfCardEq (by simp [hcard3])
      refine ⟨0, ⟨{ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
      change (P.partComp 0).Adj (eqv a) (eqv b) ↔ (SimpleGraph.cycleGraph 3).Adj a b
      rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]
      exact ⟨fun hab heq ↦ (P.partComp 0).loopless.irrefl _ (heq ▸ hab),
        fun hab ↦ hcl (eqv a).2 (eqv b).2 (fun h ↦ hab (eqv.injective (Subtype.ext h)))⟩
    · exact ⟨m, hm⟩
  obtain ⟨m, ⟨iso⟩⟩ := hex
  let n := 2 * m + 3
  let k₀ : Fin n := iso.symm ⟨P.special, P.special_mem_partCompSet 0⟩
  let rot : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n :=
    { toEquiv := Equiv.addRight (k₀ - 1)
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.cycleGraph n).Adj (a + (k₀ - 1)) (b + (k₀ - 1)) ↔
          (SimpleGraph.cycleGraph n).Adj a b
        rw [SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj,
          add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] }
  let iso' : SimpleGraph.cycleGraph n ≃g P.partComp 0 := rot.trans iso
  let e : SimpleGraph.cycleGraph n ↪g G :=
    (SimpleGraph.Embedding.induce (P.partCompSet 0)).comp iso'.toEmbedding
  have he1 : e 1 = P.special := by
    have hrot1 : rot 1 = k₀ := add_sub_cancel 1 k₀
    change (iso (rot 1)).1 = P.special
    rw [hrot1]
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨P.special, P.special_mem_partCompSet 0⟩)
  let x₁ : V := e 0
  let x₂ : V := e 2
  have hval1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval2 : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, hval1] at hv
    omega
  have h02 : (0 : Fin n) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, hval2] at hv
    omega
  have h12 : (1 : Fin n) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hval1, hval2] at hv
    omega
  have hx12 : x₁ ≠ x₂ := fun h ↦ h02 (e.injective h)
  have hx1s : x₁ ≠ P.special := fun h ↦ h01 (e.injective (h.trans he1.symm))
  have hx2s : x₂ ≠ P.special := fun h ↦ h12 (e.injective (he1.trans h.symm))
  have hrange : Set.range e = P.partCompSet 0 := by
    ext u
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (iso' i).2
    · intro hu
      exact ⟨iso'.symm ⟨u, hu⟩, congrArg Subtype.val (iso'.apply_symm_apply ⟨u, hu⟩)⟩
  have hadj10 : (SimpleGraph.cycleGraph n).Adj 1 0 :=
    SimpleGraph.cycleGraph_adj.mpr (Or.inl (sub_zero 1))
  have hadj12 : (SimpleGraph.cycleGraph n).Adj 1 2 := by
    have hle : (1 : Fin n) ≤ 2 := Fin.mk_le_mk.mpr (by
      change 1 % n ≤ 2 % n
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega)
    refine SimpleGraph.cycleGraph_adj.mpr (Or.inr (Fin.ext ?_))
    rw [Fin.sub_val_of_le hle, hval2, hval1]
  have hsx1 : G.Adj P.special x₁ := he1 ▸ e.map_adj_iff.mpr hadj10
  have hsx2 : G.Adj P.special x₂ := he1 ▸ e.map_adj_iff.mpr hadj12
  have hx1_part : x₁ ∈ P.part 0 :=
    P.mem_part_of_mem_partCompSet_ne 0 (hrange ▸ ⟨0, rfl⟩) hx1s
  have hx2_part : x₂ ∈ P.part 0 :=
    P.mem_part_of_mem_partCompSet_ne 0 (hrange ▸ ⟨2, rfl⟩) hx2s
  have hsub_nbr : ({x₁, x₂} : Set V) ⊆ G.neighborSet P.special ∩ P.part 0 := by
    rintro u (rfl | rfl)
    · exact ⟨hsx1, hx1_part⟩
    · exact ⟨hsx2, hx2_part⟩
  have hnbr_eq : G.neighborSet P.special ∩ P.part 0 = {x₁, x₂} := by
    refine (Set.eq_of_subset_of_ncard_le hsub_nbr ?_ (Set.toFinite _)).symm
    rw [← SimpleGraph.partDegree_def, hdeg, Set.ncard_pair hx12]
  exact ⟨x₁, x₂, m, e, hx12, hx1s, hx2s, rfl, he1, rfl, hrange, hnbr_eq⟩

/-- In a proper `(2, 3, 3)`-partition `P`, `P.partCompSet 0` is the vertex set of an induced odd
cycle `C_{2m+3}` in `G` with `e 1 = P.special` and `N(P.special) ∩ P.part 0 = {e 0, e 2}`. -/
theorem partCompSet_oddCycle_of_isProper {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper) :
    ∃ x₁ x₂ : V, ∃ m : ℕ, ∃ e : SimpleGraph.cycleGraph (2 * m + 3) ↪g G,
      x₁ ≠ x₂ ∧ x₁ ≠ P.special ∧ x₂ ≠ P.special ∧
      e 0 = x₁ ∧ e 1 = P.special ∧ e 2 = x₂ ∧
      Set.range e = P.partCompSet 0 ∧
      G.neighborSet P.special ∩ P.part 0 = {x₁, x₂} :=
  partCompSet_oddCycle_of_partDegree_eq_two hG P hP.isOptimal
    ((partDegree_eq_of_isProper hG P hP 0).trans t233_zero)

/-- Distinct neighbors `u, w` of `P.special` in a clique part `P.part j` (`t233 j = 3`) of a
proper `(2, 3, 3)`-partition are adjacent in `G`. -/
theorem adj_of_mem_cliquePart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : t233 j = 3) {u w : V} (hu : u ∈ P.part j) (hw : w ∈ P.part j)
    (huw : u ≠ w) (hsu : G.Adj P.special u) (hsw : G.Adj P.special w) :
    G.Adj u w := by
  have hdeg : G.partDegree P.special (P.part j) = 3 :=
    (partDegree_eq_of_isProper hG P hP j).trans hj
  obtain ⟨hcl, _⟩ | ⟨ht2, _⟩ :=
    P.main_mozhan_lemma_three hG one_le_t233 sum_t233 hP.isOptimal j (hdeg.trans hj.symm)
  · have hu_comp : u ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hu hsu).1
    have hw_comp : w ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hw hsw).1
    exact hcl hu_comp hw_comp huw
  · omega

/-- Shared neighborhoods for proper `(2, 3, 3)`-partitions: if `y ∈ P.partCompSet i \ {P.special}`
is low and adjacent to `z ∈ P.partCompSet j \ {P.special}` (`i ≠ j`), then `P.special` and `y`
have the same neighbors in `P.part j`. -/
theorem shared_neighborhoods233 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {i j : Fin 3} (hij : i ≠ j) {y z : V}
    (hy : y ∈ P.partCompSet i \ {P.special}) (hy_low : G.IsLowVertex y)
    (hz : z ∈ P.partCompSet j \ {P.special}) (hyz : G.Adj y z) :
    G.neighborSet P.special ∩ P.part j = G.neighborSet y ∩ P.part j :=
  P.shared_neighborhoods hG one_le_t233 sum_t233 hP hij hy hy_low hz hyz

/-- Adjacency transfer via shared neighborhoods: if `P : Partition233 G` is proper, `i ≠ j`,
`y ∈ P.partCompSet i \ {P.special}` is low, `y` is adjacent to `z ∈ P.partCompSet j \ {P.special}`,
and `w ∈ P.part j` is adjacent to `P.special`, then `y` is adjacent to `w`. -/
theorem adj_of_shared_neighborhoods {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {i j : Fin 3} (hij : i ≠ j) {y z w : V}
    (hy : y ∈ P.partCompSet i \ {P.special}) (hy_low : G.IsLowVertex y)
    (hz : z ∈ P.partCompSet j \ {P.special}) (hyz : G.Adj y z)
    (hw : w ∈ P.part j) (hsw : G.Adj P.special w) :
    G.Adj y w := by
  have hshared := shared_neighborhoods233 hG P hP hij hy hy_low hz hyz
  have hmem : w ∈ G.neighborSet P.special ∩ P.part j := ⟨hsw, hw⟩
  rw [hshared] at hmem
  exact hmem.1

private lemma partComp_zero_degree_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (P : Partition233 G)
    (hP : P.IsProper) [Fintype (P.partCompSet 0)] (x : P.partCompSet 0) :
    (P.partComp 0).degree x = 2 := by
  have hdegP : G.partDegree P.special (P.part 0) = t233 0 :=
    partDegree_eq_of_isProper hG P hP 0
  rcases P.main_mozhan_lemma_three hG one_le_t233 sum_t233 hP.isOptimal 0 hdegP with
    ⟨hcl, hcard⟩ | ⟨_, m, ⟨e⟩⟩
  · rw [← (P.partComp 0).card_neighborSet_eq_degree x]
    classical
    let e_nbr : (P.partComp 0).neighborSet x ≃ { y : P.partCompSet 0 // y ≠ x } :=
      { toFun := fun ⟨y, hxy⟩ ↦ ⟨y, fun heq ↦ (P.partComp 0).loopless.irrefl x (heq ▸ hxy)⟩
        invFun := fun ⟨y, hyx⟩ ↦ ⟨y, hcl x.2 y.2 (fun h ↦ hyx (Subtype.ext h.symm))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard_fintype : Fintype.card (P.partCompSet 0) = 3 := by
      have h1 : (P.partCompSet 0).ncard = (Set.univ : Set (P.partCompSet 0)).ncard := by
        rw [← Set.ncard_image_of_injective (Set.univ : Set (P.partCompSet 0))
          Subtype.val_injective, Set.image_univ, Subtype.range_coe]
      have h2 : (Set.univ : Set (P.partCompSet 0)).ncard = Fintype.card (P.partCompSet 0) := by
        rw [← Finset.coe_univ, Set.ncard_coe_finset, Finset.card_univ]
      have h3 : t233 0 = 2 := t233_zero
      omega
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun y : P.partCompSet 0 ↦ y = x))
    rw [Fintype.card_sum, Fintype.card_unique, hcard_fintype] at hsum
    change 1 + Fintype.card { y : P.partCompSet 0 // y ≠ x } = 3 at hsum
    rw [Fintype.card_congr e_nbr]
    omega
  · obtain ⟨i, rfl⟩ := e.surjective x
    rw [e.degree_eq i]
    exact SimpleGraph.cycleGraph_degree_three_le

private lemma adj_special_iff_induce_sdiff_degree_eq_one {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : Partition233 G) (S₀ : Set V)
    (hS₀ : S₀ = P.partCompSet 0 \ {P.special})
    [Fintype (P.partCompSet 0)] [Fintype S₀]
    {w : V} (hw : w ∈ S₀)
    (hdeg2 : (P.partComp 0).degree ⟨w, (hS₀ ▸ hw).1⟩ = 2) :
    G.Adj P.special w ↔ (G.induce S₀).degree ⟨w, hw⟩ = 1 := by
  have mem_of_S₀ : ∀ {u : V}, u ∈ S₀ → u ∈ P.partCompSet 0 ∧ u ≠ P.special := fun {u} hu ↦ by
    rw [hS₀] at hu
    exact hu
  have mem_S₀_of : ∀ {u : V}, u ∈ P.partCompSet 0 → u ≠ P.special → u ∈ S₀ :=
    fun {u} h1 h2 ↦ by rw [hS₀]; exact ⟨h1, h2⟩
  let w₀ : P.partCompSet 0 := ⟨w, (mem_of_S₀ hw).1⟩
  let wS : S₀ := ⟨w, hw⟩
  let v₀ : P.partCompSet 0 := ⟨P.special, P.special_mem_partCompSet 0⟩
  have hdeg_w0 : (P.partComp 0).degree w₀ = 2 := hdeg2
  rw [← (P.partComp 0).card_neighborSet_eq_degree w₀] at hdeg_w0
  change G.Adj P.special w ↔ (G.induce S₀).degree wS = 1
  rw [← (G.induce S₀).card_neighborSet_eq_degree wS]
  by_cases hadj : G.Adj P.special w
  · classical
    let e : (P.partComp 0).neighborSet w₀ ≃ Option ((G.induce S₀).neighborSet wS) :=
      { toFun := fun ⟨⟨u, hu⟩, hwu⟩ ↦
          if huv : u = P.special then none
          else some ⟨⟨u, mem_S₀_of hu huv⟩, hwu⟩
        invFun := fun o ↦ match o with
          | none => ⟨v₀, hadj.symm⟩
          | some ⟨⟨z, hz⟩, hwz⟩ => ⟨⟨z, (mem_of_S₀ hz).1⟩, hwz⟩
        left_inv := fun ⟨⟨u, hu⟩, hwu⟩ ↦ by
          by_cases huv : u = P.special
          · subst huv; simp [v₀]
          · simp [huv]
        right_inv := fun o ↦ by
          rcases o with _ | ⟨⟨z, hz⟩, hwz⟩
          · simp [v₀]
          · simp [(mem_of_S₀ hz).2] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_option] at hcard
    exact iff_of_true hadj (by omega)
  · let e : (P.partComp 0).neighborSet w₀ ≃ (G.induce S₀).neighborSet wS :=
      { toFun := fun ⟨⟨u, hu⟩, hwu⟩ ↦
          ⟨⟨u, mem_S₀_of hu (fun h ↦ hadj (h ▸ hwu.symm))⟩, hwu⟩
        invFun := fun ⟨⟨z, hz⟩, hwz⟩ ↦ ⟨⟨z, (mem_of_S₀ hz).1⟩, hwz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard := Fintype.card_congr e
    exact iff_of_false hadj (by omega)

/-- Cycle-swap shared-neighbors invariant: if two proper `(2, 3, 3)`-partitions `P` and `Q` of `G`
have the same deleted cycle-component set `S₀ = P.partCompSet 0 \ {P.special} =
Q.partCompSet 0 \ {Q.special}`, then `P.special` and `Q.special` are adjacent to the exact same
vertices of `S₀`. -/
theorem cycle_swap_shared_neighbors_invariant {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P Q : Partition233 G) (hP : P.IsProper) (hQ : Q.IsProper)
    (S₀ : Set V) (hSP : S₀ = P.partCompSet 0 \ {P.special})
    (hSQ : S₀ = Q.partCompSet 0 \ {Q.special}) {w : V} (hw : w ∈ S₀) :
    G.Adj P.special w ↔ G.Adj Q.special w := by
  have := Fintype.ofFinite V
  classical
  have hP2 : (P.partComp 0).degree ⟨w, (hSP ▸ hw).1⟩ = 2 :=
    partComp_zero_degree_eq_two hG P hP _
  have hQ2 : (Q.partComp 0).degree ⟨w, (hSQ ▸ hw).1⟩ = 2 :=
    partComp_zero_degree_eq_two hG Q hQ _
  exact (adj_special_iff_induce_sdiff_degree_eq_one P S₀ hSP hw hP2).trans
    (adj_special_iff_induce_sdiff_degree_eq_one Q S₀ hSQ hw hQ2).symm

/-- Swap `P.special` with `y ∈ P.partCompSet j \ {P.special}` in an optimal `(2, 3, 3)`-partition
when `G.partDegree P.special (P.part j) = t233 j`. -/
@[expose] noncomputable def swap233 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) : Partition233 G :=
  P.swapOfPartComp hG one_le_t233 sum_t233 hopt j hdeg hy

@[simp]
theorem swap233_special {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) :
    (swap233 hG P hopt j hdeg hy).special = y := rfl

@[simp]
theorem swap233_part_self {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) :
    (swap233 hG P hopt j hdeg hy).part j = insert P.special (P.part j \ {y}) :=
  P.swapOfPartComp_part_self hG one_le_t233 sum_t233 hopt j hdeg hy

@[simp]
theorem swap233_part_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) {i : Fin 3} (hij : i ≠ j) :
    (swap233 hG P hopt j hdeg hy).part i = P.part i :=
  P.swapOfPartComp_part_ne hG one_le_t233 sum_t233 hopt j hdeg hy hij

/-- Swapping via `swap233` preserves optimality. -/
theorem swap233_isOptimal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) :
    (swap233 hG P hopt j hdeg hy).IsOptimal :=
  P.swapOfPartComp_isOptimal hG one_le_t233 sum_t233 hopt j hdeg hy

/-- Swapping `P.special` with a low vertex `y ∈ P.partCompSet j \ {P.special}` in a proper
`(2, 3, 3)`-partition yields a proper `(2, 3, 3)`-partition. -/
theorem swap233_isProper {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    (j : Fin 3) {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) (hy_low : G.IsLowVertex y) :
    (swap233 hG P hP.isOptimal j (partDegree_eq_of_isProper hG P hP j) hy).IsProper :=
  P.swapping_is_proper hG one_le_t233 sum_t233 hP j hy hy_low

/-- Swapping `P.special` with `y ∈ P.partCompSet j \ {P.special}` preserves the vertex set
`P.partCompSet j` of the `j`-th active component. -/
theorem swap233_partCompSet_self {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special}) :
    (swap233 hG P hopt j hdeg hy).partCompSet j = P.partCompSet j := by
  let P' := swap233 hG P hopt j hdeg hy
  have hy_part : y ∈ P.part j := P.sdiff_singleton_partCompSet_subset j hy
  have hU_eq : insert P'.special (P'.part j) = insert P.special (P.part j) := by
    rw [swap233_special, swap233_part_self]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨hw, _⟩)
      · exact Or.inr hy_part
      · exact Or.inl rfl
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact Or.inr (Or.inl rfl)
      · by_cases hwy : w = y
        · exact Or.inl hwy
        · exact Or.inr (Or.inr ⟨hw, hwy⟩)
  let fLR : G.induce (insert P'.special (P'.part j)) →g
      G.induce (insert P.special (P.part j)) :=
    { toFun := fun x ↦ ⟨x.1, hU_eq ▸ x.2⟩, map_rel' := id }
  let fRL : G.induce (insert P.special (P.part j)) →g
      G.induce (insert P'.special (P'.part j)) :=
    { toFun := fun x ↦ ⟨x.1, hU_eq.symm ▸ x.2⟩, map_rel' := id }
  obtain ⟨hy_ins, hreach_sy⟩ := (P.mem_partCompSet_iff j).mp hy.1
  have hreach_ys' : (G.induce (insert P'.special (P'.part j))).Reachable
      ⟨P'.special, Set.mem_insert _ _⟩ ⟨P.special, hU_eq.symm ▸ Set.mem_insert _ _⟩ :=
    ⟨hreach_sy.symm.some.map fRL⟩
  ext w
  rw [P'.mem_partCompSet_iff j, P.mem_partCompSet_iff j]
  constructor
  · rintro ⟨hw', ⟨q'⟩⟩
    exact ⟨hU_eq ▸ hw', hreach_sy.trans ⟨q'.map fLR⟩⟩
  · rintro ⟨hw, ⟨q⟩⟩
    exact ⟨hU_eq.symm ▸ hw, hreach_ys'.trans ⟨q.map fRL⟩⟩

end ActiveComponents

end

end Papers.arxiv_2408_12693
