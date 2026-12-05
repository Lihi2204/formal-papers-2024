module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, and Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2024-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tripartitions, Oriented Degrees, Triangle Counts, and Equipartite Containment

Foundational definitions and algebraic/combinatorial APIs for balanced tripartite graphs
$G = G_3(n)$, cyclic orientation of vertex classes over `ZMod 3`, relative and oriented degrees,
minimum out-, in-, and partial degrees, orientation reversal and cyclic index shifts, balanced
vertex deletion, per-edge triangle multiplicities $T_G(xy)$, the extremal triangle count $f(n, t)$
(`minTrianglesBalancedTripartite`), triangle-heavy oriented neighborhoods
$\widetilde{D}^{\pm}_{G, \alpha}(v)$, and $K_3(s)$ (`SimpleGraph.completeEquipartiteGraph 3 s`)
containment in Lean with standard axioms.

## Main declarations

- **Cyclic `ZMod 6 →+* ZMod 3` projection**:
  `modThreeOfSix`, `modThreeOfSix_add_three`,
  `modThreeOfSix_sub_three`, `modThreeOfSix_add_four`,
  `modThreeOfSix_sub_four`, `two_sub_modThreeOfSix_two_sub`.
- **Tripartitions and balanced tripartite graphs**:
  `IsTripartiteWith`, `IsBalancedTripartiteWith`,
  `IsBalancedTripartite`, `equipartiteTripartition`,
  `isBalancedTripartiteWith_completeEquipartiteGraph_three`,
  `le_completeEquipartiteGraph_three_iff`, `IsBalancedTripartite.congr`,
  `IsBalancedTripartiteWith.exists_iso_le_completeEquipartiteGraph`.
- **Relative degrees, oriented neighborhoods/degrees, and minimum partial degree**:
  `degreeIn`, `sum_degreeIn_eq_sum_degreeIn_symm`,
  `sub_degreeIn_mono`, `sub_le_degreeIn_of_subset`,
  `outNeighbors`, `inNeighbors`, `outDegree`,
  `inDegree`, `minOutDegree`, `minInDegree`,
  `minPartialDegree`, `IsTripartiteWith.minPartialDegree_eq_min`.
- **Orientation reversal, cyclic shift, and balanced vertex deletion**:
  `reverseTripartition`, `shiftTripartition`, `deletedVerts`,
  `inducedTripartition`, `IsBalancedTripartiteWith.induce_deletedVerts`,
  `outDegree_sub_le_outDegree_induce_deletedVerts`,
  `inDegree_sub_le_inDegree_induce_deletedVerts`.
- **Triangle counts, extremal triangle function, heavy neighbors, and $K_3(s)$ containment**:
  `edgeTriangleCount`, `IsTripartiteWith.card_cliqueFinset_three`,
  `card_cliqueFinset_three_completeEquipartiteGraph_three`,
  `minTrianglesBalancedTripartite`,
  `minTrianglesBalancedTripartite_le_of_isBalancedTripartite`,
  `le_minTrianglesBalancedTripartite_iff`,
  `heavyOutNeighbors`, `heavyInNeighbors`,
  `completeEquipartiteGraph_three_isContained_of_parts`,
  `completeEquipartiteGraph_three_isContained_iff_of_isTripartiteWith`.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Section 1 & Section 1.1 (Notation): balanced tripartite graphs $G_3(n)$, complete tripartite
  graphs $K_3(s)$, minimum partial degree $\min_{i, v \notin V_i} d_G(v, V_i)$, extremal triangle
  function $f(n, t)$ (`minTrianglesBalancedTripartite`), oriented neighborhoods
  $N_G^\pm(v)$, degrees $d_G^\pm(v)$, $\delta^\pm(G)$, relative degree $d_G(v, W)$, and edge
  triangle count $T_G(xy)$ (`edgeTriangleCount`).
- Appendix `\label{Sec:Appendix A}`: cyclic `ZMod 6` to `ZMod 3` index reduction
  (`modThreeOfSix`), orientation reversal (`reverseTripartition`),
  vertex-class deletion (`deletedVerts`, `inducedTripartition`), and
  triangle-heavy oriented neighborhoods $\widetilde{D}^\pm_{G, \alpha}(v)$
  (`heavyOutNeighbors`, `heavyInNeighbors`).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2411_19773

open SimpleGraph

/-! ### 1. Cyclic `ZMod 6 →+* ZMod 3` Projection -/

section ModThreeOfSix

/-- Canonical ring homomorphism projecting `ZMod 6` onto `ZMod 3`, relating `ZMod 6`-indexed
six-cycle blow-up classes to `ZMod 3`-indexed tripartition classes. -/
def modThreeOfSix : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
theorem modThreeOfSix_def : modThreeOfSix = ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) := rfl

@[simp, grind =] theorem modThreeOfSix_two : modThreeOfSix 2 = 2 := by decide
@[simp, grind =] theorem modThreeOfSix_three : modThreeOfSix 3 = 0 := by decide
@[simp, grind =] theorem modThreeOfSix_four : modThreeOfSix 4 = 1 := by decide
@[simp, grind =] theorem modThreeOfSix_five : modThreeOfSix 5 = 2 := by decide
@[simp, grind =] theorem modThreeOfSix_add_three (i : ZMod 6) :
    modThreeOfSix (i + 3) = modThreeOfSix i := by decide +revert
@[simp, grind =] theorem modThreeOfSix_sub_three (i : ZMod 6) :
    modThreeOfSix (i - 3) = modThreeOfSix i := by decide +revert
@[simp, grind =] theorem modThreeOfSix_add_four (i : ZMod 6) :
    modThreeOfSix (i + 4) = modThreeOfSix (i + 1) := by decide +revert
@[simp, grind =] theorem modThreeOfSix_sub_four (i : ZMod 6) :
    modThreeOfSix (i - 4) = modThreeOfSix (i - 1) := by decide +revert
/-- Involution identity for `2 - modThreeOfSix (2 - i)` modulo `3` and `6`. -/
@[grind =] theorem two_sub_modThreeOfSix_two_sub (i : ZMod 6) :
    2 - modThreeOfSix (2 - i) = modThreeOfSix i := by decide +revert

theorem modThreeOfSix_add_one (i : ZMod 6) :
    modThreeOfSix (i + 1) = modThreeOfSix i + 1 := by decide +revert
theorem modThreeOfSix_sub_one (i : ZMod 6) :
    modThreeOfSix (i - 1) = modThreeOfSix i - 1 := by decide +revert
theorem modThreeOfSix_add_two (i : ZMod 6) :
    modThreeOfSix (i + 2) = modThreeOfSix i - 1 := by decide +revert
theorem modThreeOfSix_sub_two (i : ZMod 6) :
    modThreeOfSix (i - 2) = modThreeOfSix i + 1 := by decide +revert
theorem modThreeOfSix_two_sub (i : ZMod 6) :
    modThreeOfSix (2 - i) = 2 - modThreeOfSix i := by decide +revert

end ModThreeOfSix

/-! ### 2. Tripartitions and Balanced Tripartite Graphs -/

section Tripartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `IsTripartiteWith G P` states that `P : ZMod 3 → Finset V` partitions `Finset.univ` into three
pairwise disjoint finite vertex classes each of which is independent in `G`. -/
def IsTripartiteWith (G : SimpleGraph V) (P : ZMod 3 → Finset V) : Prop :=
  (Set.univ : Set (ZMod 3)).PairwiseDisjoint P ∧
    Finset.univ.biUnion P = Finset.univ ∧ ∀ i : ZMod 3, G.IsIndepSet (P i : Set V)
theorem isTripartiteWith_def (G : SimpleGraph V) (P : ZMod 3 → Finset V) :
    IsTripartiteWith G P = ((Set.univ : Set (ZMod 3)).PairwiseDisjoint P ∧
      Finset.univ.biUnion P = Finset.univ ∧ ∀ i : ZMod 3, G.IsIndepSet (P i : Set V)) := rfl
@[simp, grind =] theorem isTripartiteWith_iff {G : SimpleGraph V} {P : ZMod 3 → Finset V} :
    IsTripartiteWith G P ↔ (Set.univ : Set (ZMod 3)).PairwiseDisjoint P ∧
      Finset.univ.biUnion P = Finset.univ ∧ ∀ i : ZMod 3, G.IsIndepSet (P i : Set V) := Iff.rfl

/-- `IsBalancedTripartiteWith G P n` states that `P` is a tripartition of `G` whose classes each
have cardinality `n`. -/
def IsBalancedTripartiteWith (G : SimpleGraph V) (P : ZMod 3 → Finset V) (n : ℕ) : Prop :=
  IsTripartiteWith G P ∧ ∀ i : ZMod 3, #(P i) = n
theorem isBalancedTripartiteWith_def (G : SimpleGraph V) (P : ZMod 3 → Finset V) (n : ℕ) :
    IsBalancedTripartiteWith G P n = (IsTripartiteWith G P ∧ ∀ i : ZMod 3, #(P i) = n) := rfl
@[simp, grind =] theorem isBalancedTripartiteWith_iff
    {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ} :
    IsBalancedTripartiteWith G P n ↔ IsTripartiteWith G P ∧ ∀ i : ZMod 3, #(P i) = n := Iff.rfl

/-- `IsBalancedTripartite G n` states that `G` admits a balanced tripartition with parts of size
`n`. -/
def IsBalancedTripartite (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ P : ZMod 3 → Finset V, IsBalancedTripartiteWith G P n
theorem isBalancedTripartite_def (G : SimpleGraph V) (n : ℕ) :
    IsBalancedTripartite G n = ∃ P : ZMod 3 → Finset V, IsBalancedTripartiteWith G P n := rfl
@[simp, grind =] theorem isBalancedTripartite_iff {G : SimpleGraph V} {n : ℕ} :
    IsBalancedTripartite G n ↔ ∃ P : ZMod 3 → Finset V, IsBalancedTripartiteWith G P n := Iff.rfl

private theorem zmod_three_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert
private theorem zmod_three_ne_add_one (i : ZMod 3) : i ≠ i + 1 := by decide +revert
private theorem zmod_three_ne_sub_one (i : ZMod 3) : i ≠ i - 1 := by decide +revert
private theorem zmod_three_add_one_ne_sub_one (i : ZMod 3) : i + 1 ≠ i - 1 := by decide +revert
private theorem zmod_three_add_one_add_one (i : ZMod 3) : i + 1 + 1 = i - 1 := by decide +revert
private theorem zmod_three_eq_add_one_or_sub_one {i j : ZMod 3} (hij : j ≠ i) :
    j = i + 1 ∨ j = i - 1 := by decide +revert
private theorem fin_three_eq_of_zmod_cast_eq {a b : Fin 3}
    (h : (a.val : ZMod 3) = (b.val : ZMod 3)) : a = b := by decide +revert

theorem IsTripartiteWith.disjoint {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i j : ZMod 3} (hij : i ≠ j) : Disjoint (P i) (P j) :=
  hP.1 (Set.mem_univ i) (Set.mem_univ j) hij

theorem IsTripartiteWith.eq_of_mem_of_mem {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i j : ZMod 3} {v : V} (hi : v ∈ P i) (hj : v ∈ P j) : i = j := by
  by_contra hij; exact Finset.disjoint_left.mp (hP.disjoint hij) hi hj

theorem IsTripartiteWith.exists_mem {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (v : V) : ∃ i : ZMod 3, v ∈ P i := by
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using
    (hP.2.1.symm ▸ Finset.mem_univ v : v ∈ Finset.univ.biUnion P)

/-- Every vertex belongs to a unique part of a `ZMod 3`-tripartition. -/
theorem IsTripartiteWith.existsUnique_mem {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (v : V) : ∃! i : ZMod 3, v ∈ P i :=
  let ⟨i, hi⟩ := hP.exists_mem v; ⟨i, hi, fun _ hj ↦ hP.eq_of_mem_of_mem hj hi⟩

theorem IsTripartiteWith.not_adj_of_mem {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {u v : V} (hu : u ∈ P i) (hv : v ∈ P i) :
    ¬ G.Adj u v := fun hadj ↦ hP.2.2 i hu hv hadj.ne hadj

theorem IsTripartiteWith.ne_of_adj {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i j : ZMod 3} {u v : V}
    (hu : u ∈ P i) (hv : v ∈ P j) (hadj : G.Adj u v) : i ≠ j :=
  fun h ↦ hP.not_adj_of_mem hu (h ▸ hv) hadj

/-- Every neighbor of `v ∈ P i` in a tripartite graph lies in `P (i + 1)` or `P (i - 1)`. -/
theorem IsTripartiteWith.adj_imp_mem_add_one_or_sub_one {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v w : V} (hv : v ∈ P i) (hadj : G.Adj v w) :
    w ∈ P (i + 1) ∨ w ∈ P (i - 1) := by
  obtain ⟨j, hj⟩ := hP.exists_mem w
  rcases zmod_three_eq_add_one_or_sub_one (hP.ne_of_adj hv hj hadj).symm with rfl | rfl
  exacts [Or.inl hj, Or.inr hj]

theorem IsTripartiteWith.neighborFinset_subset_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) {i : ZMod 3} {v : V} (hv : v ∈ P i) :
    G.neighborFinset v ⊆ P (i + 1) ∪ P (i - 1) :=
  fun w hw ↦ Finset.mem_union.mpr
    (hP.adj_imp_mem_add_one_or_sub_one hv ((G.mem_neighborFinset v w).mp hw))

theorem IsTripartiteWith.mono {G G' : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (hle : G' ≤ G) : IsTripartiteWith G' P :=
  ⟨hP.1, hP.2.1, fun i _ hu _ hv hne hadj ↦ hP.2.2 i hu hv hne (hle hadj)⟩

theorem IsBalancedTripartiteWith.mono {G G' : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hle : G' ≤ G) : IsBalancedTripartiteWith G' P n :=
  ⟨hP.1.mono hle, hP.2⟩

theorem IsBalancedTripartite.mono {G G' : SimpleGraph V} {n : ℕ}
    (hG : IsBalancedTripartite G n) (hle : G' ≤ G) : IsBalancedTripartite G' n :=
  let ⟨P, hP⟩ := hG; ⟨P, hP.mono hle⟩

theorem IsBalancedTripartiteWith.isBalancedTripartite {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {n : ℕ} (hP : IsBalancedTripartiteWith G P n) : IsBalancedTripartite G n := ⟨P, hP⟩

/-- The total number of vertices in an `n`-balanced tripartite graph is `3 * n`. -/
theorem IsBalancedTripartiteWith.card_verts {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) : Fintype.card V = 3 * n := by
  rw [← Finset.card_univ, ← hP.1.2.1, Finset.card_biUnion (fun i _ j _ hij ↦ hP.1.disjoint hij)]
  simp [hP.2]

theorem IsBalancedTripartiteWith.nonempty_verts {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hn : 1 ≤ n) : Nonempty V := by
  rw [← Fintype.card_pos_iff, hP.card_verts]; omega

/-- Every vertex in an `n`-balanced tripartite graph has degree at most `2 * n`. -/
theorem IsBalancedTripartiteWith.degree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) (v : V) :
    G.degree v ≤ 2 * n := by
  obtain ⟨i, hi⟩ := hP.1.exists_mem v
  calc G.degree v = #(G.neighborFinset v) := (G.card_neighborFinset_eq_degree v).symm
    _ ≤ #(P (i + 1) ∪ P (i - 1)) := Finset.card_le_card (hP.1.neighborFinset_subset_of_mem hi)
    _ ≤ #(P (i + 1)) + #(P (i - 1)) := Finset.card_union_le _ _
    _ = 2 * n := by rw [hP.2, hP.2]; ring

/-- An `n`-balanced tripartite graph has minimum degree at most `2 * n`. -/
theorem IsBalancedTripartiteWith.minDegree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) :
    G.minDegree ≤ 2 * n := by
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
  · simp
  · exact (G.minDegree_le_degree v).trans (hP.degree_le v)

/-- Canonical `ZMod 3`-indexed tripartition of `Fin 3 × Fin n` into fibers of `Prod.fst`. -/
def equipartiteTripartition (n : ℕ) : ZMod 3 → Finset (Fin 3 × Fin n) :=
  fun i ↦ Finset.univ.filter fun x ↦ (x.1.val : ZMod 3) = i
theorem equipartiteTripartition_def (n : ℕ) :
    equipartiteTripartition n = fun i ↦ Finset.univ.filter fun x ↦ (x.1.val : ZMod 3) = i := rfl
@[simp, grind =] theorem mem_equipartiteTripartition_iff
    {n : ℕ} {i : ZMod 3} {x : Fin 3 × Fin n} :
    x ∈ equipartiteTripartition n i ↔ (x.1.val : ZMod 3) = i := Finset.mem_filter_univ x

@[simp, grind =] theorem card_equipartiteTripartition (n : ℕ) (i : ZMod 3) :
    #(equipartiteTripartition n i) = n := by
  refine (Finset.card_bij (fun (x : Fin 3 × Fin n) _ ↦ x.2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro x₁ hx₁ x₂ hx₂ h2; rw [mem_equipartiteTripartition_iff] at hx₁ hx₂
    exact Prod.ext (fin_three_eq_of_zmod_cast_eq (hx₁.trans hx₂.symm)) h2
  · exact fun j _ ↦ ⟨(⟨i.val, i.val_lt⟩, j),
      mem_equipartiteTripartition_iff.mpr (ZMod.natCast_zmod_val i), rfl⟩

/-- `completeEquipartiteGraph 3 n` is balanced tripartite with `equipartiteTripartition n`. -/
theorem isBalancedTripartiteWith_completeEquipartiteGraph_three (n : ℕ) :
    (IsBalancedTripartiteWith (completeEquipartiteGraph 3 n)) (equipartiteTripartition n) n := by
  refine ⟨⟨fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_, ?_⟩,
    card_equipartiteTripartition n⟩
  · rw [mem_equipartiteTripartition_iff] at hxi hxj; exact hij (hxi.symm.trans hxj)
  · ext x; simp [mem_equipartiteTripartition_iff]
  · intro i x hx y hy _ hadj; rw [Finset.mem_coe, mem_equipartiteTripartition_iff] at hx hy
    exact hadj (fin_three_eq_of_zmod_cast_eq (hx.trans hy.symm))

/-- `G ≤ completeEquipartiteGraph 3 n` iff `G` is balanced tripartite with
`equipartiteTripartition n`. -/
theorem le_completeEquipartiteGraph_three_iff {n : ℕ} {G : SimpleGraph (Fin 3 × Fin n)} :
    G ≤ completeEquipartiteGraph 3 n ↔
      IsBalancedTripartiteWith G (equipartiteTripartition n) n := by
  refine ⟨(isBalancedTripartiteWith_completeEquipartiteGraph_three n).mono,
    fun hG x y hadj hfst ↦ ?_⟩
  exact hG.1.not_adj_of_mem (mem_equipartiteTripartition_iff.mpr rfl)
    (mem_equipartiteTripartition_iff.mpr (congrArg (fun k : Fin 3 ↦ (k.val : ZMod 3)) hfst.symm))
    hadj

theorem isBalancedTripartite_of_le_completeEquipartiteGraph_three {n : ℕ}
    {G : SimpleGraph (Fin 3 × Fin n)} (hle : G ≤ completeEquipartiteGraph 3 n) :
    IsBalancedTripartite G n := (le_completeEquipartiteGraph_three_iff.mp hle).isBalancedTripartite

theorem IsTripartiteWith.map_iso {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (e : G ≃g G') :
    IsTripartiteWith G' (fun i ↦ (P i).map e.toEquiv.toEmbedding) := by
  refine ⟨fun i _ j _ hij ↦ (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (hP.disjoint hij),
    ?_, fun i u hu v hv _ hadj ↦ ?_⟩
  · ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv, iff_true]
    exact hP.exists_mem (e.symm w)
  · rw [Finset.mem_coe, Finset.mem_map_equiv] at hu hv
    exact hP.not_adj_of_mem hu hv (e.symm.map_rel_iff.mpr hadj)

theorem IsBalancedTripartiteWith.map_iso {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (e : G ≃g G') :
    IsBalancedTripartiteWith G' (fun i ↦ (P i).map e.toEquiv.toEmbedding) n :=
  ⟨hP.1.map_iso e, fun i ↦ by rw [Finset.card_map, hP.2 i]⟩

/-- Graph isomorphisms preserve `IsBalancedTripartite`. -/
theorem IsBalancedTripartite.congr {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {n : ℕ}
    (hG : IsBalancedTripartite G n) (e : G ≃g G') : IsBalancedTripartite G' n :=
  let ⟨_, hP⟩ := hG; ⟨_, hP.map_iso e⟩

/-- Every graph satisfying `IsBalancedTripartiteWith G P n` is isomorphic to a spanning subgraph of
`completeEquipartiteGraph 3 n`. -/
theorem IsBalancedTripartiteWith.exists_iso_le_completeEquipartiteGraph
    {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) :
    ∃ G' : SimpleGraph (Fin 3 × Fin n), G' ≤ completeEquipartiteGraph 3 n ∧ Nonempty (G ≃g G') := by
  let partEquiv : ∀ i : Fin 3, Fin n ≃ P (i.val : ZMod 3) :=
    fun i ↦ (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP.2])).symm
  let φ : Fin 3 × Fin n → V := fun p ↦ (partEquiv p.1 p.2).1
  have hφ_inj : Function.Injective φ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
    have hm₁ : φ (i₁, j₁) ∈ P (i₁.val : ZMod 3) := (partEquiv i₁ j₁).2
    have hm₂ : φ (i₂, j₂) ∈ P (i₂.val : ZMod 3) := (partEquiv i₂ j₂).2
    rw [← heq] at hm₂
    have hi : i₁ = i₂ := fin_three_eq_of_zmod_cast_eq (hP.1.eq_of_mem_of_mem hm₁ hm₂)
    subst hi; exact Prod.ext rfl ((partEquiv i₁).injective (Subtype.ext heq))
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hP.card_verts]⟩
  let eV : V ≃ Fin 3 × Fin n := (Equiv.ofBijective φ hφ_bij).symm
  refine ⟨G.map eV.toEmbedding, fun x y hadj hfst ↦ ?_, ⟨Iso.map eV G⟩⟩
  rw [map_adj] at hadj; obtain ⟨u, v, huv, rfl, rfl⟩ := hadj
  have hmu : φ (eV u) ∈ P ((eV u).1.val : ZMod 3) := (partEquiv (eV u).1 (eV u).2).2
  rw [Equiv.ofBijective_apply_symm_apply φ hφ_bij u] at hmu
  have hmv : φ (eV v) ∈ P ((eV v).1.val : ZMod 3) := (partEquiv (eV v).1 (eV v).2).2
  rw [Equiv.ofBijective_apply_symm_apply φ hφ_bij v] at hmv
  change (eV u).1 = (eV v).1 at hfst; rw [← hfst] at hmv
  exact hP.1.not_adj_of_mem hmu hmv huv

end Tripartite

/-! ### 3. Relative Degrees, Oriented Degrees, Minimum Partial Degree, and Vertex Deletion -/

section Degrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Relative degree $d_G(v, S) = |N_G(v) \cap S|$ of `v` into `S`. -/
def degreeIn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) : ℕ :=
  #(G.neighborFinset v ∩ S)
theorem degreeIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    degreeIn G v S = #(G.neighborFinset v ∩ S) := rfl
@[simp, grind =] theorem degreeIn_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeIn G v ∅ = 0 := by simp [degreeIn]
@[simp, grind =] theorem degreeIn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeIn G v Finset.univ = G.degree v := by simp [degreeIn, G.card_neighborFinset_eq_degree]

theorem card_filter_adj_eq_degreeIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : #(S.filter (G.Adj v)) = degreeIn G v S := by
  rw [degreeIn]; congr 1; ext w; simp [and_comm]

theorem degreeIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    degreeIn G v S ≤ #S := Finset.card_le_card Finset.inter_subset_right

theorem degreeIn_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    degreeIn G v S ≤ G.degree v :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree v)

theorem degreeIn_mono_set (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {T S : Finset V}
    (hTS : T ⊆ S) : degreeIn G v T ≤ degreeIn G v S :=
  Finset.card_le_card (Finset.inter_subset_inter_left hTS)

theorem degreeIn_union_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {A B : Finset V}
    (hAB : Disjoint A B) : degreeIn G v (A ∪ B) = degreeIn G v A + degreeIn G v B := by
  rw [degreeIn, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)]
  rfl

theorem card_sdiff_neighborFinset_eq_sub_degreeIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : #(S \ G.neighborFinset v) = #S - degreeIn G v S := by
  rw [Finset.card_sdiff, degreeIn]

/-- Subset-defect monotonicity in `ℕ`: `T ⊆ S → #T - degreeIn G v T ≤ #S - degreeIn G v S`. -/
theorem sub_degreeIn_mono (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {T S : Finset V}
    (hTS : T ⊆ S) : #T - degreeIn G v T ≤ #S - degreeIn G v S := by
  rw [← card_sdiff_neighborFinset_eq_sub_degreeIn G, ← card_sdiff_neighborFinset_eq_sub_degreeIn G]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff hTS Subset.rfl)

/-- Real subset-defect monotonicity: `T ⊆ S → #S - δ ≤ degreeIn G v S → #T - δ ≤ degreeIn G v T`. -/
theorem sub_le_degreeIn_of_subset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {T S : Finset V}
    {δ : ℝ} (hTS : T ⊆ S) (hS : (#S : ℝ) - δ ≤ (degreeIn G v S : ℝ)) :
    (#T : ℝ) - δ ≤ (degreeIn G v T : ℝ) := by
  have hmono : ((#T - degreeIn G v T : ℕ) : ℝ) ≤ ((#S - degreeIn G v S : ℕ) : ℝ) := by
    exact_mod_cast sub_degreeIn_mono G v hTS
  rw [Nat.cast_sub (degreeIn_le_card G v T), Nat.cast_sub (degreeIn_le_card G v S)] at hmono
  linarith

/-- Bipartite double counting of relative degrees between `A` and `B`. -/
theorem sum_degreeIn_eq_sum_degreeIn_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ∑ a ∈ A, degreeIn G a B = ∑ b ∈ B, degreeIn G b A := by
  simp_rw [← card_filter_adj_eq_degreeIn G, Finset.card_eq_sum_ones]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨a, b⟩ hp ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨b, a⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨hp.2.1, Finset.mem_filter.mpr ⟨hp.1, hp.2.2.symm⟩⟩, rfl⟩

/-- Oriented out-neighborhood $N_G^+(v)$ with respect to `P : ZMod 3 → Finset V`. -/
def outNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    Finset V :=
  Finset.univ.biUnion fun i : ZMod 3 ↦ if v ∈ P i then G.neighborFinset v ∩ P (i + 1) else ∅
theorem outNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    outNeighbors G P v = Finset.univ.biUnion fun i : ZMod 3 ↦
      if v ∈ P i then G.neighborFinset v ∩ P (i + 1) else ∅ := rfl

/-- Oriented in-neighborhood $N_G^-(v)$ with respect to `P : ZMod 3 → Finset V`. -/
def inNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    Finset V :=
  Finset.univ.biUnion fun i : ZMod 3 ↦ if v ∈ P i then G.neighborFinset v ∩ P (i - 1) else ∅
theorem inNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    inNeighbors G P v = Finset.univ.biUnion fun i : ZMod 3 ↦
      if v ∈ P i then G.neighborFinset v ∩ P (i - 1) else ∅ := rfl

/-- Oriented out-degree $d_G^+(v) = |N_G^+(v)|$ with respect to `P`. -/
def outDegree (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) : ℕ :=
  #(outNeighbors G P v)
theorem outDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    outDegree G P v = #(outNeighbors G P v) := rfl

/-- Oriented in-degree $d_G^-(v) = |N_G^-(v)|$ with respect to `P`. -/
def inDegree (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) : ℕ :=
  #(inNeighbors G P v)
theorem inDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (v : V) :
    inDegree G P v = #(inNeighbors G P v) := rfl

theorem outNeighbors_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v : V} (hv : v ∈ P i) :
    outNeighbors G P v = G.neighborFinset v ∩ P (i + 1) := by
  ext w; simp only [outNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hw ↦ ⟨i, by simp [hv, hw]⟩⟩
  split_ifs at hj with hvj
  exacts [hP.eq_of_mem_of_mem hvj hv ▸ hj, False.elim (Finset.notMem_empty w hj)]

theorem inNeighbors_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v : V} (hv : v ∈ P i) :
    inNeighbors G P v = G.neighborFinset v ∩ P (i - 1) := by
  ext w; simp only [inNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hw ↦ ⟨i, by simp [hv, hw]⟩⟩
  split_ifs at hj with hvj
  exacts [hP.eq_of_mem_of_mem hvj hv ▸ hj, False.elim (Finset.notMem_empty w hj)]

theorem mem_outNeighbors_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v w : V} (hv : v ∈ P i) :
    w ∈ outNeighbors G P v ↔ G.Adj v w ∧ w ∈ P (i + 1) := by
  rw [outNeighbors_of_mem hP hv, Finset.mem_inter, G.mem_neighborFinset]

theorem mem_inNeighbors_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v w : V} (hv : v ∈ P i) :
    w ∈ inNeighbors G P v ↔ G.Adj v w ∧ w ∈ P (i - 1) := by
  rw [inNeighbors_of_mem hP hv, Finset.mem_inter, G.mem_neighborFinset]

/-- `w ∈ outNeighbors G P v` iff `v ∈ inNeighbors G P w`. -/
theorem mem_outNeighbors_iff_mem_inNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) {v w : V} :
    w ∈ outNeighbors G P v ↔ v ∈ inNeighbors G P w := by
  simp only [outNeighbors, inNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · split_ifs at hi with hv
    · rw [Finset.mem_inter, G.mem_neighborFinset] at hi
      exact ⟨i + 1, by simp [hi.2, hi.1.symm, hv]⟩
    · exact False.elim (Finset.notMem_empty w hi)
  · split_ifs at hj with hw
    · rw [Finset.mem_inter, G.mem_neighborFinset] at hj
      exact ⟨j - 1, by simp [hj.2, hj.1.symm, hw]⟩
    · exact False.elim (Finset.notMem_empty v hj)

theorem outDegree_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v : V} (hv : v ∈ P i) :
    outDegree G P v = degreeIn G v (P (i + 1)) := by
  rw [outDegree, outNeighbors_of_mem hP hv, degreeIn]

theorem inDegree_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {v : V} (hv : v ∈ P i) :
    inDegree G P v = degreeIn G v (P (i - 1)) := by
  rw [inDegree, inNeighbors_of_mem hP hv, degreeIn]

/-- Every vertex's out-degree and in-degree in a tripartite graph sum to its degree. -/
theorem outDegree_add_inDegree_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) (v : V) :
    outDegree G P v + inDegree G P v = G.degree v := by
  obtain ⟨i, hi⟩ := hP.exists_mem v
  rw [outDegree_of_mem hP hi, inDegree_of_mem hP hi,
    ← degreeIn_union_disjoint G v (hP.disjoint (zmod_three_add_one_ne_sub_one i)),
    degreeIn, Finset.inter_eq_left.mpr (hP.neighborFinset_subset_of_mem hi),
    G.card_neighborFinset_eq_degree]

theorem outDegree_le_of_isBalancedTripartiteWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) (v : V) :
    outDegree G P v ≤ n := by
  obtain ⟨i, hi⟩ := hP.1.exists_mem v
  rw [outDegree_of_mem hP.1 hi]; exact (degreeIn_le_card G v _).trans_eq (hP.2 (i + 1))

theorem inDegree_le_of_isBalancedTripartiteWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) (v : V) :
    inDegree G P v ≤ n := by
  obtain ⟨i, hi⟩ := hP.1.exists_mem v
  rw [inDegree_of_mem hP.1 hi]; exact (degreeIn_le_card G v _).trans_eq (hP.2 (i - 1))

/-- Minimum oriented out-degree $\delta^+(G)$ (`0` when `V` is empty). -/
def minOutDegree (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) : ℕ :=
  WithTop.untopD 0 (Finset.univ.image (outDegree G P)).min
theorem minOutDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) :
    minOutDegree G P = WithTop.untopD 0 (Finset.univ.image (outDegree G P)).min := rfl

/-- Minimum oriented in-degree $\delta^-(G)$ (`0` when `V` is empty). -/
def minInDegree (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) : ℕ :=
  WithTop.untopD 0 (Finset.univ.image (inDegree G P)).min
theorem minInDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) :
    minInDegree G P = WithTop.untopD 0 (Finset.univ.image (inDegree G P)).min := rfl

/-- Minimum partial degree $\min_{i, v \notin V_i} d_G(v, V_i)$ (`0` when `V` is empty). -/
def minPartialDegree (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) : ℕ :=
  WithTop.untopD 0 (((Finset.univ : Finset (ZMod 3)).biUnion fun i ↦
    (Finset.univ \ P i).image fun v ↦ degreeIn G v (P i))).min
theorem minPartialDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) :
    minPartialDegree G P = WithTop.untopD 0 (((Finset.univ : Finset (ZMod 3)).biUnion fun i ↦
      (Finset.univ \ P i).image fun v ↦ degreeIn G v (P i))).min := rfl

theorem minOutDegree_le_outDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) : minOutDegree G P ≤ outDegree G P v :=
  WithTop.untopD_le <| Finset.min_le <| Finset.mem_image_of_mem _ (Finset.mem_univ v)

theorem exists_outDegree_eq_minOutDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) : ∃ v : V, outDegree G P v = minOutDegree G P := by
  have hne := Finset.univ_nonempty.image (outDegree G P)
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨v, hv.trans (by rw [minOutDegree, ← Finset.coe_min' hne, WithTop.untopD_coe])⟩

theorem le_minOutDegree_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) {k : ℕ} : k ≤ minOutDegree G P ↔ ∀ v : V, k ≤ outDegree G P v :=
  ⟨fun hk v ↦ hk.trans (minOutDegree_le_outDegree G P v),
    fun h ↦ let ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree G P; hv ▸ h v⟩

theorem minInDegree_le_inDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) : minInDegree G P ≤ inDegree G P v :=
  WithTop.untopD_le <| Finset.min_le <| Finset.mem_image_of_mem _ (Finset.mem_univ v)

theorem exists_inDegree_eq_minInDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) : ∃ v : V, inDegree G P v = minInDegree G P := by
  have hne := Finset.univ_nonempty.image (inDegree G P)
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨v, hv.trans (by rw [minInDegree, ← Finset.coe_min' hne, WithTop.untopD_coe])⟩

theorem le_minInDegree_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) {k : ℕ} : k ≤ minInDegree G P ↔ ∀ v : V, k ≤ inDegree G P v :=
  ⟨fun hk v ↦ hk.trans (minInDegree_le_inDegree G P v),
    fun h ↦ let ⟨v, hv⟩ := exists_inDegree_eq_minInDegree G P; hv ▸ h v⟩

theorem minPartialDegree_le_degreeIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) {i : ZMod 3} {v : V} (hv : v ∉ P i) :
    minPartialDegree G P ≤ degreeIn G v (P i) :=
  WithTop.untopD_le <| Finset.min_le <| Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩

/-- In any tripartite graph, `minPartialDegree G P = min (minOutDegree G P) (minInDegree G P)`. -/
theorem IsTripartiteWith.minPartialDegree_eq_min {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) :
    minPartialDegree G P = min (minOutDegree G P) (minInDegree G P) := by
  have hset : ((Finset.univ : Finset (ZMod 3)).biUnion fun i ↦
      (Finset.univ \ P i).image fun v ↦ degreeIn G v (P i)) =
      Finset.univ.image (outDegree G P) ∪ Finset.univ.image (inDegree G P) := by
    ext d; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_union]
    refine ⟨fun ⟨i, v, hvi, hd⟩ ↦ ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hP.exists_mem v
      have hij : i ≠ j := fun h ↦ hvi (h ▸ hj)
      rcases zmod_three_eq_add_one_or_sub_one hij with rfl | rfl
      exacts [Or.inl ⟨v, (outDegree_of_mem hP hj).trans hd⟩,
        Or.inr ⟨v, (inDegree_of_mem hP hj).trans hd⟩]
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩) <;> obtain ⟨j, hj⟩ := hP.exists_mem v
      exacts [⟨j + 1, v, fun h ↦ zmod_three_ne_add_one j (hP.eq_of_mem_of_mem hj h),
          (outDegree_of_mem hP hj).symm⟩,
        ⟨j - 1, v, fun h ↦ zmod_three_ne_sub_one j (hP.eq_of_mem_of_mem hj h),
          (inDegree_of_mem hP hj).symm⟩]
  rw [minPartialDegree, hset, Finset.min_union]
  rcases isEmpty_or_nonempty V with _ | _
  · simp [minOutDegree, minInDegree]
  · rw [minOutDegree, minInDegree,
      ← Finset.coe_min' (Finset.univ_nonempty.image (outDegree G P)),
      ← Finset.coe_min' (Finset.univ_nonempty.image (inDegree G P))]; rfl

theorem le_minPartialDegree_iff [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) {k : ℕ} :
    k ≤ minPartialDegree G P ↔ ∀ (i : ZMod 3) (v : V), v ∉ P i → k ≤ degreeIn G v (P i) := by
  refine ⟨fun hk i v hv ↦ hk.trans (minPartialDegree_le_degreeIn G P hv), fun h ↦ ?_⟩
  rw [hP.minPartialDegree_eq_min, le_min_iff, le_minOutDegree_iff G P, le_minInDegree_iff G P]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> obtain ⟨j, hj⟩ := hP.exists_mem v
  · rw [outDegree_of_mem hP hj]
    exact h (j + 1) v fun h' ↦ zmod_three_ne_add_one j (hP.eq_of_mem_of_mem hj h')
  · rw [inDegree_of_mem hP hj]
    exact h (j - 1) v fun h' ↦ zmod_three_ne_sub_one j (hP.eq_of_mem_of_mem hj h')

theorem exists_degreeIn_eq_minPartialDegree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) :
    ∃ (i : ZMod 3) (v : V), v ∉ P i ∧ degreeIn G v (P i) = minPartialDegree G P := by
  rw [hP.minPartialDegree_eq_min]
  rcases le_total (minOutDegree G P) (minInDegree G P) with hle | hle
  · obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree G P; obtain ⟨j, hj⟩ := hP.exists_mem v
    exact ⟨j + 1, v, fun h' ↦ zmod_three_ne_add_one j (hP.eq_of_mem_of_mem hj h'),
      (outDegree_of_mem hP hj).symm.trans (hv.trans (min_eq_left hle).symm)⟩
  · obtain ⟨v, hv⟩ := exists_inDegree_eq_minInDegree G P; obtain ⟨j, hj⟩ := hP.exists_mem v
    exact ⟨j - 1, v, fun h' ↦ zmod_three_ne_sub_one j (hP.eq_of_mem_of_mem hj h'),
      (inDegree_of_mem hP hj).symm.trans (hv.trans (min_eq_right hle).symm)⟩

end Degrees

/-! #### Orientation Reversal and Cyclic Shift -/

section ReversalAndShift

/-- Reverses the cyclic orientation of a `ZMod 3`-indexed tripartition via `i ↦ P (2 - i)`. -/
def reverseTripartition {W : Type*} (P : ZMod 3 → Finset W) : ZMod 3 → Finset W := fun i ↦ P (2 - i)
theorem reverseTripartition_def {W : Type*} (P : ZMod 3 → Finset W) :
    reverseTripartition P = fun i ↦ P (2 - i) := rfl
@[simp, grind =] theorem reverseTripartition_apply {W : Type*} (P : ZMod 3 → Finset W)
    (i : ZMod 3) : reverseTripartition P i = P (2 - i) := rfl
@[simp, grind =] theorem reverseTripartition_reverseTripartition {W : Type*}
    (P : ZMod 3 → Finset W) : reverseTripartition (reverseTripartition P) = P := by
  ext i x; simp [show (2 : ZMod 3) - (2 - i) = i by ring]

/-- Cyclically shifts a `ZMod 3`-indexed tripartition by `k : ZMod 3` via `i ↦ P (i + k)`. -/
def shiftTripartition {W : Type*} (P : ZMod 3 → Finset W) (k : ZMod 3) : ZMod 3 → Finset W :=
  fun i ↦ P (i + k)
theorem shiftTripartition_def {W : Type*} (P : ZMod 3 → Finset W) (k : ZMod 3) :
    shiftTripartition P k = fun i ↦ P (i + k) := rfl
@[simp, grind =] theorem shiftTripartition_apply {W : Type*} (P : ZMod 3 → Finset W)
    (k i : ZMod 3) : shiftTripartition P k i = P (i + k) := rfl
@[simp, grind =] theorem shiftTripartition_zero {W : Type*} (P : ZMod 3 → Finset W) :
    shiftTripartition P 0 = P := by ext i x; simp
@[simp, grind =] theorem shiftTripartition_shiftTripartition {W : Type*} (P : ZMod 3 → Finset W)
    (k l : ZMod 3) : shiftTripartition (shiftTripartition P k) l = shiftTripartition P (k + l) := by
  ext i x; simp [add_assoc, add_comm k l]

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem isTripartiteWith_comp_equiv {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (σ : ZMod 3 ≃ ZMod 3) : IsTripartiteWith G (fun i ↦ P (σ i)) := by
  refine ⟨fun i _ j _ hij ↦ hP.disjoint (σ.injective.ne hij), ?_, fun i ↦ hP.2.2 (σ i)⟩
  rw [← hP.2.1]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Reversing a `ZMod 3`-indexed vertex family preserves `IsTripartiteWith`. -/
theorem IsTripartiteWith.reverse {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) : IsTripartiteWith G (reverseTripartition P) :=
  isTripartiteWith_comp_equiv hP (Equiv.subLeft 2)

/-- `IsTripartiteWith` is invariant under `reverseTripartition`. -/
@[grind =] theorem isTripartiteWith_reverseTripartition_iff {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} : IsTripartiteWith G (reverseTripartition P) ↔ IsTripartiteWith G P :=
  ⟨fun h ↦ reverseTripartition_reverseTripartition P ▸ h.reverse, IsTripartiteWith.reverse⟩

/-- Reversing a `ZMod 3`-indexed vertex family preserves `IsBalancedTripartiteWith`. -/
theorem IsBalancedTripartiteWith.reverse {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) : IsBalancedTripartiteWith G (reverseTripartition P) n :=
  ⟨hP.1.reverse, fun i ↦ hP.2 (2 - i)⟩

/-- `IsBalancedTripartiteWith` is invariant under `reverseTripartition`. -/
@[grind =] theorem isBalancedTripartiteWith_reverseTripartition_iff {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} {n : ℕ} :
    IsBalancedTripartiteWith G (reverseTripartition P) n ↔ IsBalancedTripartiteWith G P n :=
  ⟨fun h ↦ reverseTripartition_reverseTripartition P ▸ h.reverse, IsBalancedTripartiteWith.reverse⟩

/-- Shifting a `ZMod 3`-indexed vertex family preserves `IsTripartiteWith`. -/
theorem IsTripartiteWith.shift {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (k : ZMod 3) : IsTripartiteWith G (shiftTripartition P k) :=
  isTripartiteWith_comp_equiv hP (Equiv.addRight k)

/-- `IsTripartiteWith` is invariant under `shiftTripartition`. -/
@[grind =] theorem isTripartiteWith_shiftTripartition_iff {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} (k : ZMod 3) :
    IsTripartiteWith G (shiftTripartition P k) ↔ IsTripartiteWith G P :=
  ⟨fun h ↦ by simpa using h.shift (-k), fun h ↦ h.shift k⟩

/-- Shifting a `ZMod 3`-indexed vertex family preserves `IsBalancedTripartiteWith`. -/
theorem IsBalancedTripartiteWith.shift {G : SimpleGraph V} {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (k : ZMod 3) :
    IsBalancedTripartiteWith G (shiftTripartition P k) n := ⟨hP.1.shift k, fun i ↦ hP.2 (i + k)⟩

/-- `IsBalancedTripartiteWith` is invariant under `shiftTripartition`. -/
@[grind =] theorem isBalancedTripartiteWith_shiftTripartition_iff {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} {n : ℕ} (k : ZMod 3) :
    IsBalancedTripartiteWith G (shiftTripartition P k) n ↔ IsBalancedTripartiteWith G P n :=
  ⟨fun h ↦ by simpa using h.shift (-k), fun h ↦ h.shift k⟩

@[simp, grind =] theorem outNeighbors_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) :
    outNeighbors G (reverseTripartition P) v = inNeighbors G P v := by
  ext w; simp only [outNeighbors, inNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · split_ifs at hi with hv
    · rw [reverseTripartition_apply] at hv
      have hsub : (2 : ZMod 3) - (i + 1) = 2 - i - 1 := by ring
      rw [reverseTripartition_apply, hsub] at hi; exact ⟨2 - i, by simp [hv, hi]⟩
    · exact False.elim (Finset.notMem_empty w hi)
  · split_ifs at hj with hv
    · have h1 : (2 : ZMod 3) - (2 - j) = j := by ring
      have h2 : (2 : ZMod 3) - (2 - j + 1) = j - 1 := by ring
      exact ⟨2 - j, by simp [reverseTripartition_apply, h1, h2, hv, hj]⟩
    · exact False.elim (Finset.notMem_empty w hj)

@[simp, grind =] theorem inNeighbors_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) :
    inNeighbors G (reverseTripartition P) v = outNeighbors G P v := by
  conv_rhs => rw [← reverseTripartition_reverseTripartition P]
  exact (outNeighbors_reverseTripartition G (reverseTripartition P) v).symm

@[simp, grind =] theorem outDegree_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) :
    outDegree G (reverseTripartition P) v = inDegree G P v := by simp [outDegree, inDegree]
@[simp, grind =] theorem inDegree_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (v : V) :
    inDegree G (reverseTripartition P) v = outDegree G P v := by simp [outDegree, inDegree]
@[simp, grind =] theorem minOutDegree_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) : minOutDegree G (reverseTripartition P) = minInDegree G P := by
  rw [minOutDegree, minInDegree, show outDegree G (reverseTripartition P) = inDegree G P from
    funext (outDegree_reverseTripartition G P)]
@[simp, grind =] theorem minInDegree_reverseTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) : minInDegree G (reverseTripartition P) = minOutDegree G P := by
  rw [minInDegree, minOutDegree, show inDegree G (reverseTripartition P) = outDegree G P from
    funext (inDegree_reverseTripartition G P)]
@[simp, grind =] theorem minPartialDegree_reverseTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) :
    minPartialDegree G (reverseTripartition P) = minPartialDegree G P := by
  simp only [minPartialDegree, reverseTripartition_apply]; congr 2; ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨2 - i, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨2 - j, by simpa [show (2 : ZMod 3) - (2 - j) = j by ring] using hj⟩⟩

@[simp, grind =] theorem outNeighbors_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) (v : V) :
    outNeighbors G (shiftTripartition P k) v = outNeighbors G P v := by
  ext w; simp only [outNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · split_ifs at hi with hv
    · rw [shiftTripartition_apply] at hv
      have hadd : i + 1 + k = i + k + 1 := by ring
      rw [shiftTripartition_apply, hadd] at hi; exact ⟨i + k, by simp [hv, hi]⟩
    · exact False.elim (Finset.notMem_empty w hi)
  · split_ifs at hj with hv
    · have h1 : j - k + k = j := by ring
      have h2 : j - k + 1 + k = j + 1 := by ring
      exact ⟨j - k, by simp [shiftTripartition_apply, h1, h2, hv, hj]⟩
    · exact False.elim (Finset.notMem_empty w hj)

@[simp, grind =] theorem inNeighbors_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) (v : V) :
    inNeighbors G (shiftTripartition P k) v = inNeighbors G P v := by
  ext w; rw [← mem_outNeighbors_iff_mem_inNeighbors, outNeighbors_shiftTripartition,
    mem_outNeighbors_iff_mem_inNeighbors]

@[simp, grind =] theorem outDegree_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) (v : V) :
    outDegree G (shiftTripartition P k) v = outDegree G P v := by simp [outDegree]
@[simp, grind =] theorem inDegree_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) (v : V) :
    inDegree G (shiftTripartition P k) v = inDegree G P v := by simp [inDegree]
@[simp, grind =] theorem minOutDegree_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) :
    minOutDegree G (shiftTripartition P k) = minOutDegree G P := by
  rw [minOutDegree, minOutDegree, show outDegree G (shiftTripartition P k) = outDegree G P from
    funext (outDegree_shiftTripartition G P k)]
@[simp, grind =] theorem minInDegree_shiftTripartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (k : ZMod 3) :
    minInDegree G (shiftTripartition P k) = minInDegree G P := by
  rw [minInDegree, minInDegree, show inDegree G (shiftTripartition P k) = inDegree G P from
    funext (inDegree_shiftTripartition G P k)]
@[simp, grind =] theorem minPartialDegree_shiftTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (k : ZMod 3) :
    minPartialDegree G (shiftTripartition P k) = minPartialDegree G P := by
  simp only [minPartialDegree, shiftTripartition_apply]; congr 2; ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨j - k, by simpa [sub_add_cancel] using hj⟩⟩

end ReversalAndShift

/-! #### Vertex Deletion and Induced Balanced Tripartite Subgraphs -/

section VertexDeletion

/-- Remaining vertex set $\bigcup_{i \in \mathbb{Z}/3\mathbb{Z}} (P_i \setminus S_i)$ obtained by
deleting `S i` from each vertex class `P i`. -/
def deletedVerts {W : Type*} [DecidableEq W] (P S : ZMod 3 → Finset W) : Finset W :=
  Finset.univ.biUnion fun i : ZMod 3 ↦ P i \ S i
theorem deletedVerts_def {W : Type*} [DecidableEq W] (P S : ZMod 3 → Finset W) :
    deletedVerts P S = Finset.univ.biUnion fun i : ZMod 3 ↦ P i \ S i := rfl
@[simp, grind =] theorem mem_deletedVerts_iff
    {W : Type*} [DecidableEq W] {P S : ZMod 3 → Finset W} {v : W} :
    v ∈ deletedVerts P S ↔ ∃ i : ZMod 3, v ∈ P i ∧ v ∉ S i := by simp [deletedVerts]

/-- Induced `ZMod 3`-tripartition on the subtype `deletedVerts P S`. -/
def inducedTripartition {W : Type*} [DecidableEq W] (P S : ZMod 3 → Finset W) :
    ZMod 3 → Finset (deletedVerts P S) := fun i ↦ Finset.univ.filter fun v ↦ v.1 ∈ P i
theorem inducedTripartition_def {W : Type*} [DecidableEq W] (P S : ZMod 3 → Finset W) :
    inducedTripartition P S = fun i ↦ Finset.univ.filter fun v ↦ v.1 ∈ P i := rfl
@[simp, grind =] theorem mem_inducedTripartition_iff {W : Type*} [DecidableEq W]
    {P S : ZMod 3 → Finset W} {i : ZMod 3} {v : deletedVerts P S} :
    v ∈ inducedTripartition P S i ↔ v.1 ∈ P i := Finset.mem_filter_univ v

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem IsTripartiteWith.induce_deletedVerts {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) (S : ZMod 3 → Finset V) :
    (IsTripartiteWith (G.induce (deletedVerts P S : Set V))) (inducedTripartition P S) := by
  refine ⟨fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_, ?_,
    fun i u hu w hw _ hadj ↦ ?_⟩
  · rw [mem_inducedTripartition_iff] at hvi hvj; exact hij (hP.eq_of_mem_of_mem hvi hvj)
  · ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨i, hi, -⟩ := mem_deletedVerts_iff.mp v.2; exact ⟨i, mem_inducedTripartition_iff.mpr hi⟩
  · rw [Finset.mem_coe, mem_inducedTripartition_iff] at hu hw; exact hP.not_adj_of_mem hu hw hadj

/-- Deleting `S i ⊆ P i` of size `m` from each class of an `n`-balanced tripartite graph yields an
`(n - m)`-balanced tripartite induced subgraph on `deletedVerts P S`. -/
theorem IsBalancedTripartiteWith.induce_deletedVerts {G : SimpleGraph V} {P S : ZMod 3 → Finset V}
    {n m : ℕ} (hP : IsBalancedTripartiteWith G P n)
    (hS_sub : ∀ i : ZMod 3, S i ⊆ P i) (hS_card : ∀ i : ZMod 3, #(S i) = m) :
    (IsBalancedTripartiteWith (G.induce (deletedVerts P S : Set V)))
      (inducedTripartition P S) (n - m) := by
  refine ⟨hP.1.induce_deletedVerts S, fun i ↦ ?_⟩
  have hbij : #(inducedTripartition P S i) = #(P i \ S i) := by
    refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    · rw [mem_inducedTripartition_iff] at hv; obtain ⟨j, hj, hns⟩ := mem_deletedVerts_iff.mp v.2
      exact Finset.mem_sdiff.mpr ⟨hv, hP.1.eq_of_mem_of_mem hv hj ▸ hns⟩
    · rw [Finset.mem_sdiff] at hx
      exact ⟨⟨x, mem_deletedVerts_iff.mpr ⟨i, hx.1, hx.2⟩⟩,
        mem_inducedTripartition_iff.mpr hx.1, rfl⟩
  rw [hbij, Finset.card_sdiff_of_subset (hS_sub i), hP.2 i, hS_card i]

/-- Deleting at most `m` vertices from each part decreases every remaining vertex's out-degree by
at most `m`. -/
theorem outDegree_sub_le_outDegree_induce_deletedVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P S : ZMod 3 → Finset V} {m : ℕ} (hP : IsTripartiteWith G P)
    (hS_card : ∀ i : ZMod 3, #(S i) ≤ m) (v : deletedVerts P S) :
    outDegree G P v.1 - m ≤
      (outDegree (G.induce (deletedVerts P S : Set V))) (inducedTripartition P S) v := by
  obtain ⟨i, hi⟩ := hP.exists_mem v.1
  have hsub : outNeighbors G P v.1 \ S (i + 1) ⊆
      ((outNeighbors (G.induce (deletedVerts P S : Set V))) (inducedTripartition P S) v).map
        (Function.Embedding.subtype _) := fun w hw ↦ by
    rw [Finset.mem_sdiff, mem_outNeighbors_of_mem hP hi] at hw
    refine Finset.mem_map.mpr ⟨⟨w, mem_deletedVerts_iff.mpr ⟨i + 1, hw.1.2, hw.2⟩⟩, ?_, rfl⟩
    rw [mem_outNeighbors_of_mem
      (hP.induce_deletedVerts S) (mem_inducedTripartition_iff.mpr hi)]
    exact ⟨hw.1.1, mem_inducedTripartition_iff.mpr hw.1.2⟩
  exact (Nat.sub_le_sub_left (hS_card (i + 1)) _).trans
    ((Finset.le_card_sdiff _ _).trans ((Finset.card_le_card hsub).trans_eq (by simp [outDegree])))

/-- Deleting at most `m` vertices from each part decreases every remaining vertex's in-degree by
at most `m`. -/
theorem inDegree_sub_le_inDegree_induce_deletedVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P S : ZMod 3 → Finset V} {m : ℕ} (hP : IsTripartiteWith G P)
    (hS_card : ∀ i : ZMod 3, #(S i) ≤ m) (v : deletedVerts P S) :
    inDegree G P v.1 - m ≤
      (inDegree (G.induce (deletedVerts P S : Set V))) (inducedTripartition P S) v := by
  obtain ⟨i, hi⟩ := hP.exists_mem v.1
  have hsub : inNeighbors G P v.1 \ S (i - 1) ⊆
      ((inNeighbors (G.induce (deletedVerts P S : Set V))) (inducedTripartition P S) v).map
        (Function.Embedding.subtype _) := fun w hw ↦ by
    rw [Finset.mem_sdiff, mem_inNeighbors_of_mem hP hi] at hw
    refine Finset.mem_map.mpr ⟨⟨w, mem_deletedVerts_iff.mpr ⟨i - 1, hw.1.2, hw.2⟩⟩, ?_, rfl⟩
    rw [mem_inNeighbors_of_mem
      (hP.induce_deletedVerts S) (mem_inducedTripartition_iff.mpr hi)]
    exact ⟨hw.1.1, mem_inducedTripartition_iff.mpr hw.1.2⟩
  exact (Nat.sub_le_sub_left (hS_card (i - 1)) _).trans
    ((Finset.le_card_sdiff _ _).trans ((Finset.card_le_card hsub).trans_eq (by simp [inDegree])))

end VertexDeletion

/-! ### 4. Triangle Counts, Extremal Triangle Function, Heavy Neighbors, and $K_3(s)$ Containment -/

section TrianglesAndContainment

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of triangles $T_G(xy)$ in `G` containing two distinct vertices `x` and `y`. -/
def edgeTriangleCount (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  #{t ∈ G.cliqueFinset 3 | x ∈ t ∧ y ∈ t ∧ x ≠ y}
theorem edgeTriangleCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    edgeTriangleCount G x y = #{t ∈ G.cliqueFinset 3 | x ∈ t ∧ y ∈ t ∧ x ≠ y} := rfl
@[simp, grind =] theorem edgeTriangleCount_self
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    edgeTriangleCount G x x = 0 := by simp [edgeTriangleCount]

theorem edgeTriangleCount_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hne : x ≠ y) : edgeTriangleCount G x y = #{t ∈ G.cliqueFinset 3 | x ∈ t ∧ y ∈ t} := by
  simp [edgeTriangleCount, hne]

theorem edgeTriangleCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    edgeTriangleCount G x y = edgeTriangleCount G y x := by
  rw [edgeTriangleCount, edgeTriangleCount]; congr 1; ext t; simp only [Finset.mem_filter]
  exact ⟨fun ⟨ht, hx, hy, hne⟩ ↦ ⟨ht, hy, hx, hne.symm⟩,
    fun ⟨ht, hy, hx, hne⟩ ↦ ⟨ht, hx, hy, hne.symm⟩⟩

theorem edgeTriangleCount_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : ¬ G.Adj x y) : edgeTriangleCount G x y = 0 := by
  rw [edgeTriangleCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht; rw [Finset.mem_filter, mem_cliqueFinset_iff] at ht
  exact h (ht.1.1 ht.2.1 ht.2.2.1 ht.2.2.2)

/-- For `G.Adj x y`, `edgeTriangleCount G x y = #(G.neighborFinset x ∩ G.neighborFinset y)`. -/
theorem edgeTriangleCount_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.Adj x y) : edgeTriangleCount G x y = #(G.neighborFinset x ∩ G.neighborFinset y) := by
  rw [edgeTriangleCount]; symm
  refine Finset.card_bij (fun z _ ↦ ({x, y, z} : Finset V)) ?_ ?_ ?_
  · intro z hz; rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
    exact Finset.mem_filter.mpr
      ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨h, hz.1, hz.2⟩), by simp, by simp, h.ne⟩
  · intro z₁ hz₁ z₂ _ heq; rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz₁
    have hm : z₁ ∈ ({x, y, z₂} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    exacts [False.elim (hz₁.1.ne rfl), False.elim (hz₁.2.ne rfl), rfl]
  · intro t ht; rw [Finset.mem_filter, mem_cliqueFinset_iff] at ht
    have hsub : ({x, y} : Finset V) ⊆ t := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl; exacts [ht.2.1, ht.2.2.1]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsub, ht.1.2, Finset.card_pair ht.2.2.2] : #(t \ {x, y}) = 1)
    have hz_mem : z ∈ t \ {x, y} := hz ▸ Finset.mem_singleton_self z
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
    refine ⟨z, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x z).mpr (ht.1.1 ht.2.1 hz_mem.1 (fun h' ↦ hz_mem.2.1 h'.symm)),
        (G.mem_neighborFinset y z).mpr (ht.1.1 ht.2.2.1 hz_mem.1 (fun h' ↦ hz_mem.2.2 h'.symm))⟩,
      by rw [← Finset.union_sdiff_of_subset hsub, hz]; ext u; simp⟩

theorem edgeTriangleCount_mono {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hle : G ≤ G') (x y : V) : edgeTriangleCount G x y ≤ edgeTriangleCount G' x y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (cliqueFinset_mono G' hle))

theorem edgeTriangleCount_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] (x y : s) :
    (edgeTriangleCount (G.induce s)) x y ≤ edgeTriangleCount G x.1 y.1 := by
  by_cases hadj : (G.induce s).Adj x y
  · have hadj' : G.Adj x.1 y.1 := hadj
    rw [(edgeTriangleCount_of_adj) hadj, edgeTriangleCount_of_adj hadj']
    refine Finset.card_le_card_of_injOn Subtype.val (fun z hz ↦ ?_) Subtype.val_injective.injOn
    rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x.1 z.1).mpr hz.1, (G.mem_neighborFinset y.1 z.1).mpr hz.2⟩)
  · rw [(edgeTriangleCount_of_not_adj) hadj]; exact Nat.zero_le _

/-- For `x ∈ P i`, `y ∈ P (i + 1)`, and `G.Adj x y`,
`edgeTriangleCount G x y = #(inNeighbors G P x ∩ outNeighbors G P y)`. -/
theorem IsTripartiteWith.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {x y : V}
    (hx : x ∈ P i) (hy : y ∈ P (i + 1)) (hxy : G.Adj x y) :
    edgeTriangleCount G x y = #(inNeighbors G P x ∩ outNeighbors G P y) := by
  rw [edgeTriangleCount_of_adj hxy, inNeighbors_of_mem hP hx, outNeighbors_of_mem hP hy,
    zmod_three_add_one_add_one i]
  congr 1; ext z; simp only [Finset.mem_inter, mem_neighborFinset]
  refine ⟨fun ⟨hzx, hzy⟩ ↦ ?_, fun ⟨⟨hzx, _⟩, hzy, _⟩ ↦ ⟨hzx, hzy⟩⟩
  rcases hP.adj_imp_mem_add_one_or_sub_one hx hzx with hz1 | hz2
  exacts [False.elim (hP.not_adj_of_mem hy hz1 hzy), ⟨⟨hzx, hz2⟩, hzy, hz2⟩]

theorem IsTripartiteWith.edgeTriangleCount_eq_card_outNeighbors_inter_inNeighbors
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    (hP : IsTripartiteWith G P) {i : ZMod 3} {x y : V}
    (hx : x ∈ P i) (hy : y ∈ P (i - 1)) (hxy : G.Adj x y) :
    edgeTriangleCount G x y = #(outNeighbors G P x ∩ inNeighbors G P y) := by
  have hx' : x ∈ P ((i - 1) + 1) := by simpa [sub_add_cancel] using hx
  rw [edgeTriangleCount_comm G,
    hP.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hy hx' hxy.symm, Finset.inter_comm]

theorem IsBalancedTripartiteWith.add_sub_le_edgeTriangleCount_of_mem_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) {i : ZMod 3} {x y : V}
    (hx : x ∈ P i) (hy : y ∈ P (i + 1)) (hxy : G.Adj x y) :
    inDegree G P x + outDegree G P y - n ≤ edgeTriangleCount G x y := by
  rw [hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hx hy hxy]
  have hsub : inNeighbors G P x ∪ outNeighbors G P y ⊆ P (i - 1) := by
    rw [inNeighbors_of_mem hP.1 hx, outNeighbors_of_mem hP.1 hy, zmod_three_add_one_add_one i]
    exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hunion := (Finset.card_le_card hsub).trans_eq (hP.2 (i - 1))
  have hiu := Finset.card_union_add_card_inter (inNeighbors G P x) (outNeighbors G P y)
  rw [outDegree, inDegree]; omega

theorem IsBalancedTripartiteWith.add_sub_le_edgeTriangleCount_of_mem_sub_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) {i : ZMod 3} {x y : V}
    (hx : x ∈ P i) (hy : y ∈ P (i - 1)) (hxy : G.Adj x y) :
    outDegree G P x + inDegree G P y - n ≤ edgeTriangleCount G x y := by
  have hx' : x ∈ P ((i - 1) + 1) := by simpa [sub_add_cancel] using hx
  rw [edgeTriangleCount_comm G, Nat.add_comm]
  exact hP.add_sub_le_edgeTriangleCount_of_mem_add_one hy hx' hxy.symm

/-- Every pair of vertices in an `n`-balanced tripartite graph lies in at most `n` triangles. -/
theorem IsBalancedTripartiteWith.edgeTriangleCount_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} (hP : IsBalancedTripartiteWith G P n) (x y : V) :
    edgeTriangleCount G x y ≤ n := by
  by_cases hxy : G.Adj x y
  · obtain ⟨i, hi⟩ := hP.1.exists_mem x
    rcases hP.1.adj_imp_mem_add_one_or_sub_one hi hxy with hy1 | hy2
    · rw [hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hi hy1 hxy]
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        (inDegree_le_of_isBalancedTripartiteWith hP x)
    · rw [hP.1.edgeTriangleCount_eq_card_outNeighbors_inter_inNeighbors hi hy2 hxy]
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        (outDegree_le_of_isBalancedTripartiteWith hP x)
  · rw [edgeTriangleCount_of_not_adj hxy]; exact Nat.zero_le n

/-- Bijection between unordered triangles `G.cliqueFinset 3` of a tripartite graph and ordered
adjacent triples in `P 0 ×ˢ (P 1 ×ˢ P 2)`. -/
theorem IsTripartiteWith.card_cliqueFinset_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) :
    #(G.cliqueFinset 3) =
      #{p ∈ P 0 ×ˢ (P 1 ×ˢ P 2) | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2} := by
  symm; refine Finset.card_bij (fun p _ ↦ ({p.1, p.2.1, p.2.2} : Finset V)) ?_ ?_ ?_
  · intro ⟨a, b, c⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hp.2.1, hp.2.2.2, hp.2.2.1⟩)
  · intro ⟨a₁, b₁, c₁⟩ hp₁ ⟨a₂, b₂, c₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hmem : ∀ {i : ZMod 3} {u : V}, u ∈ P i → u ∈ ({a₂, b₂, c₂} : Finset V) →
        (i = 0 → u = a₂) ∧ (i = 1 → u = b₂) ∧ (i = 2 → u = c₂) := fun {i u} hu hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h <;> rcases hm with rfl | rfl | rfl
      exacts [rfl, False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.2.1) (by decide)),
        False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.2.2) (by decide)),
        False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.1) (by decide)), rfl,
        False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.2.2) (by decide)),
        False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.1) (by decide)),
        False.elim (absurd (hP.eq_of_mem_of_mem hu hp₂.1.2.1) (by decide)), rfl]
    exact Prod.ext ((hmem hp₁.1.1 (heq ▸ by simp)).1 rfl)
      (Prod.ext ((hmem hp₁.1.2.1 (heq ▸ by simp)).2.1 rfl)
        ((hmem hp₁.1.2.2 (heq ▸ by simp)).2.2 rfl))
  · intro t ht; rw [mem_cliqueFinset_iff] at ht
    have hpart : ∀ i : ZMod 3, #(t ∩ P i) ≤ 1 := fun i ↦ Finset.card_le_one.mpr fun u hu w hw ↦ by
      by_contra hne; rw [Finset.mem_inter] at hu hw
      exact hP.not_adj_of_mem hu.2 hw.2 (ht.1 hu.1 hw.1 hne)
    have hunion : t ∩ P 0 ∪ t ∩ P 1 ∪ t ∩ P 2 = t := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hv ↦ ?_⟩
      obtain ⟨i, hi⟩ := hP.exists_mem v; rcases zmod_three_cases i with rfl | rfl | rfl
      exacts [Or.inl (Or.inl ⟨hv, hi⟩), Or.inl (Or.inr ⟨hv, hi⟩), Or.inr ⟨hv, hi⟩]
    have hd : ∀ {i j : ZMod 3}, i ≠ j → Disjoint (t ∩ P i) (t ∩ P j) :=
      fun hij ↦ (hP.disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : #(t ∩ P 0) + #(t ∩ P 1) + #(t ∩ P 2) = 3 := by
      rw [← Finset.card_union_of_disjoint (hd (by decide)),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd (by decide),
          hd (by decide)⟩), hunion, ht.2]
    have hc0 := hpart 0; have hc1 := hpart 1; have hc2 := hpart 2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ P 0) = 1)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ P 1) = 1)
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ P 2) = 1)
    have ha' := Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)
    have hb' := Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)
    have hc' := Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)
    have hadj_ne : ∀ {u w : V} {i j : ZMod 3}, u ∈ t ∧ u ∈ P i → w ∈ t ∧ w ∈ P j → i ≠ j →
        G.Adj u w := fun hu hw hij ↦
      ht.1 hu.1 hw.1 fun h ↦ hij (hP.eq_of_mem_of_mem hu.2 (h ▸ hw.2))
    refine ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha'.2,
      Finset.mem_product.mpr ⟨hb'.2, hc'.2⟩⟩, hadj_ne ha' hb' (by decide),
      hadj_ne hb' hc' (by decide), hadj_ne ha' hc' (by decide)⟩,
      by rw [← hunion, ha, hb, hc]; ext u; simp⟩

@[simp, grind =] theorem card_cliqueFinset_three_completeEquipartiteGraph_three (n : ℕ) :
    #((completeEquipartiteGraph 3 n).cliqueFinset 3) = n ^ 3 := by
  rw [(isBalancedTripartiteWith_completeEquipartiteGraph_three n).1.card_cliqueFinset_three]
  have hfilter :
      {p ∈ equipartiteTripartition n 0 ×ˢ
          (equipartiteTripartition n 1 ×ˢ equipartiteTripartition n 2) |
        (completeEquipartiteGraph 3 n).Adj p.1 p.2.1 ∧
          (completeEquipartiteGraph 3 n).Adj p.2.1 p.2.2 ∧
          (completeEquipartiteGraph 3 n).Adj p.1 p.2.2} =
        equipartiteTripartition n 0 ×ˢ
          (equipartiteTripartition n 1 ×ˢ equipartiteTripartition n 2) := by
    refine Finset.filter_eq_self.mpr fun ⟨a, b, c⟩ hp ↦ ?_
    simp only [Finset.mem_product, mem_equipartiteTripartition_iff] at hp
    exact ⟨fun h ↦ absurd (hp.1.symm.trans ((congrArg (fun k : Fin 3 ↦ (k.val : ZMod 3)) h).trans
        hp.2.1)) (by decide),
      fun h ↦ absurd (hp.2.1.symm.trans ((congrArg (fun k : Fin 3 ↦ (k.val : ZMod 3)) h).trans
        hp.2.2)) (by decide),
      fun h ↦ absurd (hp.1.symm.trans ((congrArg (fun k : Fin 3 ↦ (k.val : ZMod 3)) h).trans
        hp.2.2)) (by decide)⟩
  rw [hfilter, Finset.card_product, Finset.card_product, card_equipartiteTripartition,
    card_equipartiteTripartition, card_equipartiteTripartition]; ring

/-! #### Extremal Triangle Function $f(n, t)$ -/

/-- Extremal minimum number $f(n, t)$ of triangles in a balanced tripartite graph $G = G_3(n)$
having minimum degree at least `n + t` (`0` if `t > n`). -/
noncomputable def minTrianglesBalancedTripartite (n t : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
    G ≤ completeEquipartiteGraph 3 n ∧ n + t ≤ G.minDegree ∧ #(G.cliqueFinset 3) = m}
theorem minTrianglesBalancedTripartite_def (n t : ℕ) :
    minTrianglesBalancedTripartite n t =
      sInf {m : ℕ | ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
        G ≤ completeEquipartiteGraph 3 n ∧ n + t ≤ G.minDegree ∧ #(G.cliqueFinset 3) = m} := rfl

private theorem card_cliqueFinset_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (e : G ≃g G') (k : ℕ) : #(G.cliqueFinset k) = #(G'.cliqueFinset k) := by
  refine Finset.card_bij (fun t _ ↦ t.map e.toEquiv.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h) ?_
  · intro t ht; rw [mem_cliqueFinset_iff] at ht ⊢
    refine ⟨fun x hx y hy hne ↦ ?_, by rw [Finset.card_map, ht.2]⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact e.map_rel_iff.mpr (ht.1 ha hb fun h ↦ hne (congrArg e.toEquiv h))
  · intro s hs; refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_cliqueFinset_iff] at hs ⊢
      refine ⟨fun x hx y hy hne ↦ ?_, by rw [Finset.card_map, hs.2]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact e.symm.map_rel_iff.mpr (hs.1 ha hb fun h ↦ hne (congrArg e.symm.toEquiv h))
    · ext w; rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
      change e (e.symm w) ∈ s ↔ w ∈ s; rw [e.apply_symm_apply]

/-- Any graph `G` satisfying `IsBalancedTripartite G n` and `n + t ≤ G.minDegree` has at least
`minTrianglesBalancedTripartite n t` triangles. -/
theorem minTrianglesBalancedTripartite_le_of_isBalancedTripartite {n t : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsBalancedTripartite G n) (hdeg : n + t ≤ G.minDegree) :
    minTrianglesBalancedTripartite n t ≤ #(G.cliqueFinset 3) := by
  classical
  obtain ⟨_, hP⟩ := hG; obtain ⟨G', hle, ⟨e⟩⟩ := hP.exists_iso_le_completeEquipartiteGraph
  have hdeg' : n + t ≤ G'.minDegree := by rwa [← e.minDegree_eq]
  rw [card_cliqueFinset_eq_of_iso e 3, minTrianglesBalancedTripartite_def]
  exact Nat.sInf_le ⟨G', inferInstance, hle, hdeg', rfl⟩

/-- For `t ≤ n`, `k ≤ minTrianglesBalancedTripartite n t` iff every spanning subgraph
`G ≤ completeEquipartiteGraph 3 n` of minimum degree at least `n + t` has at least `k`
triangles. -/
theorem le_minTrianglesBalancedTripartite_iff {n t k : ℕ} (ht : t ≤ n) :
    k ≤ minTrianglesBalancedTripartite n t ↔
      ∀ (G : SimpleGraph (Fin 3 × Fin n)) [DecidableRel G.Adj],
        G ≤ completeEquipartiteGraph 3 n → n + t ≤ G.minDegree → k ≤ #(G.cliqueFinset 3) := by
  refine ⟨fun hk G _ hle hdeg ↦ hk.trans
    (minTrianglesBalancedTripartite_le_of_isBalancedTripartite G
      (isBalancedTripartite_of_le_completeEquipartiteGraph_three hle) hdeg), fun h ↦ ?_⟩
  have hK_deg : n + t ≤ (completeEquipartiteGraph 3 n).minDegree := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.eq_zero_of_le_zero ht]
    · have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
      have hreg : (completeEquipartiteGraph 3 n).IsRegularOfDegree (2 * n) :=
        fun v ↦ by simpa using degree_completeEquipartiteGraph v
      rw [hreg.minDegree_eq]; omega
  obtain ⟨G, instG, hle, hdeg, hm⟩ := Nat.sInf_mem
    (⟨_, completeEquipartiteGraph 3 n, inferInstance, le_rfl, hK_deg, rfl⟩ :
      {m : ℕ | ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
        G ≤ completeEquipartiteGraph 3 n ∧ n + t ≤ G.minDegree ∧ #(G.cliqueFinset 3) = m}.Nonempty)
  rw [minTrianglesBalancedTripartite_def, ← hm]; exact h G hle hdeg

/-! #### Heavy Oriented Neighbors $\widetilde{D}^\pm_{G, \alpha}(v)$ -/

/-- Triangle-heavy out-neighbors $\widetilde{D}^+_{G, \alpha}(v)$ of `v`. -/
noncomputable def heavyOutNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) : Finset V :=
  (outNeighbors G P v).filter fun w ↦ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ)
theorem heavyOutNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) :
    heavyOutNeighbors G P n α v =
      (outNeighbors G P v).filter fun w ↦ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ) := rfl

/-- Triangle-heavy in-neighbors $\widetilde{D}^-_{G, \alpha}(v)$ of `v`. -/
noncomputable def heavyInNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) : Finset V :=
  (inNeighbors G P v).filter fun w ↦ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ)
theorem heavyInNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) :
    heavyInNeighbors G P n α v =
      (inNeighbors G P v).filter fun w ↦ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ) := rfl

@[simp, grind =] theorem mem_heavyOutNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} {α : ℝ} {v w : V} :
    w ∈ heavyOutNeighbors G P n α v ↔
      w ∈ outNeighbors G P v ∧ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ) := Finset.mem_filter
@[simp, grind =] theorem mem_heavyInNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} {α : ℝ} {v w : V} :
    w ∈ heavyInNeighbors G P n α v ↔
      w ∈ inNeighbors G P v ∧ α * (n : ℝ) ≤ (edgeTriangleCount G v w : ℝ) := Finset.mem_filter
@[simp, grind =] theorem heavyOutNeighbors_reverseTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) :
    heavyOutNeighbors G (reverseTripartition P) n α v = heavyInNeighbors G P n α v := by
  simp [heavyOutNeighbors, heavyInNeighbors]
@[simp, grind =] theorem heavyInNeighbors_reverseTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (n : ℕ) (α : ℝ) (v : V) :
    heavyInNeighbors G (reverseTripartition P) n α v = heavyOutNeighbors G P n α v := by
  simp [heavyOutNeighbors, heavyInNeighbors]
@[simp, grind =] theorem heavyOutNeighbors_shiftTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (k : ZMod 3)
    (n : ℕ) (α : ℝ) (v : V) :
    heavyOutNeighbors G (shiftTripartition P k) n α v = heavyOutNeighbors G P n α v := by
  simp [heavyOutNeighbors]
@[simp, grind =] theorem heavyInNeighbors_shiftTripartition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V) (k : ZMod 3)
    (n : ℕ) (α : ℝ) (v : V) :
    heavyInNeighbors G (shiftTripartition P k) n α v = heavyInNeighbors G P n α v := by
  simp [heavyInNeighbors]

/-! #### $K_3(s)$ Containment in Tripartite Graphs -/

/-- Three finite vertex subsets `A, B, C : Finset W` of cardinality `s` that are pairwise
`G.IsCompleteBetween` give a copy of `completeEquipartiteGraph 3 s` in `G`. -/
theorem completeEquipartiteGraph_three_isContained_of_parts {W : Type*} {G : SimpleGraph W}
    {A B C : Finset W} {s : ℕ} (hA : #A = s) (hB : #B = s) (hC : #C = s)
    (hAB : G.IsCompleteBetween (A : Set W) (B : Set W))
    (hBC : G.IsCompleteBetween (B : Set W) (C : Set W))
    (hAC : G.IsCompleteBetween (A : Set W) (C : Set W)) :
    completeEquipartiteGraph 3 s ⊑ G := by
  let e₀ : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let e₁ : Fin s ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let e₂ : Fin s ≃ C := (Fintype.equivFinOfCardEq (by simp [hC])).symm
  let f : Fin 3 × Fin s → W := fun ⟨i, j⟩ ↦
    match i with | 0 => (e₀ j).1 | 1 => (e₁ j).1 | 2 => (e₂ j).1
  have hadj : ∀ {p q : Fin 3 × Fin s}, p.1 ≠ q.1 → G.Adj (f p) (f q) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne; fin_cases i₁ <;> fin_cases i₂
    exacts [False.elim (hne rfl), hAB (e₀ j₁).2 (e₁ j₂).2, hAC (e₀ j₁).2 (e₂ j₂).2,
      (hAB (e₀ j₂).2 (e₁ j₁).2).symm, False.elim (hne rfl), hBC (e₁ j₁).2 (e₂ j₂).2,
      (hAC (e₀ j₂).2 (e₂ j₁).2).symm, (hBC (e₁ j₂).2 (e₂ j₁).2).symm, False.elim (hne rfl)]
  refine ⟨⟨⟨f, fun {p q} h ↦ hadj h⟩, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ ?_⟩⟩
  change f (i₁, j₁) = f (i₂, j₂) at heq
  by_cases hi : i₁ = i₂
  · subst hi; fin_cases i₁
    exacts [Prod.ext rfl (e₀.injective (Subtype.ext heq)),
      Prod.ext rfl (e₁.injective (Subtype.ext heq)),
      Prod.ext rfl (e₂.injective (Subtype.ext heq))]
  · exact False.elim ((@hadj (i₁, j₁) (i₂, j₂) hi).ne heq)

/-- In a tripartite graph `G` with tripartition `P`, `completeEquipartiteGraph 3 s ⊑ G` holds iff
`P 0`, `P 1`, `P 2` contain subsets `A, B, C` of cardinality `s` pairwise `G.IsCompleteBetween`. -/
theorem completeEquipartiteGraph_three_isContained_iff_of_isTripartiteWith
    {G : SimpleGraph V} {P : ZMod 3 → Finset V} {s : ℕ} (hP : IsTripartiteWith G P) :
    completeEquipartiteGraph 3 s ⊑ G ↔
      ∃ A ⊆ P 0, ∃ B ⊆ P 1, ∃ C ⊆ P 2,
        #A = s ∧ #B = s ∧ #C = s ∧
        G.IsCompleteBetween (A : Set V) (B : Set V) ∧
        G.IsCompleteBetween (B : Set V) (C : Set V) ∧
        G.IsCompleteBetween (A : Set V) (C : Set V) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨A, _, B, _, C, _, hA, hB, hC, hAB, hBC, hAC⟩ ↦
    completeEquipartiteGraph_three_isContained_of_parts hA hB hC hAB hBC hAC⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, ∅, Finset.empty_subset _,
      Finset.card_empty, Finset.card_empty, Finset.card_empty,
      by simp [IsCompleteBetween], by simp [IsCompleteBetween], by simp [IsCompleteBetween]⟩
  · let j₀ : Fin s := ⟨0, hs⟩
    let col : Fin 3 → ZMod 3 := fun i ↦ Classical.choose (hP.exists_mem (f (i, j₀)))
    have hcol_mem : ∀ i : Fin 3, f (i, j₀) ∈ P (col i) :=
      fun i ↦ Classical.choose_spec (hP.exists_mem (f (i, j₀)))
    have hcol_inj : Function.Injective col := fun i₁ i₂ heq ↦ by
      by_contra hne; exact hP.ne_of_adj (hcol_mem i₁) (hcol_mem i₂) (f.toHom.map_adj hne) heq
    have hcol_bij : Function.Bijective col :=
      (Fintype.bijective_iff_injective_and_card col).mpr ⟨hcol_inj, by decide⟩
    let σ : ZMod 3 ≃ Fin 3 := (Equiv.ofBijective col hcol_bij).symm
    have hcol_σ : ∀ m : ZMod 3, col (σ m) = m := Equiv.ofBijective_apply_symm_apply col hcol_bij
    have hf_part : ∀ (i : Fin 3) (j : Fin s), f (i, j) ∈ P (col i) := fun i j ↦ by
      obtain ⟨m, hm⟩ := hP.exists_mem (f (i, j))
      have hm_eq : σ m = i := by
        by_contra hne
        have hadj : G.Adj (f (i, j)) (f (σ m, j₀)) := f.toHom.map_adj (fun h ↦ hne h.symm)
        have hmem' : f (σ m, j₀) ∈ P (col (σ m)) := hcol_mem (σ m)
        rw [hcol_σ m] at hmem'; exact hP.not_adj_of_mem hm hmem' hadj
      have hcm : m = col i := by rw [← hcol_σ m, hm_eq]
      rwa [← hcm]
    let partSet : ZMod 3 → Finset V := fun m ↦
      Finset.univ.map ⟨fun j : Fin s ↦ f (σ m, j),
        fun j₁ j₂ h ↦ congrArg Prod.snd (f.injective h)⟩
    have hpart_sub : ∀ m : ZMod 3, partSet m ⊆ P m := fun m v hv ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
      have hmem : f (σ m, j) ∈ P (col (σ m)) := hf_part (σ m) j; rwa [hcol_σ m] at hmem
    have hcomp : ∀ {m₁ m₂ : ZMod 3}, m₁ ≠ m₂ →
        G.IsCompleteBetween (partSet m₁ : Set V) (partSet m₂ : Set V) := by
      intro m₁ m₂ hne u hu w hw
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
      exact f.toHom.map_adj (σ.injective.ne hne)
    exact ⟨partSet 0, hpart_sub 0, partSet 1, hpart_sub 1, partSet 2, hpart_sub 2,
      by simp [partSet], by simp [partSet], by simp [partSet],
      hcomp (by decide), hcomp (by decide), hcomp (by decide)⟩

end TrianglesAndContainment

/-! ### 5. Non-Vacuity and Benchmark Sanity Checks on $K_3(2)$ -/

section Benchmarks

/-- Benchmark check on `completeEquipartiteGraph 3 2` ($K_3(2)$): minimum degree `4`, minimum
out-, in-, and partial degrees `2`, `8` triangles, `minTrianglesBalancedTripartite 2 2 = 8`, and
containment separation between `K_3(2)` and `K_3(3)`. -/
theorem completeEquipartiteGraph_three_two_benchmarks :
    (IsBalancedTripartite (completeEquipartiteGraph 3 2)) 2 ∧
      (completeEquipartiteGraph 3 2).minDegree = 4 ∧
      (minOutDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) = 2 ∧
      (minInDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) = 2 ∧
      (minPartialDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) = 2 ∧
      #((completeEquipartiteGraph 3 2).cliqueFinset 3) = 8 ∧
      minTrianglesBalancedTripartite 2 2 = 8 ∧
      (completeEquipartiteGraph 3 2 ⊑ completeEquipartiteGraph 3 2) ∧
      ¬ (completeEquipartiteGraph 3 3 ⊑ completeEquipartiteGraph 3 2) := by
  have hB := isBalancedTripartiteWith_completeEquipartiteGraph_three 2
  have hne : Nonempty (Fin 3 × Fin 2) := ⟨(0, 0)⟩
  have hreg : (completeEquipartiteGraph 3 2).IsRegularOfDegree 4 :=
    fun v ↦ by simpa using degree_completeEquipartiteGraph v
  have hout : ∀ v : Fin 3 × Fin 2,
      (outDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) v = 2 := fun v ↦ by
    have hin := inDegree_le_of_isBalancedTripartiteWith hB v
    have hout_le := outDegree_le_of_isBalancedTripartiteWith hB v
    have hsum := outDegree_add_inDegree_eq_degree hB.1 v
    rw [hreg v] at hsum; omega
  have hin : ∀ v : Fin 3 × Fin 2,
      (inDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) v = 2 := fun v ↦ by
    have hsum := outDegree_add_inDegree_eq_degree hB.1 v
    rw [hreg v, hout v] at hsum; omega
  have hminOut : (minOutDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) = 2 :=
    le_antisymm
      (((minOutDegree_le_outDegree (completeEquipartiteGraph 3 2)) _ (0, 0)).trans_eq (hout (0, 0)))
      (((le_minOutDegree_iff (completeEquipartiteGraph 3 2)) _).mpr fun v ↦ (hout v).ge)
  have hminIn : (minInDegree (completeEquipartiteGraph 3 2)) (equipartiteTripartition 2) = 2 :=
    le_antisymm
      (((minInDegree_le_inDegree (completeEquipartiteGraph 3 2)) _ (0, 0)).trans_eq (hin (0, 0)))
      (((le_minInDegree_iff (completeEquipartiteGraph 3 2)) _).mpr fun v ↦ (hin v).ge)
  have hminD : (completeEquipartiteGraph 3 2).minDegree = 4 := hreg.minDegree_eq
  have hf22 : minTrianglesBalancedTripartite 2 2 = 8 := by
    apply le_antisymm
    · exact (minTrianglesBalancedTripartite_le_of_isBalancedTripartite
        (completeEquipartiteGraph 3 2) hB.isBalancedTripartite (by omega)).trans_eq (by simp)
    · rw [le_minTrianglesBalancedTripartite_iff (le_refl 2)]
      let instK : DecidableRel (completeEquipartiteGraph 3 2).Adj := inferInstance
      intro G instG hle hdeg
      have heq : G = completeEquipartiteGraph 3 2 := by
        apply le_antisymm hle; by_contra hnot
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨edgeFinset_mono hle,
          fun he ↦ hnot (le_of_eq (edgeFinset_inj.mp he).symm)⟩)
        have hsumG := G.sum_degrees_eq_twice_card_edges
        have hcardK : #(completeEquipartiteGraph 3 2).edgeFinset = 12 := by
          simpa using card_edgeFinset_completeEquipartiteGraph (r := 3) (t := 2)
        have hsum_ge : 24 ≤ ∑ v : Fin 3 × Fin 2, G.degree v :=
          (by simp : 24 = ∑ _v : Fin 3 × Fin 2, 4).trans_le
            (Finset.sum_le_sum fun v _ ↦ hdeg.trans (G.minDegree_le_degree v))
        omega
      subst heq; have hI : instG = instK := Subsingleton.elim _ _; rw [hI]
      exact le_of_eq (card_cliqueFinset_three_completeEquipartiteGraph_three 2).symm
  refine ⟨hB.isBalancedTripartite, hminD, hminOut, hminIn, ?_, by simp, hf22, IsContained.rfl, ?_⟩
  · rw [hB.1.minPartialDegree_eq_min, hminOut, hminIn, min_self]
  · rw [completeEquipartiteGraph_three_isContained_iff_of_isTripartiteWith hB.1]
    rintro ⟨A, hAsub, _, _, _, _, hAcard, -⟩
    have hle := (Finset.card_le_card hAsub).trans_eq (hB.2 0); omega

end Benchmarks

end Papers.arxiv_2411_19773
