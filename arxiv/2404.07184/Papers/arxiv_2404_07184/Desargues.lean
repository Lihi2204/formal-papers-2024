/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze, "Homology of Moment Frames",
arXiv:2404.07184 (v1), https://arxiv.org/abs/2404.07184v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_07184.Examples

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concurrent and Perturbed Desargues Frameworks (Example 12, Figure 4)

This module formalizes Example 12 and Figure 4 of Cooperband, McRobie, Millar, and Schulze,
*Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Perspective concurrent Desargues framework (`desarguesGraph`,
   `desarguesConcurrentFramework`, `desarguesAxialStressCoeff`,
   `desargues_concurrent_homology_dimensions`)**: verifies all six cosheaf homology dimensions
   and map ranks in Figure 4(b) (`dim H_1(F) = 1`, `dim H_0(F) = 4`, `dim H_1(M) = 12`,
   `dim H_0(M) = 3`, `dim H_1(N) = 12`, `dim H_0(N) = 0`, `rank φ_* = 1`, `rank π_* = 11`) for
   the 6-vertex, 9-edge perspective Desargues framework in `ℝ^2`.
2. **Non-concurrent perturbed Desargues framework (`desarguesPerturbedFramework`,
   `desargues_perturbed_homology_dimensions`)**: verifies that shifting one vertex to break
   projective concurrency drops `dim H_1(F)` from `1` to `0` and `dim H_0(F)` from `4` to `3`,
   while `π_* : H_1(M) → H_1(N)` becomes an isomorphism of rank `12`.

## Main declarations

* `Papers.arxiv_2404_07184.desarguesGraph`,
  `Papers.arxiv_2404_07184.desarguesGraph_connected`,
  `Papers.arxiv_2404_07184.card_desarguesGraph_edgeSet`: the 6-vertex, 9-edge triangular-prism
  Desargues graph.
* `Papers.arxiv_2404_07184.desarguesConcurrentFramework`,
  `Papers.arxiv_2404_07184.desarguesAxialStressCoeff`,
  `Papers.arxiv_2404_07184.desargues_concurrent_homology_dimensions`: concurrent Desargues
  framework and Figure 4(b) homology/rank table.
* `Papers.arxiv_2404_07184.desarguesPerturbedFramework`,
  `Papers.arxiv_2404_07184.desargues_perturbed_homology_dimensions`: non-concurrent perturbed
  Desargues framework and rank shift.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 5.1, Example 12, Figure 4: `desarguesGraph`,
    `desarguesConcurrentFramework`, `desargues_concurrent_homology_dimensions`,
    `desarguesPerturbedFramework`, `desargues_perturbed_homology_dimensions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07184

open SimpleGraph PaperLib.SimpleGraph

/-! ### Example 12 (Figure 4): Concurrent and Perturbed Desargues Frameworks -/

section DesarguesFrame

private lemma des_vec2_eq_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma des_edgeContribution_dst {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]
    (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) {v : V} (hv : orient.dst e = v) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v =
      K.extendMap e v (hv ▸ orient.dst_mem e) x := by
  subst hv
  exact K.edgeContribution_dst orient e x

private lemma des_edgeContribution_src {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]
    (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) {v : V} (hv : orient.src e = v) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v =
      - K.extendMap e v (hv ▸ orient.src_mem e) x := by
  subst hv
  exact K.edgeContribution_src orient e x

/-- The 6-vertex, 9-edge Desargues triangular-prism graph (`K_3 □ K_2`) on `Fin 6`, consisting of
two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by three bars `{0, 3}, {1, 4}, {2, 5}`. -/
@[expose] def desarguesGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5)

instance : DecidableRel desarguesGraph.Adj := fun i j ↦ by
  unfold desarguesGraph SimpleGraph.fromRel
  infer_instance

theorem desarguesGraph_connected : desarguesGraph.Connected where
  preconnected i j := by
    have h01 : desarguesGraph.Adj 0 1 := by decide
    have h02 : desarguesGraph.Adj 0 2 := by decide
    have h03 : desarguesGraph.Adj 0 3 := by decide
    have h34 : desarguesGraph.Adj 3 4 := by decide
    have h35 : desarguesGraph.Adj 3 5 := by decide
    have hr0 : ∀ k : Fin 6, desarguesGraph.Reachable 0 k := by
      intro k
      fin_cases k
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
      · exact h03.reachable.trans h34.reachable
      · exact h03.reachable.trans h35.reachable
    exact (hr0 i).symm.trans (hr0 j)
  nonempty := ⟨0⟩

theorem card_desarguesGraph_edgeSet : Fintype.card desarguesGraph.edgeSet = 9 := by
  decide

private def desE01 : desarguesGraph.edgeSet := ⟨s(0, 1), by decide⟩
private def desE12 : desarguesGraph.edgeSet := ⟨s(1, 2), by decide⟩
private def desE20 : desarguesGraph.edgeSet := ⟨s(2, 0), by decide⟩
private def desE34 : desarguesGraph.edgeSet := ⟨s(3, 4), by decide⟩
private def desE45 : desarguesGraph.edgeSet := ⟨s(4, 5), by decide⟩
private def desE53 : desarguesGraph.edgeSet := ⟨s(5, 3), by decide⟩
private def desE03 : desarguesGraph.edgeSet := ⟨s(0, 3), by decide⟩
private def desE14 : desarguesGraph.edgeSet := ⟨s(1, 4), by decide⟩
private def desE25 : desarguesGraph.edgeSet := ⟨s(2, 5), by decide⟩

private lemma desarguesGraph_univ_edgeSet :
    (Finset.univ : Finset desarguesGraph.edgeSet) =
      {desE01, desE12, desE20, desE34, desE45, desE53, desE03, desE14, desE25} := by
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet] at hs
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hs (by decide)
      | simp [desE01, desE12, desE20, desE34, desE45, desE53, desE03, desE14, desE25, Sym2.eq_swap]

/-- Perspective Desargues configuration in `ℝ^2` whose three bars `{0, 3}, {1, 4}, {2, 5}` meet
concurrently at the origin `(0, 0)`. -/
noncomputable def desarguesConcurrentFramework : BarJointFramework (Fin 6) desarguesGraph 2 where
  pos i := match i with
    | 0 => vec2 0 2
    | 1 => vec2 (-2) (-1)
    | 2 => vec2 2 (-1)
    | 3 => vec2 0 1
    | 4 => vec2 (-1) (-1 / 2)
    | 5 => vec2 1 (-1 / 2)
  nondegenerate := by
    intro i j hij hpos
    rw [des_vec2_eq_iff] at hpos
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [vec2_zero, vec2_one] at hpos; norm_num at hpos)

/-- Perturbed non-concurrent Desargues configuration in `ℝ^2` obtained by shifting vertex `3`
from `(0, 1)` to `(1, 1)` so the three bars `{0, 3}, {1, 4}, {2, 5}` are no longer concurrent. -/
noncomputable def desarguesPerturbedFramework : BarJointFramework (Fin 6) desarguesGraph 2 where
  pos i := match i with
    | 0 => vec2 0 2
    | 1 => vec2 (-2) (-1)
    | 2 => vec2 2 (-1)
    | 3 => vec2 1 1
    | 4 => vec2 (-1) (-1 / 2)
    | 5 => vec2 1 (-1 / 2)
  nondegenerate := by
    intro i j hij hpos
    rw [des_vec2_eq_iff] at hpos
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [vec2_zero, vec2_one] at hpos; norm_num at hpos)

/-- Canonical orientation of `desarguesGraph` (`0→1→2→0`, `3→4→5→3`, `0→3`, `1→4`, `2→5`). -/
def desarguesOrient : desarguesGraph.EdgeOrientation where
  src e :=
    if s(0, 1) = e.1 then 0
    else if s(1, 2) = e.1 then 1
    else if s(2, 0) = e.1 then 2
    else if s(3, 4) = e.1 then 3
    else if s(4, 5) = e.1 then 4
    else if s(5, 3) = e.1 then 5
    else if s(0, 3) = e.1 then 0
    else if s(1, 4) = e.1 then 1
    else 2
  dst e :=
    if s(0, 1) = e.1 then 1
    else if s(1, 2) = e.1 then 2
    else if s(2, 0) = e.1 then 0
    else if s(3, 4) = e.1 then 4
    else if s(4, 5) = e.1 then 5
    else if s(5, 3) = e.1 then 3
    else if s(0, 3) = e.1 then 3
    else if s(1, 4) = e.1 then 4
    else 5
  mk_eq e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at hs
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hs (by decide)
        | simp [Sym2.eq_swap]

private lemma desConcDir_e01 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE01 = vec2 (-2) (-3) := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE01]; norm_num

private lemma desConcDir_e12 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE12 = vec2 4 0 := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE12]; norm_num

private lemma desConcDir_e20 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE20 = vec2 (-2) 3 := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE20]; norm_num

private lemma desConcDir_e34 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE34 = vec2 (-1) (-3 / 2) := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE34]; norm_num

private lemma desConcDir_e45 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE45 = vec2 2 0 := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE45]; norm_num

private lemma desConcDir_e53 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE53 = vec2 (-1) (3 / 2) := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE53]; norm_num

private lemma desConcDir_e03 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE03 = vec2 0 (-1) := by
  ext i; fin_cases i <;> simp [desarguesConcurrentFramework, desarguesOrient, desE03]; norm_num

private lemma desConcDir_e14 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE14 = vec2 1 (1 / 2) := by
  ext i; fin_cases i <;>
    (simp [desarguesConcurrentFramework, desarguesOrient, desE14]; norm_num)

private lemma desConcDir_e25 :
    edgeDirection desarguesConcurrentFramework desarguesOrient desE25 = vec2 (-1) (1 / 2) := by
  ext i; fin_cases i <;>
    (simp [desarguesConcurrentFramework, desarguesOrient, desE25]; norm_num)

private lemma desPertDir_e01 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE01 = vec2 (-2) (-3) := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE01]; norm_num

private lemma desPertDir_e12 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE12 = vec2 4 0 := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE12]; norm_num

private lemma desPertDir_e20 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE20 = vec2 (-2) 3 := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE20]; norm_num

private lemma desPertDir_e34 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE34 = vec2 (-2) (-3 / 2) := by
  ext i; fin_cases i <;>
    (simp [desarguesPerturbedFramework, desarguesOrient, desE34]; norm_num)

private lemma desPertDir_e45 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE45 = vec2 2 0 := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE45]; norm_num

private lemma desPertDir_e53 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE53 = vec2 0 (3 / 2) := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE53]; norm_num

private lemma desPertDir_e03 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE03 = vec2 1 (-1) := by
  ext i; fin_cases i <;> simp [desarguesPerturbedFramework, desarguesOrient, desE03]; norm_num

private lemma desPertDir_e14 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE14 = vec2 1 (1 / 2) := by
  ext i; fin_cases i <;>
    (simp [desarguesPerturbedFramework, desarguesOrient, desE14]; norm_num)

private lemma desPertDir_e25 :
    edgeDirection desarguesPerturbedFramework desarguesOrient desE25 = vec2 (-1) (1 / 2) := by
  ext i; fin_cases i <;>
    (simp [desarguesPerturbedFramework, desarguesOrient, desE25]; norm_num)

private lemma desarguesEdge_cases (e : desarguesGraph.edgeSet) :
    e = desE01 ∨ e = desE12 ∨ e = desE20 ∨
    e = desE34 ∨ e = desE45 ∨ e = desE53 ∨
    e = desE03 ∨ e = desE14 ∨ e = desE25 := by
  have hmem : e ∈ (Finset.univ : Finset desarguesGraph.edgeSet) := Finset.mem_univ e
  rw [desarguesGraph_univ_edgeSet] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma desargues_sum_edges {M : Type*} [AddCommMonoid M]
    (f : desarguesGraph.edgeSet → M) :
    ∑ e : desarguesGraph.edgeSet, f e =
      f desE01 + f desE12 + f desE20 +
      f desE34 + f desE45 + f desE53 +
      f desE03 + f desE14 + f desE25 := by
  rw [desarguesGraph_univ_edgeSet,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

private lemma desOrient_src_e01 : desarguesOrient.src desE01 = 0 := by decide
private lemma desOrient_dst_e01 : desarguesOrient.dst desE01 = 1 := by decide
private lemma desOrient_src_e12 : desarguesOrient.src desE12 = 1 := by decide
private lemma desOrient_dst_e12 : desarguesOrient.dst desE12 = 2 := by decide
private lemma desOrient_src_e20 : desarguesOrient.src desE20 = 2 := by decide
private lemma desOrient_dst_e20 : desarguesOrient.dst desE20 = 0 := by decide
private lemma desOrient_src_e34 : desarguesOrient.src desE34 = 3 := by decide
private lemma desOrient_dst_e34 : desarguesOrient.dst desE34 = 4 := by decide
private lemma desOrient_src_e45 : desarguesOrient.src desE45 = 4 := by decide
private lemma desOrient_dst_e45 : desarguesOrient.dst desE45 = 5 := by decide
private lemma desOrient_src_e53 : desarguesOrient.src desE53 = 5 := by decide
private lemma desOrient_dst_e53 : desarguesOrient.dst desE53 = 3 := by decide
private lemma desOrient_src_e03 : desarguesOrient.src desE03 = 0 := by decide
private lemma desOrient_dst_e03 : desarguesOrient.dst desE03 = 3 := by decide
private lemma desOrient_src_e14 : desarguesOrient.src desE14 = 1 := by decide
private lemma desOrient_dst_e14 : desarguesOrient.dst desE14 = 4 := by decide
private lemma desOrient_src_e25 : desarguesOrient.src desE25 = 2 := by decide
private lemma desOrient_dst_e25 : desarguesOrient.dst desE25 = 5 := by decide

private lemma desarguesForceBoundary_eq (F : BarJointFramework (Fin 6) desarguesGraph 2)
    (w : (forceCosheaf F desarguesOrient).Chain1) :
    (forceCosheaf F desarguesOrient).boundary desarguesOrient w 0 =
        w desE20 • edgeDirection F desarguesOrient desE20 -
          w desE01 • edgeDirection F desarguesOrient desE01 -
          w desE03 • edgeDirection F desarguesOrient desE03 ∧
      (forceCosheaf F desarguesOrient).boundary desarguesOrient w 1 =
        w desE01 • edgeDirection F desarguesOrient desE01 -
          w desE12 • edgeDirection F desarguesOrient desE12 -
          w desE14 • edgeDirection F desarguesOrient desE14 ∧
      (forceCosheaf F desarguesOrient).boundary desarguesOrient w 2 =
        w desE12 • edgeDirection F desarguesOrient desE12 -
          w desE20 • edgeDirection F desarguesOrient desE20 -
          w desE25 • edgeDirection F desarguesOrient desE25 ∧
      (forceCosheaf F desarguesOrient).boundary desarguesOrient w 3 =
        w desE53 • edgeDirection F desarguesOrient desE53 +
          w desE03 • edgeDirection F desarguesOrient desE03 -
          w desE34 • edgeDirection F desarguesOrient desE34 ∧
      (forceCosheaf F desarguesOrient).boundary desarguesOrient w 4 =
        w desE34 • edgeDirection F desarguesOrient desE34 +
          w desE14 • edgeDirection F desarguesOrient desE14 -
          w desE45 • edgeDirection F desarguesOrient desE45 ∧
      (forceCosheaf F desarguesOrient).boundary desarguesOrient w 5 =
        w desE45 • edgeDirection F desarguesOrient desE45 +
          w desE25 • edgeDirection F desarguesOrient desE25 -
          w desE53 • edgeDirection F desarguesOrient desE53 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      des_edgeContribution_src _ _ desE01 desOrient_src_e01,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE20 desOrient_dst_e20,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_src _ _ desE03 desOrient_src_e03,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide)]
    simp only [LinearMap.toSpanSingleton_apply, add_zero]
    abel
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      des_edgeContribution_dst _ _ desE01 desOrient_dst_e01,
      des_edgeContribution_src _ _ desE12 desOrient_src_e12,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_src _ _ desE14 desOrient_src_e14,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide)]
    simp only [LinearMap.toSpanSingleton_apply, add_zero]
    abel
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE12 desOrient_dst_e12,
      des_edgeContribution_src _ _ desE20 desOrient_src_e20,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_src _ _ desE25 desOrient_src_e25]
    simp only [LinearMap.toSpanSingleton_apply, add_zero, zero_add]
    abel
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_src _ _ desE34 desOrient_src_e34,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE53 desOrient_dst_e53,
      des_edgeContribution_dst _ _ desE03 desOrient_dst_e03,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide)]
    simp only [LinearMap.toSpanSingleton_apply, add_zero, zero_add]
    abel
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE34 desOrient_dst_e34,
      des_edgeContribution_src _ _ desE45 desOrient_src_e45,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE14 desOrient_dst_e14,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide)]
    simp only [LinearMap.toSpanSingleton_apply, add_zero, zero_add]
    abel
  · rw [CellularCosheaf.boundary_apply, desargues_sum_edges,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE45 desOrient_dst_e45,
      des_edgeContribution_src _ _ desE53 desOrient_src_e53,
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
      des_edgeContribution_dst _ _ desE25 desOrient_dst_e25]
    simp only [LinearMap.toSpanSingleton_apply, add_zero, zero_add]
    abel

/-- The generator of the `1`-dimensional axial self-stress space `H_1(F)` on the perspective
Desargues configuration (`-3` on `{0,3}, {1,4}, {2,5}`, `1/2` on `{0,1}, {1,2}, {2,0}`, `-1` on
`{3,4}, {4,5}, {5,3}`). -/
noncomputable def desarguesAxialStressCoeff (e : desarguesGraph.edgeSet) : ℝ :=
  if s(0, 3) = e.1 ∨ s(1, 4) = e.1 ∨ s(2, 5) = e.1 then -3
  else if s(0, 1) = e.1 ∨ s(1, 2) = e.1 ∨ s(2, 0) = e.1 then 1 / 2
  else -1

private lemma desarguesAxialStress_mem_h1 :
    desarguesAxialStressCoeff ∈
      (forceCosheaf desarguesConcurrentFramework desarguesOrient).H1 desarguesOrient := by
  rw [CellularCosheaf.mem_h1_iff]
  rcases desarguesForceBoundary_eq desarguesConcurrentFramework desarguesAxialStressCoeff with
    ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
  funext v
  fin_cases v
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 0 = 0
    rw [hv0, desConcDir_e20, desConcDir_e01, desConcDir_e03, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE20, desE01, desE03]; norm_num
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 1 = 0
    rw [hv1, desConcDir_e01, desConcDir_e12, desConcDir_e14, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE01, desE12, desE14]; norm_num
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 2 = 0
    rw [hv2, desConcDir_e12, desConcDir_e20, desConcDir_e25, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE12, desE20, desE25]; norm_num
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 3 = 0
    rw [hv3, desConcDir_e53, desConcDir_e03, desConcDir_e34, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE53, desE03, desE34]; norm_num
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 4 = 0
    rw [hv4, desConcDir_e34, desConcDir_e14, desConcDir_e45, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE34, desE14, desE45]; norm_num
  · change (forceCosheaf desarguesConcurrentFramework desarguesOrient).boundary desarguesOrient
      desarguesAxialStressCoeff 5 = 0
    rw [hv5, desConcDir_e45, desConcDir_e25, desConcDir_e53, des_vec2_eq_iff]
    simp [desarguesAxialStressCoeff, desE45, desE25, desE53]; norm_num

private lemma desarguesConcurrent_forceH1_eq_span :
    (forceCosheaf desarguesConcurrentFramework desarguesOrient).H1 desarguesOrient =
      Submodule.span ℝ {desarguesAxialStressCoeff} := by
  apply le_antisymm
  · intro w hw
    rw [CellularCosheaf.mem_h1_iff] at hw
    rw [Submodule.mem_span_singleton]
    refine ⟨(-1 / 3 : ℝ) * w desE03, ?_⟩
    rcases desarguesForceBoundary_eq desarguesConcurrentFramework w with
      ⟨hv0, hv1, hv2, hv3, hv4, _⟩
    rw [congr_fun hw 0, desConcDir_e20, desConcDir_e01, desConcDir_e03, des_vec2_eq_iff] at hv0
    rw [congr_fun hw 1, desConcDir_e01, desConcDir_e12, desConcDir_e14, des_vec2_eq_iff] at hv1
    rw [congr_fun hw 2, desConcDir_e12, desConcDir_e20, desConcDir_e25, des_vec2_eq_iff] at hv2
    rw [congr_fun hw 3, desConcDir_e53, desConcDir_e03, desConcDir_e34, des_vec2_eq_iff] at hv3
    rw [congr_fun hw 4, desConcDir_e34, desConcDir_e14, desConcDir_e45, des_vec2_eq_iff] at hv4
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply,
      smul_eq_mul, vec2_zero, vec2_one] at hv0 hv1 hv2 hv3 hv4
    rcases hv0 with ⟨hv0x, hv0y⟩
    rcases hv1 with ⟨hv1x, hv1y⟩
    rcases hv2 with ⟨_, hv2y⟩
    rcases hv3 with ⟨hv3x, hv3y⟩
    rcases hv4 with ⟨hv4x, _⟩
    have hw01 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE01 = w desE01 := by
      have hc : desarguesAxialStressCoeff desE01 = 1 / 2 := by
        simp [desarguesAxialStressCoeff, desE01]
      rw [hc]; linarith
    have hw12 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE12 = w desE12 := by
      have hc : desarguesAxialStressCoeff desE12 = 1 / 2 := by
        simp [desarguesAxialStressCoeff, desE12]
      rw [hc]; linarith
    have hw20 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE20 = w desE20 := by
      have hc : desarguesAxialStressCoeff desE20 = 1 / 2 := by
        simp [desarguesAxialStressCoeff, desE20]
      rw [hc]; linarith
    have hw34 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE34 = w desE34 := by
      have hc : desarguesAxialStressCoeff desE34 = -1 := by
        simp [desarguesAxialStressCoeff, desE34]
      rw [hc]; linarith
    have hw45 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE45 = w desE45 := by
      have hc : desarguesAxialStressCoeff desE45 = -1 := by
        simp [desarguesAxialStressCoeff, desE45]
      rw [hc]; linarith
    have hw53 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE53 = w desE53 := by
      have hc : desarguesAxialStressCoeff desE53 = -1 := by
        simp [desarguesAxialStressCoeff, desE53]
      rw [hc]; linarith
    have hw03 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE03 = w desE03 := by
      have hc : desarguesAxialStressCoeff desE03 = -3 := by
        simp [desarguesAxialStressCoeff, desE03]
      rw [hc]; linarith
    have hw14 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE14 = w desE14 := by
      have hc : desarguesAxialStressCoeff desE14 = -3 := by
        simp [desarguesAxialStressCoeff, desE14]
      rw [hc]; linarith
    have hw25 : ((-1 / 3 : ℝ) * w desE03) * desarguesAxialStressCoeff desE25 = w desE25 := by
      have hc : desarguesAxialStressCoeff desE25 = -3 := by
        simp [desarguesAxialStressCoeff, desE25]
      rw [hc]; linarith
    ext e
    rcases desarguesEdge_cases e with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw01
    · exact hw12
    · exact hw20
    · exact hw34
    · exact hw45
    · exact hw53
    · exact hw03
    · exact hw14
    · exact hw25
  · rw [Submodule.span_singleton_le_iff_mem]
    exact desarguesAxialStress_mem_h1

private lemma desarguesAxialStressCoeff_ne_zero : desarguesAxialStressCoeff ≠ 0 := by
  intro h0
  have h := congr_fun h0 desE03
  simp [desarguesAxialStressCoeff, desE03] at h

/-- **Example 12 (Figure 4(b))**: exact homology dimensions and map ranks over the concurrent
perspective Desargues framework (`dim H_1(F) = 1, dim H_0(F) = 4, dim H_1(M) = 12,
dim H_0(M) = 3, dim H_1(N) = 12, dim H_0(N) = 0, rank φ_* = 1, rank π_* = 11`). -/
theorem desargues_concurrent_homology_dimensions :
    Module.finrank ℝ ((forceCosheaf desarguesConcurrentFramework desarguesOrient).H1
        desarguesOrient) = 1 ∧
      Module.finrank ℝ ((forceCosheaf desarguesConcurrentFramework desarguesOrient).H0
        desarguesOrient) = 4 ∧
      Module.finrank ℝ ((momentCosheaf desarguesConcurrentFramework).H1 desarguesOrient) = 12 ∧
      Module.finrank ℝ ((momentCosheaf desarguesConcurrentFramework).H0 desarguesOrient) = 3 ∧
      Module.finrank ℝ ((anchoredCosheaf desarguesConcurrentFramework).H1 desarguesOrient) = 12 ∧
      Module.finrank ℝ ((anchoredCosheaf desarguesConcurrentFramework).H0 desarguesOrient) = 0 ∧
      Module.finrank ℝ (LinearMap.range
        ((forceToMomentCosheafMap desarguesConcurrentFramework desarguesOrient).h1Map
          desarguesOrient)) = 1 ∧
      Module.finrank ℝ (LinearMap.range
        ((momentToAnchoredCosheafMap desarguesConcurrentFramework).h1Map
          desarguesOrient)) = 11 := by
  have hf1 : Module.finrank ℝ
      ((forceCosheaf desarguesConcurrentFramework desarguesOrient).H1 desarguesOrient) = 1 := by
    rw [desarguesConcurrent_forceH1_eq_span]
    exact finrank_span_singleton desarguesAxialStressCoeff_ne_zero
  have hf0 : Module.finrank ℝ
      ((forceCosheaf desarguesConcurrentFramework desarguesOrient).H0 desarguesOrient) = 4 := by
    have heuler := (forceCosheaf desarguesConcurrentFramework
      desarguesOrient).finrank_chain0_add_finrank_h1 desarguesOrient
    rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1, hf1] at heuler
    have hc0 : ∑ v : Fin 6, Module.finrank ℝ
        ((forceCosheaf desarguesConcurrentFramework desarguesOrient).vertexStalk v) = 12 := by
      simp [finrank_euclideanSpace]
    have hc1 : ∑ e : desarguesGraph.edgeSet, Module.finrank ℝ
        ((forceCosheaf desarguesConcurrentFramework desarguesOrient).edgeStalk e) = 9 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_desarguesGraph_edgeSet,
        Module.finrank_self, mul_one]
    rw [hc0, hc1] at heuler
    omega
  have hm0 : Module.finrank ℝ
      ((momentCosheaf desarguesConcurrentFramework).H0 desarguesOrient) = 3 := by
    rw [finrank_momentH0_eq desarguesConcurrentFramework desarguesGraph_connected desarguesOrient]
    decide
  have hm1 : Module.finrank ℝ
      ((momentCosheaf desarguesConcurrentFramework).H1 desarguesOrient) = 12 := by
    have h := finrank_momentH1_two_eq desarguesConcurrentFramework desarguesGraph_connected
      desarguesOrient
    rw [Fintype.card_fin, card_desarguesGraph_edgeSet] at h
    omega
  have _ := subsingleton_anchoredH0_two_of_connected desarguesConcurrentFramework
    desarguesGraph_connected (by decide) desarguesOrient
  have hn0 : Module.finrank ℝ
      ((anchoredCosheaf desarguesConcurrentFramework).H0 desarguesOrient) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hn1 : Module.finrank ℝ
      ((anchoredCosheaf desarguesConcurrentFramework).H1 desarguesOrient) = 12 := by
    have h := (anchor_frame_stress_count_two desarguesConcurrentFramework desarguesGraph_connected
      (by decide) desarguesOrient).2
    rw [Fintype.card_fin, card_desarguesGraph_edgeSet] at h
    omega
  have hrk_phi : Module.finrank ℝ (LinearMap.range
      ((forceToMomentCosheafMap desarguesConcurrentFramework desarguesOrient).h1Map
        desarguesOrient)) = 1 := by
    rw [LinearMap.finrank_range_of_inj
      ((forceMomentAnchoredShortExact desarguesConcurrentFramework desarguesOrient).h1Map_injective
        desarguesOrient), hf1]
  have hrk_pi : Module.finrank ℝ (LinearMap.range
      ((momentToAnchoredCosheafMap desarguesConcurrentFramework).h1Map
        desarguesOrient)) = 11 := by
    have _ : FiniteDimensional ℝ
        ((momentCosheaf desarguesConcurrentFramework).H1 desarguesOrient) :=
      FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ _)
    have h := LinearMap.finrank_range_add_finrank_ker
      ((momentToAnchoredCosheafMap desarguesConcurrentFramework).h1Map desarguesOrient)
    rw [← (forceMomentAnchoredShortExact desarguesConcurrentFramework
        desarguesOrient).range_h1Map_eq_ker desarguesOrient, hrk_phi, hm1] at h
    omega
  exact ⟨hf1, hf0, hm1, hm0, hn1, hn0, hrk_phi, hrk_pi⟩

private lemma desarguesPerturbed_forceH1_subsingleton :
    Subsingleton
      ((forceCosheaf desarguesPerturbedFramework desarguesOrient).H1 desarguesOrient) := by
  rw [subsingleton_iff]
  intro w₁ w₂
  suffices hzero : ∀ w :
      (forceCosheaf desarguesPerturbedFramework desarguesOrient).H1 desarguesOrient, w = 0 by
    rw [hzero w₁, hzero w₂]
  intro w
  ext e
  have hbd := (CellularCosheaf.mem_h1_iff _ _ _).mp w.2
  rcases desarguesForceBoundary_eq desarguesPerturbedFramework w.1 with
    ⟨hv0, hv1, hv2, hv3, hv4, _⟩
  rw [congr_fun hbd 0, desPertDir_e20, desPertDir_e01, desPertDir_e03, des_vec2_eq_iff] at hv0
  rw [congr_fun hbd 1, desPertDir_e01, desPertDir_e12, desPertDir_e14, des_vec2_eq_iff] at hv1
  rw [congr_fun hbd 2, desPertDir_e12, desPertDir_e20, desPertDir_e25, des_vec2_eq_iff] at hv2
  rw [congr_fun hbd 3, desPertDir_e53, desPertDir_e03, desPertDir_e34, des_vec2_eq_iff] at hv3
  rw [congr_fun hbd 4, desPertDir_e34, desPertDir_e14, desPertDir_e45, des_vec2_eq_iff] at hv4
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply,
    smul_eq_mul, vec2_zero, vec2_one] at hv0 hv1 hv2 hv3 hv4
  rcases hv0 with ⟨hv0x, hv0y⟩
  rcases hv1 with ⟨hv1x, hv1y⟩
  rcases hv2 with ⟨hv2x, hv2y⟩
  rcases hv3 with ⟨hv3x, hv3y⟩
  rcases hv4 with ⟨hv4x, _⟩
  have hw01 : w.1 desE01 = 0 := by linarith
  have hw12 : w.1 desE12 = 0 := by linarith
  have hw20 : w.1 desE20 = 0 := by linarith
  have hw34 : w.1 desE34 = 0 := by linarith
  have hw45 : w.1 desE45 = 0 := by linarith
  have hw53 : w.1 desE53 = 0 := by linarith
  have hw03 : w.1 desE03 = 0 := by linarith
  have hw14 : w.1 desE14 = 0 := by linarith
  have hw25 : w.1 desE25 = 0 := by linarith
  rcases desarguesEdge_cases e with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw01
  · exact hw12
  · exact hw20
  · exact hw34
  · exact hw45
  · exact hw53
  · exact hw03
  · exact hw14
  · exact hw25

/-- **Example 12 (Perturbed Desargues configuration)**: after breaking projective concurrency of
the three perspective bars, `dim H_1(F)` drops from `1` to `0`, `dim H_0(F)` drops from `4` to
`3`, and `π_* : H_1(M) → H_1(N)` becomes an isomorphism of rank `12`. -/
theorem desargues_perturbed_homology_dimensions :
    Module.finrank ℝ ((forceCosheaf desarguesPerturbedFramework desarguesOrient).H1
        desarguesOrient) = 0 ∧
      Module.finrank ℝ ((forceCosheaf desarguesPerturbedFramework desarguesOrient).H0
        desarguesOrient) = 3 ∧
      Module.finrank ℝ ((momentCosheaf desarguesPerturbedFramework).H1 desarguesOrient) = 12 ∧
      Module.finrank ℝ ((anchoredCosheaf desarguesPerturbedFramework).H1 desarguesOrient) = 12 ∧
      Module.finrank ℝ (LinearMap.range
        ((momentToAnchoredCosheafMap desarguesPerturbedFramework).h1Map
          desarguesOrient)) = 12 := by
  have _ := desarguesPerturbed_forceH1_subsingleton
  have hf1 : Module.finrank ℝ
      ((forceCosheaf desarguesPerturbedFramework desarguesOrient).H1 desarguesOrient) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hf0 : Module.finrank ℝ
      ((forceCosheaf desarguesPerturbedFramework desarguesOrient).H0 desarguesOrient) = 3 := by
    have heuler := (forceCosheaf desarguesPerturbedFramework
      desarguesOrient).finrank_chain0_add_finrank_h1 desarguesOrient
    rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1, hf1, add_zero] at heuler
    have hc0 : ∑ v : Fin 6, Module.finrank ℝ
        ((forceCosheaf desarguesPerturbedFramework desarguesOrient).vertexStalk v) = 12 := by
      simp [finrank_euclideanSpace]
    have hc1 : ∑ e : desarguesGraph.edgeSet, Module.finrank ℝ
        ((forceCosheaf desarguesPerturbedFramework desarguesOrient).edgeStalk e) = 9 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_desarguesGraph_edgeSet,
        Module.finrank_self, mul_one]
    rw [hc0, hc1] at heuler
    omega
  have hm1 : Module.finrank ℝ
      ((momentCosheaf desarguesPerturbedFramework).H1 desarguesOrient) = 12 := by
    have h := finrank_momentH1_two_eq desarguesPerturbedFramework desarguesGraph_connected
      desarguesOrient
    rw [Fintype.card_fin, card_desarguesGraph_edgeSet] at h
    omega
  have hn1 : Module.finrank ℝ
      ((anchoredCosheaf desarguesPerturbedFramework).H1 desarguesOrient) = 12 := by
    have h := (anchor_frame_stress_count_two desarguesPerturbedFramework desarguesGraph_connected
      (by decide) desarguesOrient).2
    rw [Fintype.card_fin, card_desarguesGraph_edgeSet] at h
    omega
  have hrk_pi : Module.finrank ℝ (LinearMap.range
      ((momentToAnchoredCosheafMap desarguesPerturbedFramework).h1Map
        desarguesOrient)) = 12 := by
    have _ : FiniteDimensional ℝ
        ((momentCosheaf desarguesPerturbedFramework).H1 desarguesOrient) :=
      FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ _)
    have h := LinearMap.finrank_range_add_finrank_ker
      ((momentToAnchoredCosheafMap desarguesPerturbedFramework).h1Map desarguesOrient)
    have hker0 : Module.finrank ℝ (LinearMap.ker
        ((momentToAnchoredCosheafMap desarguesPerturbedFramework).h1Map
          desarguesOrient)) = 0 := by
      rw [← (forceMomentAnchoredShortExact desarguesPerturbedFramework
          desarguesOrient).range_h1Map_eq_ker desarguesOrient,
        LinearMap.finrank_range_of_inj
          ((forceMomentAnchoredShortExact desarguesPerturbedFramework
            desarguesOrient).h1Map_injective desarguesOrient), hf1]
    rw [hker0, add_zero, hm1] at h
    exact h
  exact ⟨hf1, hf0, hm1, hn1, hrk_pi⟩

end DesarguesFrame

end Papers.arxiv_2404_07184
