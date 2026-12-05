module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Binary Functions, $\lambda$-Reductions, and the $\lambda$-Tutte–Whitney Function

This module formalizes in Lean with standard axioms the theory of graphic cocircuit spaces,
binary functions, parameterized $\lambda$-reductions, $\lambda$-rank, and the
$\lambda$-Tutte–Whitney deletion–contraction relation from Section 3.3 and Section 7 of
Graham Farr and Kerri Morgan, *"Graph polynomials: some questions on the edge"*
(`arXiv:2406.15746v1`).

## Main declarations

* `Graph.edgeCharVec`, `Graph.cocircuitSpace`, `Graph.binaryIncidenceRowMap`: $\mathrm{GF}(2)$
  edge-subset characteristic vectors, the cocircuit space of a multigraph `G`, and the modulo-$2$
  vertex–edge incidence row map.
* `Graph.isCocircuit_cycleMatroid_iff_minimal_componentCount_lt`,
  `Graph.minimal_componentCount_eq_iff_empty`, `Graph.not_isCocircuit_empty`: component-increase
  characterization of cocircuits and witness refuting the negated line-724 phrasing.
* `Graph.mem_cocircuitSpace_iff_exists_edgeCut`,
  `Graph.cocircuitSpace_eq_range_binaryIncidenceRowMap`,
  `Graph.ncard_cocircuitSets_eq_two_pow_rank`: edge-cut characterization of `G.cocircuitSpace`,
  identification with the row space of the binary incidence matrix, and subset cocircuit-vector
  count `2 ^ (G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ Y))`.
* `Graph.graphicBinaryFun`, `Graph.graphicRealBinaryFun`, `Graph.lambdaReduce`,
  `Graph.realLambdaReduce`, `Graph.dualLambda`, `Graph.realDualLambda`: complex and real graphic
  binary functions, parameterized $\lambda$-reductions, and the involutive dual parameter
  $\lambda^* = (1 - \lambda)/(1 + \lambda)$.
* `Graph.graphicBinaryFun_contractEdges`, `Graph.graphicBinaryFun_deleteEdges`: graphic contraction
  and deletion as $\lambda = 0$ and $\lambda = 1$ reductions of `G.graphicBinaryFun`.
* `Graph.lambdaPartSum`, `Graph.realLambdaPartSum`, `Graph.realLambdaRank`,
  `Graph.realLoopiness`, `Graph.realColoopiness`, `Graph.realLambdaTutteWhitney`: partition sums,
  repaired $\lambda$-rank, loopiness, coloopiness, and the real $\lambda$-Tutte–Whitney function,
  together with graphic rank specializations (`Graph.realLambdaRank_graphic_one`,
  `Graph.realLambdaRank_graphic_zero`), rank duality (`Graph.realLambdaRank_realDualLambda`), and
  the $\lambda$-deletion–contraction relation
  (`Graph.realLambdaTutteWhitney_eq_add_realLambdaReduce` and
  `Graph.realLambdaTutteWhitney_eq_add_of_nonneg`).
* `Graph.paperPrintedLambdaRank`, `Graph.paperPrintedLambdaTutteWhitney`,
  `Graph.paperPrintedLambdaRank_banana_empty_eq_two`,
  `Graph.paperPrintedLambdaTutteWhitney_banana_ne_add`,
  `Graph.exists_realLambdaReduce_denom_eq_zero`: formalization notes and counterexamples on $K_2$
  for the printed $|V|$ exponent in $(Q^{(\lambda)}f)(X)$ and for vanishing reduction denominators.
* `Graph.hyperbolaLambdaTutteWhitney`, `Graph.realLambdaTutteWhitney_hyperbola_eq`,
  `Graph.hyperbolaLambdaTutteWhitney_eq_add_lambdaReduce`: the complex logarithm-free
  $\lambda$-Tutte–Whitney evaluation along hyperbolae $xy = 2^r$, its positive-real agreement, and
  its complex $\lambda$-deletion–contraction recurrence.

## Source correspondence

In `gph-polys-qns-on-edge-v3.1.tex` (`arXiv:2406.15746v1`):

* Section 3.3 (cocircuit characterization, cocircuit space, binary incidence row space, graphic
  binary functions, and $\lambda$-reductions):
  `Graph.isCocircuit_cycleMatroid_iff_minimal_componentCount_lt`,
  `Graph.minimal_componentCount_eq_iff_empty`, `Graph.not_isCocircuit_empty`, `Graph.edgeCharVec`,
  `Graph.cocircuitSpace`, `Graph.binaryIncidenceRowMap`,
  `Graph.mem_cocircuitSpace_iff_exists_edgeCut`,
  `Graph.cocircuitSpace_eq_range_binaryIncidenceRowMap`,
  `Graph.ncard_cocircuitSets_eq_two_pow_rank`, `Graph.graphicBinaryFun`,
  `Graph.graphicRealBinaryFun`, `Graph.lambdaReduce`, `Graph.realLambdaReduce`,
  `Graph.graphicBinaryFun_contractEdges`, `Graph.graphicBinaryFun_deleteEdges`,
  `Graph.graphicRealBinaryFun_contractEdges`, `Graph.graphicRealBinaryFun_deleteEdges`,
  `Graph.dualLambda`, `Graph.realDualLambda`, `Graph.dualLambda_dualLambda`,
  `Graph.realDualLambda_realDualLambda`.
* Section 3.3, `\label{thm:lambda-del-con}` ($\lambda$-rank and $\lambda$-Tutte–Whitney
  deletion–contraction): `Graph.lambdaPartSum`, `Graph.realLambdaPartSum`,
  `Graph.ofReal_realLambdaPartSum`, `Graph.lambdaPartSum_dualLambda`, `Graph.realLambdaRank`,
  `Graph.realLambdaRank_empty`, `Graph.realLambdaRank_graphic_one`,
  `Graph.realLambdaRank_graphic_zero`, `Graph.realLambdaRank_realDualLambda`,
  `Graph.realLoopiness`, `Graph.realColoopiness`, `Graph.realColoopiness_eq_realLoopiness_dual`,
  `Graph.realLambdaTutteWhitney`, `Graph.realLambdaTutteWhitney_eq_add_realLambdaReduce`,
  `Graph.realLambdaTutteWhitney_eq_add_of_nonneg`.
* Section 3.3 and Section 7 (`\label{sec:gph-polys-qn}`, hyperbola evaluation along $xy = 2^r$):
  `Graph.hyperbolaLambdaTutteWhitney`, `Graph.realLambdaTutteWhitney_hyperbola_eq`,
  `Graph.hyperbolaLambdaTutteWhitney_eq_add_lambdaReduce`.

## Formalization Notes

* **Negated wording in the cocircuit definition (Section 3.3, line 724 of `arXiv:2406.15746v1`)**:
  Line 724 writes that a cocircuit is "a minimal set of edges whose removal does not disconnect
  any component of $G$" immediately before stating on line 725 that these are the circuits of the
  dual of the cycle matroid of $G$. The component-preserving minimal edge set is always `∅`
  (`Graph.minimal_componentCount_eq_iff_empty`), which is never a cocircuit
  (`Graph.not_isCocircuit_empty`), whereas cocircuits are minimal edge subsets whose removal
  strictly increases the component count
  (`Graph.isCocircuit_cycleMatroid_iff_minimal_componentCount_lt`).
* **Exponent in the displayed formula for $(Q^{(\lambda)}f)(X)$
  (Section 3.3, `arXiv:2406.15746v1`)**:
  In Section 3.3 of `arXiv:2406.15746v1`, the numerator of $(Q^{(\lambda)}f)(X)$ is printed with
  factor $(1 + \lambda^*)^{|V|}$ rather than $(1 + \lambda^*)^{|X|}$. On the $2$-vertex, $1$-edge
  graph $G = K_2$ (`Graph.banana false true {()}`) with graphic binary function $f$, $\lambda = 0$,
  $x = 2$, and $y = 3$, the printed formula gives $(Q^{(0)}f)(\emptyset) = 2 \neq 0$
  (`Graph.paperPrintedLambdaRank_banana_empty_eq_two`) and fails `\label{thm:lambda-del-con}` both
  with fixed $|V| = 2$ and with minor vertex counts
  (`Graph.paperPrintedLambdaTutteWhitney_banana_ne_add`). Replacing $(1 + \lambda^*)^{|V|}$ by
  $(1 + \lambda^*)^{|X|}$ (`Graph.realLambdaRank`, matching Farr (2004)) restores
  $(Q^{(\lambda)}f)(\emptyset) = 0$, the graphic/cographic rank specializations, rank duality, and
  `\label{thm:lambda-del-con}`.
* **Domain hypotheses for real logarithms, powers, and reduction denominators**:
  On unconstrained binary functions $f$, $f(\emptyset) + \lambda f(\{e\})$ and partition sums can
  vanish (`Graph.exists_realLambdaReduce_denom_eq_zero`), and real powers/logarithms require
  $\lambda > -1$, $x > 0$, $y > 0$, and positive partition sums. These hypotheses are explicit in
  `Graph.realLambdaTutteWhitney_eq_add_realLambdaReduce` and discharged unconditionally on $[0, 1]$
  for nonnegative $f$ with $f(\emptyset) > 0$ in `Graph.realLambdaTutteWhitney_eq_add_of_nonneg`.
  On general multigraphs, loops contribute $1 + 1 \equiv 0 \pmod 2$ to vertex incidence, so
  `Graph.binaryIncidenceRowMap` records nonloop incidence `G.IsNonloopAt`.
-/

@[expose] public section

namespace Papers.arxiv_2406_15746
open Set Function symmDiff
open scoped Graph Matroid
universe u v
namespace Graph

/-! ### 1. Characteristic Vectors, Cocircuit Space, and Graphic Binary Functions -/

section CocircuitSpace
variable {α : Type u} {β : Type v}
/-- A subset `C` of a finite-vertex multigraph `G` is a cocircuit of `G.cycleMatroid` iff `C` is
minimal among edge subsets `X ⊆ E(G)` whose deletion strictly increases `componentCount`. -/
theorem isCocircuit_cycleMatroid_iff_minimal_componentCount_lt {G : _root_.Graph α β}
    [Finite V(G)] {C : Set β} :
    G.cycleMatroid.IsCocircuit C ↔ Minimal (fun X : Set β ↦
      X ⊆ E(G) ∧ G.componentCount < (G.deleteEdges X).componentCount) C := by
  rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning', G.cycleMatroid_ground]
  have hP : (fun X : Set β ↦ ¬ G.cycleMatroid.Spanning (E(G) \ X) ∧ X ⊆ E(G)) =
      (fun X : Set β ↦ X ⊆ E(G) ∧ G.componentCount < (G.deleteEdges X).componentCount) := by
    ext X
    rw [and_comm]
    refine and_congr_right fun hXE ↦ ?_
    have _ : Finite V(G.deleteEdges X) := by
      rw [← _root_.Graph.restrict_edgeSet_sdiff_eq_deleteEdges, _root_.Graph.vertexSet_restrict]
      infer_instance
    rw [Matroid.spanning_iff_eRk_le (by rw [G.cycleMatroid_ground]; exact sdiff_subset),
      ← Matroid.cast_rank_eq, ← Matroid.cast_rk_eq (G.cycleMatroid.isRkFinite_set _), Nat.cast_le,
      G.cycleMatroid_rank_eq]
    have hres := (G.deleteEdges X).cycleMatroid_rank_eq
    rw [← _root_.Graph.restrict_edgeSet_sdiff_eq_deleteEdges] at hres ⊢
    rw [_root_.Graph.vertexSet_restrict, G.cycleMatroid_restrict_eq_restrict_inter] at hres
    have hrk : (G.cycleMatroid ↾ (E(G) ∩ (E(G) \ X))).rank = G.cycleMatroid.rk (E(G) \ X) := by
      rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl,
        inter_comm, ← G.cycleMatroid_ground, Matroid.rk_inter_ground]
    have hleG : G.componentCount ≤ V(G).ncard := _root_.Graph.componentCount_le_ncard_vertexSet
    have hleX : (G.restrict (E(G) \ X)).componentCount ≤ V(G).ncard := by
      have _ : Finite V(G.restrict (E(G) \ X)) := by
        rw [_root_.Graph.vertexSet_restrict]; infer_instance
      simpa [_root_.Graph.vertexSet_restrict]
        using (G.restrict (E(G) \ X)).componentCount_le_ncard_vertexSet
    rw [← hrk, hres]; omega
  rw [hP]
/-- The unique minimal edge subset `X ⊆ E(G)` whose deletion preserves `G.componentCount` is `∅`
(witnessing the negated line-724 wording). -/
@[simp] theorem minimal_componentCount_eq_iff_empty {G : _root_.Graph α β} {C : Set β} :
    Minimal (fun X : Set β ↦ X ⊆ E(G) ∧ (G.deleteEdges X).componentCount = G.componentCount) C ↔
      C = ∅ := by
  have hP0 : (∅ : Set β) ⊆ E(G) ∧ (G.deleteEdges ∅).componentCount = G.componentCount := by
    simp [_root_.Graph.deleteEdges_empty]
  refine ⟨fun h ↦ (h.eq_of_subset hP0 (empty_subset C)).symm, ?_⟩
  rintro rfl
  exact ⟨hP0, fun X _ _ ↦ empty_subset X⟩
/-- The empty edge set `∅` is never a cocircuit of `G.cycleMatroid`. -/
@[simp] theorem not_isCocircuit_empty (G : _root_.Graph α β) :
    ¬ G.cycleMatroid.IsCocircuit (∅ : Set β) := fun h ↦ h.nonempty.ne_empty rfl
private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x
/-- The $\mathrm{GF}(2)$ characteristic vector of an edge subset `X : Set β` restricted to an
ambient ground set `E : Set β`, taking value `1` on `e : E` when `(e : β) ∈ X` and `0` otherwise. -/
noncomputable def edgeCharVec (E : Set β) (X : Set β) : E → ZMod 2 :=
  fun e ↦ @ite (ZMod 2) ((e : β) ∈ X) (Classical.propDecidable _) 1 0
/-- Unfolding characterization of `Graph.edgeCharVec`. -/
theorem edgeCharVec_def (E X : Set β) (e : E) :
    edgeCharVec E X e = @ite (ZMod 2) ((e : β) ∈ X) (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =]
theorem edgeCharVec_apply_of_mem {E X : Set β} {e : E} (h : (e : β) ∈ X) :
    edgeCharVec E X e = 1 := by rw [edgeCharVec_def]; simp [h]
@[simp, grind =]
theorem edgeCharVec_apply_of_notMem {E X : Set β} {e : E} (h : (e : β) ∉ X) :
    edgeCharVec E X e = 0 := by rw [edgeCharVec_def]; simp [h]
@[simp]
theorem edgeCharVec_empty (E : Set β) : edgeCharVec E ∅ = 0 := by ext; simp
private theorem mem_iff_edgeCharVec_eq_one {E X : Set β} (e : E) :
    (e : β) ∈ X ↔ edgeCharVec E X e = 1 := by by_cases h : (e : β) ∈ X <;> simp [h]
/-- Characteristic vectors convert symmetric difference of sets into addition over `ZMod 2`. -/
@[simp]
theorem edgeCharVec_symmDiff (E X Y : Set β) :
    edgeCharVec E (X ∆ Y) = edgeCharVec E X + edgeCharVec E Y := by
  ext e; rw [Pi.add_apply]
  by_cases hx : (e : β) ∈ X <;> by_cases hy : (e : β) ∈ Y
  · have hxy : (e : β) ∉ X ∆ Y := by simp [mem_symmDiff, hx, hy]
    rw [edgeCharVec_apply_of_notMem hxy, edgeCharVec_apply_of_mem hx, edgeCharVec_apply_of_mem hy]
    decide
  · simp [show (e : β) ∈ X ∆ Y by simp [mem_symmDiff, hx, hy], hx, hy]
  · simp [show (e : β) ∈ X ∆ Y by simp [mem_symmDiff, hx, hy], hx, hy]
  · simp [show (e : β) ∉ X ∆ Y by simp [mem_symmDiff, hx, hy], hx, hy]
/-- Two sets have the same `edgeCharVec E` if and only if their intersections with `E` agree. -/
theorem edgeCharVec_eq_iff {E X Y : Set β} :
    edgeCharVec E X = edgeCharVec E Y ↔ X ∩ E = Y ∩ E := by
  refine ⟨fun h ↦ ext fun b ↦ ⟨fun ⟨hbX, hbE⟩ ↦ ⟨(mem_iff_edgeCharVec_eq_one ⟨b, hbE⟩).mpr
      ((congrFun h ⟨b, hbE⟩).symm.trans (edgeCharVec_apply_of_mem hbX)), hbE⟩,
    fun ⟨hbY, hbE⟩ ↦ ⟨(mem_iff_edgeCharVec_eq_one ⟨b, hbE⟩).mpr
      ((congrFun h ⟨b, hbE⟩).trans (edgeCharVec_apply_of_mem hbY)), hbE⟩⟩, fun h ↦ ?_⟩
  ext ⟨b, hbE⟩
  have hiff : b ∈ X ↔ b ∈ Y := ⟨fun hbX ↦ ((Set.ext_iff.mp h b).mp ⟨hbX, hbE⟩).1,
    fun hbY ↦ ((Set.ext_iff.mp h b).mpr ⟨hbY, hbE⟩).1⟩
  by_cases hbX : b ∈ X <;> simp [hbX, hiff.mp, mt hiff.mpr]
/-- The cocircuit space of a multigraph `G` over $\mathrm{GF}(2)$, defined as the linear span in
`E(G) → ZMod 2` of the characteristic vectors of all cocircuits of `G.cycleMatroid`. -/
noncomputable def cocircuitSpace (G : _root_.Graph α β) : Submodule (ZMod 2) (E(G) → ZMod 2) :=
  Submodule.span (ZMod 2)
    {edgeCharVec E(G) C | (C : Set β) (_ : G.cycleMatroid.IsCocircuit C)}
/-- Unfolding characterization of `Graph.cocircuitSpace`. -/
theorem cocircuitSpace_def (G : _root_.Graph α β) :
    cocircuitSpace G =
      Submodule.span (ZMod 2)
        {edgeCharVec E(G) C | (C : Set β) (_ : G.cycleMatroid.IsCocircuit C)} := rfl
/-- The modulo-$2$ vertex–edge incidence row map `(V(G) →₀ ZMod 2) →ₗ[ZMod 2] (E(G) → ZMod 2)`,
sending each basis vertex `v : V(G)` to the indicator of edges `e : E(G)` nonloop-incident at
`v`. -/
noncomputable def binaryIncidenceRowMap (G : _root_.Graph α β) :
    (V(G) →₀ ZMod 2) →ₗ[ZMod 2] (E(G) → ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun v e ↦
    @ite (ZMod 2) (G.IsNonloopAt e.1 v.1) (Classical.propDecidable _) 1 0
/-- Unfolding characterization of `Graph.binaryIncidenceRowMap`. -/
theorem binaryIncidenceRowMap_def (G : _root_.Graph α β) :
    binaryIncidenceRowMap G =
      Finsupp.linearCombination (ZMod 2) fun v e ↦
        @ite (ZMod 2) (G.IsNonloopAt e.1 v.1) (Classical.propDecidable _) 1 0 := rfl
private theorem mem_edgeCut_singleton_iff_isNonloopAt (G : _root_.Graph α β) (x : α) (e : β) :
    e ∈ G.edgeCut {x} ↔ G.IsNonloopAt e x := by
  simp only [_root_.Graph.mem_edgeCut_iff, mem_singleton_iff, _root_.Graph.IsNonloopAt]
  exact ⟨fun ⟨u, y, huy, hux, hyx⟩ ↦ ⟨y, hyx, hux ▸ huy⟩,
    fun ⟨y, hyx, hxy⟩ ↦ ⟨x, y, hxy, rfl, hyx⟩⟩
@[simp, grind =]
theorem binaryIncidenceRowMap_single_one (G : _root_.Graph α β) (v : V(G)) :
    binaryIncidenceRowMap G (Finsupp.single v 1) = edgeCharVec E(G) (G.edgeCut {v.1}) := by
  rw [binaryIncidenceRowMap_def, Finsupp.linearCombination_single, one_smul]
  ext e; by_cases hnl : G.IsNonloopAt e.1 v.1 <;>
    simp [hnl, mem_edgeCut_singleton_iff_isNonloopAt]
private theorem edgeCut_empty_eq (G : _root_.Graph α β) : G.edgeCut ∅ = ∅ := by ext; simp
private def edgeCutSubmodule (G : _root_.Graph α β) : Submodule (ZMod 2) (E(G) → ZMod 2) where
  carrier := {v | ∃ F, G.IsEdgeCut F ∧ edgeCharVec E(G) F = v}
  zero_mem' := ⟨∅, edgeCut_empty_eq G ▸ G.isEdgeCut_edgeCut ∅, edgeCharVec_empty E(G)⟩
  add_mem' := by
    rintro _ _ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩
    exact ⟨F₁ ∆ F₂, hF₁.symmDiff hF₂, edgeCharVec_symmDiff E(G) F₁ F₂⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]; exact ⟨∅, edgeCut_empty_eq G ▸ G.isEdgeCut_edgeCut ∅, edgeCharVec_empty E(G)⟩
    · rw [one_smul]; exact ⟨F, hF, rfl⟩
private theorem exists_isBond_subset_of_isEdgeCut_nonempty {G : _root_.Graph α β} [Finite E(G)]
    {F : Set β} (hF : G.IsEdgeCut F) (hne : F.Nonempty) : ∃ B ⊆ F, G.IsBond B := by
  generalize hn : F.ncard = n
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hbond : G.IsBond F
    · exact ⟨F, Subset.rfl, hbond⟩
    · obtain ⟨C, hCF, hCcut, hCne⟩ := (not_minimal_iff_exists_lt ⟨hF, hne⟩).mp hbond
      have hlt := hn ▸ Set.ncard_lt_ncard hCF ((Set.toFinite E(G)).subset hF.subset_edgeSet)
      obtain ⟨B, hBC, hB⟩ := ih C.ncard hlt hCcut hCne rfl
      exact ⟨B, hBC.trans hCF.subset, hB⟩
private theorem edgeCharVec_mem_cocircuitSpace_of_isEdgeCut {G : _root_.Graph α β} [Finite E(G)]
    {F : Set β} (hF : G.IsEdgeCut F) : edgeCharVec E(G) F ∈ cocircuitSpace G := by
  generalize hn : F.ncard = n
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · rw [edgeCharVec_empty]; exact Submodule.zero_mem _
    · obtain ⟨B, hBF, hB⟩ := exists_isBond_subset_of_isEdgeCut_nonempty hF hne
      have hFfin : F.Finite := (Set.toFinite E(G)).subset hF.subset_edgeSet
      have hBpos : 0 < B.ncard := (Set.ncard_pos (hFfin.subset hBF)).mpr hB.nonempty
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hBF hFfin
      have hcut_sdiff : G.IsEdgeCut (F \ B) :=
        (symmDiff_of_ge hBF).symm ▸ hF.symmDiff hB.isEdgeCut
      have hmem_sdiff := ih (F \ B).ncard (by omega) hcut_sdiff rfl
      have hmem_B : edgeCharVec E(G) B ∈ cocircuitSpace G :=
        Submodule.subset_span ⟨B, G.cycleMatroid_isCocircuit_iff.mpr hB, rfl⟩
      have hF_eq : (F \ B) ∆ B = F := by grind
      rw [← hF_eq, edgeCharVec_symmDiff]
      exact Submodule.add_mem _ hmem_sdiff hmem_B
/-- For a multigraph `G` with finitely many edges and any `X ⊆ E(G)`, the characteristic vector
`edgeCharVec E(G) X` belongs to `cocircuitSpace G` if and only if `X = G.edgeCut S` for some vertex
subset `S ⊆ V(G)`. -/
theorem mem_cocircuitSpace_iff_exists_edgeCut {G : _root_.Graph α β} [Finite E(G)] {X : Set β}
    (hX : X ⊆ E(G)) :
    edgeCharVec E(G) X ∈ cocircuitSpace G ↔ ∃ S ⊆ V(G), X = G.edgeCut S := by
  constructor
  · intro hmem
    have hle : cocircuitSpace G ≤ edgeCutSubmodule G := by
      rw [cocircuitSpace_def, Submodule.span_le]
      rintro _ ⟨C, hC, rfl⟩
      exact ⟨C, (G.cycleMatroid_isCocircuit_iff.mp hC).isEdgeCut, rfl⟩
    obtain ⟨F, hF, hFX⟩ := hle hmem
    have hEq : F = X := by
      have hint := edgeCharVec_eq_iff.mp hFX
      rwa [inter_eq_self_of_subset_left hF.subset_edgeSet, inter_eq_self_of_subset_left hX] at hint
    subst hEq
    obtain ⟨S, hSV, hSF⟩ := hF.exists_edgeCut
    exact ⟨S, hSV, hSF.symm⟩
  · rintro ⟨S, -, rfl⟩
    exact edgeCharVec_mem_cocircuitSpace_of_isEdgeCut (G.isEdgeCut_edgeCut S)
/-- On any finite multigraph `G`, the cocircuit space `cocircuitSpace G` coincides with the range
(row space) of `binaryIncidenceRowMap G`. -/
theorem cocircuitSpace_eq_range_binaryIncidenceRowMap (G : _root_.Graph α β)
    [Finite V(G)] [Finite E(G)] :
    cocircuitSpace G = LinearMap.range (binaryIncidenceRowMap G) := by
  apply le_antisymm
  · intro w hw
    have hle : cocircuitSpace G ≤ edgeCutSubmodule G := by
      rw [cocircuitSpace_def, Submodule.span_le]
      rintro _ ⟨C, hC, rfl⟩
      exact ⟨C, (G.cycleMatroid_isCocircuit_iff.mp hC).isEdgeCut, rfl⟩
    obtain ⟨F, hF, rfl⟩ := hle hw
    obtain ⟨S, hSV, rfl⟩ := hF.exists_edgeCut
    classical
    have hSfin : S.Finite := (Set.toFinite V(G)).subset hSV
    rw [← hSfin.coe_toFinset]
    have hsub : (hSfin.toFinset : Set α) ⊆ V(G) := by rwa [hSfin.coe_toFinset]
    revert hsub
    refine Finset.induction_on hSfin.toFinset (fun _ ↦ ?_) (fun x T hxT ih hinsV ↦ ?_)
    · rw [Finset.coe_empty, edgeCut_empty_eq G, edgeCharVec_empty]; exact Submodule.zero_mem _
    · rw [Finset.coe_insert] at hinsV ⊢
      have hxV : x ∈ V(G) := hinsV (mem_insert x _)
      have hTV : (T : Set α) ⊆ V(G) := (subset_insert x _).trans hinsV
      have hxNot : x ∉ (T : Set α) := by simpa using hxT
      have hsymm : ({x} : Set α) ∆ (T : Set α) = insert x (T : Set α) := by grind
      rw [← hsymm, G.edgeCut_symmDiff, edgeCharVec_symmDiff]
      exact Submodule.add_mem _
        ⟨Finsupp.single ⟨x, hxV⟩ 1, binaryIncidenceRowMap_single_one G ⟨x, hxV⟩⟩ (ih hTV)
  · rw [binaryIncidenceRowMap_def, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨v, rfl⟩; dsimp only
    have hv := binaryIncidenceRowMap_single_one G v
    rw [binaryIncidenceRowMap_def, Finsupp.linearCombination_single, one_smul] at hv
    rw [hv]; exact edgeCharVec_mem_cocircuitSpace_of_isEdgeCut (G.isEdgeCut_edgeCut {v.1})
private theorem cycleMatroid_rk_eq_sub {G : _root_.Graph α β} [Finite V(G)] (X : Set β) :
    G.cycleMatroid.rk X = V(G).ncard - (G.restrict X).componentCount := by
  have _ : Finite V(G.restrict X) := by rw [_root_.Graph.vertexSet_restrict]; infer_instance
  have hres := (G.restrict X).cycleMatroid_rank_eq
  rw [_root_.Graph.vertexSet_restrict, G.cycleMatroid_restrict_eq_restrict_inter X] at hres
  have hrk : (G.cycleMatroid ↾ (E(G) ∩ X)).rank = G.cycleMatroid.rk X := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl,
      inter_comm, ← G.cycleMatroid_ground, Matroid.rk_inter_ground]
  rw [← hrk, hres]
private theorem edgeCut_subset_iff_edgeCut_restrict_eq_empty (G : _root_.Graph α β) (Y : Set β)
    (S : Set α) :
    G.edgeCut S ⊆ Y ↔ (G.restrict (E(G) \ Y)).edgeCut S = ∅ := by
  have hle : G.restrict (E(G) \ Y) ≤ G := _root_.Graph.restrict_le
  rw [hle.edgeCut_eq_inter, _root_.Graph.edgeSet_restrict, inter_eq_right.mpr sdiff_subset]
  exact ⟨fun h ↦ ext fun e ↦ ⟨fun ⟨⟨_, heY⟩, heCut⟩ ↦ (heY (h heCut)).elim, False.elim⟩,
    fun h e heCut ↦ by_contra fun heY ↦
      notMem_empty e (h ▸ ⟨⟨G.edgeCut_subset_edgeSet heCut, heY⟩, heCut⟩)⟩
/-- For a finite multigraph `G` and any `Y ⊆ E(G)`, the number of subsets `W ⊆ Y` whose
characteristic vector belongs to `cocircuitSpace G` equals
`2 ^ (G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ Y))`. -/
theorem ncard_cocircuitSets_eq_two_pow_rank {G : _root_.Graph α β} [Finite V(G)] [Finite E(G)]
    {Y : Set β} (hY : Y ⊆ E(G)) :
    {W : Set β | W ⊆ Y ∧ edgeCharVec E(G) W ∈ cocircuitSpace G}.ncard =
      2 ^ (G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ Y)) := by
  let H : _root_.Graph α β := G.restrict (E(G) \ Y)
  have hHV : V(H) = V(G) := G.vertexSet_restrict (E(G) \ Y)
  have _ : Finite V(H) := by rw [hHV]; infer_instance
  let S_of (c : H.ConnectedComponent → ZMod 2) : Set α :=
    {x | ∃ hx : x ∈ V(H), c (H.connectedComponentOf x hx) = 1}
  have hS_add : ∀ c₁ c₂, S_of (c₁ + c₂) = S_of c₁ ∆ S_of c₂ := fun c₁ c₂ ↦ by
    ext x; simp only [S_of, mem_symmDiff, mem_ofPred_eq, Pi.add_apply]
    by_cases hx : x ∈ V(H)
    · rcases zmod_two_eq_zero_or_one (c₁ (H.connectedComponentOf x hx)) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (c₂ (H.connectedComponentOf x hx)) with h2 | h2 <;>
      simp [hx, h1, h2]
    · simp [hx]
  let φ : (H.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] (E(G) → ZMod 2) :=
    { toFun := fun c ↦ edgeCharVec E(G) (G.edgeCut (S_of c))
      map_add' := fun c₁ c₂ ↦ by rw [hS_add, G.edgeCut_symmDiff, edgeCharVec_symmDiff]
      map_smul' := fun r c ↦ by
        rcases zmod_two_eq_zero_or_one r with rfl | rfl
        · have hemp : S_of 0 = ∅ := by ext x; simp [S_of]
          simp [hemp, edgeCut_empty_eq G]
        · simp }
  let ψ : (G.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] (H.ConnectedComponent → ZMod 2) :=
    { toFun := fun d C ↦ d (_root_.Graph.ConnectedComponent.mapOfLE _root_.Graph.restrict_le C)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hψ_inj : Injective ψ := fun d₁ d₂ hEq ↦ by
    ext D; obtain ⟨x, hxD⟩ := D.property.nonempty
    have hxH : x ∈ V(H) := hHV.symm ▸ D.property.le.vertexSet_mono hxD
    have hmap : _root_.Graph.ConnectedComponent.mapOfLE _root_.Graph.restrict_le
        (H.connectedComponentOf x hxH) = D := by
      rw [_root_.Graph.ConnectedComponent.mapOfLE_connectedComponentOf,
        ← D.eq_connectedComponentOf hxD]
    simpa [ψ, hmap] using congrFun hEq (H.connectedComponentOf x hxH)
  have hker : LinearMap.ker φ = LinearMap.range ψ := by
    ext c; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hφ
      have hcut0 : G.edgeCut (S_of c) = ∅ := by
        have hint := edgeCharVec_eq_iff.mp (hφ.trans (edgeCharVec_empty E(G)).symm)
        rwa [inter_eq_self_of_subset_left G.edgeCut_subset_edgeSet, empty_inter] at hint
      have hconst : ∀ ⦃x y : α⦄ (hx : x ∈ V(H)) (hy : y ∈ V(H)),
          G.Reachable x y → c (H.connectedComponentOf x hx) = c (H.connectedComponentOf y hy) := by
        intro x y hx hy hxy
        have hiff : x ∈ S_of c ↔ y ∈ S_of c :=
          ⟨hxy.mem_of_edgeCut_eq_empty hcut0, hxy.symm.mem_of_edgeCut_eq_empty hcut0⟩
        rcases zmod_two_eq_zero_or_one (c (H.connectedComponentOf x hx)) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one (c (H.connectedComponentOf y hy)) with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd (hiff.mpr ⟨hy, h2⟩).2 (by rw [h1]; decide)
        · exact absurd (hiff.mp ⟨hx, h1⟩).2 (by rw [h2]; decide)
        · exact h1.trans h2.symm
      refine ⟨fun D ↦ c (H.connectedComponentOf D.property.nonempty.some
        (hHV.symm ▸ D.property.le.vertexSet_mono D.property.nonempty.some_mem)), funext fun C ↦ ?_⟩
      obtain ⟨x, hxC⟩ := C.property.nonempty
      have hxH : x ∈ V(H) := C.property.le.vertexSet_mono hxC
      let D : G.ConnectedComponent :=
        _root_.Graph.ConnectedComponent.mapOfLE _root_.Graph.restrict_le C
      have hxD : x ∈ V(D.1) := C.mem_vertexSet_mapOfLE _root_.Graph.restrict_le hxC
      have hyD : D.property.nonempty.some ∈ V(D.1) := D.property.nonempty.some_mem
      have hyH : D.property.nonempty.some ∈ V(H) := hHV.symm ▸ D.property.le.vertexSet_mono hyD
      change c (H.connectedComponentOf D.property.nonempty.some hyH) = c C
      rw [C.eq_connectedComponentOf hxC]
      exact hconst hyH hxH ((D.property.connected.reachable hyD hxD).mono D.property.le)
    · rintro ⟨d, rfl⟩
      have hcut0 : G.edgeCut (S_of (ψ d)) = ∅ := by
        rw [_root_.Graph.edgeCut_eq_empty_iff_forall_reachable]
        intro x y hxy ⟨hxH, hdx⟩
        have hyH : y ∈ V(H) := hHV.symm ▸ hxy.right_mem
        have hcomp : G.connectedComponentOf x (hHV ▸ hxH) = G.connectedComponentOf y (hHV ▸ hyH) :=
          _root_.Graph.ConnectedComponent.eq_of_mem_of_mem
            (_root_.Graph.mem_vertexSet_connectedComponentOf_self _)
            ((_root_.Graph.mem_vertexSet_connectedComponentOf_iff _).mpr hxy.symm)
        refine ⟨hyH, ?_⟩
        change d (_root_.Graph.ConnectedComponent.mapOfLE _root_.Graph.restrict_le
          (H.connectedComponentOf y hyH)) = 1
        change d (_root_.Graph.ConnectedComponent.mapOfLE _root_.Graph.restrict_le
          (H.connectedComponentOf x hxH)) = 1 at hdx
        rw [_root_.Graph.ConnectedComponent.mapOfLE_connectedComponentOf] at hdx ⊢
        rwa [← hcomp]
      change edgeCharVec E(G) (G.edgeCut (S_of (ψ d))) = 0
      rw [hcut0, edgeCharVec_empty]
  let T : Set (Set β) := {W : Set β | W ⊆ Y ∧ edgeCharVec E(G) W ∈ cocircuitSpace G}
  have hmem_range : ∀ c, G.edgeCut (S_of c) ⊆ Y := fun c ↦ by
    rw [edgeCut_subset_iff_edgeCut_restrict_eq_empty,
      _root_.Graph.edgeCut_eq_empty_iff_forall_reachable]
    intro x y hxy ⟨hxH, hcx⟩
    have hcomp : H.connectedComponentOf x hxH = H.connectedComponentOf y hxy.right_mem :=
      _root_.Graph.ConnectedComponent.eq_of_mem_of_mem
        (_root_.Graph.mem_vertexSet_connectedComponentOf_self hxH)
        ((_root_.Graph.mem_vertexSet_connectedComponentOf_iff hxy.right_mem).mpr hxy.symm)
    exact ⟨hxy.right_mem, hcomp ▸ hcx⟩
  have hrange_bij : T.BijOn (edgeCharVec E(G)) (LinearMap.range φ : Set (E(G) → ZMod 2)) := by
    refine ⟨?_, fun W₁ hW₁ W₂ hW₂ hEq ↦ ?_, fun v ⟨c, hc⟩ ↦ ?_⟩
    · rintro W ⟨hWY, hWco⟩
      obtain ⟨S, hSV, rfl⟩ := (mem_cocircuitSpace_iff_exists_edgeCut (hWY.trans hY)).mp hWco
      have hHcut : H.edgeCut S = ∅ := (edgeCut_subset_iff_edgeCut_restrict_eq_empty G Y S).mp hWY
      let c : H.ConnectedComponent → ZMod 2 := fun C ↦
        @ite (ZMod 2) (C.property.nonempty.some ∈ S) (Classical.propDecidable _) 1 0
      have hSeq : S_of c = S := ext fun x ↦ ⟨fun ⟨hxH, hcx⟩ ↦ by
          let C := H.connectedComponentOf x hxH
          have hmem : C.property.nonempty.some ∈ S := by by_contra hnot; simp [c, C, hnot] at hcx
          have hr : H.Reachable C.property.nonempty.some x :=
            (C.property.connected.reachable C.property.nonempty.some_mem
              (_root_.Graph.mem_vertexSet_connectedComponentOf_self hxH)).mono C.property.le
          exact hr.mem_of_edgeCut_eq_empty hHcut hmem,
        fun hxS ↦ by
          have hxH : x ∈ V(H) := hHV.symm ▸ hSV hxS
          let C := H.connectedComponentOf x hxH
          have hmem : C.property.nonempty.some ∈ S :=
            ((C.property.connected.reachable
              (_root_.Graph.mem_vertexSet_connectedComponentOf_self hxH)
              C.property.nonempty.some_mem).mono C.property.le).mem_of_edgeCut_eq_empty hHcut hxS
          exact ⟨hxH, by simp [c, C, hmem]⟩⟩
      exact ⟨c, congrArg (fun A ↦ edgeCharVec E(G) (G.edgeCut A)) hSeq⟩
    · have hint := edgeCharVec_eq_iff.mp hEq
      rwa [inter_eq_self_of_subset_left (hW₁.1.trans hY),
        inter_eq_self_of_subset_left (hW₂.1.trans hY)] at hint
    · subst hc
      exact ⟨G.edgeCut (S_of c),
        ⟨hmem_range c, edgeCharVec_mem_cocircuitSpace_of_isEdgeCut (G.isEdgeCut_edgeCut _)⟩, rfl⟩
  have hT_card : T.ncard = Nat.card (LinearMap.range φ) :=
    (ncard_def T).trans (Nat.card_congr hrange_bij.equiv)
  have hcard_zmod2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hcard_mul : Nat.card (LinearMap.range φ) * 2 ^ G.componentCount = 2 ^ H.componentCount := by
    have h1 : Nat.card (LinearMap.range φ) * Nat.card (LinearMap.ker φ) =
        Nat.card (H.ConnectedComponent → ZMod 2) := by
      rw [← Nat.card_congr φ.quotKerEquivRange.toEquiv]
      exact (LinearMap.ker φ).toAddSubgroup.index_mul_card
    rwa [hker, ← Nat.card_congr (LinearEquiv.ofInjective ψ hψ_inj).toEquiv, Nat.card_fun,
      Nat.card_fun, hcard_zmod2, ← G.componentCount_def, ← H.componentCount_def] at h1
  have hH_le : G.componentCount ≤ H.componentCount := by
    have hsurj : Surjective (_root_.Graph.ConnectedComponent.mapOfLE
        (_root_.Graph.restrict_le (G := G) (E₀ := E(G) \ Y))) :=
      fun D ↦ let ⟨x, hxD⟩ := D.property.nonempty
        have hxH : x ∈ V(H) := hHV.symm ▸ D.property.le.vertexSet_mono hxD
        ⟨H.connectedComponentOf x hxH,
          by rw [_root_.Graph.ConnectedComponent.mapOfLE_connectedComponentOf,
            ← D.eq_connectedComponentOf hxD]⟩
    rw [_root_.Graph.componentCount_def, _root_.Graph.componentCount_def]
    exact Nat.card_le_card_of_surjective _ hsurj
  have hrk_sub : G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ Y) =
      H.componentCount - G.componentCount := by
    rw [G.cycleMatroid_rank_eq, cycleMatroid_rk_eq_sub (E(G) \ Y)]
    change V(G).ncard - G.componentCount - (V(G).ncard - H.componentCount) =
      H.componentCount - G.componentCount
    have hleV : H.componentCount ≤ V(G).ncard := hHV ▸ H.componentCount_le_ncard_vertexSet
    omega
  rw [hT_card, hrk_sub]
  have hpow : 2 ^ (H.componentCount - G.componentCount) * 2 ^ G.componentCount =
      2 ^ H.componentCount := by rw [← pow_add, Nat.sub_add_cancel hH_le]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hcard_mul.trans hpow.symm)
/-- The complex-valued graphic binary function `f : Set β → ℂ` of a multigraph `G`, taking value
`1` on subsets `X ⊆ E(G)` whose characteristic vector lies in `cocircuitSpace G` and `0`
otherwise. -/
noncomputable def graphicBinaryFun (G : _root_.Graph α β) (X : Set β) : ℂ :=
  @ite ℂ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G) (Classical.propDecidable _) 1 0
/-- Unfolding characterization of `Graph.graphicBinaryFun`. -/
theorem graphicBinaryFun_def (G : _root_.Graph α β) (X : Set β) :
    graphicBinaryFun G X =
      @ite ℂ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G)
        (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =]
theorem graphicBinaryFun_of_mem {G : _root_.Graph α β} {X : Set β} (hX : X ⊆ E(G))
    (hmem : edgeCharVec E(G) X ∈ cocircuitSpace G) :
    graphicBinaryFun G X = 1 := by rw [graphicBinaryFun_def]; simp [hX, hmem]
@[simp, grind =]
theorem graphicBinaryFun_of_notMem {G : _root_.Graph α β} {X : Set β}
    (h : ¬ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G)) :
    graphicBinaryFun G X = 0 := by rw [graphicBinaryFun_def]; simp [h]
/-- The real-valued graphic binary function `f : Set β → ℝ` of a multigraph `G`, taking value `1`
on subsets `X ⊆ E(G)` whose characteristic vector lies in `cocircuitSpace G` and `0` otherwise. -/
noncomputable def graphicRealBinaryFun (G : _root_.Graph α β) (X : Set β) : ℝ :=
  @ite ℝ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G) (Classical.propDecidable _) 1 0
/-- Unfolding characterization of `Graph.graphicRealBinaryFun`. -/
theorem graphicRealBinaryFun_def (G : _root_.Graph α β) (X : Set β) :
    graphicRealBinaryFun G X =
      @ite ℝ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G)
        (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =]
theorem graphicRealBinaryFun_of_mem {G : _root_.Graph α β} {X : Set β} (hX : X ⊆ E(G))
    (hmem : edgeCharVec E(G) X ∈ cocircuitSpace G) :
    graphicRealBinaryFun G X = 1 := by rw [graphicRealBinaryFun_def]; simp [hX, hmem]
@[simp, grind =]
theorem graphicRealBinaryFun_of_notMem {G : _root_.Graph α β} {X : Set β}
    (h : ¬ (X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G)) :
    graphicRealBinaryFun G X = 0 := by rw [graphicRealBinaryFun_def]; simp [h]
/-- Casting `graphicRealBinaryFun G X` to `ℂ` yields `graphicBinaryFun G X`. -/
@[simp]
theorem ofReal_graphicRealBinaryFun (G : _root_.Graph α β) (X : Set β) :
    (graphicRealBinaryFun G X : ℂ) = graphicBinaryFun G X := by
  by_cases h : X ⊆ E(G) ∧ edgeCharVec E(G) X ∈ cocircuitSpace G
  · rw [graphicRealBinaryFun_of_mem h.1 h.2, graphicBinaryFun_of_mem h.1 h.2, Complex.ofReal_one]
  · rw [graphicRealBinaryFun_of_notMem h, graphicBinaryFun_of_notMem h, Complex.ofReal_zero]
/-- For every multigraph `G`, `graphicBinaryFun G ∅ = 1`. -/
theorem graphicBinaryFun_empty (G : _root_.Graph α β) : graphicBinaryFun G ∅ = 1 :=
  graphicBinaryFun_of_mem (empty_subset _) (by rw [edgeCharVec_empty]; exact Submodule.zero_mem _)
/-- For every multigraph `G`, `graphicRealBinaryFun G ∅ = 1`. -/
theorem graphicRealBinaryFun_empty (G : _root_.Graph α β) : graphicRealBinaryFun G ∅ = 1 :=
  graphicRealBinaryFun_of_mem (empty_subset _)
    (by rw [edgeCharVec_empty]; exact Submodule.zero_mem _)

end CocircuitSpace

/-! ### 2. $\lambda$-Reductions, Graphic Contraction/Deletion, and Dual Parameters -/

section LambdaReduction
variable {α : Type u} {β : Type v}
/-- Complex $\lambda$-reduction of a binary function `f : Set β → ℂ` at element `e`:
`(f ∣_λ e)(X) = (f X + λ * f (insert e X)) / (f ∅ + λ * f {e})`. -/
noncomputable def lambdaReduce (f : Set β → ℂ) (lam : ℂ) (e : β) (X : Set β) : ℂ :=
  (f X + lam * f (insert e X)) / (f ∅ + lam * f {e})
/-- Unfolding characterization of `Graph.lambdaReduce`. -/
theorem lambdaReduce_def (f : Set β → ℂ) (lam : ℂ) (e : β) (X : Set β) :
    lambdaReduce f lam e X = (f X + lam * f (insert e X)) / (f ∅ + lam * f {e}) := rfl
/-- Real $\lambda$-reduction of a binary function `f : Set β → ℝ` at element `e`:
`(f ∣_λ e)(X) = (f X + λ * f (insert e X)) / (f ∅ + λ * f {e})`. -/
noncomputable def realLambdaReduce (f : Set β → ℝ) (lam : ℝ) (e : β) (X : Set β) : ℝ :=
  (f X + lam * f (insert e X)) / (f ∅ + lam * f {e})
/-- Unfolding characterization of `Graph.realLambdaReduce`. -/
theorem realLambdaReduce_def (f : Set β → ℝ) (lam : ℝ) (e : β) (X : Set β) :
    realLambdaReduce f lam e X = (f X + lam * f (insert e X)) / (f ∅ + lam * f {e}) := rfl
@[simp]
theorem lambdaReduce_empty (f : Set β → ℂ) (lam : ℂ) (e : β)
    (hden : f ∅ + lam * f {e} ≠ 0) : lambdaReduce f lam e ∅ = 1 := by
  rw [lambdaReduce_def, insert_empty_eq, div_self hden]
@[simp]
theorem realLambdaReduce_empty (f : Set β → ℝ) (lam : ℝ) (e : β)
    (hden : f ∅ + lam * f {e} ≠ 0) : realLambdaReduce f lam e ∅ = 1 := by
  rw [realLambdaReduce_def, insert_empty_eq, div_self hden]
/-- Complex dual parameter $\lambda^* = (1 - \lambda) / (1 + \lambda)$. -/
noncomputable def dualLambda (lam : ℂ) : ℂ := (1 - lam) / (1 + lam)
/-- Unfolding characterization of `Graph.dualLambda`. -/
theorem dualLambda_def (lam : ℂ) : dualLambda lam = (1 - lam) / (1 + lam) := rfl
/-- Real dual parameter $\lambda^* = (1 - \lambda) / (1 + \lambda)$. -/
noncomputable def realDualLambda (lam : ℝ) : ℝ := (1 - lam) / (1 + lam)
/-- Unfolding characterization of `Graph.realDualLambda`. -/
theorem realDualLambda_def (lam : ℝ) : realDualLambda lam = (1 - lam) / (1 + lam) := rfl
@[simp] theorem dualLambda_zero : dualLambda 0 = 1 := by simp [dualLambda_def]
@[simp] theorem dualLambda_one : dualLambda 1 = 0 := by simp [dualLambda_def]
@[simp] theorem realDualLambda_zero : realDualLambda 0 = 1 := by simp [realDualLambda_def]
@[simp] theorem realDualLambda_one : realDualLambda 1 = 0 := by simp [realDualLambda_def]
/-- Casting `realDualLambda lam` to `ℂ` yields `dualLambda lam`. -/
@[simp]
theorem ofReal_realDualLambda (lam : ℝ) : (realDualLambda lam : ℂ) = dualLambda (lam : ℂ) := by
  simp [realDualLambda_def, dualLambda_def]
/-- Involutivity of the complex dual parameter $\lambda \mapsto \lambda^*$ for $\lambda \neq -1$. -/
@[simp]
theorem dualLambda_dualLambda {lam : ℂ} (h : lam ≠ -1) : dualLambda (dualLambda lam) = lam := by
  have h1 : 1 + lam ≠ 0 := fun h0 ↦ h (by linear_combination h0)
  rw [dualLambda_def, dualLambda_def]; field_simp [h1]; ring
/-- Involutivity of the real dual parameter $\lambda \mapsto \lambda^*$ for $\lambda \neq -1$. -/
@[simp]
theorem realDualLambda_realDualLambda {lam : ℝ} (h : lam ≠ -1) :
    realDualLambda (realDualLambda lam) = lam := by
  have h1 : 1 + lam ≠ 0 := fun h0 ↦ h (by linarith)
  rw [realDualLambda_def, realDualLambda_def]; field_simp [h1]; ring
private theorem one_add_realDualLambda {lam : ℝ} (h : 1 + lam ≠ 0) :
    1 + realDualLambda lam = 2 / (1 + lam) := by rw [realDualLambda_def]; field_simp [h]; ring
private theorem one_add_realDualLambda_mul {lam : ℝ} (h : 1 + lam ≠ 0) :
    (1 + lam) * (1 + realDualLambda lam) = 2 := by rw [one_add_realDualLambda h]; field_simp [h]
private theorem isEdgeCut_contractEdges_iff {G : _root_.Graph α β} {e : β} {X : Set β}
    (hX : X ⊆ E(G) \ {e}) :
    (G.contractEdges {e}).IsEdgeCut X ↔ G.IsEdgeCut X := by
  rw [_root_.Graph.isEdgeCut_iff, _root_.Graph.isEdgeCut_iff]
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨G.contractProj {e} ⁻¹' U, ext fun f ↦ ?_⟩
    simp only [_root_.Graph.mem_edgeCut_iff, _root_.Graph.contractEdges_isLink,
      mem_singleton_iff, mem_preimage]
    refine ⟨?_, fun ⟨_, _, ⟨x, y, hxy, _, rfl, rfl⟩, hxU, hyU⟩ ↦ ⟨x, y, hxy, hxU, hyU⟩⟩
    rintro ⟨x, y, hxy, hxU, hyU⟩
    have hfe : f ≠ e := by
      rintro rfl
      have hr : (G.restrict {f}).Reachable x y := _root_.Graph.IsLink.reachable (e := f) ⟨rfl, hxy⟩
      exact hyU (((G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr hr) ▸ hxU)
    exact ⟨G.contractProj {e} x, G.contractProj {e} y, ⟨x, y, hxy, hfe, rfl, rfl⟩, hxU, hyU⟩
  · rintro ⟨S, hSX⟩
    have heNot : e ∉ G.edgeCut S := hSX ▸ fun heX ↦ (hX heX).2 rfl
    have hHcut : (G.restrict {e}).edgeCut S = ∅ := by
      have hle : G.restrict {e} ≤ G := _root_.Graph.restrict_le
      rw [hle.edgeCut_eq_inter, _root_.Graph.edgeSet_restrict]
      exact eq_empty_of_forall_notMem fun f ⟨⟨_, hf⟩, hfS⟩ ↦ heNot ((mem_singleton_iff.mp hf) ▸ hfS)
    let U : Set (Quotient (G.contractSetoid {e})) := G.contractProj {e} '' (S ∩ V(G))
    have hmemU : ∀ {z : α}, z ∈ V(G) → (G.contractProj {e} z ∈ U ↔ z ∈ S) := fun {z} hz ↦
      ⟨fun ⟨s, ⟨hsS, hsV⟩, hsEq⟩ ↦
        ((G.contractProj_eq_iff_reachable_restrict hsV).mp hsEq).mem_of_edgeCut_eq_empty hHcut hsS,
        fun hzS ↦ ⟨z, ⟨hzS, hz⟩, rfl⟩⟩
    refine ⟨U, ext fun f ↦ ?_⟩
    simp only [_root_.Graph.mem_edgeCut_iff, _root_.Graph.contractEdges_isLink, mem_singleton_iff]
    refine ⟨?_, fun hfX ↦ ?_⟩
    · rintro ⟨_, _, ⟨x, y, hxy, _, rfl, rfl⟩, hu, hv⟩
      exact hSX ▸ _root_.Graph.mem_edgeCut_iff.mpr ⟨x, y, hxy, (hmemU hxy.left_mem).mp hu,
        mt (hmemU hxy.right_mem).mpr hv⟩
    · have hfe : f ≠ e := (hX hfX).2
      obtain ⟨x, y, hxy, hxS, hyS⟩ := _root_.Graph.mem_edgeCut_iff.mp (hSX ▸ hfX)
      exact ⟨G.contractProj {e} x, G.contractProj {e} y, ⟨x, y, hxy, hfe, rfl, rfl⟩,
        (hmemU hxy.left_mem).mpr hxS, mt (hmemU hxy.right_mem).mp hyS⟩
private theorem graphicBinaryFun_eq_ite_isEdgeCut {α' : Type*} {G : _root_.Graph α' β} [Finite E(G)]
    {X : Set β} (hX : X ⊆ E(G)) :
    graphicBinaryFun G X = @ite ℂ (G.IsEdgeCut X) (Classical.propDecidable _) 1 0 := by
  have hiff : edgeCharVec E(G) X ∈ cocircuitSpace G ↔ G.IsEdgeCut X := by
    rw [mem_cocircuitSpace_iff_exists_edgeCut hX]
    exact ⟨fun ⟨S, _, hS⟩ ↦ _root_.Graph.isEdgeCut_iff.mpr ⟨S, hS.symm⟩,
      fun h ↦ let ⟨S, hSV, hS⟩ := h.exists_edgeCut; ⟨S, hSV, hS.symm⟩⟩
  by_cases hc : G.IsEdgeCut X <;> simp [hc, hX, hiff]
/-- **Graphic contraction identity**: contracting `{e}` corresponds on subsets `X ⊆ E(G) \ {e}` to
the $\lambda = 0$ reduction of `graphicBinaryFun G`. -/
theorem graphicBinaryFun_contractEdges {G : _root_.Graph α β} [Finite E(G)]
    {e : β} {X : Set β} (hX : X ⊆ E(G) \ {e}) :
    graphicBinaryFun (G.contractEdges {e}) X = lambdaReduce (graphicBinaryFun G) 0 e X := by
  have _ : Finite E(G.contractEdges {e}) := by
    rw [_root_.Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
  have hX' : X ⊆ E(G.contractEdges {e}) := by rwa [_root_.Graph.edgeSet_contractEdges]
  rw [lambdaReduce_def, zero_mul, add_zero, zero_mul, add_zero, graphicBinaryFun_empty G, div_one,
    graphicBinaryFun_eq_ite_isEdgeCut hX',
    graphicBinaryFun_eq_ite_isEdgeCut (hX.trans sdiff_subset)]
  by_cases hcut : G.IsEdgeCut X <;> simp [hcut, isEdgeCut_contractEdges_iff hX]
/-- **Graphic deletion identity**: deleting an edge `e ∈ E(G)` corresponds on subsets
`X ⊆ E(G) \ {e}` to the $\lambda = 1$ reduction of `graphicBinaryFun G`. -/
theorem graphicBinaryFun_deleteEdges {G : _root_.Graph α β} [Finite E(G)]
    {e : β} {X : Set β} (he : e ∈ E(G)) (hX : X ⊆ E(G) \ {e}) :
    graphicBinaryFun (G.deleteEdges {e}) X = lambdaReduce (graphicBinaryFun G) 1 e X := by
  have _ : Finite E(G.deleteEdges {e}) := by
    rw [_root_.Graph.edgeSet_deleteEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
  have hX' : X ⊆ E(G.deleteEdges {e}) := by rwa [_root_.Graph.edgeSet_deleteEdges]
  have hXE : X ⊆ E(G) := hX.trans sdiff_subset
  have hnotMem : e ∉ X := fun h ↦ (hX h).2 rfl
  have hdel_iff : (G.deleteEdges {e}).IsEdgeCut X ↔ G.IsEdgeCut X ∨ G.IsEdgeCut (insert e X) := by
    simp only [_root_.Graph.isEdgeCut_iff, _root_.Graph.edgeCut_deleteEdges]
    refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases heS : e ∈ G.edgeCut S
      · exact .inr ⟨S, by grind⟩
      · exact .inl ⟨S, by grind⟩
    · rcases h with ⟨S, hS⟩ | ⟨S, hS⟩ <;> exact ⟨S, by grind⟩
  rw [lambdaReduce_def, one_mul, one_mul, graphicBinaryFun_empty G,
    graphicBinaryFun_eq_ite_isEdgeCut hX', graphicBinaryFun_eq_ite_isEdgeCut hXE,
    graphicBinaryFun_eq_ite_isEdgeCut (insert_subset he hXE),
    graphicBinaryFun_eq_ite_isEdgeCut (singleton_subset_iff.mpr he)]
  by_cases hbr : G.IsEdgeCut {e}
  · have hiff_both : G.IsEdgeCut X ↔ G.IsEdgeCut (insert e X) :=
      ⟨fun h ↦ (show X ∆ {e} = insert e X by grind) ▸ h.symmDiff hbr,
        fun h ↦ (show insert e X ∆ {e} = X by grind) ▸ h.symmDiff hbr⟩
    by_cases hXc : G.IsEdgeCut X <;> simp [hbr, hXc, hiff_both.mp, mt hiff_both.mpr, hdel_iff]
  · by_cases hXc : G.IsEdgeCut X
    · have hnotIns : ¬ G.IsEdgeCut (insert e X) :=
        fun h ↦ hbr ((show X ∆ insert e X = {e} by grind) ▸ hXc.symmDiff h)
      simp [hbr, hXc, hnotIns, hdel_iff]
    · by_cases hins : G.IsEdgeCut (insert e X) <;> simp [hbr, hXc, hins, hdel_iff]
/-- Real graphic contraction identity on subsets `X ⊆ E(G) \ {e}`. -/
theorem graphicRealBinaryFun_contractEdges {G : _root_.Graph α β} [Finite E(G)]
    {e : β} {X : Set β} (hX : X ⊆ E(G) \ {e}) :
    graphicRealBinaryFun (G.contractEdges {e}) X =
      realLambdaReduce (graphicRealBinaryFun G) 0 e X := by
  apply Complex.ofReal_injective
  simpa [realLambdaReduce_def, lambdaReduce_def] using graphicBinaryFun_contractEdges hX
/-- Real graphic deletion identity for `e ∈ E(G)` and `X ⊆ E(G) \ {e}`. -/
theorem graphicRealBinaryFun_deleteEdges {G : _root_.Graph α β} [Finite E(G)]
    {e : β} {X : Set β} (he : e ∈ E(G)) (hX : X ⊆ E(G) \ {e}) :
    graphicRealBinaryFun (G.deleteEdges {e}) X =
      realLambdaReduce (graphicRealBinaryFun G) 1 e X := by
  apply Complex.ofReal_injective
  simpa [realLambdaReduce_def, lambdaReduce_def] using graphicBinaryFun_deleteEdges he hX

end LambdaReduction

/-! ### 3. Partition Sums, $\lambda$-Rank, and the $\lambda$-Deletion–Contraction Relation -/

section LambdaRankAndTutteWhitney
variable {α : Type u} {β : Type v}
/-- Complex $\lambda$-partition sum over the powerset `𝒫 E`:
`Z_λ(E, f, X) = ∑ W ⊆ E, λ ^ |W \ X| * (λ*) ^ |W ∩ X| * f W`. -/
noncomputable def lambdaPartSum (E : Set β) (f : Set β → ℂ) (lam : ℂ) (X : Set β) : ℂ :=
  ∑ᶠ W ∈ 𝒫 E, lam ^ (W \ X).ncard * (dualLambda lam) ^ (W ∩ X).ncard * f W
/-- Unfolding characterization of `Graph.lambdaPartSum`. -/
theorem lambdaPartSum_def (E : Set β) (f : Set β → ℂ) (lam : ℂ) (X : Set β) :
    lambdaPartSum E f lam X =
      ∑ᶠ W ∈ 𝒫 E, lam ^ (W \ X).ncard * (dualLambda lam) ^ (W ∩ X).ncard * f W := rfl
/-- Real $\lambda$-partition sum over the powerset `𝒫 E`:
`Z_λ(E, f, X) = ∑ W ⊆ E, λ ^ |W \ X| * (λ*) ^ |W ∩ X| * f W`. -/
noncomputable def realLambdaPartSum (E : Set β) (f : Set β → ℝ) (lam : ℝ) (X : Set β) : ℝ :=
  ∑ᶠ W ∈ 𝒫 E, lam ^ (W \ X).ncard * (realDualLambda lam) ^ (W ∩ X).ncard * f W
/-- Unfolding characterization of `Graph.realLambdaPartSum`. -/
theorem realLambdaPartSum_def (E : Set β) (f : Set β → ℝ) (lam : ℝ) (X : Set β) :
    realLambdaPartSum E f lam X =
      ∑ᶠ W ∈ 𝒫 E, lam ^ (W \ X).ncard * (realDualLambda lam) ^ (W ∩ X).ncard * f W := rfl
/-- Casting `realLambdaPartSum E f lam X` to `ℂ` yields `lambdaPartSum` on `(f · : ℂ)` and
`(lam : ℂ)`. -/
@[simp]
theorem ofReal_realLambdaPartSum {E : Set β} [Finite E] (f : Set β → ℝ) (lam : ℝ)
    (X : Set β) :
    (realLambdaPartSum E f lam X : ℂ) = lambdaPartSum E (fun W ↦ (f W : ℂ)) (lam : ℂ) X := by
  have hfin : (𝒫 E).Finite := (Set.toFinite E).powerset
  rw [realLambdaPartSum_def, lambdaPartSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ofReal_realDualLambda]
private theorem finsum_powerset_split {M : Type*} [AddCommMonoid M] {E : Set β} [Finite E]
    {e : β} (he : e ∈ E) (g : Set β → M) :
    (∑ᶠ W ∈ 𝒫 E, g W) = (∑ᶠ W ∈ 𝒫 (E \ {e}), g W) + ∑ᶠ W ∈ 𝒫 (E \ {e}), g (insert e W) := by
  have hfin : (E \ {e}).Finite := (Set.toFinite E).sdiff
  have hE : insert e (E \ {e}) = E := insert_sdiff_singleton.trans (insert_eq_of_mem he)
  have hnot : e ∉ E \ {e} := fun h ↦ h.2 rfl
  conv_lhs => rw [← hE]
  rw [powerset_insert, finsum_mem_union (disjoint_powerset_insert hnot) hfin.powerset
    (hfin.powerset.image (insert e)), finsum_mem_image (powerset_insert_injOn hnot)]
/-- Partition-sum duality: for `lam ≠ -1`, replacing `lam` by `dualLambda lam` complements `X` in
`E`. -/
theorem lambdaPartSum_dualLambda {E : Set β} (f : Set β → ℂ) {lam : ℂ}
    (X : Set β) (hlam : lam ≠ -1) :
    lambdaPartSum E f (dualLambda lam) X = lambdaPartSum E f lam (E \ X) := by
  rw [lambdaPartSum_def, lambdaPartSum_def]
  refine finsum_mem_congr rfl fun W hW ↦ ?_
  have hWE : W ⊆ E := hW
  rw [dualLambda_dualLambda hlam, show W \ (E \ X) = W ∩ X from ext fun a ↦ by grind,
    show W ∩ (E \ X) = W \ X from ext fun a ↦ by grind]
  ring
private theorem realLambdaPartSum_compl {E : Set β} [Finite E] (f : Set β → ℝ) {lam : ℝ}
    (hlam : lam ≠ -1) (X : Set β) :
    realLambdaPartSum E f (realDualLambda lam) X = realLambdaPartSum E f lam (E \ X) := by
  apply Complex.ofReal_injective
  have hlamC : (lam : ℂ) ≠ -1 := fun h ↦ hlam (Complex.ofReal_injective (by simpa using h))
  rw [ofReal_realLambdaPartSum, ofReal_realLambdaPartSum, ofReal_realDualLambda,
    lambdaPartSum_dualLambda _ X hlamC]
private theorem lambdaPartSum_lambdaReduce_notMem {E : Set β} [Finite E]
    (f : Set β → ℂ) (lam : ℂ) {e : β} (he : e ∈ E) {X : Set β} (hX : X ⊆ E \ {e}) :
    lambdaPartSum (E \ {e}) (lambdaReduce f lam e) lam X =
      lambdaPartSum E f lam X / (f ∅ + lam * f {e}) := by
  have heX : e ∉ X := fun h ↦ (hX h).2 rfl
  have hfin : (E \ {e}).Finite := (Set.toFinite E).sdiff
  rw [lambdaPartSum_def, lambdaPartSum_def, finsum_powerset_split he,
    ← finsum_mem_add_distrib hfin.powerset, div_eq_inv_mul, mul_finsum_mem]
  refine finsum_mem_congr rfl fun W hW ↦ ?_
  have hWfin : W.Finite := hfin.subset hW
  have heW : e ∉ W := fun h ↦ (hW h).2 rfl
  rw [show insert e W \ X = insert e (W \ X) by grind, show insert e W ∩ X = W ∩ X by grind,
    ncard_insert_of_notMem (fun h : e ∈ W \ X ↦ heW h.1) hWfin.sdiff, pow_succ,
    lambdaReduce_def, div_eq_inv_mul]
  ring
private theorem lambdaPartSum_lambdaReduce_mem {E : Set β} [Finite E]
    (f : Set β → ℂ) (lam : ℂ) {e : β} (he : e ∈ E) {X : Set β} (hX : X ⊆ E \ {e}) :
    lambdaPartSum (E \ {e}) (lambdaReduce f (dualLambda lam) e) lam X =
      lambdaPartSum E f lam (insert e X) / (f ∅ + dualLambda lam * f {e}) := by
  have heX : e ∉ X := fun h ↦ (hX h).2 rfl
  have hfin : (E \ {e}).Finite := (Set.toFinite E).sdiff
  rw [lambdaPartSum_def, lambdaPartSum_def, finsum_powerset_split he,
    ← finsum_mem_add_distrib hfin.powerset, div_eq_inv_mul, mul_finsum_mem]
  refine finsum_mem_congr rfl fun W hW ↦ ?_
  have hWfin : W.Finite := hfin.subset hW
  have heW : e ∉ W := fun h ↦ (hW h).2 rfl
  rw [show W \ insert e X = W \ X by grind, show W ∩ insert e X = W ∩ X by grind,
    show insert e W \ insert e X = W \ X by grind,
    show insert e W ∩ insert e X = insert e (W ∩ X) by grind,
    ncard_insert_of_notMem (fun h : e ∈ W ∩ X ↦ heX h.2) (hWfin.inter_of_left X), pow_succ,
    lambdaReduce_def, div_eq_inv_mul]
  ring
private theorem realLambdaPartSum_realLambdaReduce_notMem {E : Set β} [Finite E]
    (f : Set β → ℝ) (lam : ℝ) {e : β} (he : e ∈ E) {X : Set β} (hX : X ⊆ E \ {e}) :
    realLambdaPartSum (E \ {e}) (realLambdaReduce f lam e) lam X =
      realLambdaPartSum E f lam X / (f ∅ + lam * f {e}) := by
  have _ : Finite ↥(E \ {e}) := (Set.toFinite E).sdiff.to_subtype
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_realLambdaPartSum, ofReal_realLambdaPartSum,
    ← lambdaPartSum_lambdaReduce_notMem (fun W ↦ (f W : ℂ)) (lam : ℂ) he hX]
  exact congrArg (fun g ↦ lambdaPartSum (E \ {e}) g (lam : ℂ) X)
    (funext fun _ ↦ by simp [realLambdaReduce_def, lambdaReduce_def])
private theorem realLambdaPartSum_realLambdaReduce_mem {E : Set β} [Finite E]
    (f : Set β → ℝ) (lam : ℝ) {e : β} (he : e ∈ E) {X : Set β} (hX : X ⊆ E \ {e}) :
    realLambdaPartSum (E \ {e}) (realLambdaReduce f (realDualLambda lam) e) lam X =
      realLambdaPartSum E f lam (insert e X) / (f ∅ + realDualLambda lam * f {e}) := by
  have _ : Finite ↥(E \ {e}) := (Set.toFinite E).sdiff.to_subtype
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_realLambdaPartSum, ofReal_realLambdaPartSum, ofReal_realDualLambda,
    ← lambdaPartSum_lambdaReduce_mem (fun W ↦ (f W : ℂ)) (lam : ℂ) he hX]
  exact congrArg (fun g ↦ lambdaPartSum (E \ {e}) g (lam : ℂ) X)
    (funext fun _ ↦ by simp [realLambdaReduce_def, lambdaReduce_def, ofReal_realDualLambda])
/-- The real $\lambda$-rank function `(Q^(λ) f)(X)` with repaired exponent `|X|` in
`log_2 (((1 + λ*) ^ |X| * Z_λ(E, f, ∅)) / Z_λ(E, f, X))`. -/
noncomputable def realLambdaRank (E : Set β) (f : Set β → ℝ) (lam : ℝ) (X : Set β) : ℝ :=
  Real.logb 2 (((1 + realDualLambda lam) ^ X.ncard * realLambdaPartSum E f lam ∅) /
    realLambdaPartSum E f lam X)
/-- Unfolding characterization of `Graph.realLambdaRank`. -/
theorem realLambdaRank_def (E : Set β) (f : Set β → ℝ) (lam : ℝ) (X : Set β) :
    realLambdaRank E f lam X =
      Real.logb 2 (((1 + realDualLambda lam) ^ X.ncard * realLambdaPartSum E f lam ∅) /
        realLambdaPartSum E f lam X) := rfl
/-- When the empty-set partition sum is positive, `realLambdaRank E f lam ∅ = 0`. -/
@[simp]
theorem realLambdaRank_empty (E : Set β) (f : Set β → ℝ) (lam : ℝ)
    (hpos : 0 < realLambdaPartSum E f lam ∅) :
    realLambdaRank E f lam ∅ = 0 := by
  rw [realLambdaRank_def, ncard_empty, pow_zero, one_mul, div_self hpos.ne', Real.logb_one]
private theorem realLambdaPartSum_graphic_one {G : _root_.Graph α β} [Finite V(G)] [Finite E(G)]
    {X : Set β} (hX : X ⊆ E(G)) :
    realLambdaPartSum E(G) (graphicRealBinaryFun G) 1 X =
      (2 : ℝ) ^ (G.cycleMatroid.rank - G.cycleMatroid.rk X) := by
  have hfinE : E(G).Finite := Set.toFinite E(G)
  let S : Set (Set β) := {W : Set β | W ⊆ E(G) \ X ∧ edgeCharVec E(G) W ∈ cocircuitSpace G}
  have hSfin : S.Finite := hfinE.powerset.subset fun W hW ↦ hW.1.trans sdiff_subset
  rw [realLambdaPartSum_def, realDualLambda_one]
  have hcongr :
      (∑ᶠ W ∈ 𝒫 E(G), (1 : ℝ) ^ (W \ X).ncard * (0 : ℝ) ^ (W ∩ X).ncard *
          graphicRealBinaryFun G W) = ∑ᶠ W ∈ S, (1 : ℝ) := by
    rw [← finsum_mem_inter_support _ (𝒫 E(G)), ← finsum_mem_inter_support _ S]
    refine finsum_mem_congr ?_ fun W hW ↦ ?_
    · ext W
      simp only [mem_inter_iff, mem_powerset_iff, mem_support, S, mem_ofPred_eq, one_pow, one_mul,
        ne_eq, one_ne_zero, not_false_eq_true, and_true]
      refine ⟨fun ⟨hWE, hne⟩ ↦ ?_, fun ⟨hWsub, hWco⟩ ↦ ?_⟩
      · have hinter0 : (W ∩ X).ncard = 0 := by
          by_contra hpos; rw [zero_pow hpos, zero_mul] at hne; exact hne rfl
        have hinter_emp : W ∩ X = ∅ :=
          (Set.ncard_eq_zero ((hfinE.subset hWE).inter_of_left X)).mp hinter0
        have hWsub : W ⊆ E(G) \ X := fun a haW ↦
          ⟨hWE haW, fun haX ↦ notMem_empty a (hinter_emp ▸ ⟨haW, haX⟩)⟩
        have hWco : edgeCharVec E(G) W ∈ cocircuitSpace G := by
          by_contra hnot
          rw [graphicRealBinaryFun_of_notMem (fun h ↦ hnot h.2), mul_zero] at hne
          exact hne rfl
        exact ⟨hWsub, hWco⟩
      · have hWE : W ⊆ E(G) := hWsub.trans sdiff_subset
        have hinter_emp : W ∩ X = ∅ :=
          eq_empty_of_forall_notMem fun a ⟨haW, haX⟩ ↦ (hWsub haW).2 haX
        rw [hinter_emp, ncard_empty, pow_zero, graphicRealBinaryFun_of_mem hWE hWco, mul_one]
        exact ⟨hWE, one_ne_zero⟩
    · obtain ⟨⟨hWsub, hWco⟩, -⟩ := hW
      have hinter_emp : W ∩ X = ∅ := eq_empty_of_forall_notMem fun a ⟨haW, haX⟩ ↦ (hWsub haW).2 haX
      rw [one_pow, one_mul, hinter_emp, ncard_empty, pow_zero, one_mul,
        graphicRealBinaryFun_of_mem (hWsub.trans sdiff_subset) hWco]
  rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hSfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, hSfin.coe_toFinset]
  have hcount := ncard_cocircuitSets_eq_two_pow_rank (G := G) (Y := E(G) \ X) sdiff_subset
  rw [sdiff_sdiff_eq_self hX] at hcount
  rw [hcount]; norm_cast
private theorem realLambdaPartSum_graphic_zero {G : _root_.Graph α β} [Finite V(G)] [Finite E(G)]
    (X : Set β) :
    realLambdaPartSum E(G) (graphicRealBinaryFun G) 0 X =
      (2 : ℝ) ^ (G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ X)) := by
  have h := realLambdaPartSum_compl (E := E(G)) (graphicRealBinaryFun G) (lam := 1) (by norm_num) X
  rw [realDualLambda_one] at h
  rw [h, realLambdaPartSum_graphic_one sdiff_subset]
/-- Graphic specialization at $\lambda = 1$: for a finite multigraph `G` and `X ⊆ E(G)`,
`realLambdaRank E(G) (graphicRealBinaryFun G) 1 X = G.cycleMatroid.rk X`. -/
theorem realLambdaRank_graphic_one {G : _root_.Graph α β} [Finite V(G)] [Finite E(G)]
    {X : Set β} (hX : X ⊆ E(G)) :
    realLambdaRank E(G) (graphicRealBinaryFun G) 1 X = (G.cycleMatroid.rk X : ℝ) := by
  rw [realLambdaRank_def, realDualLambda_one, add_zero, one_pow, one_mul,
    realLambdaPartSum_graphic_one (empty_subset _), realLambdaPartSum_graphic_one hX,
    Matroid.rk_empty, Nat.sub_zero]
  have hdiv : ((2 : ℝ) ^ G.cycleMatroid.rank) /
      ((2 : ℝ) ^ (G.cycleMatroid.rank - G.cycleMatroid.rk X)) =
      (2 : ℝ) ^ G.cycleMatroid.rk X := by
    rw [div_eq_iff (by positivity), ← pow_add, Nat.add_sub_cancel' (G.cycleMatroid.rk_le_rank X)]
  rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
/-- Cographic specialization at $\lambda = 0$: for a finite multigraph `G` and `X ⊆ E(G)`,
`realLambdaRank E(G) (graphicRealBinaryFun G) 0 X = G.bondMatroid.rk X`. -/
theorem realLambdaRank_graphic_zero {G : _root_.Graph α β} [Finite V(G)] [Finite E(G)]
    {X : Set β} (hX : X ⊆ E(G)) :
    realLambdaRank E(G) (graphicRealBinaryFun G) 0 X = (G.bondMatroid.rk X : ℝ) := by
  rw [realLambdaRank_def, realDualLambda_zero]
  norm_num
  rw [realLambdaPartSum_graphic_zero ∅, realLambdaPartSum_graphic_zero X,
    sdiff_empty, ← G.cycleMatroid_ground, Matroid.rk_ground, G.cycleMatroid_ground, Nat.sub_self,
    pow_zero, mul_one]
  have hle : G.cycleMatroid.rk (E(G) \ X) ≤ G.cycleMatroid.rank :=
    G.cycleMatroid.rk_le_rank (E(G) \ X)
  have hdual := G.cycleMatroid.dual_rk_add_rank (X := X) (by rwa [_root_.Graph.cycleMatroid_ground])
  rw [_root_.Graph.cycleMatroid_ground, ← _root_.Graph.bondMatroid_def] at hdual
  have hdiv : ((2 : ℝ) ^ X.ncard) /
      ((2 : ℝ) ^ (G.cycleMatroid.rank - G.cycleMatroid.rk (E(G) \ X))) =
      (2 : ℝ) ^ G.bondMatroid.rk X := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
/-- Matroid-style rank duality for `realLambdaRank`: for `-1 < lam`, `X ⊆ E`, and positive
partition sums, `|X| + Q^(λ)(E \ X) - Q^(λ)(E) + Q^(λ)(∅) = Q^(λ*)(X)`. -/
theorem realLambdaRank_realDualLambda {E : Set β} [Finite E] (f : Set β → ℝ) {lam : ℝ}
    {X : Set β} (hlam : -1 < lam) (hX : X ⊆ E)
    (hZ0 : 0 < realLambdaPartSum E f lam ∅)
    (hZE : 0 < realLambdaPartSum E f lam E)
    (hZXc : 0 < realLambdaPartSum E f lam (E \ X)) :
    (X.ncard : ℝ) + realLambdaRank E f lam (E \ X) - realLambdaRank E f lam E +
        realLambdaRank E f lam ∅ =
      realLambdaRank E f (realDualLambda lam) X := by
  have h1lam : 0 < 1 + lam := by linarith
  have hlam_ne : lam ≠ -1 := by linarith
  have h1dual : 0 < 1 + realDualLambda lam := by
    rw [one_add_realDualLambda h1lam.ne']; positivity
  have hZdual0 : realLambdaPartSum E f (realDualLambda lam) ∅ = realLambdaPartSum E f lam E := by
    simpa [sdiff_empty] using realLambdaPartSum_compl f hlam_ne ∅
  have hZdualX : realLambdaPartSum E f (realDualLambda lam) X = realLambdaPartSum E f lam (E \ X) :=
    realLambdaPartSum_compl f hlam_ne X
  have hcard : X.ncard + (E \ X).ncard = E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right ((Set.toFinite E).subset hX) (Set.toFinite E).sdiff,
      union_sdiff_cancel hX]
  rw [realLambdaRank_empty E f lam hZ0, add_zero, realLambdaRank_def, realLambdaRank_def,
    realLambdaRank_def, realDualLambda_realDualLambda hlam_ne, hZdual0, hZdualX,
    Real.logb_div (by positivity) hZXc.ne', Real.logb_mul (by positivity) hZ0.ne', Real.logb_pow,
    Real.logb_div (by positivity) hZE.ne', Real.logb_mul (by positivity) hZ0.ne', Real.logb_pow,
    Real.logb_div (by positivity) hZXc.ne', Real.logb_mul (by positivity) hZE.ne', Real.logb_pow]
  have hlog_sum : Real.logb 2 (1 + lam) + Real.logb 2 (1 + realDualLambda lam) = 1 := by
    rw [← Real.logb_mul h1lam.ne' h1dual.ne', one_add_realDualLambda_mul h1lam.ne',
      Real.logb_self_eq_one (by norm_num)]
  have hcardR : (E.ncard : ℝ) = (X.ncard : ℝ) + ((E \ X).ncard : ℝ) := by exact_mod_cast hcard.symm
  rw [hcardR]; linear_combination -(X.ncard : ℝ) * hlog_sum
/-- Loopiness of `e` under `(E, f, lam)`:
`loopy^(λ)(f, e) = Q^(λ*)(f)(E) - Q^(λ*)(f)(E \ {e})`. -/
noncomputable def realLoopiness (E : Set β) (f : Set β → ℝ) (lam : ℝ) (e : β) : ℝ :=
  realLambdaRank E f (realDualLambda lam) E - realLambdaRank E f (realDualLambda lam) (E \ {e})
/-- Unfolding characterization of `Graph.realLoopiness`. -/
theorem realLoopiness_def (E : Set β) (f : Set β → ℝ) (lam : ℝ) (e : β) :
    realLoopiness E f lam e =
      realLambdaRank E f (realDualLambda lam) E -
        realLambdaRank E f (realDualLambda lam) (E \ {e}) := rfl
/-- Coloopiness of `e` under `(E, f, lam)`:
`coloopy^(λ)(f, e) = Q^(λ)(f)(E) - Q^(λ)(f)(E \ {e})`. -/
noncomputable def realColoopiness (E : Set β) (f : Set β → ℝ) (lam : ℝ) (e : β) : ℝ :=
  realLambdaRank E f lam E - realLambdaRank E f lam (E \ {e})
/-- Unfolding characterization of `Graph.realColoopiness`. -/
theorem realColoopiness_def (E : Set β) (f : Set β → ℝ) (lam : ℝ) (e : β) :
    realColoopiness E f lam e =
      realLambdaRank E f lam E - realLambdaRank E f lam (E \ {e}) := rfl
/-- Duality between coloopiness and loopiness:
`coloopy^(λ)(f, e) = loopy^(λ*)(f, e)` for `lam ≠ -1`. -/
theorem realColoopiness_eq_realLoopiness_dual (E : Set β) (f : Set β → ℝ) {lam : ℝ}
    (e : β) (hlam : lam ≠ -1) :
    realColoopiness E f lam e = realLoopiness E f (realDualLambda lam) e := by
  rw [realColoopiness_def, realLoopiness_def, realDualLambda_realDualLambda hlam]
/-- The real $\lambda$-Tutte–Whitney function:
`R_1^(λ)(E, f; x, y) = y ^ (-Q^(λ)f(E)) * ∑ X ⊆ E, (x * y) ^ (Q^(λ)f(E) - Q^(λ)f(X)) * y ^ |X|`. -/
noncomputable def realLambdaTutteWhitney (E : Set β) (f : Set β → ℝ) (lam x y : ℝ) : ℝ :=
  y ^ (-realLambdaRank E f lam E) *
    ∑ᶠ X ∈ 𝒫 E, (x * y) ^ (realLambdaRank E f lam E - realLambdaRank E f lam X) * y ^ X.ncard
/-- Unfolding characterization of `Graph.realLambdaTutteWhitney`. -/
theorem realLambdaTutteWhitney_def (E : Set β) (f : Set β → ℝ) (lam x y : ℝ) :
    realLambdaTutteWhitney E f lam x y =
      y ^ (-realLambdaRank E f lam E) *
        ∑ᶠ X ∈ 𝒫 E,
          (x * y) ^ (realLambdaRank E f lam E - realLambdaRank E f lam X) * y ^ X.ncard := rfl
private theorem realLambdaRank_sdiff_realLambdaReduce_eq {E : Set β} [Finite E]
    (f : Set β → ℝ) (lam : ℝ) {e : β} (he : e ∈ E) {X : Set β}
    (hX : X ⊆ E \ {e}) (hden : f ∅ + lam * f {e} ≠ 0)
    (hZX : 0 < realLambdaPartSum E f lam X) :
    realLambdaRank (E \ {e}) (realLambdaReduce f lam e) lam X = realLambdaRank E f lam X := by
  rw [realLambdaRank_def, realLambdaRank_def,
    realLambdaPartSum_realLambdaReduce_notMem f lam he (empty_subset _),
    realLambdaPartSum_realLambdaReduce_notMem f lam he hX]
  congr 1; field_simp [hden, hZX.ne']
private theorem realLambdaRank_sdiff_realDualLambdaReduce_eq {E : Set β} [Finite E]
    (f : Set β → ℝ) {lam : ℝ} (hlam : -1 < lam) {e : β} (he : e ∈ E) {X : Set β}
    (hX : X ⊆ E \ {e}) (hden : f ∅ + realDualLambda lam * f {e} ≠ 0)
    (hZ0 : 0 < realLambdaPartSum E f lam ∅) (hZe : 0 < realLambdaPartSum E f lam {e})
    (hZins : 0 < realLambdaPartSum E f lam (insert e X)) :
    realLambdaRank (E \ {e}) (realLambdaReduce f (realDualLambda lam) e) lam X =
      realLambdaRank E f lam (insert e X) - realLambdaRank E f lam {e} := by
  have h1lam : 0 < 1 + lam := by linarith
  have h1dual : 0 < 1 + realDualLambda lam := by rw [one_add_realDualLambda h1lam.ne']; positivity
  have heX : e ∉ X := fun h ↦ (hX h).2 rfl
  rw [realLambdaRank_def, realLambdaRank_def, realLambdaRank_def,
    realLambdaPartSum_realLambdaReduce_mem f lam he (empty_subset _),
    realLambdaPartSum_realLambdaReduce_mem f lam he hX, insert_empty_eq,
    ncard_insert_of_notMem heX ((Set.toFinite E).sdiff.subset hX), ncard_singleton, pow_one,
    ← Real.logb_div (by positivity) (by positivity)]
  congr 1; rw [pow_succ]; field_simp [hden, hZ0.ne', hZe.ne', hZins.ne', h1dual.ne']
private theorem realLoopiness_eq_one_sub_rank_singleton {E : Set β} [Finite E]
    (f : Set β → ℝ) {lam : ℝ} (hlam : -1 < lam) {e : β} (he : e ∈ E)
    (hZ0 : 0 < realLambdaPartSum E f lam ∅) (hZe : 0 < realLambdaPartSum E f lam {e})
    (hZE : 0 < realLambdaPartSum E f lam E) :
    realLoopiness E f lam e = 1 - realLambdaRank E f lam {e} := by
  rw [realLoopiness_def]
  have hdual_E := realLambdaRank_realDualLambda f hlam Subset.rfl hZ0 hZE
    (by simpa [sdiff_self] using hZ0)
  have hdual_Ee := realLambdaRank_realDualLambda f hlam (sdiff_subset (t := {e})) hZ0 hZE
    (by rwa [sdiff_sdiff_eq_self (singleton_subset_iff.mpr he)])
  rw [sdiff_self, realLambdaRank_empty E f lam hZ0, add_zero, add_zero] at hdual_E
  rw [sdiff_sdiff_eq_self (singleton_subset_iff.mpr he), realLambdaRank_empty E f lam hZ0,
    add_zero] at hdual_Ee
  rw [← hdual_E, ← hdual_Ee]
  have hcard : (E \ {e}).ncard + 1 = E.ncard := by
    rw [← ncard_singleton e,
      ← ncard_union_eq disjoint_sdiff_left (Set.toFinite E).sdiff (finite_singleton e),
      sdiff_union_of_subset (singleton_subset_iff.mpr he)]
  have hcardR : (E.ncard : ℝ) = ((E \ {e}).ncard : ℝ) + 1 := by exact_mod_cast hcard.symm
  linarith
/-- The $\lambda$-deletion–contraction relation for `realLambdaTutteWhitney`: for a finite set `E`,
`e ∈ E`, `-1 < lam`, `0 < x`, `0 < y`, nonvanishing $\lambda$- and $\lambda^*$-reduction
denominators, and positive partition sums,
`R_1^(λ)(E, f; x, y) = x ^ coloopy^(λ)(f, e) * R_1^(λ)(E \ {e}, f ∣_λ e; x, y) +
  y ^ loopy^(λ)(f, e) * R_1^(λ)(E \ {e}, f ∣_{λ*} e; x, y)`. -/
theorem realLambdaTutteWhitney_eq_add_realLambdaReduce {E : Set β} [Finite E]
    (f : Set β → ℝ) {lam x y : ℝ} {e : β} (he : e ∈ E)
    (hlam : -1 < lam) (hx : 0 < x) (hy : 0 < y)
    (hden : f ∅ + lam * f {e} ≠ 0)
    (hdenDual : f ∅ + realDualLambda lam * f {e} ≠ 0)
    (hpos : ∀ X ⊆ E, 0 < realLambdaPartSum E f lam X) :
    realLambdaTutteWhitney E f lam x y =
      x ^ realColoopiness E f lam e *
          realLambdaTutteWhitney (E \ {e}) (realLambdaReduce f lam e) lam x y +
        y ^ realLoopiness E f lam e *
          realLambdaTutteWhitney (E \ {e}) (realLambdaReduce f (realDualLambda lam) e) lam x y := by
  have hfin : (E \ {e}).Finite := (Set.toFinite E).sdiff
  have hZ0 := hpos ∅ (empty_subset _)
  have hZe := hpos {e} (singleton_subset_iff.mpr he)
  have hZE := hpos E Subset.rfl
  have hQ_red : ∀ X ⊆ E \ {e},
      realLambdaRank (E \ {e}) (realLambdaReduce f lam e) lam X = realLambdaRank E f lam X :=
    fun X hX ↦ realLambdaRank_sdiff_realLambdaReduce_eq f lam he hX hden
      (hpos X (hX.trans sdiff_subset))
  have hQ_dual : ∀ X ⊆ E \ {e},
      realLambdaRank (E \ {e}) (realLambdaReduce f (realDualLambda lam) e) lam X =
        realLambdaRank E f lam (insert e X) - realLambdaRank E f lam {e} :=
    fun X hX ↦ realLambdaRank_sdiff_realDualLambdaReduce_eq f hlam he hX hdenDual hZ0 hZe
      (hpos (insert e X) (insert_subset he (hX.trans sdiff_subset)))
  have hinsE : insert e (E \ {e}) = E := insert_sdiff_singleton.trans (insert_eq_of_mem he)
  have hloopy := realLoopiness_eq_one_sub_rank_singleton f hlam he hZ0 hZe hZE
  rw [realLambdaTutteWhitney_def, finsum_powerset_split he, mul_add]
  congr 1
  · rw [realLambdaTutteWhitney_def, hQ_red (E \ {e}) Subset.rfl, realColoopiness_def,
      mul_finsum_mem, mul_finsum_mem, mul_finsum_mem]
    refine finsum_mem_congr rfl fun X hX ↦ ?_
    rw [hQ_red X hX]
    set qE := realLambdaRank E f lam E
    set qEe := realLambdaRank E f lam (E \ {e})
    set qX := realLambdaRank E f lam X
    have hxpow : x ^ (qE - qEe) * x ^ (qEe - qX) = x ^ (qE - qX) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hypow : y ^ (qEe - qX) * y ^ (-qEe) = y ^ (qE - qX) * y ^ (-qE) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    rw [Real.mul_rpow hx.le hy.le, Real.mul_rpow hx.le hy.le]
    symm
    calc
      x ^ (qE - qEe) * (y ^ (-qEe) * (x ^ (qEe - qX) * y ^ (qEe - qX) * y ^ X.ncard))
          = (x ^ (qE - qEe) * x ^ (qEe - qX)) * (y ^ (qEe - qX) * y ^ (-qEe)) * y ^ X.ncard := by
            ring
      _ = x ^ (qE - qX) * (y ^ (qE - qX) * y ^ (-qE)) * y ^ X.ncard := by rw [hxpow, hypow]
      _ = y ^ (-qE) * (x ^ (qE - qX) * y ^ (qE - qX) * y ^ X.ncard) := by ring
  · rw [realLambdaTutteWhitney_def, hQ_dual (E \ {e}) Subset.rfl, hinsE, hloopy,
      mul_finsum_mem, mul_finsum_mem, mul_finsum_mem]
    refine finsum_mem_congr rfl fun X hX ↦ ?_
    have heX : e ∉ X := fun h ↦ (hX h).2 rfl
    rw [hQ_dual X hX, ncard_insert_of_notMem heX (hfin.subset hX), pow_succ]
    set qE := realLambdaRank E f lam E
    set qe := realLambdaRank E f lam {e}
    set qins := realLambdaRank E f lam (insert e X)
    rw [show qE - qe - (qins - qe) = qE - qins by ring]
    have hypow : y ^ (1 - qe) * y ^ (-(qE - qe)) = y ^ (-qE) * y := by
      rw [← Real.rpow_add hy, show (1 - qe) + -(qE - qe) = -qE + 1 by ring,
        Real.rpow_add hy, Real.rpow_one]
    calc
      y ^ (-qE) * ((x * y) ^ (qE - qins) * (y ^ X.ncard * y))
          = (y ^ (-qE) * y) * ((x * y) ^ (qE - qins) * y ^ X.ncard) := by ring
      _ = (y ^ (1 - qe) * y ^ (-(qE - qe))) * ((x * y) ^ (qE - qins) * y ^ X.ncard) := by
          rw [hypow]
      _ = y ^ (1 - qe) * (y ^ (-(qE - qe)) * ((x * y) ^ (qE - qins) * y ^ X.ncard)) := by ring
/-- Unconditional `[0, 1]` corollary of the $\lambda$-deletion–contraction relation: for a finite
set `E`, `e ∈ E`, `0 ≤ lam ≤ 1`, nonnegative `f : Set β → ℝ` on `𝒫 E` with `0 < f ∅`, and
`0 < x`, `0 < y`, every partition sum and reduction denominator is strictly positive, so the
$\lambda$-deletion–contraction identity holds unconditionally. -/
theorem realLambdaTutteWhitney_eq_add_of_nonneg {E : Set β} [Finite E]
    (f : Set β → ℝ) {lam x y : ℝ} {e : β} (he : e ∈ E)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hf0 : 0 < f ∅) (hf : ∀ W ⊆ E, 0 ≤ f W)
    (hx : 0 < x) (hy : 0 < y) :
    realLambdaTutteWhitney E f lam x y =
      x ^ realColoopiness E f lam e *
          realLambdaTutteWhitney (E \ {e}) (realLambdaReduce f lam e) lam x y +
        y ^ realLoopiness E f lam e *
          realLambdaTutteWhitney (E \ {e}) (realLambdaReduce f (realDualLambda lam) e) lam x y := by
  have h1lam : 0 < 1 + lam := by linarith
  have hdual0 : 0 ≤ realDualLambda lam := div_nonneg (by linarith) h1lam.le
  have hfe : 0 ≤ f {e} := hf {e} (singleton_subset_iff.mpr he)
  have hden : f ∅ + lam * f {e} ≠ 0 := (add_pos_of_pos_of_nonneg hf0 (mul_nonneg hlam0 hfe)).ne'
  have hdenDual : f ∅ + realDualLambda lam * f {e} ≠ 0 :=
    (add_pos_of_pos_of_nonneg hf0 (mul_nonneg hdual0 hfe)).ne'
  have hpos : ∀ X ⊆ E, 0 < realLambdaPartSum E f lam X := fun X _ ↦ by
    have hfinP : (𝒫 E).Finite := (Set.toFinite E).powerset
    rw [realLambdaPartSum_def, finsum_mem_eq_finite_toFinset_sum _ hfinP]
    have hmem0 : (∅ : Set β) ∈ hfinP.toFinset := hfinP.mem_toFinset.mpr (empty_subset E)
    have hterm_nonneg : ∀ W ∈ hfinP.toFinset,
        0 ≤ lam ^ (W \ X).ncard * realDualLambda lam ^ (W ∩ X).ncard * f W := fun W hW ↦
      mul_nonneg (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg hdual0 _))
        (hf W (hfinP.mem_toFinset.mp hW))
    exact lt_of_lt_of_le (by simpa using hf0) (Finset.single_le_sum hterm_nonneg hmem0)
  exact realLambdaTutteWhitney_eq_add_realLambdaReduce f he (by linarith) hx hy hden hdenDual hpos

/-! ### 4. Errata Witnesses for the Printed $|V|$ Exponent and Vanishing Denominators -/
/-- The formula for $(Q^{(\lambda)}f)(X)$ as printed in Section 3.3 of `arXiv:2406.15746v1`, with
fixed exponent `vertCard` (`|V|`) in place of `|X|`. -/
noncomputable def paperPrintedLambdaRank (vertCard : ℕ) (E : Set β) (f : Set β → ℝ)
    (lam : ℝ) (X : Set β) : ℝ :=
  Real.logb 2 (((1 + realDualLambda lam) ^ vertCard * realLambdaPartSum E f lam ∅) /
    realLambdaPartSum E f lam X)
/-- Unfolding characterization of `Graph.paperPrintedLambdaRank`. -/
theorem paperPrintedLambdaRank_def (vertCard : ℕ) (E : Set β) (f : Set β → ℝ)
    (lam : ℝ) (X : Set β) :
    paperPrintedLambdaRank vertCard E f lam X =
      Real.logb 2 (((1 + realDualLambda lam) ^ vertCard * realLambdaPartSum E f lam ∅) /
        realLambdaPartSum E f lam X) := rfl
/-- The $\lambda$-Tutte–Whitney function evaluated with `paperPrintedLambdaRank vertCard`. -/
noncomputable def paperPrintedLambdaTutteWhitney (vertCard : ℕ) (E : Set β) (f : Set β → ℝ)
    (lam x y : ℝ) : ℝ :=
  y ^ (-paperPrintedLambdaRank vertCard E f lam E) *
    ∑ᶠ X ∈ 𝒫 E,
      (x * y) ^ (paperPrintedLambdaRank vertCard E f lam E -
        paperPrintedLambdaRank vertCard E f lam X) * y ^ X.ncard
/-- Unfolding characterization of `Graph.paperPrintedLambdaTutteWhitney`. -/
theorem paperPrintedLambdaTutteWhitney_def (vertCard : ℕ) (E : Set β) (f : Set β → ℝ)
    (lam x y : ℝ) :
    paperPrintedLambdaTutteWhitney vertCard E f lam x y =
      y ^ (-paperPrintedLambdaRank vertCard E f lam E) *
        ∑ᶠ X ∈ 𝒫 E,
          (x * y) ^ (paperPrintedLambdaRank vertCard E f lam E -
            paperPrintedLambdaRank vertCard E f lam X) * y ^ X.ncard := rfl
private theorem realLambdaPartSum_empty_set (f : Set Unit → ℝ) (lam : ℝ) (X : Set Unit) :
    realLambdaPartSum (∅ : Set Unit) f lam X = f ∅ := by
  rw [realLambdaPartSum_def, powerset_empty, finsum_mem_singleton]; simp
private theorem realLambdaPartSum_singleton_unit (f : Set Unit → ℝ) (lam : ℝ) (X : Set Unit) :
    realLambdaPartSum ({()} : Set Unit) f lam X =
      f ∅ + (@ite ℝ (() ∈ X) (Classical.propDecidable _) (realDualLambda lam) lam) * f {()} := by
  rw [realLambdaPartSum_def, powerset_singleton,
    finsum_mem_pair (empty_ne_singleton () : (∅ : Set Unit) ≠ {()})]
  simp only [empty_sdiff, ncard_empty, pow_zero, empty_inter, one_mul]
  congr 1
  by_cases h : () ∈ X
  · rw [show ({()} : Set Unit) \ X = ∅ by grind, show ({()} : Set Unit) ∩ X = {()} by grind,
      ncard_empty, ncard_singleton]; simp [h]
  · rw [show ({()} : Set Unit) \ X = {()} by grind, show ({()} : Set Unit) ∩ X = ∅ by grind,
      ncard_singleton, ncard_empty]; simp [h]
/-- Counterexample on $G = K_2$ (`_root_.Graph.banana false true {()}`) to the printed $|V|$
exponent: with `V(G).ncard = 2`, `E(G).ncard = 1`, `f = graphicRealBinaryFun G`, and `lam = 0`,
the printed formula yields `paperPrintedLambdaRank 2 E(G) f 0 ∅ = 2 ≠ 0`. -/
theorem paperPrintedLambdaRank_banana_empty_eq_two :
    let G : _root_.Graph Bool Unit := _root_.Graph.banana false true {()}
    V(G).ncard = 2 ∧ E(G).ncard = 1 ∧
      paperPrintedLambdaRank 2 E(G) (graphicRealBinaryFun G) 0 ∅ = 2 ∧
      paperPrintedLambdaRank 2 E(G) (graphicRealBinaryFun G) 0 ∅ ≠ 0 := by
  intro G
  have hZ0 : realLambdaPartSum E(G) (graphicRealBinaryFun G) 0 ∅ = 1 := by
    rw [_root_.Graph.edgeSet_banana, realLambdaPartSum_singleton_unit]; simp
  have hEq : paperPrintedLambdaRank 2 E(G) (graphicRealBinaryFun G) 0 ∅ = 2 := by
    rw [paperPrintedLambdaRank_def, realDualLambda_zero, hZ0]
    rw [show ((1 + 1) ^ 2 * (1 : ℝ)) / 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact ⟨by rw [_root_.Graph.vertexSet_banana, ncard_pair Bool.false_ne_true],
    by rw [_root_.Graph.edgeSet_banana, ncard_singleton], hEq, by rw [hEq]; norm_num⟩
/-- Counterexample on $G = K_2$ (`_root_.Graph.banana false true {()}`) showing that the printed
$|V|$ exponent in `paperPrintedLambdaRank` violates the $\lambda$-deletion–contraction identity at
`lam = 0`, `x = 2`, `y = 3` (both for fixed `|V| = 2` on the right-hand side and for the minor
vertex counts `|V(G/e)| = 1`, `|V(G\e)| = 2`). -/
theorem paperPrintedLambdaTutteWhitney_banana_ne_add :
    let G : _root_.Graph Bool Unit := _root_.Graph.banana false true {()}
    let f := graphicRealBinaryFun G
    let loopyPrinted := paperPrintedLambdaRank 2 E(G) f (realDualLambda 0) E(G) -
      paperPrintedLambdaRank 2 E(G) f (realDualLambda 0) (E(G) \ {()})
    let coloopyPrinted := paperPrintedLambdaRank 2 E(G) f 0 E(G) -
      paperPrintedLambdaRank 2 E(G) f 0 (E(G) \ {()})
    paperPrintedLambdaTutteWhitney 2 E(G) f 0 2 3 ≠
      (2 : ℝ) ^ coloopyPrinted *
          paperPrintedLambdaTutteWhitney 2 (E(G) \ {()}) (realLambdaReduce f 0 ()) 0 2 3 +
        (3 : ℝ) ^ loopyPrinted *
          paperPrintedLambdaTutteWhitney 2 (E(G) \ {()})
            (realLambdaReduce f (realDualLambda 0) ()) 0 2 3 ∧
    paperPrintedLambdaTutteWhitney 2 E(G) f 0 2 3 ≠
      (2 : ℝ) ^ coloopyPrinted *
          paperPrintedLambdaTutteWhitney 1 (E(G) \ {()}) (realLambdaReduce f 0 ()) 0 2 3 +
        (3 : ℝ) ^ loopyPrinted *
          paperPrintedLambdaTutteWhitney 2 (E(G) \ {()})
            (realLambdaReduce f (realDualLambda 0) ()) 0 2 3 := by
  intro G f loopyPrinted coloopyPrinted
  have hE : E(G) = {()} := _root_.Graph.edgeSet_banana ..
  have hEsdiff : E(G) \ {()} = ∅ := by rw [hE, sdiff_self]
  have _ : Finite E(G) := by rw [hE]; exact (finite_singleton ()).to_subtype
  have hf0 : f ∅ = 1 := graphicRealBinaryFun_empty G
  have hf1 : f {()} = 1 := by
    refine graphicRealBinaryFun_of_mem (by rw [hE]) ?_
    rw [mem_cocircuitSpace_iff_exists_edgeCut (by rw [hE])]
    exact ⟨{false}, by simp [G],
      (_root_.Graph.edgeCut_banana_singleton Bool.false_ne_true {()}).symm⟩
  have hZ_0_emp : realLambdaPartSum E(G) f 0 ∅ = 1 := by
    rw [hE, realLambdaPartSum_singleton_unit]; simp [hf0]
  have hZ_0_top : realLambdaPartSum E(G) f 0 E(G) = 2 := by
    rw [hE, realLambdaPartSum_singleton_unit]; simp [hf0, hf1]; norm_num
  have hZ_1_emp : realLambdaPartSum E(G) f 1 ∅ = 2 := by
    rw [hE, realLambdaPartSum_singleton_unit]; simp [hf0, hf1]; norm_num
  have hZ_1_top : realLambdaPartSum E(G) f 1 E(G) = 1 := by
    rw [hE, realLambdaPartSum_singleton_unit]; simp [hf0]
  have hQ0_emp : paperPrintedLambdaRank 2 E(G) f 0 ∅ = 2 :=
    paperPrintedLambdaRank_banana_empty_eq_two.2.2.1
  have hQ0_top : paperPrintedLambdaRank 2 E(G) f 0 E(G) = 1 := by
    rw [paperPrintedLambdaRank_def, realDualLambda_zero, hZ_0_emp, hZ_0_top,
      show ((1 + 1) ^ 2 * (1 : ℝ)) / 2 = 2 by norm_num]
    exact Real.logb_self_eq_one (by norm_num)
  have hQ1_emp : paperPrintedLambdaRank 2 E(G) f 1 ∅ = 0 := by
    rw [paperPrintedLambdaRank_def, realDualLambda_one, hZ_1_emp]; norm_num
  have hQ1_top : paperPrintedLambdaRank 2 E(G) f 1 E(G) = 1 := by
    rw [paperPrintedLambdaRank_def, realDualLambda_one, hZ_1_emp, hZ_1_top,
      show ((1 + 0) ^ 2 * (2 : ℝ)) / 1 = 2 by norm_num]
    exact Real.logb_self_eq_one (by norm_num)
  have hloopy : loopyPrinted = 1 := by
    dsimp [loopyPrinted]; rw [realDualLambda_zero, hEsdiff, hQ1_top, hQ1_emp]; norm_num
  have hcoloopy : coloopyPrinted = -1 := by
    dsimp [coloopyPrinted]; rw [hEsdiff, hQ0_top, hQ0_emp]; norm_num
  have hLHS : paperPrintedLambdaTutteWhitney 2 E(G) f 0 2 3 = 19 / 18 := by
    rw [paperPrintedLambdaTutteWhitney_def, hQ0_top, hE, powerset_singleton,
      finsum_mem_pair (empty_ne_singleton () : (∅ : Set Unit) ≠ {()}),
      ← hE, hQ0_top, hQ0_emp, hE, ncard_empty, pow_zero, mul_one, ncard_singleton, pow_one]
    have hpow1 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    have hpow2 : ((2 : ℝ) * 3) ^ ((1 : ℝ) - 2) = 1 / 6 := by
      rw [show (2 : ℝ) * 3 = 6 by norm_num, show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    have hpow3 : ((2 : ℝ) * 3) ^ ((1 : ℝ) - 1) = 1 := by simp
    rw [hpow1, hpow2, hpow3]; norm_num
  have hred0_emp : realLambdaReduce f 0 () ∅ = 1 :=
    realLambdaReduce_empty f 0 () (by rw [hf0, zero_mul, add_zero]; norm_num)
  have hred1_emp : realLambdaReduce f 1 () ∅ = 1 :=
    realLambdaReduce_empty f 1 () (by rw [hf0, hf1]; norm_num)
  have hRHS_empty : ∀ (k : ℕ) (g : Set Unit → ℝ), g ∅ = 1 →
      paperPrintedLambdaTutteWhitney k ∅ g 0 2 3 = (3 : ℝ) ^ (-(k : ℝ)) := fun k g hg0 ↦ by
    rw [paperPrintedLambdaTutteWhitney_def, powerset_empty, finsum_mem_singleton]
    have hQk : paperPrintedLambdaRank k ∅ g 0 ∅ = (k : ℝ) := by
      rw [paperPrintedLambdaRank_def, realDualLambda_zero, realLambdaPartSum_empty_set, hg0,
        show ((1 + 1) ^ k * (1 : ℝ)) / 1 = (2 : ℝ) ^ k by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hQk]; simp
  rw [hLHS, hloopy, hcoloopy, hEsdiff, realDualLambda_zero,
    hRHS_empty 2 _ hred0_emp, hRHS_empty 2 _ hred1_emp, hRHS_empty 1 _ hred0_emp]
  have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
  have h3m2 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h3m1 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
  have h3p1 : (3 : ℝ) ^ (1 : ℝ) = 3 := Real.rpow_one 3
  simp only [Nat.cast_ofNat, Nat.cast_one, h2m1, h3m2, h3m1, h3p1]
  constructor <;> norm_num
/-- Denominator-singularity witness showing that for unconstrained binary functions `f`, both the
$\lambda$-reduction denominator `f ∅ + lam * f {()}` and the partition sum `realLambdaPartSum` can
vanish (here `f ∅ = 1`, `f {()} = -2`, `lam = 1/2`). -/
theorem exists_realLambdaReduce_denom_eq_zero :
    ∃ (f : Set Unit → ℝ),
      f ∅ = 1 ∧
      f ∅ + (1 / 2 : ℝ) * f {()} = 0 ∧
      realLambdaPartSum ({()} : Set Unit) f (1 / 2 : ℝ) ∅ = 0 := by
  let f : Set Unit → ℝ := fun X ↦ @ite ℝ (X = ∅) (Classical.propDecidable _) 1 (-2)
  have hf0 : f ∅ = 1 := by simp [f]
  have hf1 : f {()} = -2 := by simp [f, (empty_ne_singleton ()).symm]
  refine ⟨f, hf0, by rw [hf0, hf1]; norm_num, ?_⟩
  rw [realLambdaPartSum_singleton_unit]; simp [hf0, hf1]

/-! ### 5. Complex Logarithm-Free Evaluation on Hyperbolae $xy = 2^r$ -/
/-- The complex logarithm-free $\lambda$-Tutte–Whitney evaluation along the hyperbola $xy = 2^r$
(`r : ℕ`), directly avoiding fractional/irrational exponents:
`H^(λ)(E, f; r, y) = ∑ X ⊆ E, ((1 + λ*) ^ |E \ X| * Z_λ(E, f, X) / Z_λ(E, f, E)) ^ r * y ^ |X|`. -/
noncomputable def hyperbolaLambdaTutteWhitney (E : Set β) (f : Set β → ℂ) (lam : ℂ)
    (r : ℕ) (y : ℂ) : ℂ :=
  ∑ᶠ X ∈ 𝒫 E,
    ((1 + dualLambda lam) ^ (E \ X).ncard * lambdaPartSum E f lam X /
      lambdaPartSum E f lam E) ^ r * y ^ X.ncard
/-- Unfolding characterization of `Graph.hyperbolaLambdaTutteWhitney`. -/
theorem hyperbolaLambdaTutteWhitney_def (E : Set β) (f : Set β → ℂ) (lam : ℂ) (r : ℕ) (y : ℂ) :
    hyperbolaLambdaTutteWhitney E f lam r y =
      ∑ᶠ X ∈ 𝒫 E,
        ((1 + dualLambda lam) ^ (E \ X).ncard * lambdaPartSum E f lam X /
          lambdaPartSum E f lam E) ^ r * y ^ X.ncard := rfl
/-- **Agreement along the hyperbola $xy = 2^r$**: in the positive real regime (`-1 < lam`, `0 < y`,
and positive partition sums), the logarithm-free hyperbola specialization at `x = 2^r / y` equals
`y ^ Q^(λ)(E) * R_1^(λ)(E, f; 2^r / y, y)`. -/
theorem realLambdaTutteWhitney_hyperbola_eq {E : Set β} [Finite E]
    (f : Set β → ℝ) {lam y : ℝ} (r : ℕ)
    (hlam : -1 < lam) (hy : 0 < y)
    (hpos : ∀ X ⊆ E, 0 < realLambdaPartSum E f lam X) :
    ((y ^ realLambdaRank E f lam E *
        realLambdaTutteWhitney E f lam ((2 : ℝ) ^ r / y) y : ℝ) : ℂ) =
      hyperbolaLambdaTutteWhitney E (fun W ↦ (f W : ℂ)) (lam : ℂ) r (y : ℂ) := by
  have h1lam : 0 < 1 + lam := by linarith
  have h1dual : 0 < 1 + realDualLambda lam := by rw [one_add_realDualLambda h1lam.ne']; positivity
  have hZ0 := hpos ∅ (empty_subset _)
  have hZE := hpos E Subset.rfl
  have hfin : (𝒫 E).Finite := (Set.toFinite E).powerset
  rw [realLambdaTutteWhitney_def, ← mul_assoc, ← Real.rpow_add hy, add_neg_cancel,
    Real.rpow_zero, one_mul, hyperbolaLambdaTutteWhitney_def,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXE : X ⊆ E := hfin.mem_toFinset.mp hX
  have hZX := hpos X hXE
  have hcard : X.ncard + (E \ X).ncard = E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right ((Set.toFinite E).subset hXE) (Set.toFinite E).sdiff,
      union_sdiff_cancel hXE]
  have hdiff_rank :
      realLambdaRank E f lam E - realLambdaRank E f lam X =
        Real.logb 2 ((1 + realDualLambda lam) ^ (E \ X).ncard *
          realLambdaPartSum E f lam X / realLambdaPartSum E f lam E) := by
    rw [realLambdaRank_def, realLambdaRank_def, ← Real.logb_div (by positivity) (by positivity)]
    congr 1; rw [← hcard, pow_add]; field_simp [hZ0.ne', hZE.ne', hZX.ne', h1dual.ne']
  have hrpow :
      ((2 : ℝ) ^ r / y * y) ^ (realLambdaRank E f lam E - realLambdaRank E f lam X) =
        ((1 + realDualLambda lam) ^ (E \ X).ncard *
          realLambdaPartSum E f lam X / realLambdaPartSum E f lam E) ^ r := by
    rw [div_mul_cancel₀ _ hy.ne', hdiff_rank, ← Real.rpow_natCast (2 : ℝ) r,
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
  rw [hrpow]; push_cast
  rw [ofReal_realDualLambda, ofReal_realLambdaPartSum, ofReal_realLambdaPartSum]
/-- **Complex $\lambda$-deletion–contraction along hyperbolae $xy = 2^r$**: for any complex binary
function `f : Set β → ℂ`, `e ∈ E`, `r : ℕ`, `y : ℂ`, and nonvanishing reduction denominators and
top partition sums, `hyperbolaLambdaTutteWhitney` obeys the logarithm-free
$\lambda$-deletion–contraction recurrence. -/
theorem hyperbolaLambdaTutteWhitney_eq_add_lambdaReduce {E : Set β} [Finite E]
    (f : Set β → ℂ) {lam : ℂ} (r : ℕ) (y : ℂ) {e : β} (he : e ∈ E)
    (hden : f ∅ + lam * f {e} ≠ 0)
    (hdenDual : f ∅ + dualLambda lam * f {e} ≠ 0)
    (hZE : lambdaPartSum E f lam E ≠ 0)
    (hZEe : lambdaPartSum E f lam (E \ {e}) ≠ 0) :
    hyperbolaLambdaTutteWhitney E f lam r y =
      ((1 + dualLambda lam) * lambdaPartSum E f lam (E \ {e}) / lambdaPartSum E f lam E) ^ r *
          hyperbolaLambdaTutteWhitney (E \ {e}) (lambdaReduce f lam e) lam r y +
        y * hyperbolaLambdaTutteWhitney (E \ {e}) (lambdaReduce f (dualLambda lam) e) lam r y := by
  have hfin : (E \ {e}).Finite := (Set.toFinite E).sdiff
  have hinsE : insert e (E \ {e}) = E := insert_sdiff_singleton.trans (insert_eq_of_mem he)
  rw [hyperbolaLambdaTutteWhitney_def, finsum_powerset_split he]
  congr 1
  · rw [hyperbolaLambdaTutteWhitney_def, mul_finsum_mem]
    refine finsum_mem_congr rfl fun X hX ↦ ?_
    have hXE : X ⊆ E \ {e} := hX
    have hnot_in : e ∉ (E \ {e}) \ X := fun h ↦ h.1.2 rfl
    rw [show E \ X = insert e ((E \ {e}) \ X) by grind,
      ncard_insert_of_notMem hnot_in (hfin.subset sdiff_subset), pow_succ',
      lambdaPartSum_lambdaReduce_notMem f lam he hXE,
      lambdaPartSum_lambdaReduce_notMem f lam he Subset.rfl]
    have hfrac :
        (1 + dualLambda lam) * (1 + dualLambda lam) ^ ((E \ {e}) \ X).ncard *
            lambdaPartSum E f lam X / lambdaPartSum E f lam E =
          ((1 + dualLambda lam) * lambdaPartSum E f lam (E \ {e}) / lambdaPartSum E f lam E) *
            ((1 + dualLambda lam) ^ ((E \ {e}) \ X).ncard *
                (lambdaPartSum E f lam X / (f ∅ + lam * f {e})) /
              (lambdaPartSum E f lam (E \ {e}) / (f ∅ + lam * f {e}))) := by
      field_simp [hden, hZE, hZEe]
    rw [hfrac, mul_pow, mul_assoc]
  · rw [hyperbolaLambdaTutteWhitney_def, mul_finsum_mem]
    refine finsum_mem_congr rfl fun X hX ↦ ?_
    have hXE : X ⊆ E \ {e} := hX
    have heX : e ∉ X := fun h ↦ (hXE h).2 rfl
    rw [show E \ insert e X = (E \ {e}) \ X by grind,
      ncard_insert_of_notMem heX (hfin.subset hXE), pow_succ,
      lambdaPartSum_lambdaReduce_mem f lam he hXE,
      lambdaPartSum_lambdaReduce_mem f lam he Subset.rfl, hinsE]
    have hfrac :
        (1 + dualLambda lam) ^ ((E \ {e}) \ X).ncard * lambdaPartSum E f lam (insert e X) /
            lambdaPartSum E f lam E =
          (1 + dualLambda lam) ^ ((E \ {e}) \ X).ncard *
              (lambdaPartSum E f lam (insert e X) / (f ∅ + dualLambda lam * f {e})) /
            (lambdaPartSum E f lam E / (f ∅ + dualLambda lam * f {e})) := by
      field_simp [hdenDual, hZE]
    rw [hfrac]; ring

end LambdaRankAndTutteWhitney

end Graph

end Papers.arxiv_2406_15746
end
