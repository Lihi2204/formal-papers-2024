/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.ExampleModels
public import Papers.arxiv_2407_17972.PrismGraph

import Mathlib.Tactic.FinCases

/-!
# Worked Non-Strong Dual-Cycle Example (Example 10)

Formalizes Example 10 (Section 3.1, `Figures/DualCyclesEx.tex`) of Weiß–Niemeyer
(`arXiv:2407.17972`) under standard Lean axioms: the 6-vertex triangular prism graph
`exDualCycleGraph ≃g prismGraph 3` with twisted subgraph $H_{\mathcal{T}} \cong K_{2,2}$ whose
partition-two faces `b` and `d` are dual-adjacent via `{1, 6}`, yielding a torus re-embedding with
a length-8 non-cycle facial walk `(2, 3, 1, 6, 4, 5, 6, 1)` (`¬ EmbeddingScheme.IsStrong`).

## Main declarations

* `Papers.«arxiv-2407.17972».exDualCycleGraph`, `Papers.«arxiv-2407.17972».exDualCyclePrismIso`,
  `Papers.«arxiv-2407.17972».exDualCycleRotMap`,
  `Papers.«arxiv-2407.17972».exDualCycleFaceEquiv`,
  `Papers.«arxiv-2407.17972».exDualCycleTwistedEdges`,
  `Papers.«arxiv-2407.17972».exDualCycleDualSubgraphIso`,
  `Papers.«arxiv-2407.17972».exDualCycleDualSubgraph_not_isStrongK2m`,
  `Papers.«arxiv-2407.17972».exDualCycleReembed_isOnTorus`,
  `Papers.«arxiv-2407.17972».exDualCycle_facialWalk_nonCycle`,
  `Papers.«arxiv-2407.17972».exDualCycleReembed_not_isStrong`,
  `Papers.«arxiv-2407.17972».exDualCycle_dualWalk_shared_visitedEdge`.

## Source correspondence

* `main_final.tex`: Example 10 (`L283-291`), Example 16 (`L359-367`),
  `Figures/DualCyclesEx.tex`, `Figures/DualCyclesEx2.tex`.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjExDual (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-- Anticlockwise neighbor list of the 6-vertex triangular prism graph (`0..5` = `1..6`) in
Example `ex:dualcycle` (Figure `subfig:cubic6`). -/
@[expose] def exDualCycleNbr (u : Fin 6) (i : Fin 3) : Fin 6 :=
  match u, i with
  | 0, 0 => 1 | 0, 1 => 5 | 0, 2 => 2 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 4
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 3 | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 5
  | 4, 0 => 5 | 4, 1 => 1 | 4, 2 => 3 | 5, 0 => 4 | 5, 1 => 3 | 5, 2 => 0

private lemma exDualCycleNbr_symm (u v : Fin 6) :
    (∃ i : Fin 3, exDualCycleNbr u i = v) → ∃ j : Fin 3, exDualCycleNbr v j = u := by
  revert u v; decide
private lemma exDualCycleNbr_loopless (u : Fin 6) (i : Fin 3) : exDualCycleNbr u i ≠ u := by
  revert u i; decide
private lemma exDualCycleNbr_inj (u : Fin 6) : Function.Injective (exDualCycleNbr u) := by
  intro i j h; revert u i j h; decide

/-- The 6-vertex 3-connected cubic planar triangular prism graph of Example `ex:dualcycle`. -/
def exDualCycleGraph : SimpleGraph (Fin 6) where
  Adj u v := ∃ i : Fin 3, exDualCycleNbr u i = v
  symm := ⟨fun _ _ h ↦ exDualCycleNbr_symm _ _ h⟩
  loopless := ⟨fun u ⟨i, hi⟩ ↦ exDualCycleNbr_loopless u i hi⟩

@[simp, grind =] theorem exDualCycleGraph_adj_iff {u v : Fin 6} :
    exDualCycleGraph.Adj u v ↔ ∃ i : Fin 3, exDualCycleNbr u i = v := Iff.rfl

instance instDecidableRelExDualCycleGraphAdj : DecidableRel exDualCycleGraph.Adj := fun u v ↦
  decidable_of_iff (exDualCycleNbr u 0 = v ∨ exDualCycleNbr u 1 = v ∨ exDualCycleNbr u 2 = v) <| by
    rw [exDualCycleGraph_adj_iff]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rintro (h | h | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
    · fin_cases i <;> [exact .inl hi; exact .inr (.inl hi); exact .inr (.inr hi)]

/-- Explicit isomorphism `exDualCycleGraph ≃g prismGraph 3`. -/
def exDualCyclePrismIso : exDualCycleGraph ≃g prismGraph 3 where
  toFun
    | 0 => (false, 0) | 1 => (false, 1) | 2 => (false, 2)
    | 5 => (true, 0) | 4 => (true, 1) | 3 => (true, 2)
  invFun
    | (false, 0) => 0 | (false, 1) => 1 | (false, 2) => 2
    | (true, 0) => 5 | (true, 1) => 4 | (true, 2) => 3
  left_inv u := by fin_cases u <;> rfl
  right_inv p := by rcases p with ⟨_ | _, i⟩ <;> fin_cases i <;> rfl
  map_rel_iff' {u v} := by revert u v; decide

theorem exDualCycleGraph_isRegularOfDegree_three : exDualCycleGraph.IsRegularOfDegree 3 :=
  cubic_isRegular exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_inj

theorem exDualCycleGraph_isVertexConnected_three : exDualCycleGraph.IsVertexConnected 3 :=
  exDualCyclePrismIso.isVertexConnected_iff.mp (prismGraph_isVertexConnected_three le_rfl)

theorem exDualCycleGraph_connected : exDualCycleGraph.Connected :=
  exDualCycleGraph_isVertexConnected_three.connected (by decide)

/-- The canonical planar rotation map on `exDualCycleGraph` matching Figure `subfig:cubic6`. -/
def exDualCycleRotMap : RotationMap exDualCycleGraph :=
  cubicRotMap exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_inj

private def exDualCycleFaceStepM (x : Fin 6 × Fin 3) : Fin 6 × Fin 3 :=
  cubicRotModel 6 (cubicSymmModel exDualCycleNbr x)

private def exDualCycleFaceLabel : Fin 6 × Fin 3 → Fin 5
  | (2, 0) | (1, 2) | (4, 2) | (3, 1) => 0 | (0, 1) | (5, 0) | (4, 1) | (1, 0) => 1
  | (0, 0) | (1, 1) | (2, 1) => 2 | (0, 2) | (2, 2) | (3, 2) | (5, 2) => 3
  | (5, 1) | (3, 0) | (4, 0) => 4

private def exDualCycleFaceRep : Fin 5 → Fin 6 × Fin 3
  | 0 => (2, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (0, 2) | 4 => (5, 1)

private lemma exDualCycleFaceLabel_inv (x : Fin 6 × Fin 3) :
    exDualCycleFaceLabel (exDualCycleFaceStepM x) = exDualCycleFaceLabel x := by revert x; decide
private lemma exDualCycleFaceLabel_rep (f : Fin 5) :
    exDualCycleFaceLabel (exDualCycleFaceRep f) = f := by revert f; decide
private lemma exDualCycleFace_reach (x : Fin 6 × Fin 3) :
    ∃ k : Fin 4, (exDualCycleFaceStepM^[k.1])
      (exDualCycleFaceRep (exDualCycleFaceLabel x)) = x := by revert x; decide

/-- Canonical bijection between faces of `exDualCycleRotMap` and `Fin 5` (`0..4` match `a..e`). -/
def exDualCycleFaceEquiv : exDualCycleRotMap.Face ≃ Fin 5 :=
  faceEquivOfModel exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_symm exDualCycleNbr_inj exDualCycleFaceStepM (fun _ ↦ rfl)
    exDualCycleFaceLabel exDualCycleFaceRep exDualCycleFaceLabel_inv exDualCycleFaceLabel_rep
    exDualCycleFace_reach

private lemma exDualCycleFaceEquiv_faceOf_dart (x : Fin 6 × Fin 3) :
    exDualCycleFaceEquiv (exDualCycleRotMap.faceOf (cubicDartEquiv exDualCycleGraph
      exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_inj x)) =
      exDualCycleFaceLabel x :=
  faceEquivOfModel_faceOf exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_symm exDualCycleNbr_inj exDualCycleFaceStepM (fun _ ↦ rfl)
    exDualCycleFaceLabel exDualCycleFaceRep exDualCycleFaceLabel_inv exDualCycleFaceLabel_rep
    exDualCycleFace_reach x

theorem exDualCycleRotMap_isSpherical : exDualCycleRotMap.IsSpherical :=
  isSpherical_of_cubicFaceEquiv exDualCycleGraph_connected exDualCycleNbr
    (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_inj exDualCycleFaceEquiv rfl (by decide)

theorem exDualCycleGraph_isWagnerPlanar : exDualCycleGraph.IsWagnerPlanar :=
  have _ : Nonempty exDualCycleGraph.Dart := ⟨cubicDartEquiv exDualCycleGraph exDualCycleNbr
    (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_inj (0, 0)⟩
  isWagnerPlanar_of_isSpherical exDualCycleGraph_connected exDualCycleRotMap_isSpherical

/-- The 4 twisted edges in Example `ex:dualcycle`: `{1,2}, {1,3}, {4,6}, {5,6}` (0-based
`{0,1}, {0,2}, {3,5}, {4,5}`). -/
@[expose] def exDualCycleTwistedEdges : Set (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(3, 5), s(4, 5)}

theorem exDualCycleTwistedEdges_def :
    exDualCycleTwistedEdges = {s(0, 1), s(0, 2), s(3, 5), s(4, 5)} := by rfl

private lemma exDualCycleTwistedEdges_mem_iff (e : Sym2 (Fin 6)) :
    e ∈ exDualCycleTwistedEdges ↔
      e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(3, 5) ∨ e = s(4, 5) := by
  simp [exDualCycleTwistedEdges_def]

private instance instDecidableMemExDualCycleTwistedEdges :
    DecidablePred (· ∈ exDualCycleTwistedEdges) :=
  fun e ↦ decidable_of_iff (e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(3, 5) ∨ e = s(4, 5))
    (exDualCycleTwistedEdges_mem_iff e).symm

theorem exDualCycleTwistedEdges_subset : exDualCycleTwistedEdges ⊆ exDualCycleGraph.edgeSet := by
  intro e he; rcases (exDualCycleTwistedEdges_mem_iff e).mp he with rfl | rfl | rfl | rfl <;>
    exact exDualCycleGraph_adj_iff.mpr (by decide)

private def exDualCycleK22Vert : Fin 2 ⊕ Fin 2 → Fin 5
  | .inl 0 => 1 | .inl 1 => 3 | .inr 0 => 2 | .inr 1 => 4

private def exDualCycleK22Inv : Fin 5 → Fin 2 ⊕ Fin 2
  | 1 => .inl 0 | 3 => .inl 1 | 2 => .inr 0 | _ => .inr 1

/-- The twisted subgraph $H_{\mathcal{T}}$ in Example `ex:dualcycle` is isomorphic to $K_{2,2}$
with partition sets `{b, d}` and `{c, e}`. -/
noncomputable def exDualCycleDualSubgraphIso :
    (twistedSubgraph exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three
      exDualCycleTwistedEdges).coe ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
  cubicK22Iso exDualCycleNbr_symm exDualCycleNbr_inj exDualCycleRotMap_isSpherical
    exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges exDualCycleFaceEquiv
    exDualCycleFaceLabel exDualCycleFaceEquiv_faceOf_dart exDualCycleK22Vert exDualCycleK22Inv
    (fun f ↦ by
      have hiff := cubic_mem_twistedSubgraph_verts_iff exDualCycleNbr_inj
        exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three
        exDualCycleTwistedEdges exDualCycleFaceEquiv exDualCycleFaceLabel
        exDualCycleFaceEquiv_faceOf_dart f
      simp only [exDualCycleTwistedEdges_mem_iff] at hiff
      rw [hiff]
      generalize exDualCycleFaceEquiv f = i; revert i; decide)
    (by decide) (by decide) (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)

/-- In Example `ex:dualcycle`, faces `b` (`1`) and `d` (`3`) are dual-adjacent via edge `{1, 6}`,
so `H_T` fails `Subgraph.IsStrongK2m _ 2`. -/
theorem exDualCycleDualSubgraph_not_isStrongK2m :
    ¬ Subgraph.IsStrongK2m (twistedSubgraph exDualCycleRotMap_isSpherical
      exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges) 2 := by
  intro h
  have hn := ((Subgraph.isStrongK2m_iff_forall_iso.mp h).2 exDualCycleDualSubgraphIso).1
  apply hn
  dsimp only [exDualCycleDualSubgraphIso]
  erw [cubicK22Iso_symm_coe, cubicK22Iso_symm_coe]
  erw [cubic_dualGraph_adj_iff exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_symm exDualCycleNbr_inj exDualCycleFaceEquiv exDualCycleFaceLabel
    exDualCycleFaceEquiv_faceOf_dart,
    exDualCycleFaceEquiv.apply_symm_apply, exDualCycleFaceEquiv.apply_symm_apply]
  decide

theorem exDualCycleReembed_isOnTorus :
    (EmbeddingScheme.reembed exDualCycleRotMap exDualCycleTwistedEdges).IsOnTorus :=
  cubicK22_isOnTorus exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    exDualCycleFaceEquiv exDualCycleDualSubgraphIso

/-- Explicit length-8 non-cycle facial walk `(2, 3, 1, 6, 4, 5, 6, 1)` (0-based
`[1, 2, 0, 5, 3, 4, 5, 0]`) traversing edge `{1, 6}` (`s(0, 5)`) twice in Example
`ex:dualcycle`. -/
theorem exDualCycle_facialWalk_nonCycle :
    let E := EmbeddingScheme.reembed exDualCycleRotMap exDualCycleTwistedEdges
    let p₀ : exDualCycleGraph.Dart × Bool :=
      (⟨(1, 2), exDualCycleGraph_adj_iff.mpr ⟨1, rfl⟩⟩, true)
    E.faceWalkLen p₀ = 8 ∧
    ((List.finRange 8).map fun i ↦ E.faceWalkVert p₀ i.1) = [1, 2, 0, 5, 3, 4, 5, 0] ∧
    E.faceWalkEdge p₀ 2 = s(0, 5) ∧ E.faceWalkEdge p₀ 6 = s(0, 5) ∧
    ¬ E.IsEdgeSimpleFace p₀ ∧ ¬ E.IsFacialCycle p₀ := by
  dsimp only
  let E := EmbeddingScheme.reembed exDualCycleRotMap exDualCycleTwistedEdges
  let eD := cubicDartEquiv exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_inj
  let eB : (Fin 6 × Fin 3) × Bool ≃ exDualCycleGraph.Dart × Bool :=
    eD.prodCongr (Equiv.refl Bool)
  let stepM := cubicReembedStepM exDualCycleGraph exDualCycleNbr
    (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj
    exDualCycleTwistedEdges
  have hstep : E.faceStep = eB.permCongr stepM :=
    reembed_faceStep_conjugate exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
      exDualCycleNbr_symm exDualCycleNbr_inj exDualCycleTwistedEdges
  have hmin : Function.minimalPeriod stepM ((1, 1), true) = 8 :=
    minimalPeriod_eq_of_spec stepM ((1, 1), true) (by decide) (by decide) (by decide)
  have hlen : E.faceWalkLen (eD (1, 1), true) = 8 := by
    change Function.minimalPeriod E.faceStep (eB ((1, 1), true)) = 8
    rw [hstep, permCongr_minimalPeriod, hmin]
  have hiter : ∀ k : ℕ, (E.faceStep ^ k) (eD (1, 1), true) = eB ((stepM^[k]) ((1, 1), true)) :=
    fun k ↦ by rw [Perm.coe_pow, hstep]; exact permCongr_iterate eB stepM k ((1, 1), true)
  have hvert : ((List.finRange 8).map fun i ↦ E.faceWalkVert (eD (1, 1), true) i.1) =
      [1, 2, 0, 5, 3, 4, 5, 0] := by
    have hv : ∀ k : ℕ, E.faceWalkVert (eD (1, 1), true) k =
        ((stepM^[k]) ((1, 1), true)).1.1 := fun k ↦ by
      change ((E.faceStep ^ k) (eD (1, 1), true)).1.fst = _
      rw [hiter]; rfl
    simp only [hv]; decide
  have he2 : E.faceWalkEdge (eD (1, 1), true) 2 = s(0, 5) := by
    change ((E.faceStep ^ 2) (eD (1, 1), true)).1.edge = s(0, 5)
    rw [hiter]; decide
  have he6 : E.faceWalkEdge (eD (1, 1), true) 6 = s(0, 5) := by
    change ((E.faceStep ^ 6) (eD (1, 1), true)).1.edge = s(0, 5)
    rw [hiter]; decide
  have hnes : ¬ E.IsEdgeSimpleFace (eD (1, 1), true) := fun hes ↦ by
    have h26 := hes (a₁ := ⟨2, by omega⟩) (a₂ := ⟨6, by omega⟩) (he2.trans he6.symm)
    have hval := congrArg Fin.val h26
    simp at hval
  exact ⟨hlen, hvert, he2, he6, hnes, fun hc ↦ hnes hc.isEdgeSimpleFace⟩

theorem exDualCycleReembed_not_isStrong :
    ¬ (EmbeddingScheme.reembed exDualCycleRotMap exDualCycleTwistedEdges).IsStrong :=
  fun h ↦ exDualCycle_facialWalk_nonCycle.2.2.2.2.2 (h _)

/-- Along the dual facial cycle `(c, d, e, b)` of `dualSubgraphReembed` in Example
`ex:dualcycle`, the visited-edge sets at `d` and `b` both contain the dual edge `s(b, d)`
corresponding to `{1, 6}`, matching lines 301 and 369 of `arXiv:2407.17972`. -/
theorem exDualCycle_dualWalk_shared_visitedEdge :
    let E_H := dualSubgraphReembed exDualCycleRotMap_isSpherical
      exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    let q₀ : (twistedSubgraph exDualCycleRotMap_isSpherical
        exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges).coe.Dart × Bool :=
      (twistedSubDart exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three
        (d := ⟨(1, 0), exDualCycleGraph_adj_iff.mpr ⟨0, rfl⟩⟩)
        (by rw [exDualCycleTwistedEdges_def]; exact Or.inl Sym2.eq_swap), true)
    let e_bd : Sym2 exDualCycleRotMap.Face :=
      s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3)
    (E_H.faceStep^[4]) q₀ = q₀ ∧
    e_bd ∈ dualCornerVisitedEdges _ _ _ (E_H.faceStep q₀) ∧
    e_bd ∈ dualCornerVisitedEdges _ _ _ ((E_H.faceStep^[3]) q₀) := by
  dsimp only
  let E_H := dualSubgraphReembed exDualCycleRotMap_isSpherical
    exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
  let eD := cubicDartEquiv exDualCycleGraph exDualCycleNbr (fun _ _ ↦ exDualCycleGraph_adj_iff)
    exDualCycleNbr_inj
  let Φ := twistedStateEquiv exDualCycleRotMap_isSpherical
    exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
  have hx0 : (eD (0, 0)).edge ∈ exDualCycleTwistedEdges := by
    rw [cubicDartEquiv_edge, exDualCycleTwistedEdges_mem_iff]; decide
  have hx1 : (eD (2, 1)).edge ∈ exDualCycleTwistedEdges := by
    rw [cubicDartEquiv_edge, exDualCycleTwistedEdges_mem_iff]; decide
  have hx2 : (eD (5, 1)).edge ∈ exDualCycleTwistedEdges := by
    rw [cubicDartEquiv_edge, exDualCycleTwistedEdges_mem_iff]; decide
  have hx3 : (eD (4, 0)).edge ∈ exDualCycleTwistedEdges := by
    rw [cubicDartEquiv_edge, exDualCycleTwistedEdges_mem_iff]; decide
  obtain ⟨hk0, _, hs0⟩ := cubic_firstReturn_step_eq exDualCycleNbr_symm exDualCycleNbr_inj
    exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    (0, 0) true hx0 (k := 2) (by decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
  obtain ⟨hk1, _, hs1⟩ := cubic_firstReturn_step_eq exDualCycleNbr_symm exDualCycleNbr_inj
    exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    (2, 1) false hx1 (k := 2) (by decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
  obtain ⟨hk2, _, hs2⟩ := cubic_firstReturn_step_eq exDualCycleNbr_symm exDualCycleNbr_inj
    exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    (5, 1) true hx2 (k := 2) (by decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
  obtain ⟨hk3, _, hs3⟩ := cubic_firstReturn_step_eq exDualCycleNbr_symm exDualCycleNbr_inj
    exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
    (4, 0) false hx3 (k := 2) (by decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
    (by simp only [exDualCycleTwistedEdges_mem_iff]; decide)
  have hstep_0 : E_H.faceStep (Φ ⟨(eD (0, 0), true), hx0⟩) = Φ ⟨(eD (2, 1), false), hx1⟩ := by
    refine hs0.trans (congrArg Φ (Subtype.ext ?_))
    ext : 1
    · exact congrArg eD (by decide)
    · change ((cubicReembedStepM exDualCycleGraph exDualCycleNbr
        (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj
        exDualCycleTwistedEdges)^[2] ((0, 0), true)).2 = false; decide
  have hstep_1 : E_H.faceStep (Φ ⟨(eD (2, 1), false), hx1⟩) = Φ ⟨(eD (5, 1), true), hx2⟩ := by
    refine hs1.trans (congrArg Φ (Subtype.ext ?_))
    ext : 1
    · exact congrArg eD (by decide)
    · change ((cubicReembedStepM exDualCycleGraph exDualCycleNbr
        (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj
        exDualCycleTwistedEdges)^[2] ((2, 1), false)).2 = true; decide
  have hstep_2 : E_H.faceStep (Φ ⟨(eD (5, 1), true), hx2⟩) = Φ ⟨(eD (4, 0), false), hx3⟩ := by
    refine hs2.trans (congrArg Φ (Subtype.ext ?_))
    ext : 1
    · exact congrArg eD (by decide)
    · change ((cubicReembedStepM exDualCycleGraph exDualCycleNbr
        (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj
        exDualCycleTwistedEdges)^[2] ((5, 1), true)).2 = false; decide
  have hstep_3 : E_H.faceStep (Φ ⟨(eD (4, 0), false), hx3⟩) = Φ ⟨(eD (0, 0), true), hx0⟩ := by
    refine hs3.trans (congrArg Φ (Subtype.ext ?_))
    ext : 1
    · exact congrArg eD (by decide)
    · change ((cubicReembedStepM exDualCycleGraph exDualCycleNbr
        (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj
        exDualCycleTwistedEdges)^[2] ((4, 0), false)).2 = true; decide
  have hq0_eq : Φ ⟨(eD (0, 0), true), hx0⟩ =
      (twistedSubDart exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three
        (d := eD (1, 0)) (by rw [cubicDartEquiv_edge, exDualCycleTwistedEdges_mem_iff]; decide),
        true) := by
    rw [twistedStateEquiv_apply_true]; refine Prod.ext (subDartIncl_injective ?_) rfl
    rw [subDartIncl_twistedSubDart, subDartIncl_twistedSubDart,
      ← cubicDartEquiv_symmModel exDualCycleGraph exDualCycleNbr
        (fun _ _ ↦ exDualCycleGraph_adj_iff) exDualCycleNbr_symm exDualCycleNbr_inj]
    rfl
  have hq0_eq' : Φ ⟨(eD (0, 0), true), hx0⟩ =
      (twistedSubDart exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three
        (d := ⟨(1, 0), exDualCycleGraph_adj_iff.mpr ⟨0, rfl⟩⟩)
        (by rw [exDualCycleTwistedEdges_def]; exact Or.inl Sym2.eq_swap), true) := hq0_eq
  have h1_mem : s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3) ∈
      dualCornerVisitedEdges _ _ _ (E_H.faceStep (Φ ⟨(eD (0, 0), true), hx0⟩)) := by
    rw [hstep_0]
    have hm := cubic_mem_dualCornerVisitedEdges_iff exDualCycleNbr_symm exDualCycleNbr_inj
      exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
      exDualCycleFaceEquiv exDualCycleFaceLabel exDualCycleFaceEquiv_faceOf_dart
      (2, 1) false hx1 hk1 s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3)
    change s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3) ∈
      dualCornerVisitedEdges _ _ _ (Φ ⟨(eD (2, 1), false), hx1⟩) ↔ _ at hm
    rw [hm]
    refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    change Sym2.map exDualCycleFaceEquiv.symm _ = Sym2.map exDualCycleFaceEquiv.symm s(1, 3)
    exact congrArg (Sym2.map exDualCycleFaceEquiv.symm) (by decide)
  have h3_mem : s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3) ∈
      dualCornerVisitedEdges _ _ _ ((E_H.faceStep^[3]) (Φ ⟨(eD (0, 0), true), hx0⟩)) := by
    change _ ∈ dualCornerVisitedEdges _ _ _ (E_H.faceStep (E_H.faceStep (E_H.faceStep _)))
    rw [hstep_0, hstep_1, hstep_2]
    have hm := cubic_mem_dualCornerVisitedEdges_iff exDualCycleNbr_symm exDualCycleNbr_inj
      exDualCycleRotMap_isSpherical exDualCycleGraph_isVertexConnected_three exDualCycleTwistedEdges
      exDualCycleFaceEquiv exDualCycleFaceLabel exDualCycleFaceEquiv_faceOf_dart
      (4, 0) false hx3 hk3 s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3)
    change s(exDualCycleFaceEquiv.symm 1, exDualCycleFaceEquiv.symm 3) ∈
      dualCornerVisitedEdges _ _ _ (Φ ⟨(eD (4, 0), false), hx3⟩) ↔ _ at hm
    rw [hm]
    refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    change Sym2.map exDualCycleFaceEquiv.symm _ = Sym2.map exDualCycleFaceEquiv.symm s(1, 3)
    exact congrArg (Sym2.map exDualCycleFaceEquiv.symm) (by decide)
  rw [← hq0_eq']; refine ⟨?_, h1_mem, h3_mem⟩
  change E_H.faceStep (E_H.faceStep (E_H.faceStep (E_H.faceStep _))) = _
  rw [hstep_0, hstep_1, hstep_2, hstep_3]

end Papers.arxiv_2407_17972
