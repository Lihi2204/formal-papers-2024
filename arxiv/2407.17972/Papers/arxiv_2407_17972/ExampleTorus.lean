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

import Mathlib.Tactic.FinCases

/-!
# Worked Torus Re-Embedding Example (Example 5) and Remark 15 Counterexample

Formalizes the 10-vertex torus example (Example 5, Section 2.2) and the same-sector-face strong
re-embedding example (Example 16, Section 3.1) from Weiß–Niemeyer (`arXiv:2407.17972`) under
standard Lean axioms:

1. **Example 5**: the 10-vertex 3-connected cubic planar graph `exTorusGraph` with
   planar rotation map `exTorusRotMap`, twisted edges `exTorusTwistedEdges`, dual twisted subgraph
   isomorphic to $K_{2,2}$ (`Subgraph.IsStrongK2m _ 2` and `Subgraph.IsStrongTorus`), strong torus
   re-embedding, and switching set `exTorusSwitchSet` eliminating all twisted edges.
2. **Example 16 (`exTorus_dualWalk_sameFace_disjoint_and_strong`)**: both dual facial walks
   of $\beta_{\mathcal{T}^\ast}(H_{\mathcal{T}})$ in `exTorusGraph` have nonempty visited-edge
   sets sharing sector faces of $H_{\mathcal{T}}$, yet all visited edges are pairwise disjoint and
   the re-embedding is strong—showing the converse of Remark 15 fails in general.

## Main declarations

* `Papers.«arxiv-2407.17972».exTorusGraph`, `Papers.«arxiv-2407.17972».exTorusRotMap`,
  `Papers.«arxiv-2407.17972».exTorusFaceEquiv`, `Papers.«arxiv-2407.17972».exTorusTwistedEdges`,
  `Papers.«arxiv-2407.17972».exTorusDualSubgraphIso`,
  `Papers.«arxiv-2407.17972».exTorusDualSubgraph_isStrongK2m`,
  `Papers.«arxiv-2407.17972».exTorusReembed_isOnTorus`,
  `Papers.«arxiv-2407.17972».exTorusReembed_isStrong`,
  `Papers.«arxiv-2407.17972».exTorusSwitchSet`,
  `Papers.«arxiv-2407.17972».exTorusReembed_switchSet_sig`,
  `Papers.«arxiv-2407.17972».exTorusReembed_equiv_untwisted`.
* `Papers.«arxiv-2407.17972».exTorus_dualWalk_sameFace_disjoint_and_strong`.

## Source correspondence

* `main_final.tex`: Example 5 (`L151-157`), Remark 15 (`L352-356`), Example 16 (`L359-367`),
  `Figures/Example_Re-embedding.tex`, `Figures/DualCyclesEx2.tex`.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjExTorus (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-! ### 1. Example 5 (`Figures/Example_Re-embedding.tex`) -/

/-- Anticlockwise neighbor list of the 10-vertex graph from Figure `subfig:G` (`0..9` represent
labels `1..10`). -/
@[expose] def exTorusNbr (u : Fin 10) (i : Fin 3) : Fin 10 :=
  match u, i with
  | 0, 0 => 5 | 0, 1 => 3 | 0, 2 => 6 | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 7
  | 2, 0 => 5 | 2, 1 => 1 | 2, 2 => 3 | 3, 0 => 2 | 3, 1 => 7 | 3, 2 => 0
  | 4, 0 => 1 | 4, 1 => 9 | 4, 2 => 8 | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 9
  | 6, 0 => 0 | 6, 1 => 7 | 6, 2 => 8 | 7, 0 => 3 | 7, 1 => 1 | 7, 2 => 6
  | 8, 0 => 6 | 8, 1 => 4 | 8, 2 => 9 | 9, 0 => 4 | 9, 1 => 5 | 9, 2 => 8

private lemma exTorusNbr_symm (u v : Fin 10) :
    (∃ i : Fin 3, exTorusNbr u i = v) → ∃ j : Fin 3, exTorusNbr v j = u := by revert u v; decide
private lemma exTorusNbr_loopless (u : Fin 10) (i : Fin 3) : exTorusNbr u i ≠ u := by
  revert u i; decide
private lemma exTorusNbr_inj (u : Fin 10) : Function.Injective (exTorusNbr u) := by
  intro i j h; revert u i j h; decide

/-- The 10-vertex 3-connected cubic planar graph of Example `ex:torus` (`0..9` = `1..10`). -/
def exTorusGraph : SimpleGraph (Fin 10) where
  Adj u v := ∃ i : Fin 3, exTorusNbr u i = v
  symm := ⟨fun _ _ h ↦ exTorusNbr_symm _ _ h⟩
  loopless := ⟨fun u ⟨i, hi⟩ ↦ exTorusNbr_loopless u i hi⟩

@[simp, grind =] theorem exTorusGraph_adj_iff {u v : Fin 10} :
    exTorusGraph.Adj u v ↔ ∃ i : Fin 3, exTorusNbr u i = v := Iff.rfl

instance instDecidableRelExTorusGraphAdj : DecidableRel exTorusGraph.Adj := fun u v ↦
  decidable_of_iff (exTorusNbr u 0 = v ∨ exTorusNbr u 1 = v ∨ exTorusNbr u 2 = v) <| by
    rw [exTorusGraph_adj_iff]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rintro (h | h | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
    · fin_cases i <;> [exact .inl hi; exact .inr (.inl hi); exact .inr (.inr hi)]

theorem exTorusGraph_isRegularOfDegree_three : exTorusGraph.IsRegularOfDegree 3 :=
  cubic_isRegular exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj

private def exTorusReach3 (a b u v : Fin 10) : Bool :=
  decide (v = u) || anyFin3 fun i ↦ let x := exTorusNbr u i; decide (x ≠ a ∧ x ≠ b) &&
    (decide (v = x) || anyFin3 fun j ↦ let y := exTorusNbr x j; decide (y ≠ a ∧ y ≠ b) &&
      (decide (v = y) || anyFin3 fun k ↦ decide (exTorusNbr y k = v)))

private lemma exTorusReach3_exists_root : ∀ a b : Fin 10, ∃ u₀ : Fin 10, u₀ ≠ a ∧ u₀ ≠ b ∧
    ∀ v : Fin 10, v ≠ a → v ≠ b → exTorusReach3 a b u₀ v = true := by decide

private lemma exTorus_reachable_of_reach3 {a b u v : Fin 10}
    (hu : u ≠ a ∧ u ≠ b) (hv : v ≠ a ∧ v ≠ b) (h : exTorusReach3 a b u v = true) :
    (exTorusGraph.induce ({a, b} : Set (Fin 10))ᶜ).Reachable ⟨u, by simp [hu]⟩
      ⟨v, by simp [hv]⟩ := by
  have hadj : ∀ {x y : Fin 10} (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b),
      (∃ i : Fin 3, exTorusNbr x i = y) →
      (exTorusGraph.induce ({a, b} : Set (Fin 10))ᶜ).Adj ⟨x, by simp [hx]⟩ ⟨y, by simp [hy]⟩ :=
    fun _ _ hxy ↦ hxy
  simp only [exTorusReach3, Bool.or_eq_true, decide_eq_true_eq, anyFin3_eq_true,
    Bool.and_eq_true] at h
  rcases h with rfl | ⟨i, hxi, rfl | ⟨j, hyi, rfl | ⟨k, hzk⟩⟩⟩
  · exact Reachable.refl _
  · exact (hadj hu hxi ⟨i, rfl⟩).reachable
  · exact (hadj hu hxi ⟨i, rfl⟩).reachable.trans (hadj hxi hyi ⟨j, rfl⟩).reachable
  · exact ((hadj hu hxi ⟨i, rfl⟩).reachable.trans (hadj hxi hyi ⟨j, rfl⟩).reachable).trans
      (hadj hyi hv ⟨k, hzk⟩).reachable

/-- `exTorusGraph` is 3-vertex-connected. -/
theorem exTorusGraph_isVertexConnected_three : exTorusGraph.IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun s hs ↦ ?_⟩
  have hfin : s.Finite := Set.toFinite s; let fs : Finset (Fin 10) := hfin.toFinset
  have hcard : fs.card < 3 := by
    have he := hfin.encard_eq_coe_toFinset_card; rw [he] at hs; exact_mod_cast hs
  have hs_eq : s = (fs : Set (Fin 10)) := hfin.coe_toFinset.symm
  have hpair_conn : ∀ a b : Fin 10,
      (exTorusGraph.induce ({a, b} : Set (Fin 10))ᶜ).Preconnected := fun a b ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    have hu' : u ≠ a ∧ u ≠ b := by simpa [Set.mem_compl_iff] using hu
    have hv' : v ≠ a ∧ v ≠ b := by simpa [Set.mem_compl_iff] using hv
    obtain ⟨u₀, hu₀a, hu₀b, hr⟩ := exTorusReach3_exists_root a b
    exact (exTorus_reachable_of_reach3 ⟨hu₀a, hu₀b⟩ hu' (hr u hu'.1 hu'.2)).symm.trans
      (exTorus_reachable_of_reach3 ⟨hu₀a, hu₀b⟩ hv' (hr v hv'.1 hv'.2))
  rcases show fs.card = 0 ∨ fs.card = 1 ∨ fs.card = 2 by omega with h0 | h1 | h2
  · have hemp : s = ∅ := by rw [hs_eq, Finset.card_eq_zero.mp h0, Finset.coe_empty]
    subst hemp; intro ⟨u, _⟩ ⟨v, _⟩
    let lift : (exTorusGraph.induce ({(0 : Fin 10), (0 : Fin 10)} : Set (Fin 10))ᶜ) →g
        (exTorusGraph.induce (∅ : Set (Fin 10))ᶜ) :=
      { toFun := fun x ↦ ⟨x.1, by simp⟩, map_rel' := id }
    have hto3 : ∀ x : Fin 10, (exTorusGraph.induce (∅ : Set (Fin 10))ᶜ).Reachable
        ⟨x, by simp⟩ ⟨(3 : Fin 10), by simp⟩ := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Adj.reachable (exTorusGraph_adj_iff.mpr ⟨1, rfl⟩)
      · exact (hpair_conn 0 0 ⟨x, by simp [hx]⟩ ⟨3, by decide⟩).map lift
    exact (hto3 u).trans (hto3 v).symm
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [show s = ({a, a} : Set (Fin 10)) by ext x; simp [hs_eq, ha]]; exact hpair_conn a a
  · obtain ⟨a, b, _, hfs⟩ := Finset.card_eq_two.mp h2
    rw [show s = ({a, b} : Set (Fin 10)) by ext x; simp [hs_eq, hfs]]; exact hpair_conn a b

theorem exTorusGraph_connected : exTorusGraph.Connected :=
  exTorusGraph_isVertexConnected_three.connected (by decide)

/-- The canonical planar rotation map on `exTorusGraph` matching Figure `subfig:G`. -/
def exTorusRotMap : RotationMap exTorusGraph :=
  cubicRotMap exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj

private def exTorusFaceStepM (x : Fin 10 × Fin 3) : Fin 10 × Fin 3 :=
  cubicRotModel 10 (cubicSymmModel exTorusNbr x)

private def exTorusFaceLabel : Fin 10 × Fin 3 → Fin 7
  | (4, 2) | (8, 2) | (9, 0) => 0 | (1, 2) | (7, 2) | (6, 2) | (8, 1) | (4, 0) => 1
  | (1, 0) | (2, 2) | (3, 1) | (7, 1) => 2 | (2, 0) | (5, 1) | (0, 1) | (3, 0) => 3
  | (3, 2) | (0, 2) | (6, 1) | (7, 0) => 4 | (9, 1) | (5, 0) | (2, 1) | (1, 1) | (4, 1) => 5
  | (5, 2) | (9, 2) | (8, 0) | (6, 0) | (0, 0) => 6

private def exTorusFaceRep : Fin 7 → Fin 10 × Fin 3
  | 0 => (4, 2) | 1 => (1, 2) | 2 => (1, 0) | 3 => (2, 0)
  | 4 => (3, 2) | 5 => (9, 1) | 6 => (5, 2)

private lemma exTorusFaceLabel_inv (x : Fin 10 × Fin 3) :
    exTorusFaceLabel (exTorusFaceStepM x) = exTorusFaceLabel x := by revert x; decide
private lemma exTorusFaceLabel_rep (f : Fin 7) :
    exTorusFaceLabel (exTorusFaceRep f) = f := by revert f; decide
private lemma exTorusFace_reach (x : Fin 10 × Fin 3) :
    ∃ k : Fin 5, (exTorusFaceStepM^[k.1]) (exTorusFaceRep (exTorusFaceLabel x)) = x := by
  revert x; decide

/-- Canonical bijection between faces of `exTorusRotMap` and `Fin 7` (`0..6` match `a..g`). -/
def exTorusFaceEquiv : exTorusRotMap.Face ≃ Fin 7 :=
  faceEquivOfModel exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_symm
    exTorusNbr_inj exTorusFaceStepM (fun _ ↦ rfl) exTorusFaceLabel exTorusFaceRep
    exTorusFaceLabel_inv exTorusFaceLabel_rep exTorusFace_reach

private lemma exTorusFaceEquiv_faceOf_dart (x : Fin 10 × Fin 3) :
    exTorusFaceEquiv (exTorusRotMap.faceOf (cubicDartEquiv exTorusGraph exTorusNbr
      (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj x)) = exTorusFaceLabel x :=
  faceEquivOfModel_faceOf exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
    exTorusNbr_symm exTorusNbr_inj exTorusFaceStepM (fun _ ↦ rfl) exTorusFaceLabel
    exTorusFaceRep exTorusFaceLabel_inv exTorusFaceLabel_rep exTorusFace_reach x

theorem exTorusRotMap_isSpherical : exTorusRotMap.IsSpherical :=
  isSpherical_of_cubicFaceEquiv exTorusGraph_connected exTorusNbr
    (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj exTorusFaceEquiv rfl (by decide)

theorem exTorusGraph_isWagnerPlanar : exTorusGraph.IsWagnerPlanar :=
  have _ : Nonempty exTorusGraph.Dart :=
    ⟨cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj (0, 0)⟩
  isWagnerPlanar_of_isSpherical exTorusGraph_connected exTorusRotMap_isSpherical

/-- The 4 twisted edges in Example `ex:torus`: `{1,6}, {2,8}, {3,4}, {7,9}` (0-based `{0,5},
{1,7}, {2,3}, {6,8}`). -/
@[expose] def exTorusTwistedEdges : Set (Sym2 (Fin 10)) :=
  {s(0, 5), s(1, 7), s(2, 3), s(6, 8)}

theorem exTorusTwistedEdges_def :
    exTorusTwistedEdges = {s(0, 5), s(1, 7), s(2, 3), s(6, 8)} := by rfl

private lemma exTorusTwistedEdges_mem_iff (e : Sym2 (Fin 10)) :
    e ∈ exTorusTwistedEdges ↔ e = s(0, 5) ∨ e = s(1, 7) ∨ e = s(2, 3) ∨ e = s(6, 8) := by
  simp [exTorusTwistedEdges_def]

private instance instDecidableMemExTorusTwistedEdges : DecidablePred (· ∈ exTorusTwistedEdges) :=
  fun e ↦ decidable_of_iff (e = s(0, 5) ∨ e = s(1, 7) ∨ e = s(2, 3) ∨ e = s(6, 8))
    (exTorusTwistedEdges_mem_iff e).symm

theorem exTorusTwistedEdges_subset : exTorusTwistedEdges ⊆ exTorusGraph.edgeSet := by
  intro e he; rcases (exTorusTwistedEdges_mem_iff e).mp he with rfl | rfl | rfl | rfl <;>
    exact exTorusGraph_adj_iff.mpr (by decide)

private def exTorusK22Vert : Fin 2 ⊕ Fin 2 → Fin 7
  | .inl 0 => 1 | .inl 1 => 3 | .inr 0 => 2 | .inr 1 => 6

private def exTorusK22Inv : Fin 7 → Fin 2 ⊕ Fin 2
  | 1 => .inl 0 | 3 => .inl 1 | 2 => .inr 0 | _ => .inr 1

/-- The twisted subgraph $H_{\mathcal{T}}$ in Example `ex:torus` is isomorphic to $K_{2,2}$
(`completeBipartiteGraph (Fin 2) (Fin 2)`), with partition sets `{b, d}` and `{c, g}`. -/
noncomputable def exTorusDualSubgraphIso :
    (twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges).coe ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
  cubicK22Iso exTorusNbr_symm exTorusNbr_inj exTorusRotMap_isSpherical
    exTorusGraph_isVertexConnected_three exTorusTwistedEdges exTorusFaceEquiv exTorusFaceLabel
    exTorusFaceEquiv_faceOf_dart exTorusK22Vert exTorusK22Inv
    (fun f ↦ by
      have hiff := cubic_mem_twistedSubgraph_verts_iff exTorusNbr_inj
        exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three exTorusTwistedEdges
        exTorusFaceEquiv exTorusFaceLabel exTorusFaceEquiv_faceOf_dart f
      simp only [exTorusTwistedEdges_mem_iff] at hiff
      rw [hiff]
      generalize exTorusFaceEquiv f = i; revert i; decide)
    (by decide) (by decide) (by simp only [exTorusTwistedEdges_mem_iff]; decide)

/-- In Example `ex:torus`, `H_T` satisfies `Subgraph.IsStrongK2m _ 2`. -/
theorem exTorusDualSubgraph_isStrongK2m :
    Subgraph.IsStrongK2m (twistedSubgraph exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three exTorusTwistedEdges) 2 := by
  refine ⟨exTorusDualSubgraphIso, ?_, fun _ a b hab ↦ ?_⟩
  · dsimp only [exTorusDualSubgraphIso]
    erw [cubicK22Iso_symm_coe, cubicK22Iso_symm_coe,
      cubic_dualGraph_adj_iff exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
        exTorusNbr_symm exTorusNbr_inj exTorusFaceEquiv exTorusFaceLabel
        exTorusFaceEquiv_faceOf_dart,
      exTorusFaceEquiv.apply_symm_apply, exTorusFaceEquiv.apply_symm_apply]
    decide
  · dsimp only [exTorusDualSubgraphIso]
    erw [cubicK22Iso_symm_coe, cubicK22Iso_symm_coe,
      cubic_dualGraph_adj_iff exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
        exTorusNbr_symm exTorusNbr_inj exTorusFaceEquiv exTorusFaceLabel
        exTorusFaceEquiv_faceOf_dart,
      exTorusFaceEquiv.apply_symm_apply, exTorusFaceEquiv.apply_symm_apply]
    revert a b hab; decide

theorem exTorusDualSubgraph_isStrongTorus :
    Subgraph.IsStrongTorus (twistedSubgraph exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three exTorusTwistedEdges) :=
  Or.inr ⟨1, le_rfl, exTorusDualSubgraph_isStrongK2m⟩

theorem exTorusReembed_isOnTorus :
    (EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges).IsOnTorus :=
  cubicK22_isOnTorus exTorusGraph_isVertexConnected_three exTorusTwistedEdges exTorusFaceEquiv
    exTorusDualSubgraphIso

private def exTorusReembedReps : Fin 10 → (Fin 10 × Fin 3) × Bool
  | 0 => ((0, 0), true) | 1 => ((0, 0), false) | 2 => ((0, 1), true) | 3 => ((0, 1), false)
  | 4 => ((0, 2), true) | 5 => ((0, 2), false) | 6 => ((1, 0), false) | 7 => ((1, 1), true)
  | 8 => ((4, 1), false) | 9 => ((4, 2), true)

private def exTorusReembedLens : Fin 10 → ℕ
  | 0 => 9 | 1 => 9 | 2 => 9 | 3 => 4 | 4 => 4 | 5 => 9 | 6 => 5 | 7 => 5 | 8 => 3 | 9 => 3

/-- The torus re-embedding in Example `ex:torus` is strong (`EmbeddingScheme.IsStrong`). -/
theorem exTorusReembed_isStrong :
    (EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges).IsStrong :=
  isStrong_of_cubicModel exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_symm
    exTorusNbr_inj exTorusGraph_isRegularOfDegree_three exTorusTwistedEdges exTorusReembedReps
    exTorusReembedLens (by decide) (by decide) (by decide) (by decide)

/-- Explicit switching set `S = {1, 4, 7, 8}` (0-based `{0, 3, 6, 7}`) eliminating all
twisted edges in Example `ex:torus`. -/
def exTorusSwitchSet : Set (Fin 10) := {0, 3, 6, 7}

theorem exTorusSwitchSet_def : exTorusSwitchSet = {0, 3, 6, 7} := by rfl

private lemma exTorusSwitchSet_mem_iff (v : Fin 10) :
    v ∈ exTorusSwitchSet ↔ v = 0 ∨ v = 3 ∨ v = 6 ∨ v = 7 := by simp [exTorusSwitchSet_def]

/-- Switching at `exTorusSwitchSet` makes every edge untwisted (`sig d = true`). -/
theorem exTorusReembed_switchSet_sig (d : exTorusGraph.Dart) :
    ((EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges).switchSet exTorusSwitchSet).sig d =
      true := by
  let E := EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges
  obtain ⟨⟨u, i⟩, rfl⟩ := (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
    exTorusNbr_inj).surjective d
  by_cases hiff : u ∈ exTorusSwitchSet ↔ exTorusNbr u i ∈ exTorusSwitchSet
  · rw [E.switchSet_sig_of_iff hiff, EmbeddingScheme.reembed_sig_eq_true_iff]
    rw [exTorusSwitchSet_mem_iff, exTorusSwitchSet_mem_iff] at hiff
    rw [cubicDartEquiv_edge, exTorusTwistedEdges_mem_iff]
    revert u i hiff; decide
  · rw [E.switchSet_sig_of_not_iff hiff]
    have hnot : (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
        exTorusNbr_inj (u, i)).edge ∈ exTorusTwistedEdges := by
      rw [exTorusSwitchSet_mem_iff, exTorusSwitchSet_mem_iff] at hiff
      rw [cubicDartEquiv_edge, exTorusTwistedEdges_mem_iff]
      revert u i hiff; decide
    rw [(EmbeddingScheme.reembed_sig_eq_false_iff exTorusRotMap exTorusTwistedEdges _).mpr hnot]
    rfl

/-- Explicit untwisted equivalence witness for Example `ex:torus`. -/
theorem exTorusReembed_equiv_untwisted :
    ∃ M' : RotationMap exTorusGraph,
      (EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges).Equiv
        (EmbeddingScheme.ofRotationMap M') := by
  let E' := (EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges).switchSet exTorusSwitchSet
  exact ⟨E'.rotMap, ⟨exTorusSwitchSet,
    EmbeddingScheme.ext rfl (funext exTorusReembed_switchSet_sig)⟩⟩

/-! ### 2. Example 16 (`Figures/DualCyclesEx2.tex`): Converse of Remark 15 Fails -/

private def exTorusHDartPrimal : Fin 8 → Fin 10 × Fin 3
  | 0 => (1, 2) | 1 => (2, 2) | 2 => (5, 1) | 3 => (8, 0)
  | 4 => (7, 1) | 5 => (3, 0) | 6 => (0, 0) | 7 => (6, 2)

private lemma exTorus_dartEdge_mem (x : Fin 10 × Fin 3)
    (hx : s(x.1, exTorusNbr x.1 x.2) ∈ exTorusTwistedEdges) :
    (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
      exTorusNbr_inj x).edge ∈ exTorusTwistedEdges := hx

private noncomputable def exTorusHDart (i : Fin 8) :
    (twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges).coe.Dart :=
  twistedSubDart exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
    (exTorus_dartEdge_mem (exTorusHDartPrimal i)
      (by revert i; simp only [exTorusTwistedEdges_mem_iff]; decide))

private def exTorusHRotModel : Perm (Fin 8) where
  toFun | 0 => 7 | 7 => 0 | 1 => 4 | 4 => 1 | 2 => 5 | 5 => 2 | 3 => 6 | 6 => 3
  invFun | 0 => 7 | 7 => 0 | 1 => 4 | 4 => 1 | 2 => 5 | 5 => 2 | 3 => 6 | 6 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def exTorusHSymmModel : Perm (Fin 8) where
  toFun | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3
  invFun | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def exTorusHRetLen : Fin 8 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3

private lemma exTorusHDart_subDartIncl (i : Fin 8) :
    subDartIncl (exTorusHDart i) = dualDartBij exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three (cubicDartEquiv exTorusGraph exTorusNbr
        (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj (exTorusHDartPrimal i)) :=
  subDartIncl_twistedSubDart _ _ _

private lemma exTorusHDart_symm (i : Fin 8) :
    (exTorusHDart i).symm = exTorusHDart (exTorusHSymmModel i) := by
  apply subDartIncl_injective
  rw [subDartIncl_symm, exTorusHDart_subDartIncl, exTorusHDart_subDartIncl, ← dualDartBij_symm_dart,
    ← cubicDartEquiv_symmModel exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
      exTorusNbr_symm exTorusNbr_inj]
  congr 2; fin_cases i <;> decide

private noncomputable def exTorusHDartEquiv : Fin 8 ≃
    (twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges).coe.Dart := by
  refine Equiv.ofBijective exTorusHDart ⟨fun i j h ↦ ?_, fun e ↦ ?_⟩
  · have h1 := congrArg subDartIncl h
    rw [exTorusHDart_subDartIncl, exTorusHDart_subDartIncl] at h1
    have h2 := (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
      exTorusNbr_inj).injective ((dualDartBij _ _).injective h1)
    clear h h1; revert i j h2; decide
  · let x := (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
      exTorusNbr_inj).symm ((dualDartBij exTorusRotMap_isSpherical
        exTorusGraph_isVertexConnected_three).symm (subDartIncl e))
    have hdT : s(x.1, exTorusNbr x.1 x.2) ∈ exTorusTwistedEdges := by
      have h1 : (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
          exTorusNbr_inj x).edge ∈ exTorusTwistedEdges := by
        rw [Equiv.apply_symm_apply, ← twistedSubgraph_adj_dualDartBij_iff exTorusRotMap_isSpherical
          exTorusGraph_isVertexConnected_three]
        simpa using e.adj
      exact h1
    have hx_mem : ∃ i : Fin 8, exTorusHDartPrimal i = x := by
      rw [exTorusTwistedEdges_mem_iff] at hdT; generalize x = x₀ at hdT; revert x₀ hdT; decide
    obtain ⟨i, hi⟩ := hx_mem
    refine ⟨i, subDartIncl_injective ?_⟩
    rw [exTorusHDart_subDartIncl, hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma exTorusHRot_apply (i : Fin 8) :
    (twistedSubgraphRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges).rot (exTorusHDart i) = exTorusHDart (exTorusHRotModel i) := by
  let _ : Finite exTorusGraph.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite exTorusRotMap.Face := Quotient.finite _
  let H := twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
    exTorusTwistedEdges
  let eD := cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff) exTorusNbr_inj
  have hret : ∀ a : Fin 8, 0 < exTorusHRetLen a ∧
      (exTorusFaceStepM^[exTorusHRetLen a]) (exTorusHDartPrimal a) =
        exTorusHDartPrimal (exTorusHRotModel a) ∧
      ∀ j : Fin (exTorusHRetLen a), 0 < j.1 →
        let x := (exTorusFaceStepM^[j.1]) (exTorusHDartPrimal a)
        s(exTorusNbr x.1 x.2, x.1) ∉ exTorusTwistedEdges := by decide
  have hfp_step : ∀ k x, (exTorusRotMap.facePerm^[k]) (eD x) = eD ((exTorusFaceStepM^[k]) x) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [exTorusRotMap]
      rw [cubicRotMap_facePerm_eq exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
        exTorusNbr_symm exTorusNbr_inj, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
  obtain ⟨hk0, hkeq, hkmin⟩ := hret i
  apply subDartIncl_injective
  have hrot_eq := RotationMap.restrictSubgraph_rot_eq_nextSubDart
    (dualRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three)
    H (twistedSubgraph_no_isolated _ _ _) (exTorusHDart i)
  rw [twistedSubgraphRotMap_def, congrArg subDartIncl hrot_eq]
  refine (nextSubDart_eq_of_minimal H (twistedSubgraph_no_isolated _ _ _)
    (dualRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three)
    (subDartIncl (exTorusHDart i)) (H.edge_vert (exTorusHDart i).adj) hk0 ?_ ?_).trans ?_
  · rw [exTorusHDart_subDartIncl, dualRotMap_rot_iterate_dualDartBij, hfp_step, hkeq,
      twistedSubgraph_adj_dualDartBij_iff]; fin_cases i <;> decide
  · intro j hj0 hjk
    rw [exTorusHDart_subDartIncl, dualRotMap_rot_iterate_dualDartBij, hfp_step,
      twistedSubgraph_adj_dualDartBij_iff, cubicDartEquiv_edge]
    simpa [Sym2.eq_swap] using hkmin ⟨j, hjk⟩ hj0
  · rw [exTorusHDart_subDartIncl, dualRotMap_rot_iterate_dualDartBij, hfp_step, hkeq,
      exTorusHDart_subDartIncl]

private lemma exTorusHFaces_two :
    let ρ := twistedSubgraphRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges
    ρ.faceOf (exTorusHDart 0) ≠ ρ.faceOf (exTorusHDart 4) ∧
    ρ.faceOf (exTorusHDart 0) = ρ.faceOf (exTorusHDart 1) ∧
    ρ.faceOf (exTorusHDart 0) = ρ.faceOf (exTorusHDart 2) ∧
    ρ.faceOf (exTorusHDart 0) = ρ.faceOf (exTorusHDart 3) ∧
    ρ.faceOf (exTorusHDart 4) = ρ.faceOf (exTorusHDart 5) ∧
    ρ.faceOf (exTorusHDart 4) = ρ.faceOf (exTorusHDart 6) ∧
    ρ.faceOf (exTorusHDart 4) = ρ.faceOf (exTorusHDart 7) := by
  let ρ := twistedSubgraphRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
    exTorusTwistedEdges
  have _ : Finite (twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges).coe.Dart := Finite.of_equiv (Fin 8) exTorusHDartEquiv
  let fM : Perm (Fin 8) := exTorusHRotModel * exTorusHSymmModel
  have hfp : ∀ i : Fin 8, ρ.facePerm (exTorusHDart i) = exTorusHDart (fM i) := fun i ↦ by
    rw [RotationMap.facePerm_apply, exTorusHDart_symm, exTorusHRot_apply]; rfl
  have hs : ∀ i j : Fin 8, fM i = j → ρ.faceOf (exTorusHDart i) = ρ.faceOf (exTorusHDart j) :=
    fun i j h ↦ by rw [← h, ← hfp i, ρ.faceOf_facePerm]
  have h01 := hs 0 1 (by decide); have h12 := hs 1 2 (by decide); have h23 := hs 2 3 (by decide)
  have h47 := hs 4 7 (by decide); have h76 := hs 7 6 (by decide); have h65 := hs 6 5 (by decide)
  have hne : ρ.faceOf (exTorusHDart 0) ≠ ρ.faceOf (exTorusHDart 4) := by
    intro heq; obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp heq)
    have hpow : ∀ n (i : Fin 8), (ρ.facePerm ^ n) (exTorusHDart i) =
        exTorusHDart ((fM ^ n) i) := fun n ↦ by
      induction n with
      | zero => intro i; rfl
      | succ n ih => intro i; rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, hfp]
    have heq' := exTorusHDartEquiv.injective (hpow k 0 ▸ hk)
    have hinv : ∀ n : ℕ, ((fM ^ n) 0).1 < 4 := fun n ↦ by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]; generalize (fM ^ n) 0 = a at ih ⊢; revert a ih; decide
    exact absurd (hinv k) (by rw [heq']; decide)
  exact ⟨hne, h01, h01.trans h12, (h01.trans h12).trans h23, (h47.trans h76).trans h65,
    h47.trans h76, h47⟩

private def exTorusCornerRetLen : Fin 8 → Bool → ℕ
  | 2, true | 3, true | 4, false | 7, false => 3
  | _, _ => 2

private lemma exTorus_dualVisited_iff (i : Fin 8) (κ : Bool) (e : Sym2 exTorusRotMap.Face) :
    let start : (Fin 10 × Fin 3) × Bool :=
      (if κ then exTorusHDartPrimal (exTorusHSymmModel i) else exTorusHDartPrimal i, κ)
    e ∈ dualCornerVisitedEdges exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
        exTorusTwistedEdges (exTorusHDart i, κ) ↔
      ∃ j : Fin (exTorusCornerRetLen i κ), 0 < j.1 ∧
        let y := ((cubicReembedStepM exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
          exTorusNbr_symm exTorusNbr_inj exTorusTwistedEdges)^[j.1]) start
        Sym2.map exTorusFaceEquiv.symm
          s(exTorusFaceLabel y.1, exTorusFaceLabel (cubicSymmModel exTorusNbr y.1)) = e := by
  dsimp only
  let x₀ : Fin 10 × Fin 3 :=
    if κ then exTorusHDartPrimal (exTorusHSymmModel i) else exTorusHDartPrimal i
  have hx₀T : (cubicDartEquiv exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
      exTorusNbr_inj x₀).edge ∈ exTorusTwistedEdges := by
    dsimp only [x₀]; rw [exTorusTwistedEdges_mem_iff]; revert i κ; decide
  have hPhi : twistedStateEquiv exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges ⟨(cubicDartEquiv _ _ _ _ x₀, κ), hx₀T⟩ = (exTorusHDart i, κ) := by
    cases κ
    · simp only [x₀, Bool.false_eq_true, ↓reduceIte, twistedStateEquiv_apply_false]
      exact Prod.ext (subDartIncl_injective (by simp [exTorusHDart_subDartIncl])) rfl
    · simp only [x₀, ↓reduceIte, twistedStateEquiv_apply_true]
      refine Prod.ext (subDartIncl_injective ?_) rfl
      rw [subDartIncl_twistedSubDart, exTorusHDart_subDartIncl,
        ← cubicDartEquiv_symmModel exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
          exTorusNbr_symm exTorusNbr_inj]
      congr 2; fin_cases i <;> decide
  have hret_m : ∀ (a : Fin 8) (b : Bool), 0 < exTorusCornerRetLen a b ∧
      (let y := ((cubicReembedStepM exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
          exTorusNbr_symm exTorusNbr_inj exTorusTwistedEdges)^[exTorusCornerRetLen a b])
        (if b then exTorusHDartPrimal (exTorusHSymmModel a) else exTorusHDartPrimal a, b)
       s(y.1.1, exTorusNbr y.1.1 y.1.2) ∈ exTorusTwistedEdges) ∧
      ∀ j : Fin (exTorusCornerRetLen a b), 0 < j.1 →
        (let y := ((cubicReembedStepM exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
            exTorusNbr_symm exTorusNbr_inj exTorusTwistedEdges)^[j.1])
          (if b then exTorusHDartPrimal (exTorusHSymmModel a) else exTorusHDartPrimal a, b)
         s(y.1.1, exTorusNbr y.1.1 y.1.2) ∉ exTorusTwistedEdges) := by
    simp only [exTorusTwistedEdges_mem_iff]; decide
  obtain ⟨hk0, hkmem, hkmin⟩ := hret_m i κ
  have hk_eq := (cubic_firstReturn_step_eq exTorusNbr_symm exTorusNbr_inj exTorusRotMap_isSpherical
    exTorusGraph_isVertexConnected_three exTorusTwistedEdges x₀ κ hx₀T hk0 hkmem hkmin).1
  rw [← hPhi]
  exact cubic_mem_dualCornerVisitedEdges_iff exTorusNbr_symm exTorusNbr_inj
    exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three exTorusTwistedEdges
    exTorusFaceEquiv exTorusFaceLabel exTorusFaceEquiv_faceOf_dart x₀ κ hx₀T hk_eq e

/-- Formalization of the Example at lines 366–370 (`Figures/DualCyclesEx2.tex`):
in `exTorusGraph`, `dualSubgraphReembed` has two unoriented facial walks (`Walk 1` teal and
`Walk 2` green), each having nonempty corner visited-edge sets lying in the SAME face of
`twistedSubgraphRotMap`, yet all visited edges are pairwise disjoint and the primal re-embedding is
strong—refuting the converse of Remark `remark:faces`. -/
theorem exTorus_dualWalk_sameFace_disjoint_and_strong :
    let E := EmbeddingScheme.reembed exTorusRotMap exTorusTwistedEdges
    let E_H := dualSubgraphReembed exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges
    let H := twistedSubgraph exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
      exTorusTwistedEdges
    ∃ q r : Fin 4 → H.coe.Dart × Bool,
      Nat.card E_H.FaceWalk = 2 ∧
      E_H.faceWalkOf (q 0) ≠ E_H.faceWalkOf (r 0) ∧
      (∀ i : Fin 4, E_H.faceStep (q i) = q ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) ∧
      (∀ i : Fin 4, E_H.faceStep (r i) = r ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) ∧
      (∀ i : Fin 4, (dualCornerVisitedEdges _ _ _ (q i)).Nonempty) ∧
      (∀ i : Fin 4, (dualCornerVisitedEdges _ _ _ (r i)).Nonempty) ∧
      dualCornerSectorFace _ _ _ (q 0) = dualCornerSectorFace _ _ _ (q 2) ∧
      dualCornerSectorFace _ _ _ (q 1) = dualCornerSectorFace _ _ _ (q 3) ∧
      dualCornerSectorFace _ _ _ (r 0) = dualCornerSectorFace _ _ _ (r 2) ∧
      dualCornerSectorFace _ _ _ (r 1) = dualCornerSectorFace _ _ _ (r 3) ∧
      Pairwise (fun i j ↦ Disjoint (dualCornerVisitedEdges _ _ _ (q i))
        (dualCornerVisitedEdges _ _ _ (q j))) ∧
      Pairwise (fun i j ↦ Disjoint (dualCornerVisitedEdges _ _ _ (r i))
        (dualCornerVisitedEdges _ _ _ (r j))) ∧
      E.IsStrong := by
  dsimp only
  let E_H := dualSubgraphReembed exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
    exTorusTwistedEdges
  let ρ := twistedSubgraphRotMap exTorusRotMap_isSpherical exTorusGraph_isVertexConnected_three
    exTorusTwistedEdges
  let q : Fin 4 → (twistedSubgraph exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three exTorusTwistedEdges).coe.Dart × Bool
    | 0 => (exTorusHDart 0, true) | 1 => (exTorusHDart 1, false)
    | 2 => (exTorusHDart 2, true) | 3 => (exTorusHDart 3, false)
  let r : Fin 4 → (twistedSubgraph exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three exTorusTwistedEdges).coe.Dart × Bool
    | 0 => (exTorusHDart 7, true) | 1 => (exTorusHDart 6, false)
    | 2 => (exTorusHDart 5, true) | 3 => (exTorusHDart 4, false)
  refine ⟨q, r, ?_⟩
  have hstep : ∀ (i : Fin 8) (κ : Bool), E_H.faceStep (exTorusHDart i, κ) =
      (exTorusHDart (if κ then exTorusHRotModel (exTorusHSymmModel i)
        else exTorusHRotModel.symm (exTorusHSymmModel i)), !κ) := fun i κ ↦ by
    cases κ
    · simp only [E_H, EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
        dualSubgraphReembed_sig, EmbeddingScheme.signedRot_false, Bool.false_eq_true, ↓reduceIte,
        exTorusHDart_symm, Bool.not_false]
      refine Prod.ext (ρ.rot.injective ?_) rfl
      change ρ.rot (ρ.rot.symm (exTorusHDart (exTorusHSymmModel i))) = _
      rw [Equiv.apply_symm_apply, exTorusHRot_apply, Equiv.apply_symm_apply]
    · simp [E_H, EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
        dualSubgraphReembed_sig, EmbeddingScheme.signedRot_true, exTorusHDart_symm,
        exTorusHRot_apply]
  have hq_step : ∀ i : Fin 4, E_H.faceStep (q i) =
      q ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := fun i ↦ by fin_cases i <;> exact hstep _ _
  have hr_step : ∀ i : Fin 4, E_H.faceStep (r i) =
      r ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := fun i ↦ by fin_cases i <;> exact hstep _ _
  have hrev_i : ∀ (i : Fin 8) (κ : Bool),
      E_H.revState (exTorusHDart i, κ) = (exTorusHDart (exTorusHSymmModel i), κ) := fun i κ ↦ by
    cases κ <;> simp [E_H, EmbeddingScheme.revState_apply, exTorusHDart_symm]
  have _ : Finite ((twistedSubgraph exTorusRotMap_isSpherical
      exTorusGraph_isVertexConnected_three exTorusTwistedEdges).coe.Dart × Bool) :=
    Finite.of_equiv (Fin 8 × Bool) (exTorusHDartEquiv.prodCongr (Equiv.refl Bool))
  have hfw_ne : E_H.faceWalkOf (q 0) ≠ E_H.faceWalkOf (r 0) := by
    intro h
    have hq_orb : ∀ n : ℕ, ∃ i : Fin 4, (E_H.faceStep ^ n) (q 0) = q i := fun n ↦ by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih; rw [pow_succ', Perm.mul_apply, hi, hq_step]; exact ⟨_, rfl⟩
    have hcheck : ∀ i : Fin 4, q i ≠ r 0 ∧ q i ≠ E_H.revState (r 0) := fun i ↦ by
      rw [hrev_i]; fin_cases i <;> constructor <;> intro h0
      all_goals
        first
        | exact absurd (congrArg Prod.snd h0) (by decide)
        | exact absurd (exTorusHDartEquiv.injective (congrArg Prod.fst h0)) (by decide)
    rcases (E_H.faceWalkOf_eq_iff).mp h with hsc | hsc <;>
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc <;>
      obtain ⟨i, hi⟩ := hq_orb n
    · exact (hcheck i).1 (hi.symm.trans hn)
    · exact (hcheck i).2 (hi.symm.trans hn)
  have hcard_fw : Nat.card E_H.FaceWalk = 2 := by
    classical
    have hq_fw : ∀ i : Fin 4, E_H.faceWalkOf (q i) = E_H.faceWalkOf (q 0) := fun i ↦ by
      fin_cases i
      · rfl
      · rw [← hq_step 0, E_H.faceWalkOf_faceStep]
      · rw [← hq_step 1, ← hq_step 0, E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep]
      · rw [← hq_step 2, ← hq_step 1, ← hq_step 0,
          E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep]
    have hr_fw : ∀ i : Fin 4, E_H.faceWalkOf (r i) = E_H.faceWalkOf (r 0) := fun i ↦ by
      fin_cases i
      · rfl
      · rw [← hr_step 0, E_H.faceWalkOf_faceStep]
      · rw [← hr_step 1, ← hr_step 0, E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep]
      · rw [← hr_step 2, ← hr_step 1, ← hr_step 0,
          E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep, E_H.faceWalkOf_faceStep]
    have hcov : ∀ p, E_H.faceWalkOf p = E_H.faceWalkOf (q 0) ∨
        E_H.faceWalkOf p = E_H.faceWalkOf (r 0) := fun ⟨e, κ⟩ ↦ by
      obtain ⟨i, rfl⟩ := exTorusHDartEquiv.surjective e
      have hde : exTorusHDartEquiv i = exTorusHDart i := rfl
      rw [hde]
      have h0r : (exTorusHDart 0, false) = E_H.revState (r 3) := (hrev_i 4 false).symm
      have h1r : (exTorusHDart 1, true) = E_H.revState (r 2) := (hrev_i 5 true).symm
      have h2r : (exTorusHDart 2, false) = E_H.revState (r 1) := (hrev_i 6 false).symm
      have h3r : (exTorusHDart 3, true) = E_H.revState (r 0) := (hrev_i 7 true).symm
      have h4r : (exTorusHDart 4, true) = E_H.revState (q 0) := (hrev_i 0 true).symm
      have h5r : (exTorusHDart 5, false) = E_H.revState (q 1) := (hrev_i 1 false).symm
      have h6r : (exTorusHDart 6, true) = E_H.revState (q 2) := (hrev_i 2 true).symm
      have h7r : (exTorusHDart 7, false) = E_H.revState (q 3) := (hrev_i 3 false).symm
      fin_cases i <;> cases κ <;> dsimp only
      · exact Or.inr (h0r ▸ (E_H.faceWalkOf_revState (r 3)).trans (hr_fw 3))
      · exact Or.inl (hq_fw 0)
      · exact Or.inl (hq_fw 1)
      · exact Or.inr (h1r ▸ (E_H.faceWalkOf_revState (r 2)).trans (hr_fw 2))
      · exact Or.inr (h2r ▸ (E_H.faceWalkOf_revState (r 1)).trans (hr_fw 1))
      · exact Or.inl (hq_fw 2)
      · exact Or.inl (hq_fw 3)
      · exact Or.inr (h3r ▸ (E_H.faceWalkOf_revState (r 0)).trans (hr_fw 0))
      · exact Or.inr (hr_fw 3)
      · exact Or.inl (h4r ▸ (E_H.faceWalkOf_revState (q 0)).trans (hq_fw 0))
      · exact Or.inl (h5r ▸ (E_H.faceWalkOf_revState (q 1)).trans (hq_fw 1))
      · exact Or.inr (hr_fw 2)
      · exact Or.inr (hr_fw 1)
      · exact Or.inl (h6r ▸ (E_H.faceWalkOf_revState (q 2)).trans (hq_fw 2))
      · exact Or.inl (h7r ▸ (E_H.faceWalkOf_revState (q 3)).trans (hq_fw 3))
      · exact Or.inr (hr_fw 0)
    have hcov_w : ∀ w : E_H.FaceWalk,
        w = E_H.faceWalkOf (q 0) ∨ w = E_H.faceWalkOf (r 0) := fun w ↦
      Quotient.inductionOn w fun f ↦ Quotient.inductionOn f fun p ↦ hcov p
    let eqv : E_H.FaceWalk ≃ Bool :=
      { toFun := fun w ↦ decide (w = E_H.faceWalkOf (q 0))
        invFun := fun b ↦ if b then E_H.faceWalkOf (q 0) else E_H.faceWalkOf (r 0)
        left_inv := fun w ↦ by rcases hcov_w w with rfl | rfl <;> simp [hfw_ne.symm]
        right_inv := fun b ↦ by cases b <;> simp [hfw_ne.symm] }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hfaces := exTorusHFaces_two
  have hne_i : ∀ i κ, (dualCornerVisitedEdges _ _ _ (exTorusHDart i, κ)).Nonempty := fun i κ ↦ by
    have h1 : 1 < exTorusCornerRetLen i κ := by revert i κ; decide
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    have hmem : _ ∈ dualCornerVisitedEdges _ _ _ (exTorusHDart i, κ) :=
      (exTorus_dualVisited_iff i κ _).mpr ⟨⟨1, h1⟩, Nat.zero_lt_one, rfl⟩
    rw [h0] at hmem; simp at hmem
  have hdisj : ∀ (i₁ i₂ : Fin 8) (κ₁ κ₂ : Bool),
      (∀ (j₁ : Fin (exTorusCornerRetLen i₁ κ₁)) (j₂ : Fin (exTorusCornerRetLen i₂ κ₂)),
        0 < j₁.1 → 0 < j₂.1 →
        let st := cubicReembedStepM exTorusGraph exTorusNbr (fun _ _ ↦ exTorusGraph_adj_iff)
          exTorusNbr_symm exTorusNbr_inj exTorusTwistedEdges
        let s₁ := (if κ₁ then exTorusHDartPrimal (exTorusHSymmModel i₁)
          else exTorusHDartPrimal i₁, κ₁)
        let s₂ := (if κ₂ then exTorusHDartPrimal (exTorusHSymmModel i₂)
          else exTorusHDartPrimal i₂, κ₂)
        let y₁ := (st^[j₁.1]) s₁
        let y₂ := (st^[j₂.1]) s₂
        s(exTorusFaceLabel y₁.1, exTorusFaceLabel (cubicSymmModel exTorusNbr y₁.1)) ≠
          s(exTorusFaceLabel y₂.1, exTorusFaceLabel (cubicSymmModel exTorusNbr y₂.1))) →
      Disjoint (dualCornerVisitedEdges _ _ _ (exTorusHDart i₁, κ₁))
        (dualCornerVisitedEdges _ _ _ (exTorusHDart i₂, κ₂)) := by
    intro i₁ i₂ κ₁ κ₂ hneq; rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨j₁, hj₁, hj1⟩ := (exTorus_dualVisited_iff i₁ κ₁ e).mp h1
    obtain ⟨j₂, hj₂, hj2⟩ := (exTorus_dualVisited_iff i₂ κ₂ e).mp h2
    exact hneq j₁ j₂ hj₁ hj₂
      (Sym2.map.injective exTorusFaceEquiv.symm.injective (hj1.trans hj2.symm))
  refine ⟨hcard_fw, hfw_ne, hq_step, hr_step,
    fun i ↦ by fin_cases i <;> exact hne_i _ _,
    fun i ↦ by fin_cases i <;> exact hne_i _ _, ?_, ?_, ?_, ?_, ?_, ?_,
    exTorusReembed_isStrong⟩
  · simp only [q, dualCornerSectorFace_true]; exact hfaces.2.2.1
  · simp only [q, dualCornerSectorFace_false, exTorusHDart_symm]
    exact hfaces.2.2.2.2.1.symm.trans hfaces.2.2.2.2.2.2
  · simp only [r, dualCornerSectorFace_true]
    exact hfaces.2.2.2.2.2.2.symm.trans hfaces.2.2.2.2.1
  · simp only [r, dualCornerSectorFace_false, exTorusHDart_symm]
    exact hfaces.2.2.1.symm
  · intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact hdisj _ _ _ _ (by decide)
  · intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact hdisj _ _ _ _ (by decide)

end Papers.arxiv_2407_17972
