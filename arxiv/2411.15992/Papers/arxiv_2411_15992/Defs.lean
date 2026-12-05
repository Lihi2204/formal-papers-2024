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

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarGridSnap
import PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarHalfPlane
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Planar Cubic Maps, Heawood Vectors, the Main SLE, and Defining Vertex Sets

This module develops the foundational objects, bridges, and linear-algebraic duality for
E. Yu. Lerner's study of Tait colorings, Heawood spin vectors, and defining vertex sets on finite
biconnected planar cubic graphs (`arXiv:2411.15992v1`) under standard Lean axioms.

## Main declarations

- Planarity bridge: `Papers.arxiv_2411_15992.exists_isPlanarMap_of_isTopologicallyPlanar`,
  `Papers.arxiv_2411_15992.isTopologicallyPlanar_iff_exists_isPlanarMap`,
  `Papers.arxiv_2411_15992.isTopologicallyPlanar_of_isPlanarMap`.
- Cubic biconnected basics: `Papers.arxiv_2411_15992.three_mul_card_verts_eq_two_mul_card_edges`,
  `Papers.arxiv_2411_15992.even_card_verts_of_cubic`,
  `Papers.arxiv_2411_15992.card_edgeSet_of_cubic`, `Papers.arxiv_2411_15992.card_dart_of_cubic`,
  `Papers.arxiv_2411_15992.rot_cubed_eq_self_of_cubic`,
  `Papers.arxiv_2411_15992.outgoingDarts_eq_of_cubic`.
- Faces: `Papers.arxiv_2411_15992.Face`, `Papers.arxiv_2411_15992.faceOf`,
  `Papers.arxiv_2411_15992.faceVertSet`, `Papers.arxiv_2411_15992.InternalFace`,
  `Papers.arxiv_2411_15992.bijective_faceDartToVert`,
  `Papers.arxiv_2411_15992.three_faces_at_dart_distinct`,
  `Papers.arxiv_2411_15992.card_faces_containing_vertex_eq_three`,
  `Papers.arxiv_2411_15992.card_face_eq_of_twoConnected_cubic`,
  `Papers.arxiv_2411_15992.card_internalFace_eq_of_twoConnected_cubic`.
- Tait colorings, spins, Heawood vectors, main SLE, and defining sets:
  `Papers.arxiv_2411_15992.TaitColoring`, `Papers.arxiv_2411_15992.taitColoringCount`,
  `Papers.arxiv_2411_15992.TaitColoringClass`, `Papers.arxiv_2411_15992.IsSpinVector`,
  `Papers.arxiv_2411_15992.faceSpinSum`, `Papers.arxiv_2411_15992.IsProperForFace`,
  `Papers.arxiv_2411_15992.IsHeawoodVector`, `Papers.arxiv_2411_15992.HeawoodVector`,
  `Papers.arxiv_2411_15992.mainSLEMap`, `Papers.arxiv_2411_15992.mainSLEComb`,
  `Papers.arxiv_2411_15992.mainSLECombSupport`, `Papers.arxiv_2411_15992.IsMainSLESupport`,
  `Papers.arxiv_2411_15992.IsMainSLEDependentVars`, `Papers.arxiv_2411_15992.IsMainSLEFreeSet`,
  `Papers.arxiv_2411_15992.IsDefiningSet`, `Papers.arxiv_2411_15992.IsMinimalDefiningSet`.

## Source correspondence

- Section 1 (`main.tex`, lines 35–104): cubic biconnected planar
  graph conventions, Tait colorings, `χ'_3(G)`, 3-element cyclic-shift classes `K(G)`, spin values
  `σ(v) ∈ 𝔽_3^* = {1, -1}`, equation `(1)` (`eq:main_eq`), Heawood vectors, defining and minimal
  defining sets, external face `f_out`, main SLE on `F_in`, supports, dependent variables, free
  sets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Bridge between Topological Planarity and `SimpleGraph.IsPlanarMap` -/

section PlanarityBridge

variable {V : Type*}

private lemma compCount_eq_one_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    compCount G = 1 := by
  change Nat.card G.ConnectedComponent = 1
  have _ : Subsingleton G.ConnectedComponent := ⟨fun c₁ c₂ ↦ by
    obtain ⟨u, rfl⟩ := c₁.exists_rep; obtain ⟨v, rfl⟩ := c₂.exists_rep
    exact ConnectedComponent.eq.mpr (hconn.preconnected u v)⟩
  have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hconn.nonempty.some⟩
  exact Nat.card_unique

private lemma isoCount_eq_zero_of_connected_of_edgeSet_nonempty {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) : isoCount G = 0 := by
  change Nat.card {v : V // ∀ w, ¬ G.Adj v w} = 0
  have _ : IsEmpty {v : V // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ ↦ by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ x y =>
      by_cases hvx : v = x
      · subst hvx; exact hv y he
      · obtain ⟨p⟩ := hconn.preconnected v x
        cases p with | nil => exact hvx rfl | @cons _ w _ hvw _ => exact hv w hvw⟩
  exact Nat.card_of_isEmpty

private lemma nonempty_dart_of_edgeSet_nonempty {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) : Nonempty G.Dart := by
  obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩⟩

private lemma dartFst_surjective_of_connected_edge {G : SimpleGraph V}
    (hconn : G.Connected) (hd : Nonempty G.Dart) :
    Function.Surjective (fun d : G.Dart ↦ d.fst) := fun v ↦ by
  obtain ⟨d₀⟩ := hd
  by_cases hv : v = d₀.fst
  · exact ⟨d₀, hv.symm⟩
  · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
    cases p with | nil => exact (hv rfl).elim | @cons _ w _ hvw _ => exact ⟨⟨(v, w), hvw⟩, rfl⟩

section GridPlanarMap

open Combinatorics.Grid

private def rectGridDartEquiv' (m n : ℕ) :
    (rectGridGraph m n).Dart ≃
      ((Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))) ⊕
        ((Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))) where
  toFun d :=
    if h0 : IsDownStep d.fst d.snd then
      Sum.inl (Sum.inl (⟨d.fst.1.1, by simp only [isDownStep_iff] at h0; omega⟩, d.fst.2))
    else if h1 : IsRightStep d.fst d.snd then
      Sum.inl (Sum.inr (d.fst.1, ⟨d.fst.2.1, by simp only [isRightStep_iff] at h1; omega⟩))
    else if h2 : IsUpStep d.fst d.snd then
      Sum.inr (Sum.inl (⟨d.snd.1.1, by simp only [isUpStep_iff] at h2; omega⟩, d.fst.2))
    else Sum.inr (Sum.inr (d.fst.1, ⟨d.snd.2.1, by
      have h := rectGridGraph_adj_iff_step.mp d.adj
      simp only [isUpStep_iff, isDownStep_iff, isLeftStep_iff, isRightStep_iff] at h h0 h1 h2
      omega⟩))
  invFun
    | Sum.inl (Sum.inl (i, j)) =>
      ⟨((⟨i.1, by omega⟩, j), (⟨i.1 + 1, by omega⟩, j)), IsDownStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inl (Sum.inr (i, j)) =>
      ⟨((i, ⟨j.1, by omega⟩), (i, ⟨j.1 + 1, by omega⟩)), IsRightStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inl (i, j)) =>
      ⟨((⟨i.1 + 1, by omega⟩, j), (⟨i.1, by omega⟩, j)), IsUpStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inr (i, j)) =>
      ⟨((i, ⟨j.1 + 1, by omega⟩), (i, ⟨j.1, by omega⟩)), IsLeftStep.adj ⟨rfl, rfl⟩⟩
  left_inv d := by
    dsimp only; rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
    · have := hu.not_isDownStep; have := hu.not_isRightStep; split_ifs; rw [isUpStep_iff] at hu
      exact Dart.ext _ _ (Prod.ext (Prod.ext (Fin.ext hu.1) rfl) (Prod.ext rfl hu.2.symm))
    · split_ifs; rw [isDownStep_iff] at hd
      exact Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext hd.1) hd.2.symm))
    · have := hl.not_isDownStep; have := hl.not_isRightStep; have := hl.not_isUpStep
      split_ifs; rw [isLeftStep_iff] at hl
      exact Dart.ext _ _ (Prod.ext (Prod.ext rfl (Fin.ext hl.2)) (Prod.ext hl.1.symm rfl))
    · have := hr.not_isDownStep; split_ifs; rw [isRightStep_iff] at hr
      exact Dart.ext _ _ (Prod.ext rfl (Prod.ext hr.1.symm (Fin.ext hr.2)))
  right_inv
    | Sum.inl (Sum.inl (i, j)) => by
      dsimp only
      have : IsDownStep ((⟨i.1, by omega⟩ : Fin m), j) ((⟨i.1 + 1, by omega⟩ : Fin m), j) :=
        ⟨rfl, rfl⟩
      split_ifs; rfl
    | Sum.inl (Sum.inr (i, j)) => by
      dsimp only
      have hr : IsRightStep (i, (⟨j.1, by omega⟩ : Fin n)) (i, (⟨j.1 + 1, by omega⟩ : Fin n)) :=
        ⟨rfl, rfl⟩
      have := hr.not_isDownStep; split_ifs; rfl
    | Sum.inr (Sum.inl (i, j)) => by
      dsimp only
      have hu : IsUpStep ((⟨i.1 + 1, by omega⟩ : Fin m), j) ((⟨i.1, by omega⟩ : Fin m), j) :=
        ⟨rfl, rfl⟩
      have := hu.not_isDownStep; have := hu.not_isRightStep; split_ifs; rfl
    | Sum.inr (Sum.inr (i, j)) => by
      dsimp only
      have hl : IsLeftStep (i, (⟨j.1 + 1, by omega⟩ : Fin n)) (i, (⟨j.1, by omega⟩ : Fin n)) :=
        ⟨rfl, rfl⟩
      have := hl.not_isDownStep; have := hl.not_isRightStep; have := hl.not_isUpStep
      split_ifs; rfl

private lemma card_edgeSet_rectGridGraph' (m n : ℕ) :
    Nat.card (rectGridGraph m n).edgeSet = (m - 1) * n + m * (n - 1) := by
  classical
  have hd : Fintype.card (rectGridGraph m n).Dart = 2 * ((m - 1) * n + m * (n - 1)) := by
    rw [Fintype.card_congr (rectGridDartEquiv' m n)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have he := (rectGridGraph m n).dart_card_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]; omega

private abbrev GridDirMask := Bool × Bool × Bool × Bool

private def gridMaskBit (b : GridDirMask) : Fin 4 → Bool
  | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2.1 | 3 => b.2.2.2

private def gridNextDir (b : GridDirMask) (k : Fin 4) : Fin 4 :=
  if gridMaskBit b (k + 1) then k + 1 else if gridMaskBit b (k + 2) then k + 2
  else if gridMaskBit b (k + 3) then k + 3 else k

private def gridPrevDir (b : GridDirMask) (k : Fin 4) : Fin 4 :=
  if gridMaskBit b (k + 3) then k + 3 else if gridMaskBit b (k + 2) then k + 2
  else if gridMaskBit b (k + 1) then k + 1 else k

private lemma gridDir_props :
    (∀ (b : GridDirMask) (k : Fin 4), gridMaskBit b k = true →
      gridMaskBit b (gridNextDir b k) = true ∧ gridMaskBit b (gridPrevDir b k) = true ∧
      gridPrevDir b (gridNextDir b k) = k ∧ gridNextDir b (gridPrevDir b k) = k) ∧
    (∀ (b : GridDirMask) (k₁ k₂ : Fin 4),
      gridMaskBit b k₁ = true → gridMaskBit b k₂ = true →
      k₂ = k₁ ∨ k₂ = gridPrevDir b k₁ ∨ k₂ = gridPrevDir b (gridPrevDir b k₁) ∨
        k₂ = gridPrevDir b (gridPrevDir b (gridPrevDir b k₁))) ∧
    (∀ a c : Bool, gridPrevDir (a, true, true, c) 2 = 1 ∧ gridPrevDir (a, c, true, true) 3 = 2 ∧
      gridPrevDir (true, a, c, true) 0 = 3 ∧ gridPrevDir (true, true, a, c) 1 = 0) := by decide

private def gridAvail' {m n : ℕ} (u : Fin m × Fin n) : GridDirMask :=
  (decide (u.1.1 + 1 < m), decide (u.2.1 + 1 < n), decide (0 < u.1.1), decide (0 < u.2.1))

private def gridDartDir' {m n : ℕ} (d : (rectGridGraph m n).Dart) : Fin 4 :=
  if IsDownStep d.fst d.snd then 0 else if IsRightStep d.fst d.snd then 1
  else if IsUpStep d.fst d.snd then 2 else 3

private lemma gridDartDir'_step {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    (IsDownStep d.fst d.snd → gridDartDir' d = 0) ∧
    (IsRightStep d.fst d.snd → gridDartDir' d = 1) ∧
    (IsUpStep d.fst d.snd → gridDartDir' d = 2) ∧
    (IsLeftStep d.fst d.snd → gridDartDir' d = 3) :=
  ⟨fun _ ↦ by rw [gridDartDir']; split_ifs; rfl,
   fun hr ↦ by have := hr.not_isDownStep; rw [gridDartDir']; split_ifs; rfl,
   fun hu ↦ by
     have := hu.not_isDownStep; have := hu.not_isRightStep; rw [gridDartDir']; split_ifs; rfl,
   fun hl ↦ by
     have := hl.not_isDownStep; have := hl.not_isRightStep; have := hl.not_isUpStep
     rw [gridDartDir']; split_ifs; rfl⟩

private lemma gridMaskBit_avail {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    gridMaskBit (gridAvail' d.fst) (gridDartDir' d) = true := by
  obtain ⟨h0, h1, h2, h3⟩ := gridDartDir'_step d
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · rw [h2 hu]; simp only [gridAvail', gridMaskBit, decide_eq_true_eq]
    rw [isUpStep_iff] at hu; omega
  · rw [h0 hd]; simp only [gridAvail', gridMaskBit, decide_eq_true_eq]
    rw [isDownStep_iff] at hd; omega
  · rw [h3 hl]; simp only [gridAvail', gridMaskBit, decide_eq_true_eq]
    rw [isLeftStep_iff] at hl; omega
  · rw [h1 hr]; simp only [gridAvail', gridMaskBit, decide_eq_true_eq]
    rw [isRightStep_iff] at hr; omega

private lemma gridDartDir'_symm {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    gridDartDir' d.symm = gridDartDir' d + 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := gridDartDir'_step d
  obtain ⟨s0, s1, s2, s3⟩ := gridDartDir'_step d.symm
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · rw [h2 hu, s0 (isUpStep_symm_iff.mp hu)]; rfl
  · rw [h0 hd, s2 (isUpStep_symm_iff.mpr hd)]; rfl
  · rw [h3 hl, s1 (isLeftStep_symm_iff.mp hl)]; rfl
  · rw [h1 hr, s3 (isLeftStep_symm_iff.mpr hr)]; rfl

private def mkGridDart' {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : gridMaskBit (gridAvail' u) k = true) : (rectGridGraph m n).Dart :=
  match k with
  | 0 => ⟨(u, (⟨u.1.1 + 1, by simpa [gridAvail', gridMaskBit] using hk⟩, u.2)),
      IsDownStep.adj ⟨rfl, rfl⟩⟩
  | 1 => ⟨(u, (u.1, ⟨u.2.1 + 1, by simpa [gridAvail', gridMaskBit] using hk⟩)),
      IsRightStep.adj ⟨rfl, rfl⟩⟩
  | 2 => ⟨(u, (⟨u.1.1 - 1, by
        have : 0 < u.1.1 := by simpa [gridAvail', gridMaskBit] using hk
        omega⟩, u.2)),
      IsUpStep.adj ⟨by
        have : 0 < u.1.1 := by simpa [gridAvail', gridMaskBit] using hk
        change (u.1.1 - 1) + 1 = u.1.1; omega, rfl⟩⟩
  | 3 => ⟨(u, (u.1, ⟨u.2.1 - 1, by
        have : 0 < u.2.1 := by simpa [gridAvail', gridMaskBit] using hk
        omega⟩)),
      IsLeftStep.adj ⟨rfl, by
        have : 0 < u.2.1 := by simpa [gridAvail', gridMaskBit] using hk
        change (u.2.1 - 1) + 1 = u.2.1; omega⟩⟩

private lemma mkGridDart'_fst {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : gridMaskBit (gridAvail' u) k = true) : (mkGridDart' u k hk).fst = u := by
  fin_cases k <;> rfl

private lemma gridDartDir'_mkGridDart' {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : gridMaskBit (gridAvail' u) k = true) : gridDartDir' (mkGridDart' u k hk) = k := by
  fin_cases k
  · exact (gridDartDir'_step _).1 ⟨rfl, rfl⟩
  · exact (gridDartDir'_step _).2.1 ⟨rfl, rfl⟩
  · have : 0 < u.1.1 := by simpa [gridAvail', gridMaskBit] using hk
    exact (gridDartDir'_step _).2.2.1
      (isUpStep_iff.mpr ⟨by change (u.1.1 - 1) + 1 = u.1.1; omega, rfl⟩)
  · have : 0 < u.2.1 := by simpa [gridAvail', gridMaskBit] using hk
    exact (gridDartDir'_step _).2.2.2
      (isLeftStep_iff.mpr ⟨rfl, by change (u.2.1 - 1) + 1 = u.2.1; omega⟩)

private lemma mkGridDart'_congr {m n : ℕ} {u₁ u₂ : Fin m × Fin n} (hu : u₁ = u₂)
    {k₁ k₂ : Fin 4} (hk : k₁ = k₂)
    (h₁ : gridMaskBit (gridAvail' u₁) k₁ = true) (h₂ : gridMaskBit (gridAvail' u₂) k₂ = true) :
    mkGridDart' u₁ k₁ h₁ = mkGridDart' u₂ k₂ h₂ := by subst hu hk; rfl

private lemma mkGridDart'_eta {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    mkGridDart' d.fst (gridDartDir' d) (gridMaskBit_avail d) = d := by
  obtain ⟨h0, h1, h2, h3⟩ := gridDartDir'_step d
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · rw [mkGridDart'_congr rfl (h2 hu) _ (h2 hu ▸ gridMaskBit_avail d)]; rw [isUpStep_iff] at hu
    exact Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext (by simp [mkGridDart']; omega)) hu.2.symm))
  · rw [mkGridDart'_congr rfl (h0 hd) _ (h0 hd ▸ gridMaskBit_avail d)]; rw [isDownStep_iff] at hd
    exact Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext (by simp [mkGridDart']; omega)) hd.2.symm))
  · rw [mkGridDart'_congr rfl (h3 hl) _ (h3 hl ▸ gridMaskBit_avail d)]; rw [isLeftStep_iff] at hl
    exact Dart.ext _ _ (Prod.ext rfl (Prod.ext hl.1.symm (Fin.ext (by simp [mkGridDart']; omega))))
  · rw [mkGridDart'_congr rfl (h1 hr) _ (h1 hr ▸ gridMaskBit_avail d)]; rw [isRightStep_iff] at hr
    exact Dart.ext _ _ (Prod.ext rfl (Prod.ext hr.1.symm (Fin.ext (by simp [mkGridDart']; omega))))

private def gridSchemePerm (m n : ℕ) : Equiv.Perm (rectGridGraph m n).Dart where
  toFun d := mkGridDart' d.fst (gridPrevDir (gridAvail' d.fst) (gridDartDir' d))
    (gridDir_props.1 _ _ (gridMaskBit_avail d)).2.1
  invFun d := mkGridDart' d.fst (gridNextDir (gridAvail' d.fst) (gridDartDir' d))
    (gridDir_props.1 _ _ (gridMaskBit_avail d)).1
  left_inv d := by
    dsimp only
    rw [mkGridDart'_congr (mkGridDart'_fst _ _ _) (by
      rw [mkGridDart'_fst, gridDartDir'_mkGridDart',
        (gridDir_props.1 _ _ (gridMaskBit_avail d)).2.2.2])]
    exact mkGridDart'_eta d
  right_inv d := by
    dsimp only
    rw [mkGridDart'_congr (mkGridDart'_fst _ _ _) (by
      rw [mkGridDart'_fst, gridDartDir'_mkGridDart',
        (gridDir_props.1 _ _ (gridMaskBit_avail d)).2.2.1])]
    exact mkGridDart'_eta d

private lemma gridSchemePerm_pow {m n : ℕ} (t : ℕ) (d : (rectGridGraph m n).Dart) :
    ((gridSchemePerm m n ^ t) d).fst = d.fst ∧
      gridDartDir' ((gridSchemePerm m n ^ t) d) =
        (gridPrevDir (gridAvail' d.fst))^[t] (gridDartDir' d) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨(mkGridDart'_fst _ _ _).trans ih.1, ?_⟩
    change gridDartDir' (mkGridDart' ((gridSchemePerm m n ^ k) d).fst _ _) = _
    rw [gridDartDir'_mkGridDart', ih.1, ih.2, Function.iterate_succ_apply']

private def gridRotationScheme (m n : ℕ) : (rectGridGraph m n).RotationScheme where
  rot := gridSchemePerm m n
  fst_rot _ := mkGridDart'_fst _ _ _
  sameCycle_of_fst_eq {d₁ d₂} hfst := by
    have hfin : ∀ t : ℕ, (gridPrevDir (gridAvail' d₁.fst))^[t] (gridDartDir' d₁) =
        gridDartDir' d₂ → (gridSchemePerm m n).SameCycle d₁ d₂ := fun t ht ↦
      ⟨(t : ℤ), by
        rw [zpow_natCast]
        have hpow := gridSchemePerm_pow t d₁
        rw [← mkGridDart'_eta ((gridSchemePerm m n ^ t) d₁),
          mkGridDart'_congr hpow.1 (hpow.2.trans ht) _ (hfst ▸ gridMaskBit_avail d₂),
          mkGridDart'_congr hfst rfl _ (gridMaskBit_avail d₂)]
        exact mkGridDart'_eta d₂⟩
    rcases gridDir_props.2.1 _ _ _ (gridMaskBit_avail d₁) (hfst ▸ gridMaskBit_avail d₂) with
      h | h | h | h
    · exact hfin 0 h.symm
    · exact hfin 1 h.symm
    · exact hfin 2 h.symm
    · exact hfin 3 h.symm

private def sqDart' {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Fin 4 → (rectGridGraph m n).Dart
  | 0 => mkGridDart' (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) 0 (by simp [gridAvail', gridMaskBit]; omega)
  | 1 => mkGridDart' (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) 1
      (by simp [gridAvail', gridMaskBit]; omega)
  | 2 => mkGridDart' (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) 2
      (by simp [gridAvail', gridMaskBit])
  | 3 => mkGridDart' (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) 3
      (by simp [gridAvail', gridMaskBit])

private lemma facePerm_sqDarts' {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) (k : Fin 4) :
    (gridRotationScheme m n).facePerm (sqDart' i j k) = sqDart' i j (k + 1) := by
  rw [RotationScheme.facePerm_apply]
  fin_cases k
  · dsimp only [gridRotationScheme, gridSchemePerm, Equiv.coe_fn_mk]
    change _ = sqDart' i j 1; dsimp only [sqDart']
    refine mkGridDart'_congr rfl ?_ _ _
    rw [gridDartDir'_symm, gridDartDir'_mkGridDart']
    dsimp only [mkGridDart', Dart.symm, Prod.swap, gridAvail']
    rw [show decide (j.1 + 1 < n) = true by simp; omega, show decide (0 < i.1 + 1) = true by simp]
    exact (gridDir_props.2.2 _ _).1
  · dsimp only [gridRotationScheme, gridSchemePerm, Equiv.coe_fn_mk]
    change _ = sqDart' i j 2; dsimp only [sqDart']
    refine mkGridDart'_congr rfl ?_ _ _
    rw [gridDartDir'_symm, gridDartDir'_mkGridDart']
    dsimp only [mkGridDart', Dart.symm, Prod.swap, gridAvail']
    rw [show decide (0 < i.1 + 1) = true by simp, show decide (0 < j.1 + 1) = true by simp]
    exact (gridDir_props.2.2 _ _).2.1
  · dsimp only [gridRotationScheme, gridSchemePerm, Equiv.coe_fn_mk]
    change _ = sqDart' i j 3; dsimp only [sqDart']
    have hfst : (mkGridDart' ((⟨i.1 + 1, by omega⟩ : Fin m), (⟨j.1 + 1, by omega⟩ : Fin n)) 2
        (by simp [gridAvail', gridMaskBit])).symm.fst = (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) := by
      simp [mkGridDart']
    refine mkGridDart'_congr hfst ?_ _ _
    rw [gridDartDir'_symm, gridDartDir'_mkGridDart', hfst]; dsimp only [gridAvail']
    rw [show decide (i.1 + 1 < m) = true by simp; omega, show decide (0 < j.1 + 1) = true by simp]
    exact (gridDir_props.2.2 _ _).2.2.1
  · dsimp only [gridRotationScheme, gridSchemePerm, Equiv.coe_fn_mk]
    change _ = sqDart' i j 0; dsimp only [sqDart']
    have hfst : (mkGridDart' ((⟨i.1, by omega⟩ : Fin m), (⟨j.1 + 1, by omega⟩ : Fin n)) 3
        (by simp [gridAvail', gridMaskBit])).symm.fst = (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) := by
      simp [mkGridDart']
    refine mkGridDart'_congr hfst ?_ _ _
    rw [gridDartDir'_symm, gridDartDir'_mkGridDart', hfst]; dsimp only [gridAvail']
    rw [show decide (i.1 + 1 < m) = true by simp; omega,
      show decide (j.1 + 1 < n) = true by simp; omega]
    exact (gridDir_props.2.2 _ _).2.2.2

private lemma mem_sqOrbit' {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1))
    {d : (rectGridGraph m n).Dart}
    (hd : (gridRotationScheme m n).facePerm.SameCycle (sqDart' i j 0) d) :
    ∃ r : Fin 4, d = sqDart' i j r := by
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  clear hd
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hr, facePerm_sqDarts']⟩

private lemma isPlanarMap_gridRotationScheme {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (rectGridGraph m n).IsPlanarMap (gridRotationScheme m n) := by
  classical
  let G := rectGridGraph m n; let R := gridRotationScheme m n
  have _ : NeZero m := ⟨by omega⟩
  have _ : NeZero n := ⟨by omega⟩
  have hconn : G.Connected := connected_rectGridGraph (m := m) (n := n)
  let outDart : G.Dart :=
    mkGridDart' (⟨1, by omega⟩, ⟨0, by omega⟩) 2 (by simp [gridAvail', gridMaskBit])
  have hne : G.edgeSet.Nonempty := ⟨outDart.edge, outDart.edge_mem⟩
  let Q := Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)
  let _ : Fintype Q := Fintype.ofFinite Q
  let embedFace : Option (Fin (m - 1) × Fin (n - 1)) → Q
    | none => Quotient.mk _ outDart | some (i, j) => Quotient.mk _ (sqDart' i j 0)
  have hdir : ∀ i j r, gridDartDir' (sqDart' (m := m) (n := n) i j r) = r :=
    fun i j r ↦ by fin_cases r <;> exact gridDartDir'_mkGridDart' _ _ _
  have hnot_out_sq : ∀ i j, ¬ R.facePerm.SameCycle (sqDart' i j 0) outDart := by
    intro i j hsc; obtain ⟨r, hr⟩ := mem_sqOrbit' i j hsc
    fin_cases r
    · have h := congrArg gridDartDir' hr; rw [gridDartDir'_mkGridDart', hdir] at h; cases h
    · have h := congrArg gridDartDir' hr; rw [gridDartDir'_mkGridDart', hdir] at h; cases h
    · have h := congrArg (fun d : G.Dart ↦ d.fst.2.1) hr
      simp only [outDart, sqDart', mkGridDart'_fst] at h; omega
    · have h := congrArg gridDartDir' hr; rw [gridDartDir'_mkGridDart', hdir] at h; cases h
  have hinj : Function.Injective embedFace := by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) heq
    · rfl
    · exact (hnot_out_sq i₂ j₂ (Quotient.exact heq).symm).elim
    · exact (hnot_out_sq i₁ j₁ (Quotient.exact heq)).elim
    · obtain ⟨r, hr⟩ := mem_sqOrbit' i₂ j₂ (Quotient.exact heq).symm
      have hdr : r = 0 := by
        have h := congrArg gridDartDir' hr
        rwa [hdir, hdir, eq_comm] at h
      subst hdr
      have hfst := congrArg (fun d : G.Dart ↦ d.fst) hr
      have hi : i₁ = i₂ := Fin.ext (by simpa [sqDart', mkGridDart'] using congrArg Prod.fst hfst)
      have hj : j₁ = j₂ := Fin.ext (by simpa [sqDart', mkGridDart'] using congrArg Prod.snd hfst)
      rw [hi, hj]
  have hF_ge : (m - 1) * (n - 1) + 1 ≤ permOrbitCount R.facePerm := by
    rw [permOrbitCount_def, Nat.card_eq_fintype_card]
    simpa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective embedFace hinj
  have hle_two := (R.eulerChar_le_and_even).1
  rw [compCount_eq_one_of_connected hconn] at hle_two
  rw [isPlanarMap_iff, compCount_eq_one_of_connected hconn]
  refine le_antisymm hle_two ?_
  have hm_sub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hn_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hV_z : (Nat.card (Fin m × Fin n) : ℤ) = (m : ℤ) * (n : ℤ) := by
    have hV : Nat.card (Fin m × Fin n) = m * n := by simp
    exact_mod_cast hV
  have hE_z : (Nat.card G.edgeSet : ℤ) =
      ((m : ℤ) - 1) * (n : ℤ) + (m : ℤ) * ((n : ℤ) - 1) := by
    rw [card_edgeSet_rectGridGraph']; push_cast; rw [hm_sub, hn_sub]
  have hF_z : ((m : ℤ) - 1) * ((n : ℤ) - 1) + 1 ≤ (permOrbitCount R.facePerm : ℤ) := by
    have hF' : (((m - 1) * (n - 1) + 1 : ℕ) : ℤ) ≤ (permOrbitCount R.facePerm : ℤ) := by
      exact_mod_cast hF_ge
    push_cast at hF'; rwa [hm_sub, hn_sub] at hF'
  have halg : (m : ℤ) * (n : ℤ) - (((m : ℤ) - 1) * (n : ℤ) + (m : ℤ) * ((n : ℤ) - 1)) +
      (((m : ℤ) - 1) * ((n : ℤ) - 1) + 1) = 2 := by ring
  calc (2 : ℤ) * 1
      = (m : ℤ) * (n : ℤ) - (((m : ℤ) - 1) * (n : ℤ) + (m : ℤ) * ((n : ℤ) - 1)) +
          (((m : ℤ) - 1) * ((n : ℤ) - 1) + 1) := halg.symm
    _ ≤ (Nat.card (Fin m × Fin n) : ℤ) - (Nat.card G.edgeSet : ℤ) +
          (permOrbitCount R.facePerm : ℤ) := by rw [hV_z, hE_z]; omega
    _ = R.eulerChar := by
        change _ = (Nat.card (Fin m × Fin n) : ℤ) - (Nat.card G.edgeSet : ℤ) +
          ((permOrbitCount R.facePerm + isoCount G : ℕ) : ℤ)
        rw [isoCount_eq_zero_of_connected_of_edgeSet_nonempty hconn hne, add_zero]

end GridPlanarMap

/-- Every finite topologically planar simple graph admits a combinatorial genus-`0` planar rotation
scheme `R : G.RotationScheme`. -/
theorem exists_isPlanarMap_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) : ∃ R : G.RotationScheme, G.IsPlanarMap R := by
  obtain ⟨N, hmin⟩ := hplan.exists_isMinor_rectGridGraph
  let M := max N 2
  let f : Fin N × Fin N → Fin M × Fin M :=
    fun u ↦ (Fin.castLE (le_max_left N 2) u.1, Fin.castLE (le_max_left N 2) u.2)
  have hfinj : Function.Injective f := fun u v huv ↦ Prod.ext
    (Fin.castLE_injective (le_max_left N 2) (Prod.mk.inj huv).1)
    (Fin.castLE_injective (le_max_left N 2) (Prod.mk.inj huv).2)
  have hfadj : ∀ ⦃u v : Fin N × Fin N⦄,
      (Combinatorics.Grid.rectGridGraph N N).Adj u v →
      (Combinatorics.Grid.rectGridGraph M M).Adj (f u) (f v) := fun u v huv ↦ by
    rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def] at huv ⊢
    exact huv
  exact (isPlanarMap_gridRotationScheme (le_max_right N 2) (le_max_right N 2)).exists_of_isMinor
    (hmin.trans (IsMinor.of_injective_of_adj hfinj hfadj))

/-- Topological planarity is equivalent to the existence of a genus-`0` planar rotation scheme on
any finite connected simple graph with at least one edge. -/
theorem isTopologicallyPlanar_iff_exists_isPlanarMap [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) :
    G.IsTopologicallyPlanar ↔ ∃ R : G.RotationScheme, G.IsPlanarMap R := by
  refine ⟨exists_isPlanarMap_of_isTopologicallyPlanar, fun ⟨R, hR⟩ ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ρ : Equiv.Perm G.Dart := R.rot⁻¹; let α : Equiv.Perm G.Dart := dartSymmPerm G
  have hd : Nonempty G.Dart := nonempty_dart_of_edgeSet_nonempty hne
  have hrot_same : ∀ d₁ d₂ : G.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    intro d₁ d₂; rw [Equiv.Perm.sameCycle_inv]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ R.sameCycle_of_fst_eq h⟩
    have hpow : ∀ z : ℤ, ((R.rot ^ z) d₁).fst = d₁.fst := fun z ↦ by
      induction z using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, R.fst_rot, ih]
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def, R.fst_rot_symm, ih]
    exact (hpow k).symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hk)
  have hV : TauCeti.orbitCount ρ = Nat.card V := by
    let φ : Quotient (Equiv.Perm.SameCycle.setoid ρ) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ h ↦ (hrot_same d₁ d₂).mp h
    have hbij : Function.Bijective φ :=
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
          Quotient.sound ((hrot_same d₁ d₂).mpr h)) h,
       fun v ↦ let ⟨d, hd'⟩ := dartFst_surjective_of_connected_edge hconn hd v
         ⟨Quotient.mk _ d, hd'⟩⟩
    rw [TauCeti.orbitCount_def]; exact Nat.card_congr (Equiv.ofBijective φ hbij)
  have hE : TauCeti.involutionEdgeCount α = Nat.card G.edgeSet := by
    have h1 := TauCeti.two_mul_involutionEdgeCount_of_isPerfectMatching
      (TauCeti.isPerfectMatching_iff.mpr ⟨Dart.symm_involutive, Dart.symm_ne⟩ :
        TauCeti.IsPerfectMatching α)
    rw [G.dart_card_eq_twice_card_edges] at h1
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]; omega
  have hF : TauCeti.orbitCount (α * ρ) = permOrbitCount R.facePerm := by
    have hinv : (R.facePerm)⁻¹ = α * ρ := by
      apply Equiv.ext; intro d
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply, RotationScheme.facePerm_apply]
      change d = R.rot (R.rot⁻¹ d).symm.symm
      simp [Dart.symm_symm]
    rw [← hinv, TauCeti.orbitCount_def, permOrbitCount_def]
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.map' id fun _ _ h ↦ Equiv.Perm.sameCycle_inv.mp h)
      ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
        (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h))) hq,
       fun q ↦ Quotient.inductionOn q fun x ↦ ⟨⟦x⟧, rfl⟩⟩)
  have heul : TauCeti.dartEulerChar ρ α = 2 := by
    have hR' : (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
        ((permOrbitCount R.facePerm + isoCount G : ℕ) : ℤ) = 2 * (compCount G : ℤ) :=
      (isPlanarMap_iff R).mp hR
    rw [isoCount_eq_zero_of_connected_of_edgeSet_nonempty hconn hne, add_zero,
      compCount_eq_one_of_connected hconn] at hR'
    rw [TauCeti.dartEulerChar_def, hV, hE, hF]; omega
  exact isTopologicallyPlanar_of_dartEulerChar_eq_two hconn hd ρ α (fun _ ↦ rfl) hrot_same heul

/-- Every finite connected simple graph with at least one edge admitting a combinatorial genus-`0`
planar map `R : G.RotationScheme` is topologically planar in `ℂ`. -/
theorem isTopologicallyPlanar_of_isPlanarMap [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_exists_isPlanarMap hconn hne).mpr ⟨R, hR⟩

end PlanarityBridge

/-! ### 2. Cubic Biconnected Graph Basics -/

section CubicBasics

variable {V : Type*}

/-- Handshaking identity for finite cubic graphs: `3 |V| = 2 |E|`. -/
theorem three_mul_card_verts_eq_two_mul_card_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3) :
    3 * Fintype.card V = 2 * Nat.card G.edgeSet := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by simp [hcub.degree_eq, mul_comm]
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]; omega

/-- Every finite cubic graph has an even number of vertices. -/
theorem even_card_verts_of_cubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have h := three_mul_card_verts_eq_two_mul_card_edges hcub
  rcases Nat.even_or_odd (Fintype.card V) with hev | ⟨k, hk⟩
  · exact hev
  · omega

/-- In a nonempty finite cubic graph, the vertex count is at least `4`. -/
theorem four_le_card_verts_of_nonempty_cubic [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3) : 4 ≤ Fintype.card V := by
  have hlt := G.degree_lt_card_verts ‹Nonempty V›.some; rw [hcub.degree_eq] at hlt; omega

/-- Every `2`-vertex-connected graph is connected. -/
theorem connected_of_twoConnected {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) :
    G.Connected := h2.connected (by decide)

/-- Every `2`-vertex-connected graph has a nonempty edge set. -/
theorem edgeSet_nonempty_of_twoConnected {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) :
    G.edgeSet.Nonempty := by
  obtain ⟨hconn, hnt⟩ := isVertexConnected_one.mp (h2.anti (by decide))
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn.preconnected u v
  cases p with | nil => exact (huv rfl).elim | @cons _ w _ hadj _ => exact ⟨s(u, w), hadj⟩

/-- In a finite `2`-vertex-connected cubic graph with `|V| = 2n`, we have `2 ≤ n`. -/
theorem two_le_half_card_of_twoConnected_cubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {n : ℕ}
    (hV : Fintype.card V = 2 * n) : 2 ≤ n := by
  have _ : Nonempty V := h2.nonempty; have := four_le_card_verts_of_nonempty_cubic hcub; omega

/-- A finite cubic graph with `|V| = 2n` has `3n` edges. -/
theorem card_edgeSet_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Nat.card G.edgeSet = 3 * n := by
  have := three_mul_card_verts_eq_two_mul_card_edges hcub; omega

/-- A finite cubic graph with `|V| = 2n` has `6n` darts. -/
theorem card_dart_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Nat.card G.Dart = 6 * n := by
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_sum_degrees]
  have : ∑ v : V, G.degree v = 3 * Fintype.card V := by simp [hcub.degree_eq, mul_comm]
  omega

/-- In a finite cubic graph with rotation scheme `R`, the outgoing darts at `d.fst` are pairwise
distinctly given by `d`, `R.rot d`, and `R.rot (R.rot d)`, and `(R.rot ^ 3) d = d`. -/
theorem outgoingDarts_cubic_orbit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (d : G.Dart) :
    d ≠ R.rot d ∧ d ≠ R.rot (R.rot d) ∧ R.rot d ≠ R.rot (R.rot d) ∧
      (R.rot ^ 3) d = d ∧
      {d' : G.Dart | d'.fst = d.fst} = {d, R.rot d, R.rot (R.rot d)} := by
  classical
  let S : Finset G.Dart := Finset.univ.filter (fun d' : G.Dart ↦ d'.fst = d.fst)
  have hScard : #S = 3 := by
    simpa [S, G.dart_fst_fiber_card_eq_degree d.fst] using hcub.degree_eq d.fst
  have hreach_nat : ∀ d' : G.Dart, d'.fst = d.fst → ∃ k : ℕ, (R.rot ^ k) d = d' :=
    fun d' hfst ↦ (R.sameCycle_of_fst_eq hfst.symm).exists_nat_pow_eq
  have hd_ne_rot : R.rot d ≠ d := fun hfix ↦ by
    have hconst : ∀ k : ℕ, (R.rot ^ k) d = d := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    have hle := Finset.card_le_card (s := S) (t := {d}) fun d' hd' ↦ by
      obtain ⟨k, rfl⟩ := hreach_nat d' (Finset.mem_filter.mp hd').2; simp [hconst k]
    simp [hScard] at hle
  have hrot2_ne_d : R.rot (R.rot d) ≠ d := fun h2 ↦ by
    have hmod2 : ∀ k : ℕ, (R.rot ^ k) d = d ∨ (R.rot ^ k) d = R.rot d := fun k ↦ by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.elim (fun hk ↦ Or.inr (congrArg R.rot hk))
          (fun hk ↦ Or.inl ((congrArg R.rot hk).trans h2))
    have hle := Finset.card_le_card (s := S) (t := {d, R.rot d}) fun d' hd' ↦ by
      obtain ⟨k, rfl⟩ := hreach_nat d' (Finset.mem_filter.mp hd').2
      rcases hmod2 k with hk | hk <;> simp [hk]
    have hpair : #{d, R.rot d} ≤ 2 := Finset.card_le_two; omega
  have hrot_ne_rot2 : R.rot d ≠ R.rot (R.rot d) := fun h ↦ hd_ne_rot.symm (R.rot.injective h)
  let T : Finset G.Dart := {d, R.rot d, R.rot (R.rot d)}
  have hT_sub : T ⊆ S := fun x hx ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact R.fst_rot d
    · exact (R.fst_rot (R.rot d)).trans (R.fst_rot d)
  have hT_card : #T = 3 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hd_ne_rot.symm, hrot2_ne_d.symm]),
      Finset.card_insert_of_notMem (by simp [hrot_ne_rot2]), Finset.card_singleton]
  have hTS : T = S := Finset.eq_of_subset_of_card_le hT_sub (by omega)
  have hrot3_mem : R.rot (R.rot (R.rot d)) ∈ T := by rw [hTS]; simp [S, R.fst_rot]
  have hrot3_eq : R.rot (R.rot (R.rot d)) = d := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hrot3_mem
    rcases hrot3_mem with h | h | h
    · exact h
    · exact (hrot2_ne_d (R.rot.injective h)).elim
    · exact (hd_ne_rot (R.rot.injective (R.rot.injective h))).elim
  exact ⟨hd_ne_rot.symm, hrot2_ne_d.symm, hrot_ne_rot2,
    by simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3_eq,
    Set.ext fun x ↦ by
      have hxS : x ∈ S ↔ x ∈ T := by rw [hTS]
      simpa [S, T] using hxS⟩

/-- In a finite cubic graph, `(R.rot ^ 3) d = d` for every rotation scheme `R` and dart `d`. -/
@[simp] theorem rot_cubed_eq_self_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (d : G.Dart) : (R.rot ^ 3) d = d :=
  (outgoingDarts_cubic_orbit hcub R d).2.2.2.1

/-- In a finite cubic graph, the set of outgoing darts at `v` equals `{d, R.rot d, R.rot (R.rot d)}`
for any dart `d` with `d.fst = v`. -/
theorem outgoingDarts_eq_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) {d : G.Dart} {v : V}
    (hv : d.fst = v) : {d' : G.Dart | d'.fst = v} = {d, R.rot d, R.rot (R.rot d)} := by
  subst hv; exact (outgoingDarts_cubic_orbit hcub R d).2.2.2.2

end CubicBasics

/-! ### 3. Faces of a Planar Map `R : G.RotationScheme` -/

section PlanarMapFaces

variable {V : Type*}

/-- A face of a combinatorial rotation scheme `R`, defined as a cycle of `R.facePerm`. -/
def Face {G : SimpleGraph V} (R : G.RotationScheme) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

/-- Finiteness of `Face R` on a finite vertex type. -/
instance instFiniteFace [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) :
    Finite (Face R) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  unfold Face; infer_instance

/-- The face traversed by a dart `d` in `R`. -/
def faceOf {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) : Face R :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d
lemma faceOf_def {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceOf R d = Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d := rfl
theorem faceOf_surjective {G : SimpleGraph V} (R : G.RotationScheme) :
    Function.Surjective (faceOf R) := Quotient.mk_surjective

@[grind =] theorem faceOf_facePerm {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceOf R (R.facePerm d) = faceOf R d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl R.facePerm d))
@[simp] theorem faceOf_rot_symm {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceOf R (R.rot d.symm) = faceOf R d := faceOf_facePerm R d
@[simp, grind =] theorem faceOf_eq_iff {G : SimpleGraph V} {R : G.RotationScheme} {d₁ d₂ : G.Dart} :
    faceOf R d₁ = faceOf R d₂ ↔ R.facePerm.SameCycle d₁ d₂ :=
  ⟨Quotient.exact, @Quotient.sound _ (Equiv.Perm.SameCycle.setoid R.facePerm) d₁ d₂⟩

/-- The set of vertices incident to a face `f : Face R`. -/
def faceVertSet {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) : Set V :=
  {v : V | ∃ d : G.Dart, faceOf R d = f ∧ d.fst = v}
lemma faceVertSet_def {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) :
    faceVertSet R f = {v : V | ∃ d : G.Dart, faceOf R d = f ∧ d.fst = v} := rfl
@[simp, grind =] theorem mem_faceVertSet_iff {G : SimpleGraph V} {R : G.RotationScheme}
    {f : Face R} {v : V} : v ∈ faceVertSet R f ↔ ∃ d : G.Dart, faceOf R d = f ∧ d.fst = v := Iff.rfl

/-- On a finite graph, the darts of `faceOf R d` are `(R.facePerm ^ k) d` for `k < R.faceLen d`. -/
theorem mem_faceOrbit_iff_exists_lt_faceLen [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d d' : G.Dart) :
    faceOf R d' = faceOf R d ↔ ∃ k < R.faceLen d, (R.facePerm ^ k) d = d' := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have hpos : 0 < R.faceLen d := R.faceLen_pos hfin
  rw [faceOf_eq_iff]
  refine ⟨fun hsc ↦ ?_, fun ⟨k, _, hk⟩ ↦ hk ▸ Equiv.Perm.SameCycle.symm ⟨(k : ℤ), by simp⟩⟩
  obtain ⟨m, rfl⟩ := hsc.symm.exists_nat_pow_eq
  exact ⟨m % R.faceLen d, Nat.mod_lt m hpos, R.pow_facePerm_mod_faceLen hfin m⟩

/-- On a finite graph, `v ∈ faceVertSet R f` iff `v ∈ R.faceWalk d` whenever `faceOf R d = f`. -/
theorem mem_faceVertSet_iff_mem_faceWalk [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d : G.Dart} {f : Face R} (hf : faceOf R d = f) (v : V) :
    v ∈ faceVertSet R f ↔ v ∈ R.faceWalk d := by
  subst hf; rw [mem_faceVertSet_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨d', hd', rfl⟩
    obtain ⟨k, hk, rfl⟩ := (mem_faceOrbit_iff_exists_lt_faceLen R d d').mp hd'
    have hk' : k < (R.faceWalk d).length := by rwa [R.length_faceWalk]
    exact ⟨k, hk', R.getElem_faceWalk d hk'⟩
  · rintro ⟨k, hk', hget⟩
    have hk : k < R.faceLen d := by rwa [← R.length_faceWalk]
    refine ⟨(R.facePerm ^ k) d, (mem_faceOrbit_iff_exists_lt_faceLen R d _).mpr ⟨k, hk, rfl⟩, ?_⟩
    rw [← hget]; exact (R.getElem_faceWalk d hk').symm

/-- Canonical map sending each dart on a face `f` to its tail vertex in `faceVertSet R f`. -/
def faceDartToVert {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R)
    (d : {d' : G.Dart // faceOf R d' = f}) : faceVertSet R f := ⟨d.1.fst, d.1, d.2, rfl⟩
@[simp] theorem coe_faceDartToVert {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R)
    (d : {d' : G.Dart // faceOf R d' = f}) : (faceDartToVert R f d : V) = d.1.fst := rfl

/-- In any finite `2`-vertex-connected genus-`0` planar map `(G, R)`, `faceDartToVert R f` is
bijective. -/
theorem bijective_faceDartToVert [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (h2 : G.IsVertexConnected 2) (hR : G.IsPlanarMap R) (f : Face R) :
    Function.Bijective (faceDartToVert R f) := by
  obtain ⟨d₀, rfl⟩ := faceOf_surjective R f
  obtain ⟨hnd, _⟩ := hR.faceWalk_nodup_of_twoConnected h2 d₀
  refine ⟨fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq ↦ ?_, fun ⟨v, d', hd', hv⟩ ↦ ⟨⟨d', hd'⟩, Subtype.ext hv⟩⟩
  have hfst : d₁.fst = d₂.fst := congrArg Subtype.val heq
  obtain ⟨k₁, hk₁, rfl⟩ := (mem_faceOrbit_iff_exists_lt_faceLen R d₀ d₁).mp hd₁
  obtain ⟨k₂, hk₂, rfl⟩ := (mem_faceOrbit_iff_exists_lt_faceLen R d₀ d₂).mp hd₂
  have hk₁' : k₁ < (R.faceWalk d₀).length := by rwa [R.length_faceWalk]
  have hk₂' : k₂ < (R.faceWalk d₀).length := by rwa [R.length_faceWalk]
  have hget : (R.faceWalk d₀)[k₁]'hk₁' = (R.faceWalk d₀)[k₂]'hk₂' := by
    rw [R.getElem_faceWalk d₀ hk₁', R.getElem_faceWalk d₀ hk₂', hfst]
  obtain rfl : k₁ = k₂ := hnd.getElem_inj_iff.mp hget; rfl

/-- In a finite `2`-vertex-connected planar map, distinct darts on the same face have distinct
source vertices. -/
theorem dart_eq_of_faceOf_eq_of_fst_eq [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (h2 : G.IsVertexConnected 2) (hR : G.IsPlanarMap R) {d₁ d₂ : G.Dart}
    (hface : faceOf R d₁ = faceOf R d₂) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ :=
  congrArg Subtype.val <| (bijective_faceDartToVert h2 hR (faceOf R d₁)).1
    (a₁ := ⟨d₁, rfl⟩) (a₂ := ⟨d₂, hface.symm⟩) (Subtype.ext hfst)

/-- In a finite `2`-vertex-connected planar map, `d` and `d.symm` bound distinct faces. -/
theorem faceOf_ne_faceOf_symm [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (h2 : G.IsVertexConnected 2) (hR : G.IsPlanarMap R) (d : G.Dart) :
    faceOf R d ≠ faceOf R d.symm := fun heq ↦ by
  have hface : faceOf R (R.rot d) = faceOf R d := by
    simpa [RotationScheme.facePerm_apply, heq.symm] using faceOf_facePerm R d.symm
  exact R.rot_ne_self_of_twoConnected h2 d
    (dart_eq_of_faceOf_eq_of_fst_eq h2 hR hface (R.fst_rot d))

/-- In a finite `2`-vertex-connected cubic planar map, the three faces at `d`, `R.rot d`,
`R.rot (R.rot d)` are pairwise distinct. -/
theorem three_faces_at_dart_distinct [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (d : G.Dart) :
    faceOf R d ≠ faceOf R (R.rot d) ∧ faceOf R d ≠ faceOf R (R.rot (R.rot d)) ∧
      faceOf R (R.rot d) ≠ faceOf R (R.rot (R.rot d)) := by
  obtain ⟨hne1, hne2, hne3, _, _⟩ := outgoingDarts_cubic_orbit hcub R d
  exact ⟨fun h ↦ hne1 (dart_eq_of_faceOf_eq_of_fst_eq h2 hR h (R.fst_rot d).symm),
    fun h ↦ hne2 (dart_eq_of_faceOf_eq_of_fst_eq h2 hR h
      ((R.fst_rot (R.rot d)).trans (R.fst_rot d)).symm),
    fun h ↦ hne3 (dart_eq_of_faceOf_eq_of_fst_eq h2 hR h (R.fst_rot (R.rot d)).symm)⟩

/-- In a finite cubic graph, `v = d.fst` belongs to `faceVertSet R f` iff `f` is one of
`faceOf R d`, `faceOf R (R.rot d)`, or `faceOf R (R.rot (R.rot d))`. -/
theorem mem_faceVertSet_iff_three_faces [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) {d : G.Dart} {v : V}
    (hv : d.fst = v) (f : Face R) :
    v ∈ faceVertSet R f ↔
      f = faceOf R d ∨ f = faceOf R (R.rot d) ∨ f = faceOf R (R.rot (R.rot d)) := by
  subst hv; have hout := (outgoingDarts_cubic_orbit hcub R d).2.2.2.2; rw [mem_faceVertSet_iff]
  refine ⟨fun ⟨d', hf, hfst⟩ ↦ ?_, ?_⟩
  · subst hf; have hd' : d' ∈ ({d' : G.Dart | d'.fst = d.fst} : Set G.Dart) := hfst
    rw [hout] at hd'; rcases hd' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨d, rfl, rfl⟩
    · exact ⟨R.rot d, rfl, R.fst_rot d⟩
    · exact ⟨R.rot (R.rot d), rfl, (R.fst_rot (R.rot d)).trans (R.fst_rot d)⟩

/-- Every vertex of a finite `2`-vertex-connected cubic planar map belongs to `3` faces. -/
theorem card_faces_containing_vertex_eq_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (v : V) :
    Nat.card {f : Face R // v ∈ faceVertSet R f} = 3 := by
  classical
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
  let d : G.Dart := ⟨(v, w), hvw⟩
  obtain ⟨h12, h13, h23⟩ := three_faces_at_dart_distinct h2 hcub hR d
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  let _ : DecidableEq (Face R) := Classical.decEq (Face R)
  let S : Finset (Face R) := {faceOf R d, faceOf R (R.rot d), faceOf R (R.rot (R.rot d))}
  have hScard : #S = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have heqv : {f : Face R // v ∈ faceVertSet R f} ≃ S :=
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨f, by simpa [S] using (mem_faceVertSet_iff_three_faces hcub R rfl f).mp hf⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨f, (mem_faceVertSet_iff_three_faces hcub R (d := d) rfl f).mpr (by simpa [S] using hf)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

/-- The subtype `InternalFace R f_out` of internal faces relative to an external face `f_out`. -/
def InternalFace {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R) : Type _ :=
  {f : Face R // f ≠ f_out}
instance instFiniteInternalFace [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) : Finite (InternalFace R f_out) := by unfold InternalFace; infer_instance

/-- Euler face count on a finite `2`-vertex-connected cubic planar map with `|V| = 2n`:
`Nat.card (Face R) = n + 2`. -/
theorem card_face_eq_of_twoConnected_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Nat.card (Face R) = n + 2 := by
  have hconn := connected_of_twoConnected h2; have hne := edgeSet_nonempty_of_twoConnected h2
  have hE := card_edgeSet_of_cubic hcub hV
  have hVc : Nat.card V = 2 * n := by rw [Nat.card_eq_fintype_card, hV]
  have heul : (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
      ((permOrbitCount R.facePerm + isoCount G : ℕ) : ℤ) = 2 * (compCount G : ℤ) :=
    (isPlanarMap_iff R).mp hR
  rw [isoCount_eq_zero_of_connected_of_edgeSet_nonempty hconn hne, add_zero,
    compCount_eq_one_of_connected hconn, hVc, hE] at heul
  have hF : permOrbitCount R.facePerm = Nat.card (Face R) := rfl; rw [hF] at heul; omega

/-- Internal face count on a finite `2`-vertex-connected cubic planar map with `|V| = 2n`:
`Nat.card (InternalFace R f_out) = n + 1`. -/
theorem card_internalFace_eq_of_twoConnected_cubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) {n : ℕ}
    (hV : Fintype.card V = 2 * n) : Nat.card (InternalFace R f_out) = n + 1 := by
  classical
  have hF := card_face_eq_of_twoConnected_cubic h2 hcub hR hV
  let eqv : InternalFace R f_out ⊕ Unit ≃ Face R :=
    { toFun := fun x ↦ match x with | Sum.inl f => f.val | Sum.inr _ => f_out
      invFun := fun f ↦ if h : f = f_out then Sum.inr () else Sum.inl ⟨f, h⟩
      left_inv := by
        rintro (⟨f, hf⟩ | ⟨⟩)
        · dsimp only; split_ifs with h
          · exact (hf h).elim
          · rfl
        · dsimp only; split_ifs with h
          · rfl
          · exact (h rfl).elim
      right_inv := fun f ↦ by
        dsimp only; split_ifs with h
        · exact h.symm
        · rfl }
  have hsum := Nat.card_congr eqv
  rw [Nat.card_sum, Nat.card_unique (α := Unit), hF] at hsum; omega

end PlanarMapFaces

/-! ### 4. Tait Colorings, Cyclic Shift Classes `K(G)`, Spins, Heawood Vectors, and Main SLE -/

section TaitAndHeawood

variable {V : Type*}

/-- A Tait coloring of `G` is a proper `3`-edge coloring with palette `ZMod 3`. -/
def TaitColoring (G : SimpleGraph V) : Type _ :=
  {c : G.EdgeLabeling (ZMod 3) // G.IsProperEdgeColoring c}
instance instFiniteTaitColoring [Finite V] (G : SimpleGraph V) :
    Finite (TaitColoring G) := by unfold TaitColoring; infer_instance
@[ext] theorem TaitColoring.ext {G : SimpleGraph V} {c₁ c₂ : TaitColoring G}
    (h : ∀ e : G.edgeSet, c₁.val e = c₂.val e) : c₁ = c₂ := Subtype.ext (funext h)

/-- The number `χ'_3(G)` of Tait colorings of `G`. -/
noncomputable def taitColoringCount (G : SimpleGraph V) : ℕ := Nat.card (TaitColoring G)
lemma taitColoringCount_def (G : SimpleGraph V) :
    taitColoringCount G = Nat.card (TaitColoring G) := rfl

/-- Cyclic shift of a Tait coloring by `a : ZMod 3`, sending each edge color `c e` to `c e + a`. -/
def shiftTaitColoring {G : SimpleGraph V} (a : ZMod 3) (c : TaitColoring G) : TaitColoring G :=
  ⟨c.val.compRight (fun x ↦ x + a),
    c.prop.compRight_of_injective (fun _ _ h ↦ add_right_cancel h)⟩
@[simp, grind =] theorem shiftTaitColoring_apply {G : SimpleGraph V} (a : ZMod 3)
    (c : TaitColoring G) (e : G.edgeSet) : (shiftTaitColoring a c).val e = c.val e + a := rfl
@[simp] theorem shiftTaitColoring_zero {G : SimpleGraph V} (c : TaitColoring G) :
    shiftTaitColoring 0 c = c := by ext e; simp
@[simp] theorem shiftTaitColoring_add {G : SimpleGraph V} (a b : ZMod 3) (c : TaitColoring G) :
    shiftTaitColoring (a + b) c = shiftTaitColoring b (shiftTaitColoring a c) := by
  ext e; simp [add_assoc]

instance instAddActionZModThreeTaitColoring (G : SimpleGraph V) :
    AddAction (ZMod 3) (TaitColoring G) where
  vadd a c := shiftTaitColoring a c
  zero_vadd := shiftTaitColoring_zero
  add_vadd a b c := by
    change shiftTaitColoring (a + b) c = shiftTaitColoring a (shiftTaitColoring b c)
    rw [add_comm a b, shiftTaitColoring_add]

/-- On a graph with at least one edge, `shiftTaitColoring a c = c` iff `a = 0`. -/
@[simp] theorem shiftTaitColoring_eq_self_iff {G : SimpleGraph V} (hne : G.edgeSet.Nonempty)
    (a : ZMod 3) (c : TaitColoring G) : shiftTaitColoring a c = c ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ shiftTaitColoring_zero c⟩
  obtain ⟨e, he⟩ := hne
  have heq : c.val ⟨e, he⟩ + a = c.val ⟨e, he⟩ + 0 := by
    simpa using congrArg (fun t : TaitColoring G ↦ t.val ⟨e, he⟩) h
  exact add_left_cancel heq

/-- Injectivity of `a ↦ shiftTaitColoring a c` when `G.edgeSet.Nonempty`. -/
theorem shiftTaitColoring_injective_of_edgeSet_nonempty {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) (c : TaitColoring G) :
    Function.Injective (fun a : ZMod 3 ↦ shiftTaitColoring a c) := fun a b hab ↦ by
  obtain ⟨e, he⟩ := hne
  exact add_left_cancel (congrArg (fun t : TaitColoring G ↦ t.val ⟨e, he⟩) hab)

/-- Equivalence relation on `TaitColoring G` modulo cyclic color shifts in `ZMod 3`. -/
def taitShiftSetoid (G : SimpleGraph V) : Setoid (TaitColoring G) where
  r c₁ c₂ := ∃ a : ZMod 3, shiftTaitColoring a c₁ = c₂
  iseqv :=
    { refl := fun c ↦ ⟨0, shiftTaitColoring_zero c⟩
      symm := by rintro c₁ c₂ ⟨a, rfl⟩; exact ⟨-a, by ext e; simp⟩
      trans := by rintro c₁ c₂ c₃ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, shiftTaitColoring_add a b c₁⟩ }
@[simp, grind =] theorem taitShiftSetoid_rel_iff {G : SimpleGraph V} {c₁ c₂ : TaitColoring G} :
    (taitShiftSetoid G).r c₁ c₂ ↔ ∃ a : ZMod 3, shiftTaitColoring a c₁ = c₂ := Iff.rfl

/-- The quotient `K(G)` of Tait colorings modulo cyclic color shifts in `ZMod 3`. -/
def TaitColoringClass (G : SimpleGraph V) : Type _ := Quotient (taitShiftSetoid G)
instance instFiniteTaitColoringClass [Finite V] (G : SimpleGraph V) :
    Finite (TaitColoringClass G) := by unfold TaitColoringClass; infer_instance

/-- Canonical projection from `TaitColoring G` to `TaitColoringClass G`. -/
def toTaitColoringClass {G : SimpleGraph V} (c : TaitColoring G) : TaitColoringClass G :=
  Quotient.mk (taitShiftSetoid G) c
@[simp] theorem toTaitColoringClass_shift {G : SimpleGraph V} (a : ZMod 3) (c : TaitColoring G) :
    toTaitColoringClass (shiftTaitColoring a c) = toTaitColoringClass c :=
  Quotient.sound ⟨-a, by ext e; simp⟩

/-- Every equivalence class `q ∈ K(G)` on a graph with at least one edge consists of `3` Tait
colorings. -/
theorem three_element_taitColoringClass {G : SimpleGraph V} (hne : G.edgeSet.Nonempty)
    (q : TaitColoringClass G) :
    Nat.card {c : TaitColoring G // toTaitColoringClass c = q} = 3 := by
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep q
  have hq : toTaitColoringClass c₀ = q := hc₀
  subst hq
  let φ : ZMod 3 → {c : TaitColoring G // toTaitColoringClass c = toTaitColoringClass c₀} :=
    fun a ↦ ⟨shiftTaitColoring a c₀, toTaitColoringClass_shift a c₀⟩
  have hbij : Function.Bijective φ :=
    ⟨fun a b hab ↦
       shiftTaitColoring_injective_of_edgeSet_nonempty hne c₀ (congrArg Subtype.val hab),
     fun ⟨c, hc⟩ ↦ by
       obtain ⟨a, rfl⟩ := (taitShiftSetoid G).symm (Quotient.exact hc); exact ⟨a, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, ZMod.card]

/-- On any finite graph with at least one edge, `χ'_3(G) = 3 |K(G)|`. -/
theorem taitColoringCount_eq_three_mul_card_classes [Finite V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) : taitColoringCount G = 3 * Nat.card (TaitColoringClass G) := by
  classical
  rw [taitColoringCount_def]
  let p : TaitColoring G → TaitColoringClass G := toTaitColoringClass
  let _ : Fintype (TaitColoringClass G) := Fintype.ofFinite (TaitColoringClass G)
  let _ : ∀ q, Fintype {c : TaitColoring G // p c = q} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (TaitColoring G) := Fintype.ofFinite (TaitColoring G)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv p).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ q : TaitColoringClass G, Fintype.card {c : TaitColoring G // p c = q} = 3 :=
    fun q ↦ (Nat.card_eq_fintype_card).symm.trans (three_element_taitColoringClass hne q)
  simp [hfib, Nat.card_eq_fintype_card, mul_comm]

/-! #### Spins, Proper Faces, and Heawood Vectors -/

/-- A vertex assignment `σ : V → ZMod 3` is a spin vector if every vertex spin is nonzero. -/
def IsSpinVector (σ : V → ZMod 3) : Prop := ∀ v : V, σ v ≠ 0
lemma isSpinVector_def (σ : V → ZMod 3) : IsSpinVector σ ↔ ∀ v : V, σ v ≠ 0 := Iff.rfl
@[simp, grind =] theorem isSpinVector_iff {σ : V → ZMod 3} :
    IsSpinVector σ ↔ ∀ v : V, σ v ≠ 0 := Iff.rfl

private lemma zmod_three_ne_zero_iff : ∀ x : ZMod 3, x ≠ 0 ↔ x = 1 ∨ x = -1 := by decide

/-- A spin vector takes values in `{1, -1} ⊆ ZMod 3` at every vertex. -/
theorem isSpinVector_iff_one_or_neg_one {σ : V → ZMod 3} :
    IsSpinVector σ ↔ ∀ v : V, σ v = 1 ∨ σ v = -1 := by
  simp_rw [isSpinVector_iff, zmod_three_ne_zero_iff]

/-- Sum of vertex values `σ v` over the vertices incident to a face `f : Face R`. -/
noncomputable def faceSpinSum {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) (f : Face R) : ZMod 3 := by
  classical exact (Finset.univ.filter (· ∈ faceVertSet R f)).sum σ

lemma faceSpinSum_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) (f : Face R) [DecidablePred (· ∈ faceVertSet R f)] :
    faceSpinSum R σ f = (Finset.univ.filter (· ∈ faceVertSet R f)).sum σ := by
  unfold faceSpinSum; congr 1; ext v; simp

@[simp] theorem faceSpinSum_zero {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f : Face R) : faceSpinSum R (0 : V → ZMod 3) f = 0 := by classical simp [faceSpinSum]
@[simp] theorem faceSpinSum_add {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ₁ σ₂ : V → ZMod 3) (f : Face R) :
    faceSpinSum R (σ₁ + σ₂) f = faceSpinSum R σ₁ f + faceSpinSum R σ₂ f := by
  classical simp [faceSpinSum, Finset.sum_add_distrib]
@[simp] theorem faceSpinSum_neg {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) (f : Face R) : faceSpinSum R (-σ) f = -faceSpinSum R σ f := by
  classical simp [faceSpinSum, Finset.sum_neg_distrib]
@[simp] theorem faceSpinSum_smul {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (a : ZMod 3) (σ : V → ZMod 3) (f : Face R) :
    faceSpinSum R (a • σ) f = a * faceSpinSum R σ f := by
  classical simp [faceSpinSum, Finset.mul_sum]

/-- Evaluation of `faceSpinSum` when `faceVertSet R f` is given by a `Finset V`. -/
theorem faceSpinSum_eq_sum_of_faceVertSet_eq {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (σ : V → ZMod 3) (f : Face R) (s : Finset V)
    (hs : faceVertSet R f = (s : Set V)) : faceSpinSum R σ f = s.sum σ := by
  classical unfold faceSpinSum; congr 1; ext v; simp [hs]

/-- On a `2`-vertex-connected planar map, `faceSpinSum R σ (faceOf R d)` equals
`((R.faceWalk d).map σ).sum`. -/
theorem faceSpinSum_eq_faceWalk_sum [Fintype V] {G : SimpleGraph V} {R : G.RotationScheme}
    (h2 : G.IsVertexConnected 2) (hR : G.IsPlanarMap R) (σ : V → ZMod 3) (d : G.Dart) :
    faceSpinSum R σ (faceOf R d) = ((R.faceWalk d).map σ).sum := by
  classical
  obtain ⟨hnd, _⟩ := hR.faceWalk_nodup_of_twoConnected h2 d
  have hset : faceVertSet R (faceOf R d) = ((R.faceWalk d).toFinset : Set V) := by
    ext v; simp [mem_faceVertSet_iff_mem_faceWalk R rfl v]
  rw [faceSpinSum_eq_sum_of_faceVertSet_eq R σ (faceOf R d) (R.faceWalk d).toFinset hset,
    List.sum_toFinset _ hnd]

/-- A spin assignment `σ : V → ZMod 3` is proper for a face `f` if `faceSpinSum R σ f = 0`. -/
def IsProperForFace {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) (f : Face R) : Prop := faceSpinSum R σ f = 0
lemma isProperForFace_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) (f : Face R) : IsProperForFace R σ f ↔ faceSpinSum R σ f = 0 := Iff.rfl
@[simp, grind =] theorem isProperForFace_iff {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {σ : V → ZMod 3} {f : Face R} : IsProperForFace R σ f ↔ faceSpinSum R σ f = 0 := Iff.rfl

/-- A Heawood vector on `(G, R)` is a spin vector proper for every face of `R`. -/
def IsHeawoodVector {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) : Prop := IsSpinVector σ ∧ ∀ f : Face R, IsProperForFace R σ f
lemma isHeawoodVector_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (σ : V → ZMod 3) :
    IsHeawoodVector R σ ↔ IsSpinVector σ ∧ ∀ f : Face R, IsProperForFace R σ f := Iff.rfl
@[simp, grind =] theorem isHeawoodVector_iff {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {σ : V → ZMod 3} :
    IsHeawoodVector R σ ↔ IsSpinVector σ ∧ ∀ f : Face R, IsProperForFace R σ f := Iff.rfl

/-- Negating a Heawood vector yields a Heawood vector. -/
theorem IsHeawoodVector.neg {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {σ : V → ZMod 3} (hσ : IsHeawoodVector R σ) : IsHeawoodVector R (-σ) :=
  ⟨fun v ↦ neg_ne_zero.mpr (hσ.1 v),
    fun f ↦ by rw [isProperForFace_iff, faceSpinSum_neg, hσ.2 f, neg_zero]⟩

/-- The subtype of Heawood vectors on `(G, R)`. -/
def HeawoodVector {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme) : Type _ :=
  {σ : V → ZMod 3 // IsHeawoodVector R σ}
instance instFiniteHeawoodVector [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme) :
    Finite (HeawoodVector R) := by unfold HeawoodVector; infer_instance

/-- On a finite `2`-vertex-connected cubic planar map, the sum of `faceSpinSum R σ f` over all
faces `f : Face R` vanishes in `ZMod 3`. -/
theorem sum_faceSpinSum_eq_zero_of_twoConnected_cubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (σ : V → ZMod 3) [Fintype (Face R)] :
    ∑ f : Face R, faceSpinSum R σ f = 0 := by
  classical
  have hswap : ∑ f : Face R, faceSpinSum R σ f =
      ∑ v : V, #{f : Face R | v ∈ faceVertSet R f} • σ v := by
    unfold faceSpinSum; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]
  rw [hswap]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hcard3 : #{f : Face R | v ∈ faceVertSet R f} = 3 := by
    have hnat := card_faces_containing_vertex_eq_three h2 hcub hR v
    rw [Nat.card_eq_fintype_card] at hnat
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f, by simpa using hf⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f, by simpa using hf⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).symm.trans hnat
  rw [hcard3, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

/-- On a finite `2`-vertex-connected cubic planar map, `σ` is proper for all faces iff it is proper
for all internal faces `f : InternalFace R f_out`. -/
theorem forall_isProperForFace_iff_internal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (σ : V → ZMod 3) :
    (∀ f : Face R, IsProperForFace R σ f) ↔
      (∀ f : InternalFace R f_out, IsProperForFace R σ f.val) := by
  classical
  refine ⟨fun h f ↦ h f.val, fun hin f ↦ ?_⟩
  by_cases hf : f = f_out
  · subst hf
    let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
    let _ : DecidableEq (Face R) := Classical.decEq (Face R)
    have htot := sum_faceSpinSum_eq_zero_of_twoConnected_cubic h2 hcub hR σ
    rw [← Finset.add_sum_erase Finset.univ (fun g ↦ faceSpinSum R σ g) (Finset.mem_univ f)] at htot
    have herase : ∑ g ∈ Finset.univ.erase f, faceSpinSum R σ g = 0 :=
      Finset.sum_eq_zero fun g hg ↦ hin ⟨g, (Finset.mem_erase.mp hg).1⟩
    rwa [herase, add_zero] at htot
  · exact hin ⟨f, hf⟩

/-! #### Main SLE, Linear Combinations, Supports, Dependent Variables, and Defining Sets -/

/-- The linear map `mainSLEMap R f_out` of the main system of linear equations over `ZMod 3`. -/
noncomputable def mainSLEMap {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) : (V → ZMod 3) →ₗ[ZMod 3] (InternalFace R f_out → ZMod 3) where
  toFun σ f := faceSpinSum R σ f.val
  map_add' σ₁ σ₂ := by ext f; exact faceSpinSum_add R σ₁ σ₂ f.val
  map_smul' _ _ := by ext f; simp

@[simp, grind =] theorem mainSLEMap_apply {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (σ : V → ZMod 3) (f : InternalFace R f_out) :
    mainSLEMap R f_out σ f = faceSpinSum R σ f.val := rfl

/-- Membership in `ker (mainSLEMap R f_out)` means properness for every internal face. -/
theorem mem_ker_mainSLEMap_iff_internal {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (σ : V → ZMod 3) :
    σ ∈ LinearMap.ker (mainSLEMap R f_out) ↔
      ∀ f : InternalFace R f_out, IsProperForFace R σ f.val := by
  simp [LinearMap.mem_ker, funext_iff]

/-- On a finite `2`-vertex-connected cubic planar map, `σ ∈ ker (mainSLEMap R f_out)` iff `σ` is
proper for every face `f : Face R`. -/
theorem mem_ker_mainSLEMap_iff_forall_isProperForFace [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (σ : V → ZMod 3) :
    σ ∈ LinearMap.ker (mainSLEMap R f_out) ↔ ∀ f : Face R, IsProperForFace R σ f := by
  rw [mem_ker_mainSLEMap_iff_internal, forall_isProperForFace_iff_internal h2 hcub hR f_out σ]

/-- Coefficient at vertex `v` in the linear combination of equations weighted by `c`. -/
noncomputable def mainSLEComb {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) (v : V) : ZMod 3 := by
  classical
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  exact (Finset.univ.filter (fun f : InternalFace R f_out ↦ v ∈ faceVertSet R f.val)).sum c

/-- Unfolding of `mainSLEComb` under any `Fintype` instance on `InternalFace R f_out`. -/
theorem mainSLEComb_eq_sum {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) (v : V)
    [instF : Fintype (InternalFace R f_out)]
    [DecidablePred (fun f : InternalFace R f_out ↦ v ∈ faceVertSet R f.val)] :
    mainSLEComb R f_out c v =
      (Finset.univ.filter (fun f : InternalFace R f_out ↦ v ∈ faceVertSet R f.val)).sum c := by
  unfold mainSLEComb
  have hF : Fintype.ofFinite (InternalFace R f_out) = instF := Subsingleton.elim _ _
  rw [hF]; dsimp only
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f; simp

@[simp] theorem mainSLEComb_zero {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (v : V) : mainSLEComb R f_out 0 v = 0 := by classical simp [mainSLEComb]
@[simp] theorem mainSLEComb_add {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c₁ c₂ : InternalFace R f_out → ZMod 3) (v : V) :
    mainSLEComb R f_out (c₁ + c₂) v = mainSLEComb R f_out c₁ v + mainSLEComb R f_out c₂ v := by
  classical simp [mainSLEComb, Finset.sum_add_distrib]
@[simp] theorem mainSLEComb_smul {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (a : ZMod 3) (c : InternalFace R f_out → ZMod 3) (v : V) :
    mainSLEComb R f_out (a • c) v = a * mainSLEComb R f_out c v := by
  classical simp [mainSLEComb, Finset.mul_sum]

/-- Transpose duality between `mainSLEComb` and `mainSLEMap`. -/
theorem sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (f_out : Face R) (c : InternalFace R f_out → ZMod 3)
    (σ : V → ZMod 3) [Fintype (InternalFace R f_out)] :
    ∑ v : V, mainSLEComb R f_out c v * σ v =
      ∑ f : InternalFace R f_out, c f * mainSLEMap R f_out σ f := by
  classical
  simp_rw [mainSLEComb_eq_sum R f_out c, mainSLEMap_apply, faceSpinSum, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_comm

/-- Support of a linear combination `c` of equations in the main SLE. -/
def mainSLECombSupport {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) : Set V :=
  {v : V | mainSLEComb R f_out c v ≠ 0}
lemma mainSLECombSupport_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) :
    mainSLECombSupport R f_out c = {v : V | mainSLEComb R f_out c v ≠ 0} := rfl
@[simp, grind =] theorem mem_mainSLECombSupport_iff {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {f_out : Face R} {c : InternalFace R f_out → ZMod 3} {v : V} :
    v ∈ mainSLECombSupport R f_out c ↔ mainSLEComb R f_out c v ≠ 0 := Iff.rfl
@[simp] theorem mainSLECombSupport_zero {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) : mainSLECombSupport R f_out 0 = ∅ := by ext v; simp

/-- A vertex set `S ⊆ V` is a support of the main SLE if `S = mainSLECombSupport R f_out c`. -/
def IsMainSLESupport {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : Prop :=
  ∃ c : InternalFace R f_out → ZMod 3, S = mainSLECombSupport R f_out c
lemma isMainSLESupport_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : IsMainSLESupport R f_out S ↔
      ∃ c : InternalFace R f_out → ZMod 3, S = mainSLECombSupport R f_out c := Iff.rfl
@[simp, grind =] theorem isMainSLESupport_iff {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} : IsMainSLESupport R f_out S ↔
      ∃ c : InternalFace R f_out → ZMod 3, S = mainSLECombSupport R f_out c := Iff.rfl

/-- The coordinate functionals `{σ ↦ σ v}_{v ∈ S}` restricted to `ker (mainSLEMap R f_out)` are
linearly dependent over `ZMod 3`. -/
def IsMainSLEDependentVars {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : Prop :=
  ¬ LinearIndependent (ZMod 3)
      (fun v : S ↦ (LinearMap.proj v.1).comp (LinearMap.ker (mainSLEMap R f_out)).subtype)
lemma isMainSLEDependentVars_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : IsMainSLEDependentVars R f_out S ↔
      ¬ LinearIndependent (ZMod 3)
          (fun v : S ↦ (LinearMap.proj v.1).comp (LinearMap.ker (mainSLEMap R f_out)).subtype) :=
  Iff.rfl

/-- Linear-algebraic duality for the main SLE: variables in `S` are linearly dependent on
`ker (mainSLEMap R f_out)` iff `S` contains a nonempty equation-combination support. -/
theorem isMainSLEDependentVars_iff_exists_combSupport_subset {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (f_out : Face R) (S : Set V) :
    IsMainSLEDependentVars R f_out S ↔
      ∃ c : InternalFace R f_out → ZMod 3,
        (mainSLECombSupport R f_out c).Nonempty ∧ mainSLECombSupport R f_out c ⊆ S := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  let _ : DecidableEq (InternalFace R f_out) := Classical.decEq (InternalFace R f_out)
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype S := Fintype.ofFinite S
  let M := mainSLEMap R f_out
  let fam : S → Module.Dual (ZMod 3) (LinearMap.ker M) :=
    fun v ↦ (LinearMap.proj v.1).comp (LinearMap.ker M).subtype
  have hdep_iff : ¬ LinearIndependent (ZMod 3) fam ↔
      ∃ α : S → ZMod 3, α ≠ 0 ∧ ∑ v : S, α v • fam v = 0 := by
    rw [Fintype.linearIndependent_iff]; push Not
    exact ⟨fun ⟨α, hsum, v, hv⟩ ↦ ⟨α, fun h0 ↦ hv (congrFun h0 v), hsum⟩,
      fun ⟨α, hne, hsum⟩ ↦ ⟨α, hsum, by by_contra hall; push Not at hall; exact hne (funext hall)⟩⟩
  rw [isMainSLEDependentVars_def, hdep_iff]; constructor
  · rintro ⟨α, hα_ne, hα_zero⟩
    let w : V → ZMod 3 := fun v ↦ if hv : v ∈ S then α ⟨v, hv⟩ else 0
    let φ : Module.Dual (ZMod 3) (V → ZMod 3) :=
      { toFun := fun σ ↦ ∑ v : V, w v * σ v
        map_add' := fun σ₁ σ₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a σ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring }
    have hφ_ker : φ ∈ (LinearMap.ker M).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]; intro σ hσ
      have hval : (∑ v : S, α v • fam v) ⟨σ, hσ⟩ = 0 := by rw [hα_zero]; rfl
      rw [LinearMap.sum_apply] at hval
      have hval' : ∑ v : S, α v * σ v.1 = 0 := by simpa [fam] using hval
      change ∑ v : V, w v * σ v = 0; rw [← hval']
      have hsplit : ∑ v : V, w v * σ v = ∑ v ∈ Finset.univ.filter (· ∈ S), w v * σ v :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ by
          have hvS : v ∉ S := by simpa using hv
          simp [w, hvS]).symm
      rw [hsplit]
      refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩) (fun v hv ↦ ?_)
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).2; simp [w, hvS]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker M, LinearMap.mem_range] at hφ_ker
    obtain ⟨ψ, hψ⟩ := hφ_ker
    let c : InternalFace R f_out → ZMod 3 := fun f ↦ ψ (Pi.single f 1)
    have hψ_eq : ∀ y : InternalFace R f_out → ZMod 3,
        ψ y = ∑ f : InternalFace R f_out, c f * y f := fun y ↦ by
      have hy : y = ∑ f : InternalFace R f_out, y f • Pi.single f (1 : ZMod 3) := by
        ext g; rw [Finset.sum_apply, Finset.sum_eq_single g
          (fun f _ hfg ↦ by simp [Pi.single_eq_of_ne (Ne.symm hfg)])
          (fun hg ↦ (hg (Finset.mem_univ g)).elim)]
        simp
      conv_lhs => rw [hy]
      rw [map_sum]; exact Finset.sum_congr rfl fun f _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hcomb_eq : ∀ v : V, mainSLEComb R f_out c v = w v := fun v ↦ by
      have heval := congrArg (fun L : Module.Dual (ZMod 3) (V → ZMod 3) ↦ L (Pi.single v 1)) hψ
      simp only [LinearMap.dualMap_apply, φ, LinearMap.coe_mk, AddHom.coe_mk] at heval
      rw [hψ_eq (M (Pi.single v 1))] at heval
      have hpair := sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap R f_out c (Pi.single v 1)
      have hL1 : ∑ u : V, mainSLEComb R f_out c u * (Pi.single v (1 : ZMod 3) : V → ZMod 3) u =
          mainSLEComb R f_out c v := Finset.sum_eq_single v
        (fun u _ huv ↦ by simp [Pi.single_eq_of_ne huv])
        (fun hv ↦ (hv (Finset.mem_univ v)).elim) |>.trans (by simp)
      have hR1 : ∑ u : V, w u * (Pi.single v (1 : ZMod 3) : V → ZMod 3) u = w v :=
        Finset.sum_eq_single v (fun u _ huv ↦ by simp [Pi.single_eq_of_ne huv])
          (fun hv ↦ (hv (Finset.mem_univ v)).elim) |>.trans (by simp)
      rw [← hL1, hpair]; exact heval.trans hR1
    refine ⟨c, ?_, fun v hv ↦ ?_⟩
    · obtain ⟨⟨v, hvS⟩, hv_ne⟩ : ∃ v : S, α v ≠ 0 := by
        by_contra hall; push Not at hall; exact hα_ne (funext hall)
      exact ⟨v, by rw [mem_mainSLECombSupport_iff, hcomb_eq v]; simpa [w, hvS] using hv_ne⟩
    · rw [mem_mainSLECombSupport_iff, hcomb_eq v] at hv
      by_contra hvS; exact hv (by simp [w, hvS])
  · rintro ⟨c, ⟨v₀, hv₀⟩, hsub⟩
    let α : S → ZMod 3 := fun v ↦ mainSLEComb R f_out c v.1
    refine ⟨α, fun h0 ↦ (mem_mainSLECombSupport_iff.mp hv₀) (congrFun h0 ⟨v₀, hsub hv₀⟩), ?_⟩
    ext ⟨σ, hσ⟩; rw [LinearMap.zero_apply, LinearMap.sum_apply]
    have hgoal : ∑ v : S, α v * σ v.1 = 0 := by
      have hfilt : ∑ u : V, mainSLEComb R f_out c u * σ u =
          ∑ u ∈ Finset.univ.filter (· ∈ S), mainSLEComb R f_out c u * σ u :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ by
          have huS : u ∉ S := by simpa using hu
          have hc0 : mainSLEComb R f_out c u = 0 := by
            by_contra hne; exact huS (hsub (mem_mainSLECombSupport_iff.mpr hne))
          simp [hc0]).symm
      have hsplit : ∑ v : S, α v * σ v.1 = ∑ u : V, mainSLEComb R f_out c u * σ u := by
        rw [hfilt]; exact Finset.sum_bij (fun (v : S) _ ↦ v.1)
          (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsplit, sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap R f_out c σ]
      have hM0 : M σ = 0 := LinearMap.mem_ker.mp hσ
      exact Finset.sum_eq_zero fun f _ ↦ by
        have hf0 : mainSLEMap R f_out σ f = 0 := congrFun hM0 f; rw [hf0, mul_zero]
    simpa [fam] using hgoal

/-- Free variable set for the main SLE: restricting `ker (mainSLEMap R f_out)` to `S` is
bijective. -/
def IsMainSLEFreeSet {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : Prop :=
  Function.Bijective (fun (σ : LinearMap.ker (mainSLEMap R f_out)) (v : S) ↦ σ.1 v.1)
lemma isMainSLEFreeSet_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (S : Set V) : IsMainSLEFreeSet R f_out S ↔
      Function.Bijective (fun (σ : LinearMap.ker (mainSLEMap R f_out)) (v : S) ↦ σ.1 v.1) := Iff.rfl

/-- Linear map restricting solutions in `ker (mainSLEMap R f_out)` to coordinates in `S`. -/
noncomputable def mainSLERestrictLinearMap {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (f_out : Face R) (S : Set V) :
    LinearMap.ker (mainSLEMap R f_out) →ₗ[ZMod 3] (S → ZMod 3) where
  toFun σ v := σ.1 v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem mainSLERestrictLinearMap_apply {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (f_out : Face R) (S : Set V)
    (σ : LinearMap.ker (mainSLEMap R f_out)) (v : S) :
    mainSLERestrictLinearMap R f_out S σ v = σ.1 v.1 := rfl

/-- Linear equivalence between `ker (mainSLEMap R f_out)` and `S → ZMod 3` for a free set `S`. -/
noncomputable def mainSLEFreeSetLinearEquiv {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) :
    LinearMap.ker (mainSLEMap R f_out) ≃ₗ[ZMod 3] (S → ZMod 3) :=
  LinearEquiv.ofBijective (mainSLERestrictLinearMap R f_out S) hS

/-- A vertex set `S ⊆ V` is a defining set if any two Heawood vectors agreeing on `S` are equal. -/
def IsDefiningSet {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme) (S : Set V) : Prop :=
  ∀ ⦃σ₁ σ₂ : V → ZMod 3⦄, IsHeawoodVector R σ₁ → IsHeawoodVector R σ₂ → Set.EqOn σ₁ σ₂ S → σ₁ = σ₂
lemma isDefiningSet_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme) (S : Set V) :
    IsDefiningSet R S ↔ ∀ ⦃σ₁ σ₂ : V → ZMod 3⦄, IsHeawoodVector R σ₁ → IsHeawoodVector R σ₂ →
      Set.EqOn σ₁ σ₂ S → σ₁ = σ₂ := Iff.rfl
@[simp, grind =] theorem isDefiningSet_iff {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {S : Set V} : IsDefiningSet R S ↔ ∀ ⦃σ₁ σ₂ : V → ZMod 3⦄,
      IsHeawoodVector R σ₁ → IsHeawoodVector R σ₂ → Set.EqOn σ₁ σ₂ S → σ₁ = σ₂ := Iff.rfl

/-- Monotonicity of `IsDefiningSet` under enlarging the vertex set. -/
theorem IsDefiningSet.mono {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {S T : Set V} (hS : IsDefiningSet R S) (hST : S ⊆ T) : IsDefiningSet R T :=
  fun _ _ h₁ h₂ heq ↦ hS h₁ h₂ (heq.mono hST)

/-- Every free variable set of the main SLE is a defining vertex set. -/
theorem IsMainSLEFreeSet.isDefiningSet {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {f_out : Face R} {S : Set V}
    (hfree : IsMainSLEFreeSet R f_out S) : IsDefiningSet R S := fun σ₁ σ₂ h₁ h₂ heq ↦
  congrArg Subtype.val <| hfree.1
    (a₁ := ⟨σ₁, (mem_ker_mainSLEMap_iff_internal R f_out σ₁).mpr fun f ↦ h₁.2 f.val⟩)
    (a₂ := ⟨σ₂, (mem_ker_mainSLEMap_iff_internal R f_out σ₂).mpr fun f ↦ h₂.2 f.val⟩)
    (funext fun v ↦ heq v.2)

/-- Any defining vertex set `S` bounds the number of Heawood vectors by `2 ^ S.ncard`. -/
theorem card_heawoodVector_le_two_pow_of_isDefiningSet {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {S : Set V} (hdef : IsDefiningSet R S) :
    Nat.card (HeawoodVector R) ≤ 2 ^ S.ncard := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (HeawoodVector R) := Fintype.ofFinite (HeawoodVector R)
  let res : HeawoodVector R → (S → Bool) := fun σ v ↦ decide (σ.val v.1 = 1)
  have hinj : Function.Injective res := fun σ₁ σ₂ h ↦ Subtype.ext <|
    hdef σ₁.prop σ₂.prop fun v hv ↦ by
      have hv_eq : decide (σ₁.val v = 1) = decide (σ₂.val v = 1) := congrFun h ⟨v, hv⟩
      rcases (isSpinVector_iff_one_or_neg_one.mp σ₁.prop.1) v with h1 | h1 <;>
        rcases (isSpinVector_iff_one_or_neg_one.mp σ₂.prop.1) v with h2 | h2
      · exact h1.trans h2.symm
      · rw [h1, h2] at hv_eq; exact absurd hv_eq (by decide)
      · rw [h1, h2] at hv_eq; exact absurd hv_eq (by decide)
      · exact h1.trans h2.symm
  have hle := Fintype.card_le_of_injective res hinj
  rwa [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card] at hle

/-- A defining vertex set `S ⊆ V` is minimal if no proper subset `S \ {v}` is defining. -/
def IsMinimalDefiningSet {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (S : Set V) : Prop := IsDefiningSet R S ∧ ∀ v ∈ S, ¬ IsDefiningSet R (S \ {v})
lemma isMinimalDefiningSet_def {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme) (S : Set V) :
    IsMinimalDefiningSet R S ↔ IsDefiningSet R S ∧ ∀ v ∈ S, ¬ IsDefiningSet R (S \ {v}) := Iff.rfl
@[simp, grind =] theorem isMinimalDefiningSet_iff {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {S : Set V} :
    IsMinimalDefiningSet R S ↔ IsDefiningSet R S ∧ ∀ v ∈ S, ¬ IsDefiningSet R (S \ {v}) := Iff.rfl

/-- If `S` contains a nonempty equation-combination support, `S` cannot be minimal defining. -/
theorem not_isMinimalDefiningSet_of_combSupport_subset {G : SimpleGraph V} [Fintype V]
    {R : G.RotationScheme} {f_out : Face R} {S : Set V}
    {c : InternalFace R f_out → ZMod 3} (hne : (mainSLECombSupport R f_out c).Nonempty)
    (hsub : mainSLECombSupport R f_out c ⊆ S) : ¬ IsMinimalDefiningSet R S := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  rintro ⟨hdef, hmin⟩; obtain ⟨v₀, hv₀⟩ := hne
  refine hmin v₀ (hsub hv₀) fun σ₁ σ₂ h₁ h₂ heq ↦ hdef h₁ h₂ fun u hu ↦ ?_
  by_cases huv : u = v₀
  · subst huv
    have hsum : ∀ (σ : V → ZMod 3), IsHeawoodVector R σ →
        ∑ v : V, mainSLEComb R f_out c v * σ v = 0 := fun σ hσ ↦ by
      rw [sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap]
      exact Finset.sum_eq_zero fun f _ ↦ by
        have hf : mainSLEMap R f_out σ f = 0 := hσ.2 f.val; rw [hf, mul_zero]
    have hdiff : ∑ v : V, mainSLEComb R f_out c v * (σ₁ v - σ₂ v) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum σ₁ h₁, hsum σ₂ h₂, sub_self]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hdiff
    have herase : ∑ v ∈ Finset.univ.erase u, mainSLEComb R f_out c v * (σ₁ v - σ₂ v) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        by_cases hvc : mainSLEComb R f_out c v = 0
        · rw [hvc, zero_mul]
        · rw [heq ⟨hsub (mem_mainSLECombSupport_iff.mpr hvc),
            by simpa using (Finset.mem_erase.mp hv).1⟩, sub_self, mul_zero]
    rw [herase, add_zero] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mem_mainSLECombSupport_iff.mp hv₀))
  · exact heq ⟨hu, huv⟩

end TaitAndHeawood

end Papers.arxiv_2411_15992
