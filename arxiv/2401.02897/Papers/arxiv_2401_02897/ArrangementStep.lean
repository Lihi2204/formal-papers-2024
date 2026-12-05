module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.ArrangementGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Single-Face Split Primitives and Geometric Preservation for Incremental Arrangements

This module implements the `O(|f|)` Real-RAM operations for locating the left-wall entry edge,
updating wall lists, splitting a single zone face along a new line `ℓ`, and proves exact
`EdgeGeom` and `CyclicEdges` preservation for every created/updated half-edge and face.

## Main definitions

- `extendSign`: extends a cell sign vector `Fin L.length → Bool` by one bit for `ℓ`.
- `findLeftEntryM`, `splitWallListM`, `splitFaceEdgesM`, `setEdgesFaceM`, `splitOneFaceM`:
  unit-cost `TimeM ℕ` primitives for incremental arrangement construction.

## Main results

- `findLeftEntryM_spec`: finds the unique left-wall entry edge in `≤ L.length + 1` ticks.
- `splitWallListM_spec`: splits a wall chain in `≤ wall.length` ticks.
- `splitFaceEdgesM_spec`: splits a zone face's cyclic edge list in `O(|f|)` ticks.
- `edgeGeom_extend_side`, `edgeGeom_subseg_first`, `edgeGeom_subseg_second`, `edgeGeom_chord`:
  complete `EdgeGeom` preservation for untouched, split, and chord half-edges.
- `cyclicEdges_split_face`: cyclic endpoint continuity for both newly formed half-faces.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Sign Extension and `EdgeGeom` Preservation Lemmas -/

/-- Extends a sign vector on `L` by one boolean `b` for a newly appended line `ℓ`. -/
@[expose]
def extendSign {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    (τ : Fin L.length → Bool) (b : Bool) : Fin (L ++ [ℓ]).length → Bool :=
  fun j ↦ if h : j.1 < L.length then τ ⟨j.1, h⟩ else b

/-- On `j < L.length`, `extendSign τ b` agrees with `τ`. -/
theorem extendSign_lt {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} (τ : Fin L.length → Bool) (b : Bool)
    (j : Fin (L ++ [ℓ]).length) (hj : j.1 < L.length) :
    extendSign (ℓ := ℓ) τ b j = τ ⟨j.1, hj⟩ := by
  simp [extendSign, hj]

/-- On `j = L.length`, `extendSign τ b` equals `b`. -/
theorem extendSign_last {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} (τ : Fin L.length → Bool) (b : Bool) :
    extendSign (ℓ := ℓ) τ b ⟨L.length, by simp⟩ = b := by
  simp [extendSign]

private lemma fin_eq_last_of_not_lt {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    (j : Fin (L ++ [ℓ]).length) (hj : ¬ j.1 < L.length) :
    j = ⟨L.length, by simp⟩ :=
  Fin.ext (by
    have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
    have h := j.2
    dsimp only
    omega)

/-- Any point on `onOpenSeg a b` strictly inherits strict `lineSign ℓ` from endpoints on the same
side (allowing one endpoint to lie on `ℓ` as long as the other is strict!). -/
theorem lineSign_onOpenSeg {ℓ a b q : ℝ × ℝ} (hq : onOpenSeg a b q) :
    (0 ≤ lineSign ℓ a → 0 ≤ lineSign ℓ b →
      (0 < lineSign ℓ a ∨ 0 < lineSign ℓ b) → 0 < lineSign ℓ q) ∧
    (lineSign ℓ a ≤ 0 → lineSign ℓ b ≤ 0 →
      (lineSign ℓ a < 0 ∨ lineSign ℓ b < 0) → lineSign ℓ q < 0) := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hq
  have hid : lineSign ℓ (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) =
      (1 - t) * lineSign ℓ a + t * lineSign ℓ b := by
    simp only [lineSign_eq_sub, affEval_eq_mul_add]; ring
  rw [hid]
  refine ⟨fun ha hb hpos ↦ ?_, fun ha hb hneg ↦ ?_⟩
  · rcases hpos with h | h <;> nlinarith
  · rcases hneg with h | h <;> nlinarith

/-- Any subsegment of an open segment stays inside the original open segment. -/
theorem onOpenSeg_first_half {a b m q : ℝ × ℝ}
    (hm : onOpenSeg a b m) (hq : onOpenSeg a m q) : onOpenSeg a b q := by
  obtain ⟨tm, htm0, htm1, rfl⟩ := hm
  obtain ⟨tq, htq0, htq1, rfl⟩ := hq
  refine ⟨tq * tm, mul_pos htq0 htm0, by nlinarith, ?_⟩
  ext <;> dsimp only <;> ring

/-- Second half of an open segment stays inside the original open segment. -/
theorem onOpenSeg_second_half {a b m q : ℝ × ℝ}
    (hm : onOpenSeg a b m) (hq : onOpenSeg m b q) : onOpenSeg a b q := by
  obtain ⟨tm, htm0, htm1, rfl⟩ := hm
  obtain ⟨tq, htq0, htq1, rfl⟩ := hq
  refine ⟨tm + tq * (1 - tm), by nlinarith, by nlinarith, ?_⟩
  ext <;> dsimp only <;> ring

private lemma inClosedCell_extendSign {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ}
    {τ : Fin L.length → Bool} {b : Bool} {p : ℝ × ℝ}
    (hp : InClosedCell L τ p)
    (hs : if b then 0 ≤ lineSign ℓ p else lineSign ℓ p ≤ 0) :
    InClosedCell (L ++ [ℓ]) (extendSign τ b) p := by
  have hlast : (L ++ [ℓ])[L.length]'(by simp) = ℓ := by simp
  intro j
  by_cases hj : j.1 < L.length
  · rw [extendSign_lt τ b j hj]
    have hlj : (L ++ [ℓ])[j] = L[j.1]'hj := by
      simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
    rw [hlj]; exact hp ⟨j.1, hj⟩
  · rw [fin_eq_last_of_not_lt j hj, extendSign_last]
    simp only [Fin.getElem_fin, hlast]
    simp only [lineSign_eq_sub] at hs
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> linarith

private lemma interior_strict_extendSign {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {τ : Fin L.length → Bool} {tag : EdgeTag} {q : ℝ × ℝ} {b : Bool}
    (hq_sign : if b then 0 < lineSign ℓ q else lineSign ℓ q < 0) :
    (match tag with
      | .wall w => onOpenWall box w q ∧ InCell L τ q
      | .line i => ∃ hi : i < L.length, openBox box q ∧
          ∀ j : Fin L.length, j ≠ (⟨i, hi⟩ : Fin L.length) →
            if τ j then affEval L[j] q.1 < q.2 else q.2 < affEval L[j] q.1) →
    match tag with
    | .wall w => onOpenWall box w q ∧ InCell (L ++ [ℓ]) (extendSign τ b) q
    | .line i => ∃ hi : i < (L ++ [ℓ]).length, openBox box q ∧
        ∀ j : Fin (L ++ [ℓ]).length, j ≠ (⟨i, hi⟩ : Fin (L ++ [ℓ]).length) →
          if extendSign τ b j then affEval (L ++ [ℓ])[j] q.1 < q.2
          else q.2 < affEval (L ++ [ℓ])[j] q.1 := by
  intro hst
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hlast : (L ++ [ℓ])[L.length]'(by omega) = ℓ := by simp
  cases tag with
  | wall w =>
    refine ⟨hst.1, fun j ↦ ?_⟩
    by_cases hj : j.1 < L.length
    · rw [extendSign_lt τ b j hj]
      have hlj : (L ++ [ℓ])[j] = L[j.1]'hj := by
        simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
      rw [hlj]; exact hst.2 ⟨j.1, hj⟩
    · rw [fin_eq_last_of_not_lt j hj, extendSign_last]; simp only [Fin.getElem_fin, hlast]
      simp only [lineSign_eq_sub] at hq_sign
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq_sign ⊢ <;> linarith
  | line i =>
    obtain ⟨hi, hq_box, hst'⟩ := hst
    refine ⟨by omega, hq_box, fun j hji ↦ ?_⟩
    by_cases hj : j.1 < L.length
    · rw [extendSign_lt τ b j hj]
      have hlj : (L ++ [ℓ])[j] = L[j.1]'hj := by
        simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
      rw [hlj]
      exact hst' ⟨j.1, hj⟩ (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [fin_eq_last_of_not_lt j hj, extendSign_last]; simp only [Fin.getElem_fin, hlast]
      simp only [lineSign_eq_sub] at hq_sign
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq_sign ⊢ <;> linarith

/-- An untouched edge lying strictly on one side `b` of `ℓ` preserves `EdgeGeom` under
`L ++ [ℓ]` and `extendSign τ b`. -/
theorem edgeGeom_extend_side {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {τ : Fin L.length → Bool} {he : ArrHalfEdge} (hg : EdgeGeom L box τ he) (b : Bool)
    (hside : if b then 0 < lineSign ℓ he.pStart ∧ 0 < lineSign ℓ he.pEnd
             else lineSign ℓ he.pStart < 0 ∧ lineSign ℓ he.pEnd < 0) :
    EdgeGeom (L ++ [ℓ]) box (extendSign τ b) he := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hcell : ∀ p : ℝ × ℝ, InClosedCell L τ p →
      (if b then 0 < lineSign ℓ p else lineSign ℓ p < 0) →
      InClosedCell (L ++ [ℓ]) (extendSign τ b) p :=
    fun p hp hs ↦ inClosedCell_extendSign hp (by cases b <;> simp at hs ⊢ <;> linarith)
  have hdir : EdgeDirOK (L ++ [ℓ]) box (extendSign τ b) he := by
    have hd := hg.dir
    cases htag : he.tag with
    | wall w =>
      cases w with
      | bot => rw [edgeDirOK_of_wall_bot htag] at hd ⊢; exact hd
      | right => rw [edgeDirOK_of_wall_right htag] at hd ⊢; exact hd
      | top => rw [edgeDirOK_of_wall_top htag] at hd ⊢; exact hd
      | left => rw [edgeDirOK_of_wall_left htag] at hd ⊢; exact hd
    | line i =>
      rw [edgeDirOK_of_line htag] at hd ⊢; obtain ⟨hi, hs, he', hcmp⟩ := hd
      have hi' : i < (L ++ [ℓ]).length := by omega
      refine ⟨hi', ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left hi]
      · rwa [List.getElem_append_left hi]
      · rw [extendSign_lt τ b ⟨i, hi'⟩ hi]; exact hcmp
  have hstart : InClosedCell (L ++ [ℓ]) (extendSign τ b) he.pStart :=
    hcell he.pStart hg.start_cell
      (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> exact hside.1)
  have hend : InClosedCell (L ++ [ℓ]) (extendSign τ b) he.pEnd :=
    hcell he.pEnd hg.end_cell
      (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> exact hside.2)
  refine ⟨hg.start_box, hg.end_box, hstart, hend, hdir, fun q hq ↦ ?_⟩
  have hq_sign : if b then 0 < lineSign ℓ q else lineSign ℓ q < 0 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    · exact (lineSign_onOpenSeg hq).2 (le_of_lt hside.1) (le_of_lt hside.2) (Or.inl hside.1)
    · exact (lineSign_onOpenSeg hq).1 (le_of_lt hside.1) (le_of_lt hside.2) (Or.inl hside.1)
  exact interior_strict_extendSign hq_sign (hg.interior_strict q hq)

/-- Splitting `he` at `m = segCrossPt` keeps `EdgeGeom` on the first half `pStart → m` for side `b`
matching `he.pStart`. -/
theorem edgeGeom_subseg_first {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {τ : Fin L.length → Bool} {he : ArrHalfEdge} (hg : EdgeGeom L box τ he)
    {m : ℝ × ℝ} (hm : onOpenSeg he.pStart he.pEnd m) (hm_on : lineSign ℓ m = 0)
    (b : Bool) (hside : if b then 0 < lineSign ℓ he.pStart else lineSign ℓ he.pStart < 0)
    (tw : Option ℕ) (f' : ℕ) (ns sb : Option ℕ) :
    EdgeGeom (L ++ [ℓ]) box (extendSign τ b)
      { he with pEnd := m, twin := tw, face := f', nextSub := ns, splitBy := sb } := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hm_box := closedBox_of_onOpenSeg hg.start_box hg.end_box hm
  have hm_cell_L := inClosedCell_of_onOpenSeg hg.start_cell hg.end_cell hm
  have hstart : InClosedCell (L ++ [ℓ]) (extendSign τ b) he.pStart :=
    inClosedCell_extendSign hg.start_cell (by cases b <;> simp at hside ⊢ <;> linarith)
  have hend : InClosedCell (L ++ [ℓ]) (extendSign τ b) m :=
    inClosedCell_extendSign hm_cell_L (by cases b <;> simp [hm_on])
  obtain ⟨tm, htm0, htm1, hm_eq⟩ := hm
  have hdir : EdgeDirOK (L ++ [ℓ]) box (extendSign τ b)
      { he with pEnd := m, twin := tw, face := f', nextSub := ns, splitBy := sb } := by
    have hd := hg.dir
    cases htag : he.tag with
    | wall w =>
      cases w with
      | bot =>
        rw [edgeDirOK_of_wall_bot htag] at hd; rw [edgeDirOK_of_wall_bot rfl]
        rcases hd with ⟨hlt, hs, he'⟩
        refine ⟨?_, hs, ?_⟩
        · rw [hm_eq]; dsimp only; nlinarith
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
      | right =>
        rw [edgeDirOK_of_wall_right htag] at hd; rw [edgeDirOK_of_wall_right rfl]
        rcases hd with ⟨hs, he', hlt⟩
        refine ⟨hs, ?_, ?_⟩
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
        · rw [hm_eq]; dsimp only; nlinarith
      | top =>
        rw [edgeDirOK_of_wall_top htag] at hd; rw [edgeDirOK_of_wall_top rfl]
        rcases hd with ⟨hlt, hs, he'⟩
        refine ⟨?_, hs, ?_⟩
        · rw [hm_eq]; dsimp only; nlinarith
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
      | left =>
        rw [edgeDirOK_of_wall_left htag] at hd; rw [edgeDirOK_of_wall_left rfl]
        rcases hd with ⟨hs, he', hlt⟩
        refine ⟨hs, ?_, ?_⟩
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
        · rw [hm_eq]; dsimp only; nlinarith
    | line i =>
      rw [edgeDirOK_of_line htag] at hd; rw [edgeDirOK_of_line rfl]
      obtain ⟨hi, hs, he', hcmp⟩ := hd
      have hi' : i < (L ++ [ℓ]).length := by omega
      refine ⟨hi', ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left hi]
      · rw [List.getElem_append_left hi, hm_eq]; dsimp only
        simp only [affEval_eq_mul_add] at hs he' ⊢; nlinarith
      · rw [extendSign_lt τ b ⟨i, hi'⟩ hi, hm_eq]; dsimp only
        cases hσ : τ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;>
          nlinarith
  refine ⟨hg.start_box, hm_box, hstart, hend, hdir, fun q hq ↦ ?_⟩
  have hq_full : onOpenSeg he.pStart he.pEnd q :=
    onOpenSeg_first_half ⟨tm, htm0, htm1, hm_eq⟩ hq
  have hq_sign : if b then 0 < lineSign ℓ q else lineSign ℓ q < 0 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    · exact (lineSign_onOpenSeg hq).2 (le_of_lt hside) (le_of_eq hm_on) (Or.inl hside)
    · exact (lineSign_onOpenSeg hq).1 (le_of_lt hside) (le_of_eq hm_on.symm) (Or.inl hside)
  exact interior_strict_extendSign hq_sign (hg.interior_strict q hq_full)

/-- Splitting `he` at `m = segCrossPt` keeps `EdgeGeom` on the second half `m → pEnd` for side `b`
matching `he.pEnd`. -/
theorem edgeGeom_subseg_second {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {τ : Fin L.length → Bool} {he : ArrHalfEdge} (hg : EdgeGeom L box τ he)
    {m : ℝ × ℝ} (hm : onOpenSeg he.pStart he.pEnd m) (hm_on : lineSign ℓ m = 0)
    (b : Bool) (hside : if b then 0 < lineSign ℓ he.pEnd else lineSign ℓ he.pEnd < 0)
    (tw : Option ℕ) (f' : ℕ) :
    EdgeGeom (L ++ [ℓ]) box (extendSign τ b)
      { he with pStart := m, twin := tw, face := f' } := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hm_box := closedBox_of_onOpenSeg hg.start_box hg.end_box hm
  have hm_cell_L := inClosedCell_of_onOpenSeg hg.start_cell hg.end_cell hm
  have hstart : InClosedCell (L ++ [ℓ]) (extendSign τ b) m :=
    inClosedCell_extendSign hm_cell_L (by cases b <;> simp [hm_on])
  have hend : InClosedCell (L ++ [ℓ]) (extendSign τ b) he.pEnd :=
    inClosedCell_extendSign hg.end_cell (by cases b <;> simp at hside ⊢ <;> linarith)
  obtain ⟨tm, htm0, htm1, hm_eq⟩ := hm
  have hdir : EdgeDirOK (L ++ [ℓ]) box (extendSign τ b)
      { he with pStart := m, twin := tw, face := f' } := by
    have hd := hg.dir
    cases htag : he.tag with
    | wall w =>
      cases w with
      | bot =>
        rw [edgeDirOK_of_wall_bot htag] at hd; rw [edgeDirOK_of_wall_bot rfl]
        rcases hd with ⟨hlt, hs, he'⟩
        refine ⟨?_, ?_, he'⟩
        · rw [hm_eq]; dsimp only; nlinarith
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
      | right =>
        rw [edgeDirOK_of_wall_right htag] at hd; rw [edgeDirOK_of_wall_right rfl]
        rcases hd with ⟨hs, he', hlt⟩
        refine ⟨?_, he', ?_⟩
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
        · rw [hm_eq]; dsimp only; nlinarith
      | top =>
        rw [edgeDirOK_of_wall_top htag] at hd; rw [edgeDirOK_of_wall_top rfl]
        rcases hd with ⟨hlt, hs, he'⟩
        refine ⟨?_, ?_, he'⟩
        · rw [hm_eq]; dsimp only; nlinarith
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
      | left =>
        rw [edgeDirOK_of_wall_left htag] at hd; rw [edgeDirOK_of_wall_left rfl]
        rcases hd with ⟨hs, he', hlt⟩
        refine ⟨?_, he', ?_⟩
        · rw [hm_eq]; dsimp only; rw [hs, he']; ring
        · rw [hm_eq]; dsimp only; nlinarith
    | line i =>
      rw [edgeDirOK_of_line htag] at hd; rw [edgeDirOK_of_line rfl]
      obtain ⟨hi, hs, he', hcmp⟩ := hd
      have hi' : i < (L ++ [ℓ]).length := by omega
      refine ⟨hi', ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hi, hm_eq]; dsimp only
        simp only [affEval_eq_mul_add] at hs he' ⊢; nlinarith
      · rwa [List.getElem_append_left hi]
      · rw [extendSign_lt τ b ⟨i, hi'⟩ hi, hm_eq]; dsimp only
        cases hσ : τ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;>
          nlinarith
  refine ⟨hm_box, hg.end_box, hstart, hend, hdir, fun q hq ↦ ?_⟩
  have hq_full : onOpenSeg he.pStart he.pEnd q :=
    onOpenSeg_second_half ⟨tm, htm0, htm1, hm_eq⟩ hq
  have hq_sign : if b then 0 < lineSign ℓ q else lineSign ℓ q < 0 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    · exact (lineSign_onOpenSeg hq).2 (le_of_eq hm_on) (le_of_lt hside) (Or.inr hside)
    · exact (lineSign_onOpenSeg hq).1 (le_of_eq hm_on.symm) (le_of_lt hside) (Or.inr hside)
  exact interior_strict_extendSign hq_sign (hg.interior_strict q hq_full)

/-- Both new chord half-edges (`chord_lo : p_out → p_in` on side `false` and `chord_hi : p_in →
p_out` on side `true`) satisfy `EdgeGeom (L ++ [ℓ]) box (extendSign τ b)`. -/
theorem edgeGeom_chord {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    (hbox : box.Valid (L ++ [ℓ])) {τ : Fin L.length → Bool}
    {he_in he_out : ArrHalfEdge}
    (hg_in : EdgeGeom L box τ he_in) (hg_out : EdgeGeom L box τ he_out)
    (htag_ne : he_in.tag ≠ he_out.tag)
    {p_in p_out : ℝ × ℝ}
    (hp_in_seg : onOpenSeg he_in.pStart he_in.pEnd p_in) (hp_in_on : lineSign ℓ p_in = 0)
    (hp_out_seg : onOpenSeg he_out.pStart he_out.pEnd p_out) (hp_out_on : lineSign ℓ p_out = 0)
    (hx_lt : p_in.1 < p_out.1)
    (b : Bool) (tw : Option ℕ) (f' : ℕ) :
    EdgeGeom (L ++ [ℓ]) box (extendSign τ b)
      ⟨.line L.length, if b then p_in else p_out, if b then p_out else p_in,
        tw, f', none, none⟩ := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hlast : (L ++ [ℓ])[L.length]'(by omega) = ℓ := by simp
  have hℓ_mem : ℓ ∈ L ++ [ℓ] := by simp
  have hpin_box := closedBox_of_onOpenSeg hg_in.start_box hg_in.end_box hp_in_seg
  have hpout_box := closedBox_of_onOpenSeg hg_out.start_box hg_out.end_box hp_out_seg
  have hpin_cell := inClosedCell_of_onOpenSeg hg_in.start_cell hg_in.end_cell hp_in_seg
  have hpout_cell := inClosedCell_of_onOpenSeg hg_out.start_cell hg_out.end_cell hp_out_seg
  have hpin_y : affEval ℓ p_in.1 = p_in.2 := by simp only [lineSign_eq_sub] at hp_in_on; linarith
  have hpout_y : affEval ℓ p_out.1 = p_out.2 := by
    simp only [lineSign_eq_sub] at hp_out_on; linarith
  have hcell_ext : ∀ p : ℝ × ℝ, InClosedCell L τ p → affEval ℓ p.1 = p.2 →
      InClosedCell (L ++ [ℓ]) (extendSign τ b) p := by
    intro p hp hy j
    by_cases hj : j.1 < L.length
    · rw [extendSign_lt τ b j hj]
      have hlj : (L ++ [ℓ])[j] = L[j.1]'hj := by
        simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
      rw [hlj]; exact hp ⟨j.1, hj⟩
    · rw [fin_eq_last_of_not_lt j hj, extendSign_last]; simp only [Fin.getElem_fin, hlast]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hstrict_L : ∀ j : Fin L.length,
      (if τ j then affEval L[j] p_in.1 < p_in.2 else p_in.2 < affEval L[j] p_in.1) ∨
      (if τ j then affEval L[j] p_out.1 < p_out.2 else p_out.2 < affEval L[j] p_out.1) := by
    intro j
    have hs1 := hg_in.interior_strict p_in hp_in_seg
    have hs2 := hg_out.interior_strict p_out hp_out_seg
    cases ht1 : he_in.tag with
    | wall _ => rw [ht1] at hs1; exact Or.inl (hs1.2 j)
    | line i =>
      rw [ht1] at hs1; obtain ⟨hi, _, hst1⟩ := hs1
      by_cases hji : j = ⟨i, hi⟩
      · right
        cases ht2 : he_out.tag with
        | wall _ => rw [ht2] at hs2; exact hs2.2 j
        | line k =>
          rw [ht2] at hs2; obtain ⟨hk, _, hst2⟩ := hs2
          have hjk : j ≠ ⟨k, hk⟩ := fun h ↦ htag_ne (by
            rw [ht1, ht2]; congr 1
            have h1 : j.1 = i := congrArg Fin.val hji
            have h2 : j.1 = k := congrArg Fin.val h
            omega)
          exact hst2 j hjk
      · exact Or.inl (hst1 j hji)
  refine ⟨by cases b <;> assumption, by cases b <;> assumption,
    by cases b <;> exact hcell_ext _ (by assumption) (by assumption),
    by cases b <;> exact hcell_ext _ (by assumption) (by assumption), ?_, ?_⟩
  · rw [edgeDirOK_of_line rfl]; dsimp only
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hlast]; cases b <;> assumption
    · rw [hlast]; cases b <;> assumption
    · rw [extendSign_last]; cases b <;> simpa using hx_lt
  · intro q hq
    have hq_seg : onOpenSeg p_in p_out q := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq
        obtain ⟨t, ht0, ht1, rfl⟩ := hq
        refine ⟨1 - t, by linarith, by linarith, ?_⟩
        ext <;> dsimp only <;> ring
      · exact hq
    obtain ⟨t, ht0, ht1, rfl⟩ := hq_seg
    have hq_x_lo : -box.M < p_in.1 + t * (p_out.1 - p_in.1) := by nlinarith [hpin_box.1]
    have hq_x_hi : p_in.1 + t * (p_out.1 - p_in.1) < box.M := by nlinarith [hpout_box.2.1]
    have hq_on_ℓ : affEval ℓ (p_in.1 + t * (p_out.1 - p_in.1)) =
        p_in.2 + t * (p_out.2 - p_in.2) := by
      simp only [affEval_eq_mul_add] at hpin_y hpout_y ⊢; nlinarith
    have hq_y_abs : |p_in.2 + t * (p_out.2 - p_in.2)| < box.Y := by
      rw [← hq_on_ℓ]
      exact hbox.eval_abs_lt hℓ_mem (abs_le.mpr ⟨le_of_lt hq_x_lo, le_of_lt hq_x_hi⟩)
    have hq_y_bounds := abs_lt.mp hq_y_abs
    dsimp only
    refine ⟨by omega, ⟨hq_x_lo, hq_x_hi, hq_y_bounds.1, hq_y_bounds.2⟩, fun j hjl ↦ ?_⟩
    have hj : j.1 < L.length := by
      have : j.1 ≠ L.length := fun h ↦ hjl (Fin.ext h)
      omega
    rw [extendSign_lt τ b j hj]
    have hlj : (L ++ [ℓ])[j] = L[j.1]'hj := by
      simp only [Fin.getElem_fin]; exact List.getElem_append_left hj
    rw [hlj]
    have hle1 := hpin_cell ⟨j.1, hj⟩
    have hle2 := hpout_cell ⟨j.1, hj⟩
    have hst := hstrict_L ⟨j.1, hj⟩
    cases hτ : τ ⟨j.1, hj⟩ <;>
      simp only [hτ, Bool.false_eq_true, ↓reduceIte, affEval_eq_mul_add,
        Fin.getElem_fin] at hle1 hle2 hst ⊢ <;>
      rcases hst with h | h <;> nlinarith

/-! ### Section 2: `TimeM ℕ` Primitives for Left-Wall Lookup, Wall Splits, and Face Splits -/

/-- Locates the unique left-wall edge containing `yIn` strictly in its open interior. -/
noncomputable def findLeftEntryM (arr : Arrangement) (yIn : ℝ) : List ℕ → TimeM ℕ (Option ℕ)
  | [] => pure none
  | e :: rest => do
    tick1
    let he := getEdge arr e
    if decProp (he.pEnd.2 < yIn ∧ yIn < he.pStart.2) then pure (some e)
    else findLeftEntryM arr yIn rest

/-- Time bound and correctness of `findLeftEntryM`. -/
theorem findLeftEntryM_spec (arr : Arrangement) (yIn : ℝ) (ws : List ℕ) :
    let res := findLeftEntryM arr yIn ws
    res.time ≤ ws.length ∧
    (∀ e, res.ret = some e →
      e ∈ ws ∧ (getEdge arr e).pEnd.2 < yIn ∧ yIn < (getEdge arr e).pStart.2) ∧
    (res.ret = none →
      ∀ e ∈ ws, ¬ ((getEdge arr e).pEnd.2 < yIn ∧ yIn < (getEdge arr e).pStart.2)) := by
  induction ws with
  | nil => simp [findLeftEntryM]
  | cons e rest ih =>
    dsimp only
    unfold findLeftEntryM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    by_cases hhit : (getEdge arr e).pEnd.2 < yIn ∧ yIn < (getEdge arr e).pStart.2
    · simp only [(decProp_eq_true _).mpr hhit, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure,
        add_zero]
      refine ⟨by omega, ?_, fun h ↦ by simp at h⟩
      intro e' he'; injection he' with heq; subst heq
      exact ⟨List.mem_cons_self, hhit⟩
    · simp only [(decProp_eq_false _).mpr hhit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · intro e' he'
        have h := ih.2.1 e' he'
        exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro hnone e' he'
        rcases List.mem_cons.mp he' with rfl | hm
        · exact hhit
        · exact ih.2.2 hnone e' hm

/-- On a valid left-wall chain from `(-M, Y)` down to `(-M, -Y)`, any `yIn ∈ (-Y, Y)` avoiding
all wall vertices is contained strictly inside some left-wall edge. -/
theorem exists_leftEntry_of_wallChain {arr : Arrangement} {box : BoundingBox} {yIn : ℝ}
    (hw : WallChainOK arr .left (-box.M, box.Y) (-box.M, -box.Y) arr.leftWall)
    (hy_lo : -box.Y < yIn) (hy_hi : yIn < box.Y)
    (hno_v : ∀ e ∈ arr.leftWall, (getEdge arr e).pStart.2 ≠ yIn ∧ (getEdge arr e).pEnd.2 ≠ yIn) :
    ∃ e, (findLeftEntryM arr yIn arr.leftWall).ret = some e ∧
      e ∈ arr.leftWall ∧ (getEdge arr e).pEnd.2 < yIn ∧ yIn < (getEdge arr e).pStart.2 := by
  have hspec := findLeftEntryM_spec arr yIn arr.leftWall
  cases hret : (findLeftEntryM arr yIn arr.leftWall).ret with
  | some e =>
    have h := hspec.2.1 e hret
    exact ⟨e, rfl, h.1, h.2.1, h.2.2⟩
  | none =>
    exfalso
    have hnone := hspec.2.2 hret
    -- By induction along `arr.leftWall`, every vertex has `yIn < v.2`, contradicting `last_end`.
    have hall_gt : ∀ (k : ℕ) (hk : k < arr.leftWall.length),
        yIn < (getEdge arr arr.leftWall[k]).pEnd.2 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hs : yIn < (getEdge arr arr.leftWall[0]).pStart.2 := by
          rw [hw.first_start]; exact hy_hi
        have hne := (hno_v arr.leftWall[0] (List.getElem_mem hk)).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd ⟨hlt, hs⟩ (hnone _ (List.getElem_mem hk))
        · exact hgt
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hch := hw.chain k hk
        have hs : yIn < (getEdge arr arr.leftWall[k + 1]).pStart.2 := by rw [← hch]; exact hprev
        have hne := (hno_v arr.leftWall[k + 1] (List.getElem_mem hk)).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd ⟨hlt, hs⟩ (hnone _ (List.getElem_mem hk))
        · exact hgt
    have hpos : 0 < arr.leftWall.length := List.length_pos_of_ne_nil hw.ne_nil
    have hlast := hall_gt (arr.leftWall.length - 1) (by omega)
    rw [hw.last_end] at hlast
    linarith

/-- Inserts `newAfter` immediately after `target` in a wall edge list, in `O(|ws|)` time. -/
def splitWallListM (target newAfter : ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | [] => pure []
  | e :: rest => do
    tick1
    if e == target then pure (e :: newAfter :: rest)
    else do
      let rest' ← splitWallListM target newAfter rest
      pure (e :: rest')

/-- Specification and time bound of `splitWallListM`. -/
theorem splitWallListM_spec (target newAfter : ℕ) (ws : List ℕ)
    (hmem : target ∈ ws) :
    let res := splitWallListM target newAfter ws
    res.time ≤ ws.length ∧
    ∃ pref suff : List ℕ, ws = pref ++ target :: suff ∧
      res.ret = pref ++ target :: newAfter :: suff := by
  induction ws with
  | nil => simp at hmem
  | cons e rest ih =>
    dsimp only
    unfold splitWallListM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    by_cases heq : e = target
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨by omega, [], rest, rfl, rfl⟩
    · have hbeq : (e == target) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_pure, add_zero]
      have hm : target ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm heq)
      obtain ⟨ht, pref, suff, hws, hret⟩ := ih hm
      exact ⟨by omega, e :: pref, suff, by simp [hws], by simp [hret]⟩

/-- Unit-cost `takeWhile`/`dropWhile` rotation moving `e_in` to the front of `es`. -/
private def rotateToEdgeAuxM (e_in : ℕ) : List ℕ → List ℕ → TimeM ℕ (List ℕ)
  | [], revPref => pure revPref.reverse
  | x :: xs, revPref => do
    tick1
    if x == e_in then pure ((x :: xs) ++ revPref.reverse)
    else rotateToEdgeAuxM e_in xs (x :: revPref)

private lemma rotateToEdgeAuxM_spec (e_in : ℕ) (xs revPref : List ℕ) :
    let res := rotateToEdgeAuxM e_in xs revPref
    res.time ≤ xs.length ∧
    res.ret = xs.dropWhile (· != e_in) ++ revPref.reverse ++ xs.takeWhile (· != e_in) := by
  induction xs generalizing revPref with
  | nil => simp [rotateToEdgeAuxM]
  | cons x tail ih =>
    dsimp only
    unfold rotateToEdgeAuxM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    by_cases hxe : x = e_in
    · subst hxe
      simp only [beq_self_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero,
        List.dropWhile, List.takeWhile, bne_self_eq_false, List.append_nil]
      exact ⟨by omega, trivial⟩
    · have hbeq : (x == e_in) = false := beq_false_of_ne hxe
      have hbne : (x != e_in) = true := by simp [hxe]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.dropWhile, List.takeWhile, hbne]
      have hih := ih (x :: revPref)
      refine ⟨by omega, ?_⟩
      rw [hih.2]; simp [List.append_assoc]

/-- Scans `rest` (after `e_in`) to split at the unique `(- → +)` crossing edge `e_out`. -/
private noncomputable def splitRestAtExitM (arr : Arrangement) (ℓ : ℝ × ℝ) :
    List ℕ → TimeM ℕ (List ℕ × ℕ × List ℕ)
  | [] => pure ([], 0, [])
  | e :: tail => do
    tick1
    let he := getEdge arr e
    if decProp (lineSign ℓ he.pStart < 0 ∧ 0 < lineSign ℓ he.pEnd) then
      pure ([], e, tail)
    else do
      let (cA, eOut, cB) ← splitRestAtExitM arr ℓ tail
      pure (e :: cA, eOut, cB)

private lemma splitRestAtExitM_spec (arr : Arrangement) (ℓ : ℝ × ℝ)
    (cA : List ℕ) (e_out : ℕ) (cB : List ℕ)
    (hcA : ∀ e ∈ cA, ¬ (lineSign ℓ (getEdge arr e).pStart < 0 ∧
      0 < lineSign ℓ (getEdge arr e).pEnd))
    (hout : lineSign ℓ (getEdge arr e_out).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr e_out).pEnd) :
    let res := splitRestAtExitM arr ℓ (cA ++ e_out :: cB)
    res.ret = (cA, e_out, cB) ∧ res.time ≤ (cA ++ e_out :: cB).length := by
  induction cA with
  | nil =>
    dsimp only
    unfold splitRestAtExitM
    simp only [List.nil_append, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      (decProp_eq_true _).mpr hout, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero,
      List.length_cons]
    exact ⟨trivial, by omega⟩
  | cons x xs ih =>
    dsimp only
    unfold splitRestAtExitM
    have hnot : ¬ (lineSign ℓ (getEdge arr x).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr x).pEnd) :=
      hcA x List.mem_cons_self
    simp only [List.cons_append, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      (decProp_eq_false _).mpr hnot, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure,
      TimeM.time_pure, add_zero, List.length_cons]
    have hih := ih (fun e he ↦ hcA e (List.mem_cons_of_mem _ he))
    rw [hih.1]
    exact ⟨rfl, by omega⟩

/-- Rotates `es` to `e_in` and splits the remainder into `(chainA, e_out, chainB)` in `O(|es|)`
time. -/
noncomputable def splitFaceEdgesM (arr : Arrangement) (ℓ : ℝ × ℝ) (e_in : ℕ) (es : List ℕ) :
    TimeM ℕ (List ℕ × ℕ × List ℕ) := do
  let rot ← rotateToEdgeAuxM e_in es []
  match rot with
  | [] => pure ([], 0, [])
  | _ :: rest => splitRestAtExitM arr ℓ rest

/-- Exactness and `≤ 2 * es.length` time bound for `splitFaceEdgesM`. -/
theorem splitFaceEdgesM_spec (arr : Arrangement) (ℓ : ℝ × ℝ) (e_in : ℕ) (es : List ℕ)
    (cA : List ℕ) (e_out : ℕ) (cB : List ℕ)
    (hrot : rotateToEdge e_in es = e_in :: cA ++ e_out :: cB)
    (hcA : ∀ e ∈ cA, lineSign ℓ (getEdge arr e).pStart < 0 ∧
      lineSign ℓ (getEdge arr e).pEnd < 0)
    (hout : lineSign ℓ (getEdge arr e_out).pStart < 0 ∧
      0 < lineSign ℓ (getEdge arr e_out).pEnd) :
    let res := splitFaceEdgesM arr ℓ e_in es
    res.ret = (cA, e_out, cB) ∧ res.time ≤ 2 * es.length := by
  dsimp only
  unfold splitFaceEdgesM
  have hr := rotateToEdgeAuxM_spec e_in es []
  have hreq : (rotateToEdgeAuxM e_in es []).ret = e_in :: (cA ++ e_out :: cB) := by
    have h1 := hr.2; simp only [List.reverse_nil, List.append_nil] at h1
    rw [h1]; exact hrot
  have hlen : (cA ++ e_out :: cB).length < es.length := by
    have hperm : (rotateToEdge e_in es).length = es.length := by
      simp only [rotateToEdge_eq_append]
      rw [List.length_append, Nat.add_comm, ← List.length_append, List.takeWhile_append_dropWhile]
    rw [hrot] at hperm; simp only [List.length_append, List.length_cons] at hperm ⊢; omega
  have hsp := splitRestAtExitM_spec arr ℓ cA e_out cB
    (fun e he h ↦ by linarith [(hcA e he).2, h.2]) hout
  simp only [TimeM.ret_bind, TimeM.time_bind]
  rw [hreq]
  dsimp only
  exact ⟨hsp.1, by omega⟩

/-- Updates the `.face` field of every edge in `es` to `newFace` in `es.length` ticks. -/
def setEdgesFaceM (newFace : ℕ) : List ℕ → Array ArrHalfEdge → TimeM ℕ (Array ArrHalfEdge)
  | [], edges => pure edges
  | e :: rest, edges => do
    tick1
    let edges' := edges.setIfInBounds e { edges.getD e defaultHalfEdge with face := newFace }
    setEdgesFaceM newFace rest edges'

/-- Safe array-update lookup at the same in-bounds index. -/
private lemma getD_setIfInBounds_self {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (v d : α) :
    (a.setIfInBounds i v).getD i d = v := by
  simp [Array.getD, hi]

/-- Safe array-update lookup at a different index. -/
private lemma getD_setIfInBounds_ne {α : Type} (a : Array α) {i j : ℕ} (hne : j ≠ i) (v d : α) :
    (a.setIfInBounds i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, Array.getElem_setIfInBounds_ne, hne.symm]
  · simp [Array.getD, hj]

/-- Safe array-push lookup at an existing index. -/
private lemma getD_push_lt {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (v d : α) :
    (a.push v).getD i d = a.getD i d := by
  simp [Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

/-- Safe array-push lookup at the newly appended index. -/
private lemma getD_push_eq {α : Type} (a : Array α) (v d : α) :
    (a.push v).getD a.size d = v := by
  simp [Array.getD]

/-- Frame specification and exact time of `setEdgesFaceM`. -/
theorem setEdgesFaceM_spec (newFace : ℕ) (es : List ℕ) (edges : Array ArrHalfEdge) :
    let res := setEdgesFaceM newFace es edges
    res.time = es.length ∧
    res.ret.size = edges.size ∧
    (∀ i, res.ret.getD i defaultHalfEdge =
      if i ∈ es ∧ i < edges.size then { edges.getD i defaultHalfEdge with face := newFace }
      else edges.getD i defaultHalfEdge) := by
  induction es generalizing edges with
  | nil => simp [setEdgesFaceM]
  | cons e rest ih =>
    dsimp only
    unfold setEdgesFaceM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    set edges' := edges.setIfInBounds e { edges.getD e defaultHalfEdge with face := newFace }
    have hsz : edges'.size = edges.size := Array.size_setIfInBounds
    have hih := ih edges'
    refine ⟨by omega, by rw [hih.2.1, hsz], fun i ↦ ?_⟩
    rw [hih.2.2 i, hsz]
    by_cases hie : i = e
    · subst hie
      by_cases hi : i < edges.size
      · have h1 : edges'.getD i defaultHalfEdge =
            { edges.getD i defaultHalfEdge with face := newFace } :=
          getD_setIfInBounds_self edges hi _ _
        simp only [List.mem_cons_self, hi, and_self, ↓reduceIte, h1]
        split_ifs <;> rfl
      · simp [hi, Array.getD, hsz]
    · have h1 : edges'.getD i defaultHalfEdge = edges.getD i defaultHalfEdge :=
        getD_setIfInBounds_ne edges hie _ _
      simp only [List.mem_cons, hie, false_or, h1]

/-! ### Section 3: Single-Face Split Operation and Return Record -/

/-- Result of splitting one zone face `f` along `ℓ`: updated arrangement plus the original twin
of `e_out` (`none` on the right wall) and the two new exit-edge twin IDs for the next face. -/
structure SplitFaceResult where
  /-- Updated arrangement after splitting face `f` into `f_lo = f` and `f_hi = arr.faces.size`. -/
  arr : Arrangement
  /-- Original face ID `f` that was split. -/
  faceId : ℕ
  /-- Exit half-edge ID `e_out` (reused for the lower half `pStart → p_out`). -/
  eOut : ℕ
  /-- Newly allocated half-edge ID for the lower half of `e_in` (`p_in → pEnd`). -/
  eInLo : ℕ
  /-- Newly allocated half-edge ID for the upper half of `e_out` (`p_out → pEnd`). -/
  eOutHi : ℕ
  /-- Original twin of `e_out` before splitting (`none` iff `e_out` lies on the right wall). -/
  nextEnter : Option ℕ

private def patchTwin (edges : Array ArrHalfEdge) (tOpt : Option ℕ) (newTwin : ℕ) :
    Array ArrHalfEdge :=
  match tOpt with
  | none => edges
  | some t => edges.setIfInBounds t { edges.getD t defaultHalfEdge with twin := some newTwin }

/-- Splits a single zone face entered across `e_in` along line `ℓ` (index `lineIdx`), updating
only `f`'s edges, the new face `f_hi`, and the two twin pointers from the previous step, in
`O(|f.edges|)` time. -/
noncomputable def splitOneFaceM (arr : Arrangement) (ℓ : ℝ × ℝ) (lineIdx : ℕ)
    (e_in : ℕ) (prevLoTwin prevHiTwin : Option ℕ) : TimeM ℕ SplitFaceResult := do
  tick1
  let he_in := getEdge arr e_in
  let f := he_in.face
  let es := (arr.faces.getD f ⟨[]⟩).edges
  let (chainA, e_out, chainB) ← splitFaceEdgesM arr ℓ e_in es
  let he_out := getEdge arr e_out
  let origOutTwin := he_out.twin
  let p_in := segCrossPt he_in.pStart he_in.pEnd ℓ
  let p_out := segCrossPt he_out.pStart he_out.pEnd ℓ
  let f_hi := arr.faces.size
  let sz := arr.edges.size
  let e_in_lo := sz
  let e_out_hi := sz + 1
  let chord_lo := sz + 2
  let chord_hi := sz + 3
  let edges1 ← setEdgesFaceM f_hi chainB arr.edges
  let edges2 := edges1.setIfInBounds e_in
    { he_in with pEnd := p_in, twin := prevHiTwin, face := f_hi,
                 nextSub := some e_in_lo, splitBy := some lineIdx }
  let edges3 := edges2.setIfInBounds e_out
    { he_out with pEnd := p_out, twin := none, face := f,
                  nextSub := some e_out_hi, splitBy := some lineIdx }
  let edges4 := patchTwin edges3 prevLoTwin e_in_lo
  let edges5 := patchTwin edges4 prevHiTwin e_in
  let he_in_lo : ArrHalfEdge :=
    { he_in with pStart := p_in, twin := prevLoTwin, face := f }
  let he_out_hi : ArrHalfEdge :=
    { he_out with pStart := p_out, twin := none, face := f_hi }
  let he_chord_lo : ArrHalfEdge :=
    ⟨.line lineIdx, p_out, p_in, some chord_hi, f, none, none⟩
  let he_chord_hi : ArrHalfEdge :=
    ⟨.line lineIdx, p_in, p_out, some chord_lo, f_hi, none, none⟩
  let edgesFinal := (((edges5.push he_in_lo).push he_out_hi).push he_chord_lo).push he_chord_hi
  let fLoEdges := e_in_lo :: chainA ++ [e_out, chord_lo]
  let fHiEdges := e_out_hi :: chainB ++ [e_in, chord_hi]
  let facesFinal := (arr.faces.setIfInBounds f ⟨fLoEdges⟩).push ⟨fHiEdges⟩
  pure ⟨{ arr with faces := facesFinal, edges := edgesFinal },
    f, e_out, e_in_lo, e_out_hi, origOutTwin⟩

/-- Time bound for `splitOneFaceM`: at most `3 * |f.edges| + 1` ticks. -/
theorem time_splitOneFaceM_le {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    (lineIdx : ℕ) {e_in : ℕ} (he_in : e_in < arr.edges.size)
    (hpos_in : 0 < lineSign ℓ (getEdge arr e_in).pStart)
    (hneg_in : lineSign ℓ (getEdge arr e_in).pEnd < 0)
    (prevLoTwin prevHiTwin : Option ℕ) :
    let f := (getEdge arr e_in).face
    (splitOneFaceM arr ℓ lineIdx e_in prevLoTwin prevHiTwin).time ≤
      3 * (arr.faces.getD f ⟨[]⟩).edges.length + 1 := by
  set f := (getEdge arr e_in).face
  have hf : f < arr.faces.size := by
    dsimp only [f]; rw [getEdge_eq arr he_in]; exact hinv.edge_face_lt e_in he_in
  have he_in_mem : e_in ∈ arr.faces[f].edges := by
    have := hinv.edge_in_owner e_in he_in
    have hfe : arr.edges[e_in].face = f := by dsimp only [f]; rw [getEdge_eq arr he_in]
    simpa [hfe] using this
  obtain ⟨cA, e_out, cB, hrot, hcA, hout, _, _, _, _⟩ :=
    face_zone_split_unique hinv hgp hbox hf he_in_mem hpos_in hneg_in
  have hgetF : arr.faces.getD f ⟨[]⟩ = arr.faces[f] := by simp [hf]
  have hsp := splitFaceEdgesM_spec arr ℓ e_in arr.faces[f].edges cA e_out cB hrot hcA hout
  have hcB_le : cB.length ≤ arr.faces[f].edges.length := by
    have hperm : (rotateToEdge e_in arr.faces[f].edges).length = arr.faces[f].edges.length := by
      simp only [rotateToEdge_eq_append]
      rw [List.length_append, Nat.add_comm, ← List.length_append, List.takeWhile_append_dropWhile]
    rw [hrot] at hperm; simp at hperm; omega
  unfold splitOneFaceM
  simp only [TimeM.time_bind, TimeM.time_pure, time_tick1, add_zero]
  change 1 + ((splitFaceEdgesM arr ℓ e_in (arr.faces.getD f ⟨[]⟩).edges).time +
    (setEdgesFaceM arr.faces.size
      (splitFaceEdgesM arr ℓ e_in (arr.faces.getD f ⟨[]⟩).edges).ret.2.2 arr.edges).time) ≤ _
  rw [hgetF, hsp.1, (setEdgesFaceM_spec _ _ _).1]
  dsimp only
  omega

/-- Cyclic continuity for the lower split face `e_in_lo :: cA ++ [e_out, chord_lo]` and upper
split face `e_out_hi :: cB ++ [e_in, chord_hi]`. -/
theorem cyclicEdges_of_chain {arr : Arrangement} {es : List ℕ}
    (hne : es ≠ [])
    (hch : ∀ k (hk : k + 1 < es.length), (getEdge arr es[k]).pEnd = (getEdge arr es[k + 1]).pStart)
    (hwrap : (getEdge arr (es[es.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      one_pos))).pEnd = (getEdge arr (es[0]'(List.length_pos_of_ne_nil hne))).pStart) :
    CyclicEdges arr es := by
  intro k hk
  by_cases hlast : k + 1 < es.length
  · have hmod : (k + 1) % es.length = k + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    exact hch k hlast
  · have hk_eq : k = es.length - 1 := by omega
    have hmod : (k + 1) % es.length = 0 := by
      have : k + 1 = es.length := by omega
      rw [this, Nat.mod_self]
    simp only [hmod]
    subst hk_eq; exact hwrap

private lemma patchTwin_size (edges : Array ArrHalfEdge) (tOpt : Option ℕ) (newTwin : ℕ) :
    (patchTwin edges tOpt newTwin).size = edges.size := by
  cases tOpt with
  | none => rfl
  | some t => simp [patchTwin]

private lemma patchTwin_getD (edges : Array ArrHalfEdge) (tOpt : Option ℕ) (newTwin i : ℕ) :
    (patchTwin edges tOpt newTwin).getD i defaultHalfEdge =
      if tOpt = some i ∧ i < edges.size then
        { edges.getD i defaultHalfEdge with twin := some newTwin }
      else edges.getD i defaultHalfEdge := by
  cases tOpt with
  | none => simp [patchTwin]
  | some t =>
    unfold patchTwin
    by_cases hti : i = t
    · subst hti
      by_cases hi : i < edges.size
      · simp [hi]
      · simp [hi, Array.getD]
    · have hne : some t ≠ some i := fun h ↦ hti (Option.some.inj h).symm
      simp [hne, getD_setIfInBounds_ne edges hti]

/-- Structured frame specification returned by `splitOneFaceM_frame`. -/
structure SplitOneFaceSpec (arr : Arrangement) (ℓ : ℝ × ℝ) (lineIdx e_in : ℕ)
    (prevLoTwin prevHiTwin : Option ℕ) (f : ℕ) (cA : List ℕ) (e_out : ℕ) (cB : List ℕ)
    (res : TimeM ℕ SplitFaceResult) : Prop where
  /-- Time bound `≤ 3 * |f.edges| + 1`. -/
  time_le : res.time ≤ 3 * (arr.faces.getD f ⟨[]⟩).edges.length + 1
  /-- Returned face ID equals `f`. -/
  faceId_eq : res.ret.faceId = f
  /-- Returned exit edge ID equals `e_out`. -/
  eOut_eq : res.ret.eOut = e_out
  /-- Returned lower-entry half-edge ID equals `arr.edges.size`. -/
  eInLo_eq : res.ret.eInLo = arr.edges.size
  /-- Returned upper-exit half-edge ID equals `arr.edges.size + 1`. -/
  eOutHi_eq : res.ret.eOutHi = arr.edges.size + 1
  /-- Returned `nextEnter` equals the original twin of `e_out`. -/
  nextEnter_eq : res.ret.nextEnter = (getEdge arr e_out).twin
  /-- Face array grows by 1. -/
  faces_size : res.ret.arr.faces.size = arr.faces.size + 1
  /-- Edge array grows by 4. -/
  edges_size : res.ret.arr.edges.size = arr.edges.size + 4
  /-- Wall pointers are unchanged by `splitOneFaceM`. -/
  leftWall_eq : res.ret.arr.leftWall = arr.leftWall
  /-- Right-wall list is unchanged by `splitOneFaceM`. -/
  rightWall_eq : res.ret.arr.rightWall = arr.rightWall
  /-- Top-wall ID is unchanged by `splitOneFaceM`. -/
  topWall_eq : res.ret.arr.topWall = arr.topWall
  /-- Bottom-wall ID is unchanged by `splitOneFaceM`. -/
  botWall_eq : res.ret.arr.botWall = arr.botWall
  /-- Lower face `f` receives `e_in_lo :: cA ++ [e_out, chord_lo]`. -/
  face_lo : res.ret.arr.faces.getD f ⟨[]⟩ =
    ⟨arr.edges.size :: cA ++ [e_out, arr.edges.size + 2]⟩
  /-- Upper face `arr.faces.size` receives `e_out_hi :: cB ++ [e_in, chord_hi]`. -/
  face_hi : res.ret.arr.faces.getD arr.faces.size ⟨[]⟩ =
    ⟨(arr.edges.size + 1) :: cB ++ [e_in, arr.edges.size + 3]⟩
  /-- Every other face is unchanged. -/
  face_other : ∀ f', f' ≠ f → f' ≠ arr.faces.size →
    res.ret.arr.faces.getD f' ⟨[]⟩ = arr.faces.getD f' ⟨[]⟩
  /-- New edge `sz` is the lower half of `e_in`. -/
  edge_in_lo : getEdge res.ret.arr arr.edges.size =
    { getEdge arr e_in with
      pStart := segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ
      twin := prevLoTwin
      face := f }
  /-- New edge `sz + 1` is the upper half of `e_out`. -/
  edge_out_hi : getEdge res.ret.arr (arr.edges.size + 1) =
    { getEdge arr e_out with
      pStart := segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ
      twin := none
      face := arr.faces.size }
  /-- New edge `sz + 2` is the lower chord `p_out → p_in`. -/
  edge_chord_lo : getEdge res.ret.arr (arr.edges.size + 2) =
    ⟨.line lineIdx,
      segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ,
      segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ,
      some (arr.edges.size + 3), f, none, none⟩
  /-- New edge `sz + 3` is the upper chord `p_in → p_out`. -/
  edge_chord_hi : getEdge res.ret.arr (arr.edges.size + 3) =
    ⟨.line lineIdx,
      segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ,
      segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ,
      some (arr.edges.size + 2), arr.faces.size, none, none⟩
  /-- Reused slot `e_in` becomes the upper half of `e_in` linked to `sz`. -/
  edge_in_hi : getEdge res.ret.arr e_in =
    { getEdge arr e_in with
      pEnd := segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ
      twin := prevHiTwin
      face := arr.faces.size
      nextSub := some arr.edges.size
      splitBy := some lineIdx }
  /-- Reused slot `e_out` becomes the lower half of `e_out` linked to `sz + 1`. -/
  edge_out_lo : getEdge res.ret.arr e_out =
    { getEdge arr e_out with
      pEnd := segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ
      twin := none
      face := f
      nextSub := some (arr.edges.size + 1)
      splitBy := some lineIdx }
  /-- Previous lower exit edge has its twin patched to `sz`. -/
  edge_prev_lo : ∀ t, prevLoTwin = some t →
    getEdge res.ret.arr t = { getEdge arr t with twin := some arr.edges.size }
  /-- Previous upper exit edge has its twin patched to `e_in`. -/
  edge_prev_hi : ∀ t, prevHiTwin = some t →
    getEdge res.ret.arr t = { getEdge arr t with twin := some e_in }
  /-- Edges in `cB` only have their `.face` moved to `arr.faces.size`. -/
  edge_cB : ∀ e ∈ cB, e < arr.edges.size →
    getEdge res.ret.arr e = { getEdge arr e with face := arr.faces.size }
  /-- All other existing edges are byte-for-byte unchanged. -/
  edge_other : ∀ e, e < arr.edges.size → e ≠ e_in → e ≠ e_out →
    prevLoTwin ≠ some e → prevHiTwin ≠ some e → e ∉ cB →
    getEdge res.ret.arr e = getEdge arr e

/-- Complete black-box frame specification for `splitOneFaceM`. -/
theorem splitOneFaceM_frame {arr : Arrangement} {ℓ : ℝ × ℝ} {lineIdx e_in : ℕ}
    {prevLoTwin prevHiTwin : Option ℕ} {f : ℕ} {cA : List ℕ} {e_out : ℕ} {cB : List ℕ}
    (he_in : e_in < arr.edges.size)
    (hf_eq : (getEdge arr e_in).face = f) (hf : f < arr.faces.size)
    (hrot : rotateToEdge e_in (arr.faces[f]'hf).edges = e_in :: cA ++ e_out :: cB)
    (hcA : ∀ e ∈ cA, lineSign ℓ (getEdge arr e).pStart < 0 ∧
      lineSign ℓ (getEdge arr e).pEnd < 0)
    (hout : lineSign ℓ (getEdge arr e_out).pStart < 0 ∧
      0 < lineSign ℓ (getEdge arr e_out).pEnd)
    (he_out : e_out < arr.edges.size) (hne_io : e_in ≠ e_out)
    (hnot_in_cB : e_in ∉ cB) (hnot_out_cB : e_out ∉ cB)
    (hlo_disj : ∀ t, prevLoTwin = some t →
      t < arr.edges.size ∧ t ≠ e_in ∧ t ≠ e_out ∧ t ∉ cB)
    (hhi_disj : ∀ t, prevHiTwin = some t →
      t < arr.edges.size ∧ t ≠ e_in ∧ t ≠ e_out ∧ t ∉ cB)
    (hlo_ne_hi : ∀ t₁ t₂, prevLoTwin = some t₁ → prevHiTwin = some t₂ → t₁ ≠ t₂) :
    SplitOneFaceSpec arr ℓ lineIdx e_in prevLoTwin prevHiTwin f cA e_out cB
      (splitOneFaceM arr ℓ lineIdx e_in prevLoTwin prevHiTwin) := by
  have hgetF : arr.faces.getD f ⟨[]⟩ = arr.faces[f]'hf := by simp [hf]
  have hsp := splitFaceEdgesM_spec arr ℓ e_in (arr.faces[f]'hf).edges cA e_out cB hrot hcA hout
  have hcB_le : cB.length ≤ (arr.faces[f]'hf).edges.length := by
    have hperm : (rotateToEdge e_in (arr.faces[f]'hf).edges).length =
        (arr.faces[f]'hf).edges.length := by
      simp only [rotateToEdge_eq_append]
      rw [List.length_append, Nat.add_comm, ← List.length_append, List.takeWhile_append_dropWhile]
    rw [hrot] at hperm; simp only [List.length_append, List.length_cons] at hperm; omega
  set sz := arr.edges.size
  set f_hi := arr.faces.size
  set he_in_v := getEdge arr e_in
  set he_out_v := getEdge arr e_out
  set p_in := segCrossPt he_in_v.pStart he_in_v.pEnd ℓ
  set p_out := segCrossPt he_out_v.pStart he_out_v.pEnd ℓ
  set edges1 := (setEdgesFaceM f_hi cB arr.edges).ret
  have h1_spec := setEdgesFaceM_spec f_hi cB arr.edges
  have h1_sz : edges1.size = sz := h1_spec.2.1
  set he_in_hi_v : ArrHalfEdge :=
    { he_in_v with pEnd := p_in, twin := prevHiTwin, face := f_hi,
                   nextSub := some sz, splitBy := some lineIdx }
  set he_out_lo_v : ArrHalfEdge :=
    { he_out_v with pEnd := p_out, twin := none, face := f,
                    nextSub := some (sz + 1), splitBy := some lineIdx }
  set edges2 := edges1.setIfInBounds e_in he_in_hi_v
  set edges3 := edges2.setIfInBounds e_out he_out_lo_v
  set edges4 := patchTwin edges3 prevLoTwin sz
  set edges5 := patchTwin edges4 prevHiTwin e_in
  have h2_sz : edges2.size = sz := by rw [Array.size_setIfInBounds, h1_sz]
  have h3_sz : edges3.size = sz := by rw [Array.size_setIfInBounds, h2_sz]
  have h4_sz : edges4.size = sz := by rw [patchTwin_size, h3_sz]
  have h5_sz : edges5.size = sz := by rw [patchTwin_size, h4_sz]
  set he_in_lo_v : ArrHalfEdge := { he_in_v with pStart := p_in, twin := prevLoTwin, face := f }
  set he_out_hi_v : ArrHalfEdge := { he_out_v with pStart := p_out, twin := none, face := f_hi }
  set he_chord_lo_v : ArrHalfEdge := ⟨.line lineIdx, p_out, p_in, some (sz + 3), f, none, none⟩
  set he_chord_hi_v : ArrHalfEdge := ⟨.line lineIdx, p_in, p_out, some (sz + 2), f_hi, none, none⟩
  set edgesFinal :=
    (((edges5.push he_in_lo_v).push he_out_hi_v).push he_chord_lo_v).push he_chord_hi_v
  set fLoEdges := sz :: cA ++ [e_out, sz + 2]
  set fHiEdges := (sz + 1) :: cB ++ [e_in, sz + 3]
  set facesFinal := (arr.faces.setIfInBounds f ⟨fLoEdges⟩).push ⟨fHiEdges⟩
  have hret_eq : (splitOneFaceM arr ℓ lineIdx e_in prevLoTwin prevHiTwin).ret =
      ⟨{ arr with faces := facesFinal, edges := edgesFinal },
        f, e_out, sz, sz + 1, he_out_v.twin⟩ := by
    have hf_eq' : (getEdge arr e_in).face = f := hf_eq
    unfold splitOneFaceM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    simp only [hf_eq', hgetF, hsp.1]
    rfl
  have htime_le : (splitOneFaceM arr ℓ lineIdx e_in prevLoTwin prevHiTwin).time ≤
      3 * (arr.faces.getD f ⟨[]⟩).edges.length + 1 := by
    unfold splitOneFaceM
    simp only [TimeM.time_bind, TimeM.time_pure, time_tick1, add_zero]
    change 1 +
      ((splitFaceEdgesM arr ℓ e_in (arr.faces.getD (getEdge arr e_in).face ⟨[]⟩).edges).time +
      (setEdgesFaceM arr.faces.size
        (splitFaceEdgesM arr ℓ e_in (arr.faces.getD (getEdge arr e_in).face ⟨[]⟩).edges).ret.2.2
        arr.edges).time) ≤ _
    rw [hf_eq, hgetF, hsp.1, (setEdgesFaceM_spec _ _ _).1]
    dsimp only; omega
  have hE5 : ∀ e < sz, edgesFinal.getD e defaultHalfEdge = edges5.getD e defaultHalfEdge := by
    intro e he
    dsimp only [edgesFinal]
    rw [getD_push_lt _ (by simp [h5_sz]; omega), getD_push_lt _ (by simp [h5_sz]; omega),
      getD_push_lt _ (by simp [h5_sz]; omega), getD_push_lt _ (by rw [h5_sz]; exact he)]
  have hfaces_sz : facesFinal.size = f_hi + 1 := by simp [facesFinal, f_hi]
  have hedges_sz : edgesFinal.size = sz + 4 := by simp [edgesFinal, h5_sz]
  refine
    { time_le := htime_le
      faceId_eq := by rw [hret_eq]
      eOut_eq := by rw [hret_eq]
      eInLo_eq := by rw [hret_eq]
      eOutHi_eq := by rw [hret_eq]
      nextEnter_eq := by rw [hret_eq]
      faces_size := by rw [hret_eq]; exact hfaces_sz
      edges_size := by rw [hret_eq]; exact hedges_sz
      leftWall_eq := by rw [hret_eq]
      rightWall_eq := by rw [hret_eq]
      topWall_eq := by rw [hret_eq]
      botWall_eq := by rw [hret_eq]
      face_lo := by
        rw [hret_eq]; dsimp only [facesFinal]
        rw [getD_push_lt _ (by simp only [Array.size_setIfInBounds]; exact hf),
          getD_setIfInBounds_self _ hf]
      face_hi := by
        rw [hret_eq]; dsimp only [facesFinal, f_hi]
        have hsz' : (arr.faces.setIfInBounds f ⟨fLoEdges⟩).size = arr.faces.size :=
          Array.size_setIfInBounds
        rw [← hsz', getD_push_eq]
      face_other := fun f' hne1 hne2 ↦ by
        rw [hret_eq]; dsimp only [facesFinal]
        have hsz' : (arr.faces.setIfInBounds f ⟨fLoEdges⟩).size = arr.faces.size :=
          Array.size_setIfInBounds
        by_cases hlt : f' < arr.faces.size
        · rw [getD_push_lt _ (by omega), getD_setIfInBounds_ne _ hne1]
        · have hge : ¬ f' < ((arr.faces.setIfInBounds f ⟨fLoEdges⟩).push ⟨fHiEdges⟩).size := by
            have := hfaces_sz; dsimp only [facesFinal, f_hi] at this; omega
          simp only [Array.getD, hge, hlt, ↓reduceDIte]
      edge_in_lo := by
        rw [hret_eq]; simp only [getEdge_eq_getD]; dsimp only [edgesFinal]
        rw [getD_push_lt _ (by simp [h5_sz, sz]; omega),
          getD_push_lt _ (by simp [h5_sz, sz]),
          getD_push_lt _ (by simp [h5_sz, sz])]
        have h5' : edges5.size = arr.edges.size := h5_sz
        rw [← h5', getD_push_eq]
        rfl
      edge_out_hi := by
        rw [hret_eq]; simp only [getEdge_eq_getD]; dsimp only [edgesFinal]
        rw [getD_push_lt _ (by simp [h5_sz, sz]),
          getD_push_lt _ (by simp [h5_sz, sz])]
        have hs1 : (edges5.push he_in_lo_v).size = sz + 1 := by simp [h5_sz]
        rw [← hs1, getD_push_eq]
        rfl
      edge_chord_lo := by
        rw [hret_eq]; simp only [getEdge_eq_getD]; dsimp only [edgesFinal]
        rw [getD_push_lt _ (by simp [h5_sz, sz])]
        have hs2 : ((edges5.push he_in_lo_v).push he_out_hi_v).size = sz + 2 := by simp [h5_sz]
        rw [← hs2, getD_push_eq]
        rfl
      edge_chord_hi := by
        rw [hret_eq]; simp only [getEdge_eq_getD]; dsimp only [edgesFinal]
        have hs3 :
            (((edges5.push he_in_lo_v).push he_out_hi_v).push he_chord_lo_v).size = sz + 3 := by
          simp [h5_sz]
        rw [← hs3, getD_push_eq]
        rfl
      edge_in_hi := by
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 e_in he_in]
        have hhi_ne : prevHiTwin ≠ some e_in := fun h ↦ (hhi_disj e_in h).2.1 rfl
        have hlo_ne : prevLoTwin ≠ some e_in := fun h ↦ (hlo_disj e_in h).2.1 rfl
        dsimp only [edges5, edges4, edges3, edges2]
        rw [patchTwin_getD]
        simp only [hhi_ne, false_and, ↓reduceIte]
        rw [patchTwin_getD]
        simp only [hlo_ne, false_and, ↓reduceIte]
        rw [getD_setIfInBounds_ne _ hne_io, getD_setIfInBounds_self _ (by rw [h1_sz]; exact he_in)]
        rfl
      edge_out_lo := by
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 e_out he_out]
        have hhi_ne : prevHiTwin ≠ some e_out := fun h ↦ (hhi_disj e_out h).2.2.1 rfl
        have hlo_ne : prevLoTwin ≠ some e_out := fun h ↦ (hlo_disj e_out h).2.2.1 rfl
        dsimp only [edges5, edges4, edges3]
        rw [patchTwin_getD]
        simp only [hhi_ne, false_and, ↓reduceIte]
        rw [patchTwin_getD]
        simp only [hlo_ne, false_and, ↓reduceIte]
        rw [getD_setIfInBounds_self _ (by rw [h2_sz]; exact he_out)]
        rfl
      edge_prev_lo := fun t ht ↦ by
        obtain ⟨ht_lt, ht_in, ht_out, ht_cB⟩ := hlo_disj t ht
        have hhi_ne : prevHiTwin ≠ some t := fun h ↦ hlo_ne_hi t t ht h rfl
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 t ht_lt]
        dsimp only [edges5, edges4, edges3, edges2]
        rw [patchTwin_getD]
        simp only [hhi_ne, false_and, ↓reduceIte]
        rw [patchTwin_getD]
        have ht3 :
            t < ((edges1.setIfInBounds e_in he_in_hi_v).setIfInBounds e_out he_out_lo_v).size := by
          have := h3_sz; dsimp only [edges3, edges2] at this; omega
        simp only [ht, ht3, and_self, ↓reduceIte]
        rw [getD_setIfInBounds_ne _ ht_out, getD_setIfInBounds_ne _ ht_in]
        have h1t := h1_spec.2.2 t
        simp only [ht_cB, false_and, ↓reduceIte] at h1t
        dsimp only [edges1]
        rw [h1t]
      edge_prev_hi := fun t ht ↦ by
        obtain ⟨ht_lt, ht_in, ht_out, ht_cB⟩ := hhi_disj t ht
        have hlo_ne : prevLoTwin ≠ some t := fun h ↦ hlo_ne_hi t t h ht rfl
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 t ht_lt]
        dsimp only [edges5, edges4, edges3, edges2]
        rw [patchTwin_getD]
        have ht4 : t < (patchTwin ((edges1.setIfInBounds e_in he_in_hi_v).setIfInBounds e_out
            he_out_lo_v) prevLoTwin sz).size := by
          have := h4_sz; dsimp only [edges4, edges3, edges2] at this; omega
        simp only [ht, ht4, and_self, ↓reduceIte]
        rw [patchTwin_getD]
        simp only [hlo_ne, false_and, ↓reduceIte]
        rw [getD_setIfInBounds_ne _ ht_out, getD_setIfInBounds_ne _ ht_in]
        have h1t := h1_spec.2.2 t
        simp only [ht_cB, false_and, ↓reduceIte] at h1t
        dsimp only [edges1]
        rw [h1t]
      edge_cB := fun e he_cB he_lt ↦ by
        have hne_in : e ≠ e_in := fun h ↦ hnot_in_cB (h ▸ he_cB)
        have hne_out : e ≠ e_out := fun h ↦ hnot_out_cB (h ▸ he_cB)
        have hhi_ne : prevHiTwin ≠ some e := fun h ↦ (hhi_disj e h).2.2.2 he_cB
        have hlo_ne : prevLoTwin ≠ some e := fun h ↦ (hlo_disj e h).2.2.2 he_cB
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 e he_lt]
        dsimp only [edges5, edges4, edges3, edges2]
        rw [patchTwin_getD]
        simp only [hhi_ne, false_and, ↓reduceIte]
        rw [patchTwin_getD]
        simp only [hlo_ne, false_and, ↓reduceIte]
        rw [getD_setIfInBounds_ne _ hne_out, getD_setIfInBounds_ne _ hne_in]
        have h1e := h1_spec.2.2 e
        simp only [he_cB, he_lt, and_self, ↓reduceIte] at h1e
        dsimp only [edges1]
        rw [h1e]
      edge_other := fun e he_lt hne_in hne_out hlo_ne hhi_ne he_cB ↦ by
        rw [hret_eq]; simp only [getEdge_eq_getD]
        rw [hE5 e he_lt]
        dsimp only [edges5, edges4, edges3, edges2]
        rw [patchTwin_getD]
        simp only [hhi_ne, false_and, ↓reduceIte]
        rw [patchTwin_getD]
        simp only [hlo_ne, false_and, ↓reduceIte]
        rw [getD_setIfInBounds_ne _ hne_out, getD_setIfInBounds_ne _ hne_in]
        have h1e := h1_spec.2.2 e
        simp only [he_cB, false_and, ↓reduceIte] at h1e
        dsimp only [edges1]
        rw [h1e] }

end Papers.arxiv_2401_02897

