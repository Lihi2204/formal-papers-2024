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

public import Papers.arxiv_2401_02897.ArrangementWalkComb

import Mathlib.Tactic.Linarith

/-!
# Zone-Walk Transition and `walkZoneM` Induction Specification

This module proves the single-step twin-and-boundary transition `splitOneFace_transition` and
lifts it by induction on `fuel` to `walkZoneM_spec`, showing that `walkZoneM` terminates on the
right wall within `L.length + 1` steps, establishes `FinishedWalkInv`, and runs in time bounded by
the sum of face boundary sizes visited along the zone.

## Main definitions

- `WalkStepInv`: inductive invariant maintained across calls to `walkZoneM`.
- `FinishedPreWall`: branch-1 output of `splitOneFace_transition` when `nextEnter = none`.

## Main results

- `splitOneFace_transition`: proves both `nextEnter = none` and `nextEnter = some nextE` branches.
- `walkZoneM_spec`: full correctness and face-sum time bound for `walkZoneM`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-- Helper: a previous half-edge `he_t` on wall `w` cannot lie reversed on the entry edge `he_in`
(which crosses `ℓ` at `qIn` on `onOpenSeg he_in.pStart he_in.pEnd`). -/
private lemma not_same_wall_rev {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {σ_t : Fin (L ++ [ℓ]).length → Bool} {σ_i : Fin L.length → Bool}
    {he_t he_in : ArrHalfEdge} {w : Wall}
    (hgt : EdgeGeom (L ++ [ℓ]) box σ_t he_t) (hgi : EdgeGeom L box σ_i he_in)
    (htt : he_t.tag = .wall w) (hti : he_in.tag = .wall w)
    (hcross : 0 < lineSign ℓ he_in.pStart ∧ lineSign ℓ he_in.pEnd < 0)
    (hrev : (he_t.pStart = he_in.pEnd ∧ he_t.pEnd = segCrossPt he_in.pStart he_in.pEnd ℓ) ∨
            (he_t.pStart = segCrossPt he_in.pStart he_in.pEnd ℓ ∧ he_t.pEnd = he_in.pStart)) :
    False := by
  have hdt := hgt.dir; have hdi := hgi.dir
  obtain ⟨s, hs0, hs1, hqs⟩ := (segCrossPt_spec (Or.inr hcross)).1
  have h1 := congrArg Prod.fst hqs
  have h2 := congrArg Prod.snd hqs
  dsimp only at h1 h2
  cases w with
  | bot =>
    rw [edgeDirOK_of_wall_bot htt] at hdt; rw [edgeDirOK_of_wall_bot hti] at hdi
    rcases hrev with ⟨hs, he⟩ | ⟨hs, he⟩ <;> rw [hs, he] at hdt <;>
      nlinarith [hdt.1, hdt.2.1, hdt.2.2, hdi.1, hdi.2.1, hdi.2.2, h1, h2]
  | right =>
    rw [edgeDirOK_of_wall_right htt] at hdt; rw [edgeDirOK_of_wall_right hti] at hdi
    rcases hrev with ⟨hs, he⟩ | ⟨hs, he⟩ <;> rw [hs, he] at hdt <;>
      nlinarith [hdt.1, hdt.2.1, hdt.2.2, hdi.1, hdi.2.1, hdi.2.2, h1, h2]
  | top =>
    rw [edgeDirOK_of_wall_top htt] at hdt; rw [edgeDirOK_of_wall_top hti] at hdi
    rcases hrev with ⟨hs, he⟩ | ⟨hs, he⟩ <;> rw [hs, he] at hdt <;>
      nlinarith [hdt.1, hdt.2.1, hdt.2.2, hdi.1, hdi.2.1, hdi.2.2, h1, h2]
  | left =>
    rw [edgeDirOK_of_wall_left htt] at hdt; rw [edgeDirOK_of_wall_left hti] at hdi
    rcases hrev with ⟨hs, he⟩ | ⟨hs, he⟩ <;> rw [hs, he] at hdt <;>
      nlinarith [hdt.1, hdt.2.1, hdt.2.2, hdi.1, hdi.2.1, hdi.2.2, h1, h2]

/-- Output record of `splitOneFace_transition` when `nextEnter = none` (before left/right wall
list updates). -/
structure FinishedPreWall (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 arr arr' : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (visited : List ℕ) (eIn eOut eOutHi : ℕ) : Prop where
  /-- Updated combinatorial/geometric core invariant. -/
  core : WalkCoreInv L ℓ box arr0 σ0 arr' (visited ++ [(getEdge arr0 eIn).face])
  /-- Complete combinatorial twin consistency with zero dangling half-edges. -/
  twin_comb : ∀ e < arr'.edges.size,
    match (getEdge arr' e).tag with
    | .wall _ => (getEdge arr' e).twin = none
    | .line i => ∃ e' < arr'.edges.size,
        (getEdge arr' e).twin = some e' ∧
        (getEdge arr' e').twin = some e ∧
        (getEdge arr' e').tag = .line i ∧
        (getEdge arr' e').pStart = (getEdge arr' e).pEnd ∧
        (getEdge arr' e').pEnd = (getEdge arr' e).pStart
  /-- Final exit edge belongs to `arr0.rightWall`. -/
  eOut_mem : eOut ∈ arr0.rightWall
  /-- Fresh upper right-wall half-edge is in bounds. -/
  eOutHi_lt : eOutHi < arr'.edges.size
  /-- Fresh upper right-wall half-edge is not in `arr0.rightWall`. -/
  eOutHi_not_rw : eOutHi ∉ arr0.rightWall
  /-- Final exit edge is in bounds. -/
  eOut_lt : eOut < arr'.edges.size
  /-- Final exit edge is tagged `.wall .right`. -/
  eOut_tag : (getEdge arr' eOut).tag = .wall .right
  /-- Upper right-wall half-edge is tagged `.wall .right`. -/
  eOutHi_tag : (getEdge arr' eOutHi).tag = .wall .right
  /-- Lower right-wall half-edge keeps its original start vertex. -/
  eOut_start : (getEdge arr' eOut).pStart = (getEdge arr0 eOut).pStart
  /-- Lower right-wall half-edge ends at the crossing point on `ℓ`. -/
  eOut_end : (getEdge arr' eOut).pEnd =
    segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ
  /-- Upper right-wall half-edge starts at the crossing point on `ℓ`. -/
  eOutHi_start : (getEdge arr' eOutHi).pStart =
    segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ
  /-- Upper right-wall half-edge keeps its original end vertex. -/
  eOutHi_end : (getEdge arr' eOutHi).pEnd = (getEdge arr0 eOut).pEnd
  /-- All other right-wall edges retain their geometry from `arr0`. -/
  rw_other : ∀ e ∈ arr0.rightWall, e ≠ eOut →
    e < arr'.edges.size ∧ (getEdge arr' e).tag = .wall .right ∧
    (getEdge arr' e).pStart = (getEdge arr0 e).pStart ∧
    (getEdge arr' e).pEnd = (getEdge arr0 e).pEnd
  /-- Every right-wall edge in `arr'` lies in `arr0.rightWall` or equals `eOutHi`. -/
  rw_cov : ∀ e < arr'.edges.size, (getEdge arr' e).tag = .wall .right →
    e ∈ arr0.rightWall ∨ e = eOutHi
  /-- Full generic coverage of `(-M, M)` along `ℓ`. -/
  cov_all : ∀ x, -box.M < x → x < box.M →
    (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
    ∃ f ∈ visited ++ [(getEdge arr0 eIn).face], InCell L (σ0 f) (x, affEval ℓ x)
  /-- Non-entry left-wall edges preserve tag and endpoints. -/
  lw_other : ∀ e, e < arr.edges.size → e ≠ eIn → (getEdge arr e).tag = .wall .left →
    (getEdge arr' e).tag = .wall .left ∧
    (getEdge arr' e).pStart = (getEdge arr e).pStart ∧
    (getEdge arr' e).pEnd = (getEdge arr e).pEnd
  /-- Any left-wall edge in `arr'` was pre-existing or equals `arr.edges.size`. -/
  lw_cov : ∀ e < arr'.edges.size, (getEdge arr' e).tag = .wall .left →
    e < arr.edges.size ∨ e = arr.edges.size
  /-- Entry edge preserves its tag. -/
  eIn_tag : (getEdge arr' eIn).tag = (getEdge arr0 eIn).tag
  /-- Lower entry half-edge inherits `eIn`'s tag. -/
  eInLo_tag : (getEdge arr' arr.edges.size).tag = (getEdge arr0 eIn).tag
  /-- Upper entry half-edge keeps `eIn.pStart`. -/
  eIn_start : (getEdge arr' eIn).pStart = (getEdge arr0 eIn).pStart
  /-- Upper entry half-edge ends at the crossing point. -/
  eIn_end : (getEdge arr' eIn).pEnd =
    segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  /-- Lower entry half-edge starts at the crossing point. -/
  eInLo_start : (getEdge arr' arr.edges.size).pStart =
    segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  /-- Lower entry half-edge keeps `eIn.pEnd`. -/
  eInLo_end : (getEdge arr' arr.edges.size).pEnd = (getEdge arr0 eIn).pEnd
  /-- Pre-existing edges keep their carrier tags. -/
  tag_pres : ∀ e < arr.edges.size, (getEdge arr' e).tag = (getEdge arr e).tag

/-- Output record of `splitOneFace_transition` when `nextEnter = some nextE`. -/
structure NextStepOut (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 arr arr' : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (visited : List ℕ) (xCur : ℝ) (eIn eOut eOutHi nextE : ℕ) : Prop where
  /-- Crossing `x`-coordinate strictly increases. -/
  x_gt : xCur < (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
  /-- Updated `BaseWalkInv` with new dangling triple `[eOut, eOutHi, nextE]`. -/
  base' : BaseWalkInv L ℓ box arr0 σ0 arr' (visited ++ [(getEdge arr0 eIn).face])
    (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1 [eOut, eOutHi, nextE]
  /-- Next entry edge is valid in `arr0`. -/
  nextE_lt0 : nextE < arr0.edges.size
  /-- Next entered face has not yet been visited. -/
  nextE_unvis : (getEdge arr0 nextE).face ∉ visited ++ [(getEdge arr0 eIn).face]
  /-- Next entry edge lies on some line `L[i]` intersecting `ℓ` at `qOut.1`. -/
  nextE_line : ∃ i : Fin L.length, (getEdge arr0 nextE).tag = .line i.1 ∧
    (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) =
      (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
  /-- Next entry edge strictly crosses `ℓ` from above to below. -/
  nextE_cross : 0 < lineSign ℓ (getEdge arr0 nextE).pStart ∧
    lineSign ℓ (getEdge arr0 nextE).pEnd < 0
  /-- Lower exit half-edge is in bounds. -/
  eOut_lt : eOut < arr'.edges.size
  /-- Upper exit half-edge is in bounds. -/
  eOutHi_lt : eOutHi < arr'.edges.size
  /-- Exit half-edge IDs are distinct. -/
  eOut_ne : eOut ≠ eOutHi
  /-- Geometry and dangling status of `eOut`. -/
  eOut_spec : (getEdge arr' eOut).twin = none ∧
    (getEdge arr' eOut).face ∈ visited ++ [(getEdge arr0 eIn).face] ∧
    (getEdge arr' eOut).tag = (getEdge arr0 nextE).tag ∧
    (getEdge arr' eOut).pStart = (getEdge arr0 nextE).pEnd ∧
    (getEdge arr' eOut).pEnd =
      segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ
  /-- Geometry and dangling status of `eOutHi`. -/
  eOutHi_spec : (getEdge arr' eOutHi).twin = none ∧
    arr0.faces.size ≤ (getEdge arr' eOutHi).face ∧
    (getEdge arr' eOutHi).tag = (getEdge arr0 nextE).tag ∧
    (getEdge arr' eOutHi).pStart =
      segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ ∧
    (getEdge arr' eOutHi).pEnd = (getEdge arr0 nextE).pStart
  /-- Left-wall list pointer is unchanged by `splitOneFaceM`. -/
  leftWall_eq : arr'.leftWall = arr.leftWall
  /-- Non-entry left-wall edges preserve tag and endpoints. -/
  lw_other : ∀ e, e < arr.edges.size → e ≠ eIn → (getEdge arr e).tag = .wall .left →
    (getEdge arr' e).tag = .wall .left ∧
    (getEdge arr' e).pStart = (getEdge arr e).pStart ∧
    (getEdge arr' e).pEnd = (getEdge arr e).pEnd
  /-- Any left-wall edge in `arr'` was pre-existing or equals `arr.edges.size`. -/
  lw_cov : ∀ e < arr'.edges.size, (getEdge arr' e).tag = .wall .left →
    e < arr.edges.size ∨ e = arr.edges.size
  /-- Entry edge preserves its tag. -/
  eIn_tag : (getEdge arr' eIn).tag = (getEdge arr0 eIn).tag
  /-- Lower entry half-edge inherits `eIn`'s tag. -/
  eInLo_tag : (getEdge arr' arr.edges.size).tag = (getEdge arr0 eIn).tag
  /-- Upper entry half-edge keeps `eIn.pStart`. -/
  eIn_start : (getEdge arr' eIn).pStart = (getEdge arr0 eIn).pStart
  /-- Upper entry half-edge ends at the crossing point. -/
  eIn_end : (getEdge arr' eIn).pEnd =
    segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  /-- Lower entry half-edge starts at the crossing point. -/
  eInLo_start : (getEdge arr' arr.edges.size).pStart =
    segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  /-- Lower entry half-edge keeps `eIn.pEnd`. -/
  eInLo_end : (getEdge arr' arr.edges.size).pEnd = (getEdge arr0 eIn).pEnd
  /-- Pre-existing edges keep their carrier tags. -/
  tag_pres : ∀ e < arr.edges.size, (getEdge arr' e).tag = (getEdge arr e).tag

/-- Unified single-face split transition theorem handling both `nextEnter = none` (right wall) and
`nextEnter = some nextE` (interior line crossing). -/
theorem splitOneFace_transition {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr0 arr : Arrangement} {σ0 : ℕ → (Fin L.length → Bool)}
    (hinv0 : ArrInvWith L box arr0 σ0) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    {visited : List ℕ} {xCur : ℝ} {eIn : ℕ} {prevLoTwin prevHiTwin : Option ℕ}
    {dangling : List ℕ}
    (hbase : BaseWalkInv L ℓ box arr0 σ0 arr visited xCur dangling)
    (heIn_lt : eIn < arr0.edges.size)
    (heIn_unvis : (getEdge arr0 eIn).face ∉ visited)
    (heIn_cross : 0 < lineSign ℓ (getEdge arr0 eIn).pStart ∧
      lineSign ℓ (getEdge arr0 eIn).pEnd < 0)
    (heIn_q : (segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ).1 = xCur)
    (heIn_dang : eIn ∈ dangling)
    (hdang_sub : ∀ e ∈ dangling, e = eIn ∨ prevLoTwin = some e ∨ prevHiTwin = some e)
    (hlo_spec : ∀ t, prevLoTwin = some t →
      t < arr.edges.size ∧ t ∈ dangling ∧ (getEdge arr t).twin = none ∧
      (getEdge arr t).face ∈ visited ∧ (getEdge arr t).tag = (getEdge arr0 eIn).tag ∧
      (getEdge arr t).pStart = (getEdge arr0 eIn).pEnd ∧
      (getEdge arr t).pEnd = segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ)
    (hhi_spec : ∀ t, prevHiTwin = some t →
      t < arr.edges.size ∧ t ∈ dangling ∧ (getEdge arr t).twin = none ∧
      arr0.faces.size ≤ (getEdge arr t).face ∧ (getEdge arr t).tag = (getEdge arr0 eIn).tag ∧
      (getEdge arr t).pStart = segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ ∧
      (getEdge arr t).pEnd = (getEdge arr0 eIn).pStart)
    (hnone_wall : prevLoTwin = none → prevHiTwin = none ∧
      (getEdge arr0 eIn).tag = .wall .left ∧ xCur = -box.M)
    (hsome_pair : prevLoTwin = none ↔ prevHiTwin = none) :
    let res := splitOneFaceM arr ℓ L.length eIn prevLoTwin prevHiTwin
    res.time ≤ 3 * (arr0.faces.getD (getEdge arr0 eIn).face ⟨[]⟩).edges.length + 1 ∧
    res.ret.faceId = (getEdge arr0 eIn).face ∧
    res.ret.eInLo = arr.edges.size ∧
    res.ret.eOutHi = arr.edges.size + 1 ∧
    res.ret.arr.leftWall = arr.leftWall ∧
    (res.ret.nextEnter = none →
      FinishedPreWall L ℓ box arr0 arr res.ret.arr σ0 visited eIn res.ret.eOut res.ret.eOutHi) ∧
    (∀ nextE, res.ret.nextEnter = some nextE →
      NextStepOut L ℓ box arr0 arr res.ret.arr σ0 visited xCur eIn res.ret.eOut res.ret.eOutHi
        nextE) := by
  obtain ⟨cA, eOut, cB, hcore⟩ := splitOneFace_core hinv0 hgp hbox hbase heIn_lt heIn_unvis
    heIn_cross heIn_q (fun t ht ↦ ⟨(hlo_spec t ht).1, (hlo_spec t ht).2.2.2.1⟩)
    (fun t ht ↦ ⟨(hhi_spec t ht).1, (hhi_spec t ht).2.2.2.1⟩) (fun h ↦ (hnone_wall h).2.2)
  set res := splitOneFaceM arr ℓ L.length eIn prevLoTwin prevHiTwin
  set f := (getEdge arr0 eIn).face
  set visited' := visited ++ [f]
  set qIn := segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  set qOut := segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ
  have hspec := hcore.hspec
  have hc := hbase.core
  have hesz := hspec.edges_size
  have heOut_lt0 := hcore.heOut_lt0
  have hsz_mono : arr0.edges.size ≤ arr.edges.size := by have := hc.edges_size; omega
  have heOut_lt_arr : eOut < arr.edges.size := by have := hcore.heOut_lt0; omega
  have heIn_lt_arr : eIn < arr.edges.size := by omega
  -- General combinatorial twin preservation for every edge outside `{eOut, arr.edges.size+1, twin}`
  have htwin_gen : ∀ (dangling' : List ℕ),
      (∀ e, e ∈ dangling' →
        e = eOut ∨ e = arr.edges.size + 1 ∨ (getEdge arr0 eOut).twin = some e) →
      ∀ e < res.ret.arr.edges.size, e ∉ dangling' → e ≠ eOut → e ≠ arr.edges.size + 1 →
      (getEdge arr0 eOut).twin ≠ some e →
      match (getEdge res.ret.arr e).tag with
      | .wall _ => (getEdge res.ret.arr e).twin = none
      | .line i => ∃ e' < res.ret.arr.edges.size, e' ∉ dangling' ∧
          (getEdge res.ret.arr e).twin = some e' ∧
          (getEdge res.ret.arr e').twin = some e ∧
          (getEdge res.ret.arr e').tag = .line i ∧
          (getEdge res.ret.arr e').pStart = (getEdge res.ret.arr e).pEnd ∧
          (getEdge res.ret.arr e').pEnd = (getEdge res.ret.arr e).pStart := by
    intro dangling' hdang'_sub e he hnd' hne_out hne_oh hne_ot
    have htag_arr0_of_lt : ∀ t < arr0.edges.size, (getEdge arr t).tag = (getEdge arr0 t).tag := by
      intro t ht
      by_cases hv : (getEdge arr0 t).face ∈ visited
      · rcases hc.refines.visited_ref t ht hv with h1 | ⟨_, _, _, _, h1, _⟩
        · exact h1.1
        · exact h1
      · have hu := hc.unvisited_same (getEdge arr0 t).face
          (by rw [getEdge_eq arr0 ht]; exact hinv0.edge_face_lt t ht) hv
        have hm : t ∈ (arr0.faces.getD (getEdge arr0 t).face ⟨[]⟩).edges := by
          have hltf := hinv0.edge_face_lt t ht
          simp only [getEdge_eq arr0 ht, Array.getD, hltf, ↓reduceDIte]
          exact hinv0.edge_in_owner t ht
        rw [hu.2 t hm]
    have hot_lt0 : ∀ t, (getEdge arr0 eOut).twin = some t →
        t < arr0.edges.size ∧ (getEdge arr0 t).tag = (getEdge arr0 eOut).tag := by
      intro t hot
      have htw := hinv0.edge_twin eOut hcore.heOut_lt0
      cases hto : arr0.edges[eOut].tag with
      | wall w => rw [twinOK_of_wall hto] at htw; rw [getEdge_eq arr0 hcore.heOut_lt0,
        htw] at hot; cases hot
      | line i =>
        rw [twinOK_of_line hto] at htw; obtain ⟨e', he'_lt, he't, _, he'tag, _, _, _⟩ := htw
        rw [getEdge_eq arr0 hcore.heOut_lt0, he't] at hot; injection hot with h; subst h
        exact ⟨he'_lt, by rw [getEdge_eq arr0 he'_lt, getEdge_eq arr0 hcore.heOut_lt0, hto, he'tag]⟩
    have hprev_not_d' : ∀ t, (prevLoTwin = some t ∨ prevHiTwin = some t) → t ∉ dangling' := by
      intro t ht hmem
      rcases hdang'_sub t hmem with ht_eq | ht_eq | hot
      · subst t
        rcases ht with h | h
        · exact (hcore.hlo_disj eOut h).2.2.1 rfl
        · exact (hcore.hhi_disj eOut h).2.2.1 rfl
      · subst t
        rcases ht with h | h
        · have := (hcore.hlo_disj (arr.edges.size + 1) h).1; omega
        · have := (hcore.hhi_disj (arr.edges.size + 1) h).1; omega
      · obtain ⟨ht_lt0, htag0⟩ := hot_lt0 t hot
        have htag_t : (getEdge arr t).tag = (getEdge arr0 eIn).tag := by
          rcases ht with h | h
          · exact (hlo_spec t h).2.2.2.2.1
          · exact (hhi_spec t h).2.2.2.2.1
        exact hcore.htag_ne_io (by rw [← htag_t, htag_arr0_of_lt t ht_lt0, htag0])
    have heIn_not_d' : eIn ∉ dangling' := by
      intro hm; rcases hdang'_sub eIn hm with rfl | h | hot
      · exact hcore.hne_io rfl
      · omega
      · exact hcore.htag_ne_io (hot_lt0 eIn hot).2
    have hfresh_not_d' : ∀ k, arr.edges.size ≤ k → k ≠ arr.edges.size + 1 → k ∉ dangling' := by
      intro k hk hne hm; rcases hdang'_sub k hm with h | h | hot
      · omega
      · exact hne h
      · have := (hot_lt0 k hot).1; omega
    by_cases h1 : e = arr.edges.size
    · subst h1; rw [hspec.edge_in_lo, hcore.heIn_eq]; dsimp only
      cases hlo_opt : prevLoTwin with
      | none => have hw := (hnone_wall hlo_opt).2.1; simp only [hw]
      | some t =>
        obtain ⟨ht_lt, _, _, ht_v, ht_tag, ht_s, ht_e⟩ := hlo_spec t hlo_opt
        cases htag_in : (getEdge arr0 eIn).tag with
        | wall w =>
          exact absurd (not_same_wall_rev ((hc.edge_geom_split t ht_lt).1 ht_v) hcore.hg_in0
            (ht_tag.trans htag_in) htag_in heIn_cross (Or.inl ⟨ht_s, ht_e⟩)) (by intro h; exact h)
        | line i =>
          refine ⟨t, by omega, hprev_not_d' t (Or.inl hlo_opt), rfl, ?_, ?_, ?_, ?_⟩
          · rw [hspec.edge_prev_lo t hlo_opt]
          · rw [hspec.edge_prev_lo t hlo_opt]; dsimp only; rw [ht_tag, htag_in]
          · rw [hspec.edge_prev_lo t hlo_opt]; exact ht_s
          · rw [hspec.edge_prev_lo t hlo_opt]; exact ht_e
    · by_cases h3 : e = arr.edges.size + 2
      · subst h3; rw [hspec.edge_chord_lo]; dsimp only
        refine ⟨arr.edges.size + 3, by omega,
          hfresh_not_d' (arr.edges.size + 3) (by omega) (by omega), rfl,
          by rw [hspec.edge_chord_hi], by rw [hspec.edge_chord_hi],
          by rw [hspec.edge_chord_hi], by rw [hspec.edge_chord_hi]⟩
      · by_cases h4 : e = arr.edges.size + 3
        · subst h4; rw [hspec.edge_chord_hi]; dsimp only
          refine ⟨arr.edges.size + 2, by omega,
            hfresh_not_d' (arr.edges.size + 2) (by omega) (by omega), rfl,
            by rw [hspec.edge_chord_lo], by rw [hspec.edge_chord_lo],
            by rw [hspec.edge_chord_lo], by rw [hspec.edge_chord_lo]⟩
        · have helt : e < arr.edges.size := by omega
          by_cases hin : e = eIn
          · subst e; rw [hspec.edge_in_hi, hcore.heIn_eq]; dsimp only
            cases hhi_opt : prevHiTwin with
            | none => have hw := (hnone_wall (hsome_pair.mpr hhi_opt)).2.1; simp only [hw]
            | some t =>
              obtain ⟨ht_lt, _, _, ht_f, ht_tag, ht_s, ht_e⟩ := hhi_spec t hhi_opt
              cases htag_in : (getEdge arr0 eIn).tag with
              | wall w =>
                exact False.elim (not_same_wall_rev ((hc.edge_geom_split t ht_lt).2 ht_f)
                  hcore.hg_in0 (ht_tag.trans htag_in) htag_in heIn_cross (Or.inr ⟨ht_s, ht_e⟩))
              | line i =>
                refine ⟨t, by omega, hprev_not_d' t (Or.inr hhi_opt), rfl, ?_, ?_, ?_, ?_⟩
                · rw [hspec.edge_prev_hi t hhi_opt]
                · rw [hspec.edge_prev_hi t hhi_opt]; dsimp only; rw [ht_tag, htag_in]
                · rw [hspec.edge_prev_hi t hhi_opt]; exact ht_s
                · rw [hspec.edge_prev_hi t hhi_opt]; exact ht_e
          · by_cases hlo : prevLoTwin = some e
            · obtain ⟨_, _, _, ht_v, ht_tag, ht_s, ht_e⟩ := hlo_spec e hlo
              rw [hspec.edge_prev_lo e hlo]; dsimp only
              cases htag_in : (getEdge arr0 eIn).tag with
              | wall w =>
                exact False.elim (not_same_wall_rev ((hc.edge_geom_split e helt).1 ht_v)
                  hcore.hg_in0 (ht_tag.trans htag_in) htag_in heIn_cross (Or.inl ⟨ht_s, ht_e⟩))
              | line i =>
                rw [ht_tag, htag_in]
                refine ⟨arr.edges.size, by omega,
                  hfresh_not_d' arr.edges.size (le_refl _) (by omega), rfl,
                  by rw [hspec.edge_in_lo]; exact hlo,
                  by rw [hspec.edge_in_lo, hcore.heIn_eq]; exact htag_in,
                  by rw [hspec.edge_in_lo, hcore.heIn_eq]; exact ht_e.symm,
                  by rw [hspec.edge_in_lo, hcore.heIn_eq]; exact ht_s.symm⟩
            · by_cases hhi : prevHiTwin = some e
              · obtain ⟨_, _, _, ht_f, ht_tag, ht_s, ht_e⟩ := hhi_spec e hhi
                rw [hspec.edge_prev_hi e hhi]; dsimp only
                cases htag_in : (getEdge arr0 eIn).tag with
                | wall w =>
                  exact False.elim (not_same_wall_rev ((hc.edge_geom_split e helt).2 ht_f)
                    hcore.hg_in0 (ht_tag.trans htag_in) htag_in heIn_cross (Or.inr ⟨ht_s, ht_e⟩))
                | line i =>
                  rw [ht_tag, htag_in]
                  refine ⟨eIn, by omega, heIn_not_d', rfl,
                    by rw [hspec.edge_in_hi]; exact hhi,
                    by rw [hspec.edge_in_hi, hcore.heIn_eq]; exact htag_in,
                    by rw [hspec.edge_in_hi, hcore.heIn_eq]; exact ht_e.symm,
                    by rw [hspec.edge_in_hi, hcore.heIn_eq]; exact ht_s.symm⟩
              · have hnot_d : e ∉ dangling := fun hm ↦ by
                  rcases hdang_sub e hm with rfl | h | h
                  · exact hin rfl
                  · exact hlo h
                  · exact hhi h
                have hsame_e : (getEdge res.ret.arr e).tag = (getEdge arr e).tag ∧
                    (getEdge res.ret.arr e).twin = (getEdge arr e).twin ∧
                    (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
                    (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd := by
                  by_cases hcB : e ∈ cB
                  · rw [hspec.edge_cB e hcB helt]; exact ⟨rfl, rfl, rfl, rfl⟩
                  · rw [hspec.edge_other e helt hin hne_out hlo hhi hcB]; exact ⟨rfl, rfl, rfl, rfl⟩
                have htw := hbase.twin_comb e helt hnot_d
                rw [hsame_e.1, hsame_e.2.1, hsame_e.2.2.1, hsame_e.2.2.2]
                cases hte : (getEdge arr e).tag with
                | wall w => rw [hte] at htw; exact htw
                | line i =>
                  rw [hte] at htw
                  obtain ⟨e', he'_lt, he'_nd, hte', he't, he'tag, he's, he'e⟩ := htw
                  have he'_ne_in : e' ≠ eIn := fun h ↦ he'_nd (h ▸ heIn_dang)
                  have he'_ne_lo : prevLoTwin ≠ some e' := fun h ↦ he'_nd (hlo_spec e' h).2.1
                  have he'_ne_hi : prevHiTwin ≠ some e' := fun h ↦ he'_nd (hhi_spec e' h).2.1
                  have he'_ne_out : e' ≠ eOut :=
                    fun h ↦ hne_ot (by rw [← hcore.heOut_eq, ← h, he't])
                  have he'_not_d' : e' ∉ dangling' := by
                    intro hm; rcases hdang'_sub e' hm with rfl | h | hot
                    · exact he'_ne_out rfl
                    · omega
                    · have heOut_nd : eOut ∉ dangling := fun hm0 ↦ by
                        rcases hdang_sub eOut hm0 with h | h | h
                        · exact hcore.hne_io h.symm
                        · exact (hcore.hlo_disj eOut h).2.2.1 rfl
                        · exact (hcore.hhi_disj eOut h).2.2.1 rfl
                      have htw_o := hbase.twin_comb eOut heOut_lt_arr heOut_nd
                      have htw0 := hinv0.edge_twin eOut hcore.heOut_lt0
                      cases hto : arr0.edges[eOut].tag with
                      | wall w =>
                        rw [twinOK_of_wall hto] at htw0; rw [getEdge_eq arr0 hcore.heOut_lt0,
                          htw0] at hot
                        cases hot
                      | line k =>
                        rw [twinOK_of_line hto] at htw0
                        obtain ⟨eo', _, heo't, _⟩ := htw0
                        rw [getEdge_eq arr0 hcore.heOut_lt0, heo't] at hot
                        injection hot with h'; subst h'
                        rw [hcore.heOut_eq, getEdge_eq arr0 hcore.heOut_lt0, hto] at htw_o
                        obtain ⟨e'', _, _, h1, h2, _⟩ := htw_o
                        rw [heo't] at h1
                        injection h1 with h1'; subst h1'
                        rw [he't] at h2; injection h2 with h2'; exact hne_out h2'
                  have hsame_e' : (getEdge res.ret.arr e').tag = (getEdge arr e').tag ∧
                      (getEdge res.ret.arr e').twin = (getEdge arr e').twin ∧
                      (getEdge res.ret.arr e').pStart = (getEdge arr e').pStart ∧
                      (getEdge res.ret.arr e').pEnd = (getEdge arr e').pEnd := by
                    by_cases hcB' : e' ∈ cB
                    · rw [hspec.edge_cB e' hcB' he'_lt]; exact ⟨rfl, rfl, rfl, rfl⟩
                    · rw [hspec.edge_other e' he'_lt he'_ne_in he'_ne_out he'_ne_lo he'_ne_hi hcB']
                      exact ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨e', by omega, he'_not_d', hte', ?_, ?_, ?_, ?_⟩
                  · rw [hsame_e'.2.1]; exact he't
                  · rw [hsame_e'.1]; exact he'tag
                  · rw [hsame_e'.2.2.1]; exact he's
                  · rw [hsame_e'.2.2.2]; exact he'e
  refine ⟨hcore.htime, hspec.faceId_eq, hspec.eInLo_eq, hspec.eOutHi_eq, hspec.leftWall_eq, ?_, ?_⟩
  · -- Branch 1: `res.ret.nextEnter = none`
    intro hnone
    rw [hspec.nextEnter_eq, hcore.heOut_eq] at hnone
    have htw0 := hinv0.edge_twin eOut hcore.heOut_lt0
    have heOut_tag : (getEdge arr0 eOut).tag = .wall .right := by
      cases htag : arr0.edges[eOut].tag with
      | wall w =>
        have hw := hcore.hwall_right w (by rw [getEdge_eq arr0 hcore.heOut_lt0]; exact htag)
        rw [getEdge_eq arr0 hcore.heOut_lt0, htag, hw]
      | line i =>
        rw [twinOK_of_line htag] at htw0; obtain ⟨_, _, ht, _⟩ := htw0
        rw [getEdge_eq arr0 hcore.heOut_lt0, ht] at hnone; cases hnone
    have hqOut_x : qOut.1 = box.M := by
      have hd := (edgeDirOK_of_wall_right heOut_tag).mp hcore.hg_out0.dir
      obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inl hcore.hout0)).1
      have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hd.1, hd.2.1] at h1; linarith
    have heOut_mem_rw : eOut ∈ arr0.rightWall :=
      hinv0.rightWall_cov eOut hcore.heOut_lt0
        (by rw [← getEdge_eq arr0 hcore.heOut_lt0]; exact heOut_tag)
    have hoh_not_rw : arr.edges.size + 1 ∉ arr0.rightWall := fun hm ↦ by
      have := (hinv0.rightWall_ok.mem_ok (arr.edges.size + 1) hm).1; omega
    have hrw_other : ∀ e ∈ arr0.rightWall, e ≠ eOut →
        e < res.ret.arr.edges.size ∧ (getEdge res.ret.arr e).tag = .wall .right ∧
        (getEdge res.ret.arr e).pStart = (getEdge arr0 e).pStart ∧
        (getEdge res.ret.arr e).pEnd = (getEdge arr0 e).pEnd := by
      intro e he hne
      have he_lt0 := (hinv0.rightWall_ok.mem_ok e he).1
      have htag_e0 : (getEdge arr0 e).tag = .wall .right := by
        rw [getEdge_eq arr0 he_lt0]; exact (hinv0.rightWall_ok.mem_ok e he).2
      have hsame_arr0 : (getEdge arr e).tag = .wall .right ∧
          (getEdge arr e).pStart = (getEdge arr0 e).pStart ∧
          (getEdge arr e).pEnd = (getEdge arr0 e).pEnd := by
        by_cases hv : (getEdge arr0 e).face ∈ visited
        · rcases hc.refines.visited_ref e he_lt0 hv with hkept | ⟨_, _, _, hcr, _⟩
          · exact ⟨by rw [hkept.1, htag_e0], hkept.2.1, hkept.2.2.1⟩
          · exfalso
            have hqe := segCrossPt_spec (by tauto :
              (lineSign ℓ (getEdge arr0 e).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr0 e).pEnd) ∨
              (0 < lineSign ℓ (getEdge arr0 e).pStart ∧ lineSign ℓ (getEdge arr0 e).pEnd < 0))
            have hde := (edgeDirOK_of_wall_right (hinv0.rightWall_ok.mem_ok e he).2).mp
              (hinv0.edge_geom e he_lt0).dir
            rw [getEdge_eq arr0 he_lt0] at hqe
            obtain ⟨s, hs0, hs1, hqs⟩ := hqe.1
            have hqx : (segCrossPt arr0.edges[e].pStart arr0.edges[e].pEnd ℓ).1 = box.M := by
              have h1 := congrArg Prod.fst hqs; dsimp only at h1
              rw [hde.1, hde.2.1] at h1; linarith
            have hqy : (segCrossPt arr0.edges[e].pStart arr0.edges[e].pEnd ℓ).2 =
                affEval ℓ box.M := by
              have h2 := hqe.2; simp only [lineSign_eq_sub] at h2; rw [hqx] at h2; linarith
            have hqOut_y : qOut.2 = affEval ℓ box.M := by
              have h2 := (segCrossPt_spec (Or.inl hcore.hout0)).2; simp only [lineSign_eq_sub] at h2
              rw [hqOut_x] at h2; linarith
            have hy_e : arr0.edges[e].pStart.2 < affEval ℓ box.M ∧
                affEval ℓ box.M < arr0.edges[e].pEnd.2 := by
              have h2 := congrArg Prod.snd hqs; dsimp only at h2
              rw [hqy] at h2; constructor <;> nlinarith [hde.2.2]
            have hy_o : (getEdge arr0 eOut).pStart.2 < affEval ℓ box.M ∧
                affEval ℓ box.M < (getEdge arr0 eOut).pEnd.2 := by
              obtain ⟨s', hs'0, hs'1, hqs'⟩ := (segCrossPt_spec (Or.inl hcore.hout0)).1
              have hdo := (edgeDirOK_of_wall_right heOut_tag).mp hcore.hg_out0.dir
              have h2 := congrArg Prod.snd hqs'; dsimp only at h2
              rw [hqOut_y] at h2; constructor <;> nlinarith [hdo.2.2]
            obtain ⟨k₁, hk₁, hk1e⟩ := List.getElem_of_mem he
            obtain ⟨k₂, hk₂, hk2e⟩ := List.getElem_of_mem heOut_mem_rw
            have hmono : ∀ a b (ha : a < arr0.rightWall.length) (hb : b < arr0.rightWall.length),
                a < b → (getEdge arr0 arr0.rightWall[a]).pEnd.2 ≤
                  (getEdge arr0 arr0.rightWall[b]).pStart.2 := by
              intro a b ha hb hab
              induction b with
              | zero => omega
              | succ b ih =>
                have hch := hinv0.rightWall_ok.chain b hb
                by_cases hEq : a = b
                · subst hEq; rw [hch]
                · have hle := ih (by omega) (by omega)
                  have hb_lt : b < arr0.rightWall.length := by omega
                  have hbl := (hinv0.rightWall_ok.mem_ok (arr0.rightWall[b]'hb_lt)
                    (List.getElem_mem hb_lt)).1
                  have hbt := (hinv0.rightWall_ok.mem_ok (arr0.rightWall[b]'hb_lt)
                    (List.getElem_mem hb_lt)).2
                  have hdb := (edgeDirOK_of_wall_right hbt).mp (hinv0.edge_geom _ hbl).dir
                  have hlt_b : (getEdge arr0 (arr0.rightWall[b]'hb_lt)).pStart.2 <
                      (getEdge arr0 (arr0.rightWall[b]'hb_lt)).pEnd.2 := by
                    rw [getEdge_eq arr0 hbl]; exact hdb.2.2
                  rw [← hch]; linarith
            have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rw [← hk1e, ← hk2e])
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · have hm := hmono k₁ k₂ hk₁ hk₂ hlt
              rw [hk1e, hk2e, getEdge_eq arr0 he_lt0] at hm; linarith
            · have hm := hmono k₂ k₁ hk₂ hk₁ hgt
              rw [hk1e, hk2e, getEdge_eq arr0 he_lt0] at hm; linarith
        · have hu := hc.unvisited_same (getEdge arr0 e).face
            (by rw [getEdge_eq arr0 he_lt0]; exact hinv0.edge_face_lt e he_lt0) hv
          have hm : e ∈ (arr0.faces.getD (getEdge arr0 e).face ⟨[]⟩).edges := by
            have hltf := hinv0.edge_face_lt e he_lt0
            simp only [getEdge_eq arr0 he_lt0, Array.getD, hltf, ↓reduceDIte]
            exact hinv0.edge_in_owner e he_lt0
          rw [hu.2 e hm]; exact ⟨htag_e0, rfl, rfl⟩
      have hne_in : e ≠ eIn := by
        intro h; subst h
        have hqIn_x : qIn.1 = box.M := by
          have hd := (edgeDirOK_of_wall_right htag_e0).mp hcore.hg_in0.dir
          obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inr heIn_cross)).1
          have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hd.1, hd.2.1] at h1; linarith
        linarith [hcore.hx_lt, heIn_q, hqOut_x]
      refine ⟨by omega, ?_⟩
      by_cases hcB : e ∈ cB
      · rw [hspec.edge_cB e hcB (by omega)]; exact hsame_arr0
      · by_cases hlo : prevLoTwin = some e
        · rw [hspec.edge_prev_lo e hlo]; exact hsame_arr0
        · by_cases hhi : prevHiTwin = some e
          · rw [hspec.edge_prev_hi e hhi]; exact hsame_arr0
          · rw [hspec.edge_other e (by omega) hne_in hne hlo hhi hcB]; exact hsame_arr0
    have hrw_cov' : ∀ e < res.ret.arr.edges.size, (getEdge res.ret.arr e).tag = .wall .right →
        e ∈ arr0.rightWall ∨ e = arr.edges.size + 1 := by
      intro e he htag
      by_cases h1 : e = arr.edges.size
      · subst h1; rw [hspec.edge_in_lo, hcore.heIn_eq] at htag; dsimp only at htag
        have hqIn_x : qIn.1 = box.M := by
          have hd := (edgeDirOK_of_wall_right htag).mp hcore.hg_in0.dir
          obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inr heIn_cross)).1
          have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hd.1, hd.2.1] at h1; linarith
        linarith [hcore.hx_lt, heIn_q, hqOut_x]
      · by_cases h2 : e = arr.edges.size + 1
        · exact Or.inr h2
        · by_cases h3 : e = arr.edges.size + 2
          · subst h3; rw [hspec.edge_chord_lo] at htag; cases htag
          · by_cases h4 : e = arr.edges.size + 3
            · subst h4; rw [hspec.edge_chord_hi] at htag; cases htag
            · have helt : e < arr.edges.size := by omega
              have htag_arr : (getEdge arr e).tag = .wall .right := by
                by_cases hin : e = eIn
                · subst hin; rw [hspec.edge_in_hi] at htag; exact htag
                · by_cases hout : e = eOut
                  · subst hout; rw [hspec.edge_out_lo] at htag; exact htag
                  · by_cases hcB : e ∈ cB
                    · rw [hspec.edge_cB e hcB helt] at htag; exact htag
                    · by_cases hlo : prevLoTwin = some e
                      · rw [hspec.edge_prev_lo e hlo] at htag; exact htag
                      · by_cases hhi : prevHiTwin = some e
                        · rw [hspec.edge_prev_hi e hhi] at htag; exact htag
                        · rw [hspec.edge_other e helt hin hout hlo hhi hcB] at htag; exact htag
              left; rw [← hc.rightWall_eq]; exact hbase.rightWall_cov e helt htag_arr
    rw [hspec.eOut_eq, hspec.eOutHi_eq]
    refine
      { core := hcore.core'
        twin_comb := fun e he ↦ by
          by_cases hout : e = eOut
          · subst hout; rw [hspec.edge_out_lo, hcore.heOut_eq, heOut_tag]
          · by_cases hoh : e = arr.edges.size + 1
            · subst hoh; rw [hspec.edge_out_hi, hcore.heOut_eq, heOut_tag]
            · have h := htwin_gen [] (fun _ h ↦ by simp at h) e he (by simp) hout hoh
                (by rw [hnone]; simp)
              cases hte : (getEdge res.ret.arr e).tag with
              | wall w => rw [hte] at h; exact h
              | line i =>
                rw [hte] at h; obtain ⟨e', he'_lt, _, hrest⟩ := h; exact ⟨e', he'_lt, hrest⟩
        eOut_mem := heOut_mem_rw
        eOutHi_lt := by omega
        eOutHi_not_rw := hoh_not_rw
        eOut_lt := by omega
        eOut_tag := by rw [hspec.edge_out_lo, hcore.heOut_eq, heOut_tag]
        eOutHi_tag := by rw [hspec.edge_out_hi, hcore.heOut_eq, heOut_tag]
        eOut_start := by rw [hspec.edge_out_lo, hcore.heOut_eq]
        eOut_end := by rw [hspec.edge_out_lo, hcore.heOut_eq]
        eOutHi_start := by rw [hspec.edge_out_hi, hcore.heOut_eq]
        eOutHi_end := by rw [hspec.edge_out_hi, hcore.heOut_eq]
        rw_other := hrw_other
        rw_cov := hrw_cov'
        cov_all := fun x h1 h2 h3 ↦ hcore.hcov_new x h1 (by rw [hqOut_x]; exact h2) h3
        lw_other := hcore.hlw_other
        lw_cov := hcore.hlw_cov
        eIn_tag := by rw [hspec.edge_in_hi, hcore.heIn_eq]
        eInLo_tag := by rw [hspec.edge_in_lo, hcore.heIn_eq]
        eIn_start := by rw [hspec.edge_in_hi, hcore.heIn_eq]
        eIn_end := by rw [hspec.edge_in_hi, hcore.heIn_eq]
        eInLo_start := by rw [hspec.edge_in_lo, hcore.heIn_eq]
        eInLo_end := by rw [hspec.edge_in_lo, hcore.heIn_eq]
        tag_pres := hcore.htag_pres }
  · -- Branch 2: `res.ret.nextEnter = some nextE`
    intro nextE hsome
    rw [hspec.nextEnter_eq, hcore.heOut_eq] at hsome
    have htw0 := hinv0.edge_twin eOut hcore.heOut_lt0
    cases htag_o : arr0.edges[eOut].tag with
    | wall w =>
      rw [twinOK_of_wall htag_o] at htw0; rw [getEdge_eq arr0 hcore.heOut_lt0,
        htw0] at hsome; cases hsome
    | line i =>
      rw [twinOK_of_line htag_o] at htw0
      obtain ⟨e', he'_lt0, he't, _, he'tag, he's, he'e, _⟩ := htw0
      rw [getEdge_eq arr0 hcore.heOut_lt0, he't] at hsome
      injection hsome with hne_eq; subst hne_eq
      have heOut_tag0 : (getEdge arr0 eOut).tag = .line i := by
        rw [getEdge_eq arr0 hcore.heOut_lt0, htag_o]
      have he'_tag0 : (getEdge arr0 e').tag = .line i := by
        rw [getEdge_eq arr0 he'_lt0, he'tag]
      have he'_s0 : (getEdge arr0 e').pStart = (getEdge arr0 eOut).pEnd := by
        rw [getEdge_eq arr0 he'_lt0, getEdge_eq arr0 hcore.heOut_lt0, he's]
      have he'_e0 : (getEdge arr0 e').pEnd = (getEdge arr0 eOut).pStart := by
        rw [getEdge_eq arr0 he'_lt0, getEdge_eq arr0 hcore.heOut_lt0, he'e]
      have he'_cross : 0 < lineSign ℓ (getEdge arr0 e').pStart ∧
          lineSign ℓ (getEdge arr0 e').pEnd < 0 := by
        rw [he'_s0, he'_e0]; exact ⟨hcore.hout0.2, hcore.hout0.1⟩
      have hq_eq : segCrossPt (getEdge arr0 e').pStart (getEdge arr0 e').pEnd ℓ = qOut := by
        rw [he'_s0, he'_e0]; exact segCrossPt_symm (Or.inl hcore.hout0)
      have hd_o := (edgeDirOK_of_line heOut_tag0).mp hcore.hg_out0.dir
      obtain ⟨hi, hs_o, he_o, _⟩ := hd_o
      have hxInt_eq : (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) = qOut.1 := by
        have hnonpar := (hgp.zone_hyps).1 L[i] (List.getElem_mem hi)
        have hq_sp := segCrossPt_spec (Or.inl hcore.hout0)
        obtain ⟨s, _, _, hqs⟩ := hq_sp.1
        have hq_on_i : affEval L[i] qOut.1 = qOut.2 := by
          have h1 := congrArg Prod.fst hqs; have h2 := congrArg Prod.snd hqs
          dsimp only at h1 h2; rw [h1, h2]; simp only [affEval_eq_mul_add] at hs_o he_o ⊢; nlinarith
        have hq_on_ℓ : affEval ℓ qOut.1 = qOut.2 := by
          have := hq_sp.2; simp only [lineSign_eq_sub] at this; linarith
        have hne_s : L[i].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr hnonpar
        simp only [affEval_eq_mul_add] at hq_on_i hq_on_ℓ
        field_simp [hne_s]; linarith
      have hvis_x_lt' : ∀ g ∈ visited', ∀ x, InCell L (σ0 g) (x, affEval ℓ x) → x < qOut.1 := by
        intro g hg x hx
        dsimp only [visited'] at hg; rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg0 | rfl
        · exact lt_trans (hbase.visited_x_lt g hg0 x hx) hcore.hx_lt
        · exact (hcore.hzone_bounds x hx).2 i heOut_tag0
      have he'_unvis : (getEdge arr0 e').face ∉ visited' := by
        intro hmem
        set f' := (getEdge arr0 e').face
        have hf' : f' < arr0.faces.size := by
          dsimp only [f']; rw [getEdge_eq arr0 he'_lt0]; exact hinv0.edge_face_lt e' he'_lt0
        have he'_mem0 : e' ∈ (arr0.faces[f']'hf').edges := by
          have := hinv0.edge_in_owner e' he'_lt0
          have hfe : arr0.edges[e'].face = f' := by dsimp only [f']; rw [getEdge_eq arr0 he'_lt0]
          simpa [hfe] using this
        obtain ⟨cA', eOut', cB', hrot', _, hout', _, hx_lt_f', _, _⟩ :=
          face_zone_split_unique hinv0 hgp hbox hf' he'_mem0 he'_cross.1 he'_cross.2
        have hg_e'0 : EdgeGeom L box (σ0 f') (getEdge arr0 e') := by
          rw [getEdge_eq arr0 he'_lt0]
          have hfe : arr0.edges[e'].face = f' := by dsimp only [f']; rw [getEdge_eq arr0 he'_lt0]
          have hg := hinv0.edge_geom e' he'_lt0; rw [hfe] at hg; exact hg
        have heOut'_mem0 : eOut' ∈ (arr0.faces[f']'hf').edges := by
          have hr := rotateToEdge_props he'_mem0 (hinv0.face_edges_nodup f' hf')
            (hinv0.face_cyc f' hf')
          exact hr.1.subset (by rw [hrot']; simp)
        have heOut'_lt0 := hinv0.face_edges_lt f' hf' eOut' heOut'_mem0
        have hg_o'0 : EdgeGeom L box (σ0 f') (getEdge arr0 eOut') := by
          rw [getEdge_eq arr0 heOut'_lt0]
          have hfe : arr0.edges[eOut'].face = f' := by
            have := hinv0.face_edges_owner f' hf' eOut' heOut'_mem0
            rwa [getEdge_eq arr0 heOut'_lt0] at this
          have hg := hinv0.edge_geom eOut' heOut'_lt0; rw [hfe] at hg; exact hg
        have hne_e'o' : e' ≠ eOut' := fun h ↦ by subst h; linarith [he'_cross.1, hout'.1]
        have htag_ne' : (getEdge arr0 e').tag ≠ (getEdge arr0 eOut').tag := by
          have hnd_t := hinv0.face_tags_nodup f' hf'
          obtain ⟨k₁, hk₁, hk1e⟩ := List.getElem_of_mem he'_mem0
          obtain ⟨k₂, hk₂, hk2e⟩ := List.getElem_of_mem heOut'_mem0
          intro heqt
          set es' := (arr0.faces[f']'hf').edges
          have htl : (es'.map (fun e ↦ (getEdge arr0 e).tag))[k₁]'(by simp [hk₁]) =
              (es'.map (fun e ↦ (getEdge arr0 e).tag))[k₂]'(by simp [hk₂]) := by
            simp [es', hk1e, hk2e, heqt]
          have hk_eq := (List.Nodup.getElem_inj_iff hnd_t).mp htl
          subst hk_eq; exact hne_e'o' (by rw [← hk1e, ← hk2e])
        have hzi := (zone_face_x_interval hbox hg_e'0 hg_o'0 htag_ne' he'_cross hout' hx_lt_f').1
        set qOut' := segCrossPt (getEdge arr0 eOut').pStart (getEdge arr0 eOut').pEnd ℓ
        have hlt_q : qOut.1 < qOut'.1 := by rw [← hq_eq]; exact hx_lt_f'
        have hxm_cell := hzi ((qOut.1 + qOut'.1) / 2) (by rw [hq_eq]; linarith) (by linarith)
        have hlt_bad := hvis_x_lt' f' hmem ((qOut.1 + qOut'.1) / 2) hxm_cell
        linarith
      have hrw_ok' : WallChainOK res.ret.arr .right (box.M, -box.Y) (box.M, box.Y)
          res.ret.arr.rightWall := by
        rw [hspec.rightWall_eq]
        have hrw0 := hbase.rightWall_ok
        have hrw_pts : ∀ e ∈ arr.rightWall,
            e < res.ret.arr.edges.size ∧ (getEdge res.ret.arr e).tag = .wall .right ∧
            (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
            (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd := by
          intro e he
          have hlt := (hrw0.mem_ok e he).1
          have htag : (getEdge arr e).tag = .wall .right := by
            rw [getEdge_eq arr hlt]; exact (hrw0.mem_ok e he).2
          have hne_in : e ≠ eIn := by
            intro h; subst h; rw [hcore.heIn_eq] at htag
            have hqIn_x : qIn.1 = box.M := by
              have hd := (edgeDirOK_of_wall_right htag).mp hcore.hg_in0.dir
              obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inr heIn_cross)).1
              have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hd.1, hd.2.1] at h1; linarith
            have hqOut_box := closedBox_of_onOpenSeg hcore.hg_out0.start_box hcore.hg_out0.end_box
              (segCrossPt_spec (Or.inl hcore.hout0)).1
            linarith [hqOut_box.2.1, hcore.hx_lt, heIn_q]
          have hne_out : e ≠ eOut := fun h ↦ by
            subst h; rw [hcore.heOut_eq, heOut_tag0] at htag; cases htag
          refine ⟨by omega, ?_⟩
          by_cases hcB : e ∈ cB
          · rw [hspec.edge_cB e hcB hlt]; exact ⟨htag, rfl, rfl⟩
          · by_cases hlo : prevLoTwin = some e
            · rw [hspec.edge_prev_lo e hlo]; exact ⟨htag, rfl, rfl⟩
            · by_cases hhi : prevHiTwin = some e
              · rw [hspec.edge_prev_hi e hhi]; exact ⟨htag, rfl, rfl⟩
              · rw [hspec.edge_other e hlt hne_in hne_out hlo hhi hcB]; exact ⟨htag, rfl, rfl⟩
        exact
          { ne_nil := hrw0.ne_nil
            nodup := hrw0.nodup
            mem_ok := fun e he ↦ ⟨(hrw_pts e he).1, by
              rw [← getEdge_eq res.ret.arr (hrw_pts e he).1]; exact (hrw_pts e he).2.1⟩
            first_start := by
              rw [(hrw_pts _ (List.getElem_mem _)).2.2.1]; exact hrw0.first_start
            last_end := by
              rw [(hrw_pts _ (List.getElem_mem _)).2.2.2]; exact hrw0.last_end
            chain := fun k hk ↦ by
              rw [(hrw_pts _ (List.getElem_mem _)).2.2.2, (hrw_pts _ (List.getElem_mem _)).2.2.1]
              exact hrw0.chain k hk }
      have hrw_cov' : ∀ e < res.ret.arr.edges.size, (getEdge res.ret.arr e).tag = .wall .right →
          e ∈ res.ret.arr.rightWall := by
        intro e he htag; rw [hspec.rightWall_eq]
        by_cases h1 : e = arr.edges.size
        · subst h1; rw [hspec.edge_in_lo, hcore.heIn_eq] at htag; dsimp only at htag
          have hqIn_x : qIn.1 = box.M := by
            have hd := (edgeDirOK_of_wall_right htag).mp hcore.hg_in0.dir
            obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inr heIn_cross)).1
            have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hd.1, hd.2.1] at h1; linarith
          have hqOut_box := closedBox_of_onOpenSeg hcore.hg_out0.start_box hcore.hg_out0.end_box
            (segCrossPt_spec (Or.inl hcore.hout0)).1
          linarith [hqOut_box.2.1, hcore.hx_lt, heIn_q]
        · by_cases h2 : e = arr.edges.size + 1
          · subst h2; rw [hspec.edge_out_hi, hcore.heOut_eq, heOut_tag0] at htag; cases htag
          · by_cases h3 : e = arr.edges.size + 2
            · subst h3; rw [hspec.edge_chord_lo] at htag; cases htag
            · by_cases h4 : e = arr.edges.size + 3
              · subst h4; rw [hspec.edge_chord_hi] at htag; cases htag
              · have helt : e < arr.edges.size := by omega
                have htag_arr : (getEdge arr e).tag = .wall .right := by
                  by_cases hin : e = eIn
                  · subst hin; rw [hspec.edge_in_hi] at htag; exact htag
                  · by_cases hout : e = eOut
                    · subst hout; rw [hspec.edge_out_lo] at htag; exact htag
                    · by_cases hcB : e ∈ cB
                      · rw [hspec.edge_cB e hcB helt] at htag; exact htag
                      · by_cases hlo : prevLoTwin = some e
                        · rw [hspec.edge_prev_lo e hlo] at htag; exact htag
                        · by_cases hhi : prevHiTwin = some e
                          · rw [hspec.edge_prev_hi e hhi] at htag; exact htag
                          · rw [hspec.edge_other e helt hin hout hlo hhi hcB] at htag; exact htag
                exact hbase.rightWall_cov e helt htag_arr
      rw [hspec.eOut_eq, hspec.eOutHi_eq]
      refine
        { x_gt := by rw [hq_eq]; exact hcore.hx_lt
          base' :=
            { core := hcore.core'
              twin_comb := fun e he hnd' ↦
                htwin_gen [eOut, arr.edges.size + 1, e'] (fun x hx ↦ by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (by rw [getEdge_eq arr0 hcore.heOut_lt0, he't])))
                  e he hnd' (fun h ↦ hnd' (by simp [h])) (fun h ↦ hnd' (by simp [h]))
                  (fun h ↦ hnd' (by
                    rw [getEdge_eq arr0 hcore.heOut_lt0, he't] at h
                    injection h with h'; simp [h']))
              rightWall_ok := hrw_ok'
              rightWall_cov := hrw_cov'
              visited_x_lt := fun g hg x hx ↦ by rw [hq_eq]; exact hvis_x_lt' g hg x hx
              cov_left := fun x h1 h2 h3 ↦ by rw [hq_eq] at h2; exact hcore.hcov_new x h1 h2 h3 }
          nextE_lt0 := he'_lt0
          nextE_unvis := he'_unvis
          nextE_line := ⟨⟨i, hi⟩, he'_tag0, by rw [hq_eq]; exact hxInt_eq⟩
          nextE_cross := he'_cross
          eOut_lt := by omega
          eOutHi_lt := by omega
          eOut_ne := by omega
          eOut_spec :=
            ⟨by rw [hspec.edge_out_lo], by rw [hspec.edge_out_lo]; dsimp only [visited']; simp,
             by rw [hspec.edge_out_lo, hcore.heOut_eq, heOut_tag0, he'_tag0],
             by rw [hspec.edge_out_lo, hcore.heOut_eq, he'_e0],
             by rw [hspec.edge_out_lo, hcore.heOut_eq, hq_eq]⟩
          eOutHi_spec :=
            ⟨by rw [hspec.edge_out_hi],
             by rw [hspec.edge_out_hi]; dsimp only; have := hc.faces_size; omega,
             by rw [hspec.edge_out_hi, hcore.heOut_eq, heOut_tag0, he'_tag0],
             by rw [hspec.edge_out_hi, hcore.heOut_eq, hq_eq],
             by rw [hspec.edge_out_hi, hcore.heOut_eq, he'_s0]⟩
          leftWall_eq := hspec.leftWall_eq
          lw_other := hcore.hlw_other
          lw_cov := hcore.hlw_cov
          eIn_tag := by rw [hspec.edge_in_hi, hcore.heIn_eq]
          eInLo_tag := by rw [hspec.edge_in_lo, hcore.heIn_eq]
          eIn_start := by rw [hspec.edge_in_hi, hcore.heIn_eq]
          eIn_end := by rw [hspec.edge_in_hi, hcore.heIn_eq]
          eInLo_start := by rw [hspec.edge_in_lo, hcore.heIn_eq]
          eInLo_end := by rw [hspec.edge_in_lo, hcore.heIn_eq]
          tag_pres := hcore.htag_pres }

/-! ### Section 2: Inductive Specification for `walkZoneM` -/

/-- Full inductive invariant maintained on entry to every recursive call of `walkZoneM`. -/
structure WalkStepInv (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (arr : Arrangement) (visited : List ℕ) (crossLines : List (Fin L.length))
    (xCur : ℝ) (eIn prevLo prevHi : ℕ) : Prop where
  /-- Base walk invariant with dangling triple `[prevLo, prevHi, eIn]`. -/
  base : BaseWalkInv L ℓ box arr0 σ0 arr visited xCur [prevLo, prevHi, eIn]
  /-- Crossed lines so far are pairwise distinct. -/
  cross_nodup : crossLines.Nodup
  /-- Every crossed line intersects `ℓ` at or left of `xCur`. -/
  cross_le : ∀ j ∈ crossLines, (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) ≤ xCur
  /-- Left-wall chain already split to length `L.length + 2`. -/
  leftWall_ok : WallChainOK arr .left (-box.M, box.Y) (-box.M, -box.Y) arr.leftWall
  /-- Exact left-wall length `L.length + 2`. -/
  leftWall_len : arr.leftWall.length = L.length + 2
  /-- Every left-wall edge lies in `arr.leftWall`. -/
  leftWall_cov : ∀ e < arr.edges.size, (getEdge arr e).tag = .wall .left → e ∈ arr.leftWall
  /-- Entry edge index is valid in `arr0`. -/
  eIn_lt : eIn < arr0.edges.size
  /-- Entered face has not yet been visited. -/
  eIn_face_unvis : (getEdge arr0 eIn).face ∉ visited
  /-- Entry edge lies on some line `L[i]` intersecting `ℓ` at `xCur`. -/
  eIn_line : ∃ i : Fin L.length, (getEdge arr0 eIn).tag = .line i.1 ∧
    (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) = xCur ∧ i ∈ crossLines
  /-- Entry edge strictly crosses `ℓ` from above to below. -/
  eIn_cross : 0 < lineSign ℓ (getEdge arr0 eIn).pStart ∧ lineSign ℓ (getEdge arr0 eIn).pEnd < 0
  /-- Entry crossing `x`-coordinate equals `xCur`. -/
  eIn_q : (segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ).1 = xCur
  /-- Lower previous exit edge is in bounds. -/
  prevLo_lt : prevLo < arr.edges.size
  /-- Upper previous exit edge is in bounds. -/
  prevHi_lt : prevHi < arr.edges.size
  /-- Previous exit edges are distinct. -/
  prevLo_ne_hi : prevLo ≠ prevHi
  /-- Geometry and dangling state of `prevLo`. -/
  prevLo_spec : (getEdge arr prevLo).twin = none ∧
    (getEdge arr prevLo).face ∈ visited ∧
    (getEdge arr prevLo).tag = (getEdge arr0 eIn).tag ∧
    (getEdge arr prevLo).pStart = (getEdge arr0 eIn).pEnd ∧
    (getEdge arr prevLo).pEnd = segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  /-- Geometry and dangling state of `prevHi`. -/
  prevHi_spec : (getEdge arr prevHi).twin = none ∧
    arr0.faces.size ≤ (getEdge arr prevHi).face ∧
    (getEdge arr prevHi).tag = (getEdge arr0 eIn).tag ∧
    (getEdge arr prevHi).pStart = segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ ∧
    (getEdge arr prevHi).pEnd = (getEdge arr0 eIn).pStart

/-- Induction theorem for `walkZoneM`: whenever `WalkStepInv` holds and `crossLines.length + fuel
≥ L.length + 1`, `walkZoneM` terminates on the right wall, satisfies `FinishedWalkInv`, and spends
at most the sum of `3 * |f.edges| + 1` over the newly visited zone faces `extra`. -/
theorem walkZoneM_spec {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr0 : Arrangement} {σ0 : ℕ → (Fin L.length → Bool)}
    (hinv0 : ArrInvWith L box arr0 σ0) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ])) :
    ∀ (fuel : ℕ) (arr : Arrangement) (visited : List ℕ) (crossLines : List (Fin L.length))
      (xCur : ℝ) (eIn prevLo prevHi : ℕ),
      WalkStepInv L ℓ box arr0 σ0 arr visited crossLines xCur eIn prevLo prevHi →
      L.length + 1 ≤ crossLines.length + fuel →
      let res := walkZoneM ℓ L.length fuel arr eIn prevLo prevHi
      ∃ extra : List ℕ,
        FinishedWalkInv L ℓ box arr0 σ0 res.ret.1 (visited ++ extra) res.ret.2.1 res.ret.2.2 ∧
        res.time ≤ (extra.map (fun f ↦ 3 * (arr0.faces.getD f ⟨[]⟩).edges.length + 1)).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro arr visited crossLines xCur eIn prevLo prevHi hst hfuel
    exfalso
    have hle : crossLines.length ≤ L.length := by
      have hcard := List.toFinset_card_of_nodup hst.cross_nodup
      have hsub := Finset.card_le_univ crossLines.toFinset
      simp only [Fintype.card_fin] at hsub; omega
    omega
  | succ fuel ih =>
    intro arr visited crossLines xCur eIn prevLo prevHi hst hfuel
    have htr := splitOneFace_transition hinv0 hgp hbox hst.base hst.eIn_lt hst.eIn_face_unvis
      hst.eIn_cross hst.eIn_q (by simp)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl)
      (fun t ht ↦ by injection ht with h; subst h; exact ⟨hst.prevLo_lt, by simp, hst.prevLo_spec⟩)
      (fun t ht ↦ by injection ht with h; subst h; exact ⟨hst.prevHi_lt, by simp, hst.prevHi_spec⟩)
      (fun h ↦ by cases h) (by simp)
    obtain ⟨htime, _, _, _, hlw_eq, hbr_none, hbr_some⟩ := htr
    set r := (splitOneFaceM arr ℓ L.length eIn (some prevLo) (some prevHi)).ret
    set f := (getEdge arr0 eIn).face
    -- Left-wall preservation helper across any interior step (`eIn` is `.line i`, not `.left`).
    have hlw_pres :
        (∀ e, e < arr.edges.size → e ≠ eIn → (getEdge arr e).tag = .wall .left →
          (getEdge r.arr e).tag = .wall .left ∧
          (getEdge r.arr e).pStart = (getEdge arr e).pStart ∧
          (getEdge r.arr e).pEnd = (getEdge arr e).pEnd) →
        (∀ e < r.arr.edges.size, (getEdge r.arr e).tag = .wall .left →
          e < arr.edges.size ∨ e = arr.edges.size) →
        (∀ e < arr.edges.size, (getEdge r.arr e).tag = (getEdge arr e).tag) →
        (getEdge r.arr arr.edges.size).tag = (getEdge arr0 eIn).tag →
        r.arr.edges.size = arr.edges.size + 4 →
        WallChainOK r.arr .left (-box.M, box.Y) (-box.M, -box.Y) r.arr.leftWall ∧
        r.arr.leftWall.length = L.length + 2 ∧
        (∀ e < r.arr.edges.size, (getEdge r.arr e).tag = .wall .left → e ∈ r.arr.leftWall) := by
      intro hlw_o hlw_c htag_p heInLo_t hesz
      obtain ⟨i0, hi0_tag, _, _⟩ := hst.eIn_line
      have heIn_not_lw : ∀ e ∈ arr.leftWall, e ≠ eIn := fun e he heq ↦ by
        subst e
        have hlt := (hst.leftWall_ok.mem_ok eIn he).1
        have htg : (getEdge arr eIn).tag = .wall .left := by
          rw [getEdge_eq arr hlt]; exact (hst.leftWall_ok.mem_ok eIn he).2
        have hu := hst.base.core.unvisited_same f
          (by dsimp only [f]; rw [getEdge_eq arr0 hst.eIn_lt]
              exact hinv0.edge_face_lt eIn hst.eIn_lt)
          hst.eIn_face_unvis
        have hm : eIn ∈ (arr0.faces.getD f ⟨[]⟩).edges := by
          have hltf := hinv0.edge_face_lt eIn hst.eIn_lt
          have := hinv0.edge_in_owner eIn hst.eIn_lt
          dsimp only [f]; simp only [getEdge_eq arr0 hst.eIn_lt, Array.getD, hltf, ↓reduceDIte]
          exact this
        rw [hu.2 eIn hm, hi0_tag] at htg; cases htg
      have hlw_pts : ∀ e ∈ arr.leftWall,
          e < r.arr.edges.size ∧ (getEdge r.arr e).tag = .wall .left ∧
          (getEdge r.arr e).pStart = (getEdge arr e).pStart ∧
          (getEdge r.arr e).pEnd = (getEdge arr e).pEnd := fun e he ↦ by
        have hlt := (hst.leftWall_ok.mem_ok e he).1
        have htg : (getEdge arr e).tag = .wall .left := by
          rw [getEdge_eq arr hlt]; exact (hst.leftWall_ok.mem_ok e he).2
        exact ⟨by omega, hlw_o e hlt (heIn_not_lw e he) htg⟩
      refine ⟨?_, by rw [hlw_eq]; exact hst.leftWall_len, ?_⟩
      · rw [hlw_eq]
        exact
          { ne_nil := hst.leftWall_ok.ne_nil
            nodup := hst.leftWall_ok.nodup
            mem_ok := fun e he ↦ ⟨(hlw_pts e he).1, by
              rw [← getEdge_eq r.arr (hlw_pts e he).1]; exact (hlw_pts e he).2.1⟩
            first_start := by
              rw [(hlw_pts _ (List.getElem_mem _)).2.2.1]; exact hst.leftWall_ok.first_start
            last_end := by
              rw [(hlw_pts _ (List.getElem_mem _)).2.2.2]; exact hst.leftWall_ok.last_end
            chain := fun k hk ↦ by
              rw [(hlw_pts _ (List.getElem_mem _)).2.2.2, (hlw_pts _ (List.getElem_mem _)).2.2.1]
              exact hst.leftWall_ok.chain k hk }
      · intro e he htg; rw [hlw_eq]
        rcases hlw_c e he htg with hlt | heq
        · exact hst.leftWall_cov e hlt (by rw [← htag_p e hlt]; exact htg)
        · subst heq; rw [heInLo_t, hi0_tag] at htg; cases htg
    dsimp only
    rw [walkZoneM_succ]
    simp only [TimeM.ret_bind, TimeM.time_bind]
    cases hne : r.nextEnter with
    | none =>
      have hfin := hbr_none hne
      have hesz : r.arr.edges.size = arr.edges.size + 4 := by
        have h1 := hfin.core.edges_size; have h2 := hst.base.core.edges_size
        simp only [List.length_append, List.length_singleton] at h1; omega
      obtain ⟨hlw_ok', hlw_len', hlw_cov'⟩ :=
        hlw_pres hfin.lw_other hfin.lw_cov hfin.tag_pres hfin.eInLo_tag hesz
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      refine ⟨[f], ?_, by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact htime⟩
      exact
        { core := hfin.core
          twin_comb := hfin.twin_comb
          leftWall_ok := hlw_ok'
          leftWall_len := hlw_len'
          leftWall_cov := hlw_cov'
          eOutF_mem := hfin.eOut_mem
          eOutHiF_lt := hfin.eOutHi_lt
          eOutHiF_not_rw := hfin.eOutHi_not_rw
          eOutF_lt := hfin.eOut_lt
          eOutF_tag := hfin.eOut_tag
          eOutHiF_tag := hfin.eOutHi_tag
          eOutF_start := hfin.eOut_start
          eOutF_end := hfin.eOut_end
          eOutHiF_start := hfin.eOutHi_start
          eOutHiF_end := hfin.eOutHi_end
          rw_other := hfin.rw_other
          rightWall_cov := hfin.rw_cov
          cov_all := hfin.cov_all }
    | some nextE =>
      have hnx := hbr_some nextE hne
      have hesz : r.arr.edges.size = arr.edges.size + 4 := by
        have h1 := hnx.base'.core.edges_size; have h2 := hst.base.core.edges_size
        simp only [List.length_append, List.length_singleton] at h1; omega
      obtain ⟨hlw_ok', hlw_len', hlw_cov'⟩ :=
        hlw_pres hnx.lw_other hnx.lw_cov hnx.tag_pres hnx.eInLo_tag hesz
      obtain ⟨i_nx, hi_nx_tag, hi_nx_x⟩ := hnx.nextE_line
      have hi_not_in : i_nx ∉ crossLines := fun hm ↦ by
        have hle := hst.cross_le i_nx hm
        linarith [hnx.x_gt, hi_nx_x]
      have hcross'_nd : (i_nx :: crossLines).Nodup :=
        List.nodup_cons.mpr ⟨hi_not_in, hst.cross_nodup⟩
      have hcross'_le : ∀ j ∈ i_nx :: crossLines,
          (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) ≤
            (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1 := by
        intro j hj; rcases List.mem_cons.mp hj with rfl | hm
        · exact le_of_eq hi_nx_x
        · exact le_of_lt (lt_of_le_of_lt (hst.cross_le j hm) hnx.x_gt)
      have hst' : WalkStepInv L ℓ box arr0 σ0 r.arr (visited ++ [f]) (i_nx :: crossLines)
          (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
          nextE r.eOut r.eOutHi :=
        { base := hnx.base'
          cross_nodup := hcross'_nd
          cross_le := hcross'_le
          leftWall_ok := hlw_ok'
          leftWall_len := hlw_len'
          leftWall_cov := hlw_cov'
          eIn_lt := hnx.nextE_lt0
          eIn_face_unvis := hnx.nextE_unvis
          eIn_line := ⟨i_nx, hi_nx_tag, hi_nx_x, List.mem_cons_self⟩
          eIn_cross := hnx.nextE_cross
          eIn_q := rfl
          prevLo_lt := hnx.eOut_lt
          prevHi_lt := hnx.eOutHi_lt
          prevLo_ne_hi := hnx.eOut_ne
          prevLo_spec := hnx.eOut_spec
          prevHi_spec := hnx.eOutHi_spec }
      have hfuel' : L.length + 1 ≤ (i_nx :: crossLines).length + fuel := by
        simp only [List.length_cons]; omega
      obtain ⟨extra, hfin', htime'⟩ := ih r.arr (visited ++ [f]) (i_nx :: crossLines)
        (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
        nextE r.eOut r.eOutHi hst' hfuel'
      refine ⟨f :: extra, ?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using hfin'
      · simp only [List.map_cons, List.sum_cons]
        dsimp only [r] at htime'
        omega

end Papers.arxiv_2401_02897
