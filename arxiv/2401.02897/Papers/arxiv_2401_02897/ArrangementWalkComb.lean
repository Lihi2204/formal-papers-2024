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

public import Papers.arxiv_2401_02897.ArrangementWalkBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Combinatorial & Geometric Preservation for Single-Face Zone Splits

This module proves `splitOneFace_core`, which updates `WalkCoreInv` (sizes, face/edge ownership,
tag distinctness, cyclic continuity, `EdgeGeom` on visited/new faces, top/bottom walls, left-wall
preservation, `PartialRefines`, and `ℓ`-interval coverage) across a single `splitOneFaceM` step.

## Main definitions

- `SplitCoreSpec`: structured postcondition for one `splitOneFaceM` call.

## Main results

- `splitOneFace_core`: proves `SplitCoreSpec` for any valid pre-step state.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-- Structured postcondition proved by `splitOneFace_core` for one `splitOneFaceM` step. -/
structure SplitCoreSpec (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 arr : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (visited : List ℕ) (xCur : ℝ) (eIn : ℕ) (prevLoTwin prevHiTwin : Option ℕ)
    (cA : List ℕ) (eOut : ℕ) (cB : List ℕ) (res : TimeM ℕ SplitFaceResult) : Prop where
  /-- Entered face index is valid in `arr0`. -/
  hf : (getEdge arr0 eIn).face < arr0.faces.size
  /-- Entered face lies in the zone of `ℓ`. -/
  hzone : CellInZone L ℓ (σ0 (getEdge arr0 eIn).face)
  /-- Full frame specification of `splitOneFaceM`. -/
  hspec : SplitOneFaceSpec arr ℓ L.length eIn prevLoTwin prevHiTwin
    (getEdge arr0 eIn).face cA eOut cB res
  /-- Time bound charged to the original edge count of the entered face. -/
  htime : res.time ≤ 3 * (arr0.faces.getD (getEdge arr0 eIn).face ⟨[]⟩).edges.length + 1
  /-- Exit edge index is valid in `arr0`. -/
  heOut_lt0 : eOut < arr0.edges.size
  /-- Exit edge belongs to the entered face in `arr0`. -/
  heOut_face0 : (getEdge arr0 eOut).face = (getEdge arr0 eIn).face
  /-- Exit edge was unmodified before this step. -/
  heOut_eq : getEdge arr eOut = getEdge arr0 eOut
  /-- Entry edge was unmodified before this step. -/
  heIn_eq : getEdge arr eIn = getEdge arr0 eIn
  /-- Exit edge strictly crosses `ℓ` from below to above. -/
  hout0 : lineSign ℓ (getEdge arr0 eOut).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr0 eOut).pEnd
  /-- Entry and exit edge IDs are distinct. -/
  hne_io : eIn ≠ eOut
  /-- Entry and exit carrier tags are distinct. -/
  htag_ne_io : (getEdge arr0 eIn).tag ≠ (getEdge arr0 eOut).tag
  /-- Crossing `x`-coordinate strictly increases across the face. -/
  hx_lt : xCur < (segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ).1
  /-- If `eOut` lies on a box wall, it must be the right wall. -/
  hwall_right : ∀ w : Wall, (getEdge arr0 eOut).tag = .wall w → w = .right
  /-- Entry edge satisfies `EdgeGeom` in `arr0`. -/
  hg_in0 : EdgeGeom L box (σ0 (getEdge arr0 eIn).face) (getEdge arr0 eIn)
  /-- Exit edge satisfies `EdgeGeom` in `arr0`. -/
  hg_out0 : EdgeGeom L box (σ0 (getEdge arr0 eIn).face) (getEdge arr0 eOut)
  /-- Previous lower exit edge is disjoint from `{eIn, eOut} ∪ cB`. -/
  hlo_disj : ∀ t, prevLoTwin = some t → t < arr.edges.size ∧ t ≠ eIn ∧ t ≠ eOut ∧ t ∉ cB
  /-- Previous upper exit edge is disjoint from `{eIn, eOut} ∪ cB`. -/
  hhi_disj : ∀ t, prevHiTwin = some t → t < arr.edges.size ∧ t ≠ eIn ∧ t ≠ eOut ∧ t ∉ cB
  /-- Updated `WalkCoreInv` for `visited ++ [f]`. -/
  core' : WalkCoreInv L ℓ box arr0 σ0 res.ret.arr (visited ++ [(getEdge arr0 eIn).face])
  /-- Any `x` where `ℓ` visits cell `σ0 f` lies strictly between line-entry and line-exit `x`. -/
  hzone_bounds : ∀ x, InCell L (σ0 (getEdge arr0 eIn).face) (x, affEval ℓ x) →
    (∀ i, (getEdge arr0 eIn).tag = .line i →
      (segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ).1 < x) ∧
    (∀ i, (getEdge arr0 eOut).tag = .line i →
      x < (segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ).1)
  /-- Interval coverage along `ℓ` extends strictly up to `qOut.1`. -/
  hcov_new : ∀ x, -box.M < x →
    x < (segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ).1 →
    (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
    ∃ g ∈ visited ++ [(getEdge arr0 eIn).face], InCell L (σ0 g) (x, affEval ℓ x)
  /-- Non-entry left-wall edges preserve tag and endpoints. -/
  hlw_other : ∀ e, e < arr.edges.size → e ≠ eIn → (getEdge arr e).tag = .wall .left →
    (getEdge res.ret.arr e).tag = .wall .left ∧
    (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
    (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd
  /-- Any left-wall edge in `res.ret.arr` was pre-existing or equals the new `arr.edges.size`. -/
  hlw_cov : ∀ e < res.ret.arr.edges.size, (getEdge res.ret.arr e).tag = .wall .left →
    e < arr.edges.size ∨ e = arr.edges.size
  /-- Every pre-existing edge preserves its carrier tag across `splitOneFaceM`. -/
  htag_pres : ∀ e < arr.edges.size, (getEdge res.ret.arr e).tag = (getEdge arr e).tag

/-- Proves `SplitCoreSpec` across one call to `splitOneFaceM` on an unvisited zone face. -/
theorem splitOneFace_core {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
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
    (hlo_spec : ∀ t, prevLoTwin = some t →
      t < arr.edges.size ∧ (getEdge arr t).face ∈ visited)
    (hhi_spec : ∀ t, prevHiTwin = some t →
      t < arr.edges.size ∧ arr0.faces.size ≤ (getEdge arr t).face)
    (hnone_wall : prevLoTwin = none → xCur = -box.M) :
    ∃ (cA : List ℕ) (eOut : ℕ) (cB : List ℕ),
      SplitCoreSpec L ℓ box arr0 arr σ0 visited xCur eIn prevLoTwin prevHiTwin cA eOut cB
        (splitOneFaceM arr ℓ L.length eIn prevLoTwin prevHiTwin) := by
  have hc := hbase.core
  set f := (getEdge arr0 eIn).face
  have hf : f < arr0.faces.size := by
    dsimp only [f]; rw [getEdge_eq arr0 heIn_lt]; exact hinv0.edge_face_lt eIn heIn_lt
  have hf_lt_arr : f < arr.faces.size := by have := hc.faces_size; omega
  have heIn_mem0 : eIn ∈ (arr0.faces[f]'hf).edges := by
    have := hinv0.edge_in_owner eIn heIn_lt
    have hfe : arr0.edges[eIn].face = f := by dsimp only [f]; rw [getEdge_eq arr0 heIn_lt]
    simpa [hfe] using this
  have hunvis_f := hc.unvisited_same f hf heIn_unvis
  have hface_f_eq : arr.faces[f]'hf_lt_arr = arr0.faces[f]'hf := by
    have h1 := hunvis_f.1
    simp only [Array.getD, hf, hf_lt_arr, ↓reduceDIte] at h1
    exact h1
  have hedge_f_eq : ∀ e ∈ (arr0.faces[f]'hf).edges, getEdge arr e = getEdge arr0 e := by
    intro e he; exact hunvis_f.2 e (by simp [hf, he])
  have heIn_eq : getEdge arr eIn = getEdge arr0 eIn := hedge_f_eq eIn heIn_mem0
  obtain ⟨cA, eOut, cB, hrot0, hcA0, hout0, hcB0, hx_lt, hzone_f, hwall_right⟩ :=
    face_zone_split_unique hinv0 hgp hbox hf heIn_mem0 heIn_cross.1 heIn_cross.2
  have hrot_props :=
    rotateToEdge_props heIn_mem0 (hinv0.face_edges_nodup f hf) (hinv0.face_cyc f hf)
  obtain ⟨hperm0, _, hnd_rot0, _, hcyc_rot0⟩ := hrot_props
  rw [hrot0] at hperm0 hnd_rot0 hcyc_rot0
  have hmem_rot : ∀ e ∈ eIn :: cA ++ eOut :: cB, e ∈ (arr0.faces[f]'hf).edges :=
    fun e he ↦ hperm0.subset he
  have heOut_mem0 : eOut ∈ (arr0.faces[f]'hf).edges := hmem_rot eOut (by simp)
  have heOut_lt0 : eOut < arr0.edges.size := hinv0.face_edges_lt f hf eOut heOut_mem0
  have heOut_eq : getEdge arr eOut = getEdge arr0 eOut := hedge_f_eq eOut heOut_mem0
  have heOut_face0 : (getEdge arr0 eOut).face = f := hinv0.face_edges_owner f hf eOut heOut_mem0
  have hsz_mono : arr0.edges.size ≤ arr.edges.size := by have := hc.edges_size; omega
  have heIn_lt_arr : eIn < arr.edges.size := by omega
  have heOut_lt_arr : eOut < arr.edges.size := by omega
  have hne_io : eIn ≠ eOut := fun h ↦ by subst h; linarith [heIn_cross.1, hout0.1]
  have hnd_tail : (cA ++ eOut :: cB).Nodup := (List.nodup_cons.mp hnd_rot0).2
  have hnd_split := List.nodup_append.mp hnd_tail
  have hnot_in_cB : eIn ∉ cB := fun h ↦ (List.nodup_cons.mp hnd_rot0).1 (by simp [h])
  have hnot_out_cB : eOut ∉ cB := (List.nodup_cons.mp hnd_split.2.1).1
  have hnot_in_cA : eIn ∉ cA := fun h ↦ (List.nodup_cons.mp hnd_rot0).1 (by simp [h])
  have hnot_out_cA : eOut ∉ cA := fun hm ↦ hnd_split.2.2 eOut hm eOut List.mem_cons_self rfl
  have hcA_disj_cB : ∀ e ∈ cA, e ∉ cB :=
    fun e he hB ↦ hnd_split.2.2 e he e (List.mem_cons_of_mem _ hB) rfl
  have hcA_mem0 : ∀ e ∈ cA, e ∈ (arr0.faces[f]'hf).edges := fun e he ↦ hmem_rot e (by simp [he])
  have hcB_mem0 : ∀ e ∈ cB, e ∈ (arr0.faces[f]'hf).edges := fun e he ↦ hmem_rot e (by simp [he])
  have hlo_disj : ∀ t, prevLoTwin = some t →
      t < arr.edges.size ∧ t ≠ eIn ∧ t ≠ eOut ∧ t ∉ cB := by
    intro t ht
    obtain ⟨hlt, hfv⟩ := hlo_spec t ht
    refine ⟨hlt, ?_, ?_, ?_⟩
    · intro h; subst h; rw [heIn_eq] at hfv; exact heIn_unvis hfv
    · intro h; subst h; rw [heOut_eq, heOut_face0] at hfv; exact heIn_unvis hfv
    · intro hm
      rw [hedge_f_eq t (hcB_mem0 t hm), hinv0.face_edges_owner f hf t (hcB_mem0 t hm)] at hfv
      exact heIn_unvis hfv
  have hhi_disj : ∀ t, prevHiTwin = some t →
      t < arr.edges.size ∧ t ≠ eIn ∧ t ≠ eOut ∧ t ∉ cB := by
    intro t ht
    obtain ⟨hlt, hfv⟩ := hhi_spec t ht
    refine ⟨hlt, ?_, ?_, ?_⟩
    · intro h; subst h; rw [heIn_eq] at hfv; omega
    · intro h; subst h; rw [heOut_eq, heOut_face0] at hfv; omega
    · intro hm
      rw [hedge_f_eq t (hcB_mem0 t hm), hinv0.face_edges_owner f hf t (hcB_mem0 t hm)] at hfv
      omega
  have hlo_ne_hi : ∀ t₁ t₂, prevLoTwin = some t₁ → prevHiTwin = some t₂ → t₁ ≠ t₂ := by
    intro t₁ t₂ h1 h2 heq; subst heq
    have hlt1 := (hc.visited_ok _ (hlo_spec t₁ h1).2).1
    have hge2 := (hhi_spec t₁ h2).2
    omega
  have hcA_arr : ∀ e ∈ cA, lineSign ℓ (getEdge arr e).pStart < 0 ∧
      lineSign ℓ (getEdge arr e).pEnd < 0 := fun e he ↦ by
    rw [hedge_f_eq e (hcA_mem0 e he)]; exact hcA0 e he
  have hout_arr : lineSign ℓ (getEdge arr eOut).pStart < 0 ∧
      0 < lineSign ℓ (getEdge arr eOut).pEnd := by
    rw [heOut_eq]; exact hout0
  have hspec := splitOneFaceM_frame (arr := arr) (ℓ := ℓ) (lineIdx := L.length) (e_in := eIn)
    (prevLoTwin := prevLoTwin) (prevHiTwin := prevHiTwin) (f := f) (cA := cA) (e_out := eOut)
    (cB := cB) heIn_lt_arr (by rw [heIn_eq]) hf_lt_arr (by rw [hface_f_eq]; exact hrot0)
    hcA_arr hout_arr heOut_lt_arr hne_io hnot_in_cB hnot_out_cB hlo_disj hhi_disj hlo_ne_hi
  set res := splitOneFaceM arr ℓ L.length eIn prevLoTwin prevHiTwin
  set visited' := visited ++ [f]
  set qIn := segCrossPt (getEdge arr0 eIn).pStart (getEdge arr0 eIn).pEnd ℓ
  set qOut := segCrossPt (getEdge arr0 eOut).pStart (getEdge arr0 eOut).pEnd ℓ
  have htime : res.time ≤ 3 * (arr0.faces.getD f ⟨[]⟩).edges.length + 1 := by
    have ht := hspec.time_le; rw [hunvis_f.1] at ht; exact ht
  have hx_lt' : xCur < qOut.1 := by rw [← heIn_q]; exact hx_lt
  have hlo_cA : ∀ e ∈ cA, prevLoTwin ≠ some e := fun e he ht ↦ by
    have hfv := (hlo_spec e ht).2
    rw [hedge_f_eq e (hcA_mem0 e he), hinv0.face_edges_owner f hf e (hcA_mem0 e he)] at hfv
    exact heIn_unvis hfv
  have hhi_cA : ∀ e ∈ cA, prevHiTwin ≠ some e := fun e he ht ↦ by
    have hfv := (hhi_spec e ht).2
    rw [hedge_f_eq e (hcA_mem0 e he), hinv0.face_edges_owner f hf e (hcA_mem0 e he)] at hfv
    omega
  have hcyc_rot_arr : CyclicEdges arr (eIn :: cA ++ eOut :: cB) := by
    intro k hk
    have hm1 := hmem_rot _ (List.getElem_mem hk)
    have hm2 := hmem_rot _ (List.getElem_mem (Nat.mod_lt (k + 1) (by omega)))
    rw [hedge_f_eq _ hm1, hedge_f_eq _ hm2]
    exact hcyc_rot0 k hk
  have ⟨hcyc_lo, hcyc_hi⟩ := cyclicEdges_split_both hcyc_rot_arr hnd_rot0
    (fun e he ↦ by have := hinv0.face_edges_lt f hf e (hcA_mem0 e he); omega)
    (fun e he ↦ by have := hinv0.face_edges_lt f hf e (hcB_mem0 e he); omega)
    hlo_cA hhi_cA hspec
  have hg_f0 : ∀ e ∈ (arr0.faces[f]'hf).edges, EdgeGeom L box (σ0 f) (getEdge arr0 e) := by
    intro e he
    have helt := hinv0.face_edges_lt f hf e he
    have hown : arr0.edges[e].face = f := by
      have := hinv0.face_edges_owner f hf e he; rwa [getEdge_eq arr0 helt] at this
    rw [getEdge_eq arr0 helt]
    have hg := hinv0.edge_geom e helt; rw [hown] at hg; exact hg
  have hg_in0 := hg_f0 eIn heIn_mem0
  have hg_out0 := hg_f0 eOut heOut_mem0
  have htag_ne_io : (getEdge arr0 eIn).tag ≠ (getEdge arr0 eOut).tag := by
    have hnd_t := hinv0.face_tags_nodup f hf
    obtain ⟨k₁, hk₁, hk1e⟩ := List.getElem_of_mem heIn_mem0
    obtain ⟨k₂, hk₂, hk2e⟩ := List.getElem_of_mem heOut_mem0
    intro heqt
    set es0 := (arr0.faces[f]'hf).edges
    have htl : (es0.map (fun e ↦ (getEdge arr0 e).tag))[k₁]'(by simp [hk₁]) =
        (es0.map (fun e ↦ (getEdge arr0 e).tag))[k₂]'(by simp [hk₂]) := by
      simp [es0, hk1e, hk2e, heqt]
    have hk_eq := (List.Nodup.getElem_inj_iff hnd_t).mp htl
    subst hk_eq; exact hne_io (by rw [← hk1e, ← hk2e])
  have hvis'_nd : visited'.Nodup := by
    dsimp only [visited']; rw [List.nodup_append]
    exact ⟨hc.visited_nodup, List.nodup_singleton f,
      fun x hx y hy hxy ↦
        heIn_unvis (by simp only [List.mem_singleton] at hy; rw [← hy, ← hxy]; exact hx)⟩
  have hvis'_ok : ∀ g ∈ visited', g < arr0.faces.size ∧ CellInZone L ℓ (σ0 g) := by
    intro g hg; dsimp only [visited'] at hg; rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact hc.visited_ok g h
    · exact ⟨hf, hzone_f⟩
  have hfsz' : res.ret.arr.faces.size = arr0.faces.size + visited'.length := by
    rw [hspec.faces_size, hc.faces_size]; dsimp only [visited']; simp; omega
  have hesz' : res.ret.arr.edges.size = arr0.edges.size + 4 * visited'.length := by
    rw [hspec.edges_size, hc.edges_size]; dsimp only [visited']; simp; omega
  have hunvis_same' : ∀ g < arr0.faces.size, g ∉ visited' →
      res.ret.arr.faces.getD g ⟨[]⟩ = arr0.faces.getD g ⟨[]⟩ ∧
      ∀ e ∈ (arr0.faces.getD g ⟨[]⟩).edges, getEdge res.ret.arr e = getEdge arr0 e := by
    intro g hg hgnv
    have hgnv0 : g ∉ visited := fun h ↦ hgnv (by dsimp only [visited']; simp [h])
    have hne_f : g ≠ f := fun h ↦ hgnv (by dsimp only [visited']; simp [h])
    have hne_hi : g ≠ arr.faces.size := by have := hc.faces_size; omega
    have hu0 := hc.unvisited_same g hg hgnv0
    refine ⟨by rw [hspec.face_other g hne_f hne_hi, hu0.1], fun e he ↦ ?_⟩
    have he_mem0 : e ∈ (arr0.faces[g]'hg).edges := by
      simp only [Array.getD, hg, ↓reduceDIte] at he; exact he
    have he_lt0 : e < arr0.edges.size := hinv0.face_edges_lt g hg e he_mem0
    have he_own0 : (getEdge arr0 e).face = g := hinv0.face_edges_owner g hg e he_mem0
    have he_eq0 : getEdge arr e = getEdge arr0 e := hu0.2 e he
    have hne_in : e ≠ eIn := fun h ↦ hne_f (by rw [← he_own0, h])
    have hne_out : e ≠ eOut := fun h ↦ hne_f (by rw [← he_own0, h, heOut_face0])
    have hnot_cB : e ∉ cB := fun h ↦ hne_f (by
      rw [← he_own0, hinv0.face_edges_owner f hf e (hcB_mem0 e h)])
    have hlo_ne : prevLoTwin ≠ some e := fun ht ↦ hgnv0 (by
      have := (hlo_spec e ht).2; rw [he_eq0, he_own0] at this; exact this)
    have hhi_ne : prevHiTwin ≠ some e := fun ht ↦ by
      have := (hhi_spec e ht).2; rw [he_eq0, he_own0] at this; omega
    rw [hspec.edge_other e (by omega) hne_in hne_out hlo_ne hhi_ne hnot_cB, he_eq0]
  have hface_ne' : ∀ g < res.ret.arr.faces.size, (res.ret.arr.faces.getD g ⟨[]⟩).edges ≠ [] := by
    intro g hg
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo]; simp
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi]; simp
      · rw [hspec.face_other g h1 h2]
        exact hc.face_edges_ne g (by rw [hspec.faces_size] at hg; omega)
  have hface_nd' : ∀ g < res.ret.arr.faces.size, (res.ret.arr.faces.getD g ⟨[]⟩).edges.Nodup := by
    intro g hg
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo]; dsimp only
      have hsz_not_cA : arr.edges.size ∉ cA := fun h ↦ by
        have := hinv0.face_edges_lt f hf arr.edges.size (hcA_mem0 _ h); omega
      have hsz2_not_cA : arr.edges.size + 2 ∉ cA := fun h ↦ by
        have := hinv0.face_edges_lt f hf (arr.edges.size + 2) (hcA_mem0 _ h); omega
      rw [List.cons_append, List.nodup_cons]
      refine ⟨by simp [hsz_not_cA, show arr.edges.size ≠ eOut by omega], ?_⟩
      rw [List.nodup_append]
      refine ⟨hnd_split.1, by simp [show eOut ≠ arr.edges.size + 2 by omega],
        fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hnot_out_cA (hxy ▸ hx)
      · exact hsz2_not_cA (hxy ▸ hx)
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi]; dsimp only
        have hsz1_not_cB : arr.edges.size + 1 ∉ cB := fun h ↦ by
          have := hinv0.face_edges_lt f hf (arr.edges.size + 1) (hcB_mem0 _ h); omega
        have hsz3_not_cB : arr.edges.size + 3 ∉ cB := fun h ↦ by
          have := hinv0.face_edges_lt f hf (arr.edges.size + 3) (hcB_mem0 _ h); omega
        rw [List.cons_append, List.nodup_cons]
        refine ⟨by simp [hsz1_not_cB, show arr.edges.size + 1 ≠ eIn by omega], ?_⟩
        rw [List.nodup_append]
        refine ⟨(List.nodup_cons.mp hnd_split.2.1).2,
          by simp [show eIn ≠ arr.edges.size + 3 by omega], fun x hx y hy hxy ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hnot_in_cB (hxy ▸ hx)
        · exact hsz3_not_cB (hxy ▸ hx)
      · rw [hspec.face_other g h1 h2]
        exact hc.face_edges_nodup g (by rw [hspec.faces_size] at hg; omega)
  have hface_lt' : ∀ g < res.ret.arr.faces.size, ∀ e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges,
      e < res.ret.arr.edges.size := by
    intro g hg e he
    have hesz := hspec.edges_size
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo] at he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with h | hm | h | h
      · rw [h]; omega
      · have := hinv0.face_edges_lt f hf e (hcA_mem0 e hm); omega
      · rw [h]; omega
      · rw [h]; omega
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi] at he
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at he
        rcases he with h | hm | h | h
        · rw [h]; omega
        · have := hinv0.face_edges_lt f hf e (hcB_mem0 e hm); omega
        · rw [h]; omega
        · rw [h]; omega
      · rw [hspec.face_other g h1 h2] at he
        have := hc.face_edges_lt g (by rw [hspec.faces_size] at hg; omega) e he; omega
  have hface_own' : ∀ g < res.ret.arr.faces.size,
      ∀ e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges, (getEdge res.ret.arr e).face = g := by
    intro g hg e he
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo] at he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with h | hm | h | h
      · rw [h, hspec.edge_in_lo]
      · have hne_in : e ≠ eIn := fun h ↦ hnot_in_cA (h ▸ hm)
        have hne_out : e ≠ eOut := fun h ↦ hnot_out_cA (h ▸ hm)
        have hlt := hinv0.face_edges_lt f hf e (hcA_mem0 e hm)
        rw [hspec.edge_other e (by omega) hne_in hne_out (hlo_cA e hm) (hhi_cA e hm)
          (hcA_disj_cB e hm), hedge_f_eq e (hcA_mem0 e hm)]
        exact hinv0.face_edges_owner f hf e (hcA_mem0 e hm)
      · rw [h, hspec.edge_out_lo]
      · rw [h, hspec.edge_chord_lo]
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi] at he
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at he
        rcases he with h | hm | h | h
        · rw [h, hspec.edge_out_hi]
        · have hlt := hinv0.face_edges_lt f hf e (hcB_mem0 e hm)
          rw [hspec.edge_cB e hm (by omega)]
        · rw [h, hspec.edge_in_hi]
        · rw [h, hspec.edge_chord_hi]
      · rw [hspec.face_other g h1 h2] at he
        have hg_lt : g < arr.faces.size := by rw [hspec.faces_size] at hg; omega
        have helt := hc.face_edges_lt g hg_lt e he
        have hown := hc.face_edges_owner g hg_lt e he
        have hne_in : e ≠ eIn := fun h ↦ h1 (by rw [← hown, h, heIn_eq])
        have hne_out : e ≠ eOut := fun h ↦ h1 (by rw [← hown, h, heOut_eq, heOut_face0])
        have hnot_cB : e ∉ cB := fun hm ↦ h1 (by
          rw [← hown, hedge_f_eq e (hcB_mem0 e hm), hinv0.face_edges_owner f hf e (hcB_mem0 e hm)])
        by_cases hlo : prevLoTwin = some e
        · rw [hspec.edge_prev_lo e hlo]; exact hown
        · by_cases hhi : prevHiTwin = some e
          · rw [hspec.edge_prev_hi e hhi]; exact hown
          · rw [hspec.edge_other e helt hne_in hne_out hlo hhi hnot_cB]; exact hown
  have hedge_face_lt' : ∀ e < res.ret.arr.edges.size,
      (getEdge res.ret.arr e).face < res.ret.arr.faces.size := by
    intro e he
    have hfsz := hspec.faces_size; have hesz := hspec.edges_size
    by_cases h1 : e = arr.edges.size
    · subst h1; rw [hspec.edge_in_lo]; dsimp only; omega
    · by_cases h2 : e = arr.edges.size + 1
      · subst h2; rw [hspec.edge_out_hi]; dsimp only; omega
      · by_cases h3 : e = arr.edges.size + 2
        · subst h3; rw [hspec.edge_chord_lo]; dsimp only; omega
        · by_cases h4 : e = arr.edges.size + 3
          · subst h4; rw [hspec.edge_chord_hi]; dsimp only; omega
          · have helt : e < arr.edges.size := by omega
            by_cases hin : e = eIn
            · subst hin; rw [hspec.edge_in_hi]; dsimp only; omega
            · by_cases hout : e = eOut
              · subst hout; rw [hspec.edge_out_lo]; dsimp only; omega
              · by_cases hcB : e ∈ cB
                · rw [hspec.edge_cB e hcB helt]; dsimp only; omega
                · by_cases hlo : prevLoTwin = some e
                  · rw [hspec.edge_prev_lo e hlo]; dsimp only
                    have := hc.edge_face_lt e helt; omega
                  · by_cases hhi : prevHiTwin = some e
                    · rw [hspec.edge_prev_hi e hhi]; dsimp only
                      have := hc.edge_face_lt e helt; omega
                    · rw [hspec.edge_other e helt hin hout hlo hhi hcB]
                      have := hc.edge_face_lt e helt; omega
  have hedge_in_own' : ∀ e < res.ret.arr.edges.size,
      e ∈ (res.ret.arr.faces.getD (getEdge res.ret.arr e).face ⟨[]⟩).edges := by
    intro e he
    have hesz := hspec.edges_size
    by_cases h1 : e = arr.edges.size
    · subst h1; rw [hspec.edge_in_lo]; dsimp only; rw [hspec.face_lo]; simp
    · by_cases h2 : e = arr.edges.size + 1
      · subst h2; rw [hspec.edge_out_hi]; dsimp only; rw [hspec.face_hi]; simp
      · by_cases h3 : e = arr.edges.size + 2
        · subst h3; rw [hspec.edge_chord_lo]; dsimp only; rw [hspec.face_lo]; simp
        · by_cases h4 : e = arr.edges.size + 3
          · subst h4; rw [hspec.edge_chord_hi]; dsimp only; rw [hspec.face_hi]; simp
          · have helt : e < arr.edges.size := by omega
            by_cases hin : e = eIn
            · subst hin; rw [hspec.edge_in_hi]; dsimp only; rw [hspec.face_hi]; simp
            · by_cases hout : e = eOut
              · subst hout; rw [hspec.edge_out_lo]; dsimp only; rw [hspec.face_lo]; simp
              · by_cases hcB : e ∈ cB
                · rw [hspec.edge_cB e hcB helt]; dsimp only; rw [hspec.face_hi]; simp [hcB]
                · have hold_in := hc.edge_in_owner e helt
                  set g := (getEdge arr e).face
                  have hg_lt : g < arr.faces.size := hc.edge_face_lt e helt
                  by_cases hgf : g = f
                  · have he_in_f : e ∈ (arr0.faces[f]'hf).edges := by
                      have := hold_in; rw [hgf, hunvis_f.1] at this; simpa [hf] using this
                    have he_rot : e ∈ eIn :: cA ++ eOut :: cB := hperm0.symm.subset he_in_f
                    have he_cA : e ∈ cA := by
                      simp only [List.cons_append, List.mem_cons, List.mem_append] at he_rot
                      rcases he_rot with rfl | hm | rfl | hm
                      · exact absurd rfl hin
                      · exact hm
                      · exact absurd rfl hout
                      · exact absurd hm hcB
                    rw [hspec.edge_other e helt hin hout (hlo_cA e he_cA) (hhi_cA e he_cA) hcB]
                    change e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges
                    rw [hgf, hspec.face_lo]; simp [he_cA]
                  · have hne_hi : g ≠ arr.faces.size := by omega
                    by_cases hlo : prevLoTwin = some e
                    · rw [hspec.edge_prev_lo e hlo]; dsimp only
                      change e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges
                      rw [hspec.face_other g hgf hne_hi]; exact hold_in
                    · by_cases hhi : prevHiTwin = some e
                      · rw [hspec.edge_prev_hi e hhi]; dsimp only
                        change e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges
                        rw [hspec.face_other g hgf hne_hi]; exact hold_in
                      · rw [hspec.edge_other e helt hin hout hlo hhi hcB]
                        change e ∈ (res.ret.arr.faces.getD g ⟨[]⟩).edges
                        rw [hspec.face_other g hgf hne_hi]; exact hold_in
  have hface_tags' : ∀ g < res.ret.arr.faces.size,
      ((res.ret.arr.faces.getD g ⟨[]⟩).edges.map (fun e ↦ (getEdge res.ret.arr e).tag)).Nodup := by
    have htag_lt_L : ∀ e ∈ (arr0.faces[f]'hf).edges, (getEdge arr0 e).tag ≠ .line L.length := by
      intro e he htag
      have hd := (edgeDirOK_of_line htag).mp (hg_f0 e he).dir; exact lt_irrefl _ hd.1
    have hnd_tags_rot : ((eIn :: cA ++ eOut :: cB).map (fun e ↦ (getEdge arr0 e).tag)).Nodup :=
      (hperm0.map _).nodup_iff.mpr (hinv0.face_tags_nodup f hf)
    have htag_new_cA : ∀ e ∈ cA, (getEdge res.ret.arr e).tag = (getEdge arr0 e).tag := fun e he ↦ by
      have hlt := hinv0.face_edges_lt f hf e (hcA_mem0 e he)
      rw [hspec.edge_other e (by omega) (fun h ↦ hnot_in_cA (h ▸ he))
        (fun h ↦ hnot_out_cA (h ▸ he)) (hlo_cA e he) (hhi_cA e he) (hcA_disj_cB e he),
        hedge_f_eq e (hcA_mem0 e he)]
    have htag_new_cB : ∀ e ∈ cB, (getEdge res.ret.arr e).tag = (getEdge arr0 e).tag := fun e he ↦ by
      have hlt := hinv0.face_edges_lt f hf e (hcB_mem0 e he)
      rw [hspec.edge_cB e he (by omega)]; dsimp only; rw [hedge_f_eq e (hcB_mem0 e he)]
    intro g hg
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo]; dsimp only
      have hmap : ((arr.edges.size :: cA ++ [eOut, arr.edges.size + 2]).map
          (fun e ↦ (getEdge res.ret.arr e).tag)) =
          (getEdge arr0 eIn).tag :: (cA.map (fun e ↦ (getEdge arr0 e).tag)) ++
            [(getEdge arr0 eOut).tag, .line L.length] := by
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
          hspec.edge_in_lo, hspec.edge_out_lo, hspec.edge_chord_lo, heIn_eq, heOut_eq]
        congr 2; exact List.map_congr_left htag_new_cA
      rw [hmap]
      have hsub : ((getEdge arr0 eIn).tag :: cA.map (fun e ↦ (getEdge arr0 e).tag) ++
          [(getEdge arr0 eOut).tag]).Nodup := by
        have hs : ((getEdge arr0 eIn).tag :: cA.map (fun e ↦ (getEdge arr0 e).tag) ++
            [(getEdge arr0 eOut).tag]).Sublist
            ((eIn :: cA ++ eOut :: cB).map (fun e ↦ (getEdge arr0 e).tag)) := by
          simp only [List.cons_append, List.map_cons, List.map_append]
          exact List.Sublist.cons_cons _
            (List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _)
        exact hnd_tags_rot.sublist hs
      have hnot_ch : EdgeTag.line L.length ∉
          (getEdge arr0 eIn).tag :: cA.map (fun e ↦ (getEdge arr0 e).tag) ++
            [(getEdge arr0 eOut).tag] := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.not_mem_nil, or_false]
        rintro (h | ⟨e, he, h⟩ | h)
        · exact htag_lt_L eIn heIn_mem0 h.symm
        · exact htag_lt_L e (hcA_mem0 e he) h
        · exact htag_lt_L eOut heOut_mem0 h.symm
      have heq_l : (getEdge arr0 eIn).tag :: cA.map (fun e ↦ (getEdge arr0 e).tag) ++
          [(getEdge arr0 eOut).tag, .line L.length] =
          ((getEdge arr0 eIn).tag :: cA.map (fun e ↦ (getEdge arr0 e).tag) ++
            [(getEdge arr0 eOut).tag]) ++ [.line L.length] := by simp [List.append_assoc]
      rw [heq_l, List.nodup_append]
      exact ⟨hsub, List.nodup_singleton _, fun x hx y hy hxy ↦ by
        simp only [List.mem_singleton] at hy; exact hnot_ch (hy ▸ hxy ▸ hx)⟩
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi]; dsimp only
        have hmap : (((arr.edges.size + 1) :: cB ++ [eIn, arr.edges.size + 3]).map
            (fun e ↦ (getEdge res.ret.arr e).tag)) =
            (getEdge arr0 eOut).tag :: (cB.map (fun e ↦ (getEdge arr0 e).tag)) ++
              [(getEdge arr0 eIn).tag, .line L.length] := by
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
            hspec.edge_out_hi, hspec.edge_in_hi, hspec.edge_chord_hi, heIn_eq, heOut_eq]
          congr 2; exact List.map_congr_left htag_new_cB
        rw [hmap]
        have hsub : ((getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag) ++
            [(getEdge arr0 eIn).tag]).Nodup := by
          have hp : ((getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag) ++
              [(getEdge arr0 eIn).tag]).Perm
              ((getEdge arr0 eIn).tag :: (getEdge arr0 eOut).tag ::
                cB.map (fun e ↦ (getEdge arr0 e).tag)) := by
            simpa only [List.cons_append] using
              (List.perm_append_singleton (getEdge arr0 eIn).tag
                ((getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag)))
          have hs : ((getEdge arr0 eIn).tag :: (getEdge arr0 eOut).tag ::
              cB.map (fun e ↦ (getEdge arr0 e).tag)).Sublist
              ((eIn :: cA ++ eOut :: cB).map (fun e ↦ (getEdge arr0 e).tag)) := by
            simp only [List.cons_append, List.map_cons, List.map_append]
            exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)
          exact hp.nodup_iff.mpr (hnd_tags_rot.sublist hs)
        have hnot_ch : EdgeTag.line L.length ∉
            (getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag) ++
              [(getEdge arr0 eIn).tag] := by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
            List.not_mem_nil, or_false]
          rintro (h | ⟨e, he, h⟩ | h)
          · exact htag_lt_L eOut heOut_mem0 h.symm
          · exact htag_lt_L e (hcB_mem0 e he) h
          · exact htag_lt_L eIn heIn_mem0 h.symm
        have heq_l : (getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag) ++
            [(getEdge arr0 eIn).tag, .line L.length] =
            ((getEdge arr0 eOut).tag :: cB.map (fun e ↦ (getEdge arr0 e).tag) ++
              [(getEdge arr0 eIn).tag]) ++ [.line L.length] := by simp [List.append_assoc]
        rw [heq_l, List.nodup_append]
        exact ⟨hsub, List.nodup_singleton _, fun x hx y hy hxy ↦ by
          simp only [List.mem_singleton] at hy; exact hnot_ch (hy ▸ hxy ▸ hx)⟩
      · rw [hspec.face_other g h1 h2]
        have hg_lt : g < arr.faces.size := by rw [hspec.faces_size] at hg; omega
        have hmap_eq : (arr.faces.getD g ⟨[]⟩).edges.map (fun e ↦ (getEdge res.ret.arr e).tag) =
            (arr.faces.getD g ⟨[]⟩).edges.map (fun e ↦ (getEdge arr e).tag) := by
          refine List.map_congr_left fun e he ↦ ?_
          have helt := hc.face_edges_lt g hg_lt e he
          have hown := hc.face_edges_owner g hg_lt e he
          have hne_in : e ≠ eIn := fun h ↦ h1 (by rw [← hown, h, heIn_eq])
          have hne_out : e ≠ eOut := fun h ↦ h1 (by rw [← hown, h, heOut_eq, heOut_face0])
          have hnot_cB : e ∉ cB := fun hm ↦ h1 (by
            rw [← hown, hedge_f_eq e (hcB_mem0 e hm),
              hinv0.face_edges_owner f hf e (hcB_mem0 e hm)])
          by_cases hlo : prevLoTwin = some e
          · rw [hspec.edge_prev_lo e hlo]
          · by_cases hhi : prevHiTwin = some e
            · rw [hspec.edge_prev_hi e hhi]
            · rw [hspec.edge_other e helt hne_in hne_out hlo hhi hnot_cB]
        rw [hmap_eq]; exact hc.face_tags_nodup g hg_lt
  have hface_cyc' : ∀ g < res.ret.arr.faces.size,
      CyclicEdges res.ret.arr (res.ret.arr.faces.getD g ⟨[]⟩).edges := by
    intro g hg
    by_cases h1 : g = f
    · subst h1; rw [hspec.face_lo]; exact hcyc_lo
    · by_cases h2 : g = arr.faces.size
      · subst h2; rw [hspec.face_hi]; exact hcyc_hi
      · rw [hspec.face_other g h1 h2]
        have hg_lt : g < arr.faces.size := by rw [hspec.faces_size] at hg; omega
        have hpts : ∀ e ∈ (arr.faces.getD g ⟨[]⟩).edges,
            (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
            (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd := fun e he ↦ by
          have helt := hc.face_edges_lt g hg_lt e he
          have hown := hc.face_edges_owner g hg_lt e he
          have hne_in : e ≠ eIn := fun h ↦ h1 (by rw [← hown, h, heIn_eq])
          have hne_out : e ≠ eOut := fun h ↦ h1 (by rw [← hown, h, heOut_eq, heOut_face0])
          have hnot_cB : e ∉ cB := fun hm ↦ h1 (by
            rw [← hown, hedge_f_eq e (hcB_mem0 e hm),
              hinv0.face_edges_owner f hf e (hcB_mem0 e hm)])
          by_cases hlo : prevLoTwin = some e
          · rw [hspec.edge_prev_lo e hlo]; exact ⟨rfl, rfl⟩
          · by_cases hhi : prevHiTwin = some e
            · rw [hspec.edge_prev_hi e hhi]; exact ⟨rfl, rfl⟩
            · rw [hspec.edge_other e helt hne_in hne_out hlo hhi hnot_cB]; exact ⟨rfl, rfl⟩
        intro k hk
        rw [(hpts _ (List.getElem_mem hk)).2,
          (hpts _ (List.getElem_mem (Nat.mod_lt (k + 1) (by omega)))).1]
        exact hc.face_cyc g hg_lt k hk
  have hgeom_split' : ∀ (e : ℕ) (he : e < res.ret.arr.edges.size),
      let g := (getEdge res.ret.arr e).face
      (g ∈ visited' → EdgeGeom (L ++ [ℓ]) box (extendSign (σ0 g) false) (getEdge res.ret.arr e)) ∧
      (∀ hge : arr0.faces.size ≤ g,
        EdgeGeom (L ++ [ℓ]) box
          (extendSign (σ0 (visited'[g - arr0.faces.size]'(by
            have := hedge_face_lt' e he; omega))) true) (getEdge res.ret.arr e)) := by
    have hqIn := segCrossPt_spec (Or.inr heIn_cross)
    have hqOut := segCrossPt_spec (Or.inl hout0)
    have hvis_get_lt : ∀ k (hk : k < visited.length),
        visited'[k]'(by dsimp only [visited']; simp; omega) = visited[k]'hk := fun k hk ↦ by
      dsimp only [visited']; exact List.getElem_append_left hk
    have hvis_get_last : visited'[visited.length]'(by dsimp only [visited']; simp) = f := by
      dsimp only [visited']; simp
    intro e he
    have hesz := hspec.edges_size
    by_cases h1 : e = arr.edges.size
    · subst h1
      refine ⟨fun _ ↦ ?_, fun hge ↦ by
        rw [hspec.edge_in_lo] at hge; exact absurd hge (not_le.mpr hf)⟩
      rw [hspec.edge_in_lo, heIn_eq]
      exact edgeGeom_subseg_second hg_in0 hqIn.1 hqIn.2 false
        (by simp only [Bool.false_eq_true, ↓reduceIte]; exact heIn_cross.2) prevLoTwin f
    · by_cases h2 : e = arr.edges.size + 1
      · subst h2
        refine ⟨fun hv ↦ ?_, fun _ ↦ ?_⟩
        · rw [hspec.edge_out_hi] at hv; dsimp only at hv
          exact absurd (hvis'_ok _ hv).1 (by have := hc.faces_size; omega)
        · have hfe : (getEdge res.ret.arr (arr.edges.size + 1)).face = arr.faces.size := by
            rw [hspec.edge_out_hi]
          have hidx : arr.faces.size - arr0.faces.size = visited.length := by
            have := hc.faces_size; omega
          have hget :
              visited'[(getEdge res.ret.arr (arr.edges.size + 1)).face - arr0.faces.size]'(by
              have := hedge_face_lt' (arr.edges.size + 1) he; omega) = f := by
            simp only [hfe, hidx, hvis_get_last]
          rw [hget, hspec.edge_out_hi, heOut_eq]
          exact edgeGeom_subseg_second hg_out0 hqOut.1 hqOut.2 true
            (by simp only [↓reduceIte]; exact hout0.2) none arr.faces.size
      · by_cases h3 : e = arr.edges.size + 2
        · subst h3
          refine ⟨fun _ ↦ ?_, fun hge ↦ by
            rw [hspec.edge_chord_lo] at hge; exact absurd hge (not_le.mpr hf)⟩
          rw [hspec.edge_chord_lo]
          have hc' := edgeGeom_chord hbox hg_in0 hg_out0 htag_ne_io hqIn.1 hqIn.2 hqOut.1 hqOut.2
            hx_lt false (some (arr.edges.size + 3)) f
          simpa only [Bool.false_eq_true, ↓reduceIte, heIn_eq, heOut_eq] using hc'
        · by_cases h4 : e = arr.edges.size + 3
          · subst h4
            refine ⟨fun hv ↦ ?_, fun _ ↦ ?_⟩
            · rw [hspec.edge_chord_hi] at hv; dsimp only at hv
              exact absurd (hvis'_ok _ hv).1 (by have := hc.faces_size; omega)
            · have hfe : (getEdge res.ret.arr (arr.edges.size + 3)).face = arr.faces.size := by
                rw [hspec.edge_chord_hi]
              have hidx : arr.faces.size - arr0.faces.size = visited.length := by
                have := hc.faces_size; omega
              have hget :
                  visited'[(getEdge res.ret.arr (arr.edges.size + 3)).face - arr0.faces.size]'(by
                  have := hedge_face_lt' (arr.edges.size + 3) he; omega) = f := by
                simp only [hfe, hidx, hvis_get_last]
              rw [hget, hspec.edge_chord_hi]
              have hc' := edgeGeom_chord hbox hg_in0 hg_out0 htag_ne_io hqIn.1 hqIn.2 hqOut.1
                hqOut.2 hx_lt true (some (arr.edges.size + 2)) arr.faces.size
              simpa only [↓reduceIte, heIn_eq, heOut_eq] using hc'
          · have helt : e < arr.edges.size := by omega
            by_cases hin : e = eIn
            · subst e
              refine ⟨fun hv ↦ ?_, fun _ ↦ ?_⟩
              · rw [hspec.edge_in_hi] at hv; dsimp only at hv
                exact absurd (hvis'_ok _ hv).1 (by have := hc.faces_size; omega)
              · have hfe : (getEdge res.ret.arr eIn).face = arr.faces.size := by
                  rw [hspec.edge_in_hi]
                have hidx : arr.faces.size - arr0.faces.size = visited.length := by
                  have := hc.faces_size; omega
                have hget : visited'[(getEdge res.ret.arr eIn).face - arr0.faces.size]'(by
                    have := hedge_face_lt' eIn he; omega) = f := by
                  simp only [hfe, hidx, hvis_get_last]
                rw [hget, hspec.edge_in_hi, heIn_eq]
                exact edgeGeom_subseg_first hg_in0 hqIn.1 hqIn.2 true
                  (by simp only [↓reduceIte]; exact heIn_cross.1) prevHiTwin arr.faces.size
                  (some arr.edges.size) (some L.length)
            · by_cases hout : e = eOut
              · subst e
                refine ⟨fun _ ↦ ?_, fun hge ↦ by
                  rw [hspec.edge_out_lo] at hge; exact absurd hge (not_le.mpr hf)⟩
                rw [hspec.edge_out_lo, heOut_eq]
                exact edgeGeom_subseg_first hg_out0 hqOut.1 hqOut.2 false
                  (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hout0.1) none f
                  (some (arr.edges.size + 1)) (some L.length)
              · by_cases hcB : e ∈ cB
                · refine ⟨fun hv ↦ ?_, fun _ ↦ ?_⟩
                  · rw [hspec.edge_cB e hcB helt] at hv; dsimp only at hv
                    exact absurd (hvis'_ok _ hv).1 (by have := hc.faces_size; omega)
                  · have hfe : (getEdge res.ret.arr e).face = arr.faces.size := by
                      rw [hspec.edge_cB e hcB helt]
                    have hidx : arr.faces.size - arr0.faces.size = visited.length := by
                      have := hc.faces_size; omega
                    have hget : visited'[(getEdge res.ret.arr e).face - arr0.faces.size]'(by
                        have := hedge_face_lt' e he; omega) = f := by
                      simp only [hfe, hidx, hvis_get_last]
                    rw [hget, hspec.edge_cB e hcB helt, hedge_f_eq e (hcB_mem0 e hcB)]
                    have hg := edgeGeom_extend_side (hg_f0 e (hcB_mem0 e hcB)) true
                      (by simp only [↓reduceIte]; exact hcB0 e hcB)
                    exact ⟨hg.start_box, hg.end_box, hg.start_cell, hg.end_cell, hg.dir,
                      hg.interior_strict⟩
                · have hold_g := hc.edge_geom_split e helt
                  have hsame_geom : ∀ {τ : Fin (L ++ [ℓ]).length → Bool},
                      EdgeGeom (L ++ [ℓ]) box τ (getEdge arr e) →
                      EdgeGeom (L ++ [ℓ]) box τ (getEdge res.ret.arr e) := fun hg ↦ by
                    by_cases hlo : prevLoTwin = some e
                    · rw [hspec.edge_prev_lo e hlo]
                      exact ⟨hg.start_box, hg.end_box, hg.start_cell, hg.end_cell, hg.dir,
                        hg.interior_strict⟩
                    · by_cases hhi : prevHiTwin = some e
                      · rw [hspec.edge_prev_hi e hhi]
                        exact ⟨hg.start_box, hg.end_box, hg.start_cell, hg.end_cell, hg.dir,
                          hg.interior_strict⟩
                      · rw [hspec.edge_other e helt hin hout hlo hhi hcB]; exact hg
                  have hface_same : (getEdge res.ret.arr e).face = (getEdge arr e).face := by
                    by_cases hlo : prevLoTwin = some e
                    · rw [hspec.edge_prev_lo e hlo]
                    · by_cases hhi : prevHiTwin = some e
                      · rw [hspec.edge_prev_hi e hhi]
                      · rw [hspec.edge_other e helt hin hout hlo hhi hcB]
                  refine ⟨fun hv ↦ ?_, fun hge ↦ ?_⟩
                  · rw [hface_same] at hv ⊢
                    dsimp only [visited'] at hv; rw [List.mem_append, List.mem_singleton] at hv
                    rcases hv with hv0 | hfeq
                    · exact hsame_geom (hold_g.1 hv0)
                    · have he_in_f : e ∈ (arr0.faces[f]'hf).edges := by
                        have := hc.edge_in_owner e helt
                        rw [hfeq, hunvis_f.1] at this; simpa [hf] using this
                      have he_cA : e ∈ cA := by
                        have hr := hperm0.symm.subset he_in_f
                        simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
                        rcases hr with rfl | hm | rfl | hm
                        · exact absurd rfl hin
                        · exact hm
                        · exact absurd rfl hout
                        · exact absurd hm hcB
                      rw [hfeq, hspec.edge_other e helt hin hout (hlo_cA e he_cA) (hhi_cA e he_cA)
                        hcB, hedge_f_eq e (hcA_mem0 e he_cA)]
                      exact edgeGeom_extend_side (hg_f0 e (hcA_mem0 e he_cA)) false
                        (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hcA0 e he_cA)
                  · have hge0 : arr0.faces.size ≤ (getEdge arr e).face := by
                      rw [← hface_same]; exact hge
                    have hlt0 : (getEdge arr e).face < arr.faces.size := hc.edge_face_lt e helt
                    have hk_lt : (getEdge arr e).face - arr0.faces.size < visited.length := by
                      have := hc.faces_size; omega
                    have hget_eq : visited'[(getEdge res.ret.arr e).face - arr0.faces.size]'(by
                        have := hedge_face_lt' e he; omega) =
                        visited[(getEdge arr e).face - arr0.faces.size]'hk_lt := by
                      simp only [hface_same, hvis_get_lt _ hk_lt]
                    rw [hget_eq]
                    exact hsame_geom (hold_g.2 hge0)
  have ⟨hzone_in, hzone_bounds⟩ :=
    zone_face_x_interval hbox hg_in0 hg_out0 htag_ne_io heIn_cross hout0 hx_lt
  have hcov_new : ∀ x, -box.M < x → x < qOut.1 →
      (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
      ∃ g ∈ visited', InCell L (σ0 g) (x, affEval ℓ x) := by
    intro x hlo hhi havoid
    by_cases hlt : x < xCur
    · obtain ⟨g, hg, hcell⟩ := hbase.cov_left x hlo hlt havoid
      exact ⟨g, by dsimp only [visited']; simp [hg], hcell⟩
    · by_cases hgt : xCur < x
      · exact ⟨f, by dsimp only [visited']; simp, hzone_in x (by rw [heIn_q]; exact hgt) hhi⟩
      · have heq : x = xCur := by linarith
        exfalso
        cases hlo_opt : prevLoTwin with
        | none => have hxm := hnone_wall hlo_opt; linarith
        | some _ =>
          cases htag_in : (getEdge arr0 eIn).tag with
          | wall w =>
            have hqIn_sp := segCrossPt_spec (Or.inr heIn_cross)
            cases w with
            | left =>
              have hd := (edgeDirOK_of_wall_left htag_in).mp hg_in0.dir
              obtain ⟨s, _, _, hqs⟩ := hqIn_sp.1
              have hqx : qIn.1 = -box.M := by
                have h1 := congrArg Prod.fst hqs; dsimp only at h1
                rw [hd.1, hd.2.1] at h1; linarith
              linarith [heIn_q]
            | right =>
              have hd := (edgeDirOK_of_wall_right htag_in).mp hg_in0.dir
              obtain ⟨s, _, _, hqs⟩ := hqIn_sp.1
              have hqx : qIn.1 = box.M := by
                have h1 := congrArg Prod.fst hqs; dsimp only at h1
                rw [hd.1, hd.2.1] at h1; linarith
              have hqOut_box := closedBox_of_onOpenSeg hg_out0.start_box hg_out0.end_box
                (segCrossPt_spec (Or.inl hout0)).1
              linarith [hqOut_box.2.1, heIn_q, hx_lt]
            | bot =>
              have hst := hg_in0.interior_strict qIn hqIn_sp.1; rw [htag_in] at hst
              simp only [onOpenWall_bot] at hst
              have hlt_b := hbox.eval_abs_lt (by simp : ℓ ∈ L ++ [ℓ])
                (abs_le.mpr ⟨le_of_lt hst.1.2.1, le_of_lt hst.1.2.2⟩)
              have hqy : qIn.2 = affEval ℓ qIn.1 := by
                have := hqIn_sp.2; simp only [lineSign_eq_sub] at this; linarith
              rw [← hqy, hst.1.1, abs_neg, abs_of_pos (by linarith [hbox.hY])] at hlt_b; linarith
            | top =>
              have hst := hg_in0.interior_strict qIn hqIn_sp.1; rw [htag_in] at hst
              simp only [onOpenWall_top] at hst
              have hlt_b := hbox.eval_abs_lt (by simp : ℓ ∈ L ++ [ℓ])
                (abs_le.mpr ⟨le_of_lt hst.1.2.1, le_of_lt hst.1.2.2⟩)
              have hqy : qIn.2 = affEval ℓ qIn.1 := by
                have := hqIn_sp.2; simp only [lineSign_eq_sub] at this; linarith
              rw [← hqy, hst.1.1, abs_of_pos (by linarith [hbox.hY])] at hlt_b; linarith
          | line i =>
            have hd := (edgeDirOK_of_line htag_in).mp hg_in0.dir
            obtain ⟨hi, hs, he', _⟩ := hd
            have hqIn_sp := segCrossPt_spec (Or.inr heIn_cross)
            obtain ⟨s, _, _, hqs⟩ := hqIn_sp.1
            have hq_on_i : affEval L[i] qIn.1 = qIn.2 := by
              have h1 := congrArg Prod.fst hqs; have h2 := congrArg Prod.snd hqs
              dsimp only at h1 h2; rw [h1,
                h2]; simp only [affEval_eq_mul_add] at hs he' ⊢; nlinarith
            have hq_on_ℓ : affEval ℓ qIn.1 = qIn.2 := by
              have := hqIn_sp.2; simp only [lineSign_eq_sub] at this; linarith
            have hav := havoid ⟨i, hi⟩
            rw [heq, ← heIn_q] at hav
            exact hav (by simp only [Fin.getElem_fin]; linarith)
  have href' : PartialRefines ℓ L.length arr0 res.ret.arr visited' := by
    have href0 := hc.refines
    have hns_lt' : ∀ e < res.ret.arr.edges.size, ∀ k,
        (getEdge res.ret.arr e).nextSub = some k → k < res.ret.arr.edges.size := by
      intro e he k hk
      have hesz := hspec.edges_size
      by_cases h1 : e = arr.edges.size
      · subst h1; rw [hspec.edge_in_lo] at hk
        have := href0.nextSub_lt eIn heIn_lt_arr k hk; omega
      · by_cases h2 : e = arr.edges.size + 1
        · subst h2; rw [hspec.edge_out_hi] at hk
          have := href0.nextSub_lt eOut heOut_lt_arr k hk; omega
        · by_cases h3 : e = arr.edges.size + 2
          · subst h3; rw [hspec.edge_chord_lo] at hk; simp at hk
          · by_cases h4 : e = arr.edges.size + 3
            · subst h4; rw [hspec.edge_chord_hi] at hk; simp at hk
            · have helt : e < arr.edges.size := by omega
              by_cases hin : e = eIn
              · subst hin; rw [hspec.edge_in_hi] at hk; injection hk with h; omega
              · by_cases hout : e = eOut
                · subst hout; rw [hspec.edge_out_lo] at hk; injection hk with h; omega
                · by_cases hcB : e ∈ cB
                  · rw [hspec.edge_cB e hcB helt] at hk
                    have := href0.nextSub_lt e helt k hk; omega
                  · by_cases hlo : prevLoTwin = some e
                    · rw [hspec.edge_prev_lo e hlo] at hk
                      have := href0.nextSub_lt e helt k hk; omega
                    · by_cases hhi : prevHiTwin = some e
                      · rw [hspec.edge_prev_hi e hhi] at hk
                        have := href0.nextSub_lt e helt k hk; omega
                      · rw [hspec.edge_other e helt hin hout hlo hhi hcB] at hk
                        have := href0.nextSub_lt e helt k hk; omega
    refine ⟨by omega, hns_lt', ?_, ?_, ?_⟩
    · intro e he_lt0 he_vis'
      dsimp only [visited'] at he_vis'; rw [List.mem_append, List.mem_singleton] at he_vis'
      rcases he_vis' with he_vis0 | he_f
      · have hne_in : e ≠ eIn := fun h ↦
          heIn_unvis (by dsimp only [f]; rw [← h]; exact he_vis0)
        have hne_out : e ≠ eOut := fun h ↦
          heIn_unvis (by rw [← heOut_face0, ← h]; exact he_vis0)
        have hnot_cB : e ∉ cB := fun hm ↦ heIn_unvis (by
          rw [← hinv0.face_edges_owner f hf e (hcB_mem0 e hm)]; exact he_vis0)
        have hsame_e : (getEdge res.ret.arr e).tag = (getEdge arr e).tag ∧
            (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
            (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd ∧
            (getEdge res.ret.arr e).nextSub = (getEdge arr e).nextSub ∧
            (getEdge res.ret.arr e).splitBy = (getEdge arr e).splitBy := by
          by_cases hlo : prevLoTwin = some e
          · rw [hspec.edge_prev_lo e hlo]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · by_cases hhi : prevHiTwin = some e
            · rw [hspec.edge_prev_hi e hhi]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rw [hspec.edge_other e (by omega) hne_in hne_out hlo hhi hnot_cB]
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases href0.visited_ref e he_lt0 he_vis0 with hkept | ⟨e2, he2_ge, he2_lt, hcr, hrest⟩
        · left
          rw [hsame_e.1, hsame_e.2.1, hsame_e.2.2.1, hsame_e.2.2.2.1, hsame_e.2.2.2.2]
          exact hkept
        · right
          have he2_ne_in : e2 ≠ eIn := by omega
          have he2_ne_out : e2 ≠ eOut := by omega
          have he2_not_cB : e2 ∉ cB := fun hm ↦ by
            have := hinv0.face_edges_lt f hf e2 (hcB_mem0 e2 hm); omega
          have hsame_e2 : (getEdge res.ret.arr e2).tag = (getEdge arr e2).tag ∧
              (getEdge res.ret.arr e2).pStart = (getEdge arr e2).pStart ∧
              (getEdge res.ret.arr e2).pEnd = (getEdge arr e2).pEnd ∧
              (getEdge res.ret.arr e2).nextSub = (getEdge arr e2).nextSub ∧
              (getEdge res.ret.arr e2).splitBy = (getEdge arr e2).splitBy := by
            by_cases hlo : prevLoTwin = some e2
            · rw [hspec.edge_prev_lo e2 hlo]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · by_cases hhi : prevHiTwin = some e2
              · rw [hspec.edge_prev_hi e2 hhi]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · rw [hspec.edge_other e2 he2_lt he2_ne_in he2_ne_out hlo hhi he2_not_cB]
                exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨e2, he2_ge, by rw [hspec.edges_size]; omega, hcr, ?_⟩
          rw [hsame_e.1, hsame_e.2.1, hsame_e.2.2.1, hsame_e.2.2.2.1, hsame_e.2.2.2.2,
            hsame_e2.1, hsame_e2.2.1, hsame_e2.2.2.1, hsame_e2.2.2.2.1, hsame_e2.2.2.2.2]
          exact hrest
      · have he_in_f : e ∈ (arr0.faces[f]'hf).edges := by
          have := hinv0.edge_in_owner e he_lt0
          have hfe : arr0.edges[e].face = f := by rw [← getEdge_eq arr0 he_lt0]; exact he_f
          simpa [hfe] using this
        have hr := hperm0.symm.subset he_in_f
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
        rcases hr with rfl | hmA | rfl | hmB
        · right
          refine ⟨arr.edges.size, by omega, by rw [hspec.edges_size]; omega,
            Or.inl heIn_cross, ?_⟩
          rw [hspec.edge_in_hi, hspec.edge_in_lo, heIn_eq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · left
          rw [hspec.edge_other e (by omega) (fun h ↦ hnot_in_cA (h ▸ hmA))
            (fun h ↦ hnot_out_cA (h ▸ hmA)) (hlo_cA e hmA) (hhi_cA e hmA) (hcA_disj_cB e hmA),
            hedge_f_eq e (hcA_mem0 e hmA)]
          exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (hcA0 e hmA)⟩
        · right
          refine ⟨arr.edges.size + 1, by omega, by rw [hspec.edges_size]; omega,
            Or.inr hout0, ?_⟩
          rw [hspec.edge_out_lo, hspec.edge_out_hi, heOut_eq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · left
          rw [hspec.edge_cB e hmB (by omega), hedge_f_eq e (hcB_mem0 e hmB)]
          exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl (hcB0 e hmB)⟩
    · intro e₁ he₁ e₂ he₂ e2 he2_ge hns₁ hns₂
      have hns_eq : ∀ e < arr0.edges.size,
          (getEdge res.ret.arr e).nextSub =
            if e = eIn then some arr.edges.size else if e = eOut then some (arr.edges.size + 1)
            else (getEdge arr e).nextSub := by
        intro e he
        by_cases hin : e = eIn
        · subst hin; simp [hspec.edge_in_hi]
        · by_cases hout : e = eOut
          · subst hout; simp [hin, hspec.edge_out_lo]
          · simp only [hin, hout, ↓reduceIte]
            by_cases hcB : e ∈ cB
            · rw [hspec.edge_cB e hcB (by omega)]
            · by_cases hlo : prevLoTwin = some e
              · rw [hspec.edge_prev_lo e hlo]
              · by_cases hhi : prevHiTwin = some e
                · rw [hspec.edge_prev_hi e hhi]
                · rw [hspec.edge_other e (by omega) hin hout hlo hhi hcB]
      rw [hns_eq e₁ he₁] at hns₁; rw [hns_eq e₂ he₂] at hns₂
      by_cases h1i : e₁ = eIn <;> by_cases h2i : e₂ = eIn
      · rw [h1i, h2i]
      · simp only [h1i, h2i, ↓reduceIte] at hns₁ hns₂
        by_cases h2o : e₂ = eOut
        · simp only [h2o, ↓reduceIte] at hns₂; rw [← hns₁] at hns₂; injection hns₂ with h; omega
        · simp only [h2o, ↓reduceIte] at hns₂
          have := href0.nextSub_lt e₂ (by omega) e2 hns₂; injection hns₁ with h; omega
      · simp only [h1i, h2i, ↓reduceIte] at hns₁ hns₂
        by_cases h1o : e₁ = eOut
        · simp only [h1o, ↓reduceIte] at hns₁; rw [← hns₂] at hns₁; injection hns₁ with h; omega
        · simp only [h1o, ↓reduceIte] at hns₁
          have := href0.nextSub_lt e₁ (by omega) e2 hns₁; injection hns₂ with h; omega
      · simp only [h1i, h2i, ↓reduceIte] at hns₁ hns₂
        by_cases h1o : e₁ = eOut <;> by_cases h2o : e₂ = eOut
        · rw [h1o, h2o]
        · simp only [h1o, h2o, ↓reduceIte] at hns₁ hns₂
          have := href0.nextSub_lt e₂ (by omega) e2 hns₂; injection hns₁ with h; omega
        · simp only [h1o, h2o, ↓reduceIte] at hns₁ hns₂
          have := href0.nextSub_lt e₁ (by omega) e2 hns₁; injection hns₂ with h; omega
        · simp only [h1o, h2o, ↓reduceIte] at hns₁ hns₂
          exact href0.split_inj e₁ he₁ e₂ he₂ e2 he2_ge hns₁ hns₂
    · intro e he k hk
      have hesz := hspec.edges_size
      by_cases h1 : e = arr.edges.size
      · subst h1; rw [hspec.edge_in_lo] at hk; exact href0.splitBy_bound eIn heIn_lt_arr k hk
      · by_cases h2 : e = arr.edges.size + 1
        · subst h2; rw [hspec.edge_out_hi] at hk; exact href0.splitBy_bound eOut heOut_lt_arr k hk
        · by_cases h3 : e = arr.edges.size + 2
          · subst h3; rw [hspec.edge_chord_lo] at hk; simp at hk
          · by_cases h4 : e = arr.edges.size + 3
            · subst h4; rw [hspec.edge_chord_hi] at hk; simp at hk
            · have helt : e < arr.edges.size := by omega
              by_cases hin : e = eIn
              · subst hin; rw [hspec.edge_in_hi] at hk; injection hk with h; exact Or.inl h.symm
              · by_cases hout : e = eOut
                · subst hout; rw [hspec.edge_out_lo] at hk; injection hk with h; exact Or.inl h.symm
                · by_cases hcB : e ∈ cB
                  · rw [hspec.edge_cB e hcB helt] at hk; exact href0.splitBy_bound e helt k hk
                  · by_cases hlo : prevLoTwin = some e
                    · rw [hspec.edge_prev_lo e hlo] at hk; exact href0.splitBy_bound e helt k hk
                    · by_cases hhi : prevHiTwin = some e
                      · rw [hspec.edge_prev_hi e hhi] at hk; exact href0.splitBy_bound e helt k hk
                      · rw [hspec.edge_other e helt hin hout hlo hhi hcB] at hk
                        exact href0.splitBy_bound e helt k hk
  have hlw_other : ∀ e, e < arr.edges.size → e ≠ eIn → (getEdge arr e).tag = .wall .left →
      (getEdge res.ret.arr e).tag = .wall .left ∧
      (getEdge res.ret.arr e).pStart = (getEdge arr e).pStart ∧
      (getEdge res.ret.arr e).pEnd = (getEdge arr e).pEnd := by
    intro e helt hne_in htag
    have hne_out : e ≠ eOut := fun h ↦ by
      subst h; rw [heOut_eq] at htag; cases hwall_right .left htag
    by_cases hcB : e ∈ cB
    · rw [hspec.edge_cB e hcB helt]; exact ⟨htag, rfl, rfl⟩
    · by_cases hlo : prevLoTwin = some e
      · rw [hspec.edge_prev_lo e hlo]; exact ⟨htag, rfl, rfl⟩
      · by_cases hhi : prevHiTwin = some e
        · rw [hspec.edge_prev_hi e hhi]; exact ⟨htag, rfl, rfl⟩
        · rw [hspec.edge_other e helt hne_in hne_out hlo hhi hcB]; exact ⟨htag, rfl, rfl⟩
  have hlw_cov : ∀ e < res.ret.arr.edges.size, (getEdge res.ret.arr e).tag = .wall .left →
      e < arr.edges.size ∨ e = arr.edges.size := by
    intro e he htag
    have hesz := hspec.edges_size
    by_cases h1 : e = arr.edges.size
    · exact Or.inr h1
    · by_cases h2 : e = arr.edges.size + 1
      · subst h2; rw [hspec.edge_out_hi, heOut_eq] at htag; cases hwall_right .left htag
      · by_cases h3 : e = arr.edges.size + 2
        · subst h3; rw [hspec.edge_chord_lo] at htag; cases htag
        · by_cases h4 : e = arr.edges.size + 3
          · subst h4; rw [hspec.edge_chord_hi] at htag; cases htag
          · exact Or.inl (by omega)
  have htb_ne : ∀ w : Wall, (w = .top ∨ w = .bot) →
      (getEdge arr0 eIn).tag ≠ .wall w ∧ (getEdge arr0 eOut).tag ≠ .wall w := by
    intro w hw
    constructor
    · intro htag
      have hqIn_sp := segCrossPt_spec (Or.inr heIn_cross)
      have hst := hg_in0.interior_strict qIn hqIn_sp.1; rw [htag] at hst
      have hqy : qIn.2 = affEval ℓ qIn.1 := by
        have := hqIn_sp.2; simp only [lineSign_eq_sub] at this; linarith
      rcases hw with rfl | rfl
      · simp only [onOpenWall_top] at hst
        have hlt_b := hbox.eval_abs_lt (by simp : ℓ ∈ L ++ [ℓ])
          (abs_le.mpr ⟨le_of_lt hst.1.2.1, le_of_lt hst.1.2.2⟩)
        rw [← hqy, hst.1.1, abs_of_pos (by linarith [hbox.hY])] at hlt_b; linarith
      · simp only [onOpenWall_bot] at hst
        have hlt_b := hbox.eval_abs_lt (by simp : ℓ ∈ L ++ [ℓ])
          (abs_le.mpr ⟨le_of_lt hst.1.2.1, le_of_lt hst.1.2.2⟩)
        rw [← hqy, hst.1.1, abs_neg, abs_of_pos (by linarith [hbox.hY])] at hlt_b; linarith
    · intro htag; have := hwall_right w htag; rcases hw with rfl | rfl <;> cases this
  have htop_ok' : res.ret.arr.topWall < res.ret.arr.edges.size ∧
      (getEdge res.ret.arr res.ret.arr.topWall).tag = .wall .top ∧
      (getEdge res.ret.arr res.ret.arr.topWall).pStart = (box.M, box.Y) ∧
      (getEdge res.ret.arr res.ret.arr.topWall).pEnd = (-box.M, box.Y) := by
    rw [hspec.topWall_eq]
    obtain ⟨hlt, htag, hs, he⟩ := hc.topWall_ok
    have hne_in : arr.topWall ≠ eIn := fun h ↦
      (htb_ne .top (Or.inl rfl)).1 (by rw [← heIn_eq, ← h, htag])
    have hne_out : arr.topWall ≠ eOut := fun h ↦
      (htb_ne .top (Or.inl rfl)).2 (by rw [← heOut_eq, ← h, htag])
    refine ⟨by rw [hspec.edges_size]; omega, ?_⟩
    by_cases hcB : arr.topWall ∈ cB
    · rw [hspec.edge_cB _ hcB hlt]; exact ⟨htag, hs, he⟩
    · by_cases hlo : prevLoTwin = some arr.topWall
      · rw [hspec.edge_prev_lo _ hlo]; exact ⟨htag, hs, he⟩
      · by_cases hhi : prevHiTwin = some arr.topWall
        · rw [hspec.edge_prev_hi _ hhi]; exact ⟨htag, hs, he⟩
        · rw [hspec.edge_other _ hlt hne_in hne_out hlo hhi hcB]; exact ⟨htag, hs, he⟩
  have hbot_ok' : res.ret.arr.botWall < res.ret.arr.edges.size ∧
      (getEdge res.ret.arr res.ret.arr.botWall).tag = .wall .bot ∧
      (getEdge res.ret.arr res.ret.arr.botWall).pStart = (-box.M, -box.Y) ∧
      (getEdge res.ret.arr res.ret.arr.botWall).pEnd = (box.M, -box.Y) := by
    rw [hspec.botWall_eq]
    obtain ⟨hlt, htag, hs, he⟩ := hc.botWall_ok
    have hne_in : arr.botWall ≠ eIn := fun h ↦
      (htb_ne .bot (Or.inr rfl)).1 (by rw [← heIn_eq, ← h, htag])
    have hne_out : arr.botWall ≠ eOut := fun h ↦
      (htb_ne .bot (Or.inr rfl)).2 (by rw [← heOut_eq, ← h, htag])
    refine ⟨by rw [hspec.edges_size]; omega, ?_⟩
    by_cases hcB : arr.botWall ∈ cB
    · rw [hspec.edge_cB _ hcB hlt]; exact ⟨htag, hs, he⟩
    · by_cases hlo : prevLoTwin = some arr.botWall
      · rw [hspec.edge_prev_lo _ hlo]; exact ⟨htag, hs, he⟩
      · by_cases hhi : prevHiTwin = some arr.botWall
        · rw [hspec.edge_prev_hi _ hhi]; exact ⟨htag, hs, he⟩
        · rw [hspec.edge_other _ hlt hne_in hne_out hlo hhi hcB]; exact ⟨htag, hs, he⟩
  refine ⟨cA, eOut, cB,
    { hf := hf
      hzone := hzone_f
      hspec := hspec
      htime := htime
      heOut_lt0 := heOut_lt0
      heOut_face0 := heOut_face0
      heOut_eq := heOut_eq
      heIn_eq := heIn_eq
      hout0 := hout0
      hne_io := hne_io
      htag_ne_io := htag_ne_io
      hx_lt := hx_lt'
      hwall_right := hwall_right
      hg_in0 := hg_in0
      hg_out0 := hg_out0
      hlo_disj := hlo_disj
      hhi_disj := hhi_disj
      core' :=
        { visited_nodup := hvis'_nd
          visited_ok := hvis'_ok
          faces_size := hfsz'
          edges_size := hesz'
          unvisited_same := hunvis_same'
          face_edges_ne := hface_ne'
          face_edges_nodup := hface_nd'
          face_edges_lt := hface_lt'
          face_edges_owner := hface_own'
          edge_face_lt := hedge_face_lt'
          edge_in_owner := hedge_in_own'
          face_tags_nodup := hface_tags'
          face_cyc := hface_cyc'
          edge_geom_split := hgeom_split'
          topWall_eq := hspec.topWall_eq.trans hc.topWall_eq
          botWall_eq := hspec.botWall_eq.trans hc.botWall_eq
          topWall_ok := htop_ok'
          botWall_ok := hbot_ok'
          rightWall_eq := hspec.rightWall_eq.trans hc.rightWall_eq
          refines := href' }
      hzone_bounds := hzone_bounds
      hcov_new := hcov_new
      hlw_other := hlw_other
      hlw_cov := hlw_cov
      htag_pres := fun e helt ↦ by
        by_cases hin : e = eIn
        · subst hin; rw [hspec.edge_in_hi]
        · by_cases hout : e = eOut
          · subst hout; rw [hspec.edge_out_lo]
          · by_cases hcB : e ∈ cB
            · rw [hspec.edge_cB e hcB helt]
            · by_cases hlo : prevLoTwin = some e
              · rw [hspec.edge_prev_lo e hlo]
              · by_cases hhi : prevHiTwin = some e
                · rw [hspec.edge_prev_hi e hhi]
                · rw [hspec.edge_other e helt hin hout hlo hhi hcB] }⟩

end Papers.arxiv_2401_02897
