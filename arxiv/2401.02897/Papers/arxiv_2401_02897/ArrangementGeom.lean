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

public import Papers.arxiv_2401_02897.ArrangementBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Arrangement Zone-Split Geometry and Zone Complexity Bound

This module establishes the geometric properties needed for incremental line insertion into a
clipped planar line arrangement (`ArrangementBase.lean`):

## Main definitions

- `rotateToEdge`: rotates a cyclic half-edge list so a given edge moves to the head.

## Main results

- `no_vertex_on_new_line`: under `LinesGP (L ++ [ℓ])` and `box.Valid (L ++ [ℓ])`, no arrangement
  vertex lies on the new line `ℓ`.
- `rotateToEdge_props`: permutation, `Nodup`, head-placement, and `CyclicEdges` preservation.
- `face_zone_split_unique`: unique crossing and CCW split of a zone face crossed by `ℓ`.
- `sum_zone_face_lengths_le`: total edge count across all faces in the zone of `ℓ` is at most
  `10 * L.length + 4` (directly from `ZoneTheorem.zone_theorem`).
-/

public section

namespace Papers.arxiv_2401_02897

/-- Two half-edges of the same face with distinct tags cannot share an open-interior point. -/
private lemma not_same_open_crossing {L : List (ℝ × ℝ)} {box : BoundingBox}
    (hM : 0 < box.M) (hY : 0 < box.Y)
    {σ : Fin L.length → Bool} {he₁ he₂ : ArrHalfEdge}
    (hg₁ : EdgeGeom L box σ he₁) (hg₂ : EdgeGeom L box σ he₂)
    (htag_ne : he₁.tag ≠ he₂.tag) {q : ℝ × ℝ}
    (hq₁ : onOpenSeg he₁.pStart he₁.pEnd q) (hq₂ : onOpenSeg he₂.pStart he₂.pEnd q) :
    False := by
  have hs₁ := hg₁.interior_strict q hq₁
  have hs₂ := hg₂.interior_strict q hq₂
  have hd₁ := hg₁.dir
  cases ht1 : he₁.tag with
  | wall w₁ =>
    rw [ht1] at hs₁
    cases ht2 : he₂.tag with
    | wall w₂ =>
      rw [ht2] at hs₂
      have hwne : w₁ ≠ w₂ := fun h ↦ htag_ne (by rw [ht1, ht2, h])
      cases w₁ <;> cases w₂ <;> simp only [onOpenWall_bot, onOpenWall_right, onOpenWall_top,
        onOpenWall_left] at hs₁ hs₂ <;>
        first | exact hwne rfl | linarith [hs₁.1, hs₂.1]
    | line j =>
      rw [ht2] at hs₂; obtain ⟨_, hq_box, _⟩ := hs₂
      cases w₁ <;> simp only [onOpenWall_bot, onOpenWall_right, onOpenWall_top,
        onOpenWall_left, openBox_iff] at hs₁ hq_box <;> linarith
  | line i =>
    rw [ht1] at hs₁
    rw [edgeDirOK_of_line ht1] at hd₁
    obtain ⟨hi, hq_box, _⟩ := hs₁; obtain ⟨_, hs_i, he_i, _⟩ := hd₁
    have hq_on_i : affEval L[i] q.1 = q.2 := by
      obtain ⟨t, _, _, hqt⟩ := hq₁
      have hx : q.1 = he₁.pStart.1 + t * (he₁.pEnd.1 - he₁.pStart.1) := congrArg Prod.fst hqt
      have hy : q.2 = he₁.pStart.2 + t * (he₁.pEnd.2 - he₁.pStart.2) := congrArg Prod.snd hqt
      rw [hx, hy]; simp only [affEval_eq_mul_add] at hs_i he_i ⊢; nlinarith
    cases ht2 : he₂.tag with
    | wall w₂ =>
      rw [ht2] at hs₂
      cases w₂ <;> simp only [onOpenWall_bot, onOpenWall_right, onOpenWall_top,
        onOpenWall_left, openBox_iff] at hs₂ hq_box <;> linarith
    | line j =>
      rw [ht2] at hs₂; obtain ⟨hj, _, hst₂⟩ := hs₂
      have hij : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩ :=
        fun h ↦ htag_ne (by rw [ht1, ht2]; congr 1; exact congrArg Fin.val h)
      have hstrict := hst₂ ⟨i, hi⟩ hij
      cases hσi : σ ⟨i, hi⟩ <;>
        simp only [hσi, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hstrict <;> linarith

/-- Under `LinesGP (L ++ [ℓ])` and `box.Valid (L ++ [ℓ])`, no vertex (`pStart` or `pEnd`) of `arr`
lies on the new line `ℓ`. -/
theorem no_vertex_on_new_line {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ])) :
    ∀ e (he : e < arr.edges.size),
      lineSign ℓ arr.edges[e].pStart ≠ 0 ∧ lineSign ℓ arr.edges[e].pEnd ≠ 0 := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hlast : (L ++ [ℓ])[L.length]'(by omega) = ℓ := by simp
  have hℓ_mem : ℓ ∈ L ++ [ℓ] := by simp
  have hnot_two : ∀ (v : ℝ × ℝ) (t₁ t₂ : EdgeTag), t₁ ≠ t₂ →
      closedBox box v → lineSign ℓ v = 0 →
      (match t₁ with
        | .wall .bot => v.2 = -box.Y
        | .wall .right => v.1 = box.M
        | .wall .top => v.2 = box.Y
        | .wall .left => v.1 = -box.M
        | .line i => ∃ hi : i < L.length, affEval L[i] v.1 = v.2) →
      (match t₂ with
        | .wall .bot => v.2 = -box.Y
        | .wall .right => v.1 = box.M
        | .wall .top => v.2 = box.Y
        | .wall .left => v.1 = -box.M
        | .line i => ∃ hi : i < L.length, affEval L[i] v.1 = v.2) →
      False := by
    intro v t₁ t₂ htne hvBox hvℓ h1 h2
    have hv_eq : affEval ℓ v.1 = v.2 := by simp only [lineSign_eq_sub] at hvℓ; linarith
    have hv_abs : |v.1| ≤ box.M := abs_le.mpr ⟨hvBox.1, hvBox.2.1⟩
    have hv_y_lt : |v.2| < box.Y := by rw [← hv_eq]; exact hbox.eval_abs_lt hℓ_mem hv_abs
    have hnot_tb : ∀ w : Wall, (w = .top ∨ w = .bot) →
        (match w with | .bot => v.2 = -box.Y | .top => v.2 = box.Y | _ => True) → False := by
      intro w hw hvw
      rcases hw with rfl | rfl
      · rw [hvw, abs_of_pos (by linarith [hbox.hY])] at hv_y_lt; linarith
      · rw [hvw, abs_neg, abs_of_pos (by linarith [hbox.hY])] at hv_y_lt; linarith
    have hnot_lr_line : ∀ (i : ℕ) (hi : i < L.length),
        (v.1 = -box.M ∨ v.1 = box.M) → affEval L[i] v.1 = v.2 → False := by
      intro i hi hvx hvi
      have hli : (L ++ [ℓ])[i]'(by omega) = L[i] := List.getElem_append_left hi
      have hne_s : L[i].1 - ℓ.1 ≠ 0 := by
        have h := hgp.distinctSlopes ⟨i, by omega⟩ ⟨L.length, by omega⟩
          (by intro h; simp at h; omega)
        simp only [Fin.getElem_fin, hli, hlast] at h
        exact sub_ne_zero.mpr h
      have hv1 : v.1 = (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) := by
        simp only [affEval_eq_mul_add] at hvi hv_eq; rw [eq_div_iff hne_s]; linarith
      have hint := hbox.hinter ⟨i, by omega⟩ ⟨L.length, by omega⟩
        (by intro h; simp at h; omega)
      simp only [Fin.getElem_fin, hli, hlast] at hint
      rw [← hv1] at hint
      rcases hvx with h | h
      · rw [h, abs_neg, abs_of_pos (by linarith [hbox.hM])] at hint; linarith
      · rw [h, abs_of_pos (by linarith [hbox.hM])] at hint; linarith
    cases t₁ with
    | wall w₁ =>
      cases w₁ with
      | bot => exact hnot_tb .bot (Or.inr rfl) h1
      | top => exact hnot_tb .top (Or.inl rfl) h1
      | left =>
        cases t₂ with
        | wall w₂ =>
          cases w₂ with
          | bot => exact hnot_tb .bot (Or.inr rfl) h2
          | top => exact hnot_tb .top (Or.inl rfl) h2
          | left => exact htne rfl
          | right => linarith [hbox.hM, h1, h2]
        | line j => exact hnot_lr_line j h2.1 (Or.inl h1) h2.2
      | right =>
        cases t₂ with
        | wall w₂ =>
          cases w₂ with
          | bot => exact hnot_tb .bot (Or.inr rfl) h2
          | top => exact hnot_tb .top (Or.inl rfl) h2
          | left => linarith [hbox.hM, h1, h2]
          | right => exact htne rfl
        | line j => exact hnot_lr_line j h2.1 (Or.inr h1) h2.2
    | line i =>
      obtain ⟨hi, hvi⟩ := h1
      cases t₂ with
      | wall w₂ =>
        cases w₂ with
        | bot => exact hnot_tb .bot (Or.inr rfl) h2
        | top => exact hnot_tb .top (Or.inl rfl) h2
        | left => exact hnot_lr_line i hi (Or.inl h2) hvi
        | right => exact hnot_lr_line i hi (Or.inr h2) hvi
      | line j =>
        obtain ⟨hj, hvj⟩ := h2
        have hij : i ≠ j := fun h ↦ htne (congrArg EdgeTag.line h)
        have hli : (L ++ [ℓ])[i]'(by omega) = L[i] := List.getElem_append_left hi
        have hlj : (L ++ [ℓ])[j]'(by omega) = L[j] := List.getElem_append_left hj
        have h3 := hgp.noThreeConcurrent ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨L.length, by omega⟩
          (by intro h; simp at h; omega)
          (by intro h; simp at h; omega)
          (by intro h; simp at h; omega) v
        apply h3
        refine ⟨?_, ?_, ?_⟩
        · simpa only [Fin.getElem_fin, hli] using hvi
        · simpa only [Fin.getElem_fin, hlj] using hvj
        · simpa only [Fin.getElem_fin, hlast] using hv_eq
  have htag_eqs : ∀ (f : ℕ) (he : ArrHalfEdge), EdgeDirOK L box (σ f) he →
      (match he.tag with
        | .wall .bot => he.pStart.2 = -box.Y
        | .wall .right => he.pStart.1 = box.M
        | .wall .top => he.pStart.2 = box.Y
        | .wall .left => he.pStart.1 = -box.M
        | .line i => ∃ hi : i < L.length, affEval L[i] he.pStart.1 = he.pStart.2) ∧
      (match he.tag with
        | .wall .bot => he.pEnd.2 = -box.Y
        | .wall .right => he.pEnd.1 = box.M
        | .wall .top => he.pEnd.2 = box.Y
        | .wall .left => he.pEnd.1 = -box.M
        | .line i => ∃ hi : i < L.length, affEval L[i] he.pEnd.1 = he.pEnd.2) := by
    intro f he hd
    cases htag : he.tag with
    | wall w =>
      cases w with
      | bot => rw [edgeDirOK_of_wall_bot htag] at hd; exact ⟨hd.2.1, hd.2.2⟩
      | right => rw [edgeDirOK_of_wall_right htag] at hd; exact ⟨hd.1, hd.2.1⟩
      | top => rw [edgeDirOK_of_wall_top htag] at hd; exact ⟨hd.2.1, hd.2.2⟩
      | left => rw [edgeDirOK_of_wall_left htag] at hd; exact ⟨hd.1, hd.2.1⟩
    | line i =>
      rw [edgeDirOK_of_line htag] at hd; obtain ⟨hi, hs, he', _⟩ := hd
      exact ⟨⟨hi, hs⟩, ⟨hi, he'⟩⟩
  have hend_ne : ∀ e (he : e < arr.edges.size), lineSign ℓ arr.edges[e].pEnd ≠ 0 := by
    intro e he hv0
    set f := arr.edges[e].face
    have hf : f < arr.faces.size := hinv.edge_face_lt e he
    set es := arr.faces[f].edges
    have he_in : e ∈ es := hinv.edge_in_owner e he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he_in
    set k' := (k + 1) % es.length
    have hk' : k' < es.length := Nat.mod_lt _ (by omega)
    set e' := es[k']'hk'
    have he' : e' < arr.edges.size := hinv.face_edges_lt f hf e' (List.getElem_mem hk')
    have hcyc := hinv.face_cyc f hf k hk
    rw [hke, getEdge_eq arr he, getEdge_eq arr he'] at hcyc
    have hne_idx : k ≠ k' := by
      intro hkk
      have hee' : e = e' := by rw [← hke]; simp only [e', hkk]
      have hp_eq : arr.edges[e].pEnd = arr.edges[e].pStart := by simpa [hee'] using hcyc
      have hd := (hinv.edge_geom e he).dir
      cases htag : arr.edges[e].tag with
      | wall w =>
        cases w with
        | bot =>
          rw [edgeDirOK_of_wall_bot htag] at hd; have := congrArg Prod.fst hp_eq; linarith [hd.1]
        | right =>
          rw [edgeDirOK_of_wall_right htag] at hd
          have := congrArg Prod.snd hp_eq; linarith [hd.2.2]
        | top =>
          rw [edgeDirOK_of_wall_top htag] at hd; have := congrArg Prod.fst hp_eq; linarith [hd.1]
        | left =>
          rw [edgeDirOK_of_wall_left htag] at hd; have := congrArg Prod.snd hp_eq; linarith [hd.2.2]
      | line i =>
        rw [edgeDirOK_of_line htag] at hd; obtain ⟨hi, _, _, hdir⟩ := hd
        have := congrArg Prod.fst hp_eq
        cases hσ : σ arr.edges[e].face ⟨i, hi⟩ <;>
          simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir <;> linarith
    have htag_ne : arr.edges[e].tag ≠ arr.edges[e'].tag := by
      have hnd := hinv.face_tags_nodup f hf
      intro heq
      have h1 : (es.map (fun x ↦ (getEdge arr x).tag))[k]'(by simp [hk]) = arr.edges[e].tag := by
        simp [hke, getEdge_eq arr he]
      have h2 : (es.map (fun x ↦ (getEdge arr x).tag))[k']'(by simp [hk']) = arr.edges[e'].tag := by
        simp [e', getEdge_eq arr he']
      have h3 : (es.map (fun x ↦ (getEdge arr x).tag))[k]'(by simp [hk]) =
          (es.map (fun x ↦ (getEdge arr x).tag))[k']'(by simp [hk']) := by rw [h1, h2, heq]
      exact hne_idx ((List.Nodup.getElem_inj_iff hnd).mp h3)
    have hf' : arr.edges[e'].face = f := by
      have := hinv.face_edges_owner f hf e' (List.getElem_mem hk')
      rwa [getEdge_eq arr he'] at this
    have hg1 := hinv.edge_geom e he
    have hg2 := hinv.edge_geom e' he'
    have ht1 := (htag_eqs f arr.edges[e] hg1.dir).2
    have ht2 := (htag_eqs f arr.edges[e'] (hf' ▸ hg2.dir)).1
    rw [← hcyc] at ht2
    exact hnot_two arr.edges[e].pEnd arr.edges[e].tag arr.edges[e'].tag htag_ne
      hg1.end_box hv0 ht1 ht2
  intro e he
  refine ⟨?_, hend_ne e he⟩
  set f := arr.edges[e].face
  have hf : f < arr.faces.size := hinv.edge_face_lt e he
  set es := arr.faces[f].edges
  have he_in : e ∈ es := hinv.edge_in_owner e he
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he_in
  set kp := (k + es.length - 1) % es.length
  have hkp : kp < es.length := Nat.mod_lt _ (by omega)
  have hmod : (kp + 1) % es.length = k := by
    dsimp only [kp]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h1 : 0 + es.length - 1 = es.length - 1 := by omega
      have h2 : (es.length - 1) % es.length = es.length - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : es.length - 1 + 1 = es.length := by omega
      rw [h1, h2, h3, Nat.mod_self]
    · have h1 : k + es.length - 1 = es.length + (k - 1) := by omega
      have h2 : (es.length + (k - 1)) % es.length = k - 1 := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h3 : k - 1 + 1 = k := by omega
      rw [h1, h2, h3, Nat.mod_eq_of_lt hk]
  set ep := es[kp]'hkp
  have hep : ep < arr.edges.size := hinv.face_edges_lt f hf ep (List.getElem_mem hkp)
  have hcyc := hinv.face_cyc f hf kp hkp
  change (getEdge arr (es[kp]'hkp)).pEnd =
    (getEdge arr (es[(kp + 1) % es.length]'(Nat.mod_lt _ (by omega)))).pStart at hcyc
  have hep_eq : es[kp]'hkp = ep := rfl
  rw [hep_eq] at hcyc
  simp only [hmod, hke, getEdge_eq arr he, getEdge_eq arr hep] at hcyc
  rw [← hcyc]
  exact hend_ne ep hep

/-- Rotates a list `es` so that the first occurrence of `e` moves to the head. -/
@[expose]
def rotateToEdge (e : ℕ) (es : List ℕ) : List ℕ :=
  let pref := es.takeWhile (· != e)
  let suff := es.dropWhile (· != e)
  suff ++ pref

/-- Expansion of `rotateToEdge` into `dropWhile ++ takeWhile`. -/
theorem rotateToEdge_eq_append (e : ℕ) (es : List ℕ) :
    rotateToEdge e es = es.dropWhile (· != e) ++ es.takeWhile (· != e) := rfl

private lemma dropWhile_ne_cons {e : ℕ} {es : List ℕ} (he : e ∈ es) :
    ∃ rest, es.dropWhile (· != e) = e :: rest := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    by_cases hxe : x = e
    · subst hxe; exact ⟨xs, by simp [List.dropWhile]⟩
    · have hne : (x != e) = true := by simp [hxe]
      rcases List.mem_cons.mp he with rfl | hm
      · exact absurd rfl hxe
      · obtain ⟨rest, hr⟩ := ih hm
        exact ⟨rest, by simp [List.dropWhile, hne, hr]⟩

/-- `rotateToEdge` preserves membership, length, `Nodup`, and `CyclicEdges`. -/
theorem rotateToEdge_props {arr : Arrangement} {es : List ℕ} {e : ℕ}
    (he : e ∈ es) (hnd : es.Nodup) (hcyc : CyclicEdges arr es) :
    let rot := rotateToEdge e es
    rot.Perm es ∧ rot.length = es.length ∧ rot.Nodup ∧
    (∃ rest, rot = e :: rest) ∧ CyclicEdges arr rot := by
  set pref := es.takeWhile (· != e)
  set suff := es.dropWhile (· != e)
  have hsplit : pref ++ suff = es := List.takeWhile_append_dropWhile
  have hperm : (suff ++ pref).Perm es := by
    rw [← hsplit]; exact List.perm_append_comm
  have hlen : (suff ++ pref).length = es.length := hperm.length_eq
  have hnd' : (suff ++ pref).Nodup := hperm.nodup_iff.mpr hnd
  obtain ⟨rest, hrest⟩ := dropWhile_ne_cons he
  have hrot_def : rotateToEdge e es = suff ++ pref := rfl
  refine ⟨hperm, hlen, hnd', ⟨rest ++ pref, by
    rw [hrot_def]; change es.dropWhile (· != e) ++ pref = e :: (rest ++ pref); rw [hrest]; rfl⟩, ?_⟩
  intro k hk
  change k < (suff ++ pref).length at hk
  change (getEdge arr ((suff ++ pref)[k]'hk)).pEnd =
    (getEdge arr ((suff ++ pref)[(k + 1) % (suff ++ pref).length]'(Nat.mod_lt _ (by omega)))).pStart
  have hlen_ps : (pref ++ suff).length = es.length := by rw [hsplit]
  have hlen_p : pref.length + suff.length = es.length := by
    rw [← List.length_append, hsplit]
  have hrot_get : ∀ (j : ℕ) (hj : j < (suff ++ pref).length),
      (suff ++ pref)[j]'hj = es[(j + pref.length) % es.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hjs : j < suff.length
    · rw [List.getElem_append_left hjs]
      have hmod : (j + pref.length) % es.length = pref.length + j := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod]
      have : es[pref.length + j]'(by omega) = (pref ++ suff)[pref.length + j]'(by omega) := by
        simp [hsplit]
      rw [this, List.getElem_append_right (by omega)]
      simp
    · rw [List.getElem_append_right (by omega)]
      have hmod : (j + pref.length) % es.length = j - suff.length := by
        have h1 : j + pref.length = es.length + (j - suff.length) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      have : es[j - suff.length]'(by omega) = (pref ++ suff)[j - suff.length]'(by omega) := by
        simp [hsplit]
      rw [this, List.getElem_append_left (by omega)]
  have h1 := hrot_get k hk
  have h2 := hrot_get ((k + 1) % (suff ++ pref).length) (Nat.mod_lt _ (by omega))
  rw [h1, h2]
  have hidx : ((k + 1) % (suff ++ pref).length + pref.length) % es.length =
      ((k + pref.length) % es.length + 1) % es.length := by
    rw [hlen, Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  simp only [hidx]
  exact hcyc ((k + pref.length) % es.length) (Nat.mod_lt _ (by omega))

/-- Algebraic Zone-Split Theorem for a single face `f`: when new line `ℓ` enters `f` across `e_in`
from ABOVE (`lineSign > 0`) to BELOW (`lineSign < 0`), rotating `f.edges` to `e_in` decomposes
uniquely as `e_in :: chainA ++ [e_out] ++ chainB` where `chainA` stays strictly below `ℓ`, `e_out`
crosses strictly from below to above, `chainB` stays strictly above `ℓ`, `p_in.1 < p_out.1`,
`CellInZone L ℓ (σ f)`, and `e_out` is either `.wall .right` or `.line i`. -/
theorem face_zone_split_unique {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    {f : ℕ} (hf : f < arr.faces.size) {e_in : ℕ}
    (he_in_mem : e_in ∈ arr.faces[f].edges)
    (hpos_in : 0 < lineSign ℓ (getEdge arr e_in).pStart)
    (hneg_in : lineSign ℓ (getEdge arr e_in).pEnd < 0) :
    ∃ (chainA : List ℕ) (e_out : ℕ) (chainB : List ℕ),
      rotateToEdge e_in arr.faces[f].edges = e_in :: chainA ++ e_out :: chainB ∧
      (∀ e ∈ chainA, lineSign ℓ (getEdge arr e).pStart < 0 ∧
        lineSign ℓ (getEdge arr e).pEnd < 0) ∧
      (lineSign ℓ (getEdge arr e_out).pStart < 0 ∧
        0 < lineSign ℓ (getEdge arr e_out).pEnd) ∧
      (∀ e ∈ chainB, 0 < lineSign ℓ (getEdge arr e).pStart ∧
        0 < lineSign ℓ (getEdge arr e).pEnd) ∧
      (segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ).1 <
        (segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ).1 ∧
      CellInZone L ℓ (σ f) ∧
      (∀ w : Wall, (getEdge arr e_out).tag = .wall w → w = .right) := by
  have hrot := rotateToEdge_props he_in_mem (hinv.face_edges_nodup f hf) (hinv.face_cyc f hf)
  obtain ⟨hperm, hlen, hnd, ⟨rest, hrot_eq⟩, hcyc⟩ := hrot
  set rot := rotateToEdge e_in arr.faces[f].edges
  have hmem_f : ∀ e ∈ rot, e < arr.edges.size ∧ (getEdge arr e).face = f := fun e he ↦ by
    have hm := hperm.subset he
    exact ⟨hinv.face_edges_lt f hf e hm, hinv.face_edges_owner f hf e hm⟩
  have hgeom_f : ∀ e ∈ rot, EdgeGeom L box (σ f) (getEdge arr e) := fun e he ↦ by
    have hm := hmem_f e he
    rw [getEdge_eq arr hm.1]
    have hown : arr.edges[e].face = f := by rw [← getEdge_eq arr hm.1]; exact hm.2
    have hg := hinv.edge_geom e hm.1
    rw [hown] at hg
    exact hg
  have htag_ne_f : ∀ e₁ ∈ rot, ∀ e₂ ∈ rot, e₁ ≠ e₂ →
      (getEdge arr e₁).tag ≠ (getEdge arr e₂).tag := fun e₁ he₁ e₂ he₂ hne heqt ↦ by
    have hnd_tags := hinv.face_tags_nodup f hf
    obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem (hperm.subset he₁)
    obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem (hperm.subset he₂)
    have h1 : (arr.faces[f].edges.map (fun e ↦ (getEdge arr e).tag))[k₁]'(by simp [hk₁]) =
        (arr.faces[f].edges.map (fun e ↦ (getEdge arr e).tag))[k₂]'(by simp [hk₂]) := by
      simp [heqt]
    have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hnd_tags).mp h1
    subst hk_eq; exact hne rfl
  have hno_vert := no_vertex_on_new_line hinv hgp hbox
  have hMpos : 0 < box.M := by linarith [hbox.hM]
  have hYpos : 0 < box.Y := by linarith [hbox.hY]
  -- No edge `e ∈ rest` crosses `(+ → -)` (else it shares the unique min-`x` crossing with `e_in`).
  have hno_other_in : ∀ e ∈ rest,
      ¬ (0 < lineSign ℓ (getEdge arr e).pStart ∧ lineSign ℓ (getEdge arr e).pEnd < 0) := by
    intro e he hc
    have he_rot : e ∈ rot := by rw [hrot_eq]; exact List.mem_cons_of_mem _ he
    have he_in_rot : e_in ∈ rot := by rw [hrot_eq]; exact List.mem_cons_self
    have hne : e ≠ e_in := by
      intro h; subst h; rw [hrot_eq] at hnd; exact (List.nodup_cons.mp hnd).1 he
    have hg₁ := hgeom_f e_in he_in_rot
    have hg₂ := hgeom_f e he_rot
    set q₁ := segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ
    set q₂ := segCrossPt (getEdge arr e).pStart (getEdge arr e).pEnd ℓ
    have hq₁ := segCrossPt_spec (Or.inr ⟨hpos_in, hneg_in⟩)
    have hq₂ := segCrossPt_spec (Or.inr hc)
    have ho₁ := orient2D_nonneg_of_edgeGeom hg₁
      (closedBox_of_onOpenSeg hg₂.start_box hg₂.end_box hq₂.1)
      (inClosedCell_of_onOpenSeg hg₂.start_cell hg₂.end_cell hq₂.1)
    have ho₂ := orient2D_nonneg_of_edgeGeom hg₂
      (closedBox_of_onOpenSeg hg₁.start_box hg₁.end_box hq₁.1)
      (inClosedCell_of_onOpenSeg hg₁.start_cell hg₁.end_cell hq₁.1)
    rw [orient2D_line_crossing hq₁.1 hq₁.2 hq₂.2] at ho₁
    rw [orient2D_line_crossing hq₂.1 hq₂.2 hq₁.2] at ho₂
    have hx_eq : q₁.1 = q₂.1 := by nlinarith [hpos_in, hneg_in, hc.1, hc.2]
    have hq_eq : q₁ = q₂ := by
      have h1 : lineSign ℓ q₁ = 0 := hq₁.2
      have h2 : lineSign ℓ q₂ = 0 := hq₂.2
      simp only [lineSign_eq_sub, affEval_eq_mul_add] at h1 h2
      rw [hx_eq] at h1
      exact Prod.ext hx_eq (by linarith)
    have hq₂' : onOpenSeg (getEdge arr e).pStart (getEdge arr e).pEnd q₁ := by
      rw [hq_eq]; exact hq₂.1
    exact not_same_open_crossing hMpos hYpos hg₁ hg₂
      (htag_ne_f e_in he_in_rot e he_rot hne.symm) hq₁.1 hq₂'
  -- Walk `rest` to split at the unique `(- → +)` crossing `e_out`.
  have hwalk : ∀ (xs : List ℕ), (∀ e ∈ xs, e ∈ rest) →
      (∀ (k : ℕ) (hk : k + 1 < xs.length),
        (getEdge arr xs[k]).pEnd = (getEdge arr xs[k + 1]).pStart) →
      (∀ hne : xs ≠ [],
        lineSign ℓ (getEdge arr (xs[0]'(List.length_pos_of_ne_nil hne))).pStart < 0) →
      (∀ hne : xs ≠ [], 0 < lineSign ℓ (getEdge arr
        (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos))).pEnd) →
      xs ≠ [] →
      ∃ (cA : List ℕ) (e_out : ℕ) (cB : List ℕ),
        xs = cA ++ e_out :: cB ∧
        (∀ e ∈ cA, lineSign ℓ (getEdge arr e).pStart < 0 ∧
          lineSign ℓ (getEdge arr e).pEnd < 0) ∧
        (lineSign ℓ (getEdge arr e_out).pStart < 0 ∧
          0 < lineSign ℓ (getEdge arr e_out).pEnd) ∧
        (∀ e ∈ cB, 0 < lineSign ℓ (getEdge arr e).pStart ∧
          0 < lineSign ℓ (getEdge arr e).pEnd) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hne; exact absurd rfl hne
    | cons x tail ih =>
      intro hsub hch hstart hend _
      have hx_start : lineSign ℓ (getEdge arr x).pStart < 0 := hstart (List.cons_ne_nil _ _)
      have hx_mem := hmem_f x (by
        rw [hrot_eq]; exact List.mem_cons_of_mem _ (hsub x List.mem_cons_self))
      have hx_end_ne : lineSign ℓ (getEdge arr x).pEnd ≠ 0 := by
        rw [getEdge_eq arr hx_mem.1]; exact (hno_vert x hx_mem.1).2
      rcases lt_or_gt_of_ne hx_end_ne with hneg | hpos
      · have htail_ne : tail ≠ [] := by
          intro ht; subst ht
          have := hend (List.cons_ne_nil _ _); simp at this; linarith
        have htail_start :
            lineSign ℓ (getEdge arr (tail[0]'(List.length_pos_of_ne_nil htail_ne))).pStart < 0 := by
          have h0 : (getEdge arr x).pEnd =
              (getEdge arr (tail[0]'(List.length_pos_of_ne_nil htail_ne))).pStart :=
            hch 0 (by simp [List.length_pos_of_ne_nil htail_ne])
          rw [← h0]; exact hneg
        have htail_end : 0 < lineSign ℓ (getEdge arr (tail[tail.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil htail_ne) one_pos))).pEnd := by
          have h := hend (List.cons_ne_nil _ _)
          have hidx : (x :: tail)[(x :: tail).length - 1]'(by simp) =
              tail[tail.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil htail_ne) one_pos) := by
            cases tail with
            | nil => exact absurd rfl htail_ne
            | cons _ _ => simp
          rw [← hidx]; exact h
        obtain ⟨cA, e_out, cB, hteq, hcA, hout, hcB⟩ := ih
          (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
          (fun k hk ↦ hch (k + 1) (by simp; omega))
          (fun _ ↦ htail_start) (fun _ ↦ htail_end) htail_ne
        refine ⟨x :: cA, e_out, cB, by simp [hteq], ?_, hout, hcB⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨hx_start, hneg⟩
        · exact hcA e hm
      · refine ⟨[], x, tail, rfl, fun _ h ↦ by simp at h, ⟨hx_start, hpos⟩, ?_⟩
        have hall_pos : ∀ (ys : List ℕ), (∀ e ∈ ys, e ∈ rest) →
            (∀ (k : ℕ) (hk : k + 1 < ys.length),
              (getEdge arr ys[k]).pEnd = (getEdge arr ys[k + 1]).pStart) →
            (∀ hne : ys ≠ [],
              (0 : ℝ) < lineSign ℓ (getEdge arr (ys[0]'(List.length_pos_of_ne_nil hne))).pStart) →
            ∀ e ∈ ys, (0 : ℝ) < lineSign ℓ (getEdge arr e).pStart ∧
              (0 : ℝ) < lineSign ℓ (getEdge arr e).pEnd := by
          intro ys
          induction ys with
          | nil => intro _ _ _ _ h; simp at h
          | cons y ys' ihy =>
            intro hys_sub hys_ch hys_s
            have hy_s : 0 < lineSign ℓ (getEdge arr y).pStart := by
              have := hys_s (List.cons_ne_nil y ys')
              simpa only [List.getElem_cons_zero] using this
            have hy_mem := hmem_f y (by
              rw [hrot_eq]; exact List.mem_cons_of_mem _ (hys_sub y List.mem_cons_self))
            have hy_e_ne : lineSign ℓ (getEdge arr y).pEnd ≠ 0 := by
              rw [getEdge_eq arr hy_mem.1]; exact (hno_vert y hy_mem.1).2
            have hy_e : 0 < lineSign ℓ (getEdge arr y).pEnd := by
              rcases lt_or_gt_of_ne hy_e_ne with hneg | hp
              · exact absurd ⟨hy_s, hneg⟩ (hno_other_in y (hys_sub y List.mem_cons_self))
              · exact hp
            intro e he
            rcases List.mem_cons.mp he with rfl | hm
            · exact ⟨hy_s, hy_e⟩
            · exact ihy (fun z hz ↦ hys_sub z (List.mem_cons_of_mem _ hz))
                (fun k hk ↦ hys_ch (k + 1) (by simp; omega))
                (fun hne' ↦ by
                  have h0 : (getEdge arr y).pEnd =
                      (getEdge arr (ys'[0]'(List.length_pos_of_ne_nil hne'))).pStart :=
                    hys_ch 0 (by simp [List.length_pos_of_ne_nil hne'])
                  rw [← h0]; exact hy_e) e hm
        exact hall_pos tail (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
          (fun k hk ↦ hch (k + 1) (by simp; omega))
          (fun hne' ↦ by
            have h0 : (getEdge arr x).pEnd =
                (getEdge arr (tail[0]'(List.length_pos_of_ne_nil hne'))).pStart :=
              hch 0 (by simp [List.length_pos_of_ne_nil hne'])
            rw [← h0]; exact hpos)
  have hrest_ne : rest ≠ [] := by
    intro hr
    have h0 := hcyc 0 (by rw [hrot_eq, hr]; simp)
    simp only [hrot_eq, hr, List.length_singleton, Nat.mod_self, List.getElem_cons_zero] at h0
    linarith [h0 ▸ hpos_in, hneg_in]
  have hrest_ch : ∀ (k : ℕ) (hk : k + 1 < rest.length),
      (getEdge arr rest[k]).pEnd = (getEdge arr rest[k + 1]).pStart := by
    intro k hk
    have h := hcyc (k + 1) (by rw [hrot_eq]; simp; omega)
    have hmod : (k + 1 + 1) % (e_in :: rest).length = k + 2 := by
      rw [Nat.mod_eq_of_lt]; simp; omega
    simp only [hrot_eq] at h
    simp only [hmod, List.getElem_cons_succ] at h
    exact h
  have hrest_s :
      lineSign ℓ (getEdge arr (rest[0]'(List.length_pos_of_ne_nil hrest_ne))).pStart < 0 := by
    have h0 := hcyc 0 (by rw [hrot_eq]; simp)
    have hmod : (0 + 1) % (e_in :: rest).length = 1 := by
      rw [Nat.mod_eq_of_lt]; simp [List.length_pos_of_ne_nil hrest_ne]
    simp only [hrot_eq] at h0
    simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] at h0
    rw [← h0]; exact hneg_in
  have hrest_e : 0 < lineSign ℓ (getEdge arr (rest[rest.length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil hrest_ne) one_pos))).pEnd := by
    have h0 := hcyc rest.length (by rw [hrot_eq]; simp)
    have hmod : (rest.length + 1) % (e_in :: rest).length = 0 := by simp
    simp only [hrot_eq] at h0
    simp only [hmod, List.getElem_cons_zero] at h0
    have hidx_gen : ∀ (xs : List ℕ) (hne : xs ≠ []),
        (e_in :: xs)[xs.length]'(by simp) =
          xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos) := by
      intro xs; cases xs with
      | nil => intro h; exact absurd rfl h
      | cons _ _ => intro _; simp
    rw [hidx_gen rest hrest_ne] at h0
    rw [h0]; exact hpos_in
  obtain ⟨cA, e_out, cB, hreq, hcA, hout, hcB⟩ :=
    hwalk rest (fun _ h ↦ h) hrest_ch (fun _ ↦ hrest_s) (fun _ ↦ hrest_e) hrest_ne
  have he_in_rot : e_in ∈ rot := by rw [hrot_eq]; exact List.mem_cons_self
  have he_out_rot : e_out ∈ rot := by rw [hrot_eq, hreq]; simp
  have hg_in := hgeom_f e_in he_in_rot
  have hg_out := hgeom_f e_out he_out_rot
  set q_in := segCrossPt (getEdge arr e_in).pStart (getEdge arr e_in).pEnd ℓ
  set q_out := segCrossPt (getEdge arr e_out).pStart (getEdge arr e_out).pEnd ℓ
  have hq_in := segCrossPt_spec (Or.inr ⟨hpos_in, hneg_in⟩)
  have hq_out := segCrossPt_spec (Or.inl hout)
  have hq_in_cell := inClosedCell_of_onOpenSeg hg_in.start_cell hg_in.end_cell hq_in.1
  have hq_out_box := closedBox_of_onOpenSeg hg_out.start_box hg_out.end_box hq_out.1
  have hq_out_cell := inClosedCell_of_onOpenSeg hg_out.start_cell hg_out.end_cell hq_out.1
  have ho := orient2D_nonneg_of_edgeGeom hg_in hq_out_box hq_out_cell
  rw [orient2D_line_crossing hq_in.1 hq_in.2 hq_out.2] at ho
  have hx_le : q_in.1 ≤ q_out.1 := by nlinarith [hpos_in, hneg_in]
  have hne_inout : e_in ≠ e_out := fun h ↦ by subst h; linarith [hpos_in, hout.1]
  have htag_inout := htag_ne_f e_in he_in_rot e_out he_out_rot hne_inout
  have hx_lt : q_in.1 < q_out.1 := by
    refine lt_of_le_of_ne hx_le fun hx_eq ↦ ?_
    have hq_eq : q_in = q_out := by
      have h1 : lineSign ℓ q_in = 0 := hq_in.2
      have h2 : lineSign ℓ q_out = 0 := hq_out.2
      simp only [lineSign_eq_sub,
        affEval_eq_mul_add] at h1 h2; rw [hx_eq] at h1; exact Prod.ext hx_eq (by linarith)
    have hq_out' : onOpenSeg (getEdge arr e_out).pStart (getEdge arr e_out).pEnd q_in := by
      rw [hq_eq]; exact hq_out.1
    exact not_same_open_crossing hMpos hYpos hg_in hg_out htag_inout hq_in.1 hq_out'
  have hzone : CellInZone L ℓ (σ f) := by
    set xm := (q_in.1 + q_out.1) / 2
    refine ⟨xm, fun j ↦ ?_⟩
    have hq_in_y : q_in.2 = affEval ℓ q_in.1 := by
      have := hq_in.2; simp only [lineSign_eq_sub] at this; linarith
    have hq_out_y : q_out.2 = affEval ℓ q_out.1 := by
      have := hq_out.2; simp only [lineSign_eq_sub] at this; linarith
    have hmid_y : affEval ℓ xm = (q_in.2 + q_out.2) / 2 := by
      rw [hq_in_y, hq_out_y]; simp only [affEval_eq_mul_add]; dsimp only [xm]; ring
    have hmid_l : affEval L[j] xm = (affEval L[j] q_in.1 + affEval L[j] q_out.1) / 2 := by
      simp only [affEval_eq_mul_add]; dsimp only [xm]; ring
    have hle_in := hq_in_cell j
    have hle_out := hq_out_cell j
    have hstrict_one :
        (if σ f j then affEval L[j] q_in.1 < q_in.2 else q_in.2 < affEval L[j] q_in.1) ∨
        (if σ f j then affEval L[j] q_out.1 < q_out.2 else q_out.2 < affEval L[j] q_out.1) := by
      have hs1 := hg_in.interior_strict q_in hq_in.1
      have hs2 := hg_out.interior_strict q_out hq_out.1
      cases ht1 : (getEdge arr e_in).tag with
      | wall w₁ => rw [ht1] at hs1; exact Or.inl (hs1.2 j)
      | line i =>
        rw [ht1] at hs1; obtain ⟨hi, _, hst1⟩ := hs1
        by_cases hji : j = ⟨i, hi⟩
        · right
          cases ht2 : (getEdge arr e_out).tag with
          | wall w₂ => rw [ht2] at hs2; exact hs2.2 j
          | line k =>
            rw [ht2] at hs2; obtain ⟨hk, _, hst2⟩ := hs2
            have hjk : j ≠ ⟨k, hk⟩ := fun h ↦ htag_inout (by
              rw [ht1, ht2]; congr 1
              have h1 : j.1 = i := congrArg Fin.val hji
              have h2 : j.1 = k := congrArg Fin.val h
              omega)
            exact hst2 j hjk
        · exact Or.inl (hst1 j hji)
    rw [hmid_y, hmid_l]
    cases hσj : σ f j <;>
      simp only [hσj, Bool.false_eq_true, ↓reduceIte] at hle_in hle_out hstrict_one ⊢ <;>
      rcases hstrict_one with h | h <;> linarith
  have hwall_right : ∀ w : Wall, (getEdge arr e_out).tag = .wall w → w = .right := by
    intro w hw
    have hq_strict := hg_out.interior_strict q_out hq_out.1
    rw [hw] at hq_strict
    have hq_y : q_out.2 = affEval ℓ q_out.1 := by
      have := hq_out.2; simp only [lineSign_eq_sub] at this; linarith
    have hℓ_mem : ℓ ∈ L ++ [ℓ] := by simp
    cases w with
    | right => rfl
    | bot =>
      have h1 := hq_strict.1
      simp only [onOpenWall_bot] at h1
      have hlt := hbox.eval_abs_lt hℓ_mem (abs_le.mpr ⟨le_of_lt h1.2.1, le_of_lt h1.2.2⟩)
      rw [← hq_y, h1.1, abs_neg, abs_of_pos (by linarith [hbox.hY])] at hlt; linarith
    | top =>
      have h1 := hq_strict.1
      simp only [onOpenWall_top] at h1
      have hlt := hbox.eval_abs_lt hℓ_mem (abs_le.mpr ⟨le_of_lt h1.2.1, le_of_lt h1.2.2⟩)
      rw [← hq_y, h1.1, abs_of_pos (by linarith [hbox.hY])] at hlt; linarith
    | left =>
      have hd := (edgeDirOK_of_wall_left hw).mp hg_out.dir
      have h1 := hout.1; have h2 := hout.2
      simp only [lineSign_eq_sub, affEval_eq_mul_add] at h1 h2
      rw [hd.1] at h1; rw [hd.2.1] at h2
      linarith [hd.2.2]
  exact ⟨cA, e_out, cB, by rw [hrot_eq, hreq]; rfl, hcA, hout, hcB, hx_lt, hzone, hwall_right⟩

private def isLineEdge (arr : Arrangement) (e : ℕ) : Bool :=
  match (getEdge arr e).tag with
  | .line _ => true
  | .wall _ => false

/-- **Zone Complexity Bound**: For any arrangement `arr` satisfying `ArrInvWith L box arr σ` and
any new line `ℓ` with `LinesGP (L ++ [ℓ])`, the sum of `arr.faces[f].edges.length` over all faces
`f` in the zone of `ℓ` is at most `10 * L.length + 4`. -/
theorem sum_zone_face_lengths_le {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hgp : LinesGP (L ++ [ℓ])) :
    let zoneFaces := (Finset.range arr.faces.size).filter
      (fun f ↦ decProp (CellInZone L ℓ (σ f)))
    (∑ f ∈ zoneFaces, (arr.faces.getD f ⟨[]⟩).edges.length) ≤ 10 * L.length + 4 := by
  intro zoneFaces
  have ⟨hnonpar, hdist⟩ := hgp.zone_hyps
  have hzt := zone_theorem L ℓ hnonpar hdist
  have hzone_card : zoneFaces.card ≤ L.length + 1 := by
    let xInt : Fin L.length → ℝ := fun i ↦ (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1)
    have hcount_inj : Set.InjOn
        (fun f : ℕ ↦ (Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ f i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))).card)
        (zoneFaces : Set ℕ) := by
      intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_coe, zoneFaces, Finset.mem_filter, Finset.mem_range,
        decProp_eq_true] at hf₁ hf₂
      obtain ⟨x₁, hx₁⟩ := hf₁.2
      obtain ⟨x₂, hx₂⟩ := hf₂.2
      have hbridge : ∀ (σ0 : Fin L.length → Bool) (x : ℝ), InCell L σ0 (x, affEval ℓ x) →
          ∀ i : Fin L.length,
            xInt i < x ↔ (if σ0 i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1) := by
        intro σ0 x hx i
        have hne : L[i].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hnonpar L[i] (List.getElem_mem i.2))
        have hid : (L[i].1 - ℓ.1) * (x - xInt i) = affEval L[i] x - affEval ℓ x := by
          simp only [xInt, affEval_eq_mul_add]; field_simp [hne]; ring
        have hxi := hx i
        cases hσi : σ0 i <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
        · constructor
          · intro hlt
            by_contra hle; push Not at hle
            have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
              (le_of_lt (sub_pos.mpr hlt))
            linarith
          · intro hlt
            by_contra hle; push Not at hle
            have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (sub_pos.mpr hlt))
              (sub_nonpos.mpr hle)
            linarith
        · constructor
          · intro hlt
            by_contra hle; push Not at hle
            have := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt (sub_pos.mpr hlt))
            linarith
          · intro hlt
            by_contra hle; push Not at hle
            have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (sub_neg.mpr hlt))
              (sub_nonpos.mpr hle)
            linarith
      set S₁ := Finset.univ.filter (fun i : Fin L.length ↦ decProp (xInt i < x₁))
      set S₂ := Finset.univ.filter (fun i : Fin L.length ↦ decProp (xInt i < x₂))
      have hS₁ : S₁ = Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ f₁ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)) := by
        ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true]
        exact hbridge (σ f₁) x₁ hx₁ i
      have hS₂ : S₂ = Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ f₂ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)) := by
        ext i; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true]
        exact hbridge (σ f₂) x₂ hx₂ i
      dsimp only at heq
      have hS_eq : S₁ = S₂ := by
        rcases le_total x₁ x₂ with hle | hle
        · exact Finset.eq_of_subset_of_card_le
            (fun i hi ↦ by
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
                decProp_eq_true] at hi ⊢; linarith)
            (by rw [hS₁, hS₂, heq])
        · exact (Finset.eq_of_subset_of_card_le
            (fun i hi ↦ by
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
                decProp_eq_true] at hi ⊢; linarith)
            (by rw [hS₁, hS₂, heq])).symm
      have hσ_eq : σ f₁ = σ f₂ := by
        funext i
        have h1 := hbridge (σ f₁) x₁ hx₁ i
        have h2 := hbridge (σ f₂) x₂ hx₂ i
        have hm : xInt i < x₁ ↔ xInt i < x₂ := by
          have := Finset.ext_iff.mp hS_eq i
          simpa [S₁, S₂, decProp_eq_true] using this
        have hne_s := hnonpar L[i] (List.getElem_mem i.2)
        cases h₁ : σ f₁ i <;> cases h₂ : σ f₂ i <;>
          simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · rfl
        · exfalso; rcases lt_or_gt_of_ne hne_s with h | h
          · exact lt_asymm h (h1.mp (hm.mpr (h2.mpr h)))
          · exact lt_asymm h (h2.mp (hm.mp (h1.mpr h)))
        · exfalso; rcases lt_or_gt_of_ne hne_s with h | h
          · exact lt_asymm h (h2.mp (hm.mp (h1.mpr h)))
          · exact lt_asymm h (h1.mp (hm.mpr (h2.mpr h)))
        · rfl
      exact hinv.face_sign_inj f₁ hf₁.1 f₂ hf₂.1 hσ_eq
    have hmaps : ∀ f ∈ zoneFaces,
        (Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ f i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))).card ∈
        Finset.range (L.length + 1) := by
      intro f _
      rw [Finset.mem_range]
      have hle : (Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ f i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))).card ≤
          (Finset.univ : Finset (Fin L.length)).card := Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
    have hc := Finset.card_le_card_of_injOn _ hmaps hcount_inj
    simpa [Finset.card_range] using hc
  let ZT := Finset.univ.filter (fun p : (Fin L.length → Bool) × Fin L.length ↦
    decProp (CellInZone L ℓ p.1 ∧ LineBoundsCell L p.1 p.2))
  let lineIncid := zoneFaces.biUnion (fun f ↦
    ((arr.faces.getD f ⟨[]⟩).edges.toFinset.filter (fun e ↦ isLineEdge arr e)).image
      (fun e ↦ (f, e)))
  have hface_split : ∀ f ∈ zoneFaces,
      (arr.faces.getD f ⟨[]⟩).edges.length ≤
        ((arr.faces.getD f ⟨[]⟩).edges.toFinset.filter (fun e ↦ isLineEdge arr e)).card + 4 := by
    intro f hf
    have hf_lt : f < arr.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
    have hget : arr.faces.getD f ⟨[]⟩ = arr.faces[f] := by simp [hf_lt]
    rw [hget]
    set es := arr.faces[f].edges
    have hnd := hinv.face_edges_nodup f hf_lt
    have hlen_card : es.length = es.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have hsum := Finset.card_filter_add_card_filter_not (s := es.toFinset)
      (p := fun e ↦ isLineEdge arr e = true)
    have hwall_le : (es.toFinset.filter (fun e ↦ ¬ isLineEdge arr e = true)).card ≤ 4 := by
      let wallOf : ℕ → Wall := fun e ↦
        match (getEdge arr e).tag with | .wall w => w | .line _ => .bot
      have hinj : Set.InjOn wallOf
          (es.toFinset.filter (fun e ↦ ¬ isLineEdge arr e = true) : Set ℕ) := by
        intro e₁ he₁ e₂ he₂ hw
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at he₁ he₂
        have ht₁ : ∃ w₁, (getEdge arr e₁).tag = .wall w₁ := by
          cases h : (getEdge arr e₁).tag with
          | wall w => exact ⟨w, rfl⟩
          | line _ => exfalso; apply he₁.2; simp [isLineEdge, h]
        have ht₂ : ∃ w₂, (getEdge arr e₂).tag = .wall w₂ := by
          cases h : (getEdge arr e₂).tag with
          | wall w => exact ⟨w, rfl⟩
          | line _ => exfalso; apply he₂.2; simp [isLineEdge, h]
        obtain ⟨w₁, hw₁⟩ := ht₁; obtain ⟨w₂, hw₂⟩ := ht₂
        have hweq : w₁ = w₂ := by simpa [wallOf, hw₁, hw₂] using hw
        have hteq : (getEdge arr e₁).tag = (getEdge arr e₂).tag := by rw [hw₁, hw₂, hweq]
        obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem he₁.1
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem he₂.1
        have hnd_tags : (es.map (fun e ↦ (getEdge arr e).tag)).Nodup :=
          hinv.face_tags_nodup f hf_lt
        have htl : (es.map (fun e ↦ (getEdge arr e).tag))[k₁]'(by simp [hk₁]) =
            (es.map (fun e ↦ (getEdge arr e).tag))[k₂]'(by simp [hk₂]) := by
          simp [hteq]
        have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hnd_tags).mp htl
        subst hk_eq; rfl
      have hmaps : ∀ e ∈ es.toFinset.filter (fun e ↦ ¬ isLineEdge arr e = true),
          wallOf e ∈ ({Wall.bot, Wall.right, Wall.top, Wall.left} : Finset Wall) := by
        intro e _; cases wallOf e <;> simp
      have hc := Finset.card_le_card_of_injOn wallOf hmaps hinj
      exact le_trans hc (by decide)
    rw [hlen_card, ← hsum]
    omega
  have hsum_le : (∑ f ∈ zoneFaces, (arr.faces.getD f ⟨[]⟩).edges.length) ≤
      lineIncid.card + 4 * zoneFaces.card := by
    have h1 := Finset.sum_le_sum hface_split
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    have hbi : lineIncid.card = ∑ f ∈ zoneFaces,
        ((arr.faces.getD f ⟨[]⟩).edges.toFinset.filter (fun e ↦ isLineEdge arr e)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun f _ ↦ ?_
        apply Finset.card_image_of_injOn
        intro x _ y _ hxy; exact (Prod.mk.inj hxy).2
      · intro f₁ _ f₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
          exact hne (Prod.mk.inj heq).1.symm
    omega
  have hline_le : lineIncid.card ≤ ZT.card := by
    have hidx_of : ∀ p ∈ lineIncid,
        p.1 < arr.faces.size ∧ CellInZone L ℓ (σ p.1) ∧
        p.2 < arr.edges.size ∧ p.2 ∈ (arr.faces.getD p.1 ⟨[]⟩).edges ∧
        ∃ r : Fin L.length, (getEdge arr p.2).tag = .line r.1 ∧ LineBoundsCell L (σ p.1) r := by
      intro ⟨f, e⟩ hp
      obtain ⟨f', hf', he_img⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he_img
      obtain ⟨hf_eq, he_eq⟩ := Prod.mk.inj heq
      rw [hf_eq] at hf' he'
      rw [he_eq] at he'
      have hf_lt : f < arr.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf').1
      have hfz : CellInZone L ℓ (σ f) := (decProp_eq_true _).mp (Finset.mem_filter.mp hf').2
      have hget : arr.faces.getD f ⟨[]⟩ = arr.faces[f] := by simp [hf_lt]
      rw [hget, Finset.mem_filter, List.mem_toFinset] at he'
      have he_lt : e < arr.edges.size := hinv.face_edges_lt f hf_lt e he'.1
      have he_own : arr.edges[e].face = f := by
        have := hinv.face_edges_owner f hf_lt e he'.1; rwa [getEdge_eq arr he_lt] at this
      have hg : EdgeGeom L box (σ f) arr.edges[e] := by
        have h := hinv.edge_geom e he_lt; rw [he_own] at h; exact h
      cases htag : (getEdge arr e).tag with
      | wall w => simp [isLineEdge, htag] at he'
      | line i =>
        rw [getEdge_eq arr he_lt] at htag
        have hd := (edgeDirOK_of_line htag).mp hg.dir
        obtain ⟨hi, hs, he_l, _⟩ := hd
        refine ⟨hf_lt, hfz, he_lt, by rw [hget]; exact he'.1, ⟨i, hi⟩, rfl, ?_⟩
        set pm : ℝ × ℝ := ((arr.edges[e].pStart.1 + arr.edges[e].pEnd.1) / 2,
                           (arr.edges[e].pStart.2 + arr.edges[e].pEnd.2) / 2)
        have hpm_seg : onOpenSeg arr.edges[e].pStart arr.edges[e].pEnd pm :=
          ⟨1 / 2, by norm_num, by norm_num, by ext <;> dsimp only [pm] <;> ring⟩
        have hpm_strict := hg.interior_strict pm hpm_seg
        rw [htag] at hpm_strict
        obtain ⟨_, _, hst⟩ := hpm_strict
        have hpm_y : affEval L[i] pm.1 = pm.2 := by
          dsimp only [pm]; simp only [affEval_eq_mul_add] at hs he_l ⊢; linarith
        refine ⟨pm.1, fun j hji ↦ ?_⟩
        simpa [hpm_y] using hst j hji
    classical
    by_cases hL0 : L.length = 0
    · have hempty : lineIncid = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        exact absurd (Classical.choose (hidx_of p hp).2.2.2.2).2 (by omega)
      rw [hempty]; simp
    have hLpos : 0 < L.length := Nat.pos_of_ne_zero hL0
    let g : ℕ × ℕ → (Fin L.length → Bool) × Fin L.length := fun p ↦
      if h : p ∈ lineIncid then (σ p.1, Classical.choose (hidx_of p h).2.2.2.2)
      else (fun _ ↦ false, ⟨0, hLpos⟩)
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      dsimp only [g]; simp only [hp, ↓reduceDIte]
      have hsp := Classical.choose_spec (hidx_of p hp).2.2.2.2
      simp only [ZT, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true]
      exact ⟨(hidx_of p hp).2.1, hsp.2⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_coe] at hp hq
      dsimp only [g] at hpq
      simp only [hp, hq, ↓reduceDIte] at hpq
      have hp_i := hidx_of p hp
      have hq_i := hidx_of q hq
      have hf_eq : p.1 = q.1 := hinv.face_sign_inj p.1 hp_i.1 q.1 hq_i.1 (Prod.mk.inj hpq).1
      have hr_eq : Classical.choose hp_i.2.2.2.2 = Classical.choose hq_i.2.2.2.2 :=
        (Prod.mk.inj hpq).2
      have hp_sp := Classical.choose_spec hp_i.2.2.2.2
      have hq_sp := Classical.choose_spec hq_i.2.2.2.2
      have htag_eq : (getEdge arr p.2).tag = (getEdge arr q.2).tag := by
        rw [hp_sp.1, hq_sp.1, hr_eq]
      have hnd_tags := hinv.face_tags_nodup p.1 hp_i.1
      have hget_p : arr.faces.getD p.1 ⟨[]⟩ = arr.faces[p.1]'hp_i.1 := by simp [hp_i.1]
      have hp_mem : p.2 ∈ (arr.faces[p.1]'hp_i.1).edges := by
        have := hp_i.2.2.2.1; rwa [hget_p] at this
      have hq_mem : q.2 ∈ (arr.faces[p.1]'hp_i.1).edges := by
        have := hq_i.2.2.2.1; rw [← hf_eq, hget_p] at this; exact this
      obtain ⟨k₁, hk₁, hk1e⟩ := List.getElem_of_mem hp_mem
      obtain ⟨k₂, hk₂, hk2e⟩ := List.getElem_of_mem hq_mem
      set esP := (arr.faces[p.1]'hp_i.1).edges
      have htag_list :
          (esP.map (fun e ↦ (getEdge arr e).tag))[k₁]'(by simp [hk₁]) =
          (esP.map (fun e ↦ (getEdge arr e).tag))[k₂]'(by simp [hk₂]) := by
        simp [esP, hk1e, hk2e, htag_eq]
      have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hnd_tags).mp htag_list
      have he_eq : p.2 = q.2 := by subst hk_eq; rw [← hk1e, ← hk2e]
      exact Prod.ext hf_eq he_eq
  change ZT.card ≤ 6 * L.length at hzt
  omega

end Papers.arxiv_2401_02897
