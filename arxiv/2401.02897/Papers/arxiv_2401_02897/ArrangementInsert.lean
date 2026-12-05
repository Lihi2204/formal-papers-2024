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

public import Papers.arxiv_2401_02897.ArrangementWalk

import Mathlib.Tactic.Linarith

/-!
# Finalizing Line Insertion and `insertLineM_spec`

This module proves `finalize_walk` (converting `FinishedWalkInv` plus the final right-wall split
into full `ArrInvWith (L ++ [ℓ])` and `SubStepRefines`) and `insertLineM_spec`, showing that
`insertLineM` preserves all arrangement invariants, refines all half-edges accurately, and runs in
`≤ 34 * L.length + 20` ticks via the Zone Theorem bound `sum_zone_face_lengths_le`.

## Main results

- `insertLineM_spec`: complete correctness, refinement, size, and `O(|L| + 1)` time specification
  for `insertLineM`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-- Every zone face of `L` with respect to `ℓ` appears in `visited` once `cov_all` holds on
`(-box.M, box.M)`. -/
private theorem mem_visited_of_cellInZone {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr0 : Arrangement} {σ0 : ℕ → (Fin L.length → Bool)}
    (hinv0 : ArrInvWith L box arr0 σ0) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    {visited : List ℕ}
    (hvis_lt : ∀ g ∈ visited, g < arr0.faces.size)
    (hcov : ∀ x, -box.M < x → x < box.M →
      (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
      ∃ g ∈ visited, InCell L (σ0 g) (x, affEval ℓ x))
    {f : ℕ} (hf : f < arr0.faces.size) (hzone : CellInZone L ℓ (σ0 f)) :
    f ∈ visited := by
  obtain ⟨x0, hx0⟩ := hzone
  have ⟨hnonpar, _⟩ := hgp.zone_hyps
  -- All line intersections with `ℓ` lie strictly inside `(-box.M, box.M)`.
  have hxInt_in : ∀ j : Fin L.length,
      -box.M < (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) ∧ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) < box.M := by
    intro j
    have hj_lt : j.1 < (L ++ [ℓ]).length := by simp [Nat.lt_succ_of_lt j.2]
    have hne_idx : (⟨j.1, hj_lt⟩ : Fin (L ++ [ℓ]).length) ≠ ⟨L.length, by simp⟩ :=
      fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
    have hi := hbox.hinter ⟨j.1, hj_lt⟩ ⟨L.length, by simp⟩ hne_idx
    simp only [Fin.getElem_fin, List.getElem_append_left j.2,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hi
    exact abs_lt.mp hi
  -- Helper: `affEval L[j] x` vs `affEval ℓ x` is determined by `x` relative to `xInt j`.
  have hsign_eq : ∀ (x y : ℝ),
      (∀ j : Fin L.length,
        let xi := (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1)
        (x < xi ↔ y < xi) ∧ (xi < x ↔ xi < y)) →
      InCell L (σ0 f) (x, affEval ℓ x) → InCell L (σ0 f) (y, affEval ℓ y) := by
    intro x y hsame hcx j
    have hne : L[j].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hnonpar L[j] (List.getElem_mem j.2))
    set xi := (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1)
    have hidx : affEval L[j] x - affEval ℓ x = (L[j].1 - ℓ.1) * (x - xi) := by
      simp only [xi, affEval_eq_mul_add]; field_simp [hne]; ring
    have hidy : affEval L[j] y - affEval ℓ y = (L[j].1 - ℓ.1) * (y - xi) := by
      simp only [xi, affEval_eq_mul_add]; field_simp [hne]; ring
    have hcxj := hcx j
    have ⟨hlt_iff, hgt_iff⟩ := hsame j
    change x < xi ↔ y < xi at hlt_iff
    change xi < x ↔ xi < y at hgt_iff
    cases hσ : σ0 f j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcxj ⊢
    · rcases lt_or_gt_of_ne hne with hsn | hsp
      · have hlt_x : x < xi := by nlinarith [hidx]
        have hlt_y : y < xi := hlt_iff.mp hlt_x
        nlinarith [hidy]
      · have hgt_x : xi < x := by nlinarith [hidx]
        have hgt_y : xi < y := hgt_iff.mp hgt_x
        nlinarith [hidy]
    · rcases lt_or_gt_of_ne hne with hsn | hsp
      · have hgt_x : xi < x := by nlinarith [hidx]
        have hgt_y : xi < y := hgt_iff.mp hgt_x
        nlinarith [hidy]
      · have hlt_x : x < xi := by nlinarith [hidx]
        have hlt_y : y < xi := hlt_iff.mp hlt_x
        nlinarith [hidy]
  -- Pick a witness `xw ∈ (-box.M, box.M)` with `InCell L (σ0 f) (xw, affEval ℓ xw)`!
  have hex_in : ∃ xw : ℝ, -box.M < xw ∧ xw < box.M ∧ InCell L (σ0 f) (xw, affEval ℓ xw) := by
    by_cases h1 : -box.M < x0 ∧ x0 < box.M
    · exact ⟨x0, h1.1, h1.2, hx0⟩
    · have hMpos : 0 < box.M := by linarith [hbox.hM]
      by_cases hlo : x0 ≤ -box.M
      · -- Choose `xw` between `-box.M` and `min_{j} xInt j` (or `0` if `L = []`).
        let xs : Finset ℝ := (Finset.univ : Finset (Fin L.length)).image
          (fun j ↦ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1))
        let hiB : ℝ := if h : xs.Nonempty then xs.min' h else box.M
        have hhi_gt : -box.M < hiB := by
          dsimp only [hiB]; split_ifs with hne
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem xs hne)
            rw [← hj]; exact (hxInt_in j).1
          · linarith
        have hhi_le : hiB ≤ box.M := by
          dsimp only [hiB]; split_ifs with hne
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem xs hne)
            rw [← hj]; exact le_of_lt (hxInt_in j).2
          · exact le_refl _
        refine ⟨(-box.M + hiB) / 2, by linarith, by linarith, hsign_eq x0 _ (fun j ↦ ?_) hx0⟩
        have hne : xs.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        have hle_j : hiB ≤ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) := by
          dsimp only [hiB]; simp only [hne, ↓reduceDIte]
          exact Finset.min'_le xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have h1j := (hxInt_in j).1
        constructor <;> constructor <;> intro h <;> linarith
      · have hhi0 : box.M ≤ x0 := by push Not at h1 hlo; exact h1 hlo
        let xs : Finset ℝ := (Finset.univ : Finset (Fin L.length)).image
          (fun j ↦ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1))
        let loB : ℝ := if h : xs.Nonempty then xs.max' h else -box.M
        have hlo_lt : loB < box.M := by
          dsimp only [loB]; split_ifs with hne
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem xs hne)
            rw [← hj]; exact (hxInt_in j).2
          · linarith
        have hlo_ge : -box.M ≤ loB := by
          dsimp only [loB]; split_ifs with hne
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem xs hne)
            rw [← hj]; exact le_of_lt (hxInt_in j).1
          · exact le_refl _
        refine ⟨(loB + box.M) / 2, by linarith, by linarith, hsign_eq x0 _ (fun j ↦ ?_) hx0⟩
        have hne : xs.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        have hge_j : (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1) ≤ loB := by
          dsimp only [loB]; simp only [hne, ↓reduceDIte]
          exact Finset.le_max' xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have h2j := (hxInt_in j).2
        constructor <;> constructor <;> intro h <;> linarith
  obtain ⟨xw, hlo, hhi, hxw⟩ := hex_in
  have havoid : ∀ j : Fin L.length, affEval L[j] xw ≠ affEval ℓ xw := fun j heq ↦ by
    have h := hxw j
    cases hσ : σ0 f j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h <;> linarith
  obtain ⟨g, hg_vis, hg_cell⟩ := hcov xw hlo hhi havoid
  have hσ_eq : σ0 f = σ0 g := by
    funext j
    have h1 := hxw j; have h2 := hg_cell j
    cases hσ1 : σ0 f j <;> cases hσ2 : σ0 g j <;>
      simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · linarith
    · linarith
  have hfg : f = g := hinv0.face_sign_inj f hf g (hvis_lt g hg_vis) hσ_eq
  rwa [hfg]

/-- Finalizes a finished zone walk by splitting `rightWall` at `(eOutF, eOutHiF)` and building a
complete `ArrInvWith (L ++ [ℓ])` and `SubStepRefines ℓ L.length`. -/
private theorem finalize_walk {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr0 arr : Arrangement} {σ0 : ℕ → (Fin L.length → Bool)}
    (hinv0 : ArrInvWith L box arr0 σ0) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    {visited : List ℕ} {eOutF eOutHiF : ℕ}
    (hfin : FinishedWalkInv L ℓ box arr0 σ0 arr visited eOutF eOutHiF) :
    let rwRes := splitWallListM eOutF eOutHiF arr.rightWall
    let arrF := { arr with rightWall := rwRes.ret }
    rwRes.time ≤ L.length + 1 ∧
    (∃ σ' : ℕ → (Fin (L ++ [ℓ]).length → Bool), ArrInvWith (L ++ [ℓ]) box arrF σ') ∧
    SubStepRefines ℓ L.length arr0 arrF ∧
    (∀ e < arrF.edges.size, ∀ k, (getEdge arrF e).nextSub = some k → k < arrF.edges.size) := by
  have hc := hfin.core
  have hrw_mem : eOutF ∈ arr.rightWall := by rw [hc.rightWall_eq]; exact hfin.eOutF_mem
  have hrw_sp := splitWallListM_spec eOutF eOutHiF arr.rightWall hrw_mem
  have hrw_time : (splitWallListM eOutF eOutHiF arr.rightWall).time ≤ L.length + 1 :=
    calc (splitWallListM eOutF eOutHiF arr.rightWall).time
        ≤ arr.rightWall.length := hrw_sp.1
      _ = L.length + 1 := by rw [hc.rightWall_eq, hinv0.rightWall_len]
  set arrF : Arrangement :=
    { arr with rightWall := (splitWallListM eOutF eOutHiF arr.rightWall).ret }
  have hF_faces : arrF.faces.size = arr.faces.size := rfl
  -- Every unvisited face `f < arr0.faces.size` has `¬ CellInZone L ℓ (σ0 f)` and a unique side.
  have hunvis_not_zone : ∀ f, f < arr0.faces.size → f ∉ visited → ¬ CellInZone L ℓ (σ0 f) := by
    intro f hf hnv hz
    exact hnv (mem_visited_of_cellInZone hinv0 hgp hbox (fun g hg ↦ (hc.visited_ok g hg).1)
      hfin.cov_all hf hz)
  classical
  let unvisSide : ℕ → Bool := fun f ↦
    if h : f < arr0.faces.size ∧ f ∉ visited then
      Classical.choose (unvisited_face_side hinv0 hgp hbox h.1 (hunvis_not_zone f h.1 h.2))
    else false
  have hunvis_spec : ∀ (f : ℕ) (hf : f < arr0.faces.size) (hnv : f ∉ visited),
      (∀ e ∈ (arr0.faces[f]'hf).edges,
        if unvisSide f then 0 < lineSign ℓ (getEdge arr0 e).pStart ∧
          0 < lineSign ℓ (getEdge arr0 e).pEnd
        else lineSign ℓ (getEdge arr0 e).pStart < 0 ∧ lineSign ℓ (getEdge arr0 e).pEnd < 0) ∧
      (∀ p : ℝ × ℝ, InCell L (σ0 f) p →
        if unvisSide f then 0 < lineSign ℓ p else lineSign ℓ p < 0) := by
    intro f hf hnv
    have heq : unvisSide f = Classical.choose
        (unvisited_face_side hinv0 hgp hbox hf (hunvis_not_zone f hf hnv)) := by
      dsimp only [unvisSide]; split_ifs with h
      · rfl
      · exact absurd ⟨hf, hnv⟩ h
    simpa only [heq] using
      Classical.choose_spec (unvisited_face_side hinv0 hgp hbox hf (hunvis_not_zone f hf hnv))
  -- Define the final extended sign assignment `σ' : ℕ → Fin (L ++ [ℓ]).length → Bool`!
  let σ' : ℕ → (Fin (L ++ [ℓ]).length → Bool) := fun f ↦
    if hlt : f < arr0.faces.size then
      if f ∈ visited then extendSign (σ0 f) false else extendSign (σ0 f) (unvisSide f)
    else if hlt' : f - arr0.faces.size < visited.length then
      extendSign (σ0 (visited[f - arr0.faces.size]'hlt')) true
    else fun _ ↦ false
  have hσ'_vis : ∀ f ∈ visited, σ' f = extendSign (σ0 f) false := fun f hf ↦ by
    have hlt := (hc.visited_ok f hf).1
    dsimp only [σ']; simp only [hlt, ↓reduceDIte, hf, ↓reduceIte]
  have hσ'_unvis : ∀ f < arr0.faces.size, f ∉ visited → σ' f = extendSign (σ0 f) (unvisSide f) :=
    fun f hf hnv ↦ by dsimp only [σ']; simp only [hf, ↓reduceDIte, hnv, ↓reduceIte]
  have hσ'_new : ∀ f (hge : arr0.faces.size ≤ f) (hlt : f < arr.faces.size),
      σ' f = extendSign
        (σ0 (visited[f - arr0.faces.size]'(by have := hc.faces_size; omega))) true := by
    intro f hge hlt
    have hnot : ¬ f < arr0.faces.size := by omega
    have hk : f - arr0.faces.size < visited.length := by have := hc.faces_size; omega
    dsimp only [σ']; simp only [hnot, hk, ↓reduceDIte]
  -- Helper: `EdgeGeom` for EVERY edge `e < arrF.edges.size` under `σ'`!
  have hedge_geom' : ∀ e (he : e < arrF.edges.size),
      EdgeGeom (L ++ [ℓ]) box (σ' arrF.edges[e].face) arrF.edges[e] := by
    intro e he
    have he' : e < arr.edges.size := he
    rw [← getEdge_eq arrF he]
    change EdgeGeom (L ++ [ℓ]) box (σ' (getEdge arr e).face) (getEdge arr e)
    set g := (getEdge arr e).face
    have hg_lt : g < arr.faces.size := hc.edge_face_lt e he'
    by_cases hlt0 : g < arr0.faces.size
    · by_cases hvis : g ∈ visited
      · rw [hσ'_vis g hvis]; exact (hc.edge_geom_split e he').1 hvis
      · rw [hσ'_unvis g hlt0 hvis]
        have hu := hc.unvisited_same g hlt0 hvis
        have he_mem_g : e ∈ (arr0.faces[g]'hlt0).edges := by
          have h := hc.edge_in_owner e he'
          rw [hu.1] at h; simpa [hlt0] using h
        have he_eq : getEdge arr e = getEdge arr0 e := hu.2 e (by simp [hlt0, he_mem_g])
        have he_lt0 : e < arr0.edges.size := hinv0.face_edges_lt g hlt0 e he_mem_g
        have hown0 : arr0.edges[e].face = g := by
          have := hinv0.face_edges_owner g hlt0 e he_mem_g; rwa [getEdge_eq arr0 he_lt0] at this
        have hg0 : EdgeGeom L box (σ0 g) (getEdge arr0 e) := by
          rw [getEdge_eq arr0 he_lt0]
          have hg := hinv0.edge_geom e he_lt0; rw [hown0] at hg; exact hg
        rw [he_eq]
        exact edgeGeom_extend_side hg0 (unvisSide g) ((hunvis_spec g hlt0 hvis).1 e he_mem_g)
    · have hge : arr0.faces.size ≤ g := by omega
      rw [hσ'_new g hge hg_lt]; exact (hc.edge_geom_split e he').2 hge
  -- Right-wall split `WallChainOK` via `wallChainOK_split`!
  have hrw_res := wallChainOK_split (arr := arr0) (arr' := arrF) hinv0.rightWall_ok
    hfin.eOutF_mem hfin.eOutHiF_not_rw hfin.eOutF_lt hfin.eOutHiF_lt
    hfin.eOutF_tag hfin.eOutHiF_tag hfin.eOutF_start hfin.eOutF_end
    hfin.eOutHiF_start hfin.eOutHiF_end hfin.rw_other
  have hrw_eq_ret : arrF.rightWall = (splitWallListM eOutF eOutHiF arr0.rightWall).ret := by
    dsimp only [arrF]; rw [hc.rightWall_eq]
  -- Face sign injectivity:
  have hsign_inj : ∀ f₁ (hf₁ : f₁ < arrF.faces.size) f₂ (hf₂ : f₂ < arrF.faces.size),
      σ' f₁ = σ' f₂ → f₁ = f₂ := by
    have hL_eq : ∀ g₁ g₂ b₁ b₂, extendSign (ℓ := ℓ) (σ0 g₁) b₁ = extendSign (ℓ := ℓ) (σ0 g₂) b₂ →
        σ0 g₁ = σ0 g₂ ∧ b₁ = b₂ := by
      intro g₁ g₂ b₁ b₂ heq
      constructor
      · funext j
        have hj_lt : j.1 < (L ++ [ℓ]).length := by simp [Nat.lt_succ_of_lt j.2]
        have h := congrFun heq ⟨j.1, hj_lt⟩
        rw [extendSign_lt (σ0 g₁) b₁ ⟨j.1, hj_lt⟩ j.2,
          extendSign_lt (σ0 g₂) b₂ ⟨j.1, hj_lt⟩ j.2] at h
        exact h
      · have h := congrFun heq ⟨L.length, by simp⟩
        rw [extendSign_last, extendSign_last] at h; exact h
    have hface_base : ∀ f (hf : f < arr.faces.size),
        ∃ g b, g < arr0.faces.size ∧ σ' f = extendSign (σ0 g) b ∧
          ((f < arr0.faces.size ∧ g = f ∧ (f ∈ visited → b = false)) ∨
           (arr0.faces.size ≤ f ∧ g ∈ visited ∧
            ∃ hk : f - arr0.faces.size < visited.length,
              visited[f - arr0.faces.size]'hk = g ∧ b = true)) := by
      intro f hf
      by_cases hlt0 : f < arr0.faces.size
      · by_cases hvis : f ∈ visited
        · exact ⟨f, false, hlt0, hσ'_vis f hvis, Or.inl ⟨hlt0, rfl, fun _ ↦ rfl⟩⟩
        · exact ⟨f, unvisSide f, hlt0, hσ'_unvis f hlt0 hvis,
            Or.inl ⟨hlt0, rfl, fun h ↦ absurd h hvis⟩⟩
      · have hge : arr0.faces.size ≤ f := by omega
        have hk : f - arr0.faces.size < visited.length := by have := hc.faces_size; omega
        exact ⟨visited[f - arr0.faces.size]'hk, true, (hc.visited_ok _ (List.getElem_mem hk)).1,
          hσ'_new f hge hf, Or.inr ⟨hge, List.getElem_mem hk, hk, rfl, rfl⟩⟩
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨g₁, b₁, hg₁, hσ₁, hc₁⟩ := hface_base f₁ hf₁
    obtain ⟨g₂, b₂, hg₂, hσ₂, hc₂⟩ := hface_base f₂ hf₂
    rw [hσ₁, hσ₂] at heq
    obtain ⟨hσg, hb⟩ := hL_eq g₁ g₂ b₁ b₂ heq
    have hg_eq : g₁ = g₂ := hinv0.face_sign_inj g₁ hg₁ g₂ hg₂ hσg
    subst hg_eq
    rcases hc₁ with ⟨_, rfl, h1⟩ | ⟨hge1, hv1, hk1, hidx1, rfl⟩ <;>
    rcases hc₂ with ⟨_, rfl, h2⟩ | ⟨hge2, hv2, hk2, hidx2, rfl⟩
    · rfl
    · have := h1 hv2; rw [this] at hb; cases hb
    · have := h2 hv1; rw [this] at hb; cases hb
    · have hget_eq : visited[f₁ - arr0.faces.size]'hk1 = visited[f₂ - arr0.faces.size]'hk2 := by
        rw [hidx1, hidx2]
      have hk_eq := (List.Nodup.getElem_inj_iff hc.visited_nodup).mp hget_eq
      omega
  -- Face sign coverage (`face_sign_cov`):
  have hsign_cov : ∀ τ' : Fin (L ++ [ℓ]).length → Bool,
      (∃ p, openBox box p ∧ InCell (L ++ [ℓ]) τ' p) →
      ∃ f, ∃ _ : f < arrF.faces.size, σ' f = τ' := by
    intro τ' ⟨p, hpBox, hpCell⟩
    let τ : Fin L.length → Bool := fun j ↦ τ' ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩
    let b : Bool := τ' ⟨L.length, by simp⟩
    have hτ'_eq : τ' = extendSign (ℓ := ℓ) τ b := by
      funext j
      by_cases hj : j.1 < L.length
      · rw [extendSign_lt τ b j hj]
      · have hj_eq : j = ⟨L.length, by simp⟩ :=
          Fin.ext (by
            have h : j.1 < L.length + 1 := by simpa [List.length_append] using j.2
            dsimp only; omega)
        rw [hj_eq, extendSign_last]
    have hpCell_L : InCell L τ p := fun j ↦ by
      have hj_lt : j.1 < (L ++ [ℓ]).length := by simp [Nat.lt_succ_of_lt j.2]
      have h := hpCell ⟨j.1, hj_lt⟩
      have hlj : (L ++ [ℓ])[(⟨j.1, hj_lt⟩ : Fin (L ++ [ℓ]).length)] = L[j] := by
        simp only [Fin.getElem_fin]; exact List.getElem_append_left j.2
      rw [hlj] at h; exact h
    obtain ⟨f, hf, hσf⟩ := hinv0.face_sign_cov τ ⟨p, hpBox, hpCell_L⟩
    by_cases hvis : f ∈ visited
    · cases hb : b
      · refine ⟨f, by have := hc.faces_size; omega, ?_⟩
        rw [hσ'_vis f hvis, hσf, hτ'_eq, hb]
      · obtain ⟨k, hk, hkf⟩ := List.getElem_of_mem hvis
        refine ⟨arr0.faces.size + k, by have := hc.faces_size; omega, ?_⟩
        rw [hσ'_new (arr0.faces.size + k) (by omega) (by have := hc.faces_size; omega)]
        have hsub : arr0.faces.size + k - arr0.faces.size = k := by omega
        simp only [hsub, hkf, hσf, hτ'_eq, hb]
    · refine ⟨f, by have := hc.faces_size; omega, ?_⟩
      rw [hσ'_unvis f hf hvis, hσf, hτ'_eq]
      have hp_b : if b then 0 < lineSign ℓ p else lineSign ℓ p < 0 := by
        have h := hpCell ⟨L.length, by simp⟩
        have hlast : (L ++ [ℓ])[(⟨L.length, by simp⟩ : Fin (L ++ [ℓ]).length)] = ℓ := by
          simp only [Fin.getElem_fin]; simp
        rw [hlast] at h; simp only [lineSign_eq_sub]
        change if b then affEval ℓ p.1 < p.2 else p.2 < affEval ℓ p.1 at h
        cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith
      have hp_s := (hunvis_spec f hf hvis).2 p (by rw [hσf]; exact hpCell_L)
      have hb_eq : unvisSide f = b := by
        cases hs : unvisSide f <;> cases hb : b <;>
          simp only [hs, hb, Bool.false_eq_true, ↓reduceIte] at hp_s hp_b ⊢ <;> linarith
      rw [hb_eq]
  -- Full `SubStepRefines ℓ L.length arr0 arrF`!
  have hrefF : SubStepRefines ℓ L.length arr0 arrF := by
    refine ⟨hc.refines.edges_mono, fun e he ↦ ?_, hc.refines.split_inj, hc.refines.splitBy_bound⟩
    by_cases hv : (getEdge arr0 e).face ∈ visited
    · exact hc.refines.visited_ref e he hv
    · left
      have hf : (getEdge arr0 e).face < arr0.faces.size := by
        rw [getEdge_eq arr0 he]; exact hinv0.edge_face_lt e he
      have hu := hc.unvisited_same (getEdge arr0 e).face hf hv
      have hm : e ∈ (arr0.faces[(getEdge arr0 e).face]'hf).edges := by
        have h := hinv0.edge_in_owner e he
        have hfe : arr0.edges[e].face = (getEdge arr0 e).face := (getEdge_eq arr0 he).symm ▸ rfl
        simpa [hfe] using h
      have he_eq : getEdge arrF e = getEdge arr0 e := hu.2 e (by simp [hf, hm])
      have hside := (hunvis_spec (getEdge arr0 e).face hf hv).1 e hm
      rw [he_eq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      cases hs : unvisSide (getEdge arr0 e).face <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hside
      · exact Or.inr hside
      · exact Or.inl hside
  refine ⟨hrw_time, ⟨σ', ?_⟩, hrefF, hc.refines.nextSub_lt⟩
  exact
    { faces_pos := by
        change 0 < arr.faces.size; have := hc.faces_size; have := hinv0.faces_pos; omega
      face_edges_ne := fun f hf ↦ by
        have h := hc.face_edges_ne f hf; simpa [arrF, Array.getD, hf] using h
      face_edges_nodup := fun f hf ↦ by
        have h := hc.face_edges_nodup f hf; simpa [arrF, Array.getD, hf] using h
      face_edges_lt := fun f hf e he ↦ by
        have h := hc.face_edges_lt f hf e
        simpa [arrF, Array.getD, hf] using h (by simpa [arrF, Array.getD, hf] using he)
      face_edges_owner := fun f hf e he ↦ by
        have h := hc.face_edges_owner f hf e; exact h (by simpa [arrF, Array.getD, hf] using he)
      edge_face_lt := fun e he ↦ by
        have h := hc.edge_face_lt e he; rwa [getEdge_eq arr he] at h
      edge_in_owner := fun e he ↦ by
        have h := hc.edge_in_owner e he
        have hlt : arr.edges[e].face < arr.faces.size := by
          have := hc.edge_face_lt e he; rwa [getEdge_eq arr he] at this
        simpa [arrF, getEdge_eq arr he, Array.getD, hlt] using h
      face_tags_nodup := fun f hf ↦ by
        have h := hc.face_tags_nodup f hf
        simp only [Array.getD, hf, ↓reduceDIte] at h
        exact h
      face_cyc := fun f hf ↦ by
        have h := hc.face_cyc f hf
        simp only [Array.getD, hf, ↓reduceDIte] at h
        exact h
      face_sign_inj := hsign_inj
      face_sign_cov := hsign_cov
      edge_geom := hedge_geom'
      edge_twin := fun e he ↦ by
        have htw := hfin.twin_comb e he
        rw [getEdge_eq arr he] at htw
        cases htag : arrF.edges[e].tag with
        | wall w => rw [twinOK_of_wall htag]; rw [htag] at htw; exact htw
        | line i =>
          rw [twinOK_of_line htag]; rw [htag] at htw
          obtain ⟨e', he'_lt, hte', he't, he'tag, he's, he'e⟩ := htw
          rw [getEdge_eq arr he'_lt] at he't he'tag he's he'e
          refine ⟨e', he'_lt, hte', he't, he'tag, he's, he'e, ?_⟩
          exact twin_sign_of_edgeGeom (hedge_geom' e he) (hedge_geom' e' he'_lt)
            htag he'tag he's he'e
      leftWall_ok :=
        { ne_nil := hfin.leftWall_ok.ne_nil
          nodup := hfin.leftWall_ok.nodup
          mem_ok := hfin.leftWall_ok.mem_ok
          first_start := hfin.leftWall_ok.first_start
          last_end := hfin.leftWall_ok.last_end
          chain := hfin.leftWall_ok.chain }
      leftWall_len := by simp [hfin.leftWall_len]
      leftWall_cov := fun e he htag ↦
        hfin.leftWall_cov e he (by rw [getEdge_eq arr he]; exact htag)
      rightWall_ok := by rw [hrw_eq_ret]; exact hrw_res.1
      rightWall_len := by rw [hrw_eq_ret, hrw_res.2.1, hinv0.rightWall_len]; simp
      rightWall_cov := fun e he htag ↦ by
        rw [hrw_eq_ret, hrw_res.2.2 e]
        exact hfin.rightWall_cov e he (by rw [getEdge_eq arr he]; exact htag)
      topWall_ok := ⟨hc.topWall_ok.1, by
        rw [← getEdge_eq arrF hc.topWall_ok.1]; exact hc.topWall_ok.2.1,
        by rw [← getEdge_eq arrF hc.topWall_ok.1]; exact hc.topWall_ok.2.2.1,
        by rw [← getEdge_eq arrF hc.topWall_ok.1]; exact hc.topWall_ok.2.2.2⟩
      botWall_ok := ⟨hc.botWall_ok.1, by
        rw [← getEdge_eq arrF hc.botWall_ok.1]; exact hc.botWall_ok.2.1,
        by rw [← getEdge_eq arrF hc.botWall_ok.1]; exact hc.botWall_ok.2.2.1,
        by rw [← getEdge_eq arrF hc.botWall_ok.1]; exact hc.botWall_ok.2.2.2⟩ }

/-- Complete specification of `insertLineM`: preserves `ArrInvWith`, proves `SubStepRefines`,
preserves `nextSub_lt`, grows face/edge counts by at most `L.length + 1` / `4 * (L.length + 1)`,
and runs in at most `34 * L.length + 20` unit-cost ticks via `sum_zone_face_lengths_le`. -/
theorem insertLineM_spec {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr0 : Arrangement} {σ0 : ℕ → (Fin L.length → Bool)}
    (hinv0 : ArrInvWith L box arr0 σ0) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    (hns0 : ∀ e < arr0.edges.size, ∀ k, (getEdge arr0 e).nextSub = some k → k < arr0.edges.size) :
    let res := insertLineM arr0 box ℓ L.length
    (∃ σ' : ℕ → (Fin (L ++ [ℓ]).length → Bool), ArrInvWith (L ++ [ℓ]) box res.ret σ') ∧
    SubStepRefines ℓ L.length arr0 res.ret ∧
    (∀ e < res.ret.edges.size, ∀ k, (getEdge res.ret e).nextSub = some k → k < res.ret.edges.size) ∧
    res.ret.faces.size ≤ arr0.faces.size + L.length + 1 ∧
    res.ret.edges.size ≤ arr0.edges.size + 4 * (L.length + 1) ∧
    res.time ≤ 34 * L.length + 20 := by
  have hMpos : 0 < box.M := by linarith [hbox.hM]
  set yIn := affEval ℓ (-box.M)
  have hy_abs : |yIn| < box.Y :=
    hbox.eval_abs_lt (by simp : ℓ ∈ L ++ [ℓ]) (by rw [abs_neg, abs_of_pos hMpos])
  have hy_bounds := abs_lt.mp hy_abs
  have hno_vert := no_vertex_on_new_line hinv0 hgp hbox
  have hno_v_lw : ∀ e ∈ arr0.leftWall,
      (getEdge arr0 e).pStart.2 ≠ yIn ∧ (getEdge arr0 e).pEnd.2 ≠ yIn := by
    intro e he
    have helt := (hinv0.leftWall_ok.mem_ok e he).1
    have htag := (hinv0.leftWall_ok.mem_ok e he).2
    have hde := (edgeDirOK_of_wall_left htag).mp (hinv0.edge_geom e helt).dir
    have hnv := hno_vert e helt
    rw [getEdge_eq arr0 helt]
    constructor <;> intro heq
    · apply hnv.1; simp only [lineSign_eq_sub]; rw [hde.1]; dsimp only [yIn] at heq; linarith
    · apply hnv.2; simp only [lineSign_eq_sub]; rw [hde.2.1]; dsimp only [yIn] at heq; linarith
  obtain ⟨e0, he0_ret, he0_mem, he0_end, he0_start⟩ :=
    exists_leftEntry_of_wallChain hinv0.leftWall_ok hy_bounds.1 hy_bounds.2 hno_v_lw
  have hfind_t : (findLeftEntryM arr0 yIn arr0.leftWall).time ≤ L.length + 1 := by
    have h := (findLeftEntryM_spec arr0 yIn arr0.leftWall).1
    rw [hinv0.leftWall_len] at h; exact h
  have he0_lt : e0 < arr0.edges.size := (hinv0.leftWall_ok.mem_ok e0 he0_mem).1
  have he0_tag : (getEdge arr0 e0).tag = .wall .left := by
    rw [getEdge_eq arr0 he0_lt]; exact (hinv0.leftWall_ok.mem_ok e0 he0_mem).2
  have hde0 := (edgeDirOK_of_wall_left (hinv0.leftWall_ok.mem_ok e0 he0_mem).2).mp
    (hinv0.edge_geom e0 he0_lt).dir
  rw [← getEdge_eq arr0 he0_lt] at hde0
  have he0_cross : 0 < lineSign ℓ (getEdge arr0 e0).pStart ∧
      lineSign ℓ (getEdge arr0 e0).pEnd < 0 := by
    simp only [lineSign_eq_sub]; rw [hde0.1, hde0.2.1]
    dsimp only [yIn] at he0_start he0_end
    exact ⟨by linarith, by linarith⟩
  have he0_q : (segCrossPt (getEdge arr0 e0).pStart (getEdge arr0 e0).pEnd ℓ).1 = -box.M := by
    obtain ⟨s, _, _, hqs⟩ := (segCrossPt_spec (Or.inr he0_cross)).1
    have h1 := congrArg Prod.fst hqs; dsimp only at h1; rw [hde0.1, hde0.2.1] at h1; linarith
  -- Construct the trivial `BaseWalkInv` at `visited = []`, `xCur = -box.M`, `dangling = [e0]`!
  have hbase0 : BaseWalkInv L ℓ box arr0 σ0 arr0 [] (-box.M) [e0] :=
    { core :=
        { visited_nodup := List.nodup_nil
          visited_ok := fun _ h ↦ by simp at h
          faces_size := by simp
          edges_size := by simp
          unvisited_same := fun _ _ _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩
          face_edges_ne := fun f hf ↦ by simpa [Array.getD, hf] using hinv0.face_edges_ne f hf
          face_edges_nodup := fun f hf ↦ by simpa [Array.getD, hf] using hinv0.face_edges_nodup f hf
          face_edges_lt := fun f hf e he ↦ by
            exact hinv0.face_edges_lt f hf e (by simpa [Array.getD, hf] using he)
          face_edges_owner := fun f hf e he ↦ by
            exact hinv0.face_edges_owner f hf e (by simpa [Array.getD, hf] using he)
          edge_face_lt := fun e he ↦ by rw [getEdge_eq arr0 he]; exact hinv0.edge_face_lt e he
          edge_in_owner := fun e he ↦ by
            have hlt := hinv0.edge_face_lt e he
            simpa [getEdge_eq arr0 he, Array.getD, hlt] using hinv0.edge_in_owner e he
          face_tags_nodup := fun f hf ↦ by simpa [Array.getD, hf] using hinv0.face_tags_nodup f hf
          face_cyc := fun f hf ↦ by simpa [Array.getD, hf] using hinv0.face_cyc f hf
          edge_geom_split := fun e he ↦
            ⟨fun h ↦ by simp at h, fun hge ↦ by
              have hlt := hinv0.edge_face_lt e he; rw [getEdge_eq arr0 he] at hge; omega⟩
          topWall_eq := rfl
          botWall_eq := rfl
          topWall_ok := ⟨hinv0.topWall_ok.1,
            by rw [getEdge_eq arr0 hinv0.topWall_ok.1]; exact hinv0.topWall_ok.2.1,
            by rw [getEdge_eq arr0 hinv0.topWall_ok.1]; exact hinv0.topWall_ok.2.2.1,
            by rw [getEdge_eq arr0 hinv0.topWall_ok.1]; exact hinv0.topWall_ok.2.2.2⟩
          botWall_ok := ⟨hinv0.botWall_ok.1,
            by rw [getEdge_eq arr0 hinv0.botWall_ok.1]; exact hinv0.botWall_ok.2.1,
            by rw [getEdge_eq arr0 hinv0.botWall_ok.1]; exact hinv0.botWall_ok.2.2.1,
            by rw [getEdge_eq arr0 hinv0.botWall_ok.1]; exact hinv0.botWall_ok.2.2.2⟩
          rightWall_eq := rfl
          refines :=
            ⟨le_refl _, hns0, fun _ _ h ↦ by simp at h,
             fun e₁ he₁ _ _ e2 he2_ge hns₁ _ ↦ absurd (hns0 e₁ he₁ e2 hns₁) (by omega),
             fun e he k hk ↦ Or.inr ⟨e, he, hk⟩⟩ }
      twin_comb := fun e he hne ↦ by
        have htw := hinv0.edge_twin e he
        rw [getEdge_eq arr0 he]
        cases htag : arr0.edges[e].tag with
        | wall w => rw [twinOK_of_wall htag] at htw; exact htw
        | line i =>
          rw [twinOK_of_line htag] at htw
          obtain ⟨e', he'_lt, hte', he't, he'tag, he's, he'e, _⟩ := htw
          have he'_ne : e' ∉ [e0] := by
            simp only [List.mem_singleton]
            intro h; subst h; rw [← getEdge_eq arr0 he0_lt, he0_tag] at he'tag; cases he'tag
          refine ⟨e', he'_lt, he'_ne, hte', ?_, ?_, ?_, ?_⟩
          · rw [getEdge_eq arr0 he'_lt]; exact he't
          · rw [getEdge_eq arr0 he'_lt]; exact he'tag
          · rw [getEdge_eq arr0 he'_lt]; exact he's
          · rw [getEdge_eq arr0 he'_lt]; exact he'e
      rightWall_ok := hinv0.rightWall_ok
      rightWall_cov := fun e he htag ↦
        hinv0.rightWall_cov e he (by rw [← getEdge_eq arr0 he]; exact htag)
      visited_x_lt := fun _ h ↦ by simp at h
      cov_left := fun _ h1 h2 _ ↦ by linarith }
  have htr0 := splitOneFace_transition (prevLoTwin := none) (prevHiTwin := none)
    hinv0 hgp hbox hbase0 he0_lt (by simp) he0_cross he0_q
    (by simp) (fun e he ↦ Or.inl (List.mem_singleton.mp he))
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ ↦ ⟨rfl, he0_tag, rfl⟩) (by simp)
  obtain ⟨htime0, _, heInLo0, heOutHi0, hlw_eq0, hbr0_none, hbr0_some⟩ := htr0
  set r0 := (splitOneFaceM arr0 ℓ L.length e0 none none).ret
  set f0 := (getEdge arr0 e0).face
  have hlw_sp0 := splitWallListM_spec e0 r0.eInLo r0.arr.leftWall (by rw [hlw_eq0]; exact he0_mem)
  have hlw_t0 : (splitWallListM e0 r0.eInLo r0.arr.leftWall).time ≤ L.length + 1 :=
    calc (splitWallListM e0 r0.eInLo r0.arr.leftWall).time
        ≤ r0.arr.leftWall.length := hlw_sp0.1
      _ = L.length + 1 := by rw [hlw_eq0, hinv0.leftWall_len]
  set arr1 : Arrangement :=
    { r0.arr with leftWall := (splitWallListM e0 r0.eInLo r0.arr.leftWall).ret }
  have h1_edges : arr1.edges.size = r0.arr.edges.size := rfl
  have h1_faces : arr1.faces.size = r0.arr.faces.size := rfl
  -- Unfold `insertLineM` once `findLeftEntryM` yields `some e0`.
  dsimp only
  obtain ⟨hret_step, htime_step⟩ :=
    insertLineM_of_leftEntry (arr := arr0) (box := box) (ℓ := ℓ) (lineIdx := L.length) he0_ret
  let w := match r0.nextEnter with
    | none => pure (arr1, r0.eOut, r0.eOutHi)
    | some nextE => walkZoneM ℓ L.length (L.length + 1) arr1 nextE r0.eOut r0.eOutHi
  change (insertLineM arr0 box ℓ L.length).ret =
    { w.ret.1 with rightWall := (splitWallListM w.ret.2.1 w.ret.2.2 w.ret.1.rightWall).ret }
    at hret_step
  change (insertLineM arr0 box ℓ L.length).time =
    (findLeftEntryM arr0 yIn arr0.leftWall).time +
    ((splitOneFaceM arr0 ℓ L.length e0 none none).time +
    ((splitWallListM e0 r0.eInLo r0.arr.leftWall).time +
    (w.time + (splitWallListM w.ret.2.1 w.ret.2.2 w.ret.1.rightWall).time))) at htime_step
  have hcore_arr1 : WalkCoreInv L ℓ box arr0 σ0 r0.arr ([] ++ [(getEdge arr0 e0).face]) →
      WalkCoreInv L ℓ box arr0 σ0 arr1 [f0] := fun c ↦
    { visited_nodup := c.visited_nodup
      visited_ok := c.visited_ok
      faces_size := c.faces_size
      edges_size := c.edges_size
      unvisited_same := c.unvisited_same
      face_edges_ne := c.face_edges_ne
      face_edges_nodup := c.face_edges_nodup
      face_edges_lt := c.face_edges_lt
      face_edges_owner := c.face_edges_owner
      edge_face_lt := c.edge_face_lt
      edge_in_owner := c.edge_in_owner
      face_tags_nodup := c.face_tags_nodup
      face_cyc := c.face_cyc
      edge_geom_split := c.edge_geom_split
      topWall_eq := c.topWall_eq
      botWall_eq := c.botWall_eq
      topWall_ok := c.topWall_ok
      botWall_ok := c.botWall_ok
      rightWall_eq := c.rightWall_eq
      refines := ⟨c.refines.edges_mono, c.refines.nextSub_lt, c.refines.visited_ref,
        c.refines.split_inj, c.refines.splitBy_bound⟩ }
  -- Helper: build `leftWall_ok`, `leftWall_len`, `leftWall_cov` for `arr1`.
  have hlw1_build :
      (∀ e, e < arr0.edges.size → e ≠ e0 → (getEdge arr0 e).tag = .wall .left →
        (getEdge r0.arr e).tag = .wall .left ∧
        (getEdge r0.arr e).pStart = (getEdge arr0 e).pStart ∧
        (getEdge r0.arr e).pEnd = (getEdge arr0 e).pEnd) →
      (∀ e < r0.arr.edges.size, (getEdge r0.arr e).tag = .wall .left →
        e < arr0.edges.size ∨ e = arr0.edges.size) →
      (∀ e < arr0.edges.size, (getEdge r0.arr e).tag = (getEdge arr0 e).tag) →
      (getEdge r0.arr e0).tag = .wall .left →
      (getEdge r0.arr arr0.edges.size).tag = .wall .left →
      (getEdge r0.arr e0).pStart = (getEdge arr0 e0).pStart →
      (getEdge r0.arr e0).pEnd = segCrossPt (getEdge arr0 e0).pStart (getEdge arr0 e0).pEnd ℓ →
      (getEdge r0.arr arr0.edges.size).pStart =
        segCrossPt (getEdge arr0 e0).pStart (getEdge arr0 e0).pEnd ℓ →
      (getEdge r0.arr arr0.edges.size).pEnd = (getEdge arr0 e0).pEnd →
      r0.arr.edges.size = arr0.edges.size + 4 →
      WallChainOK arr1 .left (-box.M, box.Y) (-box.M, -box.Y) arr1.leftWall ∧
      arr1.leftWall.length = L.length + 2 ∧
      (∀ e < arr1.edges.size, (getEdge arr1 e).tag = .wall .left → e ∈ arr1.leftWall) := by
    intro hlo hlc htp ht0 ht1 hs0 he0' hs1 he1' hesz
    have hnot_lw : arr0.edges.size ∉ arr0.leftWall := fun hm ↦ by
      have := (hinv0.leftWall_ok.mem_ok arr0.edges.size hm).1; omega
    have hres := wallChainOK_split (arr := arr0) (arr' := arr1) hinv0.leftWall_ok he0_mem hnot_lw
      (by change e0 < r0.arr.edges.size; omega)
      (by change arr0.edges.size < r0.arr.edges.size; omega)
      ht0 ht1 hs0 he0' hs1 he1' (fun e he hne ↦ by
        have hlt := (hinv0.leftWall_ok.mem_ok e he).1
        have htg : (getEdge arr0 e).tag = .wall .left := by
          rw [getEdge_eq arr0 hlt]; exact (hinv0.leftWall_ok.mem_ok e he).2
        exact ⟨by change e < r0.arr.edges.size; omega, hlo e hlt hne htg⟩)
    have hlw1_eq : arr1.leftWall = (splitWallListM e0 arr0.edges.size arr0.leftWall).ret := by
      dsimp only [arr1]; rw [heInLo0, hlw_eq0]
    refine ⟨by rw [hlw1_eq]; exact hres.1,
      by rw [hlw1_eq, hres.2.1, hinv0.leftWall_len], fun e he htg ↦ ?_⟩
    rw [hlw1_eq, hres.2.2 e]
    rcases hlc e he htg with hlt | heq
    · left; exact hinv0.leftWall_cov e hlt (by rw [← getEdge_eq arr0 hlt, ← htp e hlt]; exact htg)
    · exact Or.inr heq
  cases hne0 : r0.nextEnter with
  | none =>
    have hfin0 := hbr0_none hne0
    have hesz0 : r0.arr.edges.size = arr0.edges.size + 4 := by
      simpa using hfin0.core.edges_size
    obtain ⟨hlw1_ok, hlw1_len, hlw1_cov⟩ := hlw1_build hfin0.lw_other hfin0.lw_cov hfin0.tag_pres
      (hfin0.eIn_tag.trans he0_tag) (hfin0.eInLo_tag.trans he0_tag)
      hfin0.eIn_start hfin0.eIn_end hfin0.eInLo_start hfin0.eInLo_end hesz0
    have hfin1 : FinishedWalkInv L ℓ box arr0 σ0 arr1 [f0] r0.eOut r0.eOutHi :=
      { core := hcore_arr1 hfin0.core
        twin_comb := hfin0.twin_comb
        leftWall_ok := hlw1_ok
        leftWall_len := hlw1_len
        leftWall_cov := hlw1_cov
        eOutF_mem := hfin0.eOut_mem
        eOutHiF_lt := hfin0.eOutHi_lt
        eOutHiF_not_rw := hfin0.eOutHi_not_rw
        eOutF_lt := hfin0.eOut_lt
        eOutF_tag := hfin0.eOut_tag
        eOutHiF_tag := hfin0.eOutHi_tag
        eOutF_start := hfin0.eOut_start
        eOutF_end := hfin0.eOut_end
        eOutHiF_start := hfin0.eOutHi_start
        eOutHiF_end := hfin0.eOutHi_end
        rw_other := hfin0.rw_other
        rightWall_cov := hfin0.rw_cov
        cov_all := hfin0.cov_all }
    obtain ⟨hrw_t, hinvF, hrefF, hnsF⟩ := finalize_walk hinv0 hgp hbox hfin1
    have hw_eq : w = pure (arr1, r0.eOut, r0.eOutHi) := by dsimp only [w]; rw [hne0]
    rw [hret_step, htime_step, hw_eq]
    simp only [TimeM.ret_pure, TimeM.time_pure]
    have hsum_f0 : 3 * (arr0.faces.getD f0 ⟨[]⟩).edges.length + 1 ≤ 31 * L.length + 13 := by
      have hzt := sum_zone_face_lengths_le hinv0 hgp
      have hf0_ok := hfin0.core.visited_ok f0 (by simp [f0])
      have hmem : f0 ∈ (Finset.range arr0.faces.size).filter
          (fun g ↦ decProp (CellInZone L ℓ (σ0 g))) := by
        simp only [Finset.mem_filter, Finset.mem_range, decProp_eq_true]; exact hf0_ok
      have hle : (arr0.faces.getD f0 ⟨[]⟩).edges.length ≤ 10 * L.length + 4 :=
        le_trans (Finset.single_le_sum (f := fun g ↦ (arr0.faces.getD g ⟨[]⟩).edges.length)
          (fun _ _ ↦ Nat.zero_le _) hmem) hzt
      omega
    have hfsz : arr1.faces.size = arr0.faces.size + 1 := by
      simpa using hfin0.core.faces_size
    exact ⟨hinvF, hrefF, hnsF, by omega, by omega, by omega⟩
  | some nextE =>
    have hnx0 := hbr0_some nextE hne0
    have hesz0 : r0.arr.edges.size = arr0.edges.size + 4 := by
      simpa using hnx0.base'.core.edges_size
    obtain ⟨hlw1_ok, hlw1_len, hlw1_cov⟩ := hlw1_build hnx0.lw_other hnx0.lw_cov hnx0.tag_pres
      (hnx0.eIn_tag.trans he0_tag) (hnx0.eInLo_tag.trans he0_tag)
      hnx0.eIn_start hnx0.eIn_end hnx0.eInLo_start hnx0.eInLo_end hesz0
    obtain ⟨i0, hi0_tag, hi0_x⟩ := hnx0.nextE_line
    have hst1 : WalkStepInv L ℓ box arr0 σ0 arr1 [f0] [i0]
        (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
        nextE r0.eOut r0.eOutHi :=
      { base :=
          { core := hcore_arr1 hnx0.base'.core
            twin_comb := hnx0.base'.twin_comb
            rightWall_ok :=
              { ne_nil := hnx0.base'.rightWall_ok.ne_nil
                nodup := hnx0.base'.rightWall_ok.nodup
                mem_ok := hnx0.base'.rightWall_ok.mem_ok
                first_start := hnx0.base'.rightWall_ok.first_start
                last_end := hnx0.base'.rightWall_ok.last_end
                chain := hnx0.base'.rightWall_ok.chain }
            rightWall_cov := hnx0.base'.rightWall_cov
            visited_x_lt := hnx0.base'.visited_x_lt
            cov_left := hnx0.base'.cov_left }
        cross_nodup := List.nodup_singleton i0
        cross_le := fun j hj ↦ by rw [List.mem_singleton.mp hj]; exact le_of_eq hi0_x
        leftWall_ok := hlw1_ok
        leftWall_len := hlw1_len
        leftWall_cov := hlw1_cov
        eIn_lt := hnx0.nextE_lt0
        eIn_face_unvis := hnx0.nextE_unvis
        eIn_line := ⟨i0, hi0_tag, hi0_x, List.mem_singleton.mpr rfl⟩
        eIn_cross := hnx0.nextE_cross
        eIn_q := rfl
        prevLo_lt := hnx0.eOut_lt
        prevHi_lt := hnx0.eOutHi_lt
        prevLo_ne_hi := hnx0.eOut_ne
        prevLo_spec := hnx0.eOut_spec
        prevHi_spec := hnx0.eOutHi_spec }
    obtain ⟨extra, hfinW, htimeW⟩ := walkZoneM_spec hinv0 hgp hbox (L.length + 1) arr1 [f0] [i0]
      (segCrossPt (getEdge arr0 nextE).pStart (getEdge arr0 nextE).pEnd ℓ).1
      nextE r0.eOut r0.eOutHi hst1 (by simp)
    obtain ⟨hrw_t, hinvF, hrefF, hnsF⟩ := finalize_walk hinv0 hgp hbox hfinW
    -- Bound `([f0] ++ extra).length ≤ L.length + 1` via injection into `range (L.length + 1)`.
    have hvis_len : ([f0] ++ extra).length ≤ L.length + 1 := by
      -- Every `g ∈ [f0] ++ extra` has `g < arr0.faces.size ∧ CellInZone L ℓ (σ0 g)`.
      -- Using the same 10-line injection `g ↦ #{i | xInt i < x_g}` into `range (L.length + 1)`:
      have ⟨hnonpar, _⟩ := hgp.zone_hyps
      let xInt : Fin L.length → ℝ := fun i ↦ (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1)
      set S := ([f0] ++ extra).toFinset
      have hnd := hfinW.core.visited_nodup
      rw [← List.toFinset_card_of_nodup hnd]
      have hinj : Set.InjOn
          (fun g : ℕ ↦ (Finset.univ.filter (fun i : Fin L.length ↦
            decProp (if σ0 g i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))).card) (S : Set ℕ) := by
        intro f₁ hf₁ f₂ hf₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, List.mem_toFinset] at hf₁ hf₂
        have ⟨hf₁_lt, ⟨x₁, hx₁⟩⟩ := hfinW.core.visited_ok f₁ hf₁
        have ⟨hf₂_lt, ⟨x₂, hx₂⟩⟩ := hfinW.core.visited_ok f₂ hf₂
        have hbr : ∀ (τ : Fin L.length → Bool) (x : ℝ), InCell L τ (x, affEval ℓ x) →
            ∀ i : Fin L.length, xInt i < x ↔ (if τ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1) := by
          intro τ x hx i
          have hne : L[i].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hnonpar L[i] (List.getElem_mem i.2))
          have hid : (L[i].1 - ℓ.1) * (x - xInt i) = affEval L[i] x - affEval ℓ x := by
            simp only [xInt, affEval_eq_mul_add]; field_simp [hne]; ring
          have hxi := hx i
          cases hσi : τ i <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
            constructor <;> intro hlt <;> by_contra hle <;> push Not at hle
          · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
              (le_of_lt (sub_pos.mpr hlt)); linarith
          · have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (sub_pos.mpr hlt))
              (sub_nonpos.mpr hle); linarith
          · have := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt (sub_pos.mpr hlt)); linarith
          · have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (sub_neg.mpr hlt))
              (sub_nonpos.mpr hle); linarith
        set A₁ := Finset.univ.filter (fun i : Fin L.length ↦ decProp (xInt i < x₁))
        set A₂ := Finset.univ.filter (fun i : Fin L.length ↦ decProp (xInt i < x₂))
        have hA₁ : A₁ = Finset.univ.filter (fun i : Fin L.length ↦
            decProp (if σ0 f₁ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)) := by
          ext i; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true]
          exact hbr (σ0 f₁) x₁ hx₁ i
        have hA₂ : A₂ = Finset.univ.filter (fun i : Fin L.length ↦
            decProp (if σ0 f₂ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)) := by
          ext i; simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true]
          exact hbr (σ0 f₂) x₂ hx₂ i
        have hA_eq : A₁ = A₂ := by
          rcases le_total x₁ x₂ with hle | hle
          · exact Finset.eq_of_subset_of_card_le
              (fun i hi ↦ by
                simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and,
                  decProp_eq_true] at hi ⊢; linarith)
              (by rw [hA₁, hA₂, heq])
          · exact (Finset.eq_of_subset_of_card_le
              (fun i hi ↦ by
                simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and,
                  decProp_eq_true] at hi ⊢; linarith)
              (by rw [hA₁, hA₂, heq])).symm
        have hσ_eq : σ0 f₁ = σ0 f₂ := by
          funext i
          have h1 := hbr (σ0 f₁) x₁ hx₁ i; have h2 := hbr (σ0 f₂) x₂ hx₂ i
          have hm : xInt i < x₁ ↔ xInt i < x₂ := by
            have := Finset.ext_iff.mp hA_eq i; simpa [A₁, A₂, decProp_eq_true] using this
          have hne_s := hnonpar L[i] (List.getElem_mem i.2)
          cases h₁ : σ0 f₁ i <;> cases h₂ : σ0 f₂ i <;>
            simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
          · rfl
          · exfalso; rcases lt_or_gt_of_ne hne_s with h | h
            · exact lt_asymm h (h1.mp (hm.mpr (h2.mpr h)))
            · exact lt_asymm h (h2.mp (hm.mp (h1.mpr h)))
          · exfalso; rcases lt_or_gt_of_ne hne_s with h | h
            · exact lt_asymm h (h2.mp (hm.mp (h1.mpr h)))
            · exact lt_asymm h (h1.mp (hm.mpr (h2.mpr h)))
          · rfl
        exact hinv0.face_sign_inj f₁ hf₁_lt f₂ hf₂_lt hσ_eq
      have hmaps : ∀ g ∈ S, (Finset.univ.filter (fun i : Fin L.length ↦
          decProp (if σ0 g i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))).card ∈
          Finset.range (L.length + 1) := by
        intro g _; rw [Finset.mem_range]
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin L.length))
          (fun i ↦ decProp (if σ0 g i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1))
        simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
      simpa only [S, Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
    have hsum_all :
        (([f0] ++ extra).map (fun g ↦ 3 * (arr0.faces.getD g ⟨[]⟩).edges.length + 1)).sum
        ≤ 31 * L.length + 13 := by
      have hzt := sum_zone_face_lengths_le hinv0 hgp
      set zf := (Finset.range arr0.faces.size).filter (fun g ↦ decProp (CellInZone L ℓ (σ0 g)))
      have hsub : ([f0] ++ extra).toFinset ⊆ zf := fun g hg ↦ by
        rw [List.mem_toFinset] at hg
        simp only [zf, Finset.mem_filter, Finset.mem_range, decProp_eq_true]
        exact hfinW.core.visited_ok g hg
      have hnd := hfinW.core.visited_nodup
      rw [← List.sum_toFinset _ hnd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd]
      have hle : ∑ g ∈ ([f0] ++ extra).toFinset, (arr0.faces.getD g ⟨[]⟩).edges.length ≤
          10 * L.length + 4 := le_trans (Finset.sum_le_sum_of_subset hsub) hzt
      omega
    have hw_eq : w = walkZoneM ℓ L.length (L.length + 1) arr1 nextE r0.eOut r0.eOutHi := by
      dsimp only [w]; rw [hne0]
    rw [hret_step, htime_step, hw_eq]
    have hfsz := hfinW.core.faces_size
    have hesz := hfinW.core.edges_size
    simp only [List.singleton_append, List.map_cons, List.sum_cons] at hsum_all
    refine ⟨hinvF, hrefF, hnsF, ?_, ?_, ?_⟩
    · change (walkZoneM ℓ L.length (L.length + 1) arr1 nextE r0.eOut r0.eOutHi).ret.1.faces.size ≤ _
      omega
    · change (walkZoneM ℓ L.length (L.length + 1) arr1 nextE r0.eOut r0.eOutHi).ret.1.edges.size ≤ _
      omega
    · omega

end Papers.arxiv_2401_02897
