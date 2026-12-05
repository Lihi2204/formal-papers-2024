module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.ChordSurgery

/-!
# Half-Disk Dictionary and Lemma 4.2

Translates vertices, real darts, boundary intervals, and neighbor chords between `HalfDessin`
and `HalfDessin.toCombinatorialDessin`, and proves the half-disk form `isSpecial_iff_half` of
Lemma 4.2 (`arXiv:2409.01651v1`, Section 4), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Dictionary Between `HalfDessin` and `HalfDessin.toCombinatorialDessin` -/

/-- Pull back a `RealInterval` along a `DessinIso`. -/
def unmapInterval {Γ₁ Γ₂ : CombinatorialDessin.{u}} (e : Γ₁.DessinIso Γ₂)
    (J : Γ₂.RealInterval) : Γ₁.RealInterval where
  verts := J.verts.map e.iso.vertexEquiv.symm
  all_real _ hv := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (e.isRealVertex_iff _).mp (by
      rw [e.iso.vertexEquiv.apply_symm_apply]; exact J.all_real u hu)
  nodup := J.nodup.map e.iso.vertexEquiv.symm.injective
  isChain := List.isChain_map_of_isChain e.iso.vertexEquiv.symm
    (fun _ _ h ↦ (e.nextRealVertex_iff _ _).mp (by
      rw [e.iso.vertexEquiv.apply_symm_apply, e.iso.vertexEquiv.apply_symm_apply]; exact h))
    J.isChain

@[simp] theorem unmapInterval_verts {Γ₁ Γ₂ : CombinatorialDessin.{u}}
    (e : Γ₁.DessinIso Γ₂) (J : Γ₂.RealInterval) :
    (unmapInterval e J).verts = J.verts.map e.iso.vertexEquiv.symm := by rfl

theorem mapInterval_unmapInterval {Γ₁ Γ₂ : CombinatorialDessin.{u}}
    (e : Γ₁.DessinIso Γ₂) (J : Γ₂.RealInterval) :
    e.mapInterval (unmapInterval e J) = J := by
  apply CombinatorialDessin.RealInterval.ext
  simp [CombinatorialDessin.DessinIso.mapInterval_verts, unmapInterval_verts,
    List.map_map, Function.comp_def]

/-- Canonical vertex decomposition of `H.toCombinatorialDessin` into boundary vertices and pairs
of interior vertices. -/
noncomputable def halfVertexEquiv (H : HalfDessin.{u}) :
    H.toCombinatorialDessin.G.Vertex ≃
      {v : H.G.Vertex // IsBoundaryVertex H.G H.outerFace v} ⊕
        (Bool × {v : H.G.Vertex // ¬ IsBoundaryVertex H.G H.outerFace v}) :=
  (doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple).choose

theorem halfVertexEquiv_of_bdry (H : HalfDessin.{u}) (p : H.toCombinatorialDessin.G.D)
    (hv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)) :
    halfVertexEquiv H (H.toCombinatorialDessin.G.vertexOf p) =
      .inl ⟨doubleBaseVertex H.G H.outerFace p, hv⟩ :=
  ((doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne
    H.outerFace_simple).choose_spec.1 p).1 hv

theorem halfVertexEquiv_of_int (H : HalfDessin.{u}) (p : H.toCombinatorialDessin.G.D)
    (hv : ¬ IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)) :
    halfVertexEquiv H (H.toCombinatorialDessin.G.vertexOf p) =
      .inr (p.1, ⟨doubleBaseVertex H.G H.outerFace p, hv⟩) :=
  ((doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne
    H.outerFace_simple).choose_spec.1 p).2 hv

theorem vertexDegree_halfVertexEquiv_inl (H : HalfDessin.{u})
    (v : {v : H.G.Vertex // IsBoundaryVertex H.G H.outerFace v}) :
    H.toCombinatorialDessin.G.vertexDegree ((halfVertexEquiv H).symm (.inl v)) =
      2 * (H.G.vertexDegree v.1 - 1) :=
  (doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne
    H.outerFace_simple).choose_spec.2.1 v

theorem vertexDegree_halfVertexEquiv_inr (H : HalfDessin.{u}) (b : Bool)
    (v : {v : H.G.Vertex // ¬ IsBoundaryVertex H.G H.outerFace v}) :
    H.toCombinatorialDessin.G.vertexDegree ((halfVertexEquiv H).symm (.inr (b, v))) =
      H.G.vertexDegree v.1 :=
  (doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne
    H.outerFace_simple).choose_spec.2.2.1 b v

/-- Projection from vertices of `H.toCombinatorialDessin` down to `H.G.Vertex`. -/
def baseVertOf (H : HalfDessin.{u}) : H.toCombinatorialDessin.G.Vertex → H.G.Vertex :=
  Quotient.lift (doubleBaseVertex H.G H.outerFace) fun _ _ hsc ↦
    eq_of_sameCycle (doubleBaseVertex_rot H.G H.outerFace) hsc

theorem baseVertOf_vertexOf (H : HalfDessin.{u})
    (p : H.toCombinatorialDessin.G.D) :
    baseVertOf H (H.toCombinatorialDessin.G.vertexOf p) =
      doubleBaseVertex H.G H.outerFace p := by rfl

theorem label_eq_baseVertOf (H : HalfDessin.{u}) (x : H.toCombinatorialDessin.G.Vertex) :
    H.toCombinatorialDessin.label x = H.label (baseVertOf H x) := by
  obtain ⟨p, rfl⟩ := H.toCombinatorialDessin.G.vertexOf_surjective x; rfl

theorem baseVertOf_halfVertexEquiv_symm_inl (H : HalfDessin.{u})
    (v : {v : H.G.Vertex // IsBoundaryVertex H.G H.outerFace v}) :
    baseVertOf H ((halfVertexEquiv H).symm (.inl v)) = v.1 := by
  obtain ⟨p, hp⟩ := H.toCombinatorialDessin.G.vertexOf_surjective
    ((halfVertexEquiv H).symm (.inl v))
  rw [← hp, baseVertOf_vertexOf]
  have he := (congrArg (halfVertexEquiv H) hp).trans ((halfVertexEquiv H).apply_symm_apply _)
  by_cases hv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)
  · exact congrArg Subtype.val (Sum.inl.inj ((halfVertexEquiv_of_bdry H p hv).symm.trans he))
  · exact absurd ((halfVertexEquiv_of_int H p hv).symm.trans he) Sum.inr_ne_inl

theorem baseVertOf_halfVertexEquiv_symm_inr (H : HalfDessin.{u}) (b : Bool)
    (v : {v : H.G.Vertex // ¬ IsBoundaryVertex H.G H.outerFace v}) :
    baseVertOf H ((halfVertexEquiv H).symm (.inr (b, v))) = v.1 := by
  obtain ⟨p, hp⟩ := H.toCombinatorialDessin.G.vertexOf_surjective
    ((halfVertexEquiv H).symm (.inr (b, v)))
  rw [← hp, baseVertOf_vertexOf]
  have he := (congrArg (halfVertexEquiv H) hp).trans ((halfVertexEquiv H).apply_symm_apply _)
  by_cases hv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)
  · exact absurd ((halfVertexEquiv_of_bdry H p hv).symm.trans he) Sum.inl_ne_inr
  · exact congrArg (Subtype.val ∘ Prod.snd)
      (Sum.inr.inj ((halfVertexEquiv_of_int H p hv).symm.trans he))

/-- Boundary darts of a half-disk dessin `H` (darts lying on `H.outerFace`). -/
abbrev OuterDart (H : HalfDessin.{u}) : Type u :=
  {w : H.G.D // H.G.faceOf w = H.outerFace}

/-- Real vertex of `H.toCombinatorialDessin` associated to a boundary dart `w : OuterDart H`. -/
noncomputable def bdryVert (H : HalfDessin.{u}) (w : OuterDart H) :
    H.toCombinatorialDessin.G.Vertex :=
  (halfVertexEquiv H).symm (.inl ⟨H.G.vertexOf w.1, w.1, w.2, rfl⟩)

theorem bdryVert_def (H : HalfDessin.{u}) (w : OuterDart H) :
    bdryVert H w = (halfVertexEquiv H).symm (.inl ⟨H.G.vertexOf w.1, w.1, w.2, rfl⟩) := by rfl

theorem halfVertexEquiv_bdryVert (H : HalfDessin.{u}) (w : OuterDart H) :
    halfVertexEquiv H (bdryVert H w) = .inl ⟨H.G.vertexOf w.1, w.1, w.2, rfl⟩ := by
  rw [bdryVert_def, (halfVertexEquiv H).apply_symm_apply]

theorem bdryVert_injective (H : HalfDessin.{u}) : Function.Injective (bdryVert H) :=
  fun w₁ w₂ h ↦ Subtype.ext (H.outerFace_simple w₁.1 w₂.1 w₁.2 w₂.2
    (congrArg Subtype.val (Sum.inl.inj ((halfVertexEquiv H).symm.injective h))))

@[simp] theorem baseVertOf_bdryVert (H : HalfDessin.{u}) (w : OuterDart H) :
    baseVertOf H (bdryVert H w) = H.G.vertexOf w.1 :=
  baseVertOf_halfVertexEquiv_symm_inl H _

theorem vertexDegree_bdryVert (H : HalfDessin.{u}) (w : OuterDart H) :
    H.toCombinatorialDessin.G.vertexDegree (bdryVert H w) =
      2 * (H.G.vertexDegree (H.G.vertexOf w.1) - 1) :=
  vertexDegree_halfVertexEquiv_inl H _

theorem isRealVertex_iff_exists_bdryVert (H : HalfDessin.{u})
    (x : H.toCombinatorialDessin.G.Vertex) :
    H.toCombinatorialDessin.IsRealVertex x ↔ ∃ w : OuterDart H, bdryVert H w = x := by
  constructor
  · rintro ⟨p, hc, rfl⟩
    obtain ⟨b, d⟩ : Bool × InnerDart H.G H.outerFace := p
    have hw : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace := by
      by_contra hne
      change doubleConjD H.G H.outerFace (b, d) = (b, d) at hc
      rw [doubleConjD_of_ne H.G H.outerFace hne] at hc
      have hb := congrArg Prod.fst hc; cases b <;> simp at hb
    cases b
    · refine ⟨⟨H.G.edgeRev d.1, hw⟩, (halfVertexEquiv H).injective ?_⟩
      rw [halfVertexEquiv_bdryVert]
      exact (halfVertexEquiv_of_bdry H ((false, d) : H.toCombinatorialDessin.G.D)
        ⟨H.G.edgeRev d.1, hw, rfl⟩).symm
    · have hw' : H.G.faceOf (H.G.facePerm (H.G.edgeRev d.1)) = H.outerFace := by
        rw [H.G.faceOf_facePerm]; exact hw
      have hv' : H.G.vertexOf (H.G.facePerm (H.G.edgeRev d.1)) = H.G.vertexOf d.1 := by
        rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, H.G.edgeRev_apply_apply]
        have hr := H.G.vertexOf_rot (H.G.rot⁻¹ d.1)
        rw [Perm.inv_def, H.G.rot.apply_symm_apply] at hr; exact hr.symm
      refine ⟨⟨H.G.facePerm (H.G.edgeRev d.1), hw'⟩, (halfVertexEquiv H).injective ?_⟩
      rw [halfVertexEquiv_bdryVert,
        halfVertexEquiv_of_bdry H ((true, d) : H.toCombinatorialDessin.G.D) ⟨_, hw', hv'⟩]
      exact congrArg Sum.inl (Subtype.ext hv')
  · rintro ⟨w, rfl⟩
    let p : H.toCombinatorialDessin.G.D :=
      (true, ⟨H.G.rot w.1, (faceOf_edgeRev_rot_outer w.2).2⟩)
    refine ⟨p, doubleConjD_of_eq H.G H.outerFace (faceOf_edgeRev_rot_outer w.2).1, ?_⟩
    apply (halfVertexEquiv H).injective
    have hbv : doubleBaseVertex H.G H.outerFace p = H.G.vertexOf w.1 := H.G.vertexOf_rot w.1
    have hpb : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p) :=
      ⟨w.1, w.2, hbv.symm⟩
    rw [halfVertexEquiv_of_bdry H p hpb, halfVertexEquiv_bdryVert]
    exact congrArg Sum.inl (Subtype.ext hbv)

theorem isRealVertex_iff_isBoundaryVertex (H : HalfDessin.{u})
    (x : H.toCombinatorialDessin.G.Vertex) :
    H.toCombinatorialDessin.IsRealVertex x ↔
      IsBoundaryVertex H.G H.outerFace (baseVertOf H x) := by
  rw [isRealVertex_iff_exists_bdryVert]
  constructor
  · rintro ⟨w, rfl⟩; rw [baseVertOf_bdryVert]; exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨w, hw, hwv⟩
    rcases he : halfVertexEquiv H x with v | ⟨b, v⟩
    · have hx : (halfVertexEquiv H).symm (.inl v) = x :=
        (halfVertexEquiv H).symm_apply_eq.mpr he.symm
      rw [← hx, baseVertOf_halfVertexEquiv_symm_inl] at hwv
      have hv_eq : (⟨H.G.vertexOf w, w, hw, rfl⟩ :
          {u : H.G.Vertex // IsBoundaryVertex H.G H.outerFace u}) = v := Subtype.ext hwv
      exact ⟨⟨w, hw⟩, (congrArg (fun z ↦ (halfVertexEquiv H).symm (.inl z)) hv_eq).trans hx⟩
    · have hx : (halfVertexEquiv H).symm (.inr (b, v)) = x :=
        (halfVertexEquiv H).symm_apply_eq.mpr he.symm
      rw [← hx, baseVertOf_halfVertexEquiv_symm_inr] at hwv
      exact absurd ⟨w, hw, hwv⟩ v.2

theorem nextRealVertex_bdryVert_iff (H : HalfDessin.{u}) (w₁ w₂ : OuterDart H) :
    H.toCombinatorialDessin.NextRealVertex (bdryVert H w₁) (bdryVert H w₂) ↔
      H.G.facePerm⁻¹ w₁.1 = w₂.1 := by
  let p₁ : H.toCombinatorialDessin.G.D :=
    (true, ⟨H.G.rot w₁.1, (faceOf_edgeRev_rot_outer w₁.2).2⟩)
  have hp₁_fix : H.toCombinatorialDessin.conjD p₁ = p₁ :=
    doubleConjD_of_eq H.G H.outerFace (faceOf_edgeRev_rot_outer w₁.2).1
  have hp₁_v : H.toCombinatorialDessin.G.vertexOf p₁ = bdryVert H w₁ := by
    apply (halfVertexEquiv H).injective
    have hbv : doubleBaseVertex H.G H.outerFace p₁ = H.G.vertexOf w₁.1 := H.G.vertexOf_rot w₁.1
    have hpb : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p₁) :=
      ⟨w₁.1, w₁.2, hbv.symm⟩
    rw [halfVertexEquiv_of_bdry H p₁ hpb, halfVertexEquiv_bdryVert]
    exact congrArg Sum.inl (Subtype.ext hbv)
  let w₁' : OuterDart H := ⟨H.G.facePerm⁻¹ w₁.1, by
    rw [facePerm_inv_M]; exact (faceOf_edgeRev_rot_outer w₁.2).1⟩
  have hp₁_rev : H.toCombinatorialDessin.G.vertexOf (H.toCombinatorialDessin.G.edgeRev p₁) =
      bdryVert H w₁' := by
    let p₁' : H.toCombinatorialDessin.G.D :=
      (false, ⟨H.G.rot w₁.1, (faceOf_edgeRev_rot_outer w₁.2).2⟩)
    have hr : H.toCombinatorialDessin.G.edgeRev p₁ = p₁' :=
      doubleEdgeRev_of_eq H.G H.outerFace (faceOf_edgeRev_rot_outer w₁.2).1
    rw [hr]; apply (halfVertexEquiv H).injective
    have hbv : doubleBaseVertex H.G H.outerFace p₁' = H.G.vertexOf w₁'.1 := by
      change H.G.vertexOf (H.G.edgeRev (H.G.rot w₁.1)) = H.G.vertexOf (H.G.facePerm⁻¹ w₁.1)
      rw [facePerm_inv_M]
    have hpb : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p₁') :=
      ⟨w₁'.1, w₁'.2, hbv.symm⟩
    rw [halfVertexEquiv_of_bdry H p₁' hpb, halfVertexEquiv_bdryVert]
    exact congrArg Sum.inl (Subtype.ext hbv)
  constructor
  · rintro ⟨p, hc, hi, hu, hv⟩
    have hp_eq : p = p₁ :=
      (H.toCombinatorialDessin.existsUnique_realDart_of_isRealVertex ⟨p₁, hp₁_fix, hp₁_v⟩
        true).unique ⟨hc, hi, hu⟩ ⟨hp₁_fix, rfl, hp₁_v⟩
    exact congrArg Subtype.val (bdryVert_injective H (hp₁_rev.symm.trans (hp_eq ▸ hv)))
  · intro hw_eq
    exact ⟨p₁, hp₁_fix, rfl, hp₁_v, hp₁_rev.trans (congrArg (bdryVert H) (Subtype.ext hw_eq))⟩

/-- Lift the ordered vertex list of a real interval `J` to boundary darts of `H`. -/
noncomputable def intervalOuterDarts (H : HalfDessin.{u})
    (J : H.toCombinatorialDessin.RealInterval) : List (OuterDart H) :=
  J.verts.attach.map fun x ↦
    ((isRealVertex_iff_exists_bdryVert H x.1).mp (J.all_real x.1 x.2)).choose

theorem intervalOuterDarts_spec (H : HalfDessin.{u})
    (J : H.toCombinatorialDessin.RealInterval) :
    (intervalOuterDarts H J).map (bdryVert H) = J.verts ∧
      (intervalOuterDarts H J).Nodup ∧
      (intervalOuterDarts H J).IsChain (fun a b : OuterDart H ↦ H.G.facePerm⁻¹ a.1 = b.1) := by
  have hmap : (intervalOuterDarts H J).map (bdryVert H) = J.verts := by
    simp only [intervalOuterDarts, List.map_map, Function.comp_def]
    conv_rhs => rw [← List.attach_map_subtype_val J.verts]
    exact List.map_congr_left fun x _ ↦
      ((isRealVertex_iff_exists_bdryVert H x.1).mp (J.all_real x.1 x.2)).choose_spec
  refine ⟨hmap, (hmap ▸ J.nodup).of_map _, ?_⟩
  exact List.isChain_of_isChain_map (bdryVert H)
    (fun a b h ↦ (nextRealVertex_bdryVert_iff H a b).mp h) (hmap.symm ▸ J.isChain)

theorem chordData_of_areNeighbors {H : HalfDessin.{u}} {wu wv : OuterDart H}
    (hne : wu ≠ wv)
    (hN : H.toCombinatorialDessin.AreNeighbors (bdryVert H wu) (bdryVert H wv)) :
    ∃ C : ChordData H, C.wu = wu.1 ∧ C.wv = wv.1 := by
  obtain ⟨_, _, ⟨b, d⟩, hnc, hdu, hdv⟩ := hN
  have hd' : H.G.faceOf (H.G.edgeRev d.1) ≠ H.outerFace := fun h ↦
    hnc (doubleConjD_of_eq H.G H.outerFace h)
  have hrev : H.toCombinatorialDessin.G.edgeRev (b, d) = (b, ⟨H.G.edgeRev d.1, hd'⟩) :=
    doubleEdgeRev_of_ne H.G H.outerFace hd'
  have huv_ne : H.G.vertexOf wu.1 ≠ H.G.vertexOf wv.1 := fun h ↦
    hne (Subtype.ext (H.outerFace_simple wu.1 wv.1 wu.2 wv.2 h))
  have hbvu := (congrArg (baseVertOf H) hdu).trans (baseVertOf_bdryVert H wu)
  have hbvv := (congrArg (baseVertOf H) (hrev ▸ hdv)).trans (baseVertOf_bdryVert H wv)
  cases b
  · change H.G.vertexOf (H.G.edgeRev d.1) = H.G.vertexOf wu.1 at hbvu
    change H.G.vertexOf (H.G.edgeRev (H.G.edgeRev d.1)) = H.G.vertexOf wv.1 at hbvv
    rw [H.G.edgeRev_apply_apply] at hbvv
    exact ⟨⟨H.G.edgeRev d.1, wu.1, wv.1, hd', by rw [H.G.edgeRev_apply_apply]; exact d.2,
      wu.2, wv.2, hbvu.symm, by rw [H.G.edgeRev_apply_apply]; exact hbvv.symm,
      fun hc ↦ huv_ne (hbvu.symm.trans ((hc.trans (congrArg H.G.vertexOf
        (H.G.edgeRev_apply_apply d.1))).trans hbvv))⟩, rfl, rfl⟩
  · change H.G.vertexOf d.1 = H.G.vertexOf wu.1 at hbvu
    change H.G.vertexOf (H.G.edgeRev d.1) = H.G.vertexOf wv.1 at hbvv
    exact ⟨⟨d.1, wu.1, wv.1, d.2, hd', wu.2, wv.2, hbvu.symm, hbvv.symm,
      fun hc ↦ huv_ne (hbvu.symm.trans (hc.trans hbvv))⟩, rfl, rfl⟩

private theorem mem_of_sameCycle_of_mapsTo {α : Type*} {σ : Perm α}
    {S : Finset α} (hS : ∀ x ∈ S, σ⁻¹ x ∈ S) {a b : α} (ha : a ∈ S) (hsc : σ.SameCycle a b) :
    b ∈ S := by
  classical
  have himg : S.image (⇑σ⁻¹) = S := eq_of_subset_of_card_le
    (fun y hy ↦ let ⟨x, hx, hxy⟩ := mem_image.mp hy; hxy ▸ hS x hx)
    (by rw [card_image_of_injective _ σ⁻¹.injective])
  have hinv (z : α) : decide (σ z ∈ S) = decide (z ∈ S) := by
    simp only [decide_eq_decide]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · simpa [Perm.inv_def] using hS (σ z) hz
    · rw [← himg] at hz; obtain ⟨y, hy, hyz⟩ := mem_image.mp hz
      have hzy : σ z = y := by rw [← hyz, Perm.inv_def, σ.apply_symm_apply]
      exact hzy ▸ hy
  exact of_decide_eq_true
    ((eq_of_sameCycle (f := fun z ↦ decide (z ∈ S)) hinv hsc).symm.trans (decide_eq_true ha))

private theorem isChain_next_mem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {a z : α}, (l ++ [z]).IsChain R → a ∈ l → ∃ b ∈ l ++ [z], R a b
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | [x], a, z, hc, ha => by
    obtain rfl : a = x := List.mem_singleton.mp ha
    exact ⟨z, by simp, List.isChain_cons_cons.mp hc |>.1⟩
  | x :: y :: rest, a, z, hc, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp, List.isChain_cons_cons.mp hc |>.1⟩
    · obtain ⟨b, hb, hab⟩ := isChain_next_mem (List.isChain_cons_cons.mp hc).2 ha'
      exact ⟨b, List.mem_cons_of_mem x hb, hab⟩

private theorem splitFalse_bdry_mem_mid {H : HalfDessin.{u}} (C : ChordData H)
    {wu wv : OuterDart H} {mid : List (OuterDart H)}
    (hwu : C.wu = wu.1) (hwv : C.wv = wv.1)
    (hnodup : ([wu] ++ mid ++ [wv]).Nodup)
    (hchain : ([wu] ++ mid ++ [wv]).IsChain (fun a b : OuterDart H ↦ H.G.facePerm⁻¹ a.1 = b.1))
    {q : (splitGraph C false).Vertex}
    (hq : IsBoundaryVertex (splitGraph C false) (splitOuter C false) q)
    (hu : vProj C false q ≠ H.G.vertexOf C.e)
    (hv : vProj C false q ≠ H.G.vertexOf (H.G.edgeRev C.e)) :
    ∃ w ∈ mid, vProj C false q = H.G.vertexOf w.1 := by
  classical
  obtain ⟨y, hyf, rfl⟩ := hq
  let S : Finset (H.G.D ⊕ Bool) :=
    insert (.inr false)
      (insert (.inl C.wv) (mid.map fun w ↦ (.inl w.1 : H.G.D ⊕ Bool)).toFinset)
  have hnodup' : (wu :: (mid ++ [wv])).Nodup := by simpa using hnodup
  have hchain' : (wu :: (mid ++ [wv])).IsChain
      (fun a b : OuterDart H ↦ H.G.facePerm⁻¹ a.1 = b.1) := by simpa using hchain
  have hmaps : ∀ x ∈ S, (dupFacePerm C)⁻¹ x ∈ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [dupFacePerm_inv_inr_false, hwu]
      rcases hm : mid with _ | ⟨w₁, mid'⟩
      · rw [hm] at hchain'
        have h1 : H.G.facePerm⁻¹ wu.1 = wv.1 := List.isChain_cons_cons.mp hchain' |>.1
        rw [h1, ← hwv]; exact mem_insert_of_mem (mem_insert_self _ _)
      · rw [hm] at hchain'
        have h1 : H.G.facePerm⁻¹ wu.1 = w₁.1 := List.isChain_cons_cons.mp hchain' |>.1
        rw [h1]; refine mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr ?_))
        exact List.mem_map.mpr ⟨w₁, by simp [hm], rfl⟩
    · rcases mem_insert.mp hx with rfl | hx
      · rw [dupFacePerm_inv_inl_wv]; exact mem_insert_self _ _
      · obtain ⟨w, hw_mid, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        have hne_u : w.1 ≠ C.wu := fun h ↦ by
          have hw_eq : w = wu := Subtype.ext (h.trans hwu)
          exact (List.nodup_cons.mp hnodup').1 (List.mem_append_left _ (hw_eq ▸ hw_mid))
        have hne_v : w.1 ≠ C.wv := fun h ↦ by
          have hnd_mid_wv := (List.nodup_cons.mp hnodup').2
          rw [List.nodup_append] at hnd_mid_wv
          exact hnd_mid_wv.2.2 w hw_mid wv (List.mem_singleton_self _) (Subtype.ext (h.trans hwv))
        rw [dupFacePerm_inv_inl_of_ne C hne_u hne_v]
        rcases hm : mid with _ | ⟨w₁, mid'⟩
        · rw [hm] at hw_mid; cases hw_mid
        · rw [hm] at hchain' hw_mid
          obtain ⟨b, hb_mem, hwb⟩ := isChain_next_mem (List.isChain_cons_cons.mp hchain').2 hw_mid
          rw [hwb]
          rcases List.mem_append.mp hb_mem with hb_mid | hb_wv
          · exact mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨b, hm ▸ hb_mid, rfl⟩)))
          · rw [List.mem_singleton.mp hb_wv, ← hwv]
            exact mem_insert_of_mem (mem_insert_self _ _)
  have hsc : (dupFacePerm C).SameCycle (.inr false) (splitVal C y) := by
    rw [splitOuter_def] at hyf
    have h := ((splitGraph_sameCycle_facePerm C).mp
      ((splitGraph C false).faceOf_eq_faceOf_iff.mp hyf)).symm
    rw [dupRibbonGraph_facePerm, splitVal_mkSplit] at h
    exact h
  have hmem := mem_of_sameCycle_of_mapsTo hmaps (mem_insert_self _ _) hsc
  rw [vProj_vertexOf] at hu hv ⊢
  rcases mem_insert.mp hmem with hy_rf | hmem
  · exact absurd (by rw [hy_rf, dupBaseVertex_inr_false]) hu
  · rcases mem_insert.mp hmem with hy_wv | hmem
    · exact absurd (by rw [hy_wv, dupBaseVertex_inl]; exact C.hv) hv
    · obtain ⟨w, hw_mid, hy_w⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact ⟨w, hw_mid, by rw [← hy_w, dupBaseVertex_inl]⟩

/-! ### 2. Proof of Lemma 4.2 on `HalfDessin` -/

theorem mem_two_split_list {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ p m s, l = p ++ [a] ++ m ++ [b] ++ s) ∨ (∃ p m s, l = p ++ [b] ++ m ++ [a] ++ s) := by
  obtain ⟨p₁, s₁, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with hb_p | hb_as
  · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_p
    exact Or.inr ⟨q₁, q₂, s₁, by simp [List.append_assoc]⟩
  · rcases List.mem_cons.mp hb_as with rfl | hb_s
    · exact absurd rfl hne
    · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_s
      exact Or.inl ⟨p₁, q₁, q₂, by simp [List.append_assoc]⟩

theorem isSpecial_iff_baseVertOf (H : HalfDessin.{u})
    (x : H.toCombinatorialDessin.G.Vertex) :
    H.toCombinatorialDessin.IsSpecial x ↔
      (H.label (baseVertOf H x) = some .p ∨ H.label (baseVertOf H x) = some .q) := by
  rw [CombinatorialDessin.IsSpecial_def, label_eq_baseVertOf]

private theorem not_areNeighbors_special_conflict_ordered (H : HalfDessin.{0})
    (J : H.toCombinatorialDessin.RealInterval) (m : ℕ)
    (hSimple : H.toCombinatorialDessin.IsSimpleWrt J m)
    {wu wv : OuterDart H} {pre mid suf : List (OuterDart H)}
    (hws : intervalOuterDarts H J = pre ++ [wu] ++ mid ++ [wv] ++ suf)
    (hN : H.toCombinatorialDessin.AreNeighbors (bdryVert H wu) (bdryVert H wv))
    (hConflict : H.toCombinatorialDessin.IsSpecial (bdryVert H wu) ↔
      ¬ H.toCombinatorialDessin.IsSpecial (bdryVert H wv)) : False := by
  classical
  obtain ⟨hmap, hnodup, hchain⟩ := intervalOuterDarts_spec H J
  have hwu_ne_wv : wu ≠ wv := fun h ↦ by
    subst h
    by_cases hs : H.toCombinatorialDessin.IsSpecial (bdryVert H wu)
    · exact hConflict.mp hs hs
    · exact hs (hConflict.mpr hs)
  have hwu_J : bdryVert H wu ∈ J.verts := by
    rw [← hmap, hws]; exact List.mem_map_of_mem (by simp)
  have hwv_J : bdryVert H wv ∈ J.verts := by
    rw [← hmap, hws]; exact List.mem_map_of_mem (by simp)
  obtain ⟨C, hCwu, hCwv⟩ := chordData_of_areNeighbors hwu_ne_wv hN
  let H' := splitHalf C false
  let b_spec : Bool := decide (H.toCombinatorialDessin.IsSpecial (bdryVert H wv))
  let x_spec := if b_spec then bdryVert H wv else bdryVert H wu
  have hx_spec : H.toCombinatorialDessin.IsSpecial x_spec := by
    dsimp only [x_spec, b_spec]
    by_cases hv : H.toCombinatorialDessin.IsSpecial (bdryVert H wv)
    · simp [hv]
    · have hu := hConflict.mpr hv; simp [hv, hu]
  have hx_spec_J : x_spec ∈ J.verts := by dsimp only [x_spec]; split_ifs <;> assumption
  have hx_node : H.toCombinatorialDessin.IsNode x_spec := by
    dsimp only [x_spec]; split_ifs <;> [exact hN.2.1; exact hN.1]
  have hdeg_2m : H.toCombinatorialDessin.G.vertexDegree x_spec = 2 * m :=
    hSimple.2.2 x_spec hx_spec (Or.inr hx_spec_J)
  have hm2 : 2 ≤ m := by rw [CombinatorialDessin.IsNode_def] at hx_node; omega
  have hz_spec_eq : dupBaseVertex C (.inr b_spec) = baseVertOf H x_spec := by
    dsimp only [x_spec, b_spec]
    by_cases hv : H.toCombinatorialDessin.IsSpecial (bdryVert H wv)
    · simp [hv, ← C.hv, hCwv]
    · simp [hv, ← C.hu, hCwu]
  have hdeg_z_spec : H.G.vertexDegree (dupBaseVertex C (.inr b_spec)) = m + 1 := by
    have hd : H.toCombinatorialDessin.G.vertexDegree x_spec =
        2 * (H.G.vertexDegree (baseVertOf H x_spec) - 1) := by
      dsimp only [x_spec]; split_ifs
      · rw [baseVertOf_bdryVert]; exact vertexDegree_bdryVert H wv
      · rw [baseVertOf_bdryVert]; exact vertexDegree_bdryVert H wu
    have hpos := H.G.vertexDegree_pos (baseVertOf H x_spec)
    rw [hz_spec_eq]; omega
  obtain ⟨qt, qf, _, hqf_proj, hdeg_sum, hqt_ge, hqf_ge⟩ := vertexDegree_split_end C b_spec
  have hqf_le : H'.G.vertexDegree qf ≤ m := by
    change (splitGraph C false).vertexDegree qf ≤ m; omega
  have hqf_bdry : IsBoundaryVertex H'.G H'.outerFace qf :=
    (isBoundaryVertex_split_iff C false qf).mpr (by
      rw [hqf_proj]
      cases b_spec <;> simp only [dupBaseVertex_inr_false, dupBaseVertex_inr_true] <;>
        [exact ⟨C.wu, C.hwu, C.hu⟩; exact ⟨C.wv, C.hwv, C.hv⟩])
  let x' : H'.toCombinatorialDessin.G.Vertex := (halfVertexEquiv H').symm (.inl ⟨qf, hqf_bdry⟩)
  have hx'_base : baseVertOf H' x' = qf := baseVertOf_halfVertexEquiv_symm_inl H' _
  have hx'_spec : H'.toCombinatorialDessin.IsSpecial x' := by
    rw [isSpecial_iff_baseVertOf, hx'_base]
    change H.label (vProj C false qf) = _ ∨ H.label (vProj C false qf) = _
    rw [hqf_proj, hz_spec_eq, ← isSpecial_iff_baseVertOf]; exact hx_spec
  have hx'_half : 1 ≤ H'.toCombinatorialDessin.G.vertexDegree x' / 2 ∧
      H'.toCombinatorialDessin.G.vertexDegree x' / 2 < m := by
    have hd := vertexDegree_halfVertexEquiv_inl H' ⟨qf, hqf_bdry⟩
    change H'.toCombinatorialDessin.G.vertexDegree x' = 2 * (H'.G.vertexDegree qf - 1) at hd
    change 2 ≤ H'.G.vertexDegree qf at hqf_ge; omega
  have hsub_nodup : ([wu] ++ mid ++ [wv]).Nodup := by
    have h1 := hnodup; rw [hws] at h1
    exact (List.nodup_append.mp (List.nodup_append.mp
      (by simpa [List.append_assoc] using h1)).1).2.1
  have hsub_chain : ([wu] ++ mid ++ [wv]).IsChain
      (fun a b : OuterDart H ↦ H.G.facePerm⁻¹ a.1 = b.1) := by
    have hc1 := hchain; rw [hws] at hc1
    have hc2 : (pre ++ (([wu] ++ mid ++ [wv]) ++ suf)).IsChain
        (fun a b : OuterDart H ↦ H.G.facePerm⁻¹ a.1 = b.1) := by
      simpa [List.append_assoc] using hc1
    exact hc2.right_of_append.left_of_append
  have hother_dvd : ∀ y' : H'.toCombinatorialDessin.G.Vertex, y' ≠ x' →
      H'.toCombinatorialDessin.IsSpecial y' →
      m ∣ (H'.toCombinatorialDessin.G.vertexDegree y' / 2) := by
    intro y' hy'_ne hy'_spec
    have hz_specH : H.label (vProj C false (baseVertOf H' y')) = some .p ∨
        H.label (vProj C false (baseVertOf H' y')) = some .q :=
      (isSpecial_iff_baseVertOf H' y').mp hy'_spec
    have hz_ne_spec : vProj C false (baseVertOf H' y') ≠ dupBaseVertex C (.inr b_spec) :=
      fun hz_eq ↦ by
        have hq_eq : baseVertOf H' y' = qf := vProj_injective C false (hz_eq.trans hqf_proj.symm)
        rcases he : halfVertexEquiv H' y' with v | ⟨b, v⟩
        · have hy'_eq : (halfVertexEquiv H').symm (.inl v) = y' :=
            (halfVertexEquiv H').symm_apply_eq.mpr he.symm
          have hv_eq : v.1 = qf :=
            (baseVertOf_halfVertexEquiv_symm_inl H' v).symm.trans (hy'_eq.symm ▸ hq_eq)
          exact hy'_ne (hy'_eq.symm.trans (congrArg (fun u ↦ (halfVertexEquiv H').symm (.inl u))
            (Subtype.ext hv_eq)))
        · have hy'_eq : (halfVertexEquiv H').symm (.inr (b, v)) = y' :=
            (halfVertexEquiv H').symm_apply_eq.mpr he.symm
          have hv_eq : v.1 = qf :=
            (baseVertOf_halfVertexEquiv_symm_inr H' b v).symm.trans (hy'_eq.symm ▸ hq_eq)
          exact v.2 (hv_eq.symm ▸ hqf_bdry)
    have hz_ne_other : vProj C false (baseVertOf H' y') ≠ dupBaseVertex C (.inr (!b_spec)) :=
      fun hz_eq ↦ by
        dsimp only [b_spec] at hz_eq
        by_cases hv : H.toCombinatorialDessin.IsSpecial (bdryVert H wv)
        · simp only [hv, decide_true, Bool.not_true, dupBaseVertex_inr_false,
            ← C.hu, hCwu] at hz_eq
          have hns : ¬ H.toCombinatorialDessin.IsSpecial (bdryVert H wu) :=
            fun hu_sp ↦ hConflict.mp hu_sp hv
          exact hns ((isSpecial_iff_baseVertOf H _).mpr (by simpa [← hz_eq] using hz_specH))
        · simp only [hv, decide_false, Bool.not_false, dupBaseVertex_inr_true,
            ← C.hv, hCwv] at hz_eq
          exact hv ((isSpecial_iff_baseVertOf H _).mpr (by simpa [← hz_eq] using hz_specH))
    have hzu : vProj C false (baseVertOf H' y') ≠ H.G.vertexOf C.e := by
      rw [← dupBaseVertex_inr_false C]
      cases hb : b_spec
      · rw [hb] at hz_ne_spec; exact hz_ne_spec
      · rw [hb] at hz_ne_other; exact hz_ne_other
    have hzv : vProj C false (baseVertOf H' y') ≠ H.G.vertexOf (H.G.edgeRev C.e) := by
      rw [← dupBaseVertex_inr_true C]
      cases hb : b_spec
      · rw [hb] at hz_ne_other; exact hz_ne_other
      · rw [hb] at hz_ne_spec; exact hz_ne_spec
    have hq_deg : H'.G.vertexDegree (baseVertOf H' y') =
        H.G.vertexDegree (vProj C false (baseVertOf H' y')) :=
      vertexDegree_split_of_ne C hzu hzv
    rcases he : halfVertexEquiv H' y' with v | ⟨b, v⟩
    · have hy'_eq : (halfVertexEquiv H').symm (.inl v) = y' :=
        (halfVertexEquiv H').symm_apply_eq.mpr he.symm
      have hvq : v.1 = baseVertOf H' y' := by
        rw [← hy'_eq, baseVertOf_halfVertexEquiv_symm_inl]
      obtain ⟨w, hw_mid, hzw⟩ := splitFalse_bdry_mem_mid C hCwu hCwv hsub_nodup hsub_chain
        (hvq ▸ v.2) hzu hzv
      have hw_J : bdryVert H w ∈ J.verts := by
        rw [← hmap, hws]; exact List.mem_map_of_mem (by
          simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hw_mid)))
      have hw_sp : H.toCombinatorialDessin.IsSpecial (bdryVert H w) :=
        (isSpecial_iff_baseVertOf H _).mpr (by simpa [← hzw] using hz_specH)
      have hd₀ := hSimple.2.2 (bdryVert H w) hw_sp (Or.inr hw_J)
      rw [vertexDegree_bdryVert, ← hzw] at hd₀
      have hd' : H'.toCombinatorialDessin.G.vertexDegree y' =
          2 * (H'.G.vertexDegree (baseVertOf H' y') - 1) := by
        rw [← hvq, ← hy'_eq]; exact vertexDegree_halfVertexEquiv_inl H' v
      rw [hq_deg, hd₀] at hd'; exact ⟨1, by omega⟩
    · have hy'_eq : (halfVertexEquiv H').symm (.inr (b, v)) = y' :=
        (halfVertexEquiv H').symm_apply_eq.mpr he.symm
      have hvq : v.1 = baseVertOf H' y' := by
        rw [← hy'_eq, baseVertOf_halfVertexEquiv_symm_inr]
      have hz_nb : ¬ IsBoundaryVertex H.G H.outerFace (vProj C false (baseVertOf H' y')) :=
        fun hzb ↦ v.2 (hvq.symm ▸ (isBoundaryVertex_split_iff C false _).mpr hzb)
      let y₀ : H.toCombinatorialDessin.G.Vertex :=
        (halfVertexEquiv H).symm (.inr (true, ⟨vProj C false (baseVertOf H' y'), hz_nb⟩))
      have hy₀_nreal : ¬ H.toCombinatorialDessin.IsRealVertex y₀ := by
        rw [isRealVertex_iff_isBoundaryVertex, baseVertOf_halfVertexEquiv_symm_inr]; exact hz_nb
      have hy₀_sp : H.toCombinatorialDessin.IsSpecial y₀ := by
        rw [isSpecial_iff_baseVertOf]; dsimp only [y₀]
        rw [baseVertOf_halfVertexEquiv_symm_inr]; exact hz_specH
      have hd₀ := hSimple.2.2 y₀ hy₀_sp (Or.inl hy₀_nreal)
      rw [vertexDegree_halfVertexEquiv_inr H true _] at hd₀
      have hd' : H'.toCombinatorialDessin.G.vertexDegree y' =
          H'.G.vertexDegree (baseVertOf H' y') := by
        rw [← hvq, ← hy'_eq]; exact vertexDegree_halfVertexEquiv_inr H' b v
      rw [hq_deg, hd₀] at hd'; exact ⟨1, by omega⟩
  have hbal := H'.toCombinatorialDessin.sum_half_vertexDegree_p_eq_q
  rcases hx'_spec with hx'_p | hx'_q
  · have hmem_p : x' ∈ H'.toCombinatorialDessin.labeledVertices .p :=
      (H'.toCombinatorialDessin.mem_labeledVertices_iff .p x').mpr hx'_p
    have hdvd_q : m ∣ ∑ y' ∈ H'.toCombinatorialDessin.labeledVertices .q,
        (H'.toCombinatorialDessin.G.vertexDegree y' / 2) :=
      dvd_sum fun y' hy' ↦ by
        have hq := (H'.toCombinatorialDessin.mem_labeledVertices_iff .q y').mp hy'
        exact hother_dvd y' (fun h ↦ by rw [h, hx'_p] at hq; cases hq) (Or.inr hq)
    have hdvd_er : m ∣ ∑ y' ∈ (H'.toCombinatorialDessin.labeledVertices .p).erase x',
        (H'.toCombinatorialDessin.G.vertexDegree y' / 2) :=
      dvd_sum fun y' hy' ↦ hother_dvd y' (mem_erase.mp hy').1
        (Or.inl ((H'.toCombinatorialDessin.mem_labeledVertices_iff .p y').mp
          (mem_erase.mp hy').2))
    rw [← add_sum_erase _ _ hmem_p] at hbal
    have hdvd_x : m ∣ (H'.toCombinatorialDessin.G.vertexDegree x' / 2) :=
      (Nat.dvd_add_iff_left hdvd_er).mpr (hbal ▸ hdvd_q)
    have := Nat.eq_zero_of_dvd_of_lt hdvd_x hx'_half.2; omega
  · have hmem_q : x' ∈ H'.toCombinatorialDessin.labeledVertices .q :=
      (H'.toCombinatorialDessin.mem_labeledVertices_iff .q x').mpr hx'_q
    have hdvd_p : m ∣ ∑ y' ∈ H'.toCombinatorialDessin.labeledVertices .p,
        (H'.toCombinatorialDessin.G.vertexDegree y' / 2) :=
      dvd_sum fun y' hy' ↦ by
        have hp := (H'.toCombinatorialDessin.mem_labeledVertices_iff .p y').mp hy'
        exact hother_dvd y' (fun h ↦ by rw [h, hx'_q] at hp; cases hp) (Or.inl hp)
    have hdvd_er : m ∣ ∑ y' ∈ (H'.toCombinatorialDessin.labeledVertices .q).erase x',
        (H'.toCombinatorialDessin.G.vertexDegree y' / 2) :=
      dvd_sum fun y' hy' ↦ hother_dvd y' (mem_erase.mp hy').1
        (Or.inr ((H'.toCombinatorialDessin.mem_labeledVertices_iff .q y').mp
          (mem_erase.mp hy').2))
    rw [← add_sum_erase _ _ hmem_q] at hbal
    have hdvd_x : m ∣ (H'.toCombinatorialDessin.G.vertexDegree x' / 2) :=
      (Nat.dvd_add_iff_left hdvd_er).mpr (hbal.symm ▸ hdvd_p)
    have := Nat.eq_zero_of_dvd_of_lt hdvd_x hx'_half.2; omega

theorem isSpecial_iff_half (H : HalfDessin.{0})
    (J : H.toCombinatorialDessin.RealInterval) (m : ℕ)
    (hSimple : H.toCombinatorialDessin.IsSimpleWrt J m)
    {α β : H.toCombinatorialDessin.G.Vertex} (hα : α ∈ J.verts) (hβ : β ∈ J.verts)
    (hN : H.toCombinatorialDessin.AreNeighbors α β) :
    H.toCombinatorialDessin.IsSpecial α ↔ H.toCombinatorialDessin.IsSpecial β := by
  by_contra hne
  have hconf : H.toCombinatorialDessin.IsSpecial α ↔ ¬ H.toCombinatorialDessin.IsSpecial β :=
    ⟨fun ha hb ↦ hne ⟨fun _ ↦ hb, fun _ ↦ ha⟩,
     fun hnb ↦ by by_contra hna; exact hne ⟨fun h ↦ absurd h hna, fun h ↦ absurd h hnb⟩⟩
  have hαβ : α ≠ β := fun h ↦ by
    subst h
    by_cases hs : H.toCombinatorialDessin.IsSpecial α
    · exact hconf.mp hs hs
    · exact hs (hconf.mpr hs)
  obtain ⟨hmap, _, _⟩ := intervalOuterDarts_spec H J
  obtain ⟨wu, hwu_mem, rfl⟩ := List.mem_map.mp (hmap.symm ▸ hα)
  obtain ⟨wv, hwv_mem, rfl⟩ := List.mem_map.mp (hmap.symm ▸ hβ)
  have hwu_ne : wu ≠ wv := fun h ↦ hαβ (congrArg (bdryVert H) h)
  rcases mem_two_split_list hwu_mem hwv_mem hwu_ne with
    ⟨p, mid, s, hws⟩ | ⟨p, mid, s, hws⟩
  · exact not_areNeighbors_special_conflict_ordered H J m hSimple hws hN hconf
  · exact not_areNeighbors_special_conflict_ordered H J m hSimple hws hN.symm
      ⟨fun hv hu ↦ (hconf.mp hu) hv, fun hnu ↦ by by_contra hnv; exact hnu (hconf.mpr hnv)⟩

end Papers.arxiv_2409_01651
