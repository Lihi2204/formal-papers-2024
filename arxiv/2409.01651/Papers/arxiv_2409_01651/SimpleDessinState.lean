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

public import Papers.arxiv_2409_01651.ContractRibbonGraph
public import Papers.arxiv_2409_01651.HalfDessinEquiv

/-!
# Half-Disk Dessin State, Boundary Geometry, and Schwarz-Double Readout

Defines the surgery state `ValidState`, boundary chains `NextBoundary` and `BoundaryInterval`,
weighted vertex counts `halfWeightedCount`, boundary/interior `HalfDessin` geometry lemmas, and
the Schwarz-double readout connecting `HalfDessin` to `CombinatorialDessin` (`arXiv:2409.01651v1`,
Section 3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

/-! ### 1. Symmetry of `DessinIso` -/

/-- Inverse of a combinatorial dessin isomorphism. -/
def dessinIsoSymm {Γ₁ Γ₂ : CombinatorialDessin.{0}}
    (e : CombinatorialDessin.DessinIso Γ₁ Γ₂) : CombinatorialDessin.DessinIso Γ₂ Γ₁ where
  iso := e.iso.symm
  map_conjD d := e.iso.dart.injective <| by
    rw [RibbonGraph.Iso.symm_dart_apply, e.map_conjD, e.iso.dart.apply_symm_apply,
      RibbonGraph.Iso.symm_dart_apply, e.iso.dart.apply_symm_apply]
  map_inUpper d := by
    rw [RibbonGraph.Iso.symm_dart_apply]
    have h := e.map_inUpper (e.iso.dart.symm d)
    rwa [e.iso.dart.apply_symm_apply, eq_comm] at h
  map_isFwd d := by
    rw [RibbonGraph.Iso.symm_dart_apply]
    have h := e.map_isFwd (e.iso.dart.symm d)
    rwa [e.iso.dart.apply_symm_apply, eq_comm] at h
  map_label v := by
    obtain ⟨d, rfl⟩ := Γ₂.G.vertexOf_surjective v
    have hv : e.iso.symm.vertexEquiv (Γ₂.G.vertexOf d) =
        Γ₁.G.vertexOf (e.iso.dart.symm d) := by
      simp [RibbonGraph.Iso.symm_dart_apply]
    rw [hv, ← e.map_label, e.iso.vertexEquiv_vertexOf, e.iso.dart.apply_symm_apply]
  map_edgeType d := by
    rw [RibbonGraph.Iso.symm_dart_apply]
    have h := e.map_edgeType (e.iso.dart.symm d)
    rwa [e.iso.dart.apply_symm_apply, eq_comm] at h

@[simp] theorem dessinIsoSymm_iso {Γ₁ Γ₂ : CombinatorialDessin.{0}}
    (e : CombinatorialDessin.DessinIso Γ₁ Γ₂) : (dessinIsoSymm e).iso = e.iso.symm := by
  rfl

/-! ### 2. Boundary and Interior Geometry of `HalfDessin` -/

/-- A vertex of a half-disk dessin `H` is **special** if it is labeled `p` or `q`. -/
def HalfDessin.IsSpecial (H : HalfDessin.{0}) (v : H.G.Vertex) : Prop :=
  H.label v = some .p ∨ H.label v = some .q

theorem HalfDessin.IsSpecial_def (H : HalfDessin.{0}) (v : H.G.Vertex) :
    H.IsSpecial v ↔ H.label v = some .p ∨ H.label v = some .q := Iff.rfl

/-- Canonical outer-face dart incident to a boundary vertex `v` of `H`. -/
noncomputable def bdryDart (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) : H.G.D := hv.choose

theorem bdryDart_faceOf (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    H.G.faceOf (bdryDart H hv) = H.outerFace := hv.choose_spec.1

theorem bdryDart_vertexOf (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    H.G.vertexOf (bdryDart H hv) = v := hv.choose_spec.2

theorem eq_bdryDart_iff (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) {d : H.G.D} (hdv : H.G.vertexOf d = v) :
    d = bdryDart H hv ↔ H.G.faceOf d = H.outerFace :=
  ⟨fun h ↦ h ▸ bdryDart_faceOf H hv, fun hdf ↦ H.outerFace_simple d (bdryDart H hv) hdf
    (bdryDart_faceOf H hv) (hdv.trans (bdryDart_vertexOf H hv).symm)⟩

theorem bdry_rot_out (H : HalfDessin.{0}) {w : H.G.D} (hw : H.G.faceOf w = H.outerFace) :
    H.G.faceOf (H.G.edgeRev (H.G.rot w)) = H.outerFace ∧
      H.G.faceOf (H.G.rot w) ≠ H.outerFace := by
  have h1 : H.G.faceOf (H.G.edgeRev (H.G.rot w)) = H.outerFace := by
    rw [← facePerm_inv_M]
    have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ w)
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs
    exact hs.symm.trans hw
  have h2 := H.outerFace_edgeRev_ne _ h1
  rw [H.G.edgeRev_apply_apply] at h2
  exact ⟨h1, h2⟩

theorem eq_rot_bdryDart_iff (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) {d : H.G.D} (hdv : H.G.vertexOf d = v) :
    d = H.G.rot (bdryDart H hv) ↔ H.G.faceOf (H.G.edgeRev d) = H.outerFace := by
  refine ⟨fun h ↦ h ▸ (bdry_rot_out H (bdryDart_faceOf H hv)).1, fun hre ↦ ?_⟩
  have hfp : H.G.facePerm (H.G.edgeRev d) = H.G.rot⁻¹ d := by
    rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, H.G.edgeRev_apply_apply]
  have hvo : H.G.vertexOf (H.G.rot⁻¹ d) = v := by
    have hr := H.G.vertexOf_rot (H.G.rot⁻¹ d)
    rw [Perm.inv_def, H.G.rot.apply_symm_apply] at hr
    exact hr.symm.trans hdv
  rw [← (eq_bdryDart_iff H hv hvo).mpr (by rw [← hfp, H.G.faceOf_facePerm]; exact hre),
    Perm.inv_def, H.G.rot.apply_symm_apply]

theorem two_le_vertexDegree_of_bdry (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) : 2 ≤ H.G.vertexDegree v := by
  let w := bdryDart H hv
  have hne : H.G.rot w ≠ w := fun h ↦
    (bdry_rot_out H (bdryDart_faceOf H hv)).2 (h ▸ bdryDart_faceOf H hv)
  rw [H.G.vertexDegree_def]
  refine (card_pair hne.symm) ▸ card_le_card fun x hx ↦ ?_
  rcases mem_insert.mp hx with rfl | hx'
  · exact mem_filter.mpr ⟨mem_univ _, bdryDart_vertexOf H hv⟩
  · rw [mem_singleton.mp hx']
    exact mem_filter.mpr ⟨mem_univ _, (H.G.vertexOf_rot w).trans (bdryDart_vertexOf H hv)⟩

theorem three_le_vertexDegree_of_bdry_strict_inner (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) {z : H.G.D} (hzv : H.G.vertexOf z = v)
    (hz1 : H.G.faceOf z ≠ H.outerFace) (hz2 : H.G.faceOf (H.G.edgeRev z) ≠ H.outerFace) :
    3 ≤ H.G.vertexDegree v := by
  let w := bdryDart H hv
  have hzw : z ≠ w := fun h ↦ hz1 (h ▸ bdryDart_faceOf H hv)
  have hzrw : z ≠ H.G.rot w := fun h ↦ hz2 ((eq_rot_bdryDart_iff H hv hzv).mp h)
  have hne : H.G.rot w ≠ w := fun h ↦
    (bdry_rot_out H (bdryDart_faceOf H hv)).2 (h ▸ bdryDart_faceOf H hv)
  have hc : ({z, w, H.G.rot w} : Finset H.G.D).card = 3 := by
    rw [card_insert_of_notMem (by simp [hzw, hzrw]), card_pair hne.symm]
  rw [H.G.vertexDegree_def]
  refine hc ▸ card_le_card fun x hx ↦ ?_
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_filter.mpr ⟨mem_univ _, hzv⟩
  · exact mem_filter.mpr ⟨mem_univ _, bdryDart_vertexOf H hv⟩
  · exact mem_filter.mpr ⟨mem_univ _, (H.G.vertexOf_rot w).trans (bdryDart_vertexOf H hv)⟩

theorem interior_dart_faces_ne (H : HalfDessin.{0}) {d : H.G.D}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf d)) :
    H.G.faceOf d ≠ H.outerFace ∧ H.G.faceOf (H.G.edgeRev d) ≠ H.outerFace :=
  ⟨fun hf ↦ hnb ⟨d, hf, rfl⟩, fun hf ↦ hnb ⟨H.G.rot⁻¹ d, by
    have hfp : H.G.facePerm (H.G.edgeRev d) = H.G.rot⁻¹ d := by
      rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, H.G.edgeRev_apply_apply]
    rw [← hfp, H.G.faceOf_facePerm]
    exact hf, by
    have hr := H.G.vertexOf_rot (H.G.rot⁻¹ d)
    rw [Perm.inv_def, H.G.rot.apply_symm_apply] at hr
    exact hr.symm⟩⟩

theorem isFwd_rot_of_faceOf_edgeRev_rot_ne (H : HalfDessin.{0}) {d : H.G.D}
    (h : H.G.faceOf (H.G.edgeRev (H.G.rot d)) ≠ H.outerFace) :
    H.isFwd (H.G.rot d) = !H.isFwd d := by
  have hfp : H.G.facePerm (H.G.edgeRev (H.G.rot d)) = d := by
    rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, H.G.edgeRev_apply_apply,
      Perm.inv_def, H.G.rot.symm_apply_apply]
  have hcons := H.innerFaceConsistent_isFwd.2 (H.G.edgeRev (H.G.rot d)) (by simpa using h)
  rw [hfp, H.innerFaceConsistent_isFwd.1] at hcons
  cases h1 : H.isFwd (H.G.rot d) <;> cases h2 : H.isFwd d <;> simp_all

theorem isFwd_rot_of_interior (H : HalfDessin.{0}) {d : H.G.D}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf d)) :
    H.isFwd (H.G.rot d) = !H.isFwd d :=
  isFwd_rot_of_faceOf_edgeRev_rot_ne H (interior_dart_faces_ne H (by rwa [H.G.vertexOf_rot])).2

theorem even_and_two_le_of_interior (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace v) :
    Even (H.G.vertexDegree v) ∧ 2 ≤ H.G.vertexDegree v := by
  obtain ⟨eV, _, _, hdeg_int, _⟩ :=
    doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple
  have hev := H.toCombinatorialDessin.even_vertexDegree (eV.symm (Sum.inr (true, ⟨v, hnb⟩)))
  change Even ((doubleRibbonGraph H.G H.outerFace).vertexDegree _) at hev
  rw [hdeg_int true ⟨v, hnb⟩] at hev
  obtain ⟨k, hk⟩ := hev
  have hpos := H.G.vertexDegree_pos v
  exact ⟨⟨k, hk⟩, by rw [hk] at hpos ⊢; omega⟩

theorem edgeType_eq_of_label_none (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hL : H.label v = none) {d₁ d₂ : H.G.D}
    (hd₁ : H.G.vertexOf d₁ = v) (hd₂ : H.G.vertexOf d₂ = v) :
    H.edgeType d₁ = H.edgeType d₂ := by
  by_cases hbv : IsBoundaryVertex H.G H.outerFace v
  · let w := bdryDart H hbv
    have hwv : H.G.vertexOf w = v := bdryDart_vertexOf H hbv
    have hpow : ∀ j, 1 ≤ j → j ≤ H.G.vertexDegree v →
        H.edgeType ((H.G.rot ^ j) w) = H.edgeType (H.G.rot w) := by
      intro j hj1 hjd
      induction j with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ n =>
          have hv' : H.G.vertexOf ((H.G.rot ^ (n + 1)) w) = v :=
            (H.G.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)).trans hwv
          have hnf : H.G.faceOf ((H.G.rot ^ (n + 1)) w) ≠ H.outerFace := fun hf ↦
            pow_rot_ne_of_lt_deg H.G w (i := n + 1) (j := 0) (by rw [hwv]; omega)
              (by rw [hwv]; omega) (by omega) ((eq_bdryDart_iff H hbv hv').mpr hf)
          rw [pow_succ', Perm.mul_apply, H.edgeType_unlabeled _ (hv'.symm ▸ hL) hnf]
          exact ih (by omega) (by omega)
    have hall (d : H.G.D) (hdv : H.G.vertexOf d = v) :
        H.edgeType d = H.edgeType (H.G.rot w) := by
      obtain ⟨i, hi⟩ := (H.G.vertexCycleEquiv w).surjective ⟨d, hdv.trans hwv.symm⟩
      have hd_eq : d = (H.G.rot ^ i.1) w :=
        (congrArg Subtype.val hi).symm.trans (H.G.vertexCycleEquiv_apply_val w i)
      rw [hd_eq]
      by_cases hj0 : i.1 = 0
      · rw [hj0, pow_zero, Perm.one_apply]
        have htop := hpow (H.G.vertexDegree v)
          (by have := two_le_vertexDegree_of_bdry H hbv; omega) le_rfl
        rwa [← hwv, H.G.rot_pow_vertexDegree] at htop
      · exact hpow i.1 (by omega)
          (by have := i.2; have := congrArg H.G.vertexDegree hwv; omega)
    exact (hall d₁ hd₁).trans (hall d₂ hd₂).symm
  · let g (x : H.G.D) : ZMod 3 := if H.G.vertexOf x = v then H.edgeType x else H.edgeType d₁
    have hgr (x : H.G.D) : g (H.G.rot x) = g x := by
      dsimp only [g]
      rw [H.G.vertexOf_rot]
      split_ifs with hx
      · exact H.edgeType_unlabeled x (hx.symm ▸ hL) (interior_dart_faces_ne H (hx.symm ▸ hbv)).1
      · rfl
    simpa [g, hd₁, hd₂] using
      eq_of_sameCycle hgr (H.G.vertexOf_eq_vertexOf_iff.mp (hd₁.trans hd₂.symm))

/-! ### 3. Boundary Intervals, Weighted Counts, and `ValidState` -/

/-- Eastward step relation along the boundary `H.outerFace` of `H`. -/
def NextBoundary (H : HalfDessin.{0}) (u v : H.G.Vertex) : Prop :=
  ∃ w : H.G.D, H.G.faceOf w = H.outerFace ∧ H.G.vertexOf (H.G.edgeRev w) = u ∧ H.G.vertexOf w = v

theorem NextBoundary_def (H : HalfDessin.{0}) (u v : H.G.Vertex) :
    NextBoundary H u v ↔
      ∃ w : H.G.D, H.G.faceOf w = H.outerFace ∧
        H.G.vertexOf (H.G.edgeRev w) = u ∧ H.G.vertexOf w = v := Iff.rfl

theorem NextBoundary_iff_nextBoundaryRG (H : HalfDessin.{0}) (u v : H.G.Vertex) :
    NextBoundary H u v ↔ NextBoundaryRG H.G H.outerFace u v := by
  rw [NextBoundary_def, NextBoundaryRG_def]

/-- A strict open interval along the boundary of `H` represented by an ordered chain of boundary
vertices without repetition. -/
structure BoundaryInterval (H : HalfDessin.{0}) where
  /-- Ordered list of boundary vertices inside the interval. -/
  verts : List H.G.Vertex
  /-- Every vertex in `verts` is incident to `H.outerFace`. -/
  all_bdry : ∀ v ∈ verts, IsBoundaryVertex H.G H.outerFace v
  /-- Vertices in `verts` are distinct. -/
  nodup : verts.Nodup
  /-- Consecutive vertices are joined by eastward boundary edges. -/
  isChain : verts.IsChain (NextBoundary H)

@[ext] theorem BoundaryInterval.ext {H : HalfDessin.{0}} {JB₁ JB₂ : BoundaryInterval H}
    (h : JB₁.verts = JB₂.verts) : JB₁ = JB₂ := by
  cases JB₁; cases JB₂; cases h; rfl

/-- Finite set of `r`-labeled vertices inside a boundary interval `JB`. -/
def BoundaryInterval.rSet {H : HalfDessin.{0}} (JB : BoundaryInterval H) : Finset H.G.Vertex :=
  JB.verts.toFinset.filter fun v ↦ H.label v = some .r

theorem BoundaryInterval.rSet_def {H : HalfDessin.{0}} (JB : BoundaryInterval H) :
    JB.rSet = JB.verts.toFinset.filter fun v ↦ H.label v = some .r := by
  unfold BoundaryInterval.rSet; rfl

@[simp] theorem BoundaryInterval.mem_rSet_iff {H : HalfDessin.{0}} (JB : BoundaryInterval H)
    (v : H.G.Vertex) : v ∈ JB.rSet ↔ v ∈ JB.verts ∧ H.label v = some .r := by
  simp [BoundaryInterval.rSet_def]

/-- Number of `r`-labeled vertices in `JB`. -/
def BoundaryInterval.rCount {H : HalfDessin.{0}} (JB : BoundaryInterval H) : ℕ :=
  JB.rSet.card

theorem BoundaryInterval.rCount_def {H : HalfDessin.{0}} (JB : BoundaryInterval H) :
    JB.rCount = JB.rSet.card := by
  unfold BoundaryInterval.rCount; rfl

/-- Doubled sum of boundary `r`-vertex degrees `2 * (deg_H v - 1)` in `JB`. -/
def BoundaryInterval.rDegSum {H : HalfDessin.{0}} (JB : BoundaryInterval H) : ℕ :=
  ∑ v ∈ JB.rSet, 2 * (H.G.vertexDegree v - 1)

theorem BoundaryInterval.rDegSum_def {H : HalfDessin.{0}} (JB : BoundaryInterval H) :
    JB.rDegSum = ∑ v ∈ JB.rSet, 2 * (H.G.vertexDegree v - 1) := by
  unfold BoundaryInterval.rDegSum; rfl

/-- Per-vertex contribution to `halfWeightedCount` on `H`. -/
noncomputable def halfVertexWeight (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) (v : H.G.Vertex) : ℕ :=
  if H.label v = some L then
    @ite _ (IsBoundaryVertex H.G H.outerFace v) (Classical.propDecidable _)
      (if v ∈ excB then 1 else (H.G.vertexDegree v - 1) / m)
      (2 * (H.G.vertexDegree v / (2 * m)))
  else 0

theorem halfVertexWeight_of_ne (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) {v : H.G.Vertex} (hv : H.label v ≠ some L) :
    halfVertexWeight H excB m L v = 0 := by
  dsimp only [halfVertexWeight]; simp [hv]

theorem halfVertexWeight_bdry_mem (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) {v : H.G.Vertex} (hv : H.label v = some L)
    (hb : IsBoundaryVertex H.G H.outerFace v) (he : v ∈ excB) :
    halfVertexWeight H excB m L v = 1 := by
  dsimp only [halfVertexWeight]; simp [hv, hb, he]

theorem halfVertexWeight_bdry_notMem (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) {v : H.G.Vertex} (hv : H.label v = some L)
    (hb : IsBoundaryVertex H.G H.outerFace v) (he : v ∉ excB) :
    halfVertexWeight H excB m L v = (H.G.vertexDegree v - 1) / m := by
  dsimp only [halfVertexWeight]; simp [hv, hb, he]

theorem halfVertexWeight_int (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) {v : H.G.Vertex} (hv : H.label v = some L)
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace v) :
    halfVertexWeight H excB m L v = 2 * (H.G.vertexDegree v / (2 * m)) := by
  dsimp only [halfVertexWeight]; simp [hv, hnb]

/-- Multiplicity-weighted count of `L`-labeled vertices of `H` relative to `excB`. -/
noncomputable def halfWeightedCount (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) : ℕ :=
  ∑ v : H.G.Vertex, halfVertexWeight H excB m L v

theorem halfWeightedCount_def (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) :
    halfWeightedCount H excB m L =
      ∑ v : H.G.Vertex,
        if H.label v = some L then
          @ite _ (IsBoundaryVertex H.G H.outerFace v) (Classical.propDecidable _)
            (if v ∈ excB then 1 else (H.G.vertexDegree v - 1) / m)
            (2 * (H.G.vertexDegree v / (2 * m)))
        else 0 := by
  unfold halfWeightedCount halfVertexWeight; rfl

theorem halfWeightedCount_eq_sum_halfVertexWeight (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (L : DessinLabel) :
    halfWeightedCount H excB m L = ∑ v : H.G.Vertex, halfVertexWeight H excB m L v := by
  unfold halfWeightedCount; rfl

/-- Intermediate surgery state on a half-disk dessin `H` with boundary interval `JB` and
exceptional boundary special vertices `excB`. -/
structure ValidState (m : ℕ) where
  /-- Current upper half-disk dessin. -/
  H : HalfDessin.{0}
  /-- Boundary interval corresponding to `]0, 1[`. -/
  JB : BoundaryInterval H
  /-- Exceptional special boundary vertices outside `JB`. -/
  excB : Finset H.G.Vertex
  /-- Positivity of multiplicity parameter `m`. -/
  hm : 0 < m
  /-- Every exceptional vertex is special, boundary, and outside `JB`. -/
  hexc : ∀ v ∈ excB, H.IsSpecial v ∧ IsBoundaryVertex H.G H.outerFace v ∧ v ∉ JB.verts
  /-- Divisibility of `deg_H v - 1` by `m` at non-exceptional special boundary vertices. -/
  hdvd_bdry : ∀ v, IsBoundaryVertex H.G H.outerFace v → H.IsSpecial v → v ∉ excB →
    m ∣ H.G.vertexDegree v - 1
  /-- Divisibility of `deg_H v` by `2 * m` at special interior vertices. -/
  hdvd_int : ∀ v, ¬ IsBoundaryVertex H.G H.outerFace v → H.IsSpecial v →
    2 * m ∣ H.G.vertexDegree v

/-- Preorder invariant preserved by Type (I) and Type (II) surgery steps. -/
def ValidState.StepRel {m : ℕ} (S S' : ValidState m) : Prop :=
  S.JB.rCount ≤ S'.JB.rCount ∧ S.JB.rDegSum ≤ S'.JB.rDegSum ∧
  halfWeightedCount S'.H S'.excB m .p = halfWeightedCount S.H S.excB m .p ∧
  halfWeightedCount S'.H S'.excB m .q = halfWeightedCount S.H S.excB m .q

theorem ValidState.StepRel_def {m : ℕ} (S S' : ValidState m) :
    S.StepRel S' ↔
      S.JB.rCount ≤ S'.JB.rCount ∧ S.JB.rDegSum ≤ S'.JB.rDegSum ∧
      halfWeightedCount S'.H S'.excB m .p = halfWeightedCount S.H S.excB m .p ∧
      halfWeightedCount S'.H S'.excB m .q = halfWeightedCount S.H S.excB m .q := Iff.rfl

theorem ValidState.StepRel.refl {m : ℕ} (S : ValidState m) : S.StepRel S :=
  ⟨le_rfl, le_rfl, rfl, rfl⟩

theorem ValidState.StepRel.trans {m : ℕ} {S₁ S₂ S₃ : ValidState m}
    (h12 : S₁.StepRel S₂) (h23 : S₂.StepRel S₃) : S₁.StepRel S₃ :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h23.2.2.1.trans h12.2.2.1, h23.2.2.2.trans h12.2.2.2⟩

/-! ### 4. Schwarz-Double Vertex Equivalence and Interval Readout -/

/-- Equivalence decomposing vertices of `H.toCombinatorialDessin` into boundary vertices and
conjugate pairs of interior vertices. -/
noncomputable def doubleVertEquiv (H : HalfDessin.{0}) :
    H.toCombinatorialDessin.G.Vertex ≃
      {v : H.G.Vertex // IsBoundaryVertex H.G H.outerFace v} ⊕
        (Bool × {v : H.G.Vertex // ¬ IsBoundaryVertex H.G H.outerFace v}) :=
  (doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple).choose

/-- Real vertex of `H.toCombinatorialDessin` corresponding to a boundary vertex `v` of `H`. -/
noncomputable def inlV (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) : H.toCombinatorialDessin.G.Vertex :=
  (doubleVertEquiv H).symm (Sum.inl ⟨v, hv⟩)

/-- Interior vertex of `H.toCombinatorialDessin` on hemisphere `b` corresponding to an interior
vertex `v` of `H`. -/
noncomputable def inrV (H : HalfDessin.{0}) (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v) : H.toCombinatorialDessin.G.Vertex :=
  (doubleVertEquiv H).symm (Sum.inr (b, ⟨v, hv⟩))

theorem inlV_def (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    inlV H hv = (doubleVertEquiv H).symm (Sum.inl ⟨v, hv⟩) := by
  unfold inlV; rfl

theorem inrV_def (H : HalfDessin.{0}) (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v) :
    inrV H b hv = (doubleVertEquiv H).symm (Sum.inr (b, ⟨v, hv⟩)) := by
  unfold inrV; rfl

theorem doubleVertEquiv_inlV (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    doubleVertEquiv H (inlV H hv) = Sum.inl ⟨v, hv⟩ :=
  (doubleVertEquiv H).apply_symm_apply _

theorem doubleVertEquiv_inrV (H : HalfDessin.{0}) (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v) :
    doubleVertEquiv H (inrV H b hv) = Sum.inr (b, ⟨v, hv⟩) :=
  (doubleVertEquiv H).apply_symm_apply _

theorem eq_inlV_of_doubleVertEquiv {H : HalfDessin.{0}}
    {u : H.toCombinatorialDessin.G.Vertex} {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v)
    (hx : doubleVertEquiv H u = Sum.inl ⟨v, hv⟩) : u = inlV H hv :=
  (doubleVertEquiv H).injective (by rw [hx, doubleVertEquiv_inlV])

theorem eq_inrV_of_doubleVertEquiv {H : HalfDessin.{0}}
    {u : H.toCombinatorialDessin.G.Vertex} (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v)
    (hx : doubleVertEquiv H u = Sum.inr (b, ⟨v, hv⟩)) : u = inrV H b hv :=
  (doubleVertEquiv H).injective (by rw [hx, doubleVertEquiv_inrV])

theorem inlV_inj {H : HalfDessin.{0}} {v₁ v₂ : H.G.Vertex}
    {h₁ : IsBoundaryVertex H.G H.outerFace v₁} {h₂ : IsBoundaryVertex H.G H.outerFace v₂}
    (h : inlV H h₁ = inlV H h₂) : v₁ = v₂ :=
  congrArg Subtype.val (Sum.inl.inj ((doubleVertEquiv H).symm.injective h))

theorem inlV_congr {H : HalfDessin.{0}} {v₁ v₂ : H.G.Vertex}
    (h₁ : IsBoundaryVertex H.G H.outerFace v₁) (h₂ : IsBoundaryVertex H.G H.outerFace v₂)
    (heq : v₁ = v₂) : inlV H h₁ = inlV H h₂ := by
  subst heq; rfl

theorem inlV_ne_inrV {H : HalfDessin.{0}} {v₁ v₂ : H.G.Vertex}
    (h₁ : IsBoundaryVertex H.G H.outerFace v₁) (b : Bool)
    (h₂ : ¬ IsBoundaryVertex H.G H.outerFace v₂) :
    inlV H h₁ ≠ inrV H b h₂ := by
  unfold inlV inrV
  exact fun h ↦ Sum.inl_ne_inr ((doubleVertEquiv H).symm.injective h)

theorem doubleVertEquiv_apply_inl (H : HalfDessin.{0}) (p : H.toCombinatorialDessin.G.D)
    (hv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)) :
    H.toCombinatorialDessin.G.vertexOf p = inlV H hv :=
  (doubleVertEquiv H).injective <| by
    rw [doubleVertEquiv_inlV]
    exact ((doubleVertexEquiv_and_count H.G H.outerFace
      H.outerFace_edgeRev_ne H.outerFace_simple).choose_spec.1 p).1 hv

theorem doubleVertEquiv_apply_inr (H : HalfDessin.{0}) (p : H.toCombinatorialDessin.G.D)
    (hv : ¬ IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)) :
    H.toCombinatorialDessin.G.vertexOf p = inrV H p.1 hv :=
  (doubleVertEquiv H).injective <| by
    rw [doubleVertEquiv_inrV]
    exact ((doubleVertexEquiv_and_count H.G H.outerFace
      H.outerFace_edgeRev_ne H.outerFace_simple).choose_spec.1 p).2 hv

theorem deg_inlV (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    H.toCombinatorialDessin.G.vertexDegree (inlV H hv) = 2 * (H.G.vertexDegree v - 1) :=
  (doubleVertexEquiv_and_count H.G H.outerFace
    H.outerFace_edgeRev_ne H.outerFace_simple).choose_spec.2.1 ⟨v, hv⟩

theorem deg_inrV (H : HalfDessin.{0}) (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v) :
    H.toCombinatorialDessin.G.vertexDegree (inrV H b hv) = H.G.vertexDegree v :=
  (doubleVertexEquiv_and_count H.G H.outerFace
    H.outerFace_edgeRev_ne H.outerFace_simple).choose_spec.2.2.1 b ⟨v, hv⟩

theorem label_inlV (H : HalfDessin.{0}) {v : H.G.Vertex}
    (hv : IsBoundaryVertex H.G H.outerFace v) :
    H.toCombinatorialDessin.label (inlV H hv) = H.label v := by
  obtain ⟨p, hp⟩ := H.toCombinatorialDessin.G.vertexOf_surjective (inlV H hv)
  rw [← hp]; change H.label (doubleBaseVertex H.G H.outerFace p) = H.label v
  by_cases hbv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)
  · exact congrArg H.label (inlV_inj ((doubleVertEquiv_apply_inl H p hbv).symm.trans hp))
  · exact absurd ((doubleVertEquiv H).symm.injective
      ((doubleVertEquiv_apply_inr H p hbv).symm.trans hp)) Sum.inr_ne_inl

theorem label_inrV (H : HalfDessin.{0}) (b : Bool) {v : H.G.Vertex}
    (hv : ¬ IsBoundaryVertex H.G H.outerFace v) :
    H.toCombinatorialDessin.label (inrV H b hv) = H.label v := by
  obtain ⟨p, hp⟩ := H.toCombinatorialDessin.G.vertexOf_surjective (inrV H b hv)
  rw [← hp]; change H.label (doubleBaseVertex H.G H.outerFace p) = H.label v
  by_cases hbv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace p)
  · exact absurd ((doubleVertEquiv H).symm.injective
      ((doubleVertEquiv_apply_inl H p hbv).symm.trans hp)) Sum.inl_ne_inr
  · exact congrArg H.label (congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj
      ((doubleVertEquiv H).symm.injective
        ((doubleVertEquiv_apply_inr H p hbv).symm.trans hp)))).2)

theorem double_isRealVertex_iff (H : HalfDessin.{0})
    (u : H.toCombinatorialDessin.G.Vertex) :
    H.toCombinatorialDessin.IsRealVertex u ↔
      ∃ (v : H.G.Vertex) (hv : IsBoundaryVertex H.G H.outerFace v), u = inlV H hv := by
  rw [CombinatorialDessin.IsRealVertex_def]
  constructor
  · rintro ⟨⟨b, d⟩, hc, rfl⟩
    have hout : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace := by
      by_contra hcon
      change doubleConjD H.G H.outerFace (b, d) = (b, d) at hc
      rw [doubleConjD_of_ne H.G H.outerFace hcon] at hc
      cases b <;> simp at hc
    have hbv : IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace (b, d)) := by
      cases b
      · rw [doubleBaseVertex_false]
        exact ⟨H.G.edgeRev d.1, hout, rfl⟩
      · rw [doubleBaseVertex_true]
        refine ⟨H.G.facePerm (H.G.edgeRev d.1), (H.G.faceOf_facePerm _).trans hout, ?_⟩
        rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, H.G.edgeRev_apply_apply]
        have hr := H.G.vertexOf_rot (H.G.rot⁻¹ d.1)
        rw [Perm.inv_def, H.G.rot.apply_symm_apply] at hr
        exact hr.symm
    exact ⟨_, hbv, doubleVertEquiv_apply_inl H (b, d) hbv⟩
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    let p : H.toCombinatorialDessin.G.D := (false, ⟨H.G.edgeRev w, H.outerFace_edgeRev_ne w hw⟩)
    have hbw : doubleBaseVertex H.G H.outerFace p = H.G.vertexOf w := by
      dsimp only [p]; rw [doubleBaseVertex_false, H.G.edgeRev_apply_apply]
    refine ⟨p, doubleConjD_of_eq H.G H.outerFace (by rw [H.G.edgeRev_apply_apply]; exact hw), ?_⟩
    rw [doubleVertEquiv_apply_inl H p (hbw.symm ▸ ⟨w, hw, rfl⟩)]
    exact congrArg (doubleVertEquiv H).symm (congrArg Sum.inl (Subtype.ext hbw))

theorem double_nextRealVertex_iff (H : HalfDessin.{0}) {v₁ v₂ : H.G.Vertex}
    (h₁ : IsBoundaryVertex H.G H.outerFace v₁) (h₂ : IsBoundaryVertex H.G H.outerFace v₂) :
    H.toCombinatorialDessin.NextRealVertex (inlV H h₁) (inlV H h₂) ↔ NextBoundary H v₁ v₂ := by
  rw [CombinatorialDessin.NextRealVertex_def, NextBoundary_def]
  constructor
  · rintro ⟨⟨b, d⟩, hc, hb, hu, hv⟩
    rw [HalfDessin.toCombinatorialDessin_inUpper] at hb
    subst hb
    have hout : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace := by
      by_contra hcon
      change doubleConjD H.G H.outerFace (true, d) = (true, d) at hc
      rw [doubleConjD_of_ne H.G H.outerFace hcon] at hc
      exact Bool.false_ne_true (congrArg Prod.fst hc)
    refine ⟨H.G.edgeRev d.1, hout, ?_, ?_⟩
    · rw [H.G.edgeRev_apply_apply]
      have hbv :
          IsBoundaryVertex H.G H.outerFace (doubleBaseVertex H.G H.outerFace (true, d)) := by
        by_contra hnb
        exact Sum.inl_ne_inr ((doubleVertEquiv H).symm.injective
          (hu.symm.trans (doubleVertEquiv_apply_inr H (true, d) hnb)))
      have hsub := inlV_inj ((doubleVertEquiv_apply_inl H (true, d) hbv).symm.trans hu)
      rwa [doubleBaseVertex_true] at hsub
    · have hrev : H.toCombinatorialDessin.G.edgeRev (true, d) = (false, d) :=
        doubleEdgeRev_of_eq H.G H.outerFace hout
      change H.toCombinatorialDessin.G.vertexOf (H.toCombinatorialDessin.G.edgeRev _) = _ at hv
      rw [hrev] at hv
      have hsub := inlV_inj
        ((doubleVertEquiv_apply_inl H (false, d) ⟨H.G.edgeRev d.1, hout, rfl⟩).symm.trans hv)
      rwa [doubleBaseVertex_false] at hsub
  · rintro ⟨w, hw, hwu, hwv⟩
    let d : InnerDart H.G H.outerFace := ⟨H.G.edgeRev w, H.outerFace_edgeRev_ne w hw⟩
    have hout : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace := by
      dsimp only [d]; rw [H.G.edgeRev_apply_apply]; exact hw
    have hbw1 : doubleBaseVertex H.G H.outerFace (true, d) = v₁ := by
      rw [doubleBaseVertex_true]; exact hwu
    have hbw2 : doubleBaseVertex H.G H.outerFace (false, d) = v₂ := by
      rw [doubleBaseVertex_false]; dsimp only [d]; rw [H.G.edgeRev_apply_apply]; exact hwv
    refine ⟨(true, d), doubleConjD_of_eq H.G H.outerFace hout, rfl, ?_, ?_⟩
    · rw [doubleVertEquiv_apply_inl H (true, d) (hbw1.symm ▸ h₁)]
      exact congrArg (doubleVertEquiv H).symm (congrArg Sum.inl (Subtype.ext hbw1))
    · let pf : H.toCombinatorialDessin.G.D := (false, d)
      rw [show H.toCombinatorialDessin.G.edgeRev (true, d) = pf from
        doubleEdgeRev_of_eq H.G H.outerFace hout, doubleVertEquiv_apply_inl H pf (hbw2.symm ▸ h₂)]
      exact congrArg (doubleVertEquiv H).symm (congrArg Sum.inl (Subtype.ext hbw2))

theorem isChain_of_map {α β : Type*} {R : β → β → Prop} (f : α → β) :
    ∀ {l : List α}, (l.map f).IsChain R → l.IsChain (fun a b ↦ R (f a) (f b))
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, .cons_cons hr hrest => .cons_cons hr (isChain_of_map f hrest)

/-- Lift a boundary interval of `H` to a real open interval of `H.toCombinatorialDessin`. -/
noncomputable def BoundaryInterval.toRealInterval {H : HalfDessin.{0}}
    (JB : BoundaryInterval H) : H.toCombinatorialDessin.RealInterval where
  verts := JB.verts.attach.map fun x ↦ inlV H (JB.all_bdry x.1 x.2)
  all_real u hu := by
    rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
    exact (double_isRealVertex_iff H _).mpr ⟨x.1, JB.all_bdry x.1 x.2, rfl⟩
  nodup := JB.nodup.attach.map fun _ _ h ↦ Subtype.ext (inlV_inj h)
  isChain := List.isChain_map_of_isChain _ (fun _ _ h ↦ (double_nextRealVertex_iff H _ _).mpr h)
    (isChain_of_map Subtype.val (by rw [List.attach_map_subtype_val]; exact JB.isChain))

@[simp] theorem BoundaryInterval.toRealInterval_verts {H : HalfDessin.{0}}
    (JB : BoundaryInterval H) :
    JB.toRealInterval.verts =
      JB.verts.attach.map fun x ↦ inlV H (JB.all_bdry x.1 x.2) := by
  unfold BoundaryInterval.toRealInterval; rfl

theorem mem_toRealInterval_verts_iff {H : HalfDessin.{0}} (JB : BoundaryInterval H)
    (u : H.toCombinatorialDessin.G.Vertex) :
    u ∈ JB.toRealInterval.verts ↔
      ∃ (v : H.G.Vertex) (hv : v ∈ JB.verts), u = inlV H (JB.all_bdry v hv) := by
  let g : {x // x ∈ JB.verts} → H.toCombinatorialDessin.G.Vertex :=
    fun x ↦ inlV H (JB.all_bdry x.1 x.2)
  rw [BoundaryInterval.toRealInterval_verts]
  change u ∈ JB.verts.attach.map g ↔ _
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, g, eq_comm]

theorem BoundaryInterval.toRealInterval_rVertices {H : HalfDessin.{0}}
    (JB : BoundaryInterval H) :
    JB.toRealInterval.rVertices.card = JB.rCount ∧
      (∑ u ∈ JB.toRealInterval.rVertices, H.toCombinatorialDessin.G.vertexDegree u) =
        JB.rDegSum := by
  let fwd (v : H.G.Vertex) (hv : v ∈ JB.rSet) :=
    inlV H (JB.all_bdry v (List.mem_toFinset.mp (mem_filter.mp hv).1))
  have hm : ∀ v (hv : v ∈ JB.rSet), fwd v hv ∈ JB.toRealInterval.rVertices := fun v hv ↦ by
    rcases mem_filter.mp hv with ⟨hvm, hL⟩
    have hvJ := List.mem_toFinset.mp hvm
    exact (CombinatorialDessin.RealInterval.mem_rVertices_iff _ _).mpr
      ⟨(mem_toRealInterval_verts_iff JB _).mpr ⟨v, hvJ, rfl⟩, (label_inlV H _).trans hL⟩
  have hs : ∀ u ∈ JB.toRealInterval.rVertices, ∃ v hv, fwd v hv = u := fun u hu ↦ by
    rcases (CombinatorialDessin.RealInterval.mem_rVertices_iff _ _).mp hu with ⟨huJ, hL⟩
    rcases (mem_toRealInterval_verts_iff JB u).mp huJ with ⟨v, hvJ, rfl⟩
    rw [label_inlV H] at hL
    exact ⟨v, mem_filter.mpr ⟨List.mem_toFinset.mpr hvJ, hL⟩, rfl⟩
  rw [BoundaryInterval.rCount_def, BoundaryInterval.rDegSum_def]
  exact ⟨(card_bij fwd hm (fun _ _ _ _ h ↦ inlV_inj h) hs).symm,
    (sum_bij fwd hm (fun _ _ _ _ h ↦ inlV_inj h) hs fun v _ ↦ (deg_inlV H _).symm).symm⟩

end Papers.arxiv_2409_01651
