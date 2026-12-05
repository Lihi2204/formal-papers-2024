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

public import Papers.arxiv_2409_01651.HalfDessinEquiv

import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Chord-Duplication Surgery on Upper Half-Disk Dessins

Constructs the chord-duplication ribbon graph `dupRibbonGraph`, splits a half-disk dessin `H`
along an interior chord `C : ChordData H` into two planar half-disk dessins `splitHalf C true`
and `splitHalf C false`, and establishes boundary, valency, and vertex-projection identities
(`arXiv:2409.01651v1`, Section 4), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

universe u

/-! ### 1. Chord-Duplication Ribbon Graph and Planar Half-Disk Splitting -/

private theorem not_sameCycle_of_fixed {α : Type*} {σ : Perm α} {a b : α}
    (hab : a ≠ b) (hb : σ b = b) : ¬ σ.SameCycle a b := by
  rintro ⟨k, hk⟩
  have hbk : (σ ^ (-k)) b = b :=
    (semiconj_zpow (σ := (1 : Perm Unit)) (τ := σ) (g := fun _ ↦ b)
      (fun _ ↦ hb.symm) (-k) ()).symm
  have ha : (σ ^ (-k)) ((σ ^ k) a) = a := by
    rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel]; rfl
  exact hab (by rw [hk, hbk] at ha; exact ha.symm)

/-- Data of an interior chord `e` of `H : HalfDessin` joining distinct boundary vertices `u ≠ v`. -/
structure ChordData (H : HalfDessin.{u}) : Type u where
  /-- Interior chord dart from `u` to `v`. -/
  e : H.G.D
  /-- Outer boundary dart at `u = vertexOf e`. -/
  wu : H.G.D
  /-- Outer boundary dart at `v = vertexOf (edgeRev e)`. -/
  wv : H.G.D
  /-- `e` is not on the outer face. -/
  he : H.G.faceOf e ≠ H.outerFace
  /-- `edgeRev e` is not on the outer face. -/
  he' : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace
  /-- `wu` lies on the outer face. -/
  hwu : H.G.faceOf wu = H.outerFace
  /-- `wv` lies on the outer face. -/
  hwv : H.G.faceOf wv = H.outerFace
  /-- `wu` is incident to `vertexOf e`. -/
  hu : H.G.vertexOf wu = H.G.vertexOf e
  /-- `wv` is incident to `vertexOf (edgeRev e)`. -/
  hv : H.G.vertexOf wv = H.G.vertexOf (H.G.edgeRev e)
  /-- Endpoints of the chord are distinct boundary vertices. -/
  huv : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)

section ChordDuplication

variable {H : HalfDessin.{u}} (C : ChordData H)

theorem ChordData.wu_ne_wv : C.wu ≠ C.wv := fun h ↦
  C.huv (C.hu.symm.trans ((congrArg H.G.vertexOf h).trans C.hv))

/-- Reverse a chord `C` by swapping `e` with `edgeRev e` and `wu` with `wv`. -/
def ChordData.symm (C : ChordData H) : ChordData H :=
  ⟨H.G.edgeRev C.e, C.wv, C.wu, C.he', (H.G.edgeRev_apply_apply C.e).symm ▸ C.he,
    C.hwv, C.hwu, C.hv, (H.G.edgeRev_apply_apply C.e).symm ▸ C.hu,
    fun h ↦ C.huv (by rwa [H.G.edgeRev_apply_apply, eq_comm] at h)⟩

theorem faceOf_edgeRev_rot_outer {w : H.G.D} (hw : H.G.faceOf w = H.outerFace) :
    H.G.faceOf (H.G.edgeRev (H.G.rot w)) = H.outerFace ∧
      H.G.faceOf (H.G.rot w) ≠ H.outerFace := by
  have h1 : H.G.faceOf (H.G.edgeRev (H.G.rot w)) = H.outerFace := by
    rw [← facePerm_inv_M]
    have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ w)
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans hw
  have h2 := H.outerFace_edgeRev_ne _ h1; rw [H.G.edgeRev_apply_apply] at h2; exact ⟨h1, h2⟩

private theorem ChordData.rot_wu_ne_e : H.G.rot C.wu ≠ C.e := fun h ↦
  C.he' (h ▸ (faceOf_edgeRev_rot_outer C.hwu).1)

private theorem ChordData.rot_wv_ne_e' : H.G.rot C.wv ≠ H.G.edgeRev C.e := fun h ↦ by
  have h1 := (faceOf_edgeRev_rot_outer C.hwv).1
  rw [h, H.G.edgeRev_apply_apply] at h1; exact C.he h1

private theorem ChordData.not_outer_e {d : H.G.D} (hd : H.G.faceOf d = H.outerFace) :
    d ≠ C.e ∧ d ≠ H.G.edgeRev C.e :=
  ⟨fun h ↦ C.he (h ▸ hd), fun h ↦ C.he' (h ▸ hd)⟩

private def dupEdgeRevFun (C : ChordData H) : H.G.D ⊕ Bool → H.G.D ⊕ Bool
  | .inl d => if d = C.e then .inr true else if d = H.G.edgeRev C.e then .inr false
      else .inl (H.G.edgeRev d)
  | .inr true => .inl C.e
  | .inr false => .inl (H.G.edgeRev C.e)

private theorem dupEdgeRevFun_involutive : Function.Involutive (dupEdgeRevFun C) := by
  rintro (d | b)
  · dsimp only [dupEdgeRevFun]
    by_cases h1 : d = C.e
    · subst h1; simp
    · by_cases h2 : d = H.G.edgeRev C.e
      · subst h2; simp [h1]
      · have h1' : H.G.edgeRev d ≠ C.e :=
          fun hc ↦ h2 (by rw [← hc, H.G.edgeRev_apply_apply])
        have h2' : H.G.edgeRev d ≠ H.G.edgeRev C.e := fun hc ↦ h1 (H.G.edgeRev.injective hc)
        simp [h1, h2, h1', h2', H.G.edgeRev_apply_apply]
  · cases b <;> simp [dupEdgeRevFun]

/-- Edge-reversal involution on the chord-duplicated dart set `H.G.D ⊕ Bool`. -/
def dupEdgeRev (C : ChordData H) : Perm (H.G.D ⊕ Bool) :=
  (dupEdgeRevFun_involutive C).toPerm

private theorem dupEdgeRev_inl_e : dupEdgeRev C (.inl C.e) = .inr true := by
  change dupEdgeRevFun C (.inl C.e) = _; simp [dupEdgeRevFun]

private theorem dupEdgeRev_inl_e' : dupEdgeRev C (.inl (H.G.edgeRev C.e)) = .inr false := by
  change dupEdgeRevFun C (.inl (H.G.edgeRev C.e)) = _
  simp [dupEdgeRevFun, H.G.edgeRev_ne C.e]

private theorem dupEdgeRev_inr_true : dupEdgeRev C (.inr true) = .inl C.e := rfl

private theorem dupEdgeRev_inr_false : dupEdgeRev C (.inr false) = .inl (H.G.edgeRev C.e) := rfl

theorem dupEdgeRev_inl_of_ne {d : H.G.D} (h1 : d ≠ C.e) (h2 : d ≠ H.G.edgeRev C.e) :
    dupEdgeRev C (.inl d) = .inl (H.G.edgeRev d) := by
  change dupEdgeRevFun C (.inl d) = _; simp [dupEdgeRevFun, h1, h2]

/-- Face permutation on the chord-duplicated dart set `H.G.D ⊕ Bool`. -/
def dupFacePerm (C : ChordData H) : Perm (H.G.D ⊕ Bool) :=
  Equiv.swap (.inl C.wu) (.inr true) *
    (Equiv.swap (.inl C.wv) (.inr false) *
      (Equiv.swap (.inl C.wu) (.inl C.wv) * H.G.facePerm.sumCongr (Equiv.refl Bool)))

private theorem dupFacePerm_inr_true : dupFacePerm C (.inr true) = .inl C.wu := by
  have htr : (.inr true : H.G.D ⊕ Bool) ≠ .inr false := by simp
  simp only [dupFacePerm, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl htr, Equiv.swap_apply_right]

private theorem dupFacePerm_inr_false : dupFacePerm C (.inr false) = .inl C.wv := by
  have hne : (.inl C.wv : H.G.D ⊕ Bool) ≠ .inl C.wu :=
    fun h ↦ C.wu_ne_wv.symm (Sum.inl.inj h)
  simp only [dupFacePerm, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne Sum.inl_ne_inr]

theorem dupFacePerm_inl_pred_wu :
    dupFacePerm C (.inl (H.G.facePerm⁻¹ C.wu)) = .inr false := by
  have hfp : H.G.facePerm (H.G.facePerm⁻¹ C.wu) = C.wu := by
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply]
  have hnr : (.inr false : H.G.D ⊕ Bool) ≠ .inr true := by simp
  simp only [dupFacePerm, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl, hfp,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hnr]

theorem dupFacePerm_inl_pred_wv :
    dupFacePerm C (.inl (H.G.facePerm⁻¹ C.wv)) = .inr true := by
  have hfp : H.G.facePerm (H.G.facePerm⁻¹ C.wv) = C.wv := by
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply]
  have hne : (.inl C.wu : H.G.D ⊕ Bool) ≠ .inl C.wv := fun h ↦ C.wu_ne_wv (Sum.inl.inj h)
  simp only [dupFacePerm, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl, hfp,
    Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne Sum.inl_ne_inr]

theorem dupFacePerm_inl_of_ne {d : H.G.D}
    (h1 : H.G.facePerm d ≠ C.wu) (h2 : H.G.facePerm d ≠ C.wv) :
    dupFacePerm C (.inl d) = .inl (H.G.facePerm d) := by
  have h1' : (.inl (H.G.facePerm d) : H.G.D ⊕ Bool) ≠ .inl C.wu :=
    fun h ↦ h1 (Sum.inl.inj h)
  have h2' : (.inl (H.G.facePerm d) : H.G.D ⊕ Bool) ≠ .inl C.wv :=
    fun h ↦ h2 (Sum.inl.inj h)
  simp only [dupFacePerm, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h2' Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne h1' Sum.inl_ne_inr]

theorem dupEdgeRev_isPerfectMatching : IsPerfectMatching (dupEdgeRev C) := by
  rw [isPerfectMatching_iff]; refine ⟨dupEdgeRevFun_involutive C, ?_⟩
  rintro (d | b) h
  · by_cases h1 : d = C.e
    · rw [h1, dupEdgeRev_inl_e] at h; exact Sum.inr_ne_inl h
    · by_cases h2 : d = H.G.edgeRev C.e
      · rw [h2, dupEdgeRev_inl_e'] at h; exact Sum.inr_ne_inl h
      · rw [dupEdgeRev_inl_of_ne C h1 h2] at h; exact H.G.edgeRev_ne d (Sum.inl.inj h)
  · cases b <;> exact Sum.inl_ne_inr h

/-- Ribbon graph obtained from `H.G` by duplicating the interior chord `C.e` into two disconnected
planar pieces. -/
@[expose] def dupRibbonGraph (C : ChordData H) : RibbonGraph.{u} where
  D := H.G.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := dupEdgeRev C * (dupFacePerm C)⁻¹
  edgeRev := dupEdgeRev C
  isPerfectMatching_edgeRev := dupEdgeRev_isPerfectMatching C

theorem dupRibbonGraph_facePerm : (dupRibbonGraph C).facePerm = dupFacePerm C := by
  have hmul : dupEdgeRev C * dupEdgeRev C = 1 := Equiv.ext (dupEdgeRev C).left_inv
  change (dupEdgeRev C * (dupEdgeRev C * (dupFacePerm C)⁻¹))⁻¹ = _
  rw [← mul_assoc, hmul, one_mul, inv_inv]

theorem dupFacePerm_inv_inl_wu : (dupFacePerm C)⁻¹ (.inl C.wu) = .inr true := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, dupFacePerm_inr_true]

theorem dupFacePerm_inv_inl_wv : (dupFacePerm C)⁻¹ (.inl C.wv) = .inr false := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, dupFacePerm_inr_false]

theorem dupFacePerm_inv_inr_false :
    (dupFacePerm C)⁻¹ (.inr false) = .inl (H.G.facePerm⁻¹ C.wu) := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, dupFacePerm_inl_pred_wu]

theorem dupFacePerm_inv_inr_true :
    (dupFacePerm C)⁻¹ (.inr true) = .inl (H.G.facePerm⁻¹ C.wv) := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, dupFacePerm_inl_pred_wv]

theorem dupFacePerm_inv_inl_of_ne {d : H.G.D} (h1 : d ≠ C.wu) (h2 : d ≠ C.wv) :
    (dupFacePerm C)⁻¹ (.inl d) = .inl (H.G.facePerm⁻¹ d) := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, dupFacePerm_inl_of_ne C]
  · simp [Perm.inv_def]
  · simpa [Perm.inv_def] using h1
  · simpa [Perm.inv_def] using h2

private theorem dupRibbonGraph_rot_inr_true :
    (dupRibbonGraph C).rot (.inr true) = .inl (H.G.rot C.wv) := by
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inr true)) = _; rw [dupFacePerm_inv_inr_true]
  have hfp : H.G.faceOf (H.G.facePerm⁻¹ C.wv) = H.outerFace := by
    have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ C.wv)
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans C.hwv
  rw [dupEdgeRev_inl_of_ne C (C.not_outer_e hfp).1 (C.not_outer_e hfp).2, facePerm_inv_M,
    H.G.edgeRev_apply_apply]

private theorem dupRibbonGraph_rot_inr_false :
    (dupRibbonGraph C).rot (.inr false) = .inl (H.G.rot C.wu) := by
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inr false)) = _; rw [dupFacePerm_inv_inr_false]
  have hfp : H.G.faceOf (H.G.facePerm⁻¹ C.wu) = H.outerFace := by
    have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ C.wu)
    rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans C.hwu
  rw [dupEdgeRev_inl_of_ne C (C.not_outer_e hfp).1 (C.not_outer_e hfp).2, facePerm_inv_M,
    H.G.edgeRev_apply_apply]

private theorem dupRibbonGraph_rot_inl_wu : (dupRibbonGraph C).rot (.inl C.wu) = .inl C.e := by
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inl C.wu)) = _
  rw [dupFacePerm_inv_inl_wu, dupEdgeRev_inr_true]

private theorem dupRibbonGraph_rot_inl_wv :
    (dupRibbonGraph C).rot (.inl C.wv) = .inl (H.G.edgeRev C.e) := by
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inl C.wv)) = _
  rw [dupFacePerm_inv_inl_wv, dupEdgeRev_inr_false]

private theorem dupRibbonGraph_rot_inl_pred_e :
    (dupRibbonGraph C).rot (.inl (H.G.rot⁻¹ C.e)) = .inr false := by
  have h1 : H.G.rot⁻¹ C.e ≠ C.wu := fun h ↦
    C.rot_wu_ne_e (by rw [← h, Perm.inv_def, H.G.rot.apply_symm_apply])
  have h2 : H.G.rot⁻¹ C.e ≠ C.wv := fun h ↦ by
    have hv := H.G.vertexOf_rot (H.G.rot⁻¹ C.e)
    rw [h, (by rw [← h, Perm.inv_def, H.G.rot.apply_symm_apply] : H.G.rot C.wv = C.e), C.hv] at hv
    exact C.huv hv
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inl (H.G.rot⁻¹ C.e))) = _
  rw [dupFacePerm_inv_inl_of_ne C h1 h2, facePerm_inv_M, Perm.inv_def,
    H.G.rot.apply_symm_apply, dupEdgeRev_inl_e']

private theorem dupRibbonGraph_rot_inl_pred_e' :
    (dupRibbonGraph C).rot (.inl (H.G.rot⁻¹ (H.G.edgeRev C.e))) = .inr true := by
  have h1 : H.G.rot⁻¹ (H.G.edgeRev C.e) ≠ C.wu := fun h ↦ by
    have hv := H.G.vertexOf_rot (H.G.rot⁻¹ (H.G.edgeRev C.e))
    have hl : H.G.rot C.wu = H.G.edgeRev C.e := by
      rw [← h, Perm.inv_def, H.G.rot.apply_symm_apply]
    rw [h, hl, C.hu] at hv; exact C.huv hv.symm
  have h2 : H.G.rot⁻¹ (H.G.edgeRev C.e) ≠ C.wv := fun h ↦
    C.rot_wv_ne_e' (by rw [← h, Perm.inv_def, H.G.rot.apply_symm_apply])
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inl (H.G.rot⁻¹ (H.G.edgeRev C.e)))) = _
  rw [dupFacePerm_inv_inl_of_ne C h1 h2, facePerm_inv_M, Perm.inv_def,
    H.G.rot.apply_symm_apply, H.G.edgeRev_apply_apply, dupEdgeRev_inl_e]

private theorem dupRibbonGraph_rot_inl_of_ne {d : H.G.D}
    (h1 : d ≠ C.wu) (h2 : d ≠ C.wv)
    (h3 : H.G.rot d ≠ C.e) (h4 : H.G.rot d ≠ H.G.edgeRev C.e) :
    (dupRibbonGraph C).rot (.inl d) = .inl (H.G.rot d) := by
  change dupEdgeRev C ((dupFacePerm C)⁻¹ (.inl d)) = _
  rw [dupFacePerm_inv_inl_of_ne C h1 h2, facePerm_inv_M, dupEdgeRev_inl_of_ne C
    (fun h ↦ h4 (by rw [← h, H.G.edgeRev_apply_apply]))
    (fun h ↦ h3 (H.G.edgeRev.injective h)),
    H.G.edgeRev_apply_apply]

private def dupRotSwaps (C : ChordData H) : Perm (H.G.D ⊕ Bool) :=
  Equiv.swap (.inl (H.G.rot C.wu)) (.inr false) *
    (Equiv.swap (.inl (H.G.rot C.wu)) (.inl C.e) *
      (Equiv.swap (.inl (H.G.rot C.wv)) (.inr true) *
        (Equiv.swap (.inl (H.G.rot C.wv)) (.inl (H.G.edgeRev C.e)) *
          H.G.rot.sumCongr (Equiv.refl Bool))))

private theorem dupRibbonGraph_rot_eq_swaps : (dupRibbonGraph C).rot = dupRotSwaps C := by
  have huv_d {a b : H.G.D} (ha : H.G.vertexOf a = H.G.vertexOf C.e)
      (hb : H.G.vertexOf b = H.G.vertexOf (H.G.edgeRev C.e)) :
      (.inl a : H.G.D ⊕ Bool) ≠ .inl b := fun h ↦
    C.huv (ha.symm.trans ((congrArg H.G.vertexOf (Sum.inl.inj h)).trans hb))
  have hru : H.G.vertexOf (H.G.rot C.wu) = H.G.vertexOf C.e :=
    (H.G.vertexOf_rot C.wu).trans C.hu
  have hrv : H.G.vertexOf (H.G.rot C.wv) = H.G.vertexOf (H.G.edgeRev C.e) :=
    (H.G.vertexOf_rot C.wv).trans C.hv
  have htf : (.inr true : H.G.D ⊕ Bool) ≠ .inr false := by simp
  suffices h : dupEdgeRev C * (dupFacePerm C)⁻¹ = dupRotSwaps C from h
  apply Equiv.ext; rintro (d | b)
  · by_cases h1 : d = C.wu
    · subst h1
      have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inl C.wu) = .inl C.e :=
        dupRibbonGraph_rot_inl_wu C
      rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.swap_apply_of_ne_of_ne (huv_d hru hrv) (huv_d hru rfl),
        Equiv.swap_apply_of_ne_of_ne (huv_d hru hrv) Sum.inl_ne_inr, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ C.rot_wu_ne_e (Sum.inl.inj h).symm)
          Sum.inl_ne_inr]
    · by_cases h2 : d = C.wv
      · subst h2
        have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inl C.wv) = .inl (H.G.edgeRev C.e) :=
          dupRibbonGraph_rot_inl_wv C
        rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ C.rot_wv_ne_e' (Sum.inl.inj h).symm)
            Sum.inl_ne_inr,
          Equiv.swap_apply_of_ne_of_ne (huv_d hru rfl).symm (huv_d rfl rfl).symm,
          Equiv.swap_apply_of_ne_of_ne (huv_d hru rfl).symm Sum.inl_ne_inr]
      · by_cases h3 : H.G.rot d = C.e
        · have hd : d = H.G.rot⁻¹ C.e := by
            rw [← h3, Perm.inv_def, H.G.rot.symm_apply_apply]
          have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inl d) = .inr false :=
            hd ▸ dupRibbonGraph_rot_inl_pred_e C
          rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl, h3,
            Equiv.swap_apply_of_ne_of_ne (huv_d rfl hrv) (huv_d rfl rfl),
            Equiv.swap_apply_of_ne_of_ne (huv_d rfl hrv) Sum.inl_ne_inr,
            Equiv.swap_apply_right, Equiv.swap_apply_left]
        · by_cases h4 : H.G.rot d = H.G.edgeRev C.e
          · have hd : d = H.G.rot⁻¹ (H.G.edgeRev C.e) := by
              rw [← h4, Perm.inv_def, H.G.rot.symm_apply_apply]
            have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inl d) = .inr true :=
              hd ▸ dupRibbonGraph_rot_inl_pred_e' C
            rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
              h4, Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl htf]
          · have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inl d) = .inl (H.G.rot d) :=
              dupRibbonGraph_rot_inl_of_ne C h1 h2 h3 h4
            rw [hl]
            have hn1 : (.inl (H.G.rot d) : H.G.D ⊕ Bool) ≠ .inl (H.G.rot C.wv) :=
              fun h ↦ h2 (H.G.rot.injective (Sum.inl.inj h))
            have hn2 : (.inl (H.G.rot d) : H.G.D ⊕ Bool) ≠ .inl (H.G.edgeRev C.e) :=
              fun h ↦ h4 (Sum.inl.inj h)
            have hn3 : (.inl (H.G.rot d) : H.G.D ⊕ Bool) ≠ .inl (H.G.rot C.wu) :=
              fun h ↦ h1 (H.G.rot.injective (Sum.inl.inj h))
            have hn4 : (.inl (H.G.rot d) : H.G.D ⊕ Bool) ≠ .inl C.e :=
              fun h ↦ h3 (Sum.inl.inj h)
            simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.swap_apply_of_ne_of_ne hn1 hn2,
              Equiv.swap_apply_of_ne_of_ne hn1 Sum.inl_ne_inr,
              Equiv.swap_apply_of_ne_of_ne hn3 hn4,
              Equiv.swap_apply_of_ne_of_ne hn3 Sum.inl_ne_inr]
  · cases b
    · have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inr false) = .inl (H.G.rot C.wu) :=
        dupRibbonGraph_rot_inr_false C
      rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.refl_apply, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl htf.symm, Equiv.swap_apply_right]
    · have hl : (dupEdgeRev C * (dupFacePerm C)⁻¹) (.inr true) = .inl (H.G.rot C.wv) :=
        dupRibbonGraph_rot_inr_true C
      rw [hl]; simp only [dupRotSwaps, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.refl_apply, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (huv_d hru hrv).symm (huv_d rfl hrv).symm,
        Equiv.swap_apply_of_ne_of_ne (huv_d hru hrv).symm Sum.inl_ne_inr]

private theorem dupRibbonGraph_eulerChar : (dupRibbonGraph C).eulerChar = 4 := by
  have hface : (dupRibbonGraph C).faceCount = H.G.faceCount + 1 := by
    rw [(dupRibbonGraph C).faceCount_eq_orbitCount, dupRibbonGraph_facePerm]
    change orbitCount (dupFacePerm C) = _; rw [dupFacePerm]
    let fp₀ := H.G.facePerm.sumCongr (1 : Perm Bool)
    let σ₁ := Equiv.swap (.inl C.wu) (.inl C.wv) * fp₀
    let σ₂ := Equiv.swap (.inl C.wv) (.inr false) * σ₁
    obtain ⟨k, hk⟩ := H.G.faceOf_eq_faceOf_iff.mp (C.hwu.trans C.hwv.symm)
    have hsc₀ : fp₀.SameCycle (.inl C.wu) (.inl C.wv) :=
      ⟨k, (semiconj_zpow (g := Sum.inl) (fun _ ↦ rfl) k C.wu).symm.trans
        (congrArg Sum.inl hk)⟩
    have hc₁ : orbitCount σ₁ = orbitCount fp₀ + 1 :=
      TauCeti.orbitCount_swap_mul_of_sameCycle (fun h ↦ C.wu_ne_wv (Sum.inl.inj h)) hsc₀
    have hc₂ : orbitCount σ₂ + 1 = orbitCount σ₁ :=
      TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
        (not_sameCycle_of_fixed Sum.inl_ne_inr
          (by simp [σ₁, fp₀, Equiv.swap_apply_of_ne_of_ne]))
    have hc₃ : orbitCount (Equiv.swap (.inl C.wu) (.inr true) * σ₂) + 1 = orbitCount σ₂ :=
      TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
        (not_sameCycle_of_fixed Sum.inl_ne_inr
          (by simp [σ₂, σ₁, fp₀, Equiv.swap_apply_of_ne_of_ne]))
    have hfp₀ : orbitCount fp₀ = H.G.faceCount + 2 := by
      rw [Equiv.Perm.orbitCount_sumCongr, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
        Fintype.card_bool, H.G.faceCount_eq_orbitCount]
    change orbitCount (Equiv.swap (.inl C.wu) (.inr true) * σ₂) = _; omega
  have hvert : (dupRibbonGraph C).vertexCount = H.G.vertexCount + 2 := by
    rw [(dupRibbonGraph C).vertexCount_eq_orbitCount, dupRibbonGraph_rot_eq_swaps]
    change orbitCount (dupRotSwaps C) = _; rw [dupRotSwaps]
    let r₀ := H.G.rot.sumCongr (1 : Perm Bool)
    let τ₁ := Equiv.swap (.inl (H.G.rot C.wv)) (.inl (H.G.edgeRev C.e)) * r₀
    let τ₂ := Equiv.swap (.inl (H.G.rot C.wv)) (.inr true) * τ₁
    let τ₃ := Equiv.swap (.inl (H.G.rot C.wu)) (.inl C.e) * τ₂
    have hrv : H.G.vertexOf (H.G.rot C.wv) = H.G.vertexOf (H.G.edgeRev C.e) :=
      (H.G.vertexOf_rot C.wv).trans C.hv
    have hru : H.G.vertexOf (H.G.rot C.wu) = H.G.vertexOf C.e :=
      (H.G.vertexOf_rot C.wu).trans C.hu
    obtain ⟨k, hk⟩ := H.G.vertexOf_eq_vertexOf_iff.mp hrv
    have hsc₁ : r₀.SameCycle (.inl (H.G.rot C.wv)) (.inl (H.G.edgeRev C.e)) :=
      ⟨k, (semiconj_zpow (g := Sum.inl) (fun _ ↦ rfl) k _).symm.trans (congrArg Sum.inl hk)⟩
    have hc₁ : orbitCount τ₁ = orbitCount r₀ + 1 :=
      TauCeti.orbitCount_swap_mul_of_sameCycle (fun h ↦ C.rot_wv_ne_e' (Sum.inl.inj h)) hsc₁
    have hc₂ : orbitCount τ₂ + 1 = orbitCount τ₁ :=
      TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
        (not_sameCycle_of_fixed Sum.inl_ne_inr
          (by simp [τ₁, r₀, Equiv.swap_apply_of_ne_of_ne]))
    have hsc₃ : τ₂.SameCycle (.inl (H.G.rot C.wu)) (.inl C.e) := by
      let U := {d : H.G.D // H.G.vertexOf d = H.G.vertexOf C.e}
      let rotU : Perm U := H.G.rot.subtypePerm fun d ↦ by rw [H.G.vertexOf_rot]
      have hsemi (x : U) : (.inl (rotU x).1 : H.G.D ⊕ Bool) = τ₂ (.inl x.1) := by
        have hvx : H.G.vertexOf (H.G.rot x.1) = H.G.vertexOf C.e :=
          (H.G.vertexOf_rot x.1).trans x.2
        have hn1 : (.inl (H.G.rot x.1) : H.G.D ⊕ Bool) ≠ .inl (H.G.rot C.wv) :=
          fun h ↦ C.huv (hvx.symm.trans ((congrArg H.G.vertexOf (Sum.inl.inj h)).trans hrv))
        have hn2 : (.inl (H.G.rot x.1) : H.G.D ⊕ Bool) ≠ .inl (H.G.edgeRev C.e) :=
          fun h ↦ C.huv (hvx.symm.trans (congrArg H.G.vertexOf (Sum.inl.inj h)))
        change (.inl (H.G.rot x.1) : H.G.D ⊕ Bool) = τ₂ (.inl x.1)
        simp [τ₂, τ₁, r₀, Equiv.swap_apply_of_ne_of_ne, hn1, hn2]
      obtain ⟨n, _, hn⟩ := (H.G.vertexOf_eq_vertexOf_iff.mp hru
        ).exists_pos_pow_eq_of_mem_periodicPts (H.G.rot.injective.mem_periodicPts (H.G.rot C.wu))
      have hz := semiconj_zpow (σ := rotU) (τ := τ₂)
        (g := fun x : U ↦ (.inl x.1 : H.G.D ⊕ Bool)) hsemi (n : ℤ) ⟨H.G.rot C.wu, hru⟩
      have hsub := semiconj_zpow (σ := rotU) (τ := H.G.rot) (g := Subtype.val) (fun _ ↦ rfl)
        (n : ℤ) ⟨H.G.rot C.wu, hru⟩
      refine ⟨(n : ℤ), hz.symm.trans (congrArg Sum.inl (hsub.trans ?_))⟩
      simpa [zpow_natCast] using hn
    have hc₃ : orbitCount τ₃ = orbitCount τ₂ + 1 :=
      TauCeti.orbitCount_swap_mul_of_sameCycle (fun h ↦ C.rot_wu_ne_e (Sum.inl.inj h)) hsc₃
    have hft : (.inr false : H.G.D ⊕ Bool) ≠ .inr true := by simp
    have hc₄ : orbitCount (Equiv.swap (.inl (H.G.rot C.wu)) (.inr false) * τ₃) + 1 =
        orbitCount τ₃ :=
      TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
        (not_sameCycle_of_fixed Sum.inl_ne_inr
          (by simp [τ₃, τ₂, τ₁, r₀, Equiv.swap_apply_of_ne_of_ne, hft]))
    have hr₀ : orbitCount r₀ = H.G.vertexCount + 2 := by
      rw [Equiv.Perm.orbitCount_sumCongr, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
        Fintype.card_bool, H.G.vertexCount_eq_orbitCount]
    change orbitCount (Equiv.swap (.inl (H.G.rot C.wu)) (.inr false) * τ₃) = _; omega
  have hedge : (dupRibbonGraph C).edgeCount = H.G.edgeCount + 1 := by
    have h1 := (dupRibbonGraph C).two_mul_edgeCount; have h2 := H.G.two_mul_edgeCount
    change 2 * (dupRibbonGraph C).edgeCount = Fintype.card (H.G.D ⊕ Bool) at h1
    rw [Fintype.card_sum, Fintype.card_bool] at h1; omega
  have hχ := (H.G.isPlanar_iff_eulerChar_eq_two.mp H.isPlanar).2
  rw [(dupRibbonGraph C).eulerChar_def, hvert, hedge, hface]
  rw [H.G.eulerChar_def] at hχ; omega

/-- Connected component of `dupRibbonGraph C` containing the duplicated chord copy `.inr s`. -/
noncomputable def dupComp (C : ChordData H) (s : Bool) :
    (dupRibbonGraph C).ConnectedComponent :=
  (dupRibbonGraph C).componentOf (.inr s)

theorem componentOf_inr (C : ChordData H) (s : Bool) :
    (dupRibbonGraph C).componentOf (.inr s) = dupComp C s := by rfl

private theorem comp_inl_e : (dupRibbonGraph C).componentOf (.inl C.e) = dupComp C true := by
  rw [← dupEdgeRev_inr_true]; exact (dupRibbonGraph C).componentOf_edgeRev (.inr true)

private theorem comp_inl_e' :
    (dupRibbonGraph C).componentOf (.inl (H.G.edgeRev C.e)) = dupComp C false := by
  rw [← dupEdgeRev_inr_false]; exact (dupRibbonGraph C).componentOf_edgeRev (.inr false)

theorem comp_inl_wu : (dupRibbonGraph C).componentOf (.inl C.wu) = dupComp C true := by
  have h := (dupRibbonGraph C).componentOf_facePerm (.inr true)
  have hfp : (dupRibbonGraph C).facePerm (.inr true) = .inl C.wu := by
    rw [dupRibbonGraph_facePerm]; exact dupFacePerm_inr_true C
  rwa [hfp] at h

theorem comp_inl_wv : (dupRibbonGraph C).componentOf (.inl C.wv) = dupComp C false := by
  have h := (dupRibbonGraph C).componentOf_facePerm (.inr false)
  have hfp : (dupRibbonGraph C).facePerm (.inr false) = .inl C.wv := by
    rw [dupRibbonGraph_facePerm]; exact dupFacePerm_inr_false C
  rwa [hfp] at h

theorem dupRibbonGraph_componentOf_cases (x : (dupRibbonGraph C).D) :
    (dupRibbonGraph C).componentOf x = dupComp C true ∨
      (dupRibbonGraph C).componentOf x = dupComp C false := by
  let M := dupRibbonGraph C
  let P (z : H.G.D) : Prop :=
    M.componentOf (.inl z) = dupComp C true ∨ M.componentOf (.inl z) = dupComp C false
  have hclosed_perm {ρ : Perm H.G.D} (hstep : ∀ z, P z → P (ρ z)) : ∀ z, P z ↔ P (ρ z) := by
    have hpow : ∀ (n : ℕ) (z : H.G.D), P z → P ((ρ ^ n) z) := fun n ↦ by
      induction n with
      | zero => intro _ hz; exact hz
      | succ m ih => intro z hz; rw [pow_succ', Perm.mul_apply]; exact hstep _ (ih z hz)
    refine fun z ↦ ⟨hstep z, fun hz ↦ ?_⟩
    have hp : 0 < Function.minimalPeriod ρ z :=
      Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts z)
    have heq : (ρ ^ (Function.minimalPeriod ρ z - 1)) (ρ z) = z := by
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp, Perm.coe_pow,
        Function.iterate_minimalPeriod]
    simpa [heq] using hpow (Function.minimalPeriod ρ z - 1) (ρ z) hz
  have hstep_rot (d : H.G.D) (hd : P d) : P (H.G.rot d) := by
    by_cases h1 : d = C.wu
    · subst h1; have hr := M.componentOf_rot (.inr false)
      rw [dupRibbonGraph_rot_inr_false] at hr; exact Or.inr hr
    · by_cases h2 : d = C.wv
      · subst h2; have hr := M.componentOf_rot (.inr true)
        rw [dupRibbonGraph_rot_inr_true] at hr; exact Or.inl hr
      · by_cases h3 : H.G.rot d = C.e
        · dsimp only [P]; rw [h3]; exact Or.inl (comp_inl_e C)
        · by_cases h4 : H.G.rot d = H.G.edgeRev C.e
          · dsimp only [P]; rw [h4]; exact Or.inr (comp_inl_e' C)
          · have hr := M.componentOf_rot (.inl d)
            rw [dupRibbonGraph_rot_inl_of_ne C h1 h2 h3 h4] at hr
            dsimp only [P] at hd ⊢; rwa [hr]
  have hstep_rev (d : H.G.D) (hd : P d) : P (H.G.edgeRev d) := by
    by_cases h1 : d = C.e
    · subst h1; exact Or.inr (comp_inl_e' C)
    · by_cases h2 : d = H.G.edgeRev C.e
      · subst h2; dsimp only [P]; rw [H.G.edgeRev_apply_apply]; exact Or.inl (comp_inl_e C)
      · have hr := M.componentOf_edgeRev (.inl d)
        change M.componentOf (dupEdgeRev C (.inl d)) = _ at hr
        rw [dupEdgeRev_inl_of_ne C h1 h2] at hr
        dsimp only [P] at hd ⊢; rwa [hr]
  rcases x with d | b
  · obtain ⟨g, hg⟩ := (H.G.isConnected_iff.mp (H.G.isPlanar_iff.mp H.isPlanar).1).2.exists_smul_eq
      C.e d
    have hinv : ∀ τ ∈ H.G.monodromyGroup, ∀ z, P z ↔ P (τ z) := by
      intro τ hτ; rw [H.G.monodromyGroup_def] at hτ
      induction hτ using Subgroup.closure_induction with
      | mem ρ hρ => intro z; rcases hρ with rfl | rfl <;>
          [exact hclosed_perm hstep_rot z; exact hclosed_perm hstep_rev z]
      | one => intro _; exact Iff.rfl
      | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₂ z).trans (ih₁ _)
      | inv ρ _ ih =>
          intro z; have h := (ih (ρ⁻¹ z)).symm
          rwa [Perm.inv_def, ρ.apply_symm_apply] at h
    have hg' : (g : Perm H.G.D) C.e = d := hg
    exact hg' ▸ (hinv g.1 g.2 C.e).mp (Or.inl (comp_inl_e C))
  · cases b <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem dupComp_true_ne_false : dupComp C true ≠ dupComp C false := fun h ↦ by
  classical
  have hsub : (univ : Finset (dupRibbonGraph C).ConnectedComponent) ⊆ {dupComp C true} := by
    intro c _; obtain ⟨x, rfl⟩ := (dupRibbonGraph C).componentOf_surjective c
    rw [mem_singleton]
    rcases dupRibbonGraph_componentOf_cases C x with hc | hc <;> [exact hc; exact hc.trans h.symm]
  have hle : (dupRibbonGraph C).componentCount ≤ 1 := by
    rw [(dupRibbonGraph C).componentCount_def, ← card_univ]
    exact (card_le_card hsub).trans (by simp)
  have hχ := dupRibbonGraph_eulerChar C
  have hb := (dupRibbonGraph C).eulerChar_le_two_mul_componentCount; omega

/-- Sub-ribbon-graph of `dupRibbonGraph C` supported on the `dupComp C s` component. -/
@[expose] noncomputable def splitGraph (C : ChordData H) (s : Bool) : RibbonGraph.{u} :=
  (dupRibbonGraph C).restrict (fun d ↦ (dupRibbonGraph C).componentOf d = dupComp C s)
    (fun d ↦ by rw [(dupRibbonGraph C).componentOf_rot])
    (fun d ↦ by rw [(dupRibbonGraph C).componentOf_edgeRev])

/-- Ambient dart in `H.G.D ⊕ Bool` underlying a dart of `splitGraph C s`. -/
def splitVal {s : Bool} (y : (splitGraph C s).D) : H.G.D ⊕ Bool :=
  Subtype.val (y : {d : (dupRibbonGraph C).D // (dupRibbonGraph C).componentOf d = dupComp C s})

theorem splitComp {s : Bool} (y : (splitGraph C s).D) :
    (dupRibbonGraph C).componentOf (splitVal C y) = dupComp C s :=
  (y : {d : (dupRibbonGraph C).D // (dupRibbonGraph C).componentOf d = dupComp C s}).2

/-- Package an ambient dart `x : H.G.D ⊕ Bool` in `dupComp C s` as a dart of `splitGraph C s`. -/
def mkSplit {s : Bool} (x : H.G.D ⊕ Bool)
    (hx : (dupRibbonGraph C).componentOf x = dupComp C s) : (splitGraph C s).D :=
  (⟨x, hx⟩ : {d : (dupRibbonGraph C).D // (dupRibbonGraph C).componentOf d = dupComp C s})

@[simp] theorem splitVal_mkSplit {s : Bool} (x : H.G.D ⊕ Bool)
    (hx : (dupRibbonGraph C).componentOf x = dupComp C s) :
    splitVal C (mkSplit C x hx) = x := by rfl

theorem splitDart_ext {s : Bool} {y₁ y₂ : (splitGraph C s).D}
    (h : splitVal C y₁ = splitVal C y₂) : y₁ = y₂ := Subtype.ext h

private theorem splitGraph_rot_val {s : Bool} (y : (splitGraph C s).D) :
    splitVal C ((splitGraph C s).rot y) = (dupRibbonGraph C).rot (splitVal C y) := rfl

theorem splitGraph_edgeRev_val {s : Bool} (y : (splitGraph C s).D) :
    splitVal C ((splitGraph C s).edgeRev y) = dupEdgeRev C (splitVal C y) := by rfl

theorem splitGraph_facePerm_val {s : Bool} (y : (splitGraph C s).D) :
    splitVal C ((splitGraph C s).facePerm y) = (dupRibbonGraph C).facePerm (splitVal C y) :=
  (dupRibbonGraph C).restrict_facePerm_apply _ _ _ y

private theorem splitGraph_isConnected (s : Bool) : (splitGraph C s).IsConnected := by
  rw [(splitGraph C s).isConnected_iff]
  refine ⟨⟨mkSplit C (.inr s) rfl⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := (dupRibbonGraph C).componentOf_eq_componentOf_iff.mp
    ((splitComp C y).trans (splitComp C x).symm)
  have hgmem : (g : Perm (dupRibbonGraph C).D) ∈
      Subgroup.closure ({(dupRibbonGraph C).rot, (dupRibbonGraph C).edgeRev} :
        Set (Perm (dupRibbonGraph C).D)) :=
    (dupRibbonGraph C).monodromyGroup_def ▸ g.2
  have hreach : ∀ τ ∈ Subgroup.closure
        ({(dupRibbonGraph C).rot, (dupRibbonGraph C).edgeRev} : Set (Perm (dupRibbonGraph C).D)),
      ∀ (a : (splitGraph C s).D)
        (ha : (dupRibbonGraph C).componentOf (τ (splitVal C a)) = dupComp C s),
      ∃ h : (splitGraph C s).monodromyGroup,
        (h : Perm (splitGraph C s).D) a = mkSplit C (τ (splitVal C a)) ha := by
    intro τ hτ
    refine Subgroup.closure_induction
      (fun ρ hρ a ha ↦ ?_) (fun a _ ↦ ⟨1, splitDart_ext C rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ a ha ↦ ?_) (fun ρ _ ih a ha ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · exact ⟨⟨(splitGraph C s).rot, (splitGraph C s).rot_mem_monodromyGroup⟩,
          splitDart_ext C rfl⟩
      · exact ⟨⟨(splitGraph C s).edgeRev, (splitGraph C s).edgeRev_mem_monodromyGroup⟩,
          splitDart_ext C rfl⟩
    · have ha₂ : (dupRibbonGraph C).componentOf (ρ₂ (splitVal C a)) = dupComp C s :=
        ((dupRibbonGraph C).componentOf_eq_componentOf_iff.mpr
          ⟨⟨ρ₂, by rwa [(dupRibbonGraph C).monodromyGroup_def]⟩, rfl⟩).trans (splitComp C a)
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂; obtain ⟨h₁, hh₁⟩ := ih₁ (mkSplit C _ ha₂) ha
      exact ⟨h₁ * h₂, by
        change (h₁ : Perm _) ((h₂ : Perm _) a) = _
        rw [hh₂, hh₁]; exact splitDart_ext C rfl⟩
    · have hinv_a : ∀ z : (dupRibbonGraph C).D, ρ (ρ⁻¹ z) = z := fun z ↦ by
        rw [Perm.inv_def, ρ.apply_symm_apply]
      have ha' : (dupRibbonGraph C).componentOf (ρ (ρ⁻¹ (splitVal C a))) = dupComp C s :=
        (hinv_a (splitVal C a)).symm ▸ splitComp C a
      obtain ⟨h, hh⟩ := ih (mkSplit C (ρ⁻¹ (splitVal C a)) ha) ha'
      have hh' : (h : Perm _) (mkSplit C (ρ⁻¹ (splitVal C a)) ha) = a :=
        hh.trans (splitDart_ext C (hinv_a (splitVal C a)))
      refine ⟨h⁻¹, (h : Perm _).injective ?_⟩
      have hl : (h : Perm _) (((h⁻¹ : (splitGraph C s).monodromyGroup) : Perm _) a) = a := by
        change ((h * h⁻¹ : (splitGraph C s).monodromyGroup) : Perm _) a = a; simp
      exact hl.trans hh'.symm
  obtain ⟨h, hh⟩ := hreach g.1 hgmem x (by rw [hg]; exact splitComp C y)
  exact ⟨h, hh.trans (splitDart_ext C hg)⟩

theorem splitGraph_isPlanar (s : Bool) : (splitGraph C s).IsPlanar := by
  classical
  let e : (splitGraph C true).D ⊕ (splitGraph C false).D ≃ (dupRibbonGraph C).D :=
    Equiv.ofBijective (Sum.elim (splitVal C) (splitVal C)) ⟨by
      rintro (y₁ | y₁) (y₂ | y₂) h
      · exact congrArg Sum.inl (splitDart_ext C h)
      · exact absurd ((splitComp C y₁).symm.trans
          ((congrArg (dupRibbonGraph C).componentOf h).trans (splitComp C y₂)))
          (dupComp_true_ne_false C)
      · exact absurd ((splitComp C y₂).symm.trans
          ((congrArg (dupRibbonGraph C).componentOf h).symm.trans (splitComp C y₁)))
          (dupComp_true_ne_false C)
      · exact congrArg Sum.inr (splitDart_ext C h),
      fun x ↦ by
        rcases dupRibbonGraph_componentOf_cases C x with hx | hx
        · exact ⟨.inl (mkSplit C x hx), rfl⟩
        · exact ⟨.inr (mkSplit C x hx), rfl⟩⟩
  have hpart {σ : Perm (dupRibbonGraph C).D} {τt : Perm (splitGraph C true).D}
      {τf : Perm (splitGraph C false).D}
      (ht : ∀ y, splitVal C (τt y) = σ (splitVal C y))
      (hf : ∀ y, splitVal C (τf y) = σ (splitVal C y)) :
      orbitCount σ = orbitCount τt + orbitCount τf := by
    have he : e.permCongr (Perm.sumCongr τt τf) = σ := by
      apply Equiv.ext; intro x
      obtain ⟨z, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, e.symm_apply_apply]
      rcases z with y | y <;> [exact ht y; exact hf y]
    rw [← he, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr]
  have hV : (dupRibbonGraph C).vertexCount =
      (splitGraph C true).vertexCount + (splitGraph C false).vertexCount := by
    simp only [RibbonGraph.vertexCount_eq_orbitCount]
    exact hpart (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hE : (dupRibbonGraph C).edgeCount =
      (splitGraph C true).edgeCount + (splitGraph C false).edgeCount := by
    simp only [RibbonGraph.edgeCount_eq_orbitCount]
    exact hpart (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hF : (dupRibbonGraph C).faceCount =
      (splitGraph C true).faceCount + (splitGraph C false).faceCount := by
    simp only [RibbonGraph.faceCount_eq_orbitCount]
    exact hpart (splitGraph_facePerm_val C) (splitGraph_facePerm_val C)
  have h4 := dupRibbonGraph_eulerChar C
  rw [(dupRibbonGraph C).eulerChar_def, hV, hE, hF] at h4
  have hle_t := (splitGraph_isConnected C true).eulerChar_le_two
  have hle_f := (splitGraph_isConnected C false).eulerChar_le_two
  rw [(splitGraph C true).eulerChar_def] at hle_t
  rw [(splitGraph C false).eulerChar_def] at hle_f
  refine (splitGraph C s).isPlanar_iff_eulerChar_eq_two.mpr ⟨splitGraph_isConnected C s, ?_⟩
  cases s <;> rw [RibbonGraph.eulerChar_def] <;> omega

/-- Distinguished outer boundary face of `splitGraph C s`. -/
noncomputable def splitOuter (C : ChordData H) (s : Bool) : (splitGraph C s).Face :=
  (splitGraph C s).faceOf (mkSplit C (.inr s) rfl)

theorem splitOuter_def (C : ChordData H) (s : Bool) :
    splitOuter C s = (splitGraph C s).faceOf (mkSplit C (.inr s) (componentOf_inr C s)) := by
  rfl

theorem splitGraph_sameCycle_facePerm {s : Bool} {y₁ y₂ : (splitGraph C s).D} :
    (splitGraph C s).facePerm.SameCycle y₁ y₂ ↔
      (dupRibbonGraph C).facePerm.SameCycle (splitVal C y₁) (splitVal C y₂) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (semiconj_zpow (g := splitVal C)
      (splitGraph_facePerm_val C) k y₁).symm.trans (congrArg (splitVal C) hk)⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, splitDart_ext C
      ((semiconj_zpow (g := splitVal C) (splitGraph_facePerm_val C) k y₁).trans hk)⟩⟩

private theorem splitGraph_sameCycle_rot {s : Bool} {y₁ y₂ : (splitGraph C s).D} :
    (splitGraph C s).rot.SameCycle y₁ y₂ ↔
      (dupRibbonGraph C).rot.SameCycle (splitVal C y₁) (splitVal C y₂) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (semiconj_zpow (g := splitVal C) (fun _ ↦ rfl) k y₁).symm.trans
      (congrArg (splitVal C) hk)⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, splitDart_ext C
      ((semiconj_zpow (g := splitVal C) (fun _ ↦ rfl) k y₁).trans hk)⟩⟩

theorem splitOuter_iff (s : Bool) (y : (splitGraph C s).D) :
    (splitGraph C s).faceOf y = splitOuter C s ↔
      (splitVal C y = .inr s ∨
        ∃ w : H.G.D, splitVal C y = .inl w ∧ H.G.faceOf w = H.outerFace) := by
  classical
  let isOut : H.G.D ⊕ Bool → Bool
    | .inl d => decide (H.G.faceOf d = H.outerFace)
    | .inr _ => true
  have hisOut_fp (x : H.G.D ⊕ Bool) : isOut (dupFacePerm C x) = isOut x := by
    rcases x with d | b
    · by_cases h1 : H.G.facePerm d = C.wu
      · have hd : d = H.G.facePerm⁻¹ C.wu := by
          rw [← h1, Perm.inv_def, H.G.facePerm.symm_apply_apply]
        have hf : H.G.faceOf d = H.outerFace := by
          rw [← H.G.faceOf_facePerm d, h1]; exact C.hwu
        rw [hd, dupFacePerm_inl_pred_wu, ← hd]; simp [isOut, hf]
      · by_cases h2 : H.G.facePerm d = C.wv
        · have hd : d = H.G.facePerm⁻¹ C.wv := by
            rw [← h2, Perm.inv_def, H.G.facePerm.symm_apply_apply]
          have hf : H.G.faceOf d = H.outerFace := by
            rw [← H.G.faceOf_facePerm d, h2]; exact C.hwv
          rw [hd, dupFacePerm_inl_pred_wv, ← hd]; simp [isOut, hf]
        · rw [dupFacePerm_inl_of_ne C h1 h2]; simp [isOut, H.G.faceOf_facePerm]
    · cases b <;> [rw [dupFacePerm_inr_false]; rw [dupFacePerm_inr_true]] <;>
        simp [isOut, C.hwu, C.hwv]
  constructor
  · intro hf
    have hsc := (splitGraph_sameCycle_facePerm C).mp ((splitGraph C s).faceOf_eq_faceOf_iff.mp hf)
    rw [dupRibbonGraph_facePerm] at hsc
    have hout : isOut (splitVal C y) = true := (eq_of_sameCycle hisOut_fp hsc).trans rfl
    rcases hy : splitVal C y with w | b
    · right; rw [hy] at hout; exact ⟨w, rfl, of_decide_eq_true hout⟩
    · left; congr 1; by_contra hne
      have hbs : b = !s := by cases b <;> cases s <;> simp_all
      have hc := splitComp C y; rw [hy, hbs] at hc
      cases s <;> [exact dupComp_true_ne_false C hc; exact (dupComp_true_ne_false C).symm hc]
  · rintro (hy | ⟨w, hy, hw⟩)
    · exact congrArg (splitGraph C s).faceOf (splitDart_ext C hy)
    · have hreach : ∀ n : ℕ, ∀ z : H.G.D, H.G.faceOf z = H.outerFace →
          (H.G.facePerm ^ n) z = H.G.facePerm⁻¹ C.wu →
          (dupFacePerm C).SameCycle (.inl z) (.inr true) ∨
            (dupFacePerm C).SameCycle (.inl z) (.inr false) := fun n ↦ by
        induction n with
        | zero =>
          intro z _ hz0; rw [pow_zero, Perm.one_apply] at hz0; subst hz0
          exact Or.inr ⟨1, by rw [zpow_one, dupFacePerm_inl_pred_wu]⟩
        | succ m ih =>
          intro z hzf hzm
          by_cases h1 : H.G.facePerm z = C.wu
          · have hz : z = H.G.facePerm⁻¹ C.wu := by
              rw [← h1, Perm.inv_def, H.G.facePerm.symm_apply_apply]
            exact hz ▸ Or.inr ⟨1, by rw [zpow_one, dupFacePerm_inl_pred_wu]⟩
          · by_cases h2 : H.G.facePerm z = C.wv
            · have hz : z = H.G.facePerm⁻¹ C.wv := by
                rw [← h2, Perm.inv_def, H.G.facePerm.symm_apply_apply]
              exact hz ▸ Or.inl ⟨1, by rw [zpow_one, dupFacePerm_inl_pred_wv]⟩
            · rw [pow_succ, Perm.mul_apply] at hzm
              rcases ih (H.G.facePerm z) ((H.G.faceOf_facePerm z).trans hzf) hzm with h | h
              · exact Or.inl
                  (SameCycle.trans ⟨1, by rw [zpow_one, dupFacePerm_inl_of_ne C h1 h2]⟩ h)
              · exact Or.inr
                  (SameCycle.trans ⟨1, by rw [zpow_one, dupFacePerm_inl_of_ne C h1 h2]⟩ h)
      have hpwu : H.G.faceOf (H.G.facePerm⁻¹ C.wu) = H.outerFace := by
        have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ C.wu)
        rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans C.hwu
      obtain ⟨n, _, hn⟩ := (H.G.faceOf_eq_faceOf_iff.mp (hw.trans hpwu.symm)
        ).exists_pos_pow_eq_of_mem_periodicPts (H.G.facePerm.injective.mem_periodicPts w)
      have hsc_comp {x₁ x₂ : H.G.D ⊕ Bool} (hsc : (dupFacePerm C).SameCycle x₁ x₂) :
          (dupRibbonGraph C).componentOf x₁ = (dupRibbonGraph C).componentOf x₂ := by
        rw [← dupRibbonGraph_facePerm] at hsc
        exact eq_of_sameCycle (dupRibbonGraph C).componentOf_facePerm hsc
      apply (splitGraph C s).faceOf_eq_faceOf_iff.mpr
      apply (splitGraph_sameCycle_facePerm C).mpr
      rw [dupRibbonGraph_facePerm, hy]; rcases hreach n w hw hn with h | h
      · cases s <;> [exact absurd ((hsc_comp h).symm.trans (hy ▸ splitComp C y))
          (dupComp_true_ne_false C); exact h]
      · cases s <;> [exact h; exact absurd ((hy ▸ splitComp C y).symm.trans (hsc_comp h))
          (dupComp_true_ne_false C)]

theorem splitInner_iff (s : Bool) (y : (splitGraph C s).D) :
    (splitGraph C s).faceOf y ≠ splitOuter C s ↔
      ∃ d : H.G.D, splitVal C y = .inl d ∧ H.G.faceOf d ≠ H.outerFace := by
  rw [ne_eq, splitOuter_iff]
  rcases hy : splitVal C y with d | b
  · simp only [Sum.inl_ne_inr, false_or]
    exact ⟨fun h ↦ ⟨d, rfl, fun hf ↦ h ⟨d, rfl, hf⟩⟩,
      fun ⟨_, hd', hf⟩ ⟨_, hw, hwf⟩ ↦
        hf ((Sum.inl.inj hd').symm ▸ Sum.inl.inj hw ▸ hwf)⟩
  · have hbs : b = s := by
      by_contra hne; have hb' : b = !s := by cases b <;> cases s <;> simp_all
      have hc := splitComp C y; rw [hy, hb'] at hc
      cases s <;> [exact dupComp_true_ne_false C hc; exact (dupComp_true_ne_false C).symm hc]
    subst hbs; simp

/-- Map from duplicated darts `H.G.D ⊕ Bool` to base vertices of `H.G`. -/
def dupBaseVertex (C : ChordData H) : H.G.D ⊕ Bool → H.G.Vertex
  | .inl d => H.G.vertexOf d
  | .inr true => H.G.vertexOf (H.G.edgeRev C.e)
  | .inr false => H.G.vertexOf C.e

@[simp] theorem dupBaseVertex_inl (C : ChordData H) (d : H.G.D) :
    dupBaseVertex C (.inl d) = H.G.vertexOf d := by rfl

@[simp] theorem dupBaseVertex_inr_true (C : ChordData H) :
    dupBaseVertex C (.inr true) = H.G.vertexOf (H.G.edgeRev C.e) := by rfl

@[simp] theorem dupBaseVertex_inr_false (C : ChordData H) :
    dupBaseVertex C (.inr false) = H.G.vertexOf C.e := by rfl

private theorem dupBaseVertex_rot (x : (dupRibbonGraph C).D) :
    dupBaseVertex C ((dupRibbonGraph C).rot x) = dupBaseVertex C x := by
  rcases x with d | b
  · by_cases h1 : d = C.wu
    · subst h1; rw [dupRibbonGraph_rot_inl_wu]; exact C.hu.symm
    · by_cases h2 : d = C.wv
      · subst h2; rw [dupRibbonGraph_rot_inl_wv]; exact C.hv.symm
      · by_cases h3 : H.G.rot d = C.e
        · have hd : d = H.G.rot⁻¹ C.e := by
            rw [← h3, Perm.inv_def, H.G.rot.symm_apply_apply]
          rw [hd, dupRibbonGraph_rot_inl_pred_e, ← hd]
          change H.G.vertexOf C.e = H.G.vertexOf d; rw [← h3, H.G.vertexOf_rot]
        · by_cases h4 : H.G.rot d = H.G.edgeRev C.e
          · have hd : d = H.G.rot⁻¹ (H.G.edgeRev C.e) := by
              rw [← h4, Perm.inv_def, H.G.rot.symm_apply_apply]
            rw [hd, dupRibbonGraph_rot_inl_pred_e', ← hd]
            change H.G.vertexOf (H.G.edgeRev C.e) = H.G.vertexOf d
            rw [← h4, H.G.vertexOf_rot]
          · rw [dupRibbonGraph_rot_inl_of_ne C h1 h2 h3 h4]; exact H.G.vertexOf_rot d
  · cases b <;> [rw [dupRibbonGraph_rot_inr_false]; rw [dupRibbonGraph_rot_inr_true]] <;>
      [exact (H.G.vertexOf_rot C.wu).trans C.hu; exact (H.G.vertexOf_rot C.wv).trans C.hv]

/-- Canonical vertex projection `(splitGraph C s).Vertex → H.G.Vertex`. -/
noncomputable def vProj (C : ChordData H) (s : Bool) :
    (splitGraph C s).Vertex → H.G.Vertex :=
  Quotient.lift (fun y : (splitGraph C s).D ↦ dupBaseVertex C (splitVal C y)) fun _ _ hsc ↦
    eq_of_sameCycle (dupBaseVertex_rot C) ((splitGraph_sameCycle_rot C).mp hsc)

@[simp] theorem vProj_vertexOf (s : Bool) (y : (splitGraph C s).D) :
    vProj C s ((splitGraph C s).vertexOf y) = dupBaseVertex C (splitVal C y) := by rfl

private theorem dupRot_sameCycle_end (b : Bool) {x : (dupRibbonGraph C).D}
    (hx : dupBaseVertex C x = dupBaseVertex C (.inr b)) :
    (dupRibbonGraph C).rot.SameCycle x (.inl (if b then C.wv else C.wu)) ∨
      (dupRibbonGraph C).rot.SameCycle x (.inr b) := by
  let w₀ := if b then C.wv else C.wu
  let e₀ := if b then H.G.edgeRev C.e else C.e
  have hw₀v : H.G.vertexOf w₀ = dupBaseVertex C (.inr b) := by
    cases b <;> [exact C.hu; exact C.hv]
  rcases x with d | b'
  · have hwalk : ∀ n : ℕ, ∀ z : H.G.D, H.G.vertexOf z = dupBaseVertex C (.inr b) →
        (H.G.rot ^ n) z = w₀ →
        (dupRibbonGraph C).rot.SameCycle (.inl z) (.inl w₀) ∨
          (dupRibbonGraph C).rot.SameCycle (.inl z) (.inr b) := fun n ↦ by
      induction n with
      | zero =>
        intro z _ hz0; rw [pow_zero, Perm.one_apply] at hz0; subst hz0
        exact Or.inl (.refl _ _)
      | succ m ih =>
        intro z hzv hzm
        by_cases hzw : z = w₀
        · subst hzw; exact Or.inl (.refl _ _)
        · by_cases hre : H.G.rot z = e₀
          · have hd : z = H.G.rot⁻¹ e₀ := by
              rw [← hre, Perm.inv_def, H.G.rot.symm_apply_apply]
            subst hd; right; refine ⟨1, ?_⟩; rw [zpow_one]
            cases b <;> [exact dupRibbonGraph_rot_inl_pred_e C;
              exact dupRibbonGraph_rot_inl_pred_e' C]
          · have hstep : (dupRibbonGraph C).rot (.inl z) = .inl (H.G.rot z) := by
              cases b
              · exact dupRibbonGraph_rot_inl_of_ne C hzw
                  (fun h ↦ C.huv (hzv.symm.trans ((congrArg H.G.vertexOf h).trans C.hv))) hre
                  (fun h ↦ C.huv (hzv.symm.trans ((H.G.vertexOf_rot z).symm.trans
                    (congrArg H.G.vertexOf h))))
              · exact dupRibbonGraph_rot_inl_of_ne C
                  (fun h ↦ C.huv (((congrArg H.G.vertexOf h).trans C.hu).symm.trans hzv)) hzw
                  (fun h ↦ C.huv ((congrArg H.G.vertexOf h).symm.trans
                    ((H.G.vertexOf_rot z).trans hzv))) hre
            rw [pow_succ, Perm.mul_apply] at hzm
            rcases ih (H.G.rot z) ((H.G.vertexOf_rot z).trans hzv) hzm with h | h
            · exact Or.inl (SameCycle.trans ⟨1, by rw [zpow_one]; exact hstep⟩ h)
            · exact Or.inr (SameCycle.trans ⟨1, by rw [zpow_one]; exact hstep⟩ h)
    obtain ⟨n, _, hn⟩ := (H.G.vertexOf_eq_vertexOf_iff.mp (hx.trans hw₀v.symm)
      ).exists_pos_pow_eq_of_mem_periodicPts (H.G.rot.injective.mem_periodicPts d)
    exact hwalk n d hx hn
  · by_cases hbb : b' = b
    · subst hbb; exact Or.inr (.refl _ _)
    · exfalso; cases b <;> cases b' <;> simp_all [dupBaseVertex, C.huv, C.huv.symm]

theorem dupRot_sameCycle_of_ne {d₁ d₂ : H.G.D} (hv : H.G.vertexOf d₁ = H.G.vertexOf d₂)
    (hu : H.G.vertexOf d₁ ≠ H.G.vertexOf C.e)
    (hve : H.G.vertexOf d₁ ≠ H.G.vertexOf (H.G.edgeRev C.e)) :
    (dupRibbonGraph C).rot.SameCycle (.inl d₁) (.inl d₂) := by
  let S := {z : H.G.D // H.G.vertexOf z = H.G.vertexOf d₁}
  let rotS : Perm S := H.G.rot.subtypePerm fun z ↦ by rw [H.G.vertexOf_rot]
  have hsemi (z : S) : (.inl (rotS z).1 : (dupRibbonGraph C).D) =
      (dupRibbonGraph C).rot (.inl z.1) :=
    (dupRibbonGraph_rot_inl_of_ne C
      (fun h ↦ hu (z.2.symm.trans ((congrArg H.G.vertexOf h).trans C.hu)))
      (fun h ↦ hve (z.2.symm.trans ((congrArg H.G.vertexOf h).trans C.hv)))
      (fun h ↦ hu (z.2.symm.trans ((H.G.vertexOf_rot z.1).symm.trans (congrArg H.G.vertexOf h))))
      (fun h ↦ hve (z.2.symm.trans ((H.G.vertexOf_rot z.1).symm.trans
        (congrArg H.G.vertexOf h))))).symm
  obtain ⟨k, hk⟩ := H.G.vertexOf_eq_vertexOf_iff.mp hv
  have hz := semiconj_zpow (σ := rotS) (τ := (dupRibbonGraph C).rot)
    (g := fun z : S ↦ (.inl z.1 : (dupRibbonGraph C).D)) hsemi k ⟨d₁, rfl⟩
  have hsub := semiconj_zpow (σ := rotS) (τ := H.G.rot) (g := Subtype.val)
    (fun _ ↦ rfl) k ⟨d₁, rfl⟩
  exact ⟨k, hz.symm.trans (congrArg Sum.inl (hsub.trans hk))⟩

theorem vProj_injective (s : Bool) : Function.Injective (vProj C s) := by
  have hsc_comp {a b : (dupRibbonGraph C).D} (h : (dupRibbonGraph C).rot.SameCycle a b) :=
    eq_of_sameCycle (dupRibbonGraph C).componentOf_rot h
  intro q₁ q₂ hq
  obtain ⟨y₁, rfl⟩ := (splitGraph C s).vertexOf_surjective q₁
  obtain ⟨y₂, rfl⟩ := (splitGraph C s).vertexOf_surjective q₂
  apply (splitGraph C s).vertexOf_eq_vertexOf_iff.mpr; apply (splitGraph_sameCycle_rot C).mpr
  rw [vProj_vertexOf, vProj_vertexOf] at hq
  by_cases hu : dupBaseVertex C (splitVal C y₁) = H.G.vertexOf C.e
  · have h₁ := dupRot_sameCycle_end C false hu
    have h₂ := dupRot_sameCycle_end C false (hq.symm.trans hu)
    cases s
    · exact (h₁.resolve_left fun hc ↦ dupComp_true_ne_false C
          ((comp_inl_wu C).symm.trans ((hsc_comp hc).symm.trans (splitComp C y₁)))).trans
        (h₂.resolve_left fun hc ↦ dupComp_true_ne_false C
          ((comp_inl_wu C).symm.trans ((hsc_comp hc).symm.trans (splitComp C y₂)))).symm
    · exact (h₁.resolve_right fun hc ↦ dupComp_true_ne_false C
          ((splitComp C y₁).symm.trans (hsc_comp hc))).trans
        (h₂.resolve_right fun hc ↦ dupComp_true_ne_false C
          ((splitComp C y₂).symm.trans (hsc_comp hc))).symm
  · by_cases hv : dupBaseVertex C (splitVal C y₁) = H.G.vertexOf (H.G.edgeRev C.e)
    · have h₁ := dupRot_sameCycle_end C true hv
      have h₂ := dupRot_sameCycle_end C true (hq.symm.trans hv)
      cases s
      · exact (h₁.resolve_right fun hc ↦ dupComp_true_ne_false C
            ((hsc_comp hc).symm.trans (splitComp C y₁))).trans
          (h₂.resolve_right fun hc ↦ dupComp_true_ne_false C
            ((hsc_comp hc).symm.trans (splitComp C y₂))).symm
      · exact (h₁.resolve_left fun hc ↦ dupComp_true_ne_false C
            ((splitComp C y₁).symm.trans ((hsc_comp hc).trans (comp_inl_wv C)))).trans
          (h₂.resolve_left fun hc ↦ dupComp_true_ne_false C
            ((splitComp C y₂).symm.trans ((hsc_comp hc).trans (comp_inl_wv C)))).symm
    · rcases hy₁ : splitVal C y₁ with d₁ | b₁ <;> rcases hy₂ : splitVal C y₂ with d₂ | b₂
      · rw [hy₁] at hu hv hq; rw [hy₂] at hq; exact dupRot_sameCycle_of_ne C hq hu hv
      · exfalso; rw [hy₂] at hq; cases b₂ <;> [exact hu hq; exact hv hq]
      · exfalso; rw [hy₁] at hu hv; cases b₁ <;> [exact hu rfl; exact hv rfl]
      · exfalso; rw [hy₁] at hu hv; cases b₁ <;> [exact hu rfl; exact hv rfl]

/-- Orientation flag pulled back onto `H.G.D ⊕ Bool`, reversing orientation on the new chord
copies. -/
def dupIsFwd (C : ChordData H) : H.G.D ⊕ Bool → Bool
  | .inl d => H.isFwd d
  | .inr true => !H.isFwd C.e
  | .inr false => !H.isFwd (H.G.edgeRev C.e)

/-- `ZMod 3` edge type pulled back onto `H.G.D ⊕ Bool`. -/
def dupEdgeType (C : ChordData H) : H.G.D ⊕ Bool → ZMod 3
  | .inl d => H.edgeType d
  | .inr true => H.edgeType C.e
  | .inr false => H.edgeType (H.G.edgeRev C.e)

theorem splitHalf_props (s : Bool) :
    (∀ y : (splitGraph C s).D, (splitGraph C s).faceOf y = splitOuter C s →
      (splitGraph C s).faceOf ((splitGraph C s).edgeRev y) ≠ splitOuter C s) ∧
    (∀ y₁ y₂ : (splitGraph C s).D,
      (splitGraph C s).faceOf y₁ = splitOuter C s →
      (splitGraph C s).faceOf y₂ = splitOuter C s →
      (splitGraph C s).vertexOf y₁ = (splitGraph C s).vertexOf y₂ → y₁ = y₂) ∧
    (splitGraph C s).IsInnerFaceConsistent {splitOuter C s}
      (fun y ↦ dupIsFwd C (splitVal C y)) ∧
    (∀ y : (splitGraph C s).D,
      dupEdgeType C (splitVal C ((splitGraph C s).edgeRev y)) = dupEdgeType C (splitVal C y)) ∧
    (∀ (y : (splitGraph C s).D) (L : DessinLabel),
      H.label (vProj C s ((splitGraph C s).vertexOf y)) = some L →
      dupEdgeType C (splitVal C y) = L.outEdgeType (dupIsFwd C (splitVal C y))) ∧
    (∀ y : (splitGraph C s).D,
      H.label (vProj C s ((splitGraph C s).vertexOf y)) = none →
      (splitGraph C s).faceOf y ≠ splitOuter C s →
      dupEdgeType C (splitVal C ((splitGraph C s).rot y)) = dupEdgeType C (splitVal C y)) ∧
    (∀ f : (splitGraph C s).Face, f ≠ splitOuter C s →
      ∃ y : (splitGraph C s).D, (splitGraph C s).faceOf y = f ∧
        H.label (vProj C s ((splitGraph C s).vertexOf y)) ≠ none) := by
  have hno_both {y : (splitGraph C s).D} {w : H.G.D} (hw : H.G.faceOf w = H.outerFace)
      (hyw : splitVal C y = .inl w) (hbv : H.G.vertexOf w = dupBaseVertex C (.inr s)) : False := by
    have hc := splitComp C y; rw [hyw] at hc
    cases s
    · rw [H.outerFace_simple w C.wu hw C.hwu (hbv.trans C.hu.symm)] at hc
      exact dupComp_true_ne_false C ((comp_inl_wu C).symm.trans hc)
    · rw [H.outerFace_simple w C.wv hw C.hwv (hbv.trans C.hv.symm)] at hc
      exact dupComp_true_ne_false C (hc.symm.trans (comp_inl_wv C))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; rw [splitInner_iff]
    rcases (splitOuter_iff C s y).mp hy with hys | ⟨w, hyw, hw⟩
    · rw [splitGraph_edgeRev_val, hys]
      cases s <;> [exact ⟨H.G.edgeRev C.e, rfl, C.he'⟩; exact ⟨C.e, rfl, C.he⟩]
    · have hne := C.not_outer_e hw
      exact ⟨H.G.edgeRev w,
        by rw [splitGraph_edgeRev_val, hyw, dupEdgeRev_inl_of_ne C hne.1 hne.2],
        H.outerFace_edgeRev_ne w hw⟩
  · intro y₁ y₂ h₁ h₂ hv
    have hbv : dupBaseVertex C (splitVal C y₁) = dupBaseVertex C (splitVal C y₂) := by
      simpa using congrArg (vProj C s) hv
    apply splitDart_ext C
    rcases (splitOuter_iff C s y₁).mp h₁ with r₁ | ⟨w₁, r₁, hw₁⟩ <;>
      rcases (splitOuter_iff C s y₂).mp h₂ with r₂ | ⟨w₂, r₂, hw₂⟩
    · exact r₁.trans r₂.symm
    · rw [r₁, r₂] at hbv; exact absurd hbv.symm (hno_both hw₂ r₂)
    · rw [r₁, r₂] at hbv; exact absurd hbv (hno_both hw₁ r₁)
    · rw [r₁, r₂] at hbv ⊢; exact congrArg Sum.inl (H.outerFace_simple w₁ w₂ hw₁ hw₂ hbv)
  · refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
    · change dupIsFwd C (splitVal C ((splitGraph C s).edgeRev y)) = !dupIsFwd C (splitVal C y)
      rw [splitGraph_edgeRev_val]
      rcases splitVal C y with d | b
      · by_cases h1 : d = C.e
        · subst h1; rw [dupEdgeRev_inl_e]; rfl
        · by_cases h2 : d = H.G.edgeRev C.e
          · subst h2; rw [dupEdgeRev_inl_e']; rfl
          · rw [dupEdgeRev_inl_of_ne C h1 h2]; exact H.innerFaceConsistent_isFwd.1 d
      · cases b <;> simp [dupIsFwd, dupEdgeRev_inr_true, dupEdgeRev_inr_false]
    · obtain ⟨d, hyd, hd⟩ := (splitInner_iff C s y).mp (by simpa using hy)
      have hfp : splitVal C ((splitGraph C s).facePerm y) = .inl (H.G.facePerm d) := by
        rw [splitGraph_facePerm_val, hyd, dupRibbonGraph_facePerm]
        exact dupFacePerm_inl_of_ne C (fun h ↦ hd (by rw [← H.G.faceOf_facePerm, h, C.hwu]))
          (fun h ↦ hd (by rw [← H.G.faceOf_facePerm, h, C.hwv]))
      change dupIsFwd C (splitVal C ((splitGraph C s).facePerm y)) = dupIsFwd C (splitVal C y)
      rw [hfp, hyd]; exact H.innerFaceConsistent_isFwd.2 d (by simp [hd])
  · intro y; rw [splitGraph_edgeRev_val]
    rcases splitVal C y with d | b
    · by_cases h1 : d = C.e
      · subst h1; rw [dupEdgeRev_inl_e]; rfl
      · by_cases h2 : d = H.G.edgeRev C.e
        · subst h2; rw [dupEdgeRev_inl_e']; rfl
        · rw [dupEdgeRev_inl_of_ne C h1 h2]; exact H.edgeType_edgeRev d
    · cases b <;> rfl
  · intro y L hL; rw [vProj_vertexOf] at hL
    rcases hy : splitVal C y with d | b <;> rw [hy] at hL
    · exact H.edgeType_label d L hL
    · cases b
      · change H.edgeType (H.G.edgeRev C.e) = L.outEdgeType (!H.isFwd (H.G.edgeRev C.e))
        rw [H.edgeType_edgeRev, H.innerFaceConsistent_isFwd.1, Bool.not_not]
        exact H.edgeType_label C.e L hL
      · change H.edgeType C.e = L.outEdgeType (!H.isFwd C.e)
        rw [← H.edgeType_edgeRev C.e, ← H.innerFaceConsistent_isFwd.1 C.e]
        exact H.edgeType_label (H.G.edgeRev C.e) L hL
  · intro y hL hy
    obtain ⟨d, hyd, hd⟩ := (splitInner_iff C s y).mp hy
    rw [vProj_vertexOf, hyd] at hL
    have hunl := H.edgeType_unlabeled d hL hd
    rw [splitGraph_rot_val, hyd]
    by_cases h3 : H.G.rot d = C.e
    · have hd_eq : d = H.G.rot⁻¹ C.e := by
        rw [← h3, Perm.inv_def, H.G.rot.symm_apply_apply]
      rw [hd_eq, dupRibbonGraph_rot_inl_pred_e, ← hd_eq]
      change H.edgeType (H.G.edgeRev C.e) = H.edgeType d
      rw [H.edgeType_edgeRev, ← h3]; exact hunl
    · by_cases h4 : H.G.rot d = H.G.edgeRev C.e
      · have hd_eq : d = H.G.rot⁻¹ (H.G.edgeRev C.e) := by
          rw [← h4, Perm.inv_def, H.G.rot.symm_apply_apply]
        rw [hd_eq, dupRibbonGraph_rot_inl_pred_e', ← hd_eq]
        change H.edgeType C.e = H.edgeType d
        rw [← H.edgeType_edgeRev C.e, ← h4]; exact hunl
      · rw [dupRibbonGraph_rot_inl_of_ne C
          (fun h ↦ hd ((congrArg H.G.faceOf h).trans C.hwu))
          (fun h ↦ hd ((congrArg H.G.faceOf h).trans C.hwv)) h3 h4]
        exact hunl
  · intro f hf
    obtain ⟨y, rfl⟩ := (splitGraph C s).faceOf_surjective f
    obtain ⟨d, hyd, hd⟩ := (splitInner_iff C s y).mp hf
    obtain ⟨z, hzf, hzl⟩ := H.inner_face_has_labeled (H.G.faceOf d) hd
    let I := {x : H.G.D // H.G.faceOf x ≠ H.outerFace}
    let fpI : Perm I := H.G.facePerm.subtypePerm fun x ↦ by rw [H.G.faceOf_facePerm]
    have hsemi (x : I) : (.inl (fpI x).1 : (dupRibbonGraph C).D) =
        (dupRibbonGraph C).facePerm (.inl x.1) := by
      rw [dupRibbonGraph_facePerm]
      exact (dupFacePerm_inl_of_ne C
        (fun h ↦ x.2 (by rw [← H.G.faceOf_facePerm, h, C.hwu]))
        (fun h ↦ x.2 (by rw [← H.G.faceOf_facePerm, h, C.hwv]))).symm
    obtain ⟨k, hk⟩ := H.G.faceOf_eq_faceOf_iff.mp hzf.symm
    have hz' := semiconj_zpow (σ := fpI) (τ := (dupRibbonGraph C).facePerm)
      (g := fun x : I ↦ (.inl x.1 : (dupRibbonGraph C).D)) hsemi k ⟨d, hd⟩
    have hsub := semiconj_zpow (σ := fpI) (τ := H.G.facePerm) (g := Subtype.val)
      (fun _ ↦ rfl) k ⟨d, hd⟩
    have hsc : (dupRibbonGraph C).facePerm.SameCycle (.inl d) (.inl z) :=
      ⟨k, hz'.symm.trans (congrArg Sum.inl (hsub.trans hk))⟩
    have hzc : (dupRibbonGraph C).componentOf (.inl z) = dupComp C s :=
      (eq_of_sameCycle (dupRibbonGraph C).componentOf_facePerm hsc.symm).trans
        (hyd ▸ splitComp C y)
    exact ⟨mkSplit C (.inl z) hzc, (splitGraph C s).faceOf_eq_faceOf_iff.mpr
      ((splitGraph_sameCycle_facePerm C).mpr (hyd ▸ hsc.symm)),
      by simpa [dupBaseVertex] using hzl⟩

/-- One half (`s = true` or `s = false`) obtained by cutting `H` along the chord `C.e`. -/
@[expose] noncomputable def splitHalf (C : ChordData H) (s : Bool) : HalfDessin.{u} where
  G := splitGraph C s
  isPlanar := splitGraph_isPlanar C s
  outerFace := splitOuter C s
  outerFace_edgeRev_ne := (splitHalf_props C s).1
  outerFace_simple := (splitHalf_props C s).2.1
  isFwd := fun y ↦ dupIsFwd C (splitVal C y)
  innerFaceConsistent_isFwd := (splitHalf_props C s).2.2.1
  label := fun q ↦ H.label (vProj C s q)
  edgeType := fun y ↦ dupEdgeType C (splitVal C y)
  edgeType_edgeRev := (splitHalf_props C s).2.2.2.1
  edgeType_label := (splitHalf_props C s).2.2.2.2.1
  edgeType_unlabeled := (splitHalf_props C s).2.2.2.2.2.1
  inner_face_has_labeled := (splitHalf_props C s).2.2.2.2.2.2

@[simp] theorem splitHalf_G (C : ChordData H) (s : Bool) :
    (splitHalf C s).G = splitGraph C s := rfl

@[simp] theorem splitHalf_outerFace (C : ChordData H) (s : Bool) :
    (splitHalf C s).outerFace = splitOuter C s := rfl

@[simp] theorem splitHalf_label (C : ChordData H) (s : Bool) (q : (splitGraph C s).Vertex) :
    (splitHalf C s).label q = H.label (vProj C s q) := rfl

theorem isBoundaryVertex_split_iff (s : Bool) (q : (splitGraph C s).Vertex) :
    IsBoundaryVertex (splitGraph C s) (splitOuter C s) q ↔
      IsBoundaryVertex H.G H.outerFace (vProj C s q) := by
  constructor
  · rintro ⟨y, hyf, rfl⟩; rw [vProj_vertexOf]
    rcases (splitOuter_iff C s y).mp hyf with hy | ⟨w, hy, hw⟩
    · rw [hy]; cases s <;> [exact ⟨C.wu, C.hwu, C.hu⟩; exact ⟨C.wv, C.hwv, C.hv⟩]
    · rw [hy]; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, hwv⟩
    by_cases hu : vProj C s q = H.G.vertexOf C.e
    · cases s
      · exact ⟨mkSplit C (.inr false) rfl, rfl, vProj_injective C false hu.symm⟩
      · exact ⟨mkSplit C (.inl C.wu) (comp_inl_wu C),
          (splitOuter_iff C true _).mpr (Or.inr ⟨C.wu, rfl, C.hwu⟩),
          vProj_injective C true (C.hu.trans hu.symm)⟩
    · by_cases hv : vProj C s q = H.G.vertexOf (H.G.edgeRev C.e)
      · cases s
        · exact ⟨mkSplit C (.inl C.wv) (comp_inl_wv C),
            (splitOuter_iff C false _).mpr (Or.inr ⟨C.wv, rfl, C.hwv⟩),
            vProj_injective C false (C.hv.trans hv.symm)⟩
        · exact ⟨mkSplit C (.inr true) rfl, rfl, vProj_injective C true hv.symm⟩
      · obtain ⟨y, rfl⟩ := (splitGraph C s).vertexOf_surjective q
        rw [vProj_vertexOf] at hwv hu hv
        rcases hy : splitVal C y with d | b
        · rw [hy] at hwv hu hv
          have hsc := dupRot_sameCycle_of_ne C hwv.symm hu hv
          have hwc : (dupRibbonGraph C).componentOf (.inl w) = dupComp C s :=
            (eq_of_sameCycle (dupRibbonGraph C).componentOf_rot hsc.symm).trans
              (hy ▸ splitComp C y)
          exact ⟨mkSplit C (.inl w) hwc, (splitOuter_iff C s _).mpr (Or.inr ⟨w, rfl, hw⟩),
            vProj_injective C s (by simpa [hy, dupBaseVertex] using hwv)⟩
        · exfalso; rw [hy] at hu hv; cases b <;> [exact hu rfl; exact hv rfl]

theorem vertexDegree_split_of_ne {s : Bool} {q : (splitGraph C s).Vertex}
    (hu : vProj C s q ≠ H.G.vertexOf C.e)
    (hv : vProj C s q ≠ H.G.vertexOf (H.G.edgeRev C.e)) :
    (splitGraph C s).vertexDegree q = H.G.vertexDegree (vProj C s q) := by
  obtain ⟨y₀, rfl⟩ := (splitGraph C s).vertexOf_surjective q
  rw [vProj_vertexOf] at hu hv ⊢
  rcases hy₀ : splitVal C y₀ with d₀ | b₀
  · rw [hy₀] at hu hv
    have hd₀u : H.G.vertexOf d₀ ≠ H.G.vertexOf C.e := hu
    have hd₀v : H.G.vertexOf d₀ ≠ H.G.vertexOf (H.G.edgeRev C.e) := hv
    change (splitGraph C s).vertexDegree ((splitGraph C s).vertexOf y₀) =
      H.G.vertexDegree (H.G.vertexOf d₀)
    rw [(splitGraph C s).vertexDegree_def, H.G.vertexDegree_def]
    refine card_bij (fun y _ ↦ match splitVal C y with | .inl d => d | .inr _ => d₀)
      (fun y hy ↦ by
        have hbv : dupBaseVertex C (splitVal C y) = H.G.vertexOf d₀ := by
          simpa [hy₀, dupBaseVertex] using congrArg (vProj C s) (mem_filter.mp hy).2
        rcases h : splitVal C y with d | b
        · rw [h] at hbv; exact mem_filter.mpr ⟨mem_univ _, hbv⟩
        · exfalso; rw [h] at hbv; cases b <;> [exact hd₀u hbv.symm; exact hd₀v hbv.symm])
      (fun y₁ h₁ y₂ h₂ heq ↦ by
        have hbv₁ : dupBaseVertex C (splitVal C y₁) = H.G.vertexOf d₀ := by
          simpa [hy₀, dupBaseVertex] using congrArg (vProj C s) (mem_filter.mp h₁).2
        have hbv₂ : dupBaseVertex C (splitVal C y₂) = H.G.vertexOf d₀ := by
          simpa [hy₀, dupBaseVertex] using congrArg (vProj C s) (mem_filter.mp h₂).2
        apply splitDart_ext C
        rcases r₁ : splitVal C y₁ with d₁ | b₁ <;> rcases r₂ : splitVal C y₂ with d₂ | b₂
        · simp only [r₁, r₂] at heq; exact congrArg Sum.inl heq
        · exfalso; rw [r₂] at hbv₂; cases b₂ <;> [exact hd₀u hbv₂.symm; exact hd₀v hbv₂.symm]
        · exfalso; rw [r₁] at hbv₁; cases b₁ <;> [exact hd₀u hbv₁.symm; exact hd₀v hbv₁.symm]
        · exfalso; rw [r₁] at hbv₁; cases b₁ <;> [exact hd₀u hbv₁.symm; exact hd₀v hbv₁.symm])
      fun d hd ↦ by
        have hdv : H.G.vertexOf d = H.G.vertexOf d₀ := (mem_filter.mp hd).2
        have hsc := dupRot_sameCycle_of_ne C hdv.symm hd₀u hd₀v
        have hdc : (dupRibbonGraph C).componentOf (.inl d) = dupComp C s :=
          (eq_of_sameCycle (dupRibbonGraph C).componentOf_rot hsc.symm).trans
            (hy₀ ▸ splitComp C y₀)
        exact ⟨mkSplit C (.inl d) hdc, mem_filter.mpr ⟨mem_univ _,
          vProj_injective C s (by simpa [hy₀, dupBaseVertex] using hdv)⟩, rfl⟩
  · exfalso; rw [hy₀] at hu hv; cases b₀ <;> [exact hu rfl; exact hv rfl]

theorem vertexDegree_split_end (b : Bool) :
    ∃ (qt : (splitGraph C true).Vertex) (qf : (splitGraph C false).Vertex),
      vProj C true qt = dupBaseVertex C (.inr b) ∧
      vProj C false qf = dupBaseVertex C (.inr b) ∧
      (splitGraph C true).vertexDegree qt + (splitGraph C false).vertexDegree qf =
        H.G.vertexDegree (dupBaseVertex C (.inr b)) + 1 ∧
      2 ≤ (splitGraph C true).vertexDegree qt ∧
      2 ≤ (splitGraph C false).vertexDegree qf := by
  classical
  let z := dupBaseVertex C (.inr b)
  let comp : H.G.D ⊕ Bool → (dupRibbonGraph C).ConnectedComponent := (dupRibbonGraph C).componentOf
  let UZ : Finset (H.G.D ⊕ Bool) := univ.filter fun x ↦ dupBaseVertex C x = z
  have hUZ_card : UZ.card = H.G.vertexDegree z + 1 := by
    have h1 : UZ = insert (.inr b)
        ((univ.filter fun d : H.G.D ↦ H.G.vertexOf d = z).map Function.Embedding.inl) := by
      ext (d | b')
      · simp only [UZ, mem_filter, mem_univ, true_and, mem_insert, reduceCtorEq, mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, false_or]; rfl
      · simp only [UZ, mem_filter, mem_univ, true_and, mem_insert, Sum.inr.injEq, mem_map,
          Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, or_false]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne
        cases b <;> cases b' <;> simp_all [z, dupBaseVertex, C.huv, C.huv.symm]
    rw [h1, card_insert_of_notMem (by simp), card_map, H.G.vertexDegree_def]
  have hside (s : Bool) (qs : (splitGraph C s).Vertex) (hqs : vProj C s qs = z) :
      (splitGraph C s).vertexDegree qs = (UZ.filter fun x ↦ comp x = dupComp C s).card := by
    rw [(splitGraph C s).vertexDegree_def]
    refine card_bij (fun y _ ↦ splitVal C y)
      (fun y hy ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (congrArg (vProj C s) (mem_filter.mp hy).2).trans hqs⟩, splitComp C y⟩)
      (fun _ _ _ _ h ↦ splitDart_ext C h)
      fun x hx ↦ ⟨mkSplit C x (mem_filter.mp hx).2, mem_filter.mpr ⟨mem_univ _,
        vProj_injective C s ((mem_filter.mp (mem_filter.mp hx).1).2.trans hqs.symm)⟩, rfl⟩
  have hsum_deg (qt : (splitGraph C true).Vertex) (hqt : vProj C true qt = z)
      (qf : (splitGraph C false).Vertex) (hqf : vProj C false qf = z) :
      (splitGraph C true).vertexDegree qt + (splitGraph C false).vertexDegree qf =
        H.G.vertexDegree z + 1 := by
    have hp := card_filter_add_card_filter_not (s := UZ) (fun x ↦ comp x = dupComp C true)
    have hnot : (UZ.filter fun x ↦ ¬ comp x = dupComp C true).card =
        (UZ.filter fun x ↦ comp x = dupComp C false).card := by
      congr 1; ext x; simp only [mem_filter]; refine and_congr_right fun _ ↦
        ⟨fun hn ↦ (dupRibbonGraph_componentOf_cases C x).resolve_left hn,
         fun hf ht ↦ dupComp_true_ne_false C (ht.symm.trans hf)⟩
    rw [hside true qt hqt, hside false qf hqf, ← hUZ_card, ← hp, ← hnot]
  have htwo {s : Bool} (y₁ y₂ : (splitGraph C s).D) (hne : splitVal C y₁ ≠ splitVal C y₂)
      (hv : vProj C s ((splitGraph C s).vertexOf y₂) =
        vProj C s ((splitGraph C s).vertexOf y₁)) :
      2 ≤ (splitGraph C s).vertexDegree ((splitGraph C s).vertexOf y₁) := by
    rw [(splitGraph C s).vertexDegree_def]
    have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (congrArg (splitVal C) h)
    refine le_trans (by simp [hy_ne] : 2 ≤ ({y₁, y₂} : Finset _).card) (card_le_card ?_)
    intro y hy; rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    · rw [mem_singleton.mp hy]
      exact mem_filter.mpr ⟨mem_univ _, vProj_injective C s hv⟩
  cases b
  · have hru_c : (dupRibbonGraph C).componentOf (.inl (H.G.rot C.wu)) = dupComp C false := by
      have h := (dupRibbonGraph C).componentOf_rot (.inr false)
      rwa [dupRibbonGraph_rot_inr_false] at h
    let y_e := mkSplit C (.inl C.e) (comp_inl_e C)
    let y_wu := mkSplit C (.inl C.wu) (comp_inl_wu C)
    let y_rf := mkSplit C (.inr false) rfl
    let y_ru := mkSplit C (.inl (H.G.rot C.wu)) hru_c
    refine ⟨(splitGraph C true).vertexOf y_e, (splitGraph C false).vertexOf y_rf, rfl, rfl,
      hsum_deg _ rfl _ rfl,
      htwo y_e y_wu (fun h ↦ C.he (by rw [Sum.inl.inj h, C.hwu])) C.hu,
      htwo y_rf y_ru Sum.inr_ne_inl ((H.G.vertexOf_rot C.wu).trans C.hu)⟩
  · have hrv_c : (dupRibbonGraph C).componentOf (.inl (H.G.rot C.wv)) = dupComp C true := by
      have h := (dupRibbonGraph C).componentOf_rot (.inr true)
      rwa [dupRibbonGraph_rot_inr_true] at h
    let y_rt := mkSplit C (.inr true) rfl
    let y_rv := mkSplit C (.inl (H.G.rot C.wv)) hrv_c
    let y_e' := mkSplit C (.inl (H.G.edgeRev C.e)) (comp_inl_e' C)
    let y_wv := mkSplit C (.inl C.wv) (comp_inl_wv C)
    refine ⟨(splitGraph C true).vertexOf y_rt, (splitGraph C false).vertexOf y_e', rfl, rfl,
      hsum_deg _ rfl _ rfl,
      htwo y_rt y_rv Sum.inr_ne_inl ((H.G.vertexOf_rot C.wv).trans C.hv),
      htwo y_e' y_wv (fun h ↦ C.he' (by rw [Sum.inl.inj h, C.hwv])) C.hv⟩

end ChordDuplication

end Papers.arxiv_2409_01651
