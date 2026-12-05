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

public import Papers.arxiv_2409_01651.DessinSurgeryTypeI

/-!
# Type (II) Boundary-Interior Contraction Surgeries

Implements the Type (II) contraction surgery on `ValidState m` using `contractRG`
(`arXiv:2409.01651v1`, Section 3), showing that every `IsIntNormalized` state can be deformed
while preserving `IsIntNormalized` and `StepRel` into a state satisfying `IsBdryNormalized` and
`HasNoTypeII` (`reduceTypeII`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

/-! ### 1. Contraction Helpers on `contractRG` -/

private theorem contractRG_facePerm_val (M : RibbonGraph.{0}) (e : M.D) (x : (contractRG M e).D) :
    ((contractRG M e).facePerm x).1 =
      M.edgeRev (skipStep M.facePerm e (M.edgeRev e) (M.edgeRev x.1)) := by
  let e' : M.dual.D := e
  let N := M.dual.deleteEdge e'
  let x₁ : N.D := x
  have hfp : N.dual.facePerm x₁ = N.edgeRev (N.rot (N.edgeRev x₁)) := by
    have h0 := congrArg (fun p : Perm N.D ↦ p x₁) N.facePerm_dual
    rwa [Perm.mul_apply, Perm.mul_apply] at h0
  have hval : (N.dual.facePerm x₁).1 = M.dual.edgeRev (N.rot (N.edgeRev x₁)).1 :=
    congrArg Subtype.val hfp
  have h3 : (N.rot (N.edgeRev x₁)).1 =
      skipStep M.dual.rot e' (M.dual.edgeRev e') (N.edgeRev x₁).1 :=
    M.dual.deleteEdge_rot_apply e' (N.edgeRev x₁)
  have h5 : (N.edgeRev x₁).1 = M.dual.edgeRev x₁.1 :=
    M.dual.deleteEdge_edgeRev_apply e' x₁
  have h2 : M.dual.edgeRev = M.edgeRev := M.edgeRev_dual
  have h4 : M.dual.rot = M.facePerm := M.rot_dual
  have h0 : ((contractRG M e).facePerm x).1 = (N.dual.facePerm x₁).1 := rfl
  rw [h0, hval, h3, h5]
  simp only [h2, h4]
  rfl

private theorem contractRG_facePerm_of_ne (M : RibbonGraph.{0}) (e : M.D) (x : (contractRG M e).D)
    (h1 : M.facePerm (M.edgeRev x.1) ≠ e) (h2 : M.facePerm (M.edgeRev x.1) ≠ M.edgeRev e) :
    ((contractRG M e).facePerm x).1 = M.edgeRev (M.facePerm (M.edgeRev x.1)) := by
  rw [contractRG_facePerm_val, skipStep_def, ite_eq_left ⟨h1, h2⟩]

private theorem contractRG_facePerm_of_eq_e (M : RibbonGraph.{0}) (e : M.D)
    (x : (contractRG M e).D) (h1 : M.facePerm (M.edgeRev x.1) = e)
    (h1' : M.facePerm e ≠ e) (h2' : M.facePerm e ≠ M.edgeRev e) :
    ((contractRG M e).facePerm x).1 = M.edgeRev (M.facePerm e) := by
  rw [contractRG_facePerm_val, skipStep_def, ite_eq_right (fun hc ↦ hc.1 h1), h1,
    ite_eq_left ⟨h1', h2'⟩]

private theorem contractRG_facePerm_of_eq_erev (M : RibbonGraph.{0}) (e : M.D)
    (x : (contractRG M e).D) (_h1 : M.facePerm (M.edgeRev x.1) ≠ e)
    (h2 : M.facePerm (M.edgeRev x.1) = M.edgeRev e)
    (h1' : M.facePerm (M.edgeRev e) ≠ e) (h2' : M.facePerm (M.edgeRev e) ≠ M.edgeRev e) :
    ((contractRG M e).facePerm x).1 = M.edgeRev (M.facePerm (M.edgeRev e)) := by
  rw [contractRG_facePerm_val, skipStep_def, ite_eq_right (fun hc ↦ hc.2 h2), h2,
    ite_eq_left ⟨h1', h2'⟩]

private theorem facePerm_eq_rot_inv_mul_edgeRev_apply (M : RibbonGraph.{0}) (d : M.D) :
    M.facePerm d = M.rot⁻¹ (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]

/-! ### 2. Type (II) Boundary-Interior Contraction Step -/

private noncomputable def contractLabel (H : HalfDessin.{0}) (e : H.G.D)
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e) :
    (contractRG H.G e).Vertex → Option DessinLabel := fun v' ↦
  match contractVertEquiv H.G e hv_ne hnd1 v' with
  | none => H.label (H.G.vertexOf (H.G.edgeRev e))
  | some v => H.label v.1

private theorem contractLabel_none (H : HalfDessin.{0}) (e : H.G.D)
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e) :
    contractLabel H e hv_ne hnd1 ((contractVertEquiv H.G e hv_ne hnd1).symm none) =
      H.label (H.G.vertexOf (H.G.edgeRev e)) := by
  dsimp only [contractLabel]; rw [(contractVertEquiv H.G e hv_ne hnd1).apply_symm_apply]

private theorem contractLabel_some (H : HalfDessin.{0}) (e : H.G.D)
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e)
    (v : {v : H.G.Vertex // v ≠ H.G.vertexOf e ∧ v ≠ H.G.vertexOf (H.G.edgeRev e)}) :
    contractLabel H e hv_ne hnd1 ((contractVertEquiv H.G e hv_ne hnd1).symm (some v)) =
      H.label v.1 := by
  dsimp only [contractLabel]; rw [(contractVertEquiv H.G e hv_ne hnd1).apply_symm_apply]

private theorem two_le_edgeCount_of_outer_dart (M : RibbonGraph.{0}) {outerFace : M.Face}
    {w₀ e : M.D} (hw₀ : M.faceOf w₀ = outerFace) (he_nf : M.faceOf e ≠ outerFace)
    (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace) : 2 ≤ M.edgeCount := by
  let S : Finset M.D := {w₀, M.edgeRev w₀, e, M.edgeRev e}
  have hw0_ne : w₀ ≠ M.edgeRev w₀ := (M.edgeRev_ne w₀).symm
  have he_ne : e ≠ M.edgeRev e := (M.edgeRev_ne e).symm
  have hw_e : w₀ ≠ e := fun h ↦ he_nf (h ▸ hw₀)
  have hw_er : w₀ ≠ M.edgeRev e := fun h ↦ herev_nf (h ▸ hw₀)
  have hwr_e : M.edgeRev w₀ ≠ e := fun h ↦ herev_nf <| by
    have h0 := congrArg M.edgeRev h
    rw [M.edgeRev_apply_apply] at h0
    exact h0 ▸ hw₀
  have hwr_er : M.edgeRev w₀ ≠ M.edgeRev e := fun h ↦
    he_nf ((M.edgeRev.injective h) ▸ hw₀)
  have hcard : S.card = 4 := by
    dsimp only [S]
    rw [card_insert_of_notMem (by simp [hw0_ne, hw_e, hw_er]),
      card_insert_of_notMem (by simp [hwr_e, hwr_er]), card_pair he_ne]
  have hle : 4 ≤ Fintype.card M.D := hcard ▸ card_le_univ S
  have h2 := M.two_mul_edgeCount
  omega

private theorem sum_contract_bij_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (u₀ u₁ : V₁) (hne : u₀ ≠ u₁) (u_new : V₂)
    (mapO : (v : V₁) → v ≠ u₀ ∧ v ≠ u₁ → V₂)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀ ∧ v₁ ≠ u₁) (h2 : v₂ ≠ u₀ ∧ v₂ ≠ u₁),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hnot : ∀ {v} (hv : v ≠ u₀ ∧ v ≠ u₁), mapO v hv ≠ u_new)
    (hsurj : ∀ v' : V₂, v' ≠ u_new → ∃ (v : V₁) (hv : v ≠ u₀ ∧ v ≠ u₁), mapO v hv = v')
    (f₁ : V₁ → ℕ) (f₂ : V₂ → ℕ)
    (heq : ∀ {v} (hv : v ≠ u₀ ∧ v ≠ u₁), f₂ (mapO v hv) = f₁ v)
    (h0 : f₁ u₀ = 0) (hu : f₂ u_new = f₁ u₁) :
    (∑ v' : V₂, f₂ v') = ∑ v : V₁, f₁ v := by
  classical
  have h1 : (∑ v' ∈ ({u_new} : Finset V₂)ᶜ, f₂ v') =
      ∑ v ∈ ({u₀, u₁} : Finset V₁)ᶜ, f₁ v := by
    refine (sum_bij
      (fun v hv ↦ mapO v (not_or.mp (by
        have hm := mem_compl.mp hv
        simp only [mem_insert, mem_singleton] at hm
        exact hm)))
      (fun v hv ↦ mem_compl.mpr (mem_singleton.not.mpr (hnot _)))
      (fun _ _ _ _ h ↦ hinj _ _ h)
      (fun v' hv' ↦ by
        obtain ⟨v, hv, rfl⟩ := hsurj v' (mem_singleton.not.mp (mem_compl.mp hv'))
        exact ⟨v, mem_compl.mpr (by simp [hv.1, hv.2]), rfl⟩)
      (fun v hv ↦ (heq _).symm)).symm
  have hs1 : (∑ v' : V₂, f₂ v') = f₂ u_new + ∑ v' ∈ ({u_new} : Finset V₂)ᶜ, f₂ v' := by
    rw [← sum_add_sum_compl ({u_new} : Finset V₂) f₂, sum_singleton]
  have hs2 : (∑ v : V₁, f₁ v) = f₁ u₀ + f₁ u₁ + ∑ v ∈ ({u₀, u₁} : Finset V₁)ᶜ, f₁ v := by
    rw [← sum_add_sum_compl ({u₀, u₁} : Finset V₁) f₁, sum_pair hne]
  rw [hs1, hs2, h1, h0, hu]; ring

private theorem typeIIStep_rot (H : HalfDessin.{0}) {σ : H.G.Vertex}
    (hσ : IsBoundaryVertex H.G H.outerFace σ) (hσ_deg : H.G.vertexDegree σ = 3)
    {e : H.G.D} (he_vert : H.G.vertexOf e = σ) (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace) :
    ({bdryDart H hσ, H.G.rot (bdryDart H hσ), e} : Finset H.G.D) =
        (univ.filter fun d ↦ H.G.vertexOf d = σ) ∧
      H.G.rot (H.G.rot (bdryDart H hσ)) = e ∧ H.G.rot e = bdryDart H hσ := by
  let M := H.G
  let w₀ := bdryDart H hσ
  have hw₀ : M.faceOf w₀ = H.outerFace := bdryDart_faceOf H hσ
  have hw₀v : M.vertexOf w₀ = σ := bdryDart_vertexOf H hσ
  let w₁ := M.rot w₀
  have hw₁_vert : M.vertexOf w₁ = σ := (M.vertexOf_rot w₀).trans hw₀v
  have hw₀_ne : w₀ ≠ e := fun h ↦ he_nf (h ▸ hw₀)
  have hw₁_ne : w₁ ≠ e := fun h ↦ herev_nf (h ▸ (bdry_rot_out H hw₀).1)
  have hdeg3 : ({w₀, w₁, e} : Finset M.D).card = 3 := by
    have hw01 : w₀ ≠ w₁ := fun h ↦
      (bdry_rot_out H hw₀).2 (by dsimp only [w₁] at h; rw [← h]; exact hw₀)
    rw [card_insert_of_notMem (by simp [hw01, hw₀_ne]), card_pair hw₁_ne]
  have hw_sub : ({w₀, w₁, e} : Finset M.D) ⊆ univ.filter fun d ↦ M.vertexOf d = σ := by
    intro d hd; simp only [mem_insert, mem_singleton] at hd
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hd with rfl | rfl | rfl <;> [exact hw₀v; exact hw₁_vert; exact he_vert]
  have hfilt_eq : ({w₀, w₁, e} : Finset M.D) = univ.filter fun d ↦ M.vertexOf d = σ :=
    eq_of_subset_of_card_le hw_sub (by rw [hdeg3, ← M.vertexDegree_def]; exact hσ_deg.le)
  have hrot_w1_mem : M.rot w₁ ∈ ({w₀, w₁, e} : Finset M.D) := by
    rw [hfilt_eq, mem_filter]; exact ⟨mem_univ _, (M.vertexOf_rot w₁).trans hw₁_vert⟩
  have hrot_w1_ne_w1 : M.rot w₁ ≠ w₁ := fun h ↦ by
    have h2 := M.vertexDegree_vertexOf_eq_minimalPeriod w₁
    have hmin : Function.minimalPeriod M.rot w₁ = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
    rw [hw₁_vert, hσ_deg] at h2; omega
  have hrot_w1_ne_w0 : M.rot w₁ ≠ w₀ := fun h ↦ by
    have hp : Function.IsPeriodicPt M.rot 2 w₀ := h
    have hmin : Function.minimalPeriod M.rot w₀ ≤ 2 :=
      Nat.le_of_dvd (by decide) hp.minimalPeriod_dvd
    have h3 := M.vertexDegree_vertexOf_eq_minimalPeriod w₀
    rw [hw₀v, hσ_deg] at h3; omega
  have hrw1 : M.rot w₁ = e := by
    simp only [mem_insert, mem_singleton] at hrot_w1_mem
    rcases hrot_w1_mem with h | h | h
    · exact absurd h hrot_w1_ne_w0
    · exact absurd h hrot_w1_ne_w1
    · exact h
  have hrot_e_mem : M.rot e ∈ ({w₀, w₁, e} : Finset M.D) := by
    rw [hfilt_eq, mem_filter]; exact ⟨mem_univ _, (M.vertexOf_rot e).trans he_vert⟩
  have hrot_e_ne_e : M.rot e ≠ e := fun h ↦ by
    have h2 := M.vertexDegree_vertexOf_eq_minimalPeriod e
    have hmin : Function.minimalPeriod M.rot e = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
    rw [he_vert, hσ_deg] at h2; omega
  have hrot_e_ne_w1 : M.rot e ≠ w₁ := fun h ↦ by
    have hp : Function.IsPeriodicPt M.rot 2 w₁ := by
      change M.rot (M.rot w₁) = w₁; rw [hrw1, h]
    have hmin : Function.minimalPeriod M.rot w₁ ≤ 2 :=
      Nat.le_of_dvd (by decide) hp.minimalPeriod_dvd
    have h3 := M.vertexDegree_vertexOf_eq_minimalPeriod w₁
    rw [hw₁_vert, hσ_deg] at h3; omega
  have hre : M.rot e = w₀ := by
    simp only [mem_insert, mem_singleton] at hrot_e_mem
    rcases hrot_e_mem with h | h | h
    · exact h
    · exact absurd h hrot_e_ne_w1
    · exact absurd h hrot_e_ne_e
  exact ⟨hfilt_eq, hrw1, hre⟩

private theorem typeIIStep_facePerm_ne (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e))) :
    H.G.facePerm (H.G.edgeRev e) = H.G.rot (bdryDart H hσ) ∧
      H.G.facePerm (H.G.edgeRev (bdryDart H hσ)) = e ∧
      H.G.facePerm e ≠ e ∧ H.G.facePerm e ≠ H.G.edgeRev e ∧
      H.G.facePerm (H.G.edgeRev e) ≠ e ∧ H.G.facePerm (H.G.edgeRev e) ≠ H.G.edgeRev e := by
  obtain ⟨_, hrw1, hre⟩ := typeIIStep_rot H hσ hσ_deg rfl he_nf herev_nf
  have hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e) := fun hc ↦ hα_nint (hc ▸ hσ)
  have hα_deg2 : 2 ≤ H.G.vertexDegree (H.G.vertexOf (H.G.edgeRev e)) :=
    (even_and_two_le_of_interior H hα_nint).2
  have hw₁_vert : H.G.vertexOf (H.G.rot (bdryDart H hσ)) = H.G.vertexOf e :=
    (H.G.vertexOf_rot _).trans (bdryDart_vertexOf H hσ)
  have hw₁_ne : H.G.rot (bdryDart H hσ) ≠ e := fun h ↦
    herev_nf (h ▸ (bdry_rot_out H (bdryDart_faceOf H hσ)).1)
  have hfp_e : H.G.facePerm e = H.G.rot⁻¹ (H.G.edgeRev e) :=
    facePerm_eq_rot_inv_mul_edgeRev_apply H.G e
  have hfp_erev : H.G.facePerm (H.G.edgeRev e) = H.G.rot (bdryDart H hσ) := by
    rw [facePerm_eq_rot_inv_mul_edgeRev_apply, H.G.edgeRev_apply_apply, Perm.inv_def,
      Equiv.symm_apply_eq]
    exact hrw1.symm
  have hfp_w0rev : H.G.facePerm (H.G.edgeRev (bdryDart H hσ)) = e := by
    rw [facePerm_eq_rot_inv_mul_edgeRev_apply, H.G.edgeRev_apply_apply, Perm.inv_def,
      Equiv.symm_apply_eq]
    exact hre.symm
  have hfpe_ne1 : H.G.facePerm e ≠ e := fun hc ↦ hv_ne <| by
    have h0 := congrArg H.G.vertexOf hc
    rw [hfp_e, ← H.G.vertexOf_rot (H.G.rot⁻¹ (H.G.edgeRev e)), Perm.inv_def,
      H.G.rot.apply_symm_apply] at h0
    exact h0.symm
  have hfpe_ne2 : H.G.facePerm e ≠ H.G.edgeRev e := fun hc ↦ by
    rw [hfp_e, Perm.inv_def, Equiv.symm_apply_eq] at hc
    have hmin := H.G.vertexDegree_vertexOf_eq_minimalPeriod (H.G.edgeRev e)
    have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hc.symm
    have hd : H.G.vertexDegree (H.G.vertexOf (H.G.edgeRev e)) = 1 := hmin.trans h1
    omega
  have hfper_ne1 : H.G.facePerm (H.G.edgeRev e) ≠ e := by rw [hfp_erev]; exact hw₁_ne
  have hfper_ne2 : H.G.facePerm (H.G.edgeRev e) ≠ H.G.edgeRev e := fun hc ↦ hv_ne <| by
    rw [hfp_erev] at hc
    exact hw₁_vert.symm.trans (congrArg H.G.vertexOf hc)
  exact ⟨hfp_erev, hfp_w0rev, hfpe_ne1, hfpe_ne2, hfper_ne1, hfper_ne2⟩

private theorem typeIIStep_bdry_isFwd (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e))) :
    H.isFwd (bdryDart H hσ) = H.isFwd (H.G.edgeRev e) ∧
      H.isFwd (H.G.rot (bdryDart H hσ)) = H.isFwd (H.G.edgeRev e) := by
  obtain ⟨hfp_erev, hfp_w0rev, _⟩ :=
    typeIIStep_facePerm_ne H hσ hσ_deg he_nf herev_nf hα_nint
  have he_fwd : H.isFwd (H.G.edgeRev e) = !H.isFwd e := H.innerFaceConsistent_isFwd.1 e
  have hw0_fwd : H.isFwd (bdryDart H hσ) = H.isFwd (H.G.edgeRev e) := by
    have hnf : H.G.faceOf (H.G.edgeRev (bdryDart H hσ)) ≠ H.outerFace :=
      H.outerFace_edgeRev_ne _ (bdryDart_faceOf H hσ)
    have hc := H.innerFaceConsistent_isFwd.2 (H.G.edgeRev (bdryDart H hσ)) (by simpa using hnf)
    rw [hfp_w0rev, H.innerFaceConsistent_isFwd.1] at hc
    cases a : H.isFwd (bdryDart H hσ) <;> cases b : H.isFwd (H.G.edgeRev e) <;>
      cases c : H.isFwd e <;> simp_all
  have hw1_fwd : H.isFwd (H.G.rot (bdryDart H hσ)) = H.isFwd (H.G.edgeRev e) := by
    have hc := H.innerFaceConsistent_isFwd.2 (H.G.edgeRev e) (by simpa using herev_nf)
    rw [hfp_erev, H.innerFaceConsistent_isFwd.1] at hc
    exact hc.trans he_fwd.symm
  exact ⟨hw0_fwd, hw1_fwd⟩

private noncomputable def contractOuterFace (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace) :
    (contractRG H.G e).Face :=
  (contractRG H.G e).faceOf
    ⟨H.G.edgeRev (bdryDart H hσ),
      contract_w₀_ne H.G H.outerFace e he_nf herev_nf _ (bdryDart_faceOf H hσ)⟩

private theorem typeIIStep_hcons' (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e))) :
    (contractRG H.G e).IsInnerFaceConsistent {contractOuterFace H hσ he_nf herev_nf}
      (fun x : (contractRG H.G e).D ↦ H.isFwd (H.G.edgeRev x.1)) := by
  let M := H.G
  let M' := contractRG M e
  let w₀ := bdryDart H hσ
  have hw₀ : M.faceOf w₀ = H.outerFace := bdryDart_faceOf H hσ
  obtain ⟨hfp_erev, hfp_w0rev, hfpe_ne1, hfpe_ne2, hfper_ne1, hfper_ne2⟩ :=
    typeIIStep_facePerm_ne H hσ hσ_deg he_nf herev_nf hα_nint
  obtain ⟨hw0_fwd, hw1_fwd⟩ := typeIIStep_bdry_isFwd H hσ hσ_deg he_nf herev_nf hα_nint
  have he_fwd : H.isFwd (M.edgeRev e) = !H.isFwd e := H.innerFaceConsistent_isFwd.1 e
  rw [RibbonGraph.isInnerFaceConsistent_iff, RibbonGraph.isEdgeOrientation_iff]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hxr := contractRG_edgeRev_apply M e x
    have h2 : M.edgeRev (M.edgeRev x.1) = x.1 := M.edgeRev_apply_apply x.1
    change H.isFwd (M.edgeRev (M'.edgeRev x).1) = !H.isFwd (M.edgeRev x.1)
    rw [hxr, h2, H.innerFaceConsistent_isFwd.1 x.1, Bool.not_not]
  · have hx' : M'.faceOf x ≠ contractOuterFace H hσ he_nf herev_nf := by simpa using hx
    have hfx_nf : M.faceOf (M.edgeRev x.1) ≠ H.outerFace := fun hf ↦
      hx' ((contractRG_faceOf_eq_outerFace'_iff M H.outerFace e he_nf herev_nf hw₀ x).mpr hf)
    change H.isFwd (M.edgeRev ((M'.facePerm x).1)) = H.isFwd (M.edgeRev x.1)
    by_cases h1 : M.facePerm (M.edgeRev x.1) = e
    · rw [contractRG_facePerm_of_eq_e M e x h1 hfpe_ne1 hfpe_ne2, M.edgeRev_apply_apply]
      have hfp_e_fwd : H.isFwd (M.facePerm e) = H.isFwd e :=
        H.innerFaceConsistent_isFwd.2 e (by simpa using he_nf)
      have hx1_eq : M.edgeRev x.1 = M.edgeRev w₀ := by
        have h := congrArg M.facePerm.symm (h1.trans hfp_w0rev.symm)
        rwa [M.facePerm.symm_apply_apply, M.facePerm.symm_apply_apply] at h
      rw [hx1_eq, hfp_e_fwd, H.innerFaceConsistent_isFwd.1, hw0_fwd, he_fwd, Bool.not_not]
    · by_cases h2 : M.facePerm (M.edgeRev x.1) = M.edgeRev e
      · rw [contractRG_facePerm_of_eq_erev M e x h1 h2 hfper_ne1 hfper_ne2,
          M.edgeRev_apply_apply, hfp_erev, hw1_fwd]
        have hmx_eq : M.edgeRev x.1 = M.edgeRev (M.rot (M.edgeRev e)) := by
          have hc :
              M.facePerm (M.edgeRev x.1) = M.facePerm (M.edgeRev (M.rot (M.edgeRev e))) := by
            rw [h2, facePerm_eq_rot_inv_mul_edgeRev_apply, M.edgeRev_apply_apply, Perm.inv_def,
              M.rot.symm_apply_apply]
          exact M.facePerm.injective hc
        rw [hmx_eq, H.innerFaceConsistent_isFwd.1, H.innerFaceConsistent_isFwd.1]
        have hrot_fwd := isFwd_rot_of_interior H hα_nint
        change H.isFwd (M.rot (M.edgeRev e)) = !H.isFwd (M.edgeRev e) at hrot_fwd
        rw [hrot_fwd, Bool.not_not]
        exact he_fwd.symm
      · rw [contractRG_facePerm_of_ne M e x h1 h2, M.edgeRev_apply_apply]
        exact H.innerFaceConsistent_isFwd.2 (M.edgeRev x.1) (by simpa using hfx_nf)

private theorem typeIIStep_edgeType_label (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_lbl : H.label (H.G.vertexOf e) = none)
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e)))
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e)
    (x : (contractRG H.G e).D) (L' : DessinLabel)
    (hx : contractLabel H e hv_ne hnd1 ((contractRG H.G e).vertexOf x) = some L') :
    H.edgeType x.1 = L'.outEdgeType (H.isFwd (H.G.edgeRev x.1)) := by
  let M := H.G
  let M' := contractRG M e
  let eV := contractVertEquiv M e hv_ne hnd1
  obtain ⟨hfilt_eq, _, _⟩ := typeIIStep_rot H hσ hσ_deg rfl he_nf herev_nf
  obtain ⟨hw0_fwd, hw1_fwd⟩ := typeIIStep_bdry_isFwd H hσ hσ_deg he_nf herev_nf hα_nint
  by_cases hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
      M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e)
  · have hx_none : M'.vertexOf x = eV.symm none := by
      apply eV.injective; rw [eV.apply_symm_apply]
      exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 x hor
    rw [hx_none, contractLabel_none] at hx
    rcases hor with hσx | hαx
    · have hed : H.edgeType (M.edgeRev x.1) = H.edgeType (M.edgeRev e) :=
        (edgeType_eq_of_label_none H hσ_lbl hσx rfl).trans (H.edgeType_edgeRev e).symm
      have hfx : H.isFwd (M.edgeRev x.1) = H.isFwd (M.edgeRev e) := by
        have hxm : M.edgeRev x.1 ∈ ({bdryDart H hσ, M.rot (bdryDart H hσ), e} : Finset M.D) := by
          rw [hfilt_eq, mem_filter]; exact ⟨mem_univ _, hσx⟩
        simp only [mem_insert, mem_singleton] at hxm
        rcases hxm with h | h | h
        · rw [h]; exact hw0_fwd
        · rw [h]; exact hw1_fwd
        · exact absurd (M.edgeRev.injective (h.trans (M.edgeRev_apply_apply e).symm)) x.2.2
      rw [← H.edgeType_edgeRev x.1, hed, H.edgeType_label (M.edgeRev e) L' hx, hfx]
    · rw [← H.edgeType_edgeRev x.1]
      exact H.edgeType_label (M.edgeRev x.1) L' (hαx.symm ▸ hx)
  · obtain ⟨h1, h2⟩ := not_or.mp hor
    have hx_some : M'.vertexOf x = eV.symm (some ⟨M.vertexOf (M.edgeRev x.1), h1, h2⟩) :=
      (contractVertEquiv_symm_some M e hv_ne hnd1 ⟨h1, h2⟩ rfl).symm
    rw [hx_some, contractLabel_some] at hx
    rw [← H.edgeType_edgeRev x.1]
    exact H.edgeType_label (M.edgeRev x.1) L' hx

private theorem typeIIStep_edgeType_unlabeled (H : HalfDessin.{0}) {e : H.G.D}
    (hσ_lbl : H.label (H.G.vertexOf e) = none)
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e)
    (x : (contractRG H.G e).D)
    (hx_lbl : contractLabel H e hv_ne hnd1 ((contractRG H.G e).vertexOf x) = none) :
    H.edgeType ((contractRG H.G e).rot x).1 = H.edgeType x.1 := by
  let M := H.G
  let M' := contractRG M e
  let eV := contractVertEquiv M e hv_ne hnd1
  have hrot_same : M'.vertexOf (M'.rot x) = M'.vertexOf x := M'.vertexOf_rot x
  by_cases hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
      M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e)
  · have hx_none : M'.vertexOf x = eV.symm none := by
      apply eV.injective; rw [eV.apply_symm_apply]
      exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 x hor
    rw [hx_none, contractLabel_none] at hx_lbl
    have hrot_hor : M.vertexOf (M.edgeRev (M'.rot x).1) = M.vertexOf e ∨
        M.vertexOf (M.edgeRev (M'.rot x).1) = M.vertexOf (M.edgeRev e) := by
      by_contra hn; obtain ⟨hn1, hn2⟩ := not_or.mp hn
      have hs1 := congrArg eV (hrot_same.trans hx_none)
      rw [eV.apply_symm_apply, contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 _ hn1 hn2] at hs1
      exact Option.some_ne_none _ hs1
    have hedge_eq (z : M'.D) (hz : M.vertexOf (M.edgeRev z.1) = M.vertexOf e ∨
        M.vertexOf (M.edgeRev z.1) = M.vertexOf (M.edgeRev e)) :
        H.edgeType z.1 = H.edgeType (M.edgeRev e) := by
      rcases hz with hσz | hαz
      · rw [← H.edgeType_edgeRev z.1]
        exact (edgeType_eq_of_label_none H hσ_lbl hσz rfl).trans (H.edgeType_edgeRev e).symm
      · rw [← H.edgeType_edgeRev z.1]
        exact edgeType_eq_of_label_none H hx_lbl hαz rfl
    exact (hedge_eq (M'.rot x) hrot_hor).trans (hedge_eq x hor).symm
  · obtain ⟨h1, h2⟩ := not_or.mp hor
    have hx_some : M'.vertexOf x = eV.symm (some ⟨M.vertexOf (M.edgeRev x.1), h1, h2⟩) :=
      (contractVertEquiv_symm_some M e hv_ne hnd1 ⟨h1, h2⟩ rfl).symm
    rw [hx_some, contractLabel_some] at hx_lbl
    have hrot_same' : M.vertexOf (M.edgeRev (M'.rot x).1) = M.vertexOf (M.edgeRev x.1) := by
      have hc := congrArg eV (hrot_same.trans hx_some)
      rw [eV.apply_symm_apply] at hc
      by_cases hro : M.vertexOf (M.edgeRev (M'.rot x).1) = M.vertexOf e ∨
          M.vertexOf (M.edgeRev (M'.rot x).1) = M.vertexOf (M.edgeRev e)
      · rw [contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 _ hro] at hc
        exact absurd hc.symm (Option.some_ne_none _)
      · obtain ⟨hr1, hr2⟩ := not_or.mp hro
        rw [contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 _ hr1 hr2] at hc
        exact congrArg Subtype.val (Option.some.inj hc)
    rw [← H.edgeType_edgeRev (M'.rot x).1, ← H.edgeType_edgeRev x.1]
    exact edgeType_eq_of_label_none H hx_lbl hrot_same' rfl

private theorem typeIIStep_inner_face_has_labeled (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_lbl : H.label (H.G.vertexOf e) = none)
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e)))
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e)
    (f : (contractRG H.G e).Face) (hf : f ≠ contractOuterFace H hσ he_nf herev_nf) :
    ∃ x : (contractRG H.G e).D,
      (contractRG H.G e).faceOf x = f ∧
        contractLabel H e hv_ne hnd1 ((contractRG H.G e).vertexOf x) ≠ none := by
  let M := H.G
  let M' := contractRG M e
  let eV := contractVertEquiv M e hv_ne hnd1
  let w₀ := bdryDart H hσ
  let w₁ := M.rot w₀
  have hw₀ : M.faceOf w₀ = H.outerFace := bdryDart_faceOf H hσ
  have hw₁_vert : M.vertexOf w₁ = M.vertexOf e := (M.vertexOf_rot w₀).trans (bdryDart_vertexOf H hσ)
  have hw₁_ne : w₁ ≠ e := fun h ↦ herev_nf (h ▸ (bdry_rot_out H hw₀).1)
  obtain ⟨hfp_erev, _⟩ := typeIIStep_facePerm_ne H hσ hσ_deg he_nf herev_nf hα_nint
  obtain ⟨x, rfl⟩ := M'.faceOf_surjective f
  have hfx : M.faceOf (M.edgeRev x.1) ≠ H.outerFace := fun hfc ↦
    hf ((contractRG_faceOf_eq_outerFace'_iff M H.outerFace e he_nf herev_nf hw₀ x).mpr hfc)
  obtain ⟨z₀, hz₀f, hz₀l⟩ := H.inner_face_has_labeled (M.faceOf (M.edgeRev x.1)) hfx
  have hz₀_ne_e : z₀ ≠ e := fun h ↦ by rw [h, hσ_lbl] at hz₀l; exact hz₀l rfl
  by_cases hz₀_er : z₀ = M.edgeRev e
  · have hw₁_ne_e : M.edgeRev w₁ ≠ e := fun h ↦ he_nf (h ▸ (bdry_rot_out H hw₀).1)
    have hw₁_ne_er : M.edgeRev w₁ ≠ M.edgeRev e := fun h ↦ hw₁_ne (M.edgeRev.injective h)
    let y : M'.D := ⟨M.edgeRev w₁, hw₁_ne_e, hw₁_ne_er⟩
    refine ⟨y, (contractRG_faceOf_eq_iff M e y x).mpr ?_, ?_⟩
    · change M.faceOf (M.edgeRev (M.edgeRev w₁)) = M.faceOf (M.edgeRev x.1)
      rw [M.edgeRev_apply_apply, show w₁ = H.G.rot (bdryDart H hσ) from rfl, ← hfp_erev,
        H.G.faceOf_facePerm, ← hz₀_er, hz₀f]
    · have hy_none : M'.vertexOf y = eV.symm none := by
        apply eV.injective; rw [eV.apply_symm_apply]
        apply contractVertEquiv_vertexOf_of_mem
        left; change M.vertexOf (M.edgeRev (M.edgeRev w₁)) = M.vertexOf e
        rw [M.edgeRev_apply_apply, hw₁_vert]
      rw [hy_none, contractLabel_none]
      rwa [hz₀_er] at hz₀l
  · have hne_e : M.edgeRev z₀ ≠ e := fun h ↦ hz₀_er (by rw [← h, M.edgeRev_apply_apply])
    have hne_er : M.edgeRev z₀ ≠ M.edgeRev e := fun h ↦ hz₀_ne_e (M.edgeRev.injective h)
    let y : M'.D := ⟨M.edgeRev z₀, hne_e, hne_er⟩
    refine ⟨y, (contractRG_faceOf_eq_iff M e y x).mpr ?_, ?_⟩
    · change M.faceOf (M.edgeRev (M.edgeRev z₀)) = M.faceOf (M.edgeRev x.1)
      rw [M.edgeRev_apply_apply, hz₀f]
    · have hy_v : M.vertexOf (M.edgeRev y.1) = M.vertexOf z₀ := by
        change M.vertexOf (M.edgeRev (M.edgeRev z₀)) = M.vertexOf z₀
        rw [M.edgeRev_apply_apply]
      by_cases hzα : M.vertexOf z₀ = M.vertexOf (M.edgeRev e)
      · have hy_none : M'.vertexOf y = eV.symm none := by
          apply eV.injective; rw [eV.apply_symm_apply]
          exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 y (Or.inr (hy_v.trans hzα))
        rw [hy_none, contractLabel_none]
        change H.label (M.vertexOf (M.edgeRev e)) ≠ none; rwa [← hzα]
      · have hzσ : M.vertexOf z₀ ≠ M.vertexOf e := fun h ↦ hz₀l (h ▸ hσ_lbl)
        have hy_some : M'.vertexOf y = eV.symm (some ⟨M.vertexOf z₀, hzσ, hzα⟩) :=
          (contractVertEquiv_symm_some M e hv_ne hnd1 ⟨hzσ, hzα⟩ hy_v).symm
        rw [hy_some, contractLabel_some]; exact hz₀l

private noncomputable def contractHalfDessin (H : HalfDessin.{0}) {e : H.G.D}
    (hσ : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf e))
    (hσ_lbl : H.label (H.G.vertexOf e) = none)
    (hσ_deg : H.G.vertexDegree (H.G.vertexOf e) = 3)
    (he_nf : H.G.faceOf e ≠ H.outerFace)
    (herev_nf : H.G.faceOf (H.G.edgeRev e) ≠ H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev e)))
    (hv_ne : H.G.vertexOf e ≠ H.G.vertexOf (H.G.edgeRev e)) (hnd1 : H.G.rot e ≠ e) :
    HalfDessin.{0} where
  G := contractRG H.G e
  isPlanar := contractRG_isPlanar H.G H.isPlanar e
    (two_le_edgeCount_of_outer_dart H.G (bdryDart_faceOf H hσ) he_nf herev_nf) hv_ne
  outerFace := contractOuterFace H hσ he_nf herev_nf
  outerFace_edgeRev_ne := contractRG_outerFace_edgeRev_ne H.G H.outerFace
    H.outerFace_edgeRev_ne e he_nf herev_nf (bdryDart_faceOf H hσ)
  outerFace_simple := contractRG_outerFace_simple H.G H.outerFace H.outerFace_simple e
    hσ hα_nint he_nf herev_nf (bdryDart_faceOf H hσ)
  isFwd := fun x ↦ H.isFwd (H.G.edgeRev x.1)
  innerFaceConsistent_isFwd := typeIIStep_hcons' H hσ hσ_deg he_nf herev_nf hα_nint
  label := contractLabel H e hv_ne hnd1
  edgeType := fun x ↦ H.edgeType x.1
  edgeType_edgeRev := fun x ↦ H.edgeType_edgeRev x.1
  edgeType_label :=
    typeIIStep_edgeType_label H hσ hσ_lbl hσ_deg he_nf herev_nf hα_nint hv_ne hnd1
  edgeType_unlabeled := fun x hx_lbl _ ↦
    typeIIStep_edgeType_unlabeled H hσ_lbl hv_ne hnd1 x hx_lbl
  inner_face_has_labeled :=
    typeIIStep_inner_face_has_labeled H hσ hσ_lbl hσ_deg he_nf herev_nf hα_nint hv_ne hnd1

private noncomputable def contractExcB {m : ℕ} (S : ValidState m) (σ α : S.H.G.Vertex)
    (H' : HalfDessin.{0}) (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex) :
    Finset H'.G.Vertex :=
  @Finset.filter H'.G.Vertex
    (fun v' ↦ ∃ (v : S.H.G.Vertex) (hv : v ≠ σ ∧ v ≠ α), v ∈ S.excB ∧ v' = mapO v hv)
    (Classical.decPred _) Finset.univ

private theorem mem_contractExcB_mapO {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (H' : HalfDessin.{0}) (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    {v : S.H.G.Vertex} (hv : v ≠ σ ∧ v ≠ α) :
    mapO v hv ∈ contractExcB S σ α H' mapO ↔ v ∈ S.excB := by
  dsimp only [contractExcB]; rw [@mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, w, hw, hwE, heq⟩ ↦ (hinj hv hw heq) ▸ hwE,
    fun hvE ↦ ⟨mem_univ _, v, hv, hvE, rfl⟩⟩

private theorem u_new_not_mem_contractExcB {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (H' : HalfDessin.{0}) (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new) :
    u_new ∉ contractExcB S σ α H' mapO := fun hc ↦ by
  dsimp only [contractExcB] at hc
  rcases ((@mem_filter _ _ (Classical.decPred _) _ _).mp hc).2 with ⟨v, hv, _, heq⟩
  exact hne hv heq.symm

private theorem contractMapV_inj_bdry {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (mapV : S.H.G.Vertex → H'.G.Vertex)
    (hmapV_ne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapV v = mapO v hv)
    (hmapV_σ : mapV σ = u_new)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new)
    {v₁ v₂ : S.H.G.Vertex} (h1 : IsBoundaryVertex S.H.G S.H.outerFace v₁)
    (h2 : IsBoundaryVertex S.H.G S.H.outerFace v₂)
    (heq : mapV v₁ = mapV v₂) : v₁ = v₂ := by
  have hnb (v : S.H.G.Vertex) (hv : IsBoundaryVertex S.H.G S.H.outerFace v) : v ≠ α :=
    fun hc ↦ hα_nint (hc ▸ hv)
  by_cases hv1 : v₁ = σ <;> by_cases hv2 : v₂ = σ
  · exact hv1.trans hv2.symm
  · have h2' : v₂ ≠ σ ∧ v₂ ≠ α := ⟨hv2, hnb v₂ h2⟩
    rw [hv1, hmapV_σ, hmapV_ne h2'] at heq
    exact absurd heq.symm (hne h2')
  · have h1' : v₁ ≠ σ ∧ v₁ ≠ α := ⟨hv1, hnb v₁ h1⟩
    rw [hmapV_ne h1', hv2, hmapV_σ] at heq
    exact absurd heq (hne h1')
  · have h1' : v₁ ≠ σ ∧ v₁ ≠ α := ⟨hv1, hnb v₁ h1⟩
    have h2' : v₂ ≠ σ ∧ v₂ ≠ α := ⟨hv2, hnb v₂ h2⟩
    rw [hmapV_ne h1', hmapV_ne h2'] at heq
    exact hinj h1' h2' heq

private noncomputable def contractJB {m : ℕ} (S : ValidState m) (σ α : S.H.G.Vertex)
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (mapV : S.H.G.Vertex → H'.G.Vertex)
    (hmapV_ne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapV v = mapO v hv)
    (hmapV_σ : mapV σ = u_new)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new)
    (hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new)
    (hbdry : ∀ {v} (hv : v ≠ σ ∧ v ≠ α),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hnext : ∀ u z, NextBoundaryRG S.H.G S.H.outerFace u z →
      NextBoundaryRG H'.G H'.outerFace (mapV u) (mapV z)) :
    BoundaryInterval H' where
  verts := S.JB.verts.map mapV
  all_bdry := fun v' hv' ↦ by
    rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
    by_cases hvs : v = σ
    · rw [hvs, hmapV_σ]; exact hunew_bdry
    · have hv' : v ≠ σ ∧ v ≠ α := ⟨hvs, fun hc ↦ hα_nint (hc ▸ S.JB.all_bdry v hv)⟩
      rw [hmapV_ne hv']; exact (hbdry hv').mpr (S.JB.all_bdry v hv)
  nodup := S.JB.nodup.map_on fun v₁ h1 v₂ h2 heq ↦
    contractMapV_inj_bdry S hα_nint H' u_new mapO mapV hmapV_ne hmapV_σ hinj hne
      (S.JB.all_bdry v₁ h1) (S.JB.all_bdry v₂ h2) heq
  isChain := List.isChain_map_of_isChain mapV (fun u z hnb ↦ by
    rw [NextBoundary_iff_nextBoundaryRG] at hnb ⊢; exact hnext u z hnb) S.JB.isChain

private theorem mem_contractJB_mapO {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (mapV : S.H.G.Vertex → H'.G.Vertex)
    (hmapV_ne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapV v = mapO v hv)
    (hmapV_σ : mapV σ = u_new)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new)
    (hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new)
    (hbdry : ∀ {v} (hv : v ≠ σ ∧ v ≠ α),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hnext : ∀ u z, NextBoundaryRG S.H.G S.H.outerFace u z →
      NextBoundaryRG H'.G H'.outerFace (mapV u) (mapV z))
    {v : S.H.G.Vertex} (hv : v ≠ σ ∧ v ≠ α) :
    mapO v hv ∈ (contractJB S σ α hα_nint H' u_new mapO mapV hmapV_ne hmapV_σ hinj hne
      hunew_bdry hbdry hnext).verts ↔ v ∈ S.JB.verts := by
  change mapO v hv ∈ S.JB.verts.map mapV ↔ v ∈ S.JB.verts
  rw [List.mem_map]; constructor
  · rintro ⟨w, hwJ, heq⟩
    by_cases hws : w = σ
    · rw [hws, hmapV_σ] at heq; exact absurd heq.symm (hne hv)
    · have hw' : w ≠ σ ∧ w ≠ α := ⟨hws, fun hc ↦ hα_nint (hc ▸ S.JB.all_bdry w hwJ)⟩
      rw [hmapV_ne hw'] at heq; exact (hinj hw' hv heq) ▸ hwJ
  · intro hvJ; exact ⟨v, hvJ, hmapV_ne hv⟩

private noncomputable def contractValidState {m : ℕ} (S : ValidState m) (σ α : S.H.G.Vertex)
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (JB' : BoundaryInterval H') (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hsurj : ∀ v' : H'.G.Vertex, v' ≠ u_new →
      ∃ (v : S.H.G.Vertex) (hv : v ≠ σ ∧ v ≠ α), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ σ ∧ v ≠ α),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new)
    (hunew_lbl : H'.label u_new = S.H.label α)
    (hunew_deg : H'.G.vertexDegree u_new = S.H.G.vertexDegree α + 1)
    (hJB_rev : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ∈ JB'.verts → v ∈ S.JB.verts) :
    ValidState m where
  H := H'
  JB := JB'
  excB := contractExcB S σ α H' mapO
  hm := S.hm
  hexc := fun v' hv' ↦ by
    dsimp only [contractExcB] at hv'
    rcases ((@mem_filter _ _ (Classical.decPred _) _ _).mp hv').2 with ⟨v, hv, hvE, rfl⟩
    rcases S.hexc v hvE with ⟨hvS, hbv, hvnJ⟩
    refine ⟨?_, (hbdry hv).mpr hbv, fun hmJ ↦ hvnJ (hJB_rev hv hmJ)⟩
    rw [HalfDessin.IsSpecial_def, hlbl hv]; rwa [HalfDessin.IsSpecial_def] at hvS
  hdvd_bdry := fun v' hbv' hvS' hvnE' ↦ by
    by_cases hu : v' = u_new
    · subst hu
      rw [hunew_deg, Nat.add_sub_cancel _ 1]
      have hαS : S.H.IsSpecial α := by
        rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hunew_lbl] at hvS'
      exact dvd_trans ⟨2, by ring⟩ (S.hdvd_int α hα_nint hαS)
    · obtain ⟨v, hv, rfl⟩ := hsurj v' hu
      rw [hdeg hv]
      have hvS : S.H.IsSpecial v := by
        rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hlbl hv] at hvS'
      exact S.hdvd_bdry v ((hbdry hv).mp hbv') hvS
        (fun h ↦ hvnE' ((mem_contractExcB_mapO S H' mapO hinj hv).mpr h))
  hdvd_int := fun v' hnb' hvS' ↦ by
    by_cases hu : v' = u_new
    · exact absurd (hu ▸ hunew_bdry) hnb'
    · obtain ⟨v, hv, rfl⟩ := hsurj v' hu
      rw [hdeg hv]
      have hvS : S.H.IsSpecial v := by
        rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hlbl hv] at hvS'
      exact S.hdvd_int v (fun hbv ↦ hnb' ((hbdry hv).mpr hbv)) hvS

private theorem typeIIStep_hr_eq {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (hσ_lbl : S.H.label σ = none) (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (JB' : BoundaryInterval H') (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (mapV : S.H.G.Vertex → H'.G.Vertex)
    (hmapV_ne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapV v = mapO v hv)
    (hmapV_σ : mapV σ = u_new)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new)
    (hdeg : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.label (mapO v hv) = S.H.label v)
    (hJB_verts : JB'.verts = S.JB.verts.map mapV) :
    S.JB.rCount ≤ JB'.rCount ∧ S.JB.rDegSum ≤ JB'.rDegSum := by
  have hm : ∀ v ∈ S.JB.rSet, mapV v ∈ JB'.rSet := fun v hv ↦ by
    rcases (BoundaryInterval.mem_rSet_iff S.JB v).mp hv with ⟨hvJ, hvL⟩
    have hvs : v ≠ σ := fun hc ↦ by rw [hc, hσ_lbl] at hvL; simp at hvL
    have hv' : v ≠ σ ∧ v ≠ α := ⟨hvs, fun hc ↦ hα_nint (hc ▸ S.JB.all_bdry v hvJ)⟩
    refine (BoundaryInterval.mem_rSet_iff JB' _).mpr ⟨?_, ?_⟩
    · rw [hJB_verts]; exact List.mem_map.mpr ⟨v, hvJ, rfl⟩
    · rw [hmapV_ne hv', hlbl hv']; exact hvL
  have hi : ∀ v₁ ∈ S.JB.rSet, ∀ v₂ ∈ S.JB.rSet, mapV v₁ = mapV v₂ → v₁ = v₂ :=
    fun v₁ h1 v₂ h2 heq ↦ contractMapV_inj_bdry S hα_nint H' u_new mapO mapV hmapV_ne hmapV_σ
      hinj hne
      (S.JB.all_bdry v₁ ((BoundaryInterval.mem_rSet_iff S.JB v₁).mp h1).1)
      (S.JB.all_bdry v₂ ((BoundaryInterval.mem_rSet_iff S.JB v₂).mp h2).1) heq
  have hdeg_le : ∀ v ∈ S.JB.rSet,
      2 * (S.H.G.vertexDegree v - 1) ≤ 2 * (H'.G.vertexDegree (mapV v) - 1) := fun v hv ↦ by
    have hvJ := ((BoundaryInterval.mem_rSet_iff S.JB v).mp hv).1
    have hvL := ((BoundaryInterval.mem_rSet_iff S.JB v).mp hv).2
    have hvs : v ≠ σ := fun hc ↦ by rw [hc, hσ_lbl] at hvL; simp at hvL
    have hv' : v ≠ σ ∧ v ≠ α := ⟨hvs, fun hc ↦ hα_nint (hc ▸ S.JB.all_bdry v hvJ)⟩
    rw [hmapV_ne hv', hdeg hv']
  rw [BoundaryInterval.rCount_def, BoundaryInterval.rCount_def,
    BoundaryInterval.rDegSum_def, BoundaryInterval.rDegSum_def]
  refine ⟨card_le_card_of_injOn mapV (fun v hv ↦ hm v hv)
      (fun v₁ h1 v₂ h2 heq ↦ hi v₁ h1 v₂ h2 heq), ?_⟩
  calc ∑ v ∈ S.JB.rSet, 2 * (S.H.G.vertexDegree v - 1)
      ≤ ∑ v ∈ S.JB.rSet, 2 * (H'.G.vertexDegree (mapV v) - 1) := sum_le_sum hdeg_le
    _ = ∑ v' ∈ S.JB.rSet.image mapV, 2 * (H'.G.vertexDegree v' - 1) :=
          (sum_image (f := fun v' ↦ 2 * (H'.G.vertexDegree v' - 1))
            fun v₁ h1 v₂ h2 heq ↦ hi v₁ h1 v₂ h2 heq).symm
    _ ≤ ∑ v' ∈ JB'.rSet, 2 * (H'.G.vertexDegree v' - 1) :=
          sum_le_sum_of_subset fun v' hv' ↦
            let ⟨v, hv, hmv⟩ := mem_image.mp hv'; hmv ▸ hm v hv

private theorem typeIIStep_hw {m : ℕ} (S : ValidState m) {σ α : S.H.G.Vertex}
    (hne_σα : σ ≠ α) (hσ_lbl : S.H.label σ = none)
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hne : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), mapO v hv ≠ u_new)
    (hsurj : ∀ v' : H'.G.Vertex, v' ≠ u_new →
      ∃ (v : S.H.G.Vertex) (hv : v ≠ σ ∧ v ≠ α), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ σ ∧ v ≠ α),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new)
    (hunew_lbl : H'.label u_new = S.H.label α)
    (hunew_deg : H'.G.vertexDegree u_new = S.H.G.vertexDegree α + 1)
    (L' : DessinLabel) (hL' : L' = .p ∨ L' = .q) :
    halfWeightedCount H' (contractExcB S σ α H' mapO) m L' =
      halfWeightedCount S.H S.excB m L' := by
  let excB' := contractExcB S σ α H' mapO
  rw [halfWeightedCount_eq_sum_halfVertexWeight, halfWeightedCount_eq_sum_halfVertexWeight]
  have hσ0 : halfVertexWeight S.H S.excB m L' σ = 0 :=
    halfVertexWeight_of_ne S.H S.excB m L' (by rw [hσ_lbl]; simp)
  have hα_eq : halfVertexWeight H' excB' m L' u_new = halfVertexWeight S.H S.excB m L' α := by
    by_cases hLα : S.H.label α = some L'
    · have hαS : S.H.IsSpecial α := by
        rw [HalfDessin.IsSpecial_def]
        rcases hL' with rfl | rfl <;> [exact Or.inl hLα; exact Or.inr hLα]
      obtain ⟨k, hk⟩ := S.hdvd_int α hα_nint hαS
      rw [halfVertexWeight_bdry_notMem H' excB' m L' (hunew_lbl.trans hLα) hunew_bdry
          (u_new_not_mem_contractExcB S H' u_new mapO hne),
        halfVertexWeight_int S.H S.excB m L' hLα hα_nint, hunew_deg,
        show S.H.G.vertexDegree α + 1 - 1 = S.H.G.vertexDegree α from Nat.add_sub_cancel _ 1,
        hk, show 2 * m * k = (2 * k) * m by ring, Nat.mul_div_cancel _ S.hm,
        show 2 * k * m = k * (2 * m) by ring, Nat.mul_div_cancel _ (by have := S.hm; omega)]
    · rw [halfVertexWeight_of_ne H' excB' m L' (by rw [hunew_lbl]; exact hLα),
        halfVertexWeight_of_ne S.H S.excB m L' hLα]
  exact sum_contract_bij_eq σ α hne_σα u_new mapO hinj hne hsurj
    (halfVertexWeight S.H S.excB m L') (halfVertexWeight H' excB' m L')
    (fun {v} hv' ↦ by
      by_cases hLv : S.H.label v = some L'
      · by_cases hbv : IsBoundaryVertex S.H.G S.H.outerFace v
        · by_cases he : v ∈ S.excB
          · rw [halfVertexWeight_bdry_mem H' excB' m L' ((hlbl hv').trans hLv)
              ((hbdry hv').mpr hbv) ((mem_contractExcB_mapO S H' mapO hinj hv').mpr he),
              halfVertexWeight_bdry_mem S.H S.excB m L' hLv hbv he]
          · rw [halfVertexWeight_bdry_notMem H' excB' m L' ((hlbl hv').trans hLv)
              ((hbdry hv').mpr hbv)
              (fun hc ↦ he ((mem_contractExcB_mapO S H' mapO hinj hv').mp hc)),
              halfVertexWeight_bdry_notMem S.H S.excB m L' hLv hbv he, hdeg hv']
        · rw [halfVertexWeight_int H' excB' m L' ((hlbl hv').trans hLv)
            (fun hc ↦ hbv ((hbdry hv').mp hc)),
            halfVertexWeight_int S.H S.excB m L' hLv hbv, hdeg hv']
      · rw [halfVertexWeight_of_ne H' excB' m L' (fun hc ↦ hLv ((hlbl hv').symm.trans hc)),
          halfVertexWeight_of_ne S.H S.excB m L' hLv])
    hσ0 hα_eq

private theorem typeIIStep_int_and_cnt {m : ℕ} (S S' : ValidState m) (hint : IsIntNormalized S)
    {σ α : S.H.G.Vertex} (hσ : IsBoundaryVertex S.H.G S.H.outerFace σ)
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace α)
    (H' : HalfDessin.{0}) (hSH : S'.H = H') (u_new : H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ σ ∧ v ≠ α → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ σ ∧ v₁ ≠ α) (h2 : v₂ ≠ σ ∧ v₂ ≠ α),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hsurj : ∀ v' : H'.G.Vertex, v' ≠ u_new →
      ∃ (v : S.H.G.Vertex) (hv : v ≠ σ ∧ v ≠ α), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ σ ∧ v ≠ α), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ σ ∧ v ≠ α),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new) :
    IsIntNormalized S' ∧ intCount S' < intCount S := by
  classical
  subst hSH
  have hint' : IsIntNormalized S' := by
    rw [IsIntNormalized_def] at hint ⊢
    intro v' hnb'
    have hu : v' ≠ u_new := fun hc ↦ hnb' (hc ▸ hunew_bdry)
    obtain ⟨v, hv, rfl⟩ := hsurj v' hu
    have hv_norm := hint v (fun hb ↦ hnb' ((hbdry hv).mpr hb))
    rw [hdeg hv]
    refine ⟨fun hL ↦ hv_norm.1 ((hlbl hv).symm.trans hL),
      fun hL ↦ hv_norm.2.1 ((hlbl hv).symm.trans hL), fun hvS' ↦ hv_norm.2.2 ?_⟩
    rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hlbl hv] at hvS'
  have hcnt_lt : intCount S' < intCount S := by
    rw [intCount_eq, intCount_eq]
    have hinj_map : ((univ.filter fun v : S.H.G.Vertex ↦
          ¬ IsBoundaryVertex S.H.G S.H.outerFace v).erase α).card =
        (univ.filter fun v' : S'.H.G.Vertex ↦
          ¬ IsBoundaryVertex S'.H.G S'.H.outerFace v').card := by
      refine card_bij
        (fun v hv ↦ mapO v ⟨fun h ↦ (mem_filter.mp (mem_erase.mp hv).2).2 (h ▸ hσ),
          (mem_erase.mp hv).1⟩)
        (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, fun hb ↦
          (mem_filter.mp (mem_erase.mp hv).2).2 ((hbdry _).mp hb)⟩)
        (fun _ _ _ _ heq ↦ hinj _ _ heq)
        (fun v' hv' ↦ by
          have hnb' : ¬ IsBoundaryVertex S'.H.G S'.H.outerFace v' := (mem_filter.mp hv').2
          have hu' : v' ≠ u_new := fun h ↦ hnb' (h ▸ hunew_bdry)
          obtain ⟨v, hv, rfl⟩ := hsurj v' hu'
          have hnb_v : ¬ IsBoundaryVertex S.H.G S.H.outerFace v := fun hb ↦
            hnb' ((hbdry hv).mpr hb)
          exact ⟨v, mem_erase.mpr ⟨hv.2, mem_filter.mpr ⟨mem_univ _, hnb_v⟩⟩, rfl⟩)
    rw [← hinj_map]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hα_nint⟩)
  exact ⟨hint', hcnt_lt⟩

private theorem typeIIStep {m : ℕ} (S : ValidState m) (hint : IsIntNormalized S)
    (σ : S.H.G.Vertex) (hσ : IsBoundaryVertex S.H.G S.H.outerFace σ)
    (hσ_lbl : S.H.label σ = none) (hσ_deg : S.H.G.vertexDegree σ = 3)
    (e : S.H.G.D) (he_vert : S.H.G.vertexOf e = σ)
    (he_nf : S.H.G.faceOf e ≠ S.H.outerFace)
    (herev_nf : S.H.G.faceOf (S.H.G.edgeRev e) ≠ S.H.outerFace)
    (hα_nint : ¬ IsBoundaryVertex S.H.G S.H.outerFace (S.H.G.vertexOf (S.H.G.edgeRev e))) :
    ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' ∧ intCount S' < intCount S := by
  rcases he_vert with rfl
  let M := S.H.G
  let α := M.vertexOf (M.edgeRev e)
  have hv_ne : S.H.G.vertexOf e ≠ S.H.G.vertexOf (S.H.G.edgeRev e) := fun hc ↦
    hα_nint (hc ▸ hσ)
  obtain ⟨_, _, hre⟩ := typeIIStep_rot S.H hσ hσ_deg rfl he_nf herev_nf
  have hnd1 : M.rot e ≠ e := fun h ↦ he_nf ((hre.symm.trans h) ▸ bdryDart_faceOf S.H hσ)
  let H' := contractHalfDessin S.H hσ hσ_lbl hσ_deg he_nf herev_nf hα_nint hv_ne hnd1
  let eV := contractVertEquiv M e hv_ne hnd1
  let u_new : H'.G.Vertex := eV.symm none
  let mapO (v : M.Vertex) (hv : v ≠ M.vertexOf e ∧ v ≠ α) : H'.G.Vertex :=
    eV.symm (some ⟨v, hv⟩)
  let mapV (v : M.Vertex) : H'.G.Vertex :=
    if h : v ≠ M.vertexOf e ∧ v ≠ α then mapO v h else u_new
  have hinj {v₁ v₂ : M.Vertex} (h1 : v₁ ≠ M.vertexOf e ∧ v₁ ≠ α)
      (h2 : v₂ ≠ M.vertexOf e ∧ v₂ ≠ α) (h : mapO v₁ h1 = mapO v₂ h2) : v₁ = v₂ :=
    congrArg Subtype.val (Option.some.inj (eV.symm.injective h))
  have hne {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) : mapO v hv ≠ u_new := fun h ↦
    Option.some_ne_none _ (eV.symm.injective h)
  have hsurj (v' : H'.G.Vertex) (hv' : v' ≠ u_new) :
      ∃ (v : M.Vertex) (hv : v ≠ M.vertexOf e ∧ v ≠ α), mapO v hv = v' := by
    rcases hx : eV v' with _ | ⟨v, hv⟩
    · exact absurd ((eV.eq_symm_apply).mpr hx) hv'
    · exact ⟨v, hv, (eV.eq_symm_apply).mpr hx |>.symm⟩
  have hdeg {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) :
      H'.G.vertexDegree (mapO v hv) = M.vertexDegree v :=
    contractRG_vertexDegree_some M e hv_ne hnd1 ⟨v, hv⟩
  have hlbl {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) :
      H'.label (mapO v hv) = S.H.label v :=
    contractLabel_some S.H e hv_ne hnd1 ⟨v, hv⟩
  have hbdry {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) :
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex M S.H.outerFace v :=
    contractRG_isBoundaryVertex_some_iff M S.H.outerFace e he_nf herev_nf hnd1
      (bdryDart_faceOf S.H hσ) hv_ne ⟨v, hv⟩
  have hunew_bdry : IsBoundaryVertex H'.G H'.outerFace u_new :=
    contractRG_isBoundaryVertex_none M S.H.outerFace e hσ he_nf herev_nf hnd1
      (bdryDart_faceOf S.H hσ) hv_ne
  have hunew_lbl : H'.label u_new = S.H.label α := contractLabel_none S.H e hv_ne hnd1
  have hunew_deg : H'.G.vertexDegree u_new = M.vertexDegree α + 1 := by
    have hd := contractRG_vertexDegree_none M e hv_ne hnd1
    change (contractRG M e).vertexDegree u_new =
      M.vertexDegree (M.vertexOf e) + M.vertexDegree α - 2 at hd
    change (contractRG M e).vertexDegree u_new = M.vertexDegree α + 1
    rw [hσ_deg] at hd; omega
  have hmapV_ne {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) : mapV v = mapO v hv := by
    dsimp only [mapV]; exact dite_eq_left hv
  have hmapV_e : mapV (M.vertexOf e) = u_new := by
    dsimp only [mapV]; exact dite_eq_right_iff.mpr fun h ↦ absurd rfl h.1
  have hnext (u z : M.Vertex) (hnb : NextBoundaryRG M S.H.outerFace u z) :
      NextBoundaryRG H'.G H'.outerFace (mapV u) (mapV z) :=
    contractRG_nextBoundary M S.H.outerFace e he_nf herev_nf hnd1 (bdryDart_faceOf S.H hσ)
      hv_ne hnb
  let JB' := contractJB S (M.vertexOf e) α hα_nint H' u_new mapO mapV hmapV_ne hmapV_e hinj hne
    hunew_bdry hbdry hnext
  have hJB_rev {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ α) (hm : mapO v hv ∈ JB'.verts) :
      v ∈ S.JB.verts :=
    (mem_contractJB_mapO S hα_nint H' u_new mapO mapV hmapV_ne hmapV_e hinj hne
      hunew_bdry hbdry hnext hv).mp hm
  let S' := contractValidState S (M.vertexOf e) α hα_nint H' JB' u_new mapO hinj hsurj hdeg
    hlbl hbdry hunew_bdry hunew_lbl hunew_deg hJB_rev
  have hr := typeIIStep_hr_eq S hσ_lbl hα_nint H' JB' u_new mapO mapV hmapV_ne hmapV_e hinj
    hne hdeg hlbl rfl
  have hw (L' : DessinLabel) (hL' : L' = .p ∨ L' = .q) :
      halfWeightedCount S'.H S'.excB m L' = halfWeightedCount S.H S.excB m L' :=
    typeIIStep_hw S hv_ne hσ_lbl hα_nint H' u_new mapO hinj hne hsurj hdeg hlbl hbdry
      hunew_bdry hunew_lbl hunew_deg L' hL'
  have hint_cnt := typeIIStep_int_and_cnt S S' hint hσ hα_nint H' rfl u_new mapO hinj hsurj
    hdeg hlbl hbdry hunew_bdry
  exact ⟨S', (ValidState.StepRel_def S S').mpr
    ⟨hr.1, hr.2, hw .p (Or.inl rfl), hw .q (Or.inr rfl)⟩, hint_cnt.1, hint_cnt.2⟩

/-- Apply Type (I) boundary normalization interleaved with Type (II) contractions until every
interior vertex has normalized degree and no degree-3 unlabeled boundary node has an interior
neighbor (`HasNoTypeII`). -/
theorem reduceTypeII {m : ℕ} (S : ValidState m) (hint : IsIntNormalized S) :
    ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' ∧ IsBdryNormalized S' ∧
      HasNoTypeII S' := by
  classical
  have haux : ∀ n : ℕ, ∀ S : ValidState m, IsIntNormalized S → intCount S = n →
      ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' ∧ IsBdryNormalized S' ∧
        HasNoTypeII S' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hint hn
      obtain ⟨S₁, hrel₁, hint₁, hbdry₁, hcnt₁⟩ := normalizeBdry S hint
      by_cases hno : HasNoTypeII S₁
      · exact ⟨S₁, hrel₁, hint₁, hbdry₁, hno⟩
      · rw [HasNoTypeII_def] at hno
        push Not at hno
        rcases hno with ⟨σ, hσ, hσ_lbl, hσ_deg, e, he_vert, he_nf, herev_nf, hα_nint⟩
        obtain ⟨S₂, hrel₂, hint₂, hlt⟩ :=
          typeIIStep S₁ hint₁ σ hσ hσ_lbl hσ_deg e he_vert he_nf herev_nf hα_nint
        obtain ⟨S', hrel₃, hint', hbdry', hno'⟩ :=
          ih (intCount S₂) (by omega) S₂ hint₂ rfl
        exact ⟨S', hrel₁.trans (hrel₂.trans hrel₃), hint', hbdry', hno'⟩
  exact haux (intCount S) S hint rfl

end Papers.arxiv_2409_01651
