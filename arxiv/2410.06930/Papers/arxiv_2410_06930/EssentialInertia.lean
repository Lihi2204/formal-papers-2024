module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2410_06930.ClosedPathInvariance
public import Papers.arxiv_2410_06930.Preliminaries
public import Papers.arxiv_2410_06930.SignReversalInertia

import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Inertia Formulas for Essentially Positive Fredholm Forms and Orthogonals

Establishes the Ballmann--Thorbergsson--Ziller finite-inertia restriction formula for symmetric
Fredholm bilinear forms with finite negative inertia (`negInertia_sub_restrictBilin_eq_of_ne_top`),
together with dimension formulas for `B.toBilinForm.orthogonal V` and
`ker (B|_{V^{⊥_B}})` (`finrank_orthogonal_and_ker_restrict_orthogonal`), used in the proof of
Theorem 1.1 (`maintheorem` / Equation `(2)`) in `arXiv:2410.06930`.

## Main declarations

* `negInertiaIndex_restrict_top`: `(Q.restrict U).negInertiaIndex ⊤ = Q.negInertiaIndex U`.
* `negInertia_sub_restrictBilin_eq_of_ne_top`: restriction inertia difference when
  `B.rieszOp.negInertia ≠ ⊤`.
* `finrank_orthogonal_and_ker_restrict_orthogonal`: finite-dimensionality and rank identities for
  `V^{⊥_B}` and `ker(B|_{V^{⊥_B}})`.

## Source correspondence

Supports the essentially positive and essentially negative branches of Theorem 1.1
(`maintheorem`, `eq2`) in `Spectralflow_Maslovreduction.tex`
(`sectionproof`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap SpectralFlow
open LinearMap (BilinForm)
open scoped InnerProductSpace ENNReal

section EssentialInertia

private lemma finiteDimensional_of_forall_finrank_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    (m : ℕ) (hle : ∀ U : Submodule ℝ M, FiniteDimensional ℝ U → Module.finrank ℝ U ≤ m) :
    FiniteDimensional ℝ M := by
  by_contra hinf
  have hbuild (k : ℕ) : ∃ f : Fin k → M, LinearIndependent ℝ f := by
    induction k with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      have hfin_sp : FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range f)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
      have hne_top : Submodule.span ℝ (Set.range f) ≠ ⊤ := fun htop ↦
        have : FiniteDimensional ℝ (⊤ : Submodule ℝ M) := htop ▸ hfin_sp
        hinf Submodule.topEquiv.finiteDimensional
      obtain ⟨x, hx⟩ : ∃ x : M, x ∉ Submodule.span ℝ (Set.range f) := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.mpr fun z _ ↦ hall z)
      exact ⟨Fin.snoc f x, hf.finSnoc hx⟩
  obtain ⟨f, hf⟩ := hbuild (m + 1)
  have hfin_sp : FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hdim_sp : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range f)) = m + 1 := by
    rw [finrank_span_eq_card hf, Fintype.card_fin]
  have hle_m := hle (Submodule.span ℝ (Set.range f)) hfin_sp
  omega

private lemma cofg_map_subtype_local {X : Type*} [AddCommGroup X] [Module ℝ X]
    {M : Submodule ℝ X} (hM : M.CoFG) {N : Submodule ℝ M} (hN : N.CoFG) :
    (N.map M.subtype).CoFG := by
  have : Module.Finite ℝ (X ⧸ M) := hM
  have : Module.Finite ℝ (M ⧸ N) := hN
  set L : Submodule ℝ X := N.map M.subtype
  have hLM : L ≤ M := Submodule.map_subtype_le M N
  set K : Submodule ℝ (X ⧸ L) := M.map L.mkQ
  let φ : (M ⧸ N) →ₗ[ℝ] K :=
    LinearMap.codRestrict K (N.liftQ (L.mkQ ∘ₗ M.subtype) fun u hu ↦ by
      change L.mkQ (u : X) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hu) (fun q ↦ by
        obtain ⟨m, rfl⟩ := N.mkQ_surjective q
        exact ⟨m.1, m.2, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨x, hxM, rfl⟩⟩
    exact ⟨N.mkQ ⟨x, hxM⟩, Subtype.ext rfl⟩
  have : Module.Finite ℝ K := Module.Finite.of_surjective φ hφ_surj
  have : Module.Finite ℝ ((X ⧸ L) ⧸ K) :=
    Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient L M hLM).symm
  exact Module.Finite.of_submodule_quotient K

private lemma cofg_inf_local {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : Submodule ℝ X} [A.CoFG] [B.CoFG] : (A ⊓ B).CoFG := by
  let f : X →ₗ[ℝ] (X ⧸ A) × (X ⧸ B) := A.mkQ.prod B.mkQ
  have hker : LinearMap.ker f = A ⊓ B := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact Module.Finite.equiv
    ((Submodule.quotEquivOfEq (A ⊓ B) (LinearMap.ker f) hker.symm).trans
      f.quotKerEquivRange).symm

/-- Equivalence between `negInertiaIndex ⊤` of `Q.restrict U` and `Q.negInertiaIndex U`. -/
lemma negInertiaIndex_restrict_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : BilinForm ℝ V) (U : Submodule ℝ V) :
    (Q.restrict U).negInertiaIndex ⊤ = Q.negInertiaIndex U := by
  have hsets : (Q.restrict U).negDefDims ⊤ = Q.negDefDims U := by
    ext d; simp only [LinearMap.BilinForm.mem_negDefDims_iff, le_top, true_and]
    refine ⟨fun ⟨W', _, hNeg, hdim⟩ ↦ ⟨W'.map U.subtype, Submodule.map_subtype_le U W',
        Module.Finite.map W' U.subtype,
        fun _ ⟨u, hu, hux⟩ hne ↦ hux ▸ hNeg u hu fun h ↦ hne (hux ▸ congrArg U.subtype h),
        hdim ▸ Submodule.finrank_map_subtype_eq U W'⟩,
      fun ⟨W, hWU, _, hNeg, hdim⟩ ↦ ⟨W.comap U.subtype, Module.Finite.of_injective
        ({ toFun := fun u ↦ ⟨u.1.1, u.2⟩, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } : W.comap U.subtype →ₗ[ℝ] W)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun w : W ↦ (w : V)) h))),
        fun u hu hne ↦ hNeg u.1 hu fun h ↦ hne (Subtype.ext h),
        by
          rw [← Submodule.finrank_map_subtype_eq U (W.comap U.subtype),
            Submodule.map_comap_eq_of_le (U.range_subtype.symm ▸ hWU)]
          exact hdim⟩⟩
  rw [LinearMap.BilinForm.negInertiaIndex_def, LinearMap.BilinForm.negInertiaIndex_def, hsets]

private theorem exists_cofg_isPosDefOn_of_negInertia_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : B.toBilinForm.IsSymm) (hB_fred : B.IsFredholm) (hB_neg : B.rieszOp.negInertia ≠ ⊤)
    (V : Submodule ℝ H) (hV_closed : IsClosed (V : Set H)) [V.CoFG] :
    ∃ Z : Submodule ℝ H, Z ≤ V ∧ IsClosed (Z : Set H) ∧ Z.CoFG ∧
      ∀ z ∈ Z, z ≠ 0 → 0 < B z z := by
  let A : H →L[ℝ] H := B.rieszOp
  have hA_sa : IsSelfAdjoint A := (isSelfAdjoint_rieszOp_iff B).mpr hB_symm
  have hA_fred : A.IsFredholm := (isFredholm_rieszOp_iff B).mpr hB_fred
  let K : Submodule ℝ H := A.ker
  have hK_fin : FiniteDimensional ℝ K := hA_fred.finite_ker
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hK_orth_cl : IsClosed (Kᗮ : Set H) := K.isClosed_orthogonal
  have : CompleteSpace Kᗮ := hK_orth_cl.completeSpace_coe
  have hK_orth_cofg : Kᗮ.CoFG := by
    let eqv : (H ⧸ Kᗮ) ≃ₗ[ℝ] K :=
      Kᗮ.quotientEquivOrthogonal.toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ (Submodule.orthogonal_orthogonal (K := K)))
    exact eqv.symm.finiteDimensional
  let D : Kᗮ →L[ℝ] Kᗮ := Kᗮ.orthogonalProjectionOnto ∘L A ∘L Kᗮ.subtypeL
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_compress hA_sa Kᗮ
  have hD_inv : D.IsInvertible := (isAdmissibleSchurSubspace_ker hA_sa hA_fred).2
  have hD_eq : D = ContinuousLinearMap.adjoint Kᗮ.subtypeL ∘L A ∘L Kᗮ.subtypeL := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [comp_apply, comp_apply, comp_apply, comp_apply, adjoint_inner_left,
      orthProj_inner_subtype]; rfl
  have hD_neg : D.negInertia ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB_neg ?_
    rw [hD_eq]
    exact negInertia_adjoint_comp_le A Kᗮ.subtypeL
  obtain ⟨δ, Pp, Pm, hδpos, hsum1, hPm_idem, hPp_bound, hPm_bound⟩ :=
    cfc_pos_neg_projections hD_sa hD_inv
  have hPm_range_fin : FiniteDimensional ℝ ↥(LinearMap.range Pm.toLinearMap) := by
    refine finiteDimensional_of_forall_finrank_le D.negInertia.toNat fun U _ ↦ ?_
    let U' : Submodule ℝ Kᗮ := U.map (LinearMap.range Pm.toLinearMap).subtype
    have hU'_neg : D.innerBilinForm.IsNegDefOn U' := fun u hu hune ↦ by
      obtain ⟨y, _, hyu⟩ := Submodule.mem_map.mp hu
      obtain ⟨w, hw⟩ := y.2
      have hu_pm : Pm u = u := by
        rw [← hyu, Submodule.coe_subtype, ← hw]
        exact DFunLike.congr_fun hPm_idem w
      have hneg := hPm_bound u; rw [hu_pm, real_inner_self_eq_norm_sq] at hneg
      have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hune)
      rw [innerBilinForm_apply]
      nlinarith only [hneg, hδpos, hnorm_pos]
    have hU'_fin : FiniteDimensional ℝ U' := Module.Finite.map U _
    have hle := le_negInertia_of_isNegDefOn hU'_fin hU'_neg
    rw [← ENat.natCast_toNat hD_neg] at hle
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range Pm.toLinearMap) U]
    exact Nat.cast_le (α := ℕ∞).mp hle
  let W_K : Submodule ℝ Kᗮ := Pm.ker
  have hWK_cl : IsClosed (W_K : Set Kᗮ) := isClosed_singleton.preimage Pm.continuous
  have hWK_cofg : W_K.CoFG := Pm.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  have hWK_pos : ∀ y ∈ W_K, y ≠ 0 → 0 < ⟪y, D y⟫_ℝ := fun y hy hyne ↦ by
    have hPm0 : Pm y = 0 := by rwa [LinearMap.mem_ker, coe_coe] at hy
    have hPpy : Pp y = y := by
      have h1 : (Pp + Pm) y = y := by rw [hsum1]; simp
      rwa [add_apply, hPm0, add_zero] at h1
    have hpos := hPp_bound y; rw [hPpy, real_inner_self_eq_norm_sq] at hpos
    have hnorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
    nlinarith only [hpos, hδpos, hnorm_pos]
  let W₀ : Submodule ℝ H := W_K.map Kᗮ.subtype
  have hW₀_cl : IsClosed (W₀ : Set H) := by
    rw [Submodule.map_coe]; exact hK_orth_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hWK_cl
  have hW₀_cofg : W₀.CoFG := cofg_map_subtype_local hK_orth_cofg hWK_cofg
  refine ⟨W₀ ⊓ V, inf_le_right, hW₀_cl.inter hV_closed, cofg_inf_local, fun z hz hzne ↦ ?_⟩
  obtain ⟨y, hyW, rfl⟩ := Submodule.mem_map.mp hz.1
  have hyne : y ≠ 0 := fun h ↦ hzne (by simp [h])
  have hpos := hWK_pos y hyW hyne
  rwa [show ⟪y, D y⟫_ℝ = B (y : H) (y : H) by
    dsimp only [D]; rw [comp_apply, comp_apply, inner_orthProj_eq, real_inner_comm,
      inner_rieszOp_left]; rfl] at hpos

private lemma negInertia_rieszOp_eq_negInertiaIndex_orthogonal_of_posDef {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : H →L[ℝ] H →L[ℝ] ℝ} (hB_symm : B.toBilinForm.IsSymm) (hB_fred : B.IsFredholm)
    {Z : Submodule ℝ H} (hZ_cl : IsClosed (Z : Set H)) [Z.CoFG]
    (hZ_pos : ∀ z ∈ Z, z ≠ 0 → 0 < B z z) :
    B.rieszOp.negInertia =
      ((((B.restrictBilin (B.toBilinForm.orthogonal Z)).toBilinForm).negInertiaIndex ⊤ : ℕ) :
        ℕ∞) := by
  let U : Submodule ℝ H := B.toBilinForm.orthogonal Z
  have hZ_disj : Disjoint Z U := Submodule.disjoint_def.mpr fun z hzZ hzU ↦ by
    by_contra hne
    have hlt := hZ_pos z hzZ hne
    have h0 : B z z = 0 := hzU z hzZ
    linarith [hlt, h0]
  have hTop : Z.IsTopCompl U :=
    hB_fred.isTopCompl_orthogonal_of_disjoint (Or.inl hB_symm) hZ_cl hZ_disj
  have : FiniteDimensional ℝ U := hB_fred.finiteDimensional_orthogonal (Or.inl hB_symm) hZ_cl
  let QU : BilinForm ℝ U := (B.restrictBilin U).toBilinForm
  refine le_antisymm ?_ ?_
  · rw [negInertia_le_iff]; intro N hfinN hNegN
    let πU : H →L[ℝ] U := U.projectionOntoL Z hTop.symm
    have hinj : Function.Injective (πU.toLinearMap.domRestrict N) :=
      (injective_iff_map_eq_zero _).mpr fun ⟨x, hxN⟩ hx0 ↦ by
        have hxU0 : U.projectionL Z hTop.symm x = 0 := congrArg Subtype.val hx0
        have hxZ : x ∈ Z := by
          have hsp := (Submodule.projectionL_add_projectionL_eq_self hTop x).symm
          rw [hxU0, add_zero] at hsp
          rw [hsp]; exact Submodule.projectionL_apply_mem hTop x
        apply Subtype.ext
        by_contra hne
        have hlt : B.rieszOp.innerBilinForm x x < 0 := hNegN x hxN hne
        rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left] at hlt
        linarith [hZ_pos x hxZ hne]
    have hNU_neg : QU.IsNegDefOn (N.map (πU : H →ₗ[ℝ] U)) := by
      rintro u ⟨x, hxN, rfl⟩ hune
      have hxne : x ≠ 0 := fun h ↦ hune (by simp [h])
      let z := Z.projectionL U hTop x
      have hzZ : z ∈ Z := Submodule.projectionL_apply_mem hTop x
      have hsplit : x = z + (πU x : H) :=
        (Submodule.projectionL_add_projectionL_eq_self hTop x).symm
      have hBzu : B z (πU x : H) = 0 := (πU x).2 z hzZ
      have hBuz : B (πU x : H) z = 0 := (hB_symm.eq (πU x : H) z).trans hBzu
      have hBxx : B x x = B z z + B (πU x : H) (πU x : H) := by
        conv_lhs => rw [hsplit]
        simp only [map_add, add_apply, hBzu, hBuz]
        ring
      have hBzz : 0 ≤ B z z := by
        by_cases hz0 : z = 0
        · simp [hz0]
        · exact (hZ_pos z hzZ hz0).le
      have hlt : B x x < 0 := by
        have h1 := hNegN x hxN hxne
        rwa [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left] at h1
      change B (πU x : H) (πU x : H) < 0
      linarith only [hBxx, hBzz, hlt]
    have hle_ind :=
      QU.finrank_le_negInertiaIndex (QU.negDefDims_bddAbove_of_finite ⊤) le_top hNU_neg
    have hdim_eq : Module.finrank ℝ N = Module.finrank ℝ ↥(N.map (πU : H →ₗ[ℝ] U)) := by
      rw [← show LinearMap.range (πU.toLinearMap.domRestrict N) = N.map (πU : H →ₗ[ℝ] U) by
        ext y; simp]
      exact (LinearMap.finrank_range_of_inj hinj).symm
    exact Nat.cast_le.mpr (hdim_eq ▸ hle_ind)
  · obtain ⟨W, _, _, hWNeg, hWdim⟩ :=
      Nat.sSup_mem (QU.negDefDims_nonempty ⊤) (QU.negDefDims_bddAbove_of_finite ⊤)
    rw [← QU.negInertiaIndex_def] at hWdim
    have hW_fin : FiniteDimensional ℝ ↥(W.map U.subtype) := Module.Finite.map W _
    have hW_neg : B.rieszOp.innerBilinForm.IsNegDefOn (W.map U.subtype) := by
      rintro _ ⟨u, huW, rfl⟩ hune
      have hu0 : u ≠ 0 := fun h ↦ hune (by simp [h])
      rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left]
      exact hWNeg u huW hu0
    have hdim_map : Module.finrank ℝ ↥(W.map U.subtype) = Module.finrank ℝ W :=
      Submodule.finrank_map_subtype_eq U W
    rw [← hWdim, ← hdim_map]
    exact le_negInertia_of_isNegDefOn hW_fin hW_neg

/-- Inertia restriction formula for a symmetric Fredholm bilinear form with finite negative inertia
restricted to a closed finite-codimensional subspace `V`. -/
lemma negInertia_sub_restrictBilin_eq_of_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : B.toBilinForm.IsSymm) (hB_fred : B.IsFredholm) (hB_neg : B.rieszOp.negInertia ≠ ⊤)
    (V : Submodule ℝ H) (hV_closed : IsClosed (V : Set H)) [CompleteSpace V] [V.CoFG] :
    (B.rieszOp.negInertia.toNat : ℤ) - ((B.restrictBilin V).rieszOp.negInertia.toNat : ℤ) =
      ((((B.restrictBilin (B.toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ : ℕ) : ℤ) +
        (Module.finrank ℝ ↥(V ⊓ B.toBilinForm.orthogonal V) : ℤ) -
        (Module.finrank ℝ ↥(V ⊓ B.ker) : ℤ) := by
  obtain ⟨Z, hZV, hZ_cl, hZ_cofg, hZ_pos⟩ :=
    exists_cofg_isPosDefOn_of_negInertia_ne_top hB_symm hB_fred hB_neg V hV_closed
  have : Z.CoFG := hZ_cofg
  let U : Submodule ℝ H := B.toBilinForm.orthogonal Z
  have : FiniteDimensional ℝ U := hB_fred.finiteDimensional_orthogonal (Or.inl hB_symm) hZ_cl
  have hH_ind :=
    negInertia_rieszOp_eq_negInertiaIndex_orthogonal_of_posDef hB_symm hB_fred hZ_cl hZ_pos
  have hH_toNat : B.rieszOp.negInertia.toNat =
      ((B.restrictBilin U).toBilinForm).negInertiaIndex ⊤ := by
    rw [hH_ind, ENat.toNat_natCast]
  let Z_V : Submodule ℝ V := Z.comap V.subtype
  have hZV_map : Z_V.map V.subtype = Z :=
    Submodule.map_comap_eq_of_le (V.range_subtype.symm ▸ hZV)
  have hZV_cl : IsClosed (Z_V : Set V) := hZ_cl.preimage continuous_subtype_val
  have hZV_cofg : Z_V.CoFG := by
    let φ : (V ⧸ Z_V) →ₗ[ℝ] (H ⧸ Z) :=
      Z_V.liftQ (Z.mkQ ∘ₗ V.subtype) fun u hu ↦ by
        change Z.mkQ (u : H) = 0
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q hq ↦ by
      obtain ⟨v, rfl⟩ := Z_V.mkQ_surjective q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change Z.mkQ (v : H) = 0 at hq
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact Module.Finite.of_injective φ hinj
  have : Z_V.CoFG := hZV_cofg
  have hBV_symm : (B.restrictBilin V).toBilinForm.IsSymm :=
    isSymm_toBilinForm_restrictBilin hB_symm V
  have hBV_fred : (B.restrictBilin V).IsFredholm := hB_fred.restrictBilin hV_closed
  have hV_ind := negInertia_rieszOp_eq_negInertiaIndex_orthogonal_of_posDef hBV_symm hBV_fred hZV_cl
    fun z hz hzne ↦ hZ_pos (z : H) hz (fun h ↦ hzne (Subtype.ext h))
  have hV_toNat : (B.restrictBilin V).rieszOp.negInertia.toNat =
      (((B.restrictBilin V).restrictBilin
        ((B.restrictBilin V).toBilinForm.orthogonal Z_V)).toBilinForm).negInertiaIndex ⊤ := by
    rw [hV_ind, ENat.toNat_natCast]
  have hZ_disj : Disjoint Z U := Submodule.disjoint_def.mpr fun z hzZ hzU ↦ by
    by_contra hne
    have h0 : B z z = 0 := hzU z hzZ
    linarith [hZ_pos z hzZ hne, h0]
  let U_V : Submodule ℝ V := (B.restrictBilin V).toBilinForm.orthogonal Z_V
  let VU : Submodule ℝ U := V.comap U.subtype
  let ψUV : U_V ≃ₗ[ℝ] VU :=
    { toFun := fun u ↦ ⟨⟨u.1.1, fun z hz ↦ u.2 ⟨z, hZV hz⟩ hz⟩, u.1.2⟩
      invFun := fun v ↦ ⟨⟨v.1.1, v.2⟩, fun z hz ↦ v.1.2 z.1 hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hUV_ind :
      (((B.restrictBilin V).restrictBilin U_V).toBilinForm).negInertiaIndex ⊤ =
      (((B.restrictBilin U).toBilinForm.restrict VU).negInertiaIndex ⊤) := by
    have : FiniteDimensional ℝ U_V := hBV_fred.finiteDimensional_orthogonal (Or.inl hBV_symm) hZV_cl
    have : FiniteDimensional ℝ VU := inferInstance
    exact negInertiaIndex_top_congr _ _ ψUV fun _ _ ↦ rfl
  have hBTZ := LinearMap.BilinForm.negInertiaIndex_sub_restrict_eq
    (isSymm_toBilinForm_restrictBilin hB_symm U) VU
  have h1 := orthogonal_orthogonal_inf_inf_orthogonal_eq hB_fred (Or.inl hB_symm) hZV hZ_cl hZ_cofg
    hV_closed inferInstance hZ_disj
  have h2 := inf_orthogonal_orthogonal_inf_eq hB_fred (Or.inl hB_symm) hZV hZ_cl hZ_cofg
    hV_closed inferInstance hZ_disj
  have h3 := map_subtype_inf_ker_restrictBilin_orthogonal hB_fred (Or.inl hB_symm) V hZ_cl
    hZ_cofg hZ_disj
  have hVU_orth_map : ((B.restrictBilin U).toBilinForm.orthogonal VU).map U.subtype =
      B.toBilinForm.orthogonal V := by
    rw [← h1, inf_comm]; ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff,
      toBilinForm_apply, restrictBilin_apply, Submodule.coe_subtype, VU, Submodule.mem_comap]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨u.2, fun w ⟨hwU, hwV⟩ ↦ hu ⟨w, hwU⟩ hwV⟩,
      fun ⟨hxU, hxO⟩ ↦ ⟨⟨x, hxU⟩, fun w hwV ↦ hxO w.1 ⟨w.2, hwV⟩, rfl⟩⟩
  have hVU_rad_map : (VU ⊓ (B.restrictBilin U).toBilinForm.orthogonal VU).map U.subtype =
      V ⊓ B.toBilinForm.orthogonal V := by
    rw [← h2]; ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff,
      toBilinForm_apply, restrictBilin_apply, Submodule.coe_subtype, VU, Submodule.mem_comap]
    refine ⟨fun ⟨u, ⟨huV, huO⟩, hux⟩ ↦ hux ▸ ⟨⟨u.2, huV⟩, fun w ⟨hwU, hwV⟩ ↦ huO ⟨w, hwU⟩ hwV⟩,
      fun ⟨⟨hxU, hxV⟩, hxO⟩ ↦ ⟨⟨x, hxU⟩, ⟨hxV, fun w hwV ↦ hxO w.1 ⟨w.2, hwV⟩⟩, rfl⟩⟩
  have hVU_ker_map : (VU ⊓ LinearMap.ker (B.restrictBilin U).toBilinForm).map U.subtype =
      V ⊓ B.ker := by
    rw [← h3]; congr 1
    ext u; simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, coe_coe,
      Submodule.coe_subtype]
    refine ⟨fun ⟨huV, huK⟩ ↦ ⟨huV, ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun huK y⟩,
      fun ⟨huV, huK⟩ ↦ ⟨huV, LinearMap.ext fun y ↦ DFunLike.congr_fun huK y⟩⟩
  have horth_ind :
      (((B.restrictBilin U).toBilinForm.restrict
          ((B.restrictBilin U).toBilinForm.orthogonal VU)).negInertiaIndex ⊤) =
      (((B.restrictBilin (B.toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤) := by
    let ψO : ↥((B.restrictBilin U).toBilinForm.orthogonal VU) ≃ₗ[ℝ]
        ↥(B.toBilinForm.orthogonal V) :=
      (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) _).trans
        (LinearEquiv.ofEq _ _ hVU_orth_map)
    have : FiniteDimensional ℝ ↥(B.toBilinForm.orthogonal V) :=
      hB_fred.finiteDimensional_orthogonal (Or.inl hB_symm) hV_closed
    exact negInertiaIndex_top_congr _ _ ψO fun _ _ ↦ rfl
  have hrad_dim : Module.finrank ℝ ↥(VU ⊓ (B.restrictBilin U).toBilinForm.orthogonal VU) =
      Module.finrank ℝ ↥(V ⊓ B.toBilinForm.orthogonal V) := by
    rw [← Submodule.finrank_map_subtype_eq U _, hVU_rad_map]
  have hker_dim : Module.finrank ℝ ↥(VU ⊓ LinearMap.ker (B.restrictBilin U).toBilinForm) =
      Module.finrank ℝ ↥(V ⊓ B.ker) := by
    rw [← Submodule.finrank_map_subtype_eq U _, hVU_ker_map]
  rw [hH_toNat, hV_toNat, hUV_ind]
  rw [hBTZ, horth_ind, hrad_dim, hker_dim]

private lemma range_rieszOp_eq_ker_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : B.toBilinForm.IsSymm) (hB_fred : B.IsFredholm) :
    LinearMap.range (B.rieszOp : H →ₗ[ℝ] H) = B.rieszOp.kerᗮ := by
  let A := B.rieszOp
  have hA_sa : IsSelfAdjoint A := (isSelfAdjoint_rieszOp_iff B).mpr hB_symm
  have hA_fred : A.IsFredholm := (isFredholm_rieszOp_iff B).mpr hB_fred
  have hR_cl : IsClosed (LinearMap.range (A : H →ₗ[ℝ] H) : Set H) := hA_fred.isClosed_range
  have : CompleteSpace ↥(LinearMap.range (A : H →ₗ[ℝ] H)) := hR_cl.completeSpace_coe
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]; intro k hk
    have hk0 : A k = 0 := by rwa [LinearMap.mem_ker, coe_coe] at hk
    change ⟪k, A x⟫_ℝ = 0
    rw [← adjoint_inner_left, hA_sa.adjoint_eq, hk0, inner_zero_left]
  · let R := LinearMap.range (A : H →ₗ[ℝ] H)
    let p := R.orthogonalProjectionOnto z
    let q := z - (p : H)
    have hq_orth : q ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal z
    have hq_ker : q ∈ A.ker := by
      rw [LinearMap.mem_ker, coe_coe]
      refine ext_inner_left ℝ fun x ↦ ?_
      rw [inner_zero_right, ← hA_sa.adjoint_eq, adjoint_inner_right]
      exact (Submodule.mem_orthogonal R q).mp hq_orth (A x) ⟨x, rfl⟩
    have hp_orth : (p : H) ∈ A.kerᗮ := fun k hk ↦ by
      obtain ⟨x, hx⟩ := p.2
      rw [← hx]; change ⟪k, A x⟫_ℝ = 0
      rw [← adjoint_inner_left, hA_sa.adjoint_eq,
        show A k = 0 from by rwa [LinearMap.mem_ker, coe_coe] at hk, inner_zero_left]
    have hq_ker_orth : q ∈ A.kerᗮ := A.kerᗮ.sub_mem hz hp_orth
    have hq0 : q = 0 := A.ker.isCompl_orthogonal.disjoint.le_bot ⟨hq_ker, hq_ker_orth⟩
    have hzp : z = (p : H) := sub_eq_zero.mp hq0
    rw [hzp]; exact p.2

/-- Dimension identities for `B.toBilinForm.orthogonal V` and `ker(B|_{V^{⊥_B}})` used in the
essentially-negative branch of Theorem 1.1. -/
lemma finrank_orthogonal_and_ker_restrict_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : B.toBilinForm.IsSymm) (hB_fred : B.IsFredholm)
    (V : Submodule ℝ H) (hV_cl : IsClosed (V : Set H)) [CompleteSpace V] [V.CoFG] :
    let U := B.toBilinForm.orthogonal V
    FiniteDimensional ℝ U ∧
      Module.finrank ℝ U = Module.finrank ℝ (H ⧸ V) + Module.finrank ℝ ↥(V ⊓ B.ker) ∧
      Module.finrank ℝ (LinearMap.ker (B.restrictBilin U).toBilinForm) +
          Module.finrank ℝ ↥(V ⊓ B.ker) =
        Module.finrank ℝ ↥(V ⊓ U) + Module.finrank ℝ B.ker := by
  intro U
  have hsymm (a b : H) : B a b = B b a := hB_symm.eq a b
  have hU_fin : FiniteDimensional ℝ U := hB_fred.finiteDimensional_orthogonal (Or.inl hB_symm) hV_cl
  let A := B.rieszOp
  have hA_sa : IsSelfAdjoint A := (isSelfAdjoint_rieszOp_iff B).mpr hB_symm
  have hA_fred : A.IsFredholm := (isFredholm_rieszOp_iff B).mpr hB_fred
  have hK_fin : FiniteDimensional ℝ A.ker := hA_fred.finite_ker
  have : CompleteSpace A.ker := FiniteDimensional.completeSpace ℝ A.ker
  have hV_orth_fin : FiniteDimensional ℝ Vᗮ :=
    V.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  have : CompleteSpace Vᗮ := FiniteDimensional.completeSpace ℝ Vᗮ
  have hker_eq : A.ker = B.ker := ker_rieszOp B
  have hBker_le_U : B.ker ≤ U := fun x hx v _ ↦ by
    change B v x = 0
    rw [hsymm v x]
    exact DFunLike.congr_fun (show B x = 0 from hx) v
  have hAU (u : U) : A u.1 ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [real_inner_comm, inner_rieszOp_left, hsymm u.1 v]
    exact u.2 v hv
  let M : U →ₗ[ℝ] Vᗮ :=
    { toFun := fun u ↦ ⟨A u.1, hAU u⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add A _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul A _ _) }
  have hM_ker_dim : Module.finrank ℝ (LinearMap.ker M) = Module.finrank ℝ B.ker := by
    have hmap : (LinearMap.ker M).map U.subtype = B.ker := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe, Submodule.coe_subtype]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hBker_le_U (LinearMap.mem_ker.mpr hx)⟩, ?_, rfl⟩⟩
      · have hAu : (u : H) ∈ A.ker := LinearMap.mem_ker.mpr (congrArg Subtype.val hu)
        have hBu : (u : H) ∈ B.ker := hker_eq ▸ hAu
        rw [← hux]; exact hBu
      · apply Subtype.ext
        have hxA : x ∈ A.ker := hker_eq.symm ▸ (LinearMap.mem_ker.mpr hx)
        exact LinearMap.mem_ker.mp hxA
    rw [← Submodule.finrank_map_subtype_eq U _, hmap]
  have hM_range_eq : LinearMap.range M = (A.kerᗮ).comap Vᗮ.subtype := by
    rw [← range_rieszOp_eq_ker_orthogonal hB_symm hB_fred]
    ext ⟨z, hzV⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype, M,
      LinearMap.coe_mk, AddHom.coe_mk, coe_coe]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, congrArg Subtype.val hu⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hxU : x ∈ U := fun v hv ↦ by
      change B v x = 0
      rw [hsymm v x, ← inner_rieszOp_left B x v, real_inner_comm]
      have h0 := (Submodule.mem_orthogonal V z).mp hzV v hv
      rw [← hx] at h0; exact h0
    exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  let π : A.ker →ₗ[ℝ] Vᗮ :=
    { toFun := fun k ↦ Vᗮ.orthogonalProjectionOnto (k : H)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  have hπ_ker_dim : Module.finrank ℝ (LinearMap.ker π) = Module.finrank ℝ ↥(V ⊓ B.ker) := by
    have hmap : (LinearMap.ker π).map A.ker.subtype = V ⊓ B.ker := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf,
        Submodule.coe_subtype, π, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨?_, hkx ▸ show (k : H) ∈ B.ker from hker_eq ▸ k.2⟩,
        fun ⟨hxV, hxK⟩ ↦ ⟨⟨x, hker_eq.symm ▸ (LinearMap.mem_ker.mpr hxK)⟩, ?_, rfl⟩⟩
      · rw [← hkx]
        have h0 : (Vᗮ.orthogonalProjectionOnto (k : H) : H) = 0 := congrArg Subtype.val hk
        change Vᗮ.starProjection (k : H) = 0 at h0
        rwa [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
      · apply Subtype.ext; change Vᗮ.starProjection x = 0
        rwa [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    rw [← Submodule.finrank_map_subtype_eq A.ker _, hmap]
  have hπ_range_orth : (LinearMap.range π)ᗮ = LinearMap.range M := by
    rw [hM_range_eq]
    ext z; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.coe_subtype, π, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun h k hk ↦ ?_, fun h u ⟨k, hk⟩ ↦ ?_⟩
    · have h0 := h (Vᗮ.orthogonalProjectionOnto k) ⟨⟨k, hk⟩, rfl⟩
      rwa [orthProj_inner_subtype] at h0
    · rw [← hk, orthProj_inner_subtype]
      exact h k k.2
  have hM_rk := LinearMap.finrank_range_add_finrank_ker M
  have hπ_rk := LinearMap.finrank_range_add_finrank_ker π
  have hV_orth_split := (LinearMap.range π).finrank_add_finrank_orthogonal
  rw [hπ_range_orth] at hV_orth_split
  have hV_quot : Module.finrank ℝ Vᗮ = Module.finrank ℝ (H ⧸ V) :=
    V.quotientEquivOrthogonal.toLinearEquiv.finrank_eq.symm
  have hK_dim_eq : Module.finrank ℝ A.ker = Module.finrank ℝ B.ker := by rw [hker_eq]
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ (H ⧸ V) + Module.finrank ℝ ↥(V ⊓ B.ker) := by
    rw [hM_ker_dim] at hM_rk
    rw [hπ_ker_dim, hK_dim_eq] at hπ_rk
    omega
  have hU_orth_eq : B.toBilinForm.orthogonal U = V ⊔ B.ker := by
    have h0 := orthogonal_orthogonal_toBilinForm_of_isClosed_cofg hB_fred (Or.inl hB_symm)
      hV_cl inferInstance
    simpa [U, ker_toBilinForm] using h0
  have hker_BU_map : (LinearMap.ker (B.restrictBilin U).toBilinForm).map U.subtype =
      (U ⊓ V) ⊔ B.ker := by
    have h1 : (LinearMap.ker (B.restrictBilin U).toBilinForm).map U.subtype =
        U ⊓ B.toBilinForm.orthogonal U := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf,
        LinearMap.BilinForm.mem_orthogonal_iff, toBilinForm_apply, Submodule.coe_subtype]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨hux ▸ u.2, fun v hv ↦ ?_⟩,
        fun ⟨hxU, hxO⟩ ↦ ⟨⟨x, hxU⟩, ?_, rfl⟩⟩
      · change B v x = 0; rw [← hux, hsymm v u.1]; exact DFunLike.congr_fun hu ⟨v, hv⟩
      · ext y; change B x y.1 = 0; rw [hsymm x y.1]; exact hxO y.1 y.2
    rw [h1, hU_orth_eq]
    refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (le_inf hBker_le_U le_sup_right))
    rintro x ⟨hxU, hxVK⟩
    obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hxVK
    have hvU : v ∈ U := by
      have hsub := U.sub_mem hxU (hBker_le_U hk)
      rwa [add_sub_cancel_right] at hsub
    exact Submodule.add_mem_sup ⟨hvU, hv⟩ hk
  have : FiniteDimensional ℝ B.ker := hker_eq ▸ hK_fin
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) B.ker
  have hinf_eq : (U ⊓ V) ⊓ B.ker = V ⊓ B.ker := by
    rw [inf_comm U V, inf_assoc, inf_eq_right.mpr hBker_le_U]
  rw [← hker_BU_map, Submodule.finrank_map_subtype_eq U _, hinf_eq, inf_comm U V] at hsup_dim
  exact ⟨hU_fin, hU_dim, by omega⟩

end EssentialInertia

end Papers.arxiv_2410_06930

end
