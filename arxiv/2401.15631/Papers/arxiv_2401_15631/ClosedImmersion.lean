module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez,
   Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631,
   https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15631.GabrielQuotient

/-!
# Closed Immersions of Non-Commutative Projective Spaces over Schematic Semi-Graded Rings

Formalization of the main theorem and corollary from Section 3 of Andrés Chacón, María Camila
Ramírez, and Armando Reyes, *Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`):

- **Functors `i_*`, `i^!`, `i^*` and Lemma 3.12 (`\label{Prop adjoint_and_fully}`)**:
  `closedPushforward`, `closedExceptionalPullback`, `closedPullback`, the adjunction
  `adjClosedPushforwardExceptional` (`i_* ⊣ i^!`), and full faithfulness of `i_*`
  (`fullyFaithfulClosedPushforward`).
- **Condition `(*)` and Lemma 3.13 (`\label{lemma}`)**:
  `SatisfiesStarCondition` and `isClosedLSG_pushforward_of_star` showing that `f_*(E) ∈ 𝒞-R`
  whenever `E ∈ 𝒞-(R/J)` and `J` satisfies condition `(*)`.
- **Theorem 3.14 (`\label{Smith2003Theorem3.2Generalization}`)**:
  `closedImmersion_of_compatible_star`, establishing that the induced adjoint triple
  `i = (i^*, i_*, i^!) : 𝒞-(R/J) ⟶ 𝒞-R` is a closed immersion of non-commutative spaces.
- **Corollary 3.15 (`\label{Smith2003Theorem3.2}`)**:
  `projNC_closedImmersion_of_graded_star`, recovering Smith's closed-immersion theorem for
  `Proj_nc (A / J) ⟶ Proj_nc A` over schematic `ℕ`-graded rings.
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open CategoryTheory DirectSum

attribute [local instance] SGRModule.addCommGroup SGRModule.module SGRModule.decomp

universe u v w

/-! ### 1. Induced functors `(i^*, i_*, i^!)` and Lemma 3.12 (`\label{Prop adjoint_and_fully}`) -/

section ExceptionalPullbackAndLemma312

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

/-- The closed-category pushforward functor `i_* : 𝒞-(R/J) ⥤ 𝒞-R` (`main.tex`, line 375). -/
noncomputable def closedPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) ⥤
      ClosedLSGModCat.{u, max u v} R_piece :=
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  closedLSGInclusion (quotientRingPiece R_piece J) ⋙
    pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal ⋙
      quotientModuleFunctor R_piece hR hSchem

/-- The closed-category exceptional pullback functor `i^! : 𝒞-R ⥤ 𝒞-(R/J)`
(`main.tex`, line 375). -/
noncomputable def closedExceptionalPullback {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    ClosedLSGModCat.{u, max u v} R_piece ⥤
      @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) :=
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  ObjectProperty.lift (isClosedLSGProperty.{u, max u v} (quotientRingPiece R_piece J))
    (closedLSGInclusion.{u, max u v} R_piece ⋙
      exceptionalPullbackLSG.{u, max u v} R_piece hCompat)
    fun E ↦ isClosedLSG_exceptionalPullback R_piece hCompat E

/-- The closed-category pullback functor `i^* : 𝒞-R ⥤ 𝒞-(R/J)` (`main.tex`, line 375). -/
noncomputable def closedPullback (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    ClosedLSGModCat.{u, max u v} R_piece ⥤
      @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) :=
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  closedLSGInclusion.{u, max u v} R_piece ⋙
    pullbackLSG.{u, max u v} R_piece hCompat ⋙
      quotientModuleFunctor (quotientRingPiece R_piece J)
        (isSemiGradedRing_quotientRingPiece hR J)
        (hCompat.isSchematicRing_quotient hSchem)

/-- Lemma 3.12 (1) (`\label{Prop adjoint_and_fully}`): `(i_*, i^!)` is an adjoint pair. -/
noncomputable def adjClosedPushforwardExceptional (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    closedPushforward R_piece hR hSchem hCompat ⊣
      closedExceptionalPullback R_piece hCompat := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let adjQ := adjQuotientInclusion R_piece hR hSchem
  let adjF := adjPushforwardExceptionalLSG.{u, max u v} R_piece hCompat
  let incQ := closedLSGInclusion.{u, max u v} (quotientRingPiece R_piece J)
  let fStar := pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal
  let fShriek := exceptionalPullbackLSG.{u, max u v} R_piece hCompat
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        (adjQ.homEquiv ((incQ ⋙ fStar).obj M) N).trans
          ((adjF.homEquiv M.obj N.obj).trans
            { toFun := fun g ↦ ObjectProperty.homMk g
              invFun := fun g ↦ g.hom
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl })
      homEquiv_naturality_left_symm := fun {M' M N} f g ↦ by
        change (adjQ.homEquiv ((incQ ⋙ fStar).obj M') N).symm
            ((adjF.homEquiv M'.obj N.obj).symm (f.hom ≫ g.hom)) =
          (closedPushforward R_piece hR hSchem hCompat).map f ≫
            (adjQ.homEquiv ((incQ ⋙ fStar).obj M) N).symm
              ((adjF.homEquiv M.obj N.obj).symm g.hom)
        have h1 : (adjF.homEquiv M'.obj N.obj).symm (f.hom ≫ g.hom) =
            fStar.map f.hom ≫ (adjF.homEquiv M.obj N.obj).symm g.hom :=
          adjF.homEquiv_naturality_left_symm f.hom g.hom
        rw [h1]
        exact adjQ.homEquiv_naturality_left_symm (fStar.map f.hom)
          ((adjF.homEquiv M.obj N.obj).symm g.hom)
      homEquiv_naturality_right := fun {M N N'} f g ↦ by
        have hnat : ((adjQ.homEquiv ((incQ ⋙ fStar).obj M) N').trans
            (adjF.homEquiv M.obj N'.obj)) (f ≫ g) =
          ((adjQ.homEquiv ((incQ ⋙ fStar).obj M) N).trans
            (adjF.homEquiv M.obj N.obj)) f ≫
            ((closedExceptionalPullback R_piece hCompat).map g).hom :=
          (congrArg (adjF.homEquiv M.obj N'.obj)
            (adjQ.homEquiv_naturality_right f g)).trans
            (adjF.homEquiv_naturality_right
              (adjQ.homEquiv ((incQ ⋙ fStar).obj M) N f) g.hom)
        exact congrArg
          (fun u : M.obj ⟶ ((closedExceptionalPullback R_piece hCompat).obj N').obj ↦
            (ObjectProperty.homMk u : M ⟶ (closedExceptionalPullback R_piece hCompat).obj N'))
          hnat }

/-- Lemma 3.12 (2) (`\label{Prop adjoint_and_fully}`): `i_* : 𝒞-(R/J) ⥤ 𝒞-R` is fully
faithful. -/
noncomputable def fullyFaithfulClosedPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    (closedPushforward R_piece hR hSchem hCompat).FullyFaithful := by
  let _ := hSchem.isNoetherianRing
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let fStar := pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal
  let iStar := closedPushforward R_piece hR hSchem hCompat
  let preimageHom : ∀ {M N : ClosedLSGModCat (quotientRingPiece R_piece J)}
      (h : iStar.obj M ⟶ iStar.obj N), M ⟶ N := by
    intro M N h
    let ηN := quotientModuleUnitHom R_piece hR hSchem (fStar.obj N.obj)
    let k : fStar.obj M.obj ⟶ (quotientModuleObj R_piece hR hSchem (fStar.obj N.obj)).obj :=
      quotientModuleUnitHom R_piece hR hSchem (fStar.obj M.obj) ≫ h.hom
    have hη_inj := quotientModuleUnitHom_injective_of_torsionFree R_piece hR hSchem
      (fStar.obj N.obj) (isTorsionFreeModule_of_quotientRing_torsionFree
        (M := N.obj.obj.carrier) R_piece hCompat.isSemiGradedIdeal N.property.1)
    let eη := LinearEquiv.ofInjective ηN.hom.hom hη_inj
    have hJ0 : ∀ j ∈ J, J.ringCon.mk' j = 0 := fun j hj ↦
      (J.ringCon.eq.mpr ((J.rel_iff j 0).mpr (by simpa using hj))).trans (map_zero J.ringCon.mk')
    have hrange : ∀ m : M.obj.obj.carrier, k.hom.hom m ∈ LinearMap.range ηN.hom.hom := by
      intro m
      let Km : Submodule R
          (quotientModuleObj R_piece hR hSchem (fStar.obj N.obj)).obj.obj.carrier :=
        { carrier := {ξ | ∀ j ∈ J, j • ξ = 0}
          zero_mem' := fun _ _ ↦ smul_zero _
          add_mem' := fun h1 h2 j hj ↦ by rw [smul_add, h1 j hj, h2 j hj, add_zero]
          smul_mem' := fun r {ξ} h1 j hj ↦ by
            rw [smul_smul]; exact h1 (j * r) (J.mul_mem_right j r hj) }
      have hkm_mem : k.hom.hom m ∈ Km := fun j hj ↦ by
        have hjm : J.ringCon.mk' j • (m : M.obj.obj.carrier) = 0 := by
          rw [hJ0 j hj, zero_smul]
        exact (k.hom.hom.map_smul j (m : (fStar.obj M.obj).obj.carrier)).symm.trans
          ((congrArg k.hom.hom hjm).trans k.hom.hom.map_zero)
      have hRng_le : LinearMap.range ηN.hom.hom ≤ Km := by
        rintro _ ⟨y, rfl⟩ j hj
        let y' : N.obj.obj.carrier := y
        have hjy : J.ringCon.mk' j • y' = 0 := by
          rw [hJ0 j hj, zero_smul]
        exact (ηN.hom.hom.map_smul j y).symm.trans
          ((congrArg ηN.hom.hom hjy).trans ηN.hom.hom.map_zero)
      let _ : Module J.ringCon.Quotient Km :=
        quotientModuleOfAnnihilated J Km fun _ hj ξ ↦ Subtype.ext (ξ.2 _ hj)
      let RngSub : Submodule J.ringCon.Quotient Km :=
        { carrier := {ξ : Km | (ξ :
            (quotientModuleObj R_piece hR hSchem (fStar.obj N.obj)).obj.obj.carrier) ∈
            LinearMap.range ηN.hom.hom}
          zero_mem' := zero_mem (LinearMap.range ηN.hom.hom)
          add_mem' := fun h1 h2 ↦ (LinearMap.range ηN.hom.hom).add_mem h1 h2
          smul_mem' := fun q {ξ} h1 ↦ by
            obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
            exact (LinearMap.range ηN.hom.hom).smul_mem r h1 }
      let eRng : RngSub ≃ₗ[J.ringCon.Quotient] N.obj.obj.carrier :=
        { toFun := fun ξ ↦ eη.symm ⟨ξ.1.1, ξ.2⟩
          invFun := fun y ↦ ⟨⟨ηN.hom.hom y, hRng_le ⟨y, rfl⟩⟩, ⟨y, rfl⟩⟩
          left_inv := fun ξ ↦ by
            apply Subtype.ext; apply Subtype.ext
            exact congrArg (Subtype.val : LinearMap.range ηN.hom.hom → _)
              (eη.apply_symm_apply ⟨ξ.1.1, ξ.2⟩)
          right_inv := fun y ↦ eη.symm_apply_apply y
          map_add' := fun ξ₁ ξ₂ ↦ eη.symm.map_add ⟨ξ₁.1.1, ξ₁.2⟩ ⟨ξ₂.1.1, ξ₂.2⟩
          map_smul' := fun q ξ ↦ by
            obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
            exact eη.symm.map_smul r ⟨ξ.1.1, ξ.2⟩ }
      have hQuotTors : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
          (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) (Km ⧸ RngSub) _ _ := by
        let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
          quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
        rw [isTorsionModule_iff]; intro q
        obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective RngSub q
        have hq := isTorsionModule_quotient_range_goldmanQuotientMk R_piece
          (fStar.obj N.obj).obj.carrier
        rw [isTorsionModule_iff] at hq
        rcases hq (Submodule.Quotient.mk ξ.1) with ⟨n, t, hξ⟩
        refine ⟨n, t, fun a_bar ha_bar ↦ ?_⟩
        have ha_mem : a_bar ∈ (((tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n :
            TwoSidedIdeal J.ringCon.Quotient) : Set J.ringCon.Quotient) := ha_bar
        rw [← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal t n] at ha_mem
        rcases ha_mem with ⟨a, ha, rfl⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        have h0 : Submodule.Quotient.mk
            (p := LinearMap.range (goldmanQuotientMk R_piece (fStar.obj N.obj).obj.carrier))
            (a • ξ.1) = 0 := hξ a ha
        have h0' := (Submodule.Quotient.mk_eq_zero
          (LinearMap.range (goldmanQuotientMk R_piece (fStar.obj N.obj).obj.carrier))).mp h0
        obtain ⟨q, hq_eq⟩ := LinearMap.mem_range.mp h0'
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨y, hq_eq⟩
      have hNClosedMod := (isClosedLSGProperty_iff_isTClosedMod (quotientRingPiece R_piece J)
        (isSemiGradedRing_quotientRingPiece hR J)
        (hCompat.isSchematicRing_quotient hSchem) N.obj).mp N.property
      let _ := (hCompat.isSchematicRing_quotient hSchem).isNoetherianRing
      rw [isTClosedMod_iff_torsionFree_and_isTInjectiveMod] at hNClosedMod
      obtain ⟨ρ, hρ⟩ := hNClosedMod.2 Km RngSub hQuotTors eRng.toLinearMap
      let liftN : (fStar.obj N.obj).obj.carrier →ₗ[R]
          (quotientModuleObj R_piece hR hSchem (fStar.obj N.obj)).obj.obj.carrier :=
        ηN.hom.hom
      let diff : Km →ₗ[J.ringCon.Quotient] Km :=
        { toFun := fun ξ ↦ ⟨liftN (ρ ξ), hRng_le ⟨ρ ξ, rfl⟩⟩ - ξ
          map_add' := fun x₁ x₂ ↦ by
            apply Subtype.ext
            let y₁ : (fStar.obj N.obj).obj.carrier := ρ x₁
            let y₂ : (fStar.obj N.obj).obj.carrier := ρ x₂
            have hρ_add : (ρ (x₁ + x₂) : (fStar.obj N.obj).obj.carrier) = y₁ + y₂ :=
              ρ.map_add x₁ x₂
            calc liftN (ρ (x₁ + x₂)) - (x₁.1 + x₂.1)
                = (liftN y₁ + liftN y₂) - (x₁.1 + x₂.1) := by
                  rw [hρ_add, liftN.map_add]
              _ = (liftN y₁ - x₁.1) + (liftN y₂ - x₂.1) :=
                  add_sub_add_comm _ _ _ _
          map_smul' := fun q x ↦ by
            obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
            apply Subtype.ext
            let y : (fStar.obj N.obj).obj.carrier := ρ x
            have hρ_smul : (ρ (J.ringCon.mk' r • x) : (fStar.obj N.obj).obj.carrier) = r • y :=
              ρ.map_smul (J.ringCon.mk' r) x
            calc liftN (ρ (J.ringCon.mk' r • x)) - r • x.1
                = r • liftN y - r • x.1 := by
                  rw [hρ_smul, liftN.map_smul]
              _ = r • (liftN y - x.1) := (smul_sub _ _ _).symm }
      have hdiff_ker : ∀ ξ : RngSub, diff ξ = 0 := fun ξ ↦ by
        apply Subtype.ext
        have h1 : liftN (ρ ξ) = ξ.1.1 := by
          rw [hρ ξ]
          exact congrArg Subtype.val (eη.apply_symm_apply ⟨ξ.1.1, ξ.2⟩)
        exact sub_eq_zero.mpr h1
      have hKmTF : @IsTorsionFreeModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
          (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) Km _ _ := by
        let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
          quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
        rw [isTorsionFreeModule_iff]; intro ξ ⟨n, t, hξ⟩; apply Subtype.ext
        have hQTF := isTorsionFreeModule_goldmanQuotient R_piece (fStar.obj N.obj).obj.carrier
        rw [isTorsionFreeModule_iff] at hQTF
        refine hQTF ξ.1 ⟨n, t, fun a ha ↦ ?_⟩
        have ha' : J.ringCon.mk' a ∈ (tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n := by
          rw [← SetLike.mem_coe,
            ← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal t n]
          exact ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (hξ (J.ringCon.mk' a) ha')
      have hdiffQ0 := linearMap_eq_zero_of_torsion_of_torsionFree
        (quotientRingPiece R_piece J) hQuotTors hKmTF
        (Submodule.liftQ RngSub diff fun ξ hξ ↦ LinearMap.mem_ker.mpr (hdiff_ker ⟨ξ, hξ⟩))
      have hkm_eq := congrArg Subtype.val
        (LinearMap.congr_fun hdiffQ0 (Submodule.Quotient.mk ⟨k.hom.hom m, hkm_mem⟩))
      simp only [Submodule.liftQ_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, diff,
        LinearMap.coe_mk, AddHom.coe_mk, AddSubgroupClass.coe_sub] at hkm_eq
      exact ⟨ρ ⟨k.hom.hom m, hkm_mem⟩, sub_eq_zero.mp hkm_eq⟩
    let gLin : M.obj.obj.carrier →ₗ[J.ringCon.Quotient] N.obj.obj.carrier :=
      { toFun := fun m ↦ eη.symm ⟨k.hom.hom m, hrange m⟩
        map_add' := fun m₁ m₂ ↦ by
          have h1 : (⟨k.hom.hom (m₁ + m₂), hrange (m₁ + m₂)⟩ : LinearMap.range ηN.hom.hom) =
              ⟨k.hom.hom m₁, hrange m₁⟩ + ⟨k.hom.hom m₂, hrange m₂⟩ :=
            Subtype.ext (k.hom.hom.map_add m₁ m₂)
          exact (congrArg eη.symm h1).trans (eη.symm.map_add _ _)
        map_smul' := fun q m ↦ by
          obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
          have h1 : (⟨k.hom.hom (J.ringCon.mk' r • m), hrange (J.ringCon.mk' r • m)⟩ :
              LinearMap.range ηN.hom.hom) = r • ⟨k.hom.hom m, hrange m⟩ :=
            Subtype.ext (k.hom.hom.map_smul r m)
          rw [h1, eη.symm.map_smul]; rfl }
    have hg_hom : IsHomogeneousLinearMap M.obj.obj.piece N.obj.obj.piece gLin := by
      intro p m hm
      let QN := (quotientModuleLSGObj R_piece hR hSchem (fStar.obj N.obj)).obj
      have hdec_of_mem : ∀ {ξ : QN.carrier} {q : ℤ}, ξ ∈ QN.piece q →
          (@DirectSum.decompose ℤ QN.carrier _ _ _ _ _ QN.piece QN.decomp ξ q : QN.carrier) = ξ :=
        fun {ξ q} hξ ↦
          @DirectSum.decompose_of_mem_same ℤ QN.carrier _ _ _ _ _ QN.piece QN.decomp _ q hξ
      have h1 : ηN.hom.hom
          (DirectSum.decompose (fStar.obj N.obj).obj.piece
            (gLin m : (fStar.obj N.obj).obj.carrier) p :
            (fStar.obj N.obj).obj.carrier) =
          (@DirectSum.decompose ℤ QN.carrier _ _ _ _ _ QN.piece QN.decomp
            (ηN.hom.hom (gLin m : (fStar.obj N.obj).obj.carrier)) p : QN.carrier) :=
        ηN.hom.isHomogeneous.apply_decompose (gLin m : (fStar.obj N.obj).obj.carrier) p
      have h2 : ηN.hom.hom (gLin m : (fStar.obj N.obj).obj.carrier) = k.hom.hom m :=
        congrArg Subtype.val (eη.apply_symm_apply ⟨k.hom.hom m, hrange m⟩)
      have h3 : (@DirectSum.decompose ℤ QN.carrier _ _ _ _ _ QN.piece QN.decomp (k.hom.hom m) p :
          QN.carrier) = k.hom.hom m :=
        hdec_of_mem (k.hom.isHomogeneous p m hm)
      have hdec := h1.trans ((congrArg (fun ξ ↦ (@DirectSum.decompose ℤ QN.carrier _ _ _ _ _
        QN.piece QN.decomp ξ p : QN.carrier)) h2).trans h3)
      exact hη_inj (hdec.trans h2.symm) ▸ (DirectSum.decompose N.obj.obj.piece (gLin m) p).2
    exact ObjectProperty.homMk ⟨gLin, hg_hom⟩
  have hmap_image : ∀ {M N : ClosedLSGModCat (quotientRingPiece R_piece J)}
      (h : iStar.obj M ⟶ iStar.obj N), iStar.map (preimageHom h) = h := by
    intro M N h
    ext (x : GoldmanQuotient R_piece (fStar.obj M.obj).obj.carrier)
    let ηM := quotientModuleUnitHom.{u, v} R_piece hR hSchem (fStar.obj M.obj)
    let ηN := quotientModuleUnitHom.{u, v} R_piece hR hSchem (fStar.obj N.obj)
    have hcomp : ηM ≫ (iStar.map (preimageHom h)).hom = ηM ≫ h.hom := by
      have hnat := quotientModuleUnitHom_naturality.{u, v} R_piece hR hSchem
        (fStar.map (preimageHom h).hom)
      refine hnat.trans ?_
      ext (m : (fStar.obj M.obj).obj.carrier)
      have hηN_inj := quotientModuleUnitHom_injective_of_torsionFree R_piece hR hSchem
        (fStar.obj N.obj) (isTorsionFreeModule_of_quotientRing_torsionFree
          (M := N.obj.obj.carrier) R_piece hCompat.isSemiGradedIdeal N.property.1)
      exact (congrArg Subtype.val
        ((LinearEquiv.ofInjective ηN.hom.hom hηN_inj).apply_symm_apply _))
    exact LinearMap.congr_fun (@goldmanQuotient_unique R _ R_piece _ _
      (fStar.obj N.obj).obj.carrier (fStar.obj N.obj).obj.addCommGroup
      (fStar.obj N.obj).obj.module
      (GoldmanQuotient R_piece (fStar.obj M.obj).obj.carrier)
      (instAddCommGroupGoldmanQuotient R_piece)
      (instModuleGoldmanQuotient R_piece)
      (LinearMap.range (goldmanQuotientMk R_piece (fStar.obj M.obj).obj.carrier))
      (isTorsionModule_quotient_range_goldmanQuotientMk R_piece (fStar.obj M.obj).obj.carrier)
      (g₁ := (iStar.map (preimageHom h)).hom.hom.hom) (g₂ := h.hom.hom.hom) (fun y ↦ by
        obtain ⟨q, hq⟩ := y.2
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hm := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hcomp) m
        exact (congrArg (iStar.map (preimageHom h)).hom.hom.hom hq.symm).trans
          (hm.trans (congrArg h.hom.hom.hom hq)))) x
  refine
    { preimage := preimageHom
      map_preimage := fun h ↦ hmap_image h
      preimage_map := fun {M N} f ↦ ?_ }
  have := quotientModuleUnitHom_mono_of_torsionFree R_piece hR hSchem (fStar.obj N.obj)
    (isTorsionFreeModule_of_quotientRing_torsionFree (M := N.obj.obj.carrier) R_piece
      hCompat.isSemiGradedIdeal N.property.1)
  have hnat_g := quotientModuleUnitHom_naturality.{u, v} R_piece hR hSchem
    (fStar.map (preimageHom (iStar.map f)).hom)
  have hnat_f := quotientModuleUnitHom_naturality.{u, v} R_piece hR hSchem (fStar.map f.hom)
  have hcomp : fStar.map (preimageHom (iStar.map f)).hom ≫
      quotientModuleUnitHom R_piece hR hSchem (fStar.obj N.obj) =
      fStar.map f.hom ≫ quotientModuleUnitHom R_piece hR hSchem (fStar.obj N.obj) := by
    rw [← hnat_g, ← hnat_f]
    congr 1
    exact congrArg (fun u ↦ u.hom) (hmap_image (iStar.map f))
  have hmap_eq := (cancel_mono _).mp hcomp
  ext (m : (fStar.obj M.obj).obj.carrier)
  exact LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hmap_eq) m

instance instFullClosedPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    (closedPushforward R_piece hR hSchem hCompat).Full :=
  (fullyFaithfulClosedPushforward R_piece hR hSchem hCompat).full

instance instFaithfulClosedPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    (closedPushforward R_piece hR hSchem hCompat).Faithful :=
  (fullyFaithfulClosedPushforward R_piece hR hSchem hCompat).faithful

end ExceptionalPullbackAndLemma312

/-! ### 4. Condition `(*)` and Lemma 3.13 (`\label{lemma}`, `main.tex` lines 392–407) -/

section StarConditionAndLemma313

open scoped Pointwise

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

/-- Condition `(*)` (`main.tex`, Section 3, line 392): for all `n, t : ℕ` and every
`x ∈ J ∩ R_{≥ t}^n`, there exist `n_x, t_x : ℕ` such that `R_{≥ t_x}^{n_x} x ⊆ J R_{≥ t}^n`. -/
def SatisfiesStarCondition (J : TwoSidedIdeal R) : Prop :=
  ∀ n t : ℕ, ∀ x ∈ (J : Set R) ∩
    (((tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R),
    ∃ n_x t_x : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t_x) ^ n_x,
      a * x ∈ ((J * (tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R)

theorem satisfiesStarCondition_def (J : TwoSidedIdeal R) :
    SatisfiesStarCondition R_piece J =
      (∀ n t : ℕ, ∀ x ∈ (J : Set R) ∩
        (((tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R),
        ∃ n_x t_x : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t_x) ^ n_x,
          a * x ∈ ((J * (tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R)) := rfl

@[simp, grind =]
theorem satisfiesStarCondition_iff (J : TwoSidedIdeal R) :
    SatisfiesStarCondition R_piece J ↔
      ∀ n t : ℕ, ∀ x ∈ (J : Set R) ∩
        (((tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R),
        ∃ n_x t_x : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t_x) ^ n_x,
          a * x ∈ ((J * (tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R) := Iff.rfl

/-- Goldman's injectivity criterion (`[Goldman, Prop. 3.2]`): a `T`-torsion-free `R`-module `E` is
`T`-injective if every `R`-linear map `R_{≥ t}^n →ₗ[R] E` extends to `R →ₗ[R] E`. -/
theorem isTInjectiveMod_of_forall_tailPowerIdeal {E : Type v} [AddCommGroup E] [Module R E]
    (hTF : IsTorsionFreeModule R_piece E)
    (hExt : ∀ (n t : ℕ) (ψ₀ : TailPowerIdeal R_piece (n, t) →ₗ[R] E),
      ∃ ψ : R →ₗ[R] E, ∀ a : TailPowerIdeal R_piece (n, t), ψ a = ψ₀ a) :
    IsTInjectiveMod.{w} R_piece E := by
  classical
  intro N _ _ N' hTors f
  let P := Σ K : Submodule R N,
    {h : K →ₗ[R] E // ∃ hle : N' ≤ K, ∀ x : N', h ⟨x.1, hle x.2⟩ = f x}
  let leP : P → P → Prop := fun p₁ p₂ ↦
    ∃ hle : p₁.1 ≤ p₂.1, ∀ x : p₁.1, p₂.2.1 ⟨x.1, hle x.2⟩ = p₁.2.1 x
  have leP_trans : ∀ {p₁ p₂ p₃}, leP p₁ p₂ → leP p₂ p₃ → leP p₁ p₃ :=
    fun ⟨h12, e12⟩ ⟨h23, e23⟩ ↦ ⟨le_trans h12 h23, fun x ↦ (e23 ⟨x.1, h12 x.2⟩).trans (e12 x)⟩
  have hchain : ∀ c : Set P, IsChain leP c → ∃ ub : P, ∀ p ∈ c, leP p ub := by
    intro c hc; by_cases hne : c.Nonempty
    · have hpair : ∀ {a b : N}, a ∈ ⋃ p ∈ c, (p.1 : Set N) → b ∈ ⋃ p ∈ c, (p.1 : Set N) →
          ∃ p ∈ c, a ∈ p.1 ∧ b ∈ p.1 := by
        intro a b ha hb
        rcases Set.mem_iUnion₂.mp ha with ⟨pa, hpa, hxa⟩
        rcases Set.mem_iUnion₂.mp hb with ⟨pb, hpb, hxb⟩
        rcases eq_or_ne pa pb with rfl | hne_ab
        · exact ⟨pa, hpa, hxa, hxb⟩
        · rcases hc hpa hpb hne_ab with ⟨hle, _⟩ | ⟨hle, _⟩
          · exact ⟨pb, hpb, hle hxa, hxb⟩
          · exact ⟨pa, hpa, hxa, hle hxb⟩
      let K_ub : Submodule R N :=
        { carrier := ⋃ p ∈ c, (p.1 : Set N)
          zero_mem' := by obtain ⟨p₀, hp₀⟩ := hne; exact Set.mem_biUnion hp₀ p₀.1.zero_mem
          add_mem' := fun ha hb ↦ by
            obtain ⟨p, hp, hxa, hxb⟩ := hpair ha hb
            exact Set.mem_biUnion hp (p.1.add_mem hxa hxb)
          smul_mem' := fun r {a} ha ↦ by
            rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hxa⟩
            exact Set.mem_biUnion hp (p.1.smul_mem r hxa) }
      have hK_le : ∀ p ∈ c, p.1 ≤ K_ub := fun p hp _ hx ↦ Set.mem_biUnion hp hx
      have hN'K : N' ≤ K_ub := by obtain ⟨p₀, hp₀⟩ := hne; exact le_trans p₀.2.2.1 (hK_le p₀ hp₀)
      have hex_val : ∀ x : K_ub, ∃ q : E, ∀ p ∈ c, ∀ hx : (x : N) ∈ p.1,
          p.2.1 ⟨(x : N), hx⟩ = q := fun x ↦ by
        obtain ⟨p₀, hp₀, hxp₀⟩ := Set.mem_iUnion₂.mp x.2
        refine ⟨p₀.2.1 ⟨(x : N), hxp₀⟩, fun p hp hxp ↦ ?_⟩
        rcases eq_or_ne p p₀ with rfl | hne_p
        · rfl
        · rcases hc hp hp₀ hne_p with ⟨_, heq⟩ | ⟨_, heq⟩
          · exact (heq ⟨(x : N), hxp⟩).symm
          · exact heq ⟨(x : N), hxp₀⟩
      choose val hval using hex_val
      let h_ub : K_ub →ₗ[R] E :=
        { toFun := val
          map_add' := fun x y ↦ by
            obtain ⟨p, hp, hxx, hyy⟩ := hpair x.2 y.2
            rw [← hval (x + y) p hp (p.1.add_mem hxx hyy),
              ← hval x p hp hxx, ← hval y p hp hyy, ← map_add]; rfl
          map_smul' := fun r x ↦ by
            rcases Set.mem_iUnion₂.mp x.2 with ⟨p, hp, hxx⟩
            rw [← hval (r • x) p hp (p.1.smul_mem r hxx), ← hval x p hp hxx, ← map_smul]; rfl }
      refine ⟨⟨K_ub, h_ub, hN'K, fun x ↦ ?_⟩,
        fun p hp ↦ ⟨hK_le p hp, fun x ↦ (hval ⟨x.1, hK_le p hp x.2⟩ p hp x.2).symm⟩⟩
      obtain ⟨p₀, hp₀⟩ := hne; change val ⟨x.1, hN'K x.2⟩ = f x
      rw [← hval ⟨x.1, hN'K x.2⟩ p₀ hp₀ (p₀.2.2.1 x.2)]; exact p₀.2.2.2 x
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨⟨N', f, le_rfl, fun _ ↦ rfl⟩, fun _ hp ↦ absurd hp (Set.notMem_empty _)⟩
  obtain ⟨m_max, hm_max⟩ := exists_maximal_of_chains_bounded hchain leP_trans
  by_cases htop : m_max.1 = ⊤
  · exact ⟨m_max.2.1.comp
      ({ toFun := fun x ↦ ⟨x, htop ▸ trivial⟩
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : N →ₗ[R] m_max.1),
      fun x ↦ m_max.2.2.2 x⟩
  · exfalso
    obtain ⟨y, hy_not⟩ : ∃ y : N, y ∉ m_max.1 := by
      by_contra! hall; exact htop (Submodule.eq_top_iff'.mpr hall)
    rw [isTorsionModule_iff] at hTors
    rcases hTors (Submodule.Quotient.mk y) with ⟨n₁, t₁, hy_tors⟩
    have hay_mem : ∀ a ∈ TailPowerIdeal R_piece (n₁, t₁), a • y ∈ m_max.1 := fun a ha ↦ by
      have h0 : Submodule.Quotient.mk (p := N') (a • y) = 0 :=
        (Submodule.Quotient.mk_smul N' a y).trans (hy_tors a ha)
      rw [Submodule.Quotient.mk_eq_zero] at h0; exact m_max.2.2.1 h0
    let ψ₀ : TailPowerIdeal R_piece (n₁, t₁) →ₗ[R] E :=
      { toFun := fun a ↦ m_max.2.1 ⟨(a : R) • y, hay_mem a a.2⟩
        map_add' := fun a b ↦ by rw [← map_add]; congr 1; exact Subtype.ext (add_smul _ _ y)
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (mul_smul r _ y) }
    obtain ⟨ψ, hψ⟩ := hExt n₁ t₁ ψ₀
    let ξ_y : E := ψ 1
    have hcompat_diff : ∀ (k₁ k₂ : m_max.1) (r₁ r₂ : R), (r₁ - r₂) • y = (k₂ : N) - (k₁ : N) →
        m_max.2.1 k₁ + r₁ • ξ_y = m_max.2.1 k₂ + r₂ • ξ_y := by
      intro k₁ k₂ r₁ r₂ heq
      have hmem : (r₁ - r₂) • y ∈ m_max.1 := by rw [heq]; exact sub_mem k₂.2 k₁.2
      have hc : (r₁ - r₂) • ξ_y = m_max.2.1 ⟨(r₁ - r₂) • y, hmem⟩ := by
        rw [← sub_eq_zero]; rw [isTorsionFreeModule_iff] at hTF
        refine hTF _ ⟨n₁, t₁, fun z hz ↦ ?_⟩
        have hzr := TwoSidedIdeal.mul_mem_right _ z (r₁ - r₂) hz
        rw [smul_sub, ← mul_smul]
        have h1 : (z * (r₁ - r₂)) • ξ_y = ψ (z * (r₁ - r₂)) := by
          change (z * (r₁ - r₂)) • ψ 1 = ψ (z * (r₁ - r₂))
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [h1, hψ ⟨z * (r₁ - r₂), hzr⟩]
        have hsub_eq : (⟨(z * (r₁ - r₂)) • y, hay_mem _ hzr⟩ : m_max.1) =
            z • ⟨(r₁ - r₂) • y, hmem⟩ := Subtype.ext (mul_smul z _ y)
        change m_max.2.1 ⟨(z * (r₁ - r₂)) • y, hay_mem _ hzr⟩ -
          z • m_max.2.1 ⟨(r₁ - r₂) • y, hmem⟩ = 0
        rw [hsub_eq, m_max.2.1.map_smul, sub_self]
      rw [show (⟨(r₁ - r₂) • y, hmem⟩ : m_max.1) = k₂ - k₁ from Subtype.ext heq,
        map_sub, sub_smul] at hc
      calc m_max.2.1 k₁ + r₁ • ξ_y = m_max.2.1 k₁ + ((r₁ • ξ_y - r₂ • ξ_y) + r₂ • ξ_y) := by abel
        _ = m_max.2.1 k₁ + ((m_max.2.1 k₂ - m_max.2.1 k₁) + r₂ • ξ_y) := by rw [hc]
        _ = m_max.2.1 k₂ + r₂ • ξ_y := by abel
    let K' : Submodule R N := m_max.1 ⊔ Submodule.span R {y}
    have hex_kr : ∀ x : K', ∃ (k : m_max.1) (r : R), (x : N) = (k : N) + r • y := by
      rintro ⟨x, hx⟩; rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩; exact ⟨⟨u, hu⟩, r, rfl⟩
    choose k_of r_of hkr_eq using hex_kr
    let h' : K' →ₗ[R] E :=
      { toFun := fun x ↦ m_max.2.1 (k_of x) + r_of x • ξ_y
        map_add' := fun x₁ x₂ ↦ (hcompat_diff (k_of (x₁ + x₂)) (k_of x₁ + k_of x₂)
          (r_of (x₁ + x₂)) (r_of x₁ + r_of x₂) (by
            have hsum := (hkr_eq (x₁ + x₂)).symm.trans (congrArg₂ (· + ·) (hkr_eq x₁) (hkr_eq x₂))
            simp only [Submodule.coe_add, add_smul, sub_smul] at hsum ⊢
            refine sub_eq_sub_iff_add_eq_add.mpr ?_
            calc r_of (x₁ + x₂) • y + (k_of (x₁ + x₂) : N)
                = (k_of x₁ : N) + r_of x₁ • y + ((k_of x₂ : N) + r_of x₂ • y) :=
                  (add_comm _ _).trans hsum
              _ = (k_of x₁ : N) + (k_of x₂ : N) + (r_of x₁ • y + r_of x₂ • y) := by abel)).trans
          (by simp [add_smul]; abel_nf)
        map_smul' := fun c x ↦ (hcompat_diff (k_of (c • x)) (c • k_of x) (r_of (c • x))
          (c * r_of x) (by
            have hsc := (hkr_eq (c • x)).symm.trans (congrArg (c • ·) (hkr_eq x))
            simp only [SetLike.val_smul, smul_add, ← mul_smul, sub_smul] at hsc ⊢
            exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans hsc))).trans
          (by simp [mul_smul]) }
    have h'_ext_m : ∀ k : m_max.1, h' ⟨k.1, Submodule.mem_sup_left k.2⟩ = m_max.2.1 k := fun k ↦ by
      let x : K' := ⟨k.1, Submodule.mem_sup_left k.2⟩
      refine (hcompat_diff (k_of x) k (r_of x) 0 ?_).trans (by simp)
      rw [sub_zero, hkr_eq x, add_sub_cancel_left]
    exact hy_not ((hm_max ⟨K', h', le_trans m_max.2.2.1 le_sup_left, fun x ↦
      (h'_ext_m ⟨x.1, m_max.2.2.1 x.2⟩).trans (m_max.2.2.2 x)⟩
      ⟨le_sup_left, h'_ext_m⟩).1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))

/-- Lemma 3.13 (`\label{lemma}`, `main.tex`, lines 394–407): if `J` is a compatible semi-graded
two-sided ideal satisfying condition `(*)` and `E` is an object in `𝒞-(R/J)`, then `f_*(E)` is an
object in `𝒞-R`. -/
theorem isClosedLSG_pushforward_of_star (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J)
    (E : @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal)) :
    isClosedLSGProperty.{u, max u v} R_piece
      ((pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal).obj E.obj) := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let fStar := pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal
  have hEClosedMod := (isClosedLSGProperty_iff_isTClosedMod (quotientRingPiece R_piece J)
    (isSemiGradedRing_quotientRingPiece hR J)
    (hCompat.isSchematicRing_quotient hSchem) E.obj).mp E.property
  let _ := (hCompat.isSchematicRing_quotient hSchem).isNoetherianRing
  let _ : Module R E.obj.obj.carrier := Module.compHom E.obj.obj.carrier J.ringCon.mk'
  rw [isTClosedMod_iff_torsionFree_and_isTInjectiveMod] at hEClosedMod
  rw [isClosedLSGProperty_iff_isTClosedMod R_piece hR hSchem (fStar.obj E.obj),
    isTClosedMod_iff_torsionFree_and_isTInjectiveMod]
  have hTF_R : IsTorsionFreeModule R_piece E.obj.obj.carrier :=
    isTorsionFreeModule_of_quotientRing_torsionFree R_piece hCompat.isSemiGradedIdeal E.property.1
  refine ⟨hTF_R, isTInjectiveMod_of_forall_tailPowerIdeal R_piece hTF_R fun n t g ↦ ?_⟩
  let I : Ideal R := TailPowerIdeal R_piece (n, t)
  let JI : Submodule R I :=
    Submodule.span R {z : I | ∃ j ∈ J, ∃ b : I, (z : R) = j * (b : R)}
  have hJ0 : ∀ j ∈ J, J.ringCon.mk' j = 0 := fun j hj ↦
    (J.ringCon.eq.mpr ((J.rel_iff j 0).mpr (by simpa using hj))).trans (map_zero J.ringCon.mk')
  have hJI_ker : JI ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨j, hj, b, hzb⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, (Subtype.ext hzb : z = j • b), map_smul]
    let gb : E.obj.obj.carrier := g b
    change J.ringCon.mk' j • gb = 0
    rw [hJ0 j hj, zero_smul]
  have hJ_ann_IJ : ∀ j ∈ J, ∀ q : I ⧸ JI, j • q = 0 := fun j hj q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective JI q
    change Submodule.Quotient.mk (j • z) = (0 : I ⧸ JI)
    rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨j, hj, z, rfl⟩
  let _ : Module J.ringCon.Quotient (I ⧸ JI) :=
    quotientModuleOfAnnihilated J (I ⧸ JI) hJ_ann_IJ
  let gStar : (I ⧸ JI) →ₗ[J.ringCon.Quotient] E.obj.obj.carrier :=
    { toFun := Submodule.liftQ JI g hJI_ker
      map_add' := (Submodule.liftQ JI g hJI_ker).map_add
      map_smul' := fun q y ↦ by
        obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
        exact (Submodule.liftQ JI g hJI_ker).map_smul r y }
  let _ : Module R J.ringCon.Quotient := Module.compHom J.ringCon.Quotient J.ringCon.mk'
  let toQuot : I →ₗ[R] J.ringCon.Quotient :=
    { toFun := fun z ↦ J.ringCon.mk' (z : R)
      map_add' := fun z₁ z₂ ↦ map_add J.ringCon.mk' (z₁ : R) (z₂ : R)
      map_smul' := fun r z ↦ map_mul J.ringCon.mk' r (z : R) }
  have hJI_toQuot : JI ≤ LinearMap.ker toQuot := by
    refine Submodule.span_le.mpr ?_; rintro z ⟨j, hj, b, hzb⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; change J.ringCon.mk' (z : R) = 0
    rw [hzb, map_mul, hJ0 j hj, zero_mul]
  let jMap : (I ⧸ JI) →ₗ[J.ringCon.Quotient] J.ringCon.Quotient :=
    { toFun := Submodule.liftQ JI toQuot hJI_toQuot
      map_add' := (Submodule.liftQ JI toQuot hJI_toQuot).map_add
      map_smul' := fun q y ↦ by
        obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
        exact (Submodule.liftQ JI toQuot hJI_toQuot).map_smul r y }
  let K : Submodule J.ringCon.Quotient (I ⧸ JI) := LinearMap.ker jMap
  have hKerTors : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) K _ _ := by
    let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
      quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
    rw [isTorsionModule_iff]; rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective JI q
    have hzJ : (z : R) ∈ J := by
      have h0 : J.ringCon.mk' (z : R) = 0 := hq
      have h1 := (J.rel_iff (z : R) 0).mp
        (J.ringCon.eq.mp (h0.trans (map_zero J.ringCon.mk').symm))
      simpa using h1
    have hzPow : (z : R) ∈
        (((tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R) :=
      SetLike.mem_coe.mpr z.2
    obtain ⟨nx, tx, hax⟩ := hStar n t (z : R) ⟨hzJ, hzPow⟩
    refine ⟨nx, tx, fun a_bar ha_bar ↦ ?_⟩
    have ha_mem : a_bar ∈ (((tailTwoSidedIdeal (quotientRingPiece R_piece J) tx) ^ nx :
        TwoSidedIdeal J.ringCon.Quotient) : Set J.ringCon.Quotient) := ha_bar
    rw [← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal tx nx] at ha_mem
    rcases ha_mem with ⟨a, ha, rfl⟩; apply Subtype.ext
    change Submodule.Quotient.mk (a • z) = (0 : I ⧸ JI); rw [Submodule.Quotient.mk_eq_zero]
    have hlift : ∀ w ∈ J * (tailTwoSidedIdeal R_piece t) ^ n,
        ∃ hw : w ∈ I, (⟨w, hw⟩ : I) ∈ JI := fun w hw ↦
      TwoSidedIdeal.mul_induction_on (p := fun w ↦ ∃ hw : w ∈ I, (⟨w, hw⟩ : I) ∈ JI) hw
        (fun j hj b hb ↦
          ⟨TwoSidedIdeal.mul_mem_left _ j b hb,
            Submodule.subset_span ⟨j, hj, ⟨b, hb⟩, rfl⟩⟩)
        ⟨I.zero_mem, JI.zero_mem⟩
        (fun _ _ ⟨hx, ihx⟩ ⟨hy, ihy⟩ ↦ ⟨I.add_mem hx hy, JI.add_mem ihx ihy⟩)
        (fun _ ⟨hx, ihx⟩ ↦ ⟨I.neg_mem hx, JI.neg_mem ihx⟩)
    exact (hlift (a * (z : R)) (hax a ha)).2
  have hCokerTors : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal)
      (J.ringCon.Quotient ⧸ LinearMap.range jMap) _ _ := by
    let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
      quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
    rw [isTorsionModule_iff]; intro q
    obtain ⟨r_bar, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective r_bar
    refine ⟨n, t, fun a_bar ha_bar ↦ ?_⟩
    have ha_mem : a_bar ∈ (((tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n :
        TwoSidedIdeal J.ringCon.Quotient) : Set J.ringCon.Quotient) := ha_bar
    rw [← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal t n] at ha_mem
    rcases ha_mem with ⟨a, ha, rfl⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, ← map_mul]
    exact ⟨Submodule.mkQ JI ⟨a * r, TwoSidedIdeal.mul_mem_right _ a r ha⟩, rfl⟩
  have hK_gStar : K ≤ LinearMap.ker gStar := fun y hy ↦ by
    rw [LinearMap.mem_ker]; exact LinearMap.congr_fun
      (linearMap_eq_zero_of_torsion_of_torsionFree (quotientRingPiece R_piece J)
        hKerTors E.property.1 (gStar.comp K.subtype)) ⟨y, hy⟩
  let gBar := Submodule.liftQ K gStar hK_gStar
  let eRange := jMap.quotKerEquivRange
  let QUp := ULift.{max u v} J.ringCon.Quotient
  let toUp : J.ringCon.Quotient →ₗ[J.ringCon.Quotient] QUp :=
    { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eUp : J.ringCon.Quotient ≃ₗ[J.ringCon.Quotient] QUp :=
    { toFun := ULift.up, invFun := ULift.down
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let RngUp : Submodule J.ringCon.Quotient QUp := (LinearMap.range jMap).map toUp
  let eRngUp : LinearMap.range jMap ≃ₗ[J.ringCon.Quotient] RngUp :=
    { toFun := fun x ↦ ⟨toUp x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨ULift.down y.1, by rcases y.2 with ⟨x, hx, hxe⟩; exact hxe ▸ hx⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hCokerUp : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) (QUp ⧸ RngUp) _ _ := by
    let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
      quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
    exact @isTorsionModule_of_linearEquiv J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) _ _ _ _ _ _
      (Submodule.Quotient.equiv (LinearMap.range jMap) RngUp eUp rfl) hCokerTors
  obtain ⟨hUp, hhUp⟩ := hEClosedMod.2 QUp RngUp hCokerUp
    ((gBar.comp eRange.symm.toLinearMap).comp eRngUp.symm.toLinearMap)
  refine ⟨{ toFun := fun r ↦ hUp (ULift.up (J.ringCon.mk' r))
            map_add' := fun r₁ r₂ ↦ by
              have h : ULift.up (J.ringCon.mk' (r₁ + r₂)) =
                  (ULift.up (J.ringCon.mk' r₁) : QUp) + ULift.up (J.ringCon.mk' r₂) := by
                ext; exact map_add J.ringCon.mk' r₁ r₂
              change hUp (ULift.up (J.ringCon.mk' (r₁ + r₂))) =
                hUp (ULift.up (J.ringCon.mk' r₁)) + hUp (ULift.up (J.ringCon.mk' r₂))
              rw [h, map_add]
            map_smul' := fun r₁ r₂ ↦ by
              rw [smul_eq_mul, map_mul, RingHom.id_apply]
              change hUp (J.ringCon.mk' r₁ • ULift.up (J.ringCon.mk' r₂)) = _
              exact hUp.map_smul (J.ringCon.mk' r₁) (ULift.up (J.ringCon.mk' r₂)) }, fun z ↦ ?_⟩
  let w : LinearMap.range jMap := ⟨jMap (Submodule.mkQ JI z), Submodule.mkQ JI z, rfl⟩
  have h1 : gBar (eRange.symm (eRngUp.symm (eRngUp w))) = hUp (eRngUp w) := (hhUp (eRngUp w)).symm
  have he2 : eRange.symm w = Submodule.mkQ K (Submodule.mkQ JI z) :=
    eRange.symm_apply_apply (Submodule.mkQ K (Submodule.mkQ JI z))
  exact h1.symm.trans (congrArg gBar he2)

end StarConditionAndLemma313

/-! ### 5. Theorem 3.14 (`\label{Smith2003Theorem3.2Generalization}`) and Corollary 3.15 -/

section Theorem314AndCorollary315

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

/-- Direct pushforward functor `𝒞-(R/J) ⥤ 𝒞-R` when `J` is compatible and satisfies `(*)`. -/
noncomputable def closedPushforwardDirect (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) ⥤
      ClosedLSGModCat.{u, max u v} R_piece :=
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  ObjectProperty.lift (isClosedLSGProperty.{u, max u v} R_piece)
    (closedLSGInclusion.{u, max u v} (quotientRingPiece R_piece J) ⋙
      pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal)
    fun E ↦ isClosedLSG_pushforward_of_star R_piece hR hSchem hCompat hStar E

/-- Natural isomorphism `i_* ≅ f_*` on `𝒞-(R/J)` under condition `(*)`. -/
noncomputable def closedPushforwardIsoDirect (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    closedPushforward R_piece hR hSchem hCompat ≅
      closedPushforwardDirect R_piece hR hSchem hCompat hStar :=
  Functor.isoWhiskerLeft
    (closedPushforwardDirect R_piece hR hSchem hCompat hStar)
    (closedInclCompQuotientIso R_piece hR hSchem) ≪≫
    (closedPushforwardDirect R_piece hR hSchem hCompat hStar).rightUnitor

/-- Theorem 3.14 (1) (`\label{Smith2003Theorem3.2Generalization}`): `(i^*, i_*)` is an adjoint
pair when `J` is a compatible semi-graded ideal satisfying `(*)`. -/
noncomputable def adjClosedPullbackPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    closedPullback R_piece hR hSchem hCompat ⊣
      closedPushforward R_piece hR hSchem hCompat := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let adjQ' := adjQuotientInclusion (quotientRingPiece R_piece J)
    (isSemiGradedRing_quotientRingPiece hR J)
    (hCompat.isSchematicRing_quotient hSchem)
  let adjF := adjPullbackPushforwardLSG.{u, max u v} R_piece hCompat
  let incR := closedLSGInclusion.{u, max u v} R_piece
  let pullR := pullbackLSG.{u, max u v} R_piece hCompat
  let adjDirect : closedPullback R_piece hR hSchem hCompat ⊣
      closedPushforwardDirect R_piece hR hSchem hCompat hStar :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun M N ↦
          (adjQ'.homEquiv ((incR ⋙ pullR).obj M) N).trans
            ((adjF.homEquiv M.obj N.obj).trans
              { toFun := fun g ↦ ObjectProperty.homMk g
                invFun := fun g ↦ g.hom
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl })
        homEquiv_naturality_left_symm := fun {M' M N} f g ↦ by
          change (adjQ'.homEquiv ((incR ⋙ pullR).obj M') N).symm
              ((adjF.homEquiv M'.obj N.obj).symm (f.hom ≫ g.hom)) =
            (closedPullback R_piece hR hSchem hCompat).map f ≫
              (adjQ'.homEquiv ((incR ⋙ pullR).obj M) N).symm
                ((adjF.homEquiv M.obj N.obj).symm g.hom)
          have h1 : (adjF.homEquiv M'.obj N.obj).symm (f.hom ≫ g.hom) =
              pullR.map f.hom ≫ (adjF.homEquiv M.obj N.obj).symm g.hom :=
            adjF.homEquiv_naturality_left_symm f.hom g.hom
          rw [h1]
          exact adjQ'.homEquiv_naturality_left_symm (pullR.map f.hom)
            ((adjF.homEquiv M.obj N.obj).symm g.hom)
        homEquiv_naturality_right := fun {M N N'} f g ↦ by
          have hnat : ((adjQ'.homEquiv ((incR ⋙ pullR).obj M) N').trans
              (adjF.homEquiv M.obj N'.obj)) (f ≫ g) =
            ((adjQ'.homEquiv ((incR ⋙ pullR).obj M) N).trans
              (adjF.homEquiv M.obj N.obj)) f ≫
              ((closedPushforwardDirect R_piece hR hSchem hCompat hStar).map g).hom :=
            (congrArg (adjF.homEquiv M.obj N'.obj)
              (adjQ'.homEquiv_naturality_right f g)).trans
              (adjF.homEquiv_naturality_right
                (adjQ'.homEquiv ((incR ⋙ pullR).obj M) N f) g.hom)
          exact congrArg
            (fun u : M.obj ⟶
                ((closedPushforwardDirect R_piece hR hSchem hCompat hStar).obj N').obj ↦
              (ObjectProperty.homMk u :
                M ⟶ (closedPushforwardDirect R_piece hR hSchem hCompat hStar).obj N'))
            hnat }
  exact adjDirect.ofNatIsoRight
    (closedPushforwardIsoDirect R_piece hR hSchem hCompat hStar).symm

/-- The induced adjoint triple `(i^*, i_*, i^!)` between `𝒞-(R/J)` and `𝒞-R`. -/
noncomputable def inducedClosedImmersionTriple (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    @AdjointTriple
      (@ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal)) _
      (ClosedLSGModCat.{u, max u v} R_piece) _ where
  pullback := closedPullback R_piece hR hSchem hCompat
  pushforward := closedPushforward R_piece hR hSchem hCompat
  exceptionalPullback := closedExceptionalPullback R_piece hCompat
  leftAdj := adjClosedPullbackPushforward R_piece hR hSchem hCompat hStar
  rightAdj := adjClosedPushforwardExceptional R_piece hR hSchem hCompat

/-- Theorem 3.14 (2) (`\label{Smith2003Theorem3.2Generalization}`): the essential image of
`i_* : 𝒞-(R/J) ⥤ 𝒞-R` is closed under subobjects and quotients. -/
theorem isClosedSubquotientImage_closedPushforward (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    IsClosedSubquotientImage.{max u v, max u v}
      (closedPushforward.{u, v} R_piece hR hSchem hCompat) := by
  let _ := hSchem.isNoetherianRing
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let _ := abelianClosedLSGModCat.{u, v} R_piece hR hSchem
  let F := closedPushforwardDirect.{u, v} R_piece hR hSchem hCompat hStar
  let Q := quotientModuleFunctor.{u, v} R_piece hR hSchem
  let η := quotientModuleUnitHom.{u, v} R_piece hR hSchem
  suffices hF : IsClosedSubquotientImage.{max u v, max u v} F from
    hF.of_natIso (closedPushforwardIsoDirect.{u, v} R_piece hR hSchem hCompat hStar).symm
  let mkQuotObj : ∀ (M : ClosedLSGModCat.{u, max u v} R_piece),
      (∀ j ∈ J, ∀ m : M.obj.obj.carrier, j • m = 0) →
      @LSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J) := fun M hann ↦
    let N_sgr : SGRModCat.{u, max u v} (quotientRingPiece R_piece J) :=
      { carrier := M.obj.obj.carrier, addCommGroup := M.obj.obj.addCommGroup
        module := quotientModuleOfAnnihilated J M.obj.obj.carrier hann
        piece := M.obj.obj.piece, decomp := M.obj.obj.decomp
        isSG := isSemiGradedModule_quotientOfAnnihilated R_piece J M.obj.obj.isSG hann }
    ⟨N_sgr, ⟨N_sgr.isSG, fun n m q hq x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := hCompat.exists_lift_strictRightPiece R_piece hq
      exact M.obj.property.2 n m r hr x hx⟩⟩
  have hAnn_iff : ∀ M : ClosedLSGModCat.{u, max u v} R_piece,
      F.essImage M ↔ ∀ j ∈ J, ∀ m : M.obj.obj.carrier, j • m = 0 := by
    intro M; refine ⟨?_, fun hann ↦ ?_⟩
    · rintro ⟨N, ⟨e⟩⟩ j hj m
      let m' : N.obj.obj.carrier := e.inv.hom.hom.hom m
      have h0 : J.ringCon.mk' j • m' = 0 := by
        have hq0 : J.ringCon.mk' j = 0 :=
          (J.ringCon.eq.mpr ((J.rel_iff j 0).mpr (by simpa using hj))).trans
            (map_zero J.ringCon.mk')
        rw [hq0, zero_smul]
      have h1 : e.hom.hom.hom.hom (e.inv.hom.hom.hom (j • m)) = 0 := by
        rw [e.inv.hom.hom.hom.map_smul]
        exact (congrArg e.hom.hom.hom.hom h0).trans e.hom.hom.hom.hom.map_zero
      exact (LinearMap.congr_fun
        (congrArg (fun u ↦ u.hom.hom.hom) e.inv_hom_id) (j • m)).symm.trans h1
    · let N_lsg := mkQuotObj M hann
      have hN_closed : isClosedLSGProperty.{u, max u v} (quotientRingPiece R_piece J) N_lsg := by
        rw [isClosedLSGProperty_iff_torsionFree_and_extend]; refine ⟨?_, ?_⟩
        · rw [isTorsionFreeModule_iff]; intro x ⟨n, t, hx⟩
          have hM_tf := M.property.1; rw [isTorsionFreeModule_iff] at hM_tf
          refine hM_tf x ⟨n, t, fun a ha ↦ ?_⟩
          have ha' : J.ringCon.mk' a ∈
              (tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n := by
            rw [← SetLike.mem_coe,
              ← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal t n]
            exact ⟨a, ha, rfl⟩
          exact hx (J.ringCon.mk' a) ha'
        · intro A B ι _ hCoker g
          let fStar := pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal
          have hMonoι : Mono ((isLSGProperty.{u, max u v} (quotientRingPiece R_piece J)).ι.map ι) :=
            (isLSGProperty.{u, max u v} (quotientRingPiece R_piece J))
              |>.preservesMonomorphisms_ι_of_isNormalEpiCategory.preserves ι
          have : Mono (fStar.map ι) :=
            lsg_mono_of_injective R_piece (fStar.map ι)
              (@sgrHom_injective_of_mono _ _ (quotientRingPiece R_piece J) _ _ ι.hom hMonoι)
          have hCoker' :=
            isTorsionModule_cokernel_pushforward_map R_piece hCompat.isSemiGradedIdeal ι hCoker
          obtain ⟨h, hh⟩ := (M.property.2 (fStar.obj A) (fStar.obj B) (fStar.map ι) hCoker'
            (fStar.map g)).exists
          obtain ⟨h', hh'⟩ := fStar.map_surjective (X := A) (Y := N_lsg) h
          refine ⟨h', ?_⟩; apply fStar.map_injective
          exact (fStar.map_comp ι h').trans ((congrArg (fStar.map ι ≫ ·) hh').trans hh)
      let N : ClosedLSGModCat.{u, max u v} (quotientRingPiece R_piece J) := ⟨N_lsg, hN_closed⟩
      refine ⟨N, ⟨{ hom := ObjectProperty.homMk ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
                    inv := ObjectProperty.homMk ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
                    hom_inv_id := by ext _; rfl
                    inv_hom_id := by ext _; rfl }⟩⟩
  refine ⟨fun S M μ _ hM ↦ ?_, fun M P ε _ hM ↦ ?_⟩
  · rw [hAnn_iff] at hM ⊢; intro j hj s
    have := (adjQuotientInclusion.{u, v} R_piece hR hSchem).isRightAdjoint
    have hMono1 : Mono μ.hom := (closedLSGInclusion.{u, max u v} R_piece).map_mono μ
    have hMono2 : Mono μ.hom.hom :=
      (isLSGProperty.{u, max u v}
        R_piece).preservesMonomorphisms_ι_of_isNormalEpiCategory.preserves μ.hom
    apply @sgrHom_injective_of_mono _ _ R_piece _ _ μ.hom.hom hMono2
    rw [map_smul, hM j hj (μ.hom.hom.hom s), map_zero]
  · rw [hAnn_iff] at hM ⊢
    let fStar := pushforwardLSG.{u, max u v} R_piece hCompat.isSemiGradedIdeal
    let fShriek := exceptionalPullbackLSG.{u, max u v} R_piece hCompat
    let adj := adjPushforwardExceptionalLSG.{u, max u v} R_piece hCompat
    let M_quot := mkQuotObj M hM
    let eM : fStar.obj M_quot ≅ M.obj :=
      { hom := ObjectProperty.homMk ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
        inv := ObjectProperty.homMk ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
        hom_inv_id := by ext _; rfl
        inv_hom_id := by ext _; rfl }
    let g0 : fStar.obj M_quot ⟶ fStar.obj (fShriek.obj P.obj) :=
      fStar.map (adj.homEquiv M_quot P.obj (eM.hom ≫ ε.hom))
    have hg0 : g0 ≫ adj.counit.app P.obj = eM.hom ≫ ε.hom :=
      ((adj.homEquiv_symm_apply M_quot P.obj _).symm).trans
        ((adj.homEquiv M_quot P.obj).symm_apply_apply (eM.hom ≫ ε.hom))
    let C_lsg : LSGModCat.{u, max u v} R_piece :=
      ⟨sgrCoker ε.hom.hom, isLSGModule_sgrCoker R_piece ε.hom.hom P.obj.property⟩
    let πC : P.obj ⟶ C_lsg := ObjectProperty.homMk (sgrCokerπ ε.hom.hom)
    have hεπ : ε.hom ≫ πC = 0 := by
      ext m; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
    have hQε_epi : Epi (Q.map ε.hom) := by
      let cIso := closedInclCompQuotientIso.{u, v} R_piece hR hSchem
      have hsq : cIso.inv.app M ≫ Q.map ε.hom = ε ≫ cIso.inv.app P :=
        (cIso.inv.naturality ε).symm
      have hEpiComp : Epi (cIso.inv.app M ≫ Q.map ε.hom) := by
        rw [hsq]; exact epi_comp ε (cIso.inv.app P)
      have := hEpiComp
      exact epi_of_epi (cIso.inv.app M) (Q.map ε.hom)
    have hQ0 : Q.map (0 : M.obj ⟶ C_lsg) = 0 := by
      ext x
      exact LinearMap.congr_fun (goldmanQuotient_unique R_piece C_lsg.obj.carrier
        (LinearMap.range (goldmanQuotientMk R_piece M.obj.obj.carrier))
        (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.obj.carrier)
        (g₁ := (Q.map (0 : M.obj ⟶ C_lsg)).hom.hom.hom) (g₂ := 0) (fun y ↦ by
          obtain ⟨q, hp⟩ := y.2
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          have hnat : (Q.map (0 : M.obj ⟶ C_lsg)).hom.hom.hom
              (goldmanQuotientMk R_piece M.obj.obj.carrier (Submodule.Quotient.mk p)) = 0 :=
            (congrArg (fun u ↦ u.hom.hom p)
              (quotientModuleUnitHom_naturality.{u, v} R_piece hR hSchem
                (0 : M.obj ⟶ C_lsg))).trans
              (map_zero (goldmanQuotientMk R_piece C_lsg.obj.carrier))
          exact (congrArg (Q.map (0 : M.obj ⟶ C_lsg)).hom.hom.hom hp.symm).trans hnat)) x
    have hQπ : Q.map πC = 0 := by
      rw [← cancel_epi (Q.map ε.hom), Limits.comp_zero, ← Functor.map_comp, hεπ]
      exact hQ0
    have hηC : η C_lsg = 0 := by
      have hnat := quotientModuleUnitHom_naturality.{u, v} R_piece hR hSchem πC
      change η P.obj ≫ (closedLSGInclusion R_piece).map (Q.map πC) = πC ≫ η C_lsg at hnat
      rw [hQπ] at hnat
      change η P.obj ≫ 0 = πC ≫ η C_lsg at hnat
      rw [Limits.comp_zero] at hnat
      ext y; obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat) p).symm
    have hC_tors : IsTorsionModule R_piece C_lsg.obj.carrier := by
      rw [isTorsionModule_iff]; intro y
      have h0 : goldmanQuotientHom R_piece C_lsg.obj.carrier y = 0 :=
        LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hηC) y
      exact (Submodule.Quotient.mk_eq_zero _).mp
        (goldmanQuotientMk_injective R_piece C_lsg.obj.carrier (h0.trans (map_zero _).symm))
    have hRange_le : LinearMap.range ε.hom.hom.hom ≤
        exceptionalPullbackSubmodule R_piece J P.obj.obj := by
      rintro _ ⟨m, rfl⟩
      have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hg0) m
      change (adj.counit.app P.obj).hom.hom (g0.hom.hom m) = ε.hom.hom.hom m at h1
      rw [← h1]; exact (g0.hom.hom m).2
    let ιP : fStar.obj (fShriek.obj P.obj) ⟶ P.obj := adj.counit.app P.obj
    have : Mono ιP := lsg_mono_of_injective R_piece ιP fun _ _ h ↦ Subtype.ext h
    have hCoker_ιP : IsTorsionModule R_piece (Limits.cokernel ιP).obj.carrier := by
      have hRng_eq : LinearMap.range ιP.hom.hom =
          exceptionalPullbackSubmodule R_piece J P.obj.obj := by
        ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      let qMap := Submodule.mapQ (LinearMap.range ε.hom.hom.hom)
        (exceptionalPullbackSubmodule R_piece J P.obj.obj) LinearMap.id
        (by simpa using hRange_le)
      have hqMap_surj : Function.Surjective qMap := fun y ↦ by
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨Submodule.Quotient.mk p, rfl⟩
      exact isTorsionModule_of_linearEquiv R_piece
        ((lsgCokernelLinearEquiv R_piece ιP).trans
          (Submodule.quotEquivOfEq _ _ hRng_eq)).symm
        (isTorsionModule_of_linearEquiv R_piece (qMap.quotKerEquivOfSurjective hqMap_surj)
          (hC_tors.quotient (LinearMap.ker qMap)))
    let fShriekP : @ClosedLSGModCat.{u, max u v} J.ringCon.Quotient _ (quotientRingPiece R_piece J)
        (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal) :=
      ⟨fShriek.obj P.obj, isClosedLSG_exceptionalPullback.{u, max u v} R_piece hCompat P⟩
    have hfStarShriekP : isClosedLSGProperty.{u, max u v} R_piece
        (fStar.obj (fShriek.obj P.obj)) :=
      isClosedLSG_pushforward_of_star.{u, v} R_piece hR hSchem hCompat hStar fShriekP
    obtain ⟨rP, hrP⟩ := (hfStarShriekP.2 P.obj (fStar.obj (fShriek.obj P.obj)) ιP hCoker_ιP
      (𝟙 (fStar.obj (fShriek.obj P.obj)))).exists
    have hrPιP : rP ≫ ιP = 𝟙 P.obj :=
      (P.property.2 P.obj (fStar.obj (fShriek.obj P.obj)) ιP hCoker_ιP ιP).unique
        (by rw [← Category.assoc, hrP, Category.id_comp]) (Category.comp_id _)
    intro j hj p
    have hp_mem : p ∈ exceptionalPullbackSubmodule R_piece J P.obj.obj := by
      have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hrPιP) p
      change ιP.hom.hom (rP.hom.hom p) = p at h1
      rw [← h1]; exact (rP.hom.hom p).2
    exact smul_eq_zero_of_mem_exceptionalPullbackSubmodule R_piece J P.obj.obj hj hp_mem

/-- Theorem 3.14 (`\label{Smith2003Theorem3.2Generalization}`, `main.tex`, lines 411–420):
if `R` is a schematic semi-graded ring and `J` is a compatible semi-graded ideal of `R`
satisfying `(*)`, then the induced map `i : 𝒞-(R/J) ⟶ 𝒞-R` given by `(i^*, i_*, i^!)` is a
closed immersion of non-commutative spaces. -/
theorem closedImmersion_of_compatible_star (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (hStar : SatisfiesStarCondition R_piece J) :
    (inducedClosedImmersionTriple.{u, v} R_piece hR hSchem hCompat hStar).IsClosedImmersion := by
  rw [AdjointTriple.isClosedImmersion_iff]
  exact ⟨instFullClosedPushforward R_piece hR hSchem hCompat,
    instFaithfulClosedPushforward R_piece hR hSchem hCompat,
    isClosedSubquotientImage_closedPushforward.{u, v} R_piece hR hSchem hCompat hStar⟩

/-! ### 6. Corollary 3.15 (`\label{Smith2003Theorem3.2}`): `ℕ`-graded rings and `Proj_nc` -/

section NGradedCorollary

/-- An `ℕ`-graded ring `(A, A_piece)` satisfies `1 ∈ A_0` and `A_m * A_n ⊆ A_{m + n}` for all
`m, n : ℕ`. -/
def IsNGradedRing {A : Type u} [Ring A] (A_piece : ℕ → AddSubgroup A) : Prop :=
  1 ∈ A_piece 0 ∧ ∀ m n : ℕ, ∀ a ∈ A_piece m, ∀ b ∈ A_piece n, a * b ∈ A_piece (m + n)

theorem isNGradedRing_def {A : Type u} [Ring A] (A_piece : ℕ → AddSubgroup A) :
    IsNGradedRing A_piece =
      (1 ∈ A_piece 0 ∧ ∀ m n : ℕ, ∀ a ∈ A_piece m, ∀ b ∈ A_piece n, a * b ∈ A_piece (m + n)) := rfl

@[simp, grind =]
theorem isNGradedRing_iff {A : Type u} [Ring A] (A_piece : ℕ → AddSubgroup A) :
    IsNGradedRing A_piece ↔
      1 ∈ A_piece 0 ∧ ∀ m n : ℕ, ∀ a ∈ A_piece m, ∀ b ∈ A_piece n, a * b ∈ A_piece (m + n) :=
  Iff.rfl

/-- Lift an `ℕ`-indexed family of additive subgroups `A_piece : ℕ → AddSubgroup A` to a
`ℤ`-indexed family by setting negative degrees to `⊥`. -/
def natToIntPiece {A : Type u} [AddCommGroup A] (A_piece : ℕ → AddSubgroup A) (n : ℤ) :
    AddSubgroup A :=
  if _ : 0 ≤ n then A_piece n.toNat else ⊥

@[simp]
theorem natToIntPiece_ofNat {A : Type u} [AddCommGroup A] (A_piece : ℕ → AddSubgroup A) (m : ℕ) :
    natToIntPiece A_piece (m : ℤ) = A_piece m := by simp [natToIntPiece]

@[simp]
theorem natToIntPiece_of_neg {A : Type u} [AddCommGroup A] (A_piece : ℕ → AddSubgroup A) {n : ℤ}
    (hn : n < 0) : natToIntPiece A_piece n = ⊥ := by simp [natToIntPiece, not_le.mpr hn]

/-- Canonical `ℤ`-indexed direct-sum decomposition induced by an `ℕ`-indexed decomposition. -/
@[no_expose, instance_reducible]
noncomputable def natToIntDecomposition {A : Type u} [AddCommGroup A]
    (A_piece : ℕ → AddSubgroup A) [DirectSum.Decomposition A_piece] :
    DirectSum.Decomposition (natToIntPiece A_piece) := by
  classical
  let inj : (m : ℕ) → A_piece m →+ ⨁ n : ℤ, natToIntPiece A_piece n := fun m ↦
    { toFun := fun x ↦
        DirectSum.of (fun n : ℤ ↦ natToIntPiece A_piece n) (m : ℤ) ⟨(x : A), by simp [x.2]⟩
      map_zero' := by
        change DirectSum.of (fun n : ℤ ↦ natToIntPiece A_piece n) (m : ℤ) 0 = 0
        exact map_zero _
      map_add' := fun _ _ ↦ by rw [← map_add]; rfl }
  let decompHom : A →+ ⨁ n : ℤ, natToIntPiece A_piece n :=
    (DirectSum.toAddMonoid inj).comp (DirectSum.decomposeAddEquiv A_piece).toAddMonoidHom
  have hcoe : ∀ d : ⨁ m : ℕ, A_piece m,
      DirectSum.coeAddMonoidHom (natToIntPiece A_piece) (DirectSum.toAddMonoid inj d) =
        DirectSum.coeAddMonoidHom A_piece d := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of _ _ => simp [inj]
    | add _ _ iha ihb => simp [iha, ihb]
  refine DirectSum.Decomposition.ofAddHom (ℳ := natToIntPiece A_piece) decompHom ?_ ?_
  · ext a
    simp only [decompHom, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply, hcoe]
    exact (DirectSum.decompose A_piece).symm_apply_apply a
  · refine DirectSum.addHom_ext fun n ⟨x, hx⟩ ↦ ?_
    rcases lt_or_ge n 0 with hn | hn
    · have hx_bot : x ∈ (⊥ : AddSubgroup A) := by
        rwa [natToIntPiece_of_neg A_piece hn] at hx
      rcases AddSubgroup.mem_bot.mp hx_bot with rfl
      have h0 : (⟨0, hx⟩ : natToIntPiece A_piece n) = 0 := rfl
      rw [h0, map_zero, map_zero]; rfl
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hxm : x ∈ A_piece m := by simpa using hx
      simp only [decompHom, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply]
      rw [DirectSum.decompose_of_mem A_piece hxm, DirectSum.toAddMonoid_of]
      dsimp only [inj]; rfl

/-- Every `ℕ`-graded ring is a semi-graded ring (`main.tex`, Corollary 3.15). -/
theorem IsNGradedRing.isSemiGradedRing {A : Type u} [Ring A] {A_piece : ℕ → AddSubgroup A}
    (hA : IsNGradedRing A_piece) :
    IsSemiGradedRing (natToIntPiece A_piece) := by
  refine ⟨by simp [natToIntPiece, hA.1], fun m n a ha b hb ↦ ?_⟩
  rcases lt_or_ge m 0 with hm | hm
  · rw [natToIntPiece_of_neg A_piece hm] at ha
    rw [AddSubgroup.mem_bot.mp ha, zero_mul]; exact zero_mem _
  · rcases lt_or_ge n 0 with hn | hn
    · rw [natToIntPiece_of_neg A_piece hn] at hb
      rw [AddSubgroup.mem_bot.mp hb, mul_zero]; exact zero_mem _
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hab : a * b ∈ natToIntPiece A_piece ((m' + n' : ℕ) : ℤ) := by
        rw [natToIntPiece_ofNat]
        exact hA.2 m' n' a (by simpa using ha) b (by simpa using hb)
      exact AddSubgroup.mem_iSup_of_mem ((m' + n' : ℕ) : ℤ)
        (AddSubgroup.mem_iSup_of_mem (by omega) hab)

/-- Every `ℕ`-graded ring is positively semi-graded. -/
theorem IsNGradedRing.isPositivelySemiGraded {A : Type u} [Ring A]
    (A_piece : ℕ → AddSubgroup A) :
    IsPositivelySemiGraded (natToIntPiece A_piece) :=
  fun _ hn ↦ natToIntPiece_of_neg A_piece hn

/-- A two-sided ideal `J` of an `ℕ`-graded ring `(A, A_piece)` is *graded* if it is homogeneous
with respect to `A_piece`. -/
def IsGradedIdeal {A : Type u} [Ring A] (A_piece : ℕ → AddSubgroup A)
    [DirectSum.Decomposition A_piece] (J : TwoSidedIdeal A) : Prop :=
  DirectSum.SetLike.IsHomogeneous A_piece J

/-- Every graded two-sided ideal of an `ℕ`-graded ring is a compatible semi-graded ideal
(`main.tex`, line 428). -/
theorem IsGradedIdeal.isCompatibleSGIdeal {A : Type u} [Ring A] {A_piece : ℕ → AddSubgroup A}
    [DirectSum.Decomposition A_piece] {J : TwoSidedIdeal A}
    (hJ : IsGradedIdeal A_piece J) (hA : IsNGradedRing A_piece) :
    @IsCompatibleSGIdeal A _ (natToIntPiece A_piece) (natToIntDecomposition A_piece) J := by
  classical
  let _ : DirectSum.Decomposition (natToIntPiece A_piece) := natToIntDecomposition A_piece
  refine ⟨fun n x hx ↦ ?_, fun n ↦ ?_⟩
  · rcases lt_or_ge n 0 with hn | hn
    · have h0 : (DirectSum.decompose (natToIntPiece A_piece) x n : A) = 0 :=
        AddSubgroup.mem_bot.mp (natToIntPiece_of_neg A_piece hn ▸
          (DirectSum.decompose (natToIntPiece A_piece) x n).2)
      rw [h0]; exact zero_mem _
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hcomp : (DirectSum.decompose (natToIntPiece A_piece) x (m : ℤ) : A) =
          (DirectSum.decompose A_piece x m : A) := by
        have hsum := congrArg
          (fun a : A ↦ (DirectSum.decompose A_piece a m : A))
          (DirectSum.sum_support_decompose (natToIntPiece A_piece) x)
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
          at hsum
        have hleft : (DirectSum.decompose (natToIntPiece A_piece) x (m : ℤ) : A) =
            ∑ i ∈ (DirectSum.decompose (natToIntPiece A_piece) x).support,
              (DirectSum.decompose A_piece
                (DirectSum.decompose (natToIntPiece A_piece) x i : A) m : A) := by
          by_cases hm : (m : ℤ) ∈ (DirectSum.decompose (natToIntPiece A_piece) x).support
          · rw [Finset.sum_eq_single (m : ℤ)
              (fun k _ hkm ↦ by
                rcases lt_or_ge k 0 with hk | hk
                · have hk0 : (DirectSum.decompose (natToIntPiece A_piece) x k : A) = 0 :=
                    AddSubgroup.mem_bot.mp (natToIntPiece_of_neg A_piece hk ▸
                      (DirectSum.decompose (natToIntPiece A_piece) x k).2)
                  rw [hk0, DirectSum.decompose_zero]; rfl
                · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
                  have hk' : (DirectSum.decompose (natToIntPiece A_piece) x (k' : ℤ) : A) ∈
                      A_piece k' := by
                    simpa using (DirectSum.decompose (natToIntPiece A_piece) x (k' : ℤ)).2
                  exact DirectSum.decompose_of_mem_ne A_piece hk' (by omega))
              (fun hnot ↦ absurd hm hnot),
              DirectSum.decompose_of_mem_same A_piece (by
                simpa using (DirectSum.decompose (natToIntPiece A_piece) x (m : ℤ)).2)]
          · have h0 : (DirectSum.decompose (natToIntPiece A_piece) x (m : ℤ) : A) = 0 :=
              congrArg Subtype.val
                (DFinsupp.notMem_support_iff
                  (f := DirectSum.decompose (natToIntPiece A_piece) x).mp hm)
            rw [h0]
            exact (Finset.sum_eq_zero fun k hk_supp ↦ by
              rcases lt_or_ge k 0 with hk | hk
              · have hk0 : (DirectSum.decompose (natToIntPiece A_piece) x k : A) = 0 :=
                  AddSubgroup.mem_bot.mp (natToIntPiece_of_neg A_piece hk ▸
                    (DirectSum.decompose (natToIntPiece A_piece) x k).2)
                rw [hk0, DirectSum.decompose_zero]; rfl
              · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
                by_cases hkm : (k' : ℤ) = (m : ℤ)
                · cases Int.ofNat.inj hkm; exact absurd hk_supp hm
                · have hk' : (DirectSum.decompose (natToIntPiece A_piece) x (k' : ℤ) : A) ∈
                      A_piece k' := by
                    simpa using (DirectSum.decompose (natToIntPiece A_piece) x (k' : ℤ)).2
                  exact DirectSum.decompose_of_mem_ne A_piece hk' (by omega)).symm
        exact hleft.trans hsum
      rw [hcomp]; exact hJ m hx
  · apply le_antisymm
    · intro q hq
      have hstrict : strictRightPiece (natToIntPiece A_piece) n = natToIntPiece A_piece n := by
        apply le_antisymm (fun _ hr ↦ hr.1)
        intro r hr
        refine ⟨hr, fun k h hh ↦ ?_⟩
        rcases lt_or_ge n 0 with hn | hn
        · rw [natToIntPiece_of_neg A_piece hn] at hr
          rw [AddSubgroup.mem_bot.mp hr, zero_mul]; exact zero_mem _
        · rcases lt_or_ge k 0 with hk | hk
          · rw [natToIntPiece_of_neg A_piece hk] at hh
            rw [AddSubgroup.mem_bot.mp hh, mul_zero]; exact zero_mem _
          · obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn
            obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
            have hrh : r * h ∈ natToIntPiece A_piece ((n' + k' : ℕ) : ℤ) := by
              rw [natToIntPiece_ofNat]
              exact hA.2 n' k' r (by simpa using hr) h (by simpa using hh)
            simpa [Nat.cast_add] using hrh
      rw [hstrict]; exact hq.1
    · exact map_strictRightPiece_le (natToIntPiece A_piece) J n

/-- Non-commutative projective space `Proj_nc A` of an `ℕ`-graded schematic ring `A`, identified
with `𝒞-A` (`main.tex`, Corollary 3.15 & Section 4, line 438). -/
abbrev ProjNC {A : Type u} [Ring A] (A_piece : ℕ → AddSubgroup A)
    [DirectSum.Decomposition A_piece] :=
  @ClosedLSGModCat.{u, v} A _ (natToIntPiece A_piece) (natToIntDecomposition A_piece)

/-- Corollary 3.15 (`\label{Smith2003Theorem3.2}`, `main.tex`, lines 424–429): if `J` is a
graded two-sided ideal in a schematic `ℕ`-graded ring `A` satisfying `(*)`, then the canonical
homomorphism `A →+* A / J` induces a closed immersion `i : Proj_nc (A / J) ⟶ Proj_nc A`. -/
theorem projNC_closedImmersion_of_graded_star {A : Type u} [Ring A]
    (A_piece : ℕ → AddSubgroup A) [DirectSum.Decomposition A_piece]
    (hA : IsNGradedRing A_piece)
    (hSchem : @IsSchematicRing A _ (natToIntPiece A_piece) (natToIntDecomposition A_piece))
    {J : TwoSidedIdeal A} (hJ : IsGradedIdeal A_piece J)
    (hStar : @SatisfiesStarCondition A _ (natToIntPiece A_piece)
      (natToIntDecomposition A_piece) J) :
    (@inducedClosedImmersionTriple.{u, v} A _ (natToIntPiece A_piece)
      (natToIntDecomposition A_piece) hA.isSemiGradedRing hSchem
      J (hJ.isCompatibleSGIdeal hA) hStar).IsClosedImmersion :=
  @closedImmersion_of_compatible_star.{u, v} A _ (natToIntPiece A_piece)
    (natToIntDecomposition A_piece) hA.isSemiGradedRing hSchem
    J (hJ.isCompatibleSGIdeal hA) hStar

end NGradedCorollary

end Theorem314AndCorollary315

end Papers.arxiv_2401_15631
