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

public import Papers.arxiv_2401_15631.SpaceMap
public import Papers.arxiv_2401_15631.CategoryAdjunctions
public import Papers.arxiv_2401_15631.SchematicTorsion
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Gabriel Localization $\mathsf{LSG}\text{-}R / \tau \simeq \mathcal{C}\text{-}R$

Formalization of the Serre subcategories $\mathsf{TOR}\text{-}R$ and
$\tau = \mathsf{TOR}\text{-}R \cap \mathsf{LSG}\text{-}R$, the full subcategory
$\mathcal{C}\text{-}R$ of $T$-closed localizable semi-graded ($\mathsf{LSG}$) modules, Gabriel's
quotient equivalence $\mathsf{LSG}\text{-}R / \tau \simeq \mathcal{C}\text{-}R$, and
Proposition 3.11 from Section 3 of Andrés Chacón, María Camila Ramírez, and Armando Reyes,
*Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`).

## Main declarations

- `Papers.«arxiv-2401.15631».torSGRProperty`, `torLSGProperty`, `instIsSerreClassTorSGRProperty`,
  `instIsSerreClassTorLSGProperty`: Serre subcategories $\mathsf{TOR}\text{-}R$ on
  $\mathsf{SGR}\text{-}R$ and $\tau = \mathsf{TOR}\text{-}R \cap \mathsf{LSG}\text{-}R$ on
  $\mathsf{LSG}\text{-}R$ over a left Noetherian semi-graded ring $R$.
- `Papers.«arxiv-2401.15631».isClosedLSGProperty`, `ClosedLSGModCat`, `closedLSGInclusion`,
  `isClosedLSGProperty_iff_torsionFree_and_extend`: the full subcategory $\mathcal{C}\text{-}R$
  of $T$-closed $\mathsf{LSG}$ modules.
- `Papers.«arxiv-2401.15631».quotientModuleObj`, `quotientModuleFunctor`,
  `adjQuotientInclusion`, `closedInclCompQuotientIso`, `isLocal_closedLSG_eq_isoModSerre`,
  `isLocalization_quotientModuleFunctor`, `abelianClosedLSGModCat`,
  `kernel_quotientModuleFunctor`, `gabrielQuotientEquivalence`,
  `isClosedLSGProperty_iff_isTClosedMod`: Goldman's localization functor
  $Q : \mathsf{LSG}\text{-}R \to \mathcal{C}\text{-}R$, the adjunction $Q \dashv \iota$, the
  abelian structure on $\mathcal{C}\text{-}R$, and Gabriel's quotient equivalence
  $\mathsf{LSG}\text{-}R / \tau \simeq \mathcal{C}\text{-}R$.
- `Papers.«arxiv-2401.15631».isClosedLSG_exceptionalPullback`: preservation of $T$-closedness
  under the exceptional pullback functor $f^! : \mathsf{LSG}\text{-}R \to \mathsf{LSG}\text{-}(R/J)$
  along a compatible semi-graded two-sided ideal $J$ (Proposition 3.11).

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.15631v1`):

- Section 3 (lines 232 and 341–350): `torSGRProperty`, `torLSGProperty`, `isClosedLSGProperty`,
  `ClosedLSGModCat`, `quotientModuleFunctor`, `adjQuotientInclusion`,
  `isLocalization_quotientModuleFunctor`, `abelianClosedLSGModCat`, `gabrielQuotientEquivalence`.
- Section 3 (line 398): `isClosedLSGProperty_iff_isTClosedMod`.
- Section 3, Proposition 3.11 (lines 364–371): `isClosedLSG_exceptionalPullback`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open CategoryTheory DirectSum

attribute [local instance] SGRModule.addCommGroup SGRModule.module SGRModule.decomp

universe u v w

/-! ### 1. Serre subcategories `TOR-R` and `τ = TOR-R ∩ LSG-R`, and `T`-closed `LSG` modules -/

section SerreAndClosed

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

/-- The object property `TOR-R` on `SGR-R` selecting `T`-torsion semi-graded `R`-modules. -/
def torSGRProperty : ObjectProperty (SGRModCat.{u, v} R_piece) :=
  fun M ↦ IsTorsionModule R_piece M.carrier

theorem torSGRProperty_def (M : SGRModCat.{u, v} R_piece) :
    torSGRProperty.{u, v} R_piece M = IsTorsionModule R_piece M.carrier := rfl

@[simp, grind =]
theorem torSGRProperty_iff (M : SGRModCat.{u, v} R_piece) :
    torSGRProperty.{u, v} R_piece M ↔ IsTorsionModule R_piece M.carrier := Iff.rfl

/-- The object property `τ = TOR-R ∩ LSG-R` on `LSG-R` selecting `T`-torsion `LSG` modules. -/
def torLSGProperty : ObjectProperty (LSGModCat.{u, v} R_piece) :=
  fun M ↦ IsTorsionModule R_piece M.obj.carrier

theorem torLSGProperty_def (M : LSGModCat.{u, v} R_piece) :
    torLSGProperty.{u, v} R_piece M = IsTorsionModule R_piece M.obj.carrier := rfl

@[simp, grind =]
theorem torLSGProperty_iff (M : LSGModCat.{u, v} R_piece) :
    torLSGProperty.{u, v} R_piece M ↔ IsTorsionModule R_piece M.obj.carrier := Iff.rfl

theorem isTorsionModule_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (hM : IsTorsionModule R_piece M) :
    IsTorsionModule R_piece N := by
  rw [isTorsionModule_iff] at hM ⊢
  exact fun y ↦ by simpa using (hM (e.symm y)).map e.toLinearMap

omit [DirectSum.Decomposition R_piece] in
theorem lsg_mono_of_injective {M N : LSGModCat.{u, v} R_piece} (f : M ⟶ N)
    (hf : Function.Injective f.hom.hom) : Mono f where
  right_cancellation {_} _ _ h := by
    ext x; exact hf (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) h) x)

omit [DirectSum.Decomposition R_piece] in
theorem isLSGModule_sgrCoker {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N)
    (hN : IsLSGModule R_piece N.piece) :
    IsLSGModule R_piece (sgrCoker f).piece := by
  refine ⟨isSemiGradedModule_quotientPiece hN.1 _, ?_⟩
  rintro n m r hr _ ⟨x, hx, hxe⟩
  rw [← hxe]; exact ⟨r • x, hN.2 n m r hr x hx, rfl⟩

instance instIsClosedUnderIsomorphismsTorSGRProperty :
    (torSGRProperty.{u, v} R_piece).IsClosedUnderIsomorphisms where
  of_iso e hM := isTorsionModule_of_linearEquiv R_piece
    { toFun := e.hom.hom, invFun := e.inv.hom
      left_inv := fun x ↦ LinearMap.congr_fun (congrArg SGRHom.hom e.hom_inv_id) x
      right_inv := fun y ↦ LinearMap.congr_fun (congrArg SGRHom.hom e.inv_hom_id) y
      map_add' := e.hom.hom.map_add, map_smul' := e.hom.hom.map_smul } hM

instance instContainsZeroTorSGRProperty :
    (torSGRProperty.{u, v} R_piece).ContainsZero where
  exists_zero := ⟨sgrZeroModule.{u, v} R_piece, isZero_sgrZeroModule, by
    rw [torSGRProperty_iff, isTorsionModule_iff]; exact fun _ ↦ ⟨0, 0, fun _ _ ↦ rfl⟩⟩

instance instIsClosedUnderSubobjectsTorSGRProperty :
    (torSGRProperty.{u, v} R_piece).IsClosedUnderSubobjects where
  prop_of_mono f _ hM := isTorsionModule_of_linearEquiv R_piece
    (LinearEquiv.ofInjective f.hom (sgrHom_injective_of_mono f)).symm
    (hM.submodule (LinearMap.range f.hom))

instance instIsClosedUnderQuotientsTorSGRProperty :
    (torSGRProperty.{u, v} R_piece).IsClosedUnderQuotients where
  prop_of_epi f _ hM := isTorsionModule_of_linearEquiv R_piece
    (f.hom.quotKerEquivOfSurjective (sgrHom_surjective_of_epi f))
    (hM.quotient (LinearMap.ker f.hom))

instance instIsClosedUnderExtensionsTorSGRProperty [IsNoetherianRing R] :
    (torSGRProperty.{u, v} R_piece).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f; have := hS.epi_g
    let eKer := Limits.IsLimit.conePointUniqueUpToIso hS.exact.fIsKernel (isLimitSgrKer S.g)
    have hfac := Limits.IsLimit.conePointUniqueUpToIso_hom_comp hS.exact.fIsKernel
      (isLimitSgrKer S.g) Limits.WalkingParallelPair.zero
    have hker : LinearMap.ker S.g.hom = LinearMap.range S.f.hom := by
      ext x; refine ⟨fun hx ↦ ⟨eKer.inv.hom ⟨x, hx⟩, ?_⟩, ?_⟩
      · have h1 := LinearMap.congr_fun (congrArg SGRHom.hom hfac) (eKer.inv.hom ⟨x, hx⟩)
        have h2 := LinearMap.congr_fun (congrArg SGRHom.hom eKer.inv_hom_id) ⟨x, hx⟩
        exact h1.symm.trans (congrArg Subtype.val h2)
      · rintro ⟨y, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg SGRHom.hom S.zero) y)
    let N := LinearMap.range S.f.hom
    exact IsTorsionModule.of_submodule_quotient (N := N)
      (isTorsionModule_of_linearEquiv R_piece
        (LinearEquiv.ofInjective S.f.hom (sgrHom_injective_of_mono S.f)) h₁)
      (isTorsionModule_of_linearEquiv R_piece
        ((Submodule.quotEquivOfEq N (LinearMap.ker S.g.hom) hker.symm).trans
          (S.g.hom.quotKerEquivOfSurjective (sgrHom_surjective_of_epi S.g))).symm h₃)

/-- Over a left Noetherian semi-graded ring `R`, `TOR-R` is a Serre subcategory of `SGR-R`
(`main.tex`, Section 3, line 232). -/
instance instIsSerreClassTorSGRProperty [IsNoetherianRing R] :
    (torSGRProperty.{u, v} R_piece).IsSerreClass where

/-- Over a left Noetherian semi-graded ring `R`, `τ = TOR-R ∩ LSG-R` is a Serre subcategory of
`LSG-R` (`main.tex`, Section 3, line 343). -/
instance instIsSerreClassTorLSGProperty [IsNoetherianRing R] :
    (torLSGProperty.{u, v} R_piece).IsSerreClass where
  exists_zero :=
    ⟨⟨sgrZeroModule.{u, v} R_piece,
        ⟨(sgrZeroModule.{u, v} R_piece).isSG, fun _ _ _ _ _ _ ↦ zero_mem _⟩⟩,
      { unique_to := fun X ↦
          ⟨⟨ObjectProperty.homMk (isZero_sgrZeroModule.to_ X.obj)⟩, fun f ↦
            ObjectProperty.hom_ext _ (isZero_sgrZeroModule.eq_to f.hom)⟩
        unique_from := fun X ↦
          ⟨⟨ObjectProperty.homMk (isZero_sgrZeroModule.from_ X.obj)⟩, fun f ↦
            ObjectProperty.hom_ext _ (isZero_sgrZeroModule.eq_from f.hom)⟩ }, by
      rw [torLSGProperty_iff, isTorsionModule_iff]; exact fun _ ↦ ⟨0, 0, fun _ _ ↦ rfl⟩⟩
  prop_of_mono f _ hM := by
    have := (isLSGProperty.{u, v} R_piece).preservesMonomorphisms_ι_of_isNormalEpiCategory
    have hMono : Mono ((isLSGProperty.{u, v} R_piece).ι.map f) :=
      (isLSGProperty.{u, v} R_piece).ι.map_mono f
    exact @ObjectProperty.IsClosedUnderSubobjects.prop_of_mono _ _
      (torSGRProperty.{u, v} R_piece) _ _ _ f.hom hMono hM
  prop_of_epi f _ hM := by
    have := (isLSGProperty.{u, v} R_piece).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have hEpi : Epi ((isLSGProperty.{u, v} R_piece).ι.map f) :=
      (isLSGProperty.{u, v} R_piece).ι.map_epi f
    exact @ObjectProperty.IsClosedUnderQuotients.prop_of_epi _ _
      (torSGRProperty.{u, v} R_piece) _ _ _ f.hom hEpi hM
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f; have := hS.epi_g
    have := (isLSGProperty.{u, v} R_piece).preservesMonomorphisms_ι_of_isNormalEpiCategory
    have := (isLSGProperty.{u, v} R_piece).preservesEpimorphisms_ι_of_isNormalMonoCategory
    let ι := (isLSGProperty.{u, v} R_piece).ι
    have hMonoF : Mono (ι.map S.f) := ι.map_mono S.f
    have hEpiG : Epi (ι.map S.g) := ι.map_epi S.g
    let K_lsg : LSGModCat.{u, v} R_piece :=
      ⟨sgrKer S.g.hom, ⟨(sgrKer S.g.hom).isSG, fun n m r hr x hx ↦
        S.X₂.property.2 n m r hr x.1 hx⟩⟩
    let kι : K_lsg ⟶ S.X₂ := ObjectProperty.homMk (sgrKerι S.g.hom)
    have hk_comp : kι ≫ S.g = 0 := ObjectProperty.hom_ext _ (sgrKerι_comp S.g.hom)
    have hkLim : Limits.IsLimit (Limits.KernelFork.ofι kι hk_comp) :=
      Limits.KernelFork.IsLimit.ofι kι hk_comp
        (fun g' hg' ↦ ObjectProperty.homMk ((isLimitSgrKer S.g.hom).lift
          (Limits.KernelFork.ofι g'.hom (congrArg (fun u ↦ u.hom) hg'))))
        (fun g' hg' ↦ ObjectProperty.hom_ext _ ((isLimitSgrKer S.g.hom).fac
          (Limits.KernelFork.ofι g'.hom (congrArg (fun u ↦ u.hom) hg'))
          Limits.WalkingParallelPair.zero))
        (fun g' hg' m hm ↦ ObjectProperty.hom_ext _ ((isLimitSgrKer S.g.hom).uniq
          (Limits.KernelFork.ofι g'.hom (congrArg (fun u ↦ u.hom) hg')) m.hom fun j ↦ by
            cases j with
            | zero => exact congrArg (fun u ↦ u.hom) hm
            | one =>
              change m.hom ≫ sgrKerι S.g.hom ≫ S.g.hom = g'.hom ≫ S.g.hom
              rw [sgrKerι_comp, Limits.comp_zero]
              exact (congrArg (fun u ↦ u.hom) hg').symm))
    let eKer := Limits.IsLimit.conePointUniqueUpToIso hS.exact.fIsKernel hkLim
    have hfac := Limits.IsLimit.conePointUniqueUpToIso_hom_comp hS.exact.fIsKernel hkLim
      Limits.WalkingParallelPair.zero
    have hker : LinearMap.ker S.g.hom.hom = LinearMap.range S.f.hom.hom := by
      ext x; refine ⟨fun hx ↦ ⟨eKer.inv.hom.hom ⟨x, hx⟩, ?_⟩, ?_⟩
      · have h1 := LinearMap.congr_fun
          (congrArg (fun u ↦ u.hom.hom) hfac) (eKer.inv.hom.hom ⟨x, hx⟩)
        have h2 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) eKer.inv_hom_id) ⟨x, hx⟩
        exact h1.symm.trans (congrArg Subtype.val h2)
      · rintro ⟨y, rfl⟩
        exact LinearMap.mem_ker.mpr
          (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) S.zero) y)
    let N := LinearMap.range S.f.hom.hom
    exact IsTorsionModule.of_submodule_quotient (N := N)
      (isTorsionModule_of_linearEquiv R_piece
        (LinearEquiv.ofInjective S.f.hom.hom
          (@sgrHom_injective_of_mono _ _ R_piece _ _ S.f.hom hMonoF)) h₁)
      (isTorsionModule_of_linearEquiv R_piece
        ((Submodule.quotEquivOfEq N (LinearMap.ker S.g.hom.hom) hker.symm).trans
          (S.g.hom.hom.quotKerEquivOfSurjective
            (@sgrHom_surjective_of_epi _ _ R_piece _ _ S.g.hom hEpiG))).symm h₃)

/-- An object `E` of `LSG-R` is *`T`-closed* if `E` is `T`-torsion-free and every morphism
`g : N ⟶ E` from a subobject `N ↪ M` in `LSG-R` with `M / N` `T`-torsion extends uniquely
to `M ⟶ E`. -/
def isClosedLSGProperty : ObjectProperty (LSGModCat.{u, v} R_piece) :=
  fun E ↦ IsTorsionFreeModule R_piece E.obj.carrier ∧
    ∀ (M N : LSGModCat.{u, v} R_piece) (ι : N ⟶ M) [Mono ι],
      IsTorsionModule R_piece (Limits.cokernel ι).obj.carrier →
        ∀ (g : N ⟶ E), ∃! h : M ⟶ E, ι ≫ h = g

/-- The full subcategory `𝒞-R` of `T`-closed localizable semi-graded `R`-modules. -/
abbrev ClosedLSGModCat := (isClosedLSGProperty.{u, v} R_piece).FullSubcategory

/-- The full inclusion functor `𝒞-R ⥤ LSG-R`. -/
def closedLSGInclusion : ClosedLSGModCat.{u, v} R_piece ⥤ LSGModCat.{u, v} R_piece :=
  (isClosedLSGProperty.{u, v} R_piece).ι

instance instFullClosedLSGInclusion : (closedLSGInclusion.{u, v} R_piece).Full where
  map_surjective f := ⟨ObjectProperty.homMk f, rfl⟩

instance instFaithfulClosedLSGInclusion : (closedLSGInclusion.{u, v} R_piece).Faithful where
  map_injective h := ObjectProperty.hom_ext _ h

theorem isClosedLSGProperty_def (E : LSGModCat.{u, v} R_piece) :
    isClosedLSGProperty.{u, v} R_piece E =
      (IsTorsionFreeModule R_piece E.obj.carrier ∧
        ∀ (M N : LSGModCat.{u, v} R_piece) (ι : N ⟶ M) [Mono ι],
          IsTorsionModule R_piece (Limits.cokernel ι).obj.carrier →
            ∀ (g : N ⟶ E), ∃! h : M ⟶ E, ι ≫ h = g) := rfl

@[simp, grind =]
theorem isClosedLSGProperty_iff (E : LSGModCat.{u, v} R_piece) :
    isClosedLSGProperty.{u, v} R_piece E ↔
      IsTorsionFreeModule R_piece E.obj.carrier ∧
        ∀ (M N : LSGModCat.{u, v} R_piece) (ι : N ⟶ M) [Mono ι],
          IsTorsionModule R_piece (Limits.cokernel ι).obj.carrier →
            ∀ (g : N ⟶ E), ∃! h : M ⟶ E, ι ≫ h = g := Iff.rfl

theorem linearMap_eq_zero_of_torsion_of_torsionFree {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsTorsionModule R_piece M) (hN : IsTorsionFreeModule R_piece N)
    (f : M →ₗ[R] N) : f = 0 := by
  rw [isTorsionModule_iff] at hM; rw [isTorsionFreeModule_iff] at hN
  exact LinearMap.ext fun x ↦ hN (f x) ((hM x).map f)

theorem isClosedLSGProperty_iff_torsionFree_and_extend (E : LSGModCat.{u, v} R_piece) :
    isClosedLSGProperty.{u, v} R_piece E ↔
      IsTorsionFreeModule R_piece E.obj.carrier ∧
        ∀ (M N : LSGModCat.{u, v} R_piece) (ι : N ⟶ M) [Mono ι],
          IsTorsionModule R_piece (Limits.cokernel ι).obj.carrier →
            ∀ (g : N ⟶ E), ∃ h : M ⟶ E, ι ≫ h = g := by
  refine ⟨fun ⟨hTF, hExt⟩ ↦ ⟨hTF, fun M N ι _ hC g ↦ (hExt M N ι hC g).exists⟩, ?_⟩
  rintro ⟨hTF, hExt⟩
  refine ⟨hTF, fun M N ι _ hC g ↦ ?_⟩
  obtain ⟨h, hh⟩ := hExt M N ι hC g
  refine ⟨h, hh, fun h' hh' ↦ ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨k, hk⟩ := Limits.CokernelCofork.IsColimit.desc' (Limits.cokernelIsCokernel ι)
    (h' - h) (by rw [Preadditive.comp_sub, hh', hh, sub_self])
  have hk0 : k = 0 := by
    ext x; exact LinearMap.congr_fun
      (linearMap_eq_zero_of_torsion_of_torsionFree R_piece hC hTF k.hom.hom) x
  rw [← hk, hk0, Limits.comp_zero]

instance instIsClosedUnderIsomorphismsIsClosedLSGProperty :
    (isClosedLSGProperty.{u, v} R_piece).IsClosedUnderIsomorphisms where
  of_iso e hE := by
    rw [isClosedLSGProperty_iff_torsionFree_and_extend] at hE ⊢
    refine ⟨?_, fun M N ι _ hC g ↦ ?_⟩
    · rw [isTorsionFreeModule_iff] at hE ⊢; intro x hx
      have h0 : e.inv.hom.hom x = 0 := hE.1 (e.inv.hom.hom x) (hx.map e.inv.hom.hom)
      have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) e.inv_hom_id) x
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        sgrHom_comp_hom, sgrHom_id_hom, LinearMap.comp_apply, LinearMap.id_apply,
        h0, map_zero] at h1
      exact h1.symm
    · obtain ⟨h, hh⟩ := hE.2 M N ι hC (g ≫ e.inv)
      exact ⟨h ≫ e.hom,
        by rw [← Category.assoc, hh, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- Canonical `R`-linear equivalence identifying the cokernel of a morphism `ι : N ⟶ M` in
`LSG-R` with the quotient module `M ⧸ LinearMap.range ι`. -/
noncomputable def lsgCokernelLinearEquiv {M N : LSGModCat.{u, v} R_piece} (ι : N ⟶ M) :
    (Limits.cokernel ι).obj.carrier ≃ₗ[R]
      (M.obj.carrier ⧸ LinearMap.range ι.hom.hom) := by
  let C_lsg : LSGModCat.{u, v} R_piece :=
    ⟨sgrCoker ι.hom, isLSGModule_sgrCoker R_piece ι.hom M.property⟩
  let πC : M ⟶ C_lsg := ObjectProperty.homMk (sgrCokerπ ι.hom)
  have hπ_comp : ι ≫ πC = 0 := ObjectProperty.hom_ext _ (comp_sgrCokerπ ι.hom)
  have hcColim : Limits.IsColimit (Limits.CokernelCofork.ofπ πC hπ_comp) :=
    Limits.CokernelCofork.IsColimit.ofπ πC hπ_comp
      (fun g' hg' ↦ ObjectProperty.homMk ((isColimitSgrCoker ι.hom).desc
        (Limits.CokernelCofork.ofπ g'.hom (congrArg (fun u ↦ u.hom) hg'))))
      (fun g' hg' ↦ ObjectProperty.hom_ext _ ((isColimitSgrCoker ι.hom).fac
        (Limits.CokernelCofork.ofπ g'.hom (congrArg (fun u ↦ u.hom) hg'))
        Limits.WalkingParallelPair.one))
      (fun g' hg' m hm ↦ ObjectProperty.hom_ext _ ((isColimitSgrCoker ι.hom).uniq
        (Limits.CokernelCofork.ofπ g'.hom (congrArg (fun u ↦ u.hom) hg')) m.hom fun j ↦ by
          cases j with
          | zero =>
            change ι.hom ≫ sgrCokerπ ι.hom ≫ m.hom = ι.hom ≫ g'.hom
            rw [← Category.assoc, comp_sgrCokerπ, Limits.zero_comp]
            exact (congrArg (fun u ↦ u.hom) hg').symm
          | one => exact congrArg (fun u ↦ u.hom) hm))
  let e := Limits.IsColimit.coconePointUniqueUpToIso (Limits.cokernelIsCokernel ι) hcColim
  exact
    { toFun := e.hom.hom.hom, invFun := e.inv.hom.hom
      left_inv := fun x ↦ LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) e.hom_inv_id) x
      right_inv := fun y ↦ LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) e.inv_hom_id) y
      map_add' := e.hom.hom.hom.map_add, map_smul' := e.hom.hom.hom.map_smul }

omit [DirectSum.Decomposition R_piece] in
theorem isHomogeneousLinearMap_of_bijective_inverse
    {M N : SGRModCat.{u, v} R_piece} (f : M.carrier →ₗ[R] N.carrier)
    (hf_hom : IsHomogeneousLinearMap M.piece N.piece f)
    (hf_bij : Function.Bijective f) (g : N.carrier →ₗ[R] M.carrier)
    (hfg : ∀ y : N.carrier, f (g y) = y) :
    IsHomogeneousLinearMap N.piece M.piece g := by
  intro n y hy
  have hdec : f (DirectSum.decompose M.piece (g y) n : M.carrier) = f (g y) := by
    rw [hf_hom.apply_decompose, hfg y, DirectSum.decompose_of_mem_same N.piece hy]
  rw [← hf_bij.1 hdec]; exact (DirectSum.decompose M.piece (g y) n).2

end SerreAndClosed

/-! ### 2. Gabriel's quotient equivalence `LSG-R / τ ≃ 𝒞-R` (`main.tex` lines 341–350) -/

section GabrielLocalization

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

/-- The canonical map `Φ_M ∘ mkQ : M →ₗ[R] Q(M)` is homogeneous for any `LSG` module `M`. -/
theorem isHomogeneousLinearMap_goldmanQuotientHom {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} (hM : IsLSGModule R_piece M_piece) :
    IsHomogeneousLinearMap M_piece (goldmanQuotientPiece R_piece M_piece)
      (goldmanQuotientHom R_piece M) :=
  (isHomogeneousLinearMap_goldmanQuotientMk R_piece hM).comp
    (isHomogeneousLinearMap_mkQ M_piece _)

/-- Goldman's module of quotients `Q(M)` as an object of `LSG-R`. -/
noncomputable def quotientModuleLSGObj (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) (M : LSGModCat.{u, max u v} R_piece) :
    LSGModCat.{u, max u v} R_piece :=
  ⟨{ carrier := GoldmanQuotient R_piece M.obj.carrier
     piece := goldmanQuotientPiece R_piece M.obj.piece
     decomp := goldmanQuotientDecomposition R_piece hR hSchem M.property
     isSG := (isLSGModule_goldmanQuotient R_piece hR hSchem M.property).1 },
   isLSGModule_goldmanQuotient R_piece hR hSchem M.property⟩

/-- `Q(M)` is `T`-closed in `LSG-R` (`main.tex`, line 346). -/
theorem isClosedLSG_quotientModuleLSGObj (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) (M : LSGModCat.{u, max u v} R_piece) :
    isClosedLSGProperty.{u, max u v} R_piece (quotientModuleLSGObj R_piece hR hSchem M) := by
  let _ := hSchem.isNoetherianRing
  have := (isLSGProperty.{u, max u v} R_piece).preservesMonomorphisms_ι_of_isNormalEpiCategory
  rw [isClosedLSGProperty_iff_torsionFree_and_extend]
  refine ⟨isTorsionFreeModule_goldmanQuotient R_piece M.obj.carrier, ?_⟩
  intro X Y ι _ hCoker g
  have hMono : Mono ((isLSGProperty.{u, max u v} R_piece).ι.map ι) :=
    (isLSGProperty.{u, max u v} R_piece).ι.map_mono ι
  let N' := LinearMap.range ι.hom.hom
  let e := LinearEquiv.ofInjective ι.hom.hom
    (@sgrHom_injective_of_mono _ _ R_piece _ _ ι.hom hMono)
  have hTors : IsTorsionModule R_piece (X.obj.carrier ⧸ N') :=
    isTorsionModule_of_linearEquiv R_piece (lsgCokernelLinearEquiv R_piece ι) hCoker
  have he_hom := isHomogeneousLinearMap_of_bijective_inverse R_piece (M := Y.obj)
    (N := sgrSubmodule X.obj ι.hom.isHomogeneous.isHomogeneous_range)
    e.toLinearMap (fun k y hy ↦ ι.hom.isHomogeneous k y hy) e.bijective
    e.symm.toLinearMap fun z ↦ e.apply_symm_apply z
  obtain ⟨h, ⟨hh_hom, hh_ext⟩, _⟩ :=
    isTClosedLSG_goldmanQuotient R_piece hR hSchem M.property X.property N' hTors
      (g.hom.hom.comp e.symm.toLinearMap) (g.hom.isHomogeneous.comp he_hom)
  refine ⟨ObjectProperty.homMk ⟨h, hh_hom⟩, ?_⟩
  ext y
  exact (hh_ext ⟨ι.hom.hom y, y, rfl⟩).trans (congrArg g.hom.hom (e.symm_apply_apply y))

/-- Goldman's module of quotients `Q(M)` as an object of `𝒞-R` (`main.tex`, line 346). -/
noncomputable def quotientModuleObj (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) (M : LSGModCat.{u, max u v} R_piece) :
    ClosedLSGModCat.{u, max u v} R_piece :=
  ⟨quotientModuleLSGObj R_piece hR hSchem M, isClosedLSG_quotientModuleLSGObj R_piece hR hSchem M⟩

/-- Canonical unit morphism `M ⟶ Q(M)` in `LSG-R`. -/
noncomputable def quotientModuleUnitHom (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) (M : LSGModCat.{u, max u v} R_piece) :
    M ⟶ quotientModuleLSGObj R_piece hR hSchem M :=
  ObjectProperty.homMk
    ⟨goldmanQuotientHom R_piece M.obj.carrier,
     isHomogeneousLinearMap_goldmanQuotientHom R_piece M.property⟩

theorem quotientModuleUnitHom_injective_of_torsionFree
    (hR : IsSemiGradedRing R_piece) (hSchem : IsSchematicRing R_piece)
    (M : LSGModCat.{u, max u v} R_piece) (hTF : IsTorsionFreeModule R_piece M.obj.carrier) :
    Function.Injective (quotientModuleUnitHom R_piece hR hSchem M).hom.hom := by
  let _ := hSchem.isNoetherianRing
  have hmkQ : Function.Injective (Submodule.mkQ (torsionSubmodule R_piece M.obj.carrier)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; exact hTF
  exact (goldmanQuotientMk_injective R_piece M.obj.carrier).comp hmkQ

theorem quotientModuleUnitHom_mono_of_torsionFree
    (hR : IsSemiGradedRing R_piece) (hSchem : IsSchematicRing R_piece)
    (M : LSGModCat.{u, max u v} R_piece) (hTF : IsTorsionFreeModule R_piece M.obj.carrier) :
    Mono (quotientModuleUnitHom R_piece hR hSchem M) where
  right_cancellation {_} _ _ hfg := by
    ext x; exact quotientModuleUnitHom_injective_of_torsionFree R_piece hR hSchem M hTF
      (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hfg) x)

theorem isTorsionModule_cokernel_quotientModuleUnitHom
    (hR : IsSemiGradedRing R_piece) (hSchem : IsSchematicRing R_piece)
    (M : LSGModCat.{u, max u v} R_piece) :
    IsTorsionModule R_piece
      (Limits.cokernel (quotientModuleUnitHom R_piece hR hSchem M)).obj.carrier := by
  let _ := hSchem.isNoetherianRing
  have hRng : LinearMap.range (quotientModuleUnitHom R_piece hR hSchem M).hom.hom =
      LinearMap.range (goldmanQuotientMk R_piece M.obj.carrier) :=
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  exact isTorsionModule_of_linearEquiv R_piece
    ((lsgCokernelLinearEquiv R_piece (quotientModuleUnitHom R_piece hR hSchem M)).trans
      (@Submodule.quotEquivOfEq R (GoldmanQuotient R_piece M.obj.carrier) _
        (instAddCommGroupGoldmanQuotient R_piece) (instModuleGoldmanQuotient R_piece)
        _ _ hRng)).symm
    (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier)

/-- Functorial action of Goldman's module of quotients `Q(-)` on morphisms in `LSG-R`. -/
noncomputable def quotientModuleMapSpec (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M N : LSGModCat.{u, max u v} R_piece} (f : M ⟶ N) :
    {h : GoldmanQuotient R_piece M.obj.carrier →ₗ[R] GoldmanQuotient R_piece N.obj.carrier //
      IsHomogeneousLinearMap (goldmanQuotientPiece R_piece M.obj.piece)
        (goldmanQuotientPiece R_piece N.obj.piece) h ∧
      ∀ x : M.obj.carrier,
        h (goldmanQuotientHom R_piece M.obj.carrier x) =
          goldmanQuotientHom R_piece N.obj.carrier (f.hom.hom x)} := by
  let _ := hSchem.isNoetherianRing
  let _ : DirectSum.Decomposition (goldmanQuotientPiece R_piece M.obj.piece) :=
    goldmanQuotientDecomposition R_piece hR hSchem M.property
  let _ : DirectSum.Decomposition
      (quotientPiece M.obj.piece (torsionSubmodule R_piece M.obj.carrier)) :=
    quotientDecomposition M.obj.piece
      (isSemiGradedSubmodule_torsionSubmodule hR hSchem M.property)
  let fBar := Submodule.mapQ (torsionSubmodule R_piece M.obj.carrier)
    (torsionSubmodule R_piece N.obj.carrier) f.hom.hom
    (Submodule.map_le_iff_le_comap.mp (torsionSubmodule_map_le f.hom.hom))
  let ΦM := goldmanQuotientMk R_piece M.obj.carrier
  let ΦN := goldmanQuotientMk R_piece N.obj.carrier
  let eM := LinearEquiv.ofInjective ΦM (goldmanQuotientMk_injective R_piece M.obj.carrier)
  let QM_sgr : SGRModCat.{u, max u v} R_piece :=
    { carrier := GoldmanQuotient R_piece M.obj.carrier
      piece := goldmanQuotientPiece R_piece M.obj.piece
      decomp := goldmanQuotientDecomposition R_piece hR hSchem M.property
      isSG := (isLSGModule_goldmanQuotient R_piece hR hSchem M.property).1 }
  have heM_hom := isHomogeneousLinearMap_of_bijective_inverse R_piece
    (M := sgrQuotient M.obj (isSemiGradedSubmodule_torsionSubmodule hR hSchem M.property))
    (N := sgrSubmodule QM_sgr
      (isHomogeneousLinearMap_goldmanQuotientMk R_piece M.property).isHomogeneous_range)
    eM.toLinearMap
    (fun k y hy ↦ isHomogeneousLinearMap_goldmanQuotientMk R_piece M.property k y hy)
    eM.bijective eM.symm.toLinearMap fun z ↦ eM.apply_symm_apply z
  have hfBar_hom : IsHomogeneousLinearMap
      (quotientPiece M.obj.piece (torsionSubmodule R_piece M.obj.carrier))
      (quotientPiece N.obj.piece (torsionSubmodule R_piece N.obj.carrier)) fBar := by
    rintro k _ ⟨x, hx, rfl⟩; exact ⟨f.hom.hom x, f.hom.isHomogeneous k x hx, rfl⟩
  let g0 := (ΦN.comp fBar).comp eM.symm.toLinearMap
  have hg0_hom :=
    ((isHomogeneousLinearMap_goldmanQuotientMk R_piece N.property).comp hfBar_hom).comp heM_hom
  have hTorsM : @IsTorsionModule R _ R_piece _
      (GoldmanQuotient R_piece M.obj.carrier ⧸ LinearMap.range ΦM)
      (@Submodule.Quotient.addCommGroup R (GoldmanQuotient R_piece M.obj.carrier) _
        (instAddCommGroupGoldmanQuotient R_piece) (instModuleGoldmanQuotient R_piece)
        (LinearMap.range ΦM))
      (@Submodule.Quotient.module R (GoldmanQuotient R_piece M.obj.carrier) _
        (instAddCommGroupGoldmanQuotient R_piece) (instModuleGoldmanQuotient R_piece)
        (LinearMap.range ΦM)) :=
    isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier
  let ex := @isTClosedLSG_goldmanQuotient R _ R_piece _ hR hSchem
    N.obj.carrier _ _ N.obj.piece _ N.property
    (GoldmanQuotient R_piece M.obj.carrier)
    (instAddCommGroupGoldmanQuotient R_piece) (instModuleGoldmanQuotient R_piece)
    (goldmanQuotientPiece R_piece M.obj.piece)
    (isLSGModule_goldmanQuotient R_piece hR hSchem M.property)
    (LinearMap.range ΦM) hTorsM g0 hg0_hom
  refine ⟨Classical.choose ex, (Classical.choose_spec ex).1.1, fun x ↦ ?_⟩
  have h1 := (Classical.choose_spec ex).1.2 ⟨ΦM (Submodule.mkQ _ x), Submodule.mkQ _ x, rfl⟩
  have he : eM.symm ⟨ΦM (Submodule.mkQ _ x), Submodule.mkQ _ x, rfl⟩ = Submodule.mkQ _ x :=
    eM.symm_apply_apply (Submodule.mkQ _ x)
  change Classical.choose ex (ΦM (Submodule.mkQ _ x)) = ΦN (Submodule.mkQ _ (f.hom.hom x))
  rw [h1]
  change ΦN (fBar (eM.symm ⟨ΦM (Submodule.mkQ _ x), Submodule.mkQ _ x, rfl⟩)) = _
  rw [he]
  rfl

/-- Action of the localization functor `Q : LSG-R ⥤ 𝒞-R` on morphisms. -/
noncomputable def quotientModuleMap (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M N : LSGModCat.{u, max u v} R_piece} (f : M ⟶ N) :
    quotientModuleObj R_piece hR hSchem M ⟶ quotientModuleObj R_piece hR hSchem N :=
  let s := quotientModuleMapSpec R_piece hR hSchem f
  ObjectProperty.homMk ⟨s.1, s.2.1⟩

theorem quotientModuleUnitHom_naturality (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M N : LSGModCat.{u, max u v} R_piece} (f : M ⟶ N) :
    quotientModuleUnitHom R_piece hR hSchem M ≫
        (closedLSGInclusion R_piece).map (quotientModuleMap R_piece hR hSchem f) =
      f ≫ quotientModuleUnitHom R_piece hR hSchem N := by
  ext x; exact (quotientModuleMapSpec R_piece hR hSchem f).2.2 x

/-- The module-of-quotients functor `Q : LSG-R ⥤ 𝒞-R` (`main.tex`, line 345). -/
noncomputable def quotientModuleFunctor (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    LSGModCat.{u, max u v} R_piece ⥤ ClosedLSGModCat.{u, max u v} R_piece where
  obj M := quotientModuleObj R_piece hR hSchem M
  map f := quotientModuleMap R_piece hR hSchem f
  map_id M := by
    let _ := hSchem.isNoetherianRing; ext x
    exact LinearMap.congr_fun (goldmanQuotient_unique R_piece M.obj.carrier
      (LinearMap.range (goldmanQuotientMk R_piece M.obj.carrier))
      (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier)
      (g₁ := (quotientModuleMap R_piece hR hSchem (𝟙 M)).hom.hom.hom) (g₂ := LinearMap.id) (by
        rintro ⟨_, y, rfl⟩; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
        exact LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem (𝟙 M))) m)) x
  map_comp {M N P} f g := by
    let _ := hSchem.isNoetherianRing; ext x
    exact LinearMap.congr_fun (goldmanQuotient_unique R_piece P.obj.carrier
      (LinearMap.range (goldmanQuotientMk R_piece M.obj.carrier))
      (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier)
      (g₁ := (quotientModuleMap R_piece hR hSchem (f ≫ g)).hom.hom.hom)
      (g₂ := (quotientModuleMap R_piece hR hSchem f ≫
        quotientModuleMap R_piece hR hSchem g).hom.hom.hom) (by
        rintro ⟨_, y, rfl⟩; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
        have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem (f ≫ g))) m
        have h2 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem f)) m
        have h3 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem g)) (f.hom.hom m)
        exact h1.trans (h3.symm.trans
          (congrArg ((quotientModuleMap R_piece hR hSchem g).hom.hom.hom) h2.symm)))) x

instance instAddCommGroupClosedLSGHom (E₁ E₂ : ClosedLSGModCat.{u, max u v} R_piece) :
    AddCommGroup (E₁ ⟶ E₂) where
  zero := ObjectProperty.homMk 0
  add f g := ObjectProperty.homMk (f.hom + g.hom)
  neg f := ObjectProperty.homMk (-f.hom)
  sub f g := ObjectProperty.homMk (f.hom - g.hom)
  nsmul n f := ObjectProperty.homMk (n • f.hom)
  zsmul n f := ObjectProperty.homMk (n • f.hom)
  add_assoc _ _ _ := ObjectProperty.hom_ext _ (add_assoc _ _ _)
  zero_add _ := ObjectProperty.hom_ext _ (zero_add _)
  add_zero _ := ObjectProperty.hom_ext _ (add_zero _)
  nsmul_zero _ := ObjectProperty.hom_ext _ (zero_nsmul _)
  nsmul_succ _ _ := ObjectProperty.hom_ext _ (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ObjectProperty.hom_ext _ (sub_eq_add_neg _ _)
  zsmul_zero' _ := ObjectProperty.hom_ext _ (zero_zsmul _)
  zsmul_succ' _ _ := ObjectProperty.hom_ext _ (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ObjectProperty.hom_ext _ (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ObjectProperty.hom_ext _ (neg_add_cancel _)
  add_comm _ _ := ObjectProperty.hom_ext _ (add_comm _ _)

instance instPreadditiveClosedLSGModCat :
    Preadditive (ClosedLSGModCat.{u, max u v} R_piece) where
  add_comp _ _ _ _ _ _ := ObjectProperty.hom_ext _ (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := ObjectProperty.hom_ext _ (Preadditive.comp_add _ _ _ _ _ _)

instance instAdditiveQuotientModuleFunctor (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    (quotientModuleFunctor R_piece hR hSchem).Additive where
  map_add {M N} {f g} := by
    let _ := hSchem.isNoetherianRing; ext x
    exact LinearMap.congr_fun (goldmanQuotient_unique R_piece N.obj.carrier
      (LinearMap.range (goldmanQuotientMk R_piece M.obj.carrier))
      (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier)
      (g₁ := ((quotientModuleFunctor R_piece hR hSchem).map (f + g)).hom.hom.hom)
      (g₂ := ((quotientModuleFunctor R_piece hR hSchem).map f +
        (quotientModuleFunctor R_piece hR hSchem).map g).hom.hom.hom) (by
        rintro ⟨_, y, rfl⟩; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
        have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem (f + g))) m
        have h2 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem f)) m
        have h3 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
          (quotientModuleUnitHom_naturality R_piece hR hSchem g)) m
        exact h1.trans ((map_add (goldmanQuotientHom R_piece N.obj.carrier) _ _).trans
          (congrArg₂ (· + ·) h2.symm h3.symm)))) x

/-- The adjunction `Q ⊣ ι` between `quotientModuleFunctor : LSG-R ⥤ 𝒞-R` and
`closedLSGInclusion : 𝒞-R ⥤ LSG-R` (`main.tex`, line 343). -/
noncomputable def adjQuotientInclusion (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    quotientModuleFunctor R_piece hR hSchem ⊣ closedLSGInclusion.{u, max u v} R_piece :=
  let η : 𝟭 (LSGModCat.{u, max u v} R_piece) ⟶
      quotientModuleFunctor R_piece hR hSchem ⋙ closedLSGInclusion.{u, max u v} R_piece :=
    { app := fun M ↦ quotientModuleUnitHom R_piece hR hSchem M
      naturality := fun _ _ f ↦ (quotientModuleUnitHom_naturality R_piece hR hSchem f).symm }
  let εApp : ∀ E : ClosedLSGModCat.{u, max u v} R_piece,
      (closedLSGInclusion.{u, max u v} R_piece ⋙
        quotientModuleFunctor R_piece hR hSchem).obj E ⟶
        (𝟭 (ClosedLSGModCat.{u, max u v} R_piece)).obj E := fun E ↦
    have := quotientModuleUnitHom_mono_of_torsionFree R_piece hR hSchem E.obj E.property.1
    ObjectProperty.homMk (Classical.choose
      (E.property.2 (quotientModuleLSGObj R_piece hR hSchem E.obj) E.obj
        (quotientModuleUnitHom R_piece hR hSchem E.obj)
        (isTorsionModule_cokernel_quotientModuleUnitHom R_piece hR hSchem E.obj) (𝟙 E.obj)))
  have hεSpec : ∀ E : ClosedLSGModCat.{u, max u v} R_piece,
      quotientModuleUnitHom R_piece hR hSchem E.obj ≫ (εApp E).hom = 𝟙 E.obj := fun E ↦
    have := quotientModuleUnitHom_mono_of_torsionFree R_piece hR hSchem E.obj E.property.1
    (Classical.choose_spec
      (E.property.2 (quotientModuleLSGObj R_piece hR hSchem E.obj) E.obj
        (quotientModuleUnitHom R_piece hR hSchem E.obj)
        (isTorsionModule_cokernel_quotientModuleUnitHom R_piece hR hSchem E.obj) (𝟙 E.obj))).1
  { unit := η
    counit :=
      { app := εApp
        naturality := fun E₁ E₂ g ↦ by
          have := quotientModuleUnitHom_mono_of_torsionFree R_piece hR hSchem E₁.obj E₁.property.1
          ext1
          refine (E₂.property.2 (quotientModuleLSGObj R_piece hR hSchem E₁.obj) E₁.obj
            (quotientModuleUnitHom R_piece hR hSchem E₁.obj)
            (isTorsionModule_cokernel_quotientModuleUnitHom R_piece hR hSchem E₁.obj)
            g.hom).unique ?_ ?_
          · dsimp only [ObjectProperty.FullSubcategory.comp_hom, Functor.comp_map]
            have h1 : (quotientModuleUnitHom R_piece hR hSchem E₁.obj ≫
                ((quotientModuleFunctor R_piece hR hSchem).map
                  ((closedLSGInclusion R_piece).map g)).hom) ≫ (εApp E₂).hom =
                (g.hom ≫ quotientModuleUnitHom R_piece hR hSchem E₂.obj) ≫ (εApp E₂).hom :=
              congrArg (· ≫ (εApp E₂).hom)
                (quotientModuleUnitHom_naturality R_piece hR hSchem g.hom)
            exact (Category.assoc _ _ _).symm.trans (h1.trans
              ((Category.assoc _ _ _).trans
                ((congrArg (g.hom ≫ ·) (hεSpec E₂)).trans (Category.comp_id _))))
          · dsimp only [ObjectProperty.FullSubcategory.comp_hom, Functor.id_map]
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ g.hom) (hεSpec E₁)).trans (Category.id_comp _)) }
    left_triangle_components := fun M ↦ by
      let _ := hSchem.isNoetherianRing
      let QM := quotientModuleObj R_piece hR hSchem M
      ext1; ext x
      exact LinearMap.congr_fun (goldmanQuotient_unique R_piece M.obj.carrier
        (LinearMap.range (goldmanQuotientMk R_piece M.obj.carrier))
        (isTorsionModule_quotient_range_goldmanQuotientMk R_piece M.obj.carrier)
        (g₁ := (((quotientModuleFunctor R_piece hR hSchem).map (η.app M) ≫
          εApp ((quotientModuleFunctor R_piece hR hSchem).obj M)).hom).hom.hom)
        (g₂ := LinearMap.id) (by
          rintro ⟨_, y, rfl⟩; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
          have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
            (quotientModuleUnitHom_naturality R_piece hR hSchem
              (quotientModuleUnitHom R_piece hR hSchem M))) m
          have h2 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) (hεSpec QM))
            (goldmanQuotientHom R_piece M.obj.carrier m)
          exact (congrArg ((εApp QM).hom.hom.hom) h1).trans h2)) x
    right_triangle_components := fun E ↦ hεSpec E }

/-- Natural isomorphism `ι ⋙ Q ≅ 𝟭 (𝒞-R)` since `ι` is fully faithful. -/
noncomputable def closedInclCompQuotientIso (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    closedLSGInclusion.{u, max u v} R_piece ⋙ quotientModuleFunctor R_piece hR hSchem ≅
      𝟭 (ClosedLSGModCat.{u, max u v} R_piece) :=
  let adj := adjQuotientInclusion R_piece hR hSchem
  { hom := adj.counit
    inv :=
      { app := fun E ↦ ObjectProperty.homMk (quotientModuleUnitHom R_piece hR hSchem E.obj)
        naturality := fun _ _ g ↦ ObjectProperty.hom_ext _
          (quotientModuleUnitHom_naturality R_piece hR hSchem g.hom).symm }
    hom_inv_id := by
      ext E : 2
      have := quotientModuleUnitHom_mono_of_torsionFree R_piece hR hSchem E.obj E.property.1
      ext1
      refine ((quotientModuleObj R_piece hR hSchem E.obj).property.2
        (quotientModuleLSGObj R_piece hR hSchem E.obj) E.obj
        (quotientModuleUnitHom R_piece hR hSchem E.obj)
        (isTorsionModule_cokernel_quotientModuleUnitHom R_piece hR hSchem E.obj)
        (quotientModuleUnitHom R_piece hR hSchem E.obj)).unique ?_ (Category.comp_id _)
      dsimp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ quotientModuleUnitHom R_piece hR hSchem E.obj)
            (adj.right_triangle_components E)).trans
          (Category.id_comp _))
    inv_hom_id := by
      apply NatTrans.ext; funext E; apply ObjectProperty.hom_ext
      exact (adjQuotientInclusion R_piece hR hSchem).right_triangle_components E }

theorem isLocal_closedLSG_eq_isoModSerre (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    let _ := hSchem.isNoetherianRing
    ObjectProperty.isLocal
        (· ∈ Set.range (closedLSGInclusion.{u, max u v} R_piece).obj) =
      (torLSGProperty.{u, max u v} R_piece).isoModSerre := by
  let _ := hSchem.isNoetherianRing
  have := (isLSGProperty.{u, max u v} R_piece).preservesMonomorphisms_ι_of_isNormalEpiCategory
  ext X Y f
  constructor
  · intro hf
    have hIso : IsIso ((quotientModuleFunctor R_piece hR hSchem).map f) :=
      (ObjectProperty.isLocal_iff_isIso_map (adjQuotientInclusion R_piece hR hSchem) f).mp hf
    let isoF := asIso ((quotientModuleFunctor R_piece hR hSchem).map f)
    refine ⟨?_, ?_⟩
    · rw [ObjectProperty.monoModSerre_iff, torLSGProperty_iff, isTorsionModule_iff]; intro x
      let ιK := Limits.kernel.ι f
      have hMono : Mono ((isLSGProperty.{u, max u v} R_piece).ι.map ιK) :=
        (isLSGProperty.{u, max u v} R_piece).ι.map_mono ιK
      have hιK_inj := @sgrHom_injective_of_mono _ _ R_piece _ _ ιK.hom hMono
      have hfx : f.hom.hom (ιK.hom.hom x) = 0 :=
        LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) (Limits.kernel.condition f)) x
      have hnat := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
        (quotientModuleUnitHom_naturality R_piece hR hSchem f)) (ιK.hom.hom x)
      have hQf0 : isoF.hom.hom.hom.hom
          (goldmanQuotientHom R_piece X.obj.carrier (ιK.hom.hom x)) = 0 :=
        hnat.trans ((congrArg (goldmanQuotientHom R_piece Y.obj.carrier) hfx).trans (map_zero _))
      have h0 : goldmanQuotientHom R_piece X.obj.carrier (ιK.hom.hom x) = 0 := by
        have hinv := congrArg isoF.inv.hom.hom.hom hQf0
        rw [map_zero] at hinv
        have hid := LinearMap.congr_fun
          (congrArg (fun u ↦ u.hom.hom.hom) isoF.hom_inv_id)
          (goldmanQuotientHom R_piece X.obj.carrier (ιK.hom.hom x))
        exact hid.symm.trans hinv
      have hιx_tors : IsTorsionElement R_piece (ιK.hom.hom x) :=
        (Submodule.Quotient.mk_eq_zero _).mp
          (goldmanQuotientMk_injective R_piece _ (h0.trans (map_zero _).symm))
      obtain ⟨k, t, hkt⟩ := hιx_tors
      refine ⟨k, t, fun a ha ↦ hιK_inj ?_⟩
      rw [map_smul, map_zero]
      exact hkt a ha
    · rw [ObjectProperty.epiModSerre_iff, torLSGProperty_iff, isTorsionModule_iff]; intro y
      let πC := Limits.cokernel.π f
      have hEpi : Epi ((isLSGProperty.{u, max u v} R_piece).ι.map πC) :=
        (isLSGProperty.{u, max u v}
          R_piece).preservesEpimorphisms_ι_of_isNormalMonoCategory.preserves πC
      obtain ⟨y₀, rfl⟩ := @sgrHom_surjective_of_epi _ _ R_piece _ _ πC.hom hEpi y
      let ξ := isoF.inv.hom.hom.hom (goldmanQuotientHom R_piece Y.obj.carrier y₀)
      have hξ : isoF.hom.hom.hom.hom ξ = goldmanQuotientHom R_piece Y.obj.carrier y₀ :=
        LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom.hom) isoF.inv_hom_id)
          (goldmanQuotientHom R_piece Y.obj.carrier y₀)
      have hnat := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom)
        (quotientModuleUnitHom_naturality R_piece hR hSchem πC)) y₀
      have hcomp0 : ((quotientModuleFunctor R_piece hR hSchem).map (f ≫ πC)).hom.hom.hom ξ = 0 := by
        rw [Limits.cokernel.condition, Functor.map_zero]; rfl
      have hcomp : ((quotientModuleFunctor R_piece hR hSchem).map πC).hom.hom.hom
          (isoF.hom.hom.hom.hom ξ) =
          ((quotientModuleFunctor R_piece hR hSchem).map (f ≫ πC)).hom.hom.hom ξ := by
        rw [Functor.map_comp]; rfl
      have h0 : goldmanQuotientHom R_piece (Limits.cokernel f).obj.carrier (πC.hom.hom y₀) = 0 :=
        hnat.symm.trans ((congrArg
          ((quotientModuleFunctor R_piece hR hSchem).map πC).hom.hom.hom hξ.symm).trans
          (hcomp.trans hcomp0))
      exact (Submodule.Quotient.mk_eq_zero _).mp
        (goldmanQuotientMk_injective R_piece _ (h0.trans (map_zero _).symm))
  · rintro ⟨hKer, hCoker⟩ _ ⟨E, rfl⟩
    let e := Abelian.factorThruImage f
    let m := Abelian.image.ι f
    have hfm : f = e ≫ m := (Abelian.image.fac f).symm
    have hRng : LinearMap.range m.hom.hom = LinearMap.range f.hom.hom := by
      have heEpi : Epi ((isLSGProperty.{u, max u v} R_piece).ι.map e) :=
        (isLSGProperty.{u, max u v}
          R_piece).preservesEpimorphisms_ι_of_isNormalMonoCategory.preserves e
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := @sgrHom_surjective_of_epi _ _ R_piece _ _ e.hom heEpi z
        exact ⟨x, LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hfm) x⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e.hom.hom x, (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hfm) x).symm⟩
    have hCoker_m : IsTorsionModule R_piece (Limits.cokernel m).obj.carrier :=
      isTorsionModule_of_linearEquiv R_piece
        ((lsgCokernelLinearEquiv R_piece m).trans
          ((Submodule.quotEquivOfEq _ _ hRng).trans (lsgCokernelLinearEquiv R_piece f).symm)).symm
        hCoker
    have hKer_e : IsTorsionModule R_piece (Limits.kernel e).obj.carrier :=
      (torLSGProperty.{u, max u v} R_piece).prop_of_iso
        ((Limits.kernel.mapIso f (e ≫ m) (Iso.refl X) (Iso.refl Y) (by simp [hfm])).trans
          (Limits.kernelCompMono e m)) hKer
    have hm_bij : Function.Bijective (fun g : Y ⟶ E.obj ↦ m ≫ g) :=
      ⟨fun g₁ g₂ heq ↦ (E.property.2 Y _ m hCoker_m (m ≫ g₁)).unique rfl heq.symm,
       fun g ↦ (E.property.2 Y _ m hCoker_m g).exists⟩
    have he_bij : Function.Bijective (fun g : Abelian.image f ⟶ E.obj ↦ e ≫ g) := by
      refine ⟨fun _ _ heq ↦ (cancel_epi e).mp heq, fun g ↦ ?_⟩
      have h0 : Limits.kernel.ι e ≫ g = 0 := by
        ext x; exact LinearMap.congr_fun
          (linearMap_eq_zero_of_torsion_of_torsionFree R_piece hKer_e E.property.1
            (Limits.kernel.ι e ≫ g).hom.hom) x
      obtain ⟨g', hg'⟩ := Limits.CokernelCofork.IsColimit.desc'
        (Abelian.epiIsCokernelOfKernel
          (Limits.KernelFork.ofι (Limits.kernel.ι e) (Limits.kernel.condition e))
          (Limits.kernelIsKernel e)) g h0
      exact ⟨g', hg'⟩
    have hcomp : (fun g : Y ⟶ E.obj ↦ f ≫ g) =
        (fun g : Abelian.image f ⟶ E.obj ↦ e ≫ g) ∘ (fun g : Y ⟶ E.obj ↦ m ≫ g) := by
      ext g; simp [hfm, Category.assoc]
    exact hcomp ▸ he_bij.comp hm_bij

/-- Gabriel's localization theorem (`main.tex`, line 343): `Q : LSG-R ⥤ 𝒞-R` is a localization
functor with respect to the Serre subcategory `τ = TOR-R ∩ LSG-R`. -/
theorem isLocalization_quotientModuleFunctor (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    let _ := hSchem.isNoetherianRing
    (quotientModuleFunctor R_piece hR hSchem).IsLocalization
      (torLSGProperty.{u, max u v} R_piece).isoModSerre := by
  intro _
  rw [← isLocal_closedLSG_eq_isoModSerre R_piece hR hSchem]
  exact ObjectProperty.isLocalization_isLocal (adjQuotientInclusion R_piece hR hSchem)

/-- The quotient category `𝒞-R` of `T`-closed `LSG` modules over a schematic semi-graded ring `R`
is an abelian category (`main.tex`, line 343). -/
@[instance_reducible]
noncomputable def abelianClosedLSGModCat (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    Abelian (ClosedLSGModCat.{u, max u v} R_piece) :=
  let _ := hSchem.isNoetherianRing
  have := isLocalization_quotientModuleFunctor R_piece hR hSchem
  ObjectProperty.SerreClassLocalization.abelian
    (quotientModuleFunctor R_piece hR hSchem) (torLSGProperty.{u, max u v} R_piece)

/-- The kernel of `Q : LSG-R ⥤ 𝒞-R` is the Serre subcategory `τ = TOR-R ∩ LSG-R`. -/
theorem kernel_quotientModuleFunctor (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    let _ := hSchem.isNoetherianRing
    let _ := abelianClosedLSGModCat.{u, v} R_piece hR hSchem
    (quotientModuleFunctor.{u, v} R_piece hR hSchem).kernel =
      torLSGProperty.{u, max u v} R_piece := by
  let _ := hSchem.isNoetherianRing; let _ := abelianClosedLSGModCat.{u, v} R_piece hR hSchem
  have := isLocalization_quotientModuleFunctor.{u, v} R_piece hR hSchem
  ext M
  exact ObjectProperty.SerreClassLocalization.isZero_obj_iff
    (quotientModuleFunctor.{u, v} R_piece hR hSchem) (torLSGProperty.{u, max u v} R_piece) M

/-- Gabriel's quotient equivalence `LSG-R / τ ≌ 𝒞-R` (`main.tex`, line 343). -/
noncomputable def gabrielQuotientEquivalence (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) :
    let _ := hSchem.isNoetherianRing
    (torLSGProperty.{u, max u v} R_piece).isoModSerre.Localization ≌
      ClosedLSGModCat.{u, max u v} R_piece :=
  let _ := hSchem.isNoetherianRing
  have hLoc := isLocalization_quotientModuleFunctor R_piece hR hSchem
  have := hLoc.isEquivalence
  (Localization.Construction.lift
    (quotientModuleFunctor R_piece hR hSchem) hLoc.inverts).asEquivalence

/-- Equivalence between `T`-closedness in `LSG-R` and `T`-closedness in `Mod-R` for an `LSG`
module over a schematic semi-graded ring (`main.tex`, Section 3, line 398). -/
theorem isClosedLSGProperty_iff_isTClosedMod (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) (E : LSGModCat.{u, max u v} R_piece) :
    isClosedLSGProperty.{u, max u v} R_piece E ↔
      IsTClosedMod.{max u v} R_piece E.obj.carrier := by
  let _ := hSchem.isNoetherianRing
  let _ := E.obj.addCommGroup
  let _ := E.obj.module
  rw [isTClosedMod_iff_torsionFree_and_isTInjectiveMod]
  constructor
  · intro hE
    let ε := (closedInclCompQuotientIso R_piece hR hSchem).app ⟨E, hE⟩
    refine ⟨hE.1, fun M _ _ N hTors f ↦ ?_⟩
    obtain ⟨g, hg⟩ := @isTInjectiveMod_goldmanQuotient R _ R_piece _ hSchem.isNoetherianRing
      E.obj.carrier E.obj.addCommGroup E.obj.module
      M _ _ N hTors (ε.inv.hom.hom.hom.comp f)
    refine ⟨ε.hom.hom.hom.hom.comp g, fun x ↦ ?_⟩
    exact (congrArg ε.hom.hom.hom.hom (hg x)).trans
      (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom.hom) ε.inv_hom_id) (f x))
  · rintro ⟨hTF, hInj⟩
    let ΦE := goldmanQuotientHom R_piece E.obj.carrier
    have hΦ_inj := quotientModuleUnitHom_injective_of_torsionFree R_piece hR hSchem E hTF
    let e := LinearEquiv.ofInjective ΦE hΦ_inj
    have hTors : IsTorsionModule R_piece
        (GoldmanQuotient R_piece E.obj.carrier ⧸ LinearMap.range ΦE) :=
      isTorsionModule_of_linearEquiv R_piece
        (lsgCokernelLinearEquiv R_piece (quotientModuleUnitHom R_piece hR hSchem E))
        (isTorsionModule_cokernel_quotientModuleUnitHom R_piece hR hSchem E)
    obtain ⟨ψ, hψ⟩ := hInj (GoldmanQuotient R_piece E.obj.carrier)
      (LinearMap.range ΦE) hTors e.symm.toLinearMap
    have hψΦ : ∀ x : E.obj.carrier, ψ (ΦE x) = x := fun x ↦
      (hψ ⟨ΦE x, x, rfl⟩).trans (e.symm_apply_apply x)
    have hΦψ : ∀ ξ : GoldmanQuotient R_piece E.obj.carrier, ΦE (ψ ξ) = ξ := fun ξ ↦
      LinearMap.congr_fun (goldmanQuotient_unique R_piece E.obj.carrier (LinearMap.range ΦE) hTors
        (g₁ := ΦE.comp ψ) (g₂ := LinearMap.id)
        (by rintro ⟨_, x, rfl⟩; exact congrArg ΦE (hψΦ x))) ξ
    have hψ_hom := isHomogeneousLinearMap_of_bijective_inverse R_piece
      (M := E.obj) (N := (quotientModuleObj R_piece hR hSchem E).obj.obj)
      ΦE (isHomogeneousLinearMap_goldmanQuotientHom R_piece E.property)
      ⟨hΦ_inj, fun ξ ↦ ⟨ψ ξ, hΦψ ξ⟩⟩ ψ hΦψ
    let iso : E ≅ (quotientModuleObj R_piece hR hSchem E).obj :=
      { hom := ObjectProperty.homMk
          ⟨ΦE, isHomogeneousLinearMap_goldmanQuotientHom R_piece E.property⟩
        inv := ObjectProperty.homMk ⟨ψ, hψ_hom⟩
        hom_inv_id := by ext x; exact hψΦ x
        inv_hom_id := by ext ξ; exact hΦψ ξ }
    exact (isClosedLSGProperty.{u, max u v} R_piece).prop_of_iso iso.symm
      (quotientModuleObj R_piece hR hSchem E).property

end GabrielLocalization

/-! ### 3. Compatibility of `T`-closedness with exceptional pullback -/

section ExceptionalPullbackClosed

variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]

theorem image_tailTwoSidedIdeal_pow_mk' {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) (t n : ℕ) :
    let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
      quotientRingDecomposition R_piece hJ
    J.ringCon.mk' '' (((tailTwoSidedIdeal R_piece t) ^ n : TwoSidedIdeal R) : Set R) =
      (((tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n :
        TwoSidedIdeal J.ringCon.Quotient) : Set J.ringCon.Quotient) := by
  intro _
  have htail := image_tailTwoSidedIdeal_mk' R_piece (J := J) t
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, TwoSidedIdeal.one_eq_top, TwoSidedIdeal.one_eq_top]
    exact Set.image_univ_of_surjective J.ringCon.mk'_surjective
  | succ k ih =>
    rw [pow_succ, pow_succ]
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine TwoSidedIdeal.mul_induction_on hz
        (fun u hu v hv ↦ ?_) (by simp)
        (fun _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun _ h1 ↦ by rw [map_neg]; exact neg_mem h1)
      rw [map_mul]
      refine TwoSidedIdeal.mul_mem_mul ?_ ?_
      · rw [← SetLike.mem_coe, ← ih]; exact ⟨u, hu, rfl⟩
      · rw [← SetLike.mem_coe, ← htail]; exact ⟨v, hv, rfl⟩
    · intro z hz
      refine TwoSidedIdeal.mul_induction_on hz
        (fun u hu v hv ↦ ?_) ⟨0, zero_mem _, map_zero _⟩
        (fun _ _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦
          ⟨x + y, add_mem hx hy, by rw [map_add, hxe, hye]⟩)
        (fun _ ⟨x, hx, hxe⟩ ↦ ⟨-x, neg_mem hx, by rw [map_neg, hxe]⟩)
      rw [← SetLike.mem_coe, ← ih] at hu; rcases hu with ⟨x, hx, rfl⟩
      rw [← SetLike.mem_coe, ← htail] at hv; rcases hv with ⟨y, hy, rfl⟩
      exact ⟨x * y, TwoSidedIdeal.mul_mem_mul hx hy, map_mul _ _ _⟩

theorem isTorsionModule_of_quotientRing_torsion {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) {M : Type*} [AddCommGroup M]
    [Module J.ringCon.Quotient M]
    (hTors : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hJ) M _ _) :
    let _ := Module.compHom M J.ringCon.mk'
    IsTorsionModule R_piece M := by
  let _ := Module.compHom M J.ringCon.mk'
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hJ
  rw [isTorsionModule_iff] at hTors ⊢; intro m; rcases hTors m with ⟨n, t, hm⟩
  refine ⟨n, t, fun a ha ↦ hm (J.ringCon.mk' a) ?_⟩
  rw [← SetLike.mem_coe, ← image_tailTwoSidedIdeal_pow_mk' R_piece hJ t n]; exact ⟨a, ha, rfl⟩

theorem isTorsionFreeModule_of_quotientRing_torsionFree {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) {M : Type*} [AddCommGroup M]
    [Module J.ringCon.Quotient M]
    (hTF : @IsTorsionFreeModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hJ) M _ _) :
    let _ := Module.compHom M J.ringCon.mk'
    IsTorsionFreeModule R_piece M := by
  let _ := Module.compHom M J.ringCon.mk'
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hJ
  rw [isTorsionFreeModule_iff] at hTF ⊢; intro m ⟨n, t, hm⟩
  refine hTF m ⟨n, t, fun a_bar ha_bar ↦ ?_⟩
  rw [← SetLike.mem_coe, ← image_tailTwoSidedIdeal_pow_mk' R_piece hJ t n] at ha_bar
  rcases ha_bar with ⟨a, ha, rfl⟩; exact hm a ha

theorem isTorsionModule_cokernel_pushforward_map {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J)
    {M N : LSGModCat.{u, v} (quotientRingPiece R_piece J)} (ι : N ⟶ M)
    (hCoker : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hJ) (Limits.cokernel ι).obj.carrier _ _) :
    IsTorsionModule R_piece
      (Limits.cokernel ((pushforwardLSG.{u, v} R_piece hJ).map ι)).obj.carrier := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hJ
  have hQ : @IsTorsionModule J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hJ)
      (M.obj.carrier ⧸ LinearMap.range ι.hom.hom) _ _ :=
    @isTorsionModule_of_linearEquiv J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hJ) _ _ _ _ _ _
      (lsgCokernelLinearEquiv (quotientRingPiece R_piece J) ι) hCoker
  exact isTorsionModule_of_linearEquiv R_piece
    (lsgCokernelLinearEquiv R_piece ((pushforwardLSG.{u, v} R_piece hJ).map ι)).symm
    (isTorsionModule_of_quotientRing_torsion R_piece hJ hQ)

/-- If `E` is an object in `𝒞-R` and `J` is a compatible semi-graded two-sided ideal of `R`,
then `f^!(E)` is an object in `𝒞-(R/J)` (`main.tex`, lines 364–371). -/
theorem isClosedLSG_exceptionalPullback {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J)
    (E : ClosedLSGModCat.{u, v} R_piece) :
    @isClosedLSGProperty J.ringCon.Quotient _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal)
      ((exceptionalPullbackLSG.{u, v} R_piece hCompat).obj E.obj) := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.isSemiGradedIdeal
  let fStar := pushforwardLSG.{u, v} R_piece hCompat.isSemiGradedIdeal
  let adj := adjPushforwardExceptionalLSG.{u, v} R_piece hCompat
  rw [isClosedLSGProperty_iff_torsionFree_and_extend]
  refine ⟨?_, ?_⟩
  · rw [isTorsionFreeModule_iff]; intro x ⟨n, t, hx⟩; apply Subtype.ext
    have hE := E.property.1; rw [isTorsionFreeModule_iff] at hE
    refine hE x.1 ⟨n, t, fun a ha ↦ ?_⟩
    have ha' : J.ringCon.mk' a ∈ (tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ n := by
      rw [← SetLike.mem_coe,
        ← image_tailTwoSidedIdeal_pow_mk' R_piece hCompat.isSemiGradedIdeal t n]
      exact ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (hx (J.ringCon.mk' a) ha')
  · intro M N ι _ hCoker g
    have hMonoι : Mono ((isLSGProperty.{u, v} (quotientRingPiece R_piece J)).ι.map ι) :=
      (isLSGProperty.{u, v}
        (quotientRingPiece R_piece J)).preservesMonomorphisms_ι_of_isNormalEpiCategory.preserves ι
    have : Mono (fStar.map ι) :=
      lsg_mono_of_injective R_piece (fStar.map ι)
        (@sgrHom_injective_of_mono _ _ (quotientRingPiece R_piece J) _ _ ι.hom hMonoι)
    have hCoker' :=
      isTorsionModule_cokernel_pushforward_map R_piece hCompat.isSemiGradedIdeal ι hCoker
    obtain ⟨h, hh⟩ := (E.property.2 (fStar.obj M) (fStar.obj N) (fStar.map ι) hCoker'
      (fStar.map g ≫ adj.counit.app E.obj)).exists
    refine ⟨adj.homEquiv M E.obj h, ?_⟩
    apply (adj.homEquiv N E.obj).symm.injective
    rw [← adj.homEquiv_naturality_left, hh, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]

end ExceptionalPullbackClosed

end Papers.arxiv_2401_15631
