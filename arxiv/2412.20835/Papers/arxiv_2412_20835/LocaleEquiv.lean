module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20835.CoverLocale
public import Papers.arxiv_2412_20835.Locales

/-!
# Equivalence of Proper Regular Locales and Proper Strongly Complete Cover Spaces

This module establishes the duality equivalence between the category of proper regular locales and
the category of proper strongly complete cover spaces, together with the induced cover equivalence
between the Euclidean real line `ℝ` and the space of points of the localic reals
`LocalicRealLocale` and the resulting bijection between localic real-valued maps on a proper
locale and real-valued cover maps on its point space, proved under standard Lean axioms.

Given a strongly regular cover space `X`, we construct the point-evaluation map
`coverLocaleUnit : X → LocalePoint (CoverLocale X)` sending `x` to the completely prime filter of
opens of `CoverLocale X` containing `[U]` for some cover neighborhood `U` of `x`. We prove that
`CoverLocale X` is always a proper locale, and when `X` is a proper precover space, that
`coverLocaleUnit` is a weakly dense cover embedding identifying `LocalePoint (CoverLocale X)` with
`StrongCoverCompletion X` (and directly with `X` when `X` is strongly complete). Combining this
essential surjectivity witness with full faithfulness of the point functor yields the categorical
equivalence `properRegLocaleEquivProperStrongComplCov` and the locale isomorphism
`CoverLocale (LocalePoint M) ≅ M` for proper regular locales `M`.

## Main declarations

- `Papers.«arxiv-2412.20835».localePointCoverEquivOfIso`,
  `Papers.«arxiv-2412.20835».IsProperLocale.of_iso`: functorial precover equivalences on locale
  points and properness transport along locale isomorphisms.
- `Papers.«arxiv-2412.20835».coverLocaleUnit`,
  `Papers.«arxiv-2412.20835».instIsProperLocaleCoverLocale`,
  `Papers.«arxiv-2412.20835».isCoverMap_coverLocaleUnit`,
  `Papers.«arxiv-2412.20835».isCoverWeaklyDenseRange_coverLocaleUnit`,
  `Papers.«arxiv-2412.20835».isCoverEmbedding_coverLocaleUnit`,
  `Papers.«arxiv-2412.20835».isWeaklyDenseCoverEmbedding_coverLocaleUnit`: the unit map
  $\eta_X : X \to P(L(X))$, properness of $L(X)$, and the weakly dense cover embedding properties
  of $\eta_X$.
- `Papers.«arxiv-2412.20835».strongCompletionCoverEquivLocalePointCoverLocale`,
  `Papers.«arxiv-2412.20835».coverLocaleUnitEquiv`: cover equivalences $C(X) \simeq P(L(X))$ and,
  for proper strongly complete cover spaces, $\eta_X : X \simeq P(L(X))$.
- `Papers.«arxiv-2412.20835».coverLocalePointIso`,
  `Papers.«arxiv-2412.20835».instEssSurjProperRegLocaleToProperStrongComplCov`,
  `Papers.«arxiv-2412.20835».instIsEquivalenceProperRegLocaleToProperStrongComplCov`,
  `Papers.«arxiv-2412.20835».properStrongComplCovToProperRegLocale`,
  `Papers.«arxiv-2412.20835».properRegLocaleEquivProperStrongComplCov`: the counit locale
  isomorphism $L(P(M)) \cong M$ and the categorical equivalence between proper regular locales and
  proper strongly complete cover spaces.
- `Papers.«arxiv-2412.20835».instIsProperLocaleLocalicRealLocale`,
  `Papers.«arxiv-2412.20835».realCoverEquivLocalePointLocalicReal`,
  `Papers.«arxiv-2412.20835».realCovCatIsoLocalePointLocalicReal`,
  `Papers.«arxiv-2412.20835».localeHomToLocalicRealEquivCoverMap`: properness of $\mathbb{R}_l$,
  the cover isomorphism $\mathbb{R} \simeq P(\mathbb{R}_l)$, and the bijection
  $\mathbf{Loc}(M, \mathbb{R}_l) \simeq \mathbf{Cov}(P(M), \mathbb{R})$ for proper locales $M$.

## Source correspondence

Corresponds to the culmination of Section 7 (`\label{sec:locales}`, lines 1797–1867) and the
localic-point corollary in Section 8 (`\label{sec:reals}`, lines 2021–2030) of `cover-spaces.tex`
in `arXiv:2412.20835v1`:
- Equivalence between proper regular locales and proper strongly complete cover spaces
  (`\label{thm:locale-equiv}`): lines 1797–1866.
- Cover isomorphism $\mathbb{R} \simeq P(\mathbb{R}_l)$ and the induced bijection between localic
  maps $M \to \mathbb{R}_l$ and cover maps $P(M) \to \mathbb{R}$ for proper locales $M$:
  lines 2021–2030.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Filter Opposite Order Set Topology

universe u v w

/-! ### Locale isomorphism transport and cover-equivalence combinators -/

/-- Precover equivalence `CoverEquiv (LocalePoint M) (LocalePoint N)` induced on point spaces by
an isomorphism `e : M ≅ N` in `Locale`. -/
def localePointCoverEquivOfIso {M N : Locale.{u}} (e : M ≅ N) :
    CoverEquiv (LocalePoint M) (LocalePoint N) where
  toFun := localePointMap e.hom
  invFun := localePointMap e.inv
  left_inv F := by rw [← localePointMap_comp_apply, e.hom_inv_id, localePointMap_id_apply]
  right_inv G := by rw [← localePointMap_comp_apply, e.inv_hom_id, localePointMap_id_apply]
  isCoverMap_toFun := isCoverMap_localePointMap e.hom
  isCoverMap_invFun := isCoverMap_localePointMap e.inv

/-- Forward coercion of `localePointCoverEquivOfIso e` is `localePointMap e.hom`. -/
theorem coe_localePointCoverEquivOfIso {M N : Locale.{u}} (e : M ≅ N) :
    ⇑(localePointCoverEquivOfIso e) = localePointMap e.hom := by rfl

/-- Pointwise forward evaluation of `localePointCoverEquivOfIso`. -/
@[simp] theorem localePointCoverEquivOfIso_apply {M N : Locale.{u}} (e : M ≅ N)
    (F : LocalePoint M) : localePointCoverEquivOfIso e F = localePointMap e.hom F := by rfl

/-- Symmetric `CoverEquiv` of `localePointCoverEquivOfIso e` equals
`localePointCoverEquivOfIso e.symm`. -/
@[simp] theorem localePointCoverEquivOfIso_symm {M N : Locale.{u}} (e : M ≅ N) :
    (localePointCoverEquivOfIso e).symm = localePointCoverEquivOfIso e.symm := by rfl

/-- Bundled forward `CoverMap` of `localePointCoverEquivOfIso e`. -/
@[simp] theorem toCoverMap_localePointCoverEquivOfIso {M N : Locale.{u}} (e : M ≅ N) :
    (localePointCoverEquivOfIso e).toCoverMap = localePointCoverMap e.hom :=
  CoverMap.ext fun F ↦ (localePointCoverMap_apply e.hom F).symm

/-- `localePointCoverEquivOfIso` sends the identity locale isomorphism to `CoverEquiv.refl`. -/
@[simp] theorem localePointCoverEquivOfIso_refl (M : Locale.{u}) :
    localePointCoverEquivOfIso (Iso.refl M) = CoverEquiv.refl (LocalePoint M) := by
  refine CoverEquiv.ext fun F ↦ ?_
  change localePointMap (𝟙 M) F = F
  exact localePointMap_id_apply M F

/-- `localePointCoverEquivOfIso` sends composition of locale isomorphisms to
`CoverEquiv.trans`. -/
theorem localePointCoverEquivOfIso_trans {M N K : Locale.{u}} (e₁ : M ≅ N) (e₂ : N ≅ K) :
    localePointCoverEquivOfIso (e₁ ≪≫ e₂) =
      (localePointCoverEquivOfIso e₁).trans (localePointCoverEquivOfIso e₂) := by
  refine CoverEquiv.ext fun F ↦ ?_
  change localePointMap (e₁.hom ≫ e₂.hom) F = localePointMap e₂.hom (localePointMap e₁.hom F)
  exact localePointMap_comp_apply e₁.hom e₂.hom F

/-- Transport `IsProperLocale` along an isomorphism `e : M ≅ N` in `Locale`. -/
theorem IsProperLocale.of_iso {M N : Locale.{u}} [IsProperLocale M] (e : M ≅ N) :
    IsProperLocale N := by
  rw [isProperLocale_iff_forall_localeEpsUpper_eq_empty]
  intro a ha
  have hempty : localeEpsUpper (localeFrameHom e.hom a) = ∅ := by
    rw [← preimage_localePointMap_localeEpsUpper, ha, preimage_empty]
  have hbot : localeFrameHom e.hom a = ⊥ := eq_bot_of_localeEpsUpper_eq_empty hempty
  calc
    a = localeFrameHom (𝟙 N) a := (localeFrameHom_id_apply N a).symm
    _ = localeFrameHom (e.inv ≫ e.hom) a := by rw [e.inv_hom_id]
    _ = localeFrameHom e.inv (localeFrameHom e.hom a) := localeFrameHom_comp_apply e.inv e.hom a
    _ = localeFrameHom e.inv ⊥ := by rw [hbot]
    _ = ⊥ := map_bot (localeFrameHom e.inv)

/-- Invariance of `IsProperLocale` under locale isomorphism. -/
theorem isProperLocale_iff_of_iso {M N : Locale.{u}} (e : M ≅ N) :
    IsProperLocale M ↔ IsProperLocale N :=
  ⟨fun _ ↦ IsProperLocale.of_iso e, fun _ ↦ IsProperLocale.of_iso e.symm⟩

/-- Bijection between bundled `CoverMap X Y` and `CoverMap X Z` induced by postcomposition with a
precover equivalence `e : CoverEquiv Y Z`. -/
def CoverEquiv.postcompCoverMapEquiv (X : Type w) [PrecoverSpace X] {Y : Type u} {Z : Type v}
    [PrecoverSpace Y] [PrecoverSpace Z] (e : CoverEquiv Y Z) :
    CoverMap X Y ≃ CoverMap X Z where
  toFun f := e.toCoverMap.comp f
  invFun g := e.symm.toCoverMap.comp g
  left_inv f := CoverMap.ext fun x ↦ e.symm_apply_apply (f x)
  right_inv g := CoverMap.ext fun x ↦ e.apply_symm_apply (g x)

/-- Forward evaluation of `CoverEquiv.postcompCoverMapEquiv`. -/
@[simp] theorem CoverEquiv.postcompCoverMapEquiv_apply {X : Type w} [PrecoverSpace X]
    {Y : Type u} {Z : Type v} [PrecoverSpace Y] [PrecoverSpace Z] (e : CoverEquiv Y Z)
    (f : CoverMap X Y) : e.postcompCoverMapEquiv X f = e.toCoverMap.comp f := by rfl

/-- Inverse evaluation of `CoverEquiv.postcompCoverMapEquiv`. -/
@[simp] theorem CoverEquiv.postcompCoverMapEquiv_symm_apply {X : Type w} [PrecoverSpace X]
    {Y : Type u} {Z : Type v} [PrecoverSpace Y] [PrecoverSpace Z] (e : CoverEquiv Y Z)
    (g : CoverMap X Z) : (e.postcompCoverMapEquiv X).symm g = e.symm.toCoverMap.comp g := by rfl

/-- Promote a `CoverEquiv` between proper strongly complete cover spaces in the same universe to
an isomorphism in `ProperStrongComplCovCat`. -/
def CoverEquiv.toProperStrongComplCovCatIso {X Y : Type u}
    [CoverSpace X] [IsProperPrecover X] [IsStronglyCompleteCover X]
    [CoverSpace Y] [IsProperPrecover Y] [IsStronglyCompleteCover Y] (e : CoverEquiv X Y) :
    ProperStrongComplCovCat.of X ≅ ProperStrongComplCovCat.of Y where
  hom := ObjectProperty.homMk (CovCat.ofHom e.toCoverMap)
  inv := ObjectProperty.homMk (CovCat.ofHom e.symm.toCoverMap)
  hom_inv_id := by apply ObjectProperty.hom_ext; exact CovCat.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := by apply ObjectProperty.hom_ext; exact CovCat.ext fun y ↦ e.apply_symm_apply y

/-- Every weakly dense cover embedding `f : X → Y` between strongly complete cover spaces is a
`CoverEquiv` with forward map `f` and inverse obtained via `weaklyDenseLift`. -/
noncomputable def IsWeaklyDenseCoverEmbedding.coverEquiv {X : Type u} {Y : Type v}
    [CoverSpace X] [IsStronglyCompleteCover X] [CoverSpace Y] [IsStronglyCompleteCover Y]
    {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) : CoverEquiv X Y where
  toFun := f
  invFun := weaklyDenseLift hf (isCoverMap_id X).isStronglyCauchyMap
  left_inv x := weaklyDenseLift_comp_apply hf (isCoverMap_id X).isStronglyCauchyMap x
  right_inv y := congrFun
    ((hf.isStronglyCauchyMap.comp
      (isStronglyCauchyMap_weaklyDenseLift hf (isCoverMap_id X).isStronglyCauchyMap)).isCauchyMap
      |>.eq_of_comp_isCoverWeaklyDenseRange hf.isCoverWeaklyDenseRange (isCauchyMap_id Y)
        (funext fun x ↦
          congrArg f (weaklyDenseLift_comp_apply hf (isCoverMap_id X).isStronglyCauchyMap x))) y
  isCoverMap_toFun := hf.isCoverMap
  isCoverMap_invFun := (isCoverMap_id X).weaklyDenseLift hf

/-- Forward function of `IsWeaklyDenseCoverEmbedding.coverEquiv` is `f`. -/
@[simp] theorem IsWeaklyDenseCoverEmbedding.coe_coverEquiv {X : Type u} {Y : Type v}
    [CoverSpace X] [IsStronglyCompleteCover X] [CoverSpace Y] [IsStronglyCompleteCover Y]
    {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) : ⇑hf.coverEquiv = f := by rfl

/-! ### The point-evaluation unit $\eta_X : X \to P(L(X))$ and properness of $L(X)$ -/

private theorem coverLocale_eq_sSup_principal {X : Type u} [PrecoverSpace X]
    (C : CoverLocale X) :
    C = sSup ((fun U : Set X ↦ (coverLocalePrincipal U : CoverLocale X)) ''
      {U : Set X | (coverLocalePrincipal U : CoverLocale X) ≤ C}) := by
  let I : PrecoverLocaleFrame X := C
  change I = sSup (coverLocalePrincipal '' {U : Set X | coverLocalePrincipal U ≤ I})
  refine le_antisymm ?_ (sSup_le ?_)
  · conv_lhs => rw [eq_biSup_coverLocalePrincipal I]
    exact iSup₂_le fun U hUI ↦ le_sSup (mem_image_of_mem _ (coverLocalePrincipal_le_iff.mpr hUI))
  · rintro _ ⟨U, hUI, rfl⟩
    exact hUI

/-- Two points of `CoverLocale Y` are equal if and only if they contain the same principal opens
`[U]`. -/
theorem localePoint_coverLocale_ext {Y : Type u} [PrecoverSpace Y]
    {F G : LocalePoint (CoverLocale Y)}
    (h : ∀ U : Set Y,
      (coverLocalePrincipal U : CoverLocale Y) ∈ F ↔
        (coverLocalePrincipal U : CoverLocale Y) ∈ G) :
    F = G := by
  refine LocalePoint.ext fun C ↦ ?_
  have hmp : ∀ {H₁ H₂ : LocalePoint (CoverLocale Y)},
      (∀ U : Set Y,
        (coverLocalePrincipal U : CoverLocale Y) ∈ H₁ →
          (coverLocalePrincipal U : CoverLocale Y) ∈ H₂) →
      C ∈ H₁ → C ∈ H₂ := by
    intro H₁ H₂ hH hC
    obtain ⟨_, ⟨U, hUC, rfl⟩, hUH₁⟩ :=
      H₁.exists_mem_of_sSup_mem (coverLocale_eq_sSup_principal C ▸ hC)
    exact H₂.mem_of_le (hH U hUH₁) hUC
  exact ⟨hmp (fun U ↦ (h U).mp), hmp (fun U ↦ (h U).mpr)⟩

section CoverLocaleUnit
variable {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]

/-- Point-evaluation unit $\eta_X : X \to P(L(X))$ sending `x : X` to the completely prime filter
`{C : PrecoverLocaleFrame X | ∃ U : Set X, IsCoverNhds x U ∧ coverLocalePrincipal U ≤ C}`. -/
def coverLocaleUnit (x : X) : LocalePoint (CoverLocale X) :=
  LocalePoint.ofSet
    {C : PrecoverLocaleFrame X | ∃ U : Set X, IsCoverNhds x U ∧ coverLocalePrincipal U ≤ C} <| by
    rw [Order.isCompletelyPrimeFilter_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Set.univ, IsCoverNhds.univ x, le_top⟩
    · rintro ⟨U, hU, hle⟩
      have hleI : coverLocalePrincipal U ≤ (⊥ : PrecoverLocaleFrame X) := hle
      have hle' : coverLocalePrincipal U ≤ ⨆ _ : PUnit.{1}, coverLocalePrincipal (∅ : Set X) := by
        rw [iSup_const, coverLocalePrincipal_empty]
        exact hleI
      obtain ⟨_, hmem⟩ := exists_isCoverNhds_of_le_iSup_coverLocalePrincipal hU hle'
      exact hmem.mem
    · rintro C₁ C₂ ⟨U₁, hU₁, hle₁⟩ ⟨U₂, hU₂, hle₂⟩
      refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_⟩
      rw [coverLocalePrincipal_inter]
      exact inf_le_inf hle₁ hle₂
    · rintro C₁ C₂ ⟨U, hU, hle⟩ h₁₂
      exact ⟨U, hU, hle.trans h₁₂⟩
    · rintro T ⟨U, hU, hle⟩
      let S : Set (Set X) := {V : Set X | ∃ C ∈ T, (coverLocalePrincipal V : CoverLocale X) ≤ C}
      have hleI : coverLocalePrincipal U ≤ (sSup T : PrecoverLocaleFrame X) := hle
      have hTS : (sSup T : PrecoverLocaleFrame X) ≤ ⨆ V ∈ S, coverLocalePrincipal V := by
        refine sSup_le fun C hCT ↦ ?_
        let I : PrecoverLocaleFrame X := C
        change I ≤ ⨆ V ∈ S, coverLocalePrincipal V
        rw [eq_biSup_coverLocalePrincipal I]
        exact iSup₂_le fun V hVC ↦
          le_iSup₂_of_le V ⟨C, hCT, coverLocalePrincipal_le_iff.mpr hVC⟩ le_rfl
      obtain ⟨V, ⟨C, hCT, hVC⟩, hVx⟩ :=
        exists_isCoverNhds_of_le_biSup_coverLocalePrincipal hU (hleI.trans hTS)
      exact ⟨C, hCT, V, hVx, hVC⟩

/-- Underlying set of opens in `coverLocaleUnit x`. -/
theorem coe_coverLocaleUnit (x : X) :
    (coverLocaleUnit x : Set (CoverLocale X)) =
      {C : PrecoverLocaleFrame X | ∃ U : Set X, IsCoverNhds x U ∧ coverLocalePrincipal U ≤ C} :=
  LocalePoint.coe_ofSet _ _

/-- Unapplied definitional formula for `coverLocaleUnit` via `LocalePoint.ofSet`. -/
theorem coverLocaleUnit_def (x : X) :
    (coverLocaleUnit x : Set (CoverLocale X)) =
      {C : PrecoverLocaleFrame X | ∃ U : Set X, IsCoverNhds x U ∧ coverLocalePrincipal U ≤ C} :=
  coe_coverLocaleUnit x

/-- Membership characterization for `coverLocaleUnit x`: an open `C` of `CoverLocale X` belongs to
`coverLocaleUnit x` iff `[U] ≤ C` for some cover neighborhood `U` of `x`. -/
@[simp, grind =] theorem mem_coverLocaleUnit_iff {x : X} {C : CoverLocale X} :
    C ∈ coverLocaleUnit x ↔
      ∃ U : Set X, IsCoverNhds x U ∧ (coverLocalePrincipal U : CoverLocale X) ≤ C :=
  LocalePoint.mem_ofSet _

/-- Ideal-membership form of `mem_coverLocaleUnit_iff`: `C ∈ coverLocaleUnit x` iff `C` contains a
cover neighborhood of `x`. -/
theorem mem_coverLocaleUnit_iff_exists_mem {x : X} {C : PrecoverLocaleFrame X} :
    (C : CoverLocale X) ∈ coverLocaleUnit x ↔ ∃ U ∈ C, IsCoverNhds x U :=
  (mem_coverLocaleUnit_iff (x := x) (C := C)).trans
    ⟨fun ⟨U, hU, hle⟩ ↦ ⟨U, coverLocalePrincipal_le_iff.mp hle, hU⟩,
      fun ⟨U, hUC, hU⟩ ↦ ⟨U, hU, coverLocalePrincipal_le_iff.mpr hUC⟩⟩

/-- A principal open `[U]` belongs to `coverLocaleUnit x` if and only if `U` is a cover
neighborhood of `x`. -/
@[simp] theorem coverLocalePrincipal_mem_coverLocaleUnit_iff {x : X} {U : Set X} :
    (coverLocalePrincipal U : CoverLocale X) ∈ coverLocaleUnit x ↔ IsCoverNhds x U := by
  refine ⟨fun h ↦ ?_, fun hU ↦ mem_coverLocaleUnit_iff.mpr ⟨U, hU, le_rfl⟩⟩
  obtain ⟨V, hV, hle⟩ := mem_coverLocaleUnit_iff.mp h
  have hleI : coverLocalePrincipal V ≤ coverLocalePrincipal U := hle
  have hle' : coverLocalePrincipal V ≤ ⨆ _ : PUnit.{1}, coverLocalePrincipal U := by
    rw [iSup_const]
    exact hleI
  obtain ⟨_, hUx⟩ := exists_isCoverNhds_of_le_iSup_coverLocalePrincipal hV hle'
  exact hUx

/-- Preimage of the basic localic open `localeEpsUpper (coverLocalePrincipal U)` along
`coverLocaleUnit` is `coverInterior U`. -/
@[simp] theorem preimage_coverLocaleUnit_localeEpsUpper_principal (U : Set X) :
    coverLocaleUnit ⁻¹' localeEpsUpper (coverLocalePrincipal U : CoverLocale X) =
      coverInterior U := by
  ext x
  exact ((mem_localeEpsUpper_iff (M := CoverLocale X)).trans
    coverLocalePrincipal_mem_coverLocaleUnit_iff).trans mem_coverInterior_iff.symm

/-- Naturality of `coverLocaleUnit` with respect to any cover map `f : X → Y` between strongly
regular cover spaces in the same universe. -/
theorem localePointMap_coverLocaleFrameHom_coverLocaleUnit {Y : Type u}
    [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f) (x : X) :
    localePointMap
      (localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y) hf.coverLocaleFrameHom)
      (coverLocaleUnit x) = coverLocaleUnit (f x) := by
  let g : CoverLocale X ⟶ CoverLocale Y :=
    localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y) hf.coverLocaleFrameHom
  have hprin : ∀ U : Set Y,
      (coverLocalePrincipal U : CoverLocale Y) ∈ localePointMap g (coverLocaleUnit x) ↔
        IsCoverNhds (f x) U := by
    intro U
    have hmem₁ : (coverLocalePrincipal U : CoverLocale Y) ∈ localePointMap g (coverLocaleUnit x) ↔
        localeFrameHom g (coverLocalePrincipal U : CoverLocale Y) ∈ coverLocaleUnit x :=
      mem_localePointMap_iff
    have hfg : localeFrameHom g (coverLocalePrincipal U : CoverLocale Y) =
        (hf.coverLocaleFrameHom (coverLocalePrincipal U) : CoverLocale X) :=
      DFunLike.congr_fun
        (localeFrameHom_localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y)
          hf.coverLocaleFrameHom) (coverLocalePrincipal U)
    rw [hmem₁, hfg, hf.coverLocaleFrameHom_principal]
    refine ⟨fun h ↦ ?_, fun hU ↦ ?_⟩
    · have hS : sSup ((fun V : Set Y ↦ (coverLocalePrincipal (f ⁻¹' V) : CoverLocale X)) ''
          {V : Set Y | CoverStronglyRatherBelow V U}) ∈ coverLocaleUnit x := by
        refine (coverLocaleUnit x).mem_of_le h ?_
        change (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U),
            coverLocalePrincipal (f ⁻¹' V)) ≤
          sSup ((fun V : Set Y ↦ coverLocalePrincipal (f ⁻¹' V)) ''
            {V : Set Y | CoverStronglyRatherBelow V U})
        exact iSup₂_le fun V hVU ↦ le_sSup (mem_image_of_mem _ hVU)
      obtain ⟨_, ⟨V, hVU, rfl⟩, hVmem⟩ := (coverLocaleUnit x).exists_mem_of_sSup_mem hS
      have hfxV : f x ∈ V := (coverLocalePrincipal_mem_coverLocaleUnit_iff.mp hVmem).mem
      rw [isCoverNhds_def]
      exact hVU.coverRatherBelow.mono_left (singleton_subset_iff.mpr hfxV)
    · obtain ⟨V, hfxV, hVU⟩ := hU.exists_coverStronglyRatherBelow
      have hVmem : (coverLocalePrincipal (f ⁻¹' V) : CoverLocale X) ∈ coverLocaleUnit x :=
        coverLocalePrincipal_mem_coverLocaleUnit_iff.mpr (hf.isCoverNhds_preimage hfxV)
      refine (coverLocaleUnit x).mem_of_le hVmem ?_
      change coverLocalePrincipal (f ⁻¹' V) ≤
        ⨆ (W : Set Y) (_ : CoverStronglyRatherBelow W U), coverLocalePrincipal (f ⁻¹' W)
      exact le_iSup₂_of_le V hVU le_rfl
  exact localePoint_coverLocale_ext fun U ↦
    (hprin U).trans coverLocalePrincipal_mem_coverLocaleUnit_iff.symm

/-- Bundled `CoverMap` naturality of `coverLocaleUnit` under `strongRegCovToLocale`. -/
theorem localePointMap_strongRegCovToLocale_ofHom_coverLocaleUnit {Y : Type u}
    [CoverSpace Y] [IsStronglyRegularCover Y] (f : CoverMap X Y) (x : X) :
    localePointMap
      (strongRegCovToLocale.map
        (ObjectProperty.homMk (CovCat.ofHom f) : StrongRegCovCat.of X ⟶ StrongRegCovCat.of Y))
      (coverLocaleUnit x) = coverLocaleUnit (f x) := by
  have hmap : strongRegCovToLocale.map
      (ObjectProperty.homMk (CovCat.ofHom f) : StrongRegCovCat.of X ⟶ StrongRegCovCat.of Y) =
      localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y)
        f.isCoverMap.coverLocaleFrameHom := by
    refine localeHom_ext fun C ↦ ?_
    have h₁ : localeFrameHom
        (strongRegCovToLocale.map
          (ObjectProperty.homMk (CovCat.ofHom f) : StrongRegCovCat.of X ⟶ StrongRegCovCat.of Y))
        C = f.isCoverMap.coverLocaleFrameHom C :=
      DFunLike.congr_fun (localeFrameHom_def _) C
    have h₂ : localeFrameHom
        (localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y)
          f.isCoverMap.coverLocaleFrameHom) C = f.isCoverMap.coverLocaleFrameHom C :=
      DFunLike.congr_fun
        (localeFrameHom_localeHomOfFrameHom (M := CoverLocale X) (N := CoverLocale Y)
          f.isCoverMap.coverLocaleFrameHom) C
    exact h₁.trans h₂.symm
  rw [hmap]
  exact localePointMap_coverLocaleFrameHom_coverLocaleUnit f.isCoverMap x

variable (X) in
/-- For every strongly regular cover space `X`, the associated locale `CoverLocale X` is proper.
-/
instance instIsProperLocaleCoverLocale : IsProperLocale (CoverLocale X) := by
  rw [isProperLocale_iff_forall_localeEpsUpper_eq_empty]
  intro C hC
  let I : PrecoverLocaleFrame X := C
  change I = (⊥ : PrecoverLocaleFrame X)
  rw [eq_biSup_coverLocalePrincipal I, ← le_bot_iff]
  refine iSup₂_le fun U hUI ↦ ?_
  rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow U]
  refine iSup₂_le fun V hVU ↦ ?_
  have hVempty : V = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hxV ↦ ?_
    have hxU : IsCoverNhds x U := by
      rw [isCoverNhds_def]
      exact hVU.coverRatherBelow.mono_left (singleton_subset_iff.mpr hxV)
    have hmemU : (coverLocalePrincipal U : CoverLocale X) ∈ coverLocaleUnit x :=
      coverLocalePrincipal_mem_coverLocaleUnit_iff.mpr hxU
    have hmemC : C ∈ coverLocaleUnit x :=
      (coverLocaleUnit x).mem_of_le hmemU (coverLocalePrincipal_le_iff.mpr hUI)
    have hmemEps : coverLocaleUnit x ∈ localeEpsUpper C := mem_localeEpsUpper_iff.mpr hmemC
    rw [hC] at hmemEps
    exact hmemEps
  rw [hVempty, coverLocalePrincipal_empty]

/-- For every strongly regular cover space `X`, `coverLocaleUnit` into
`LocalePoint (CoverLocale X)` has cover-weakly-dense range. -/
theorem isCoverWeaklyDenseRange_coverLocaleUnit :
    IsCoverWeaklyDenseRange (coverLocaleUnit (X := X)) := by
  rw [isCoverWeaklyDenseRange_iff, isCoverWeaklyDense_iff]
  intro U hUo hdisj
  refine eq_empty_iff_forall_notMem.mpr fun F hFU ↦ ?_
  have hnhds : IsCoverNhds F U := by
    rw [isCoverOpen_def] at hUo
    exact hUo F hFU
  obtain ⟨I, hIF, hIU⟩ := exists_localeEpsUpper_subset_of_isCoverNhds hnhds
  have hIsup : sSup ((fun V : Set X ↦ (coverLocalePrincipal V : CoverLocale X)) ''
      {V : Set X | (coverLocalePrincipal V : CoverLocale X) ≤ I}) ∈ F :=
    coverLocale_eq_sSup_principal I ▸ hIF
  obtain ⟨_, ⟨V, hVI, rfl⟩, hVF⟩ := F.exists_mem_of_sSup_mem hIsup
  have hVsup : sSup ((fun V' : Set X ↦ (coverLocalePrincipal V' : CoverLocale X)) ''
      {V' : Set X | CoverStronglyRatherBelow V' V}) ∈ F := by
    refine F.mem_of_le hVF ?_
    change coverLocalePrincipal V ≤
      sSup (coverLocalePrincipal '' {V' : Set X | CoverStronglyRatherBelow V' V})
    conv_lhs => rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow V]
    exact iSup₂_le fun V' hV'V ↦ le_sSup (mem_image_of_mem _ hV'V)
  obtain ⟨_, ⟨V', hV'V, rfl⟩, hV'F⟩ := F.exists_mem_of_sSup_mem hVsup
  have hV'ne : V'.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have hbot : (⊥ : CoverLocale X) ∈ F := by
      refine F.mem_of_le hV'F ?_
      change coverLocalePrincipal (∅ : Set X) ≤ (⊥ : PrecoverLocaleFrame X)
      rw [coverLocalePrincipal_empty]
    exact F.bot_notMem hbot
  obtain ⟨x, hxV'⟩ := hV'ne
  have hxV : IsCoverNhds x V := by
    rw [isCoverNhds_def]
    exact hV'V.coverRatherBelow.mono_left (singleton_subset_iff.mpr hxV')
  have hunitV : (coverLocalePrincipal V : CoverLocale X) ∈ coverLocaleUnit x :=
    coverLocalePrincipal_mem_coverLocaleUnit_iff.mpr hxV
  have hunitI : I ∈ coverLocaleUnit x := (coverLocaleUnit x).mem_of_le hunitV hVI
  have hunitU : coverLocaleUnit x ∈ U := hIU (mem_localeEpsUpper_iff.mpr hunitI)
  have hmemInter : coverLocaleUnit x ∈ U ∩ Set.range (coverLocaleUnit (X := X)) :=
    ⟨hunitU, mem_range_self x⟩
  rw [hdisj] at hmemInter
  exact hmemInter

variable [IsProperPrecover X]

/-- When `X` is a proper strongly regular cover space,
`coverLocaleUnit : X → LocalePoint (CoverLocale X)` is a cover map. -/
theorem isCoverMap_coverLocaleUnit : IsCoverMap (coverLocaleUnit (X := X)) := by
  rw [isCoverMap_iff]
  intro C hC
  let S : Set (Set X) :=
    {U : Set X | ∃ W ∈ C, localeEpsUpper (coverLocalePrincipal U : CoverLocale X) ⊆ W}
  have hStop : sSup (coverLocalePrincipal '' S) = (⊤ : PrecoverLocaleFrame X) := by
    have hCtop : sSup (localeEpsLower (M := CoverLocale X) '' C) = (⊤ : CoverLocale X) :=
      isCauchyCover_localePoint_iff_sSup.mp hC
    have hle : sSup (localeEpsLower (M := CoverLocale X) '' C) ≤
        (sSup (coverLocalePrincipal '' S) : PrecoverLocaleFrame X) := by
      refine sSup_le ?_
      rintro _ ⟨W, hWC, rfl⟩
      rw [localeEpsLower_def]
      refine sSup_le fun I hIW ↦ ?_
      let J : PrecoverLocaleFrame X := I
      change J ≤ sSup (coverLocalePrincipal '' S)
      rw [eq_biSup_coverLocalePrincipal J]
      refine iSup₂_le fun U hUJ ↦ ?_
      have hUW : localeEpsUpper (coverLocalePrincipal U : CoverLocale X) ⊆ W :=
        (localeEpsUpper_mono (coverLocalePrincipal_le_iff.mpr hUJ)).trans hIW
      exact le_sSup (mem_image_of_mem _ ⟨W, hWC, hUW⟩)
    exact top_unique (hCtop ▸ hle)
  have hS : IsCauchyCover S := isCauchyCover_iff_sSup_image_coverLocalePrincipal_eq_top.mpr hStop
  refine hS.ratherBelow.of_refines ?_
  rw [refines_iff]
  rintro V ⟨U, ⟨W, hWC, hUW⟩, hVU⟩
  refine ⟨coverLocaleUnit ⁻¹' W, mem_image_of_mem _ hWC, fun x hxV ↦ ?_⟩
  have hxU : IsCoverNhds x U := by
    rw [isCoverNhds_def]
    exact hVU.mono_left (singleton_subset_iff.mpr hxV)
  exact hUW (mem_localeEpsUpper_iff.mpr (coverLocalePrincipal_mem_coverLocaleUnit_iff.mpr hxU))

variable (X) in
/-- Bundled `CoverMap X (LocalePoint (CoverLocale X))` wrapping `coverLocaleUnit` for a proper
strongly regular cover space `X`. -/
def coverLocaleUnitCoverMap : CoverMap X (LocalePoint (CoverLocale X)) :=
  ⟨coverLocaleUnit, isCoverMap_coverLocaleUnit⟩

/-- Coercing `coverLocaleUnitCoverMap X` to a function recovers `coverLocaleUnit`. -/
@[simp] theorem coe_coverLocaleUnitCoverMap :
    ⇑(coverLocaleUnitCoverMap X) = coverLocaleUnit (X := X) := by rfl

/-- When `X` is a proper strongly regular cover space,
`coverLocaleUnit : X → LocalePoint (CoverLocale X)` is a cover embedding. -/
theorem isCoverEmbedding_coverLocaleUnit : IsCoverEmbedding (coverLocaleUnit (X := X)) := by
  rw [isCoverEmbedding_iff]
  refine ⟨isCoverMap_coverLocaleUnit, fun C hC ↦ ?_⟩
  let D : Set (Set (LocalePoint (CoverLocale X))) :=
    {V : Set (LocalePoint (CoverLocale X)) | ∃ U ∈ C, coverLocaleUnit ⁻¹' V ⊆ U}
  let A : Set (Set X) :=
    {W : Set X | ∃ U ∈ C, ∃ V : Set (LocalePoint (CoverLocale X)),
      localeEpsUpper (coverLocalePrincipal W : CoverLocale X) ⊆ V ∧ coverLocaleUnit ⁻¹' V ⊆ U}
  have hCA : Refines C A := by
    rw [refines_iff]
    intro U hUC
    refine ⟨U, ⟨U, hUC, localeEpsUpper (coverLocalePrincipal U : CoverLocale X), Subset.rfl, ?_⟩,
      Subset.rfl⟩
    intro x hx
    exact (coverLocalePrincipal_mem_coverLocaleUnit_iff.mp (mem_localeEpsUpper_iff.mp hx)).mem
  have hA : IsCauchyCover A := hC.of_refines hCA
  have hAtop : sSup (coverLocalePrincipal '' A) = (⊤ : PrecoverLocaleFrame X) :=
    sSup_image_coverLocalePrincipal_eq_top_of_isCauchyCover hA
  rw [isCauchyCover_localePoint_iff_sSup]
  have hle : (sSup (coverLocalePrincipal '' A) : PrecoverLocaleFrame X) ≤
      sSup (localeEpsLower (M := CoverLocale X) '' D) := by
    refine sSup_le ?_
    rintro _ ⟨W, ⟨U, hUC, V, hWV, hVU⟩, rfl⟩
    exact ((gc_localeEpsUpper_localeEpsLower (CoverLocale X)).le_iff_le.mp hWV).trans
      (le_sSup (mem_image_of_mem (localeEpsLower (M := CoverLocale X)) ⟨U, hUC, hVU⟩))
  exact top_unique (hAtop ▸ hle)

/-- When `X` is a proper strongly regular cover space,
`coverLocaleUnit : X → LocalePoint (CoverLocale X)` is a weakly dense cover embedding. -/
theorem isWeaklyDenseCoverEmbedding_coverLocaleUnit :
    IsWeaklyDenseCoverEmbedding (coverLocaleUnit (X := X)) :=
  ⟨isCoverEmbedding_coverLocaleUnit, isCoverWeaklyDenseRange_coverLocaleUnit⟩

variable (X) in
/-- Canonical `CoverEquiv` between `StrongCoverCompletion X` and `LocalePoint (CoverLocale X)` for
any proper strongly regular cover space `X`. -/
noncomputable def strongCompletionCoverEquivLocalePointCoverLocale :
    CoverEquiv (StrongCoverCompletion X) (LocalePoint (CoverLocale X)) :=
  strongCompletionCoverEquiv (isWeaklyDenseCoverEmbedding_coverLocaleUnit (X := X))

/-- `strongCompletionCoverEquivLocalePointCoverLocale X` sends `strongCompletionUnit x` to
`coverLocaleUnit x`. -/
@[simp] theorem strongCompletionCoverEquivLocalePointCoverLocale_strongCompletionUnit (x : X) :
    strongCompletionCoverEquivLocalePointCoverLocale X (strongCompletionUnit x) =
      coverLocaleUnit x :=
  strongCompletionCoverEquiv_strongCompletionUnit
    (isWeaklyDenseCoverEmbedding_coverLocaleUnit (X := X)) x

end CoverLocaleUnit

/-- Categorical naturality of `coverLocaleUnit` for morphisms `f : X ⟶ Y` in `StrongRegCovCat`:
`localePointMap (strongRegCovToLocale.map f) (coverLocaleUnit x) = coverLocaleUnit (f.hom x)`. -/
@[simp] theorem localePointMap_strongRegCovToLocale_coverLocaleUnit {X Y : StrongRegCovCat.{u}}
    (f : X ⟶ Y) (x : X.obj) :
    localePointMap (strongRegCovToLocale.map f) (coverLocaleUnit x) =
      coverLocaleUnit (f.hom x) := by
  have hmap : strongRegCovToLocale.map f =
      localeHomOfFrameHom (M := CoverLocale X.obj) (N := CoverLocale Y.obj)
        f.hom.hom.isCoverMap.coverLocaleFrameHom := by
    refine localeHom_ext fun C ↦ ?_
    have h₁ : localeFrameHom (strongRegCovToLocale.map f) C =
        f.hom.hom.isCoverMap.coverLocaleFrameHom C :=
      DFunLike.congr_fun (localeFrameHom_def _) C
    have h₂ : localeFrameHom
        (localeHomOfFrameHom (M := CoverLocale X.obj) (N := CoverLocale Y.obj)
          f.hom.hom.isCoverMap.coverLocaleFrameHom) C =
        f.hom.hom.isCoverMap.coverLocaleFrameHom C :=
      DFunLike.congr_fun
        (localeFrameHom_localeHomOfFrameHom (M := CoverLocale X.obj) (N := CoverLocale Y.obj)
          f.hom.hom.isCoverMap.coverLocaleFrameHom) C
    exact h₁.trans h₂.symm
  rw [hmap]
  exact localePointMap_coverLocaleFrameHom_coverLocaleUnit f.hom.hom.isCoverMap x

/-- When `X` is a proper strongly complete cover space, `coverLocaleUnit` is a cover equivalence
`CoverEquiv X (LocalePoint (CoverLocale X))` with forward map `coverLocaleUnit`. -/
noncomputable def coverLocaleUnitEquiv (X : Type u) [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] : CoverEquiv X (LocalePoint (CoverLocale X)) :=
  (isWeaklyDenseCoverEmbedding_coverLocaleUnit (X := X)).coverEquiv

/-- Unapplied definitional formula for `coverLocaleUnitEquiv`. -/
theorem coverLocaleUnitEquiv_def (X : Type u) [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] :
    coverLocaleUnitEquiv X =
      (isWeaklyDenseCoverEmbedding_coverLocaleUnit (X := X)).coverEquiv := by
  rfl

/-- Coercing `coverLocaleUnitEquiv X` to a function recovers `coverLocaleUnit`. -/
@[simp] theorem coe_coverLocaleUnitEquiv (X : Type u) [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] :
    ⇑(coverLocaleUnitEquiv X) = coverLocaleUnit (X := X) := by rfl

/-- Pointwise forward evaluation of `coverLocaleUnitEquiv`. -/
@[simp] theorem coverLocaleUnitEquiv_apply {X : Type u} [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] (x : X) :
    coverLocaleUnitEquiv X x = coverLocaleUnit x := by rfl

/-- Bundled forward `CoverMap` of `coverLocaleUnitEquiv X` is `coverLocaleUnitCoverMap X`. -/
@[simp] theorem toCoverMap_coverLocaleUnitEquiv (X : Type u) [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] :
    (coverLocaleUnitEquiv X).toCoverMap = coverLocaleUnitCoverMap X := by rfl

/-! ### Equivalence of proper regular locales and proper strongly complete cover spaces -/

/-- Frame homomorphism `FrameHom (PrecoverLocaleFrame (LocalePoint M)) M` sending each principal
open `[U]` of `CoverLocale (LocalePoint M)` to `localeEpsLower U` when `M` is a proper regular
locale. -/
def coverLocalePointToLocaleFrameHom (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] : FrameHom (PrecoverLocaleFrame (LocalePoint M)) M :=
  CoverageIdeal.liftFrameHomOfTop (cov := precoverMeetCoverage (LocalePoint M))
    localeEpsLower
    localeEpsLower_inf
    (by rw [top_eq_univ, localeEpsLower_top])
    (by
      intro U W hrel
      rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
      · have hCtop : sSup (localeEpsLower '' C) = ⊤ := isCauchyCover_localePoint_iff_sSup.mp hC
        calc
          localeEpsLower U = localeEpsLower U ⊓ ⊤ := (inf_top_eq _).symm
          _ = localeEpsLower U ⊓ sSup (localeEpsLower '' C) := by rw [hCtop]
          _ = ⨆ b ∈ localeEpsLower '' C, localeEpsLower U ⊓ b := inf_sSup_eq
          _ ≤ ⨆ W' ∈ (fun V ↦ U ∩ V) '' C, localeEpsLower W' := by
            refine iSup₂_le ?_
            rintro _ ⟨V, hVC, rfl⟩
            rw [← localeEpsLower_inf]
            exact le_iSup₂_of_le (U ∩ V) (mem_image_of_mem _ hVC) le_rfl
      · rw [localeEpsLower_def]
        refine sSup_le fun a haU ↦ ?_
        rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
        refine sSup_le fun b hba ↦ ?_
        have hbU : CoverStronglyRatherBelow (localeEpsUpper b) U :=
          (coverStronglyRatherBelow_localeEpsUpper_of_ratherBelow hba).mono_right haU
        exact (le_localeEpsLower_localeEpsUpper b).trans
          (le_iSup₂_of_le (localeEpsUpper b) hbU le_rfl)
      · rw [localeEpsLower_empty_eq_bot M]
        exact bot_le)

/-- `coverLocalePointToLocaleFrameHom M` sends `[U]` to `localeEpsLower U`. -/
@[simp] theorem coverLocalePointToLocaleFrameHom_principal (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] (U : Set (LocalePoint M)) :
    coverLocalePointToLocaleFrameHom M (coverLocalePrincipal U) = localeEpsLower U :=
  CoverageIdeal.liftFrameHomOfTop_principal
    (cov := precoverMeetCoverage (LocalePoint M)) _ _ _ _ U

/-- The locale morphism `M ⟶ CoverLocale (LocalePoint M)` induced by
`coverLocalePointToLocaleFrameHom M` acts on points as `coverLocaleUnit`. -/
@[simp] theorem localePointMap_coverLocalePointToLocaleFrameHom (M : Locale.{u})
    [IsProperLocale M] [Order.IsRegularFrame M] (F : LocalePoint M) :
    localePointMap
      (localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
        (coverLocalePointToLocaleFrameHom M)) F =
      coverLocaleUnit F := by
  let g : M ⟶ CoverLocale (LocalePoint M) :=
    localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
      (coverLocalePointToLocaleFrameHom M)
  refine localePoint_coverLocale_ext fun U ↦ ?_
  have hmem : (coverLocalePrincipal U : CoverLocale (LocalePoint M)) ∈ localePointMap g F ↔
      localeFrameHom g (coverLocalePrincipal U : CoverLocale (LocalePoint M)) ∈ F :=
    mem_localePointMap_iff
  have hfg : localeFrameHom g (coverLocalePrincipal U : CoverLocale (LocalePoint M)) =
      localeEpsLower U :=
    (DFunLike.congr_fun
      (localeFrameHom_localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
        (coverLocalePointToLocaleFrameHom M)) (coverLocalePrincipal U)).trans
      (coverLocalePointToLocaleFrameHom_principal M U)
  have hEps : localeEpsLower U ∈ F ↔ IsCoverNhds F U := by
    rw [localeEpsLower_def, F.sSup_mem_iff, isCoverNhds_localePoint_iff]
    exact ⟨fun ⟨a, haU, haF⟩ ↦ ⟨a, haF, haU⟩, fun ⟨a, haF, haU⟩ ↦ ⟨a, haU, haF⟩⟩
  rw [hmem, hfg]
  exact hEps.trans coverLocalePrincipal_mem_coverLocaleUnit_iff.symm

/-- Bundled `CoverMap` form of `localePointMap_coverLocalePointToLocaleFrameHom`. -/
@[simp] theorem localePointCoverMap_coverLocalePointToLocaleFrameHom (M : Locale.{u})
    [IsProperLocale M] [Order.IsRegularFrame M] :
    localePointCoverMap
      (localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
        (coverLocalePointToLocaleFrameHom M)) =
      coverLocaleUnitCoverMap (LocalePoint M) := by
  refine CoverMap.ext fun F ↦ ?_
  rw [localePointCoverMap_apply]
  exact localePointMap_coverLocalePointToLocaleFrameHom M F

/-- Canonical locale isomorphism $L(P(M)) \cong M$ for any proper regular locale `M`. -/
noncomputable def coverLocalePointIso (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] : CoverLocale (LocalePoint M) ≅ M where
  hom := (localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).symm
    (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap
  inv := localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
    (coverLocalePointToLocaleFrameHom M)
  hom_inv_id := by
    apply localePointCoverMap_injective
    rw [localePointCoverMap_comp, localePointCoverMap_id,
      localePointCoverMap_coverLocalePointToLocaleFrameHom]
    have hhom : localePointCoverMap
        ((localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).symm
          (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap) =
        (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap := by
      rw [← localeHomEquivCoverMap_apply]
      exact (localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).apply_symm_apply _
    rw [hhom]
    exact CoverMap.ext fun G ↦ (coverLocaleUnitEquiv (LocalePoint M)).apply_symm_apply G
  inv_hom_id := by
    apply localePointCoverMap_injective
    rw [localePointCoverMap_comp, localePointCoverMap_id,
      localePointCoverMap_coverLocalePointToLocaleFrameHom]
    have hhom : localePointCoverMap
        ((localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).symm
          (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap) =
        (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap := by
      rw [← localeHomEquivCoverMap_apply]
      exact (localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).apply_symm_apply _
    rw [hhom]
    exact CoverMap.ext fun F ↦ (coverLocaleUnitEquiv (LocalePoint M)).symm_apply_apply F

/-- Action of `(coverLocalePointIso M).hom` on locale points is
`(coverLocaleUnitEquiv (LocalePoint M)).symm`. -/
@[simp] theorem localePointCoverMap_coverLocalePointIso_hom (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] :
    localePointCoverMap (coverLocalePointIso M).hom =
      (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap := by
  change localePointCoverMap
      ((localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).symm
        (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap) =
    (coverLocaleUnitEquiv (LocalePoint M)).symm.toCoverMap
  rw [← localeHomEquivCoverMap_apply]
  exact (localeHomEquivCoverMap (CoverLocale (LocalePoint M)) M).apply_symm_apply _

/-- Pointwise action of `(coverLocalePointIso M).hom` on points in
`LocalePoint (CoverLocale (LocalePoint M))`. -/
@[simp] theorem localePointMap_coverLocalePointIso_hom (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] (G : LocalePoint (CoverLocale (LocalePoint M))) :
    localePointMap (coverLocalePointIso M).hom G =
      (coverLocaleUnitEquiv (LocalePoint M)).symm G := by
  rw [← localePointCoverMap_apply]
  exact DFunLike.congr_fun (localePointCoverMap_coverLocalePointIso_hom M) G

/-- Inverse morphism of `coverLocalePointIso M` from `coverLocalePointToLocaleFrameHom M`. -/
theorem coverLocalePointIso_inv (M : Locale.{u}) [IsProperLocale M] [Order.IsRegularFrame M] :
    (coverLocalePointIso M).inv =
      localeHomOfFrameHom (M := M) (N := CoverLocale (LocalePoint M))
        (coverLocalePointToLocaleFrameHom M) := by
  rfl

/-- Pointwise action of `(coverLocalePointIso M).inv` on `LocalePoint M` is `coverLocaleUnit`. -/
@[simp] theorem localePointMap_coverLocalePointIso_inv (M : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame M] (F : LocalePoint M) :
    localePointMap (coverLocalePointIso M).inv F = coverLocaleUnit F := by
  rw [coverLocalePointIso_inv]
  exact localePointMap_coverLocalePointToLocaleFrameHom M F

/-- Essential surjectivity of `properRegLocaleToProperStrongComplCov`: every proper strongly
complete cover space `X` is isomorphic in `ProperStrongComplCovCat` to
`LocalePoint (CoverLocale X)`. -/
instance instEssSurjProperRegLocaleToProperStrongComplCov :
    properRegLocaleToProperStrongComplCov.{u}.EssSurj where
  mem_essImage X :=
    ⟨ProperRegLocale.of (CoverLocale X.obj),
      ⟨(coverLocaleUnitEquiv X.obj).symm.toProperStrongComplCovCatIso⟩⟩

/-- Forgetful inclusion functor from `ProperStrongComplCovCat` into `StrongRegCovCat`. -/
@[expose] def properStrongComplCovToStrongRegCov :
    ProperStrongComplCovCat.{u} ⥤ StrongRegCovCat.{u} where
  obj X := StrongRegCovCat.of X.obj
  map f := ObjectProperty.homMk f.hom

/-- Explicit inverse functor `ProperStrongComplCovCat ⥤ ProperRegLocale` sending a proper strongly
complete cover space `X` to `CoverLocale X` and `f` to `strongRegCovToLocale.map f`. -/
@[expose] def properStrongComplCovToProperRegLocale :
    ProperStrongComplCovCat.{u} ⥤ ProperRegLocale.{u} where
  obj X := ProperRegLocale.of (CoverLocale X.obj)
  map f := ObjectProperty.homMk
    (strongRegCovToLocale.map (properStrongComplCovToStrongRegCov.map f))
  map_id X := by
    apply ObjectProperty.hom_ext
    exact strongRegCovToLocale.map_id (StrongRegCovCat.of X.obj)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact strongRegCovToLocale.map_comp
      (properStrongComplCovToStrongRegCov.map f) (properStrongComplCovToStrongRegCov.map g)

/-- Object action of `properStrongComplCovToProperRegLocale`. -/
@[simp] theorem properStrongComplCovToProperRegLocale_obj (X : ProperStrongComplCovCat.{u}) :
    properStrongComplCovToProperRegLocale.obj X = ProperRegLocale.of (CoverLocale X.obj) := by rfl

/-- Underlying locale morphism of `properStrongComplCovToProperRegLocale.map f`. -/
@[simp] theorem properStrongComplCovToProperRegLocale_map_hom {X Y : ProperStrongComplCovCat.{u}}
    (f : X ⟶ Y) :
    (properStrongComplCovToProperRegLocale.map f).hom =
      strongRegCovToLocale.map (properStrongComplCovToStrongRegCov.map f) := by rfl

/-- Explicit categorical equivalence `ProperRegLocale ≌ ProperStrongComplCovCat` between proper
regular locales and proper strongly complete cover spaces, with forward functor
`properRegLocaleToProperStrongComplCov` and inverse functor
`properStrongComplCovToProperRegLocale`. -/
noncomputable def properRegLocaleEquivProperStrongComplCov :
    ProperRegLocale.{u} ≌ ProperStrongComplCovCat.{u} where
  functor := properRegLocaleToProperStrongComplCov.{u}
  inverse := properStrongComplCovToProperRegLocale.{u}
  unitIso := NatIso.ofComponents
    (fun M ↦
      { hom := ObjectProperty.homMk (coverLocalePointIso M.obj).inv
        inv := ObjectProperty.homMk (coverLocalePointIso M.obj).hom
        hom_inv_id := by
          apply ObjectProperty.hom_ext
          exact (coverLocalePointIso M.obj).inv_hom_id
        inv_hom_id := by
          apply ObjectProperty.hom_ext
          exact (coverLocalePointIso M.obj).hom_inv_id })
    (fun {M N} f ↦ by
      apply properRegLocaleToProperStrongComplCov.{u}.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      apply ObjectProperty.hom_ext
      refine CovCat.ext fun F ↦ ?_
      let F' : LocalePoint M.obj := F
      have hLHS : localePointCoverMap (coverLocalePointIso N.obj).inv
          (localePointCoverMap f.hom F') = coverLocaleUnit (localePointMap f.hom F') :=
        (localePointCoverMap_apply _ _).trans <|
          (congrArg (localePointMap (coverLocalePointIso N.obj).inv)
            (localePointCoverMap_apply f.hom F')).trans
            (localePointMap_coverLocalePointIso_inv N.obj (localePointMap f.hom F'))
      have hRHS : localePointCoverMap (properStrongComplCovToProperRegLocale.map
          (properRegLocaleToProperStrongComplCov.map f)).hom
            (localePointCoverMap (coverLocalePointIso M.obj).inv F') =
          coverLocaleUnit (localePointMap f.hom F') :=
        (localePointCoverMap_apply _ _).trans <|
          (congrArg
            (localePointMap (properStrongComplCovToProperRegLocale.map
              (properRegLocaleToProperStrongComplCov.map f)).hom)
            ((localePointCoverMap_apply _ F').trans
              (localePointMap_coverLocalePointIso_inv M.obj F'))).trans <|
            (localePointMap_strongRegCovToLocale_coverLocaleUnit
              (properStrongComplCovToStrongRegCov.map
                (properRegLocaleToProperStrongComplCov.map f)) F').trans
              (congrArg coverLocaleUnit (localePointCoverMap_apply f.hom F'))
      exact hLHS.trans hRHS.symm)
  counitIso := (NatIso.ofComponents
    (fun X ↦ (coverLocaleUnitEquiv X.obj).toProperStrongComplCovCatIso)
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      refine CovCat.ext fun x ↦ ?_
      let x' : X.obj := x
      change coverLocaleUnit (f.hom x') =
        localePointCoverMap
          (strongRegCovToLocale.map (properStrongComplCovToStrongRegCov.map f))
          (coverLocaleUnit x')
      exact ((localePointCoverMap_apply
        (strongRegCovToLocale.map (properStrongComplCovToStrongRegCov.map f))
        (coverLocaleUnit x')).trans
        (localePointMap_strongRegCovToLocale_coverLocaleUnit
          (properStrongComplCovToStrongRegCov.map f) x')).symm)).symm
  functor_unitIso_comp M := by
    apply ObjectProperty.hom_ext
    refine CovCat.ext fun F ↦ ?_
    let F' : LocalePoint M.obj := F
    change (coverLocaleUnitEquiv (LocalePoint M.obj)).symm
        (localePointCoverMap (coverLocalePointIso M.obj).inv F') = F'
    exact (congrArg (coverLocaleUnitEquiv (LocalePoint M.obj)).symm
      ((localePointCoverMap_apply (coverLocalePointIso M.obj).inv F').trans
        (localePointMap_coverLocalePointIso_inv M.obj F'))).trans
      ((coverLocaleUnitEquiv (LocalePoint M.obj)).symm_apply_apply F')

/-- Forward functor of `properRegLocaleEquivProperStrongComplCov` is
`properRegLocaleToProperStrongComplCov`. -/
@[simp] theorem properRegLocaleEquivProperStrongComplCov_functor :
    properRegLocaleEquivProperStrongComplCov.{u}.functor =
      properRegLocaleToProperStrongComplCov.{u} := by rfl

/-- Inverse functor of `properRegLocaleEquivProperStrongComplCov` is
`properStrongComplCovToProperRegLocale`. -/
@[simp] theorem properRegLocaleEquivProperStrongComplCov_inverse :
    properRegLocaleEquivProperStrongComplCov.{u}.inverse =
      properStrongComplCovToProperRegLocale.{u} := by rfl

/-- The restricted point functor `properRegLocaleToProperStrongComplCov` is an equivalence of
categories. -/
instance instIsEquivalenceProperRegLocaleToProperStrongComplCov :
    properRegLocaleToProperStrongComplCov.{u}.IsEquivalence :=
  properRegLocaleEquivProperStrongComplCov.{u}.isEquivalence_functor

/-! ### The cover isomorphism $\mathbb{R} \simeq P(\mathbb{R}_l)$ and localic real-valued maps -/

/-- The locale `LocalicRealLocale` of real numbers is a proper locale, obtained by transporting
`IsProperLocale (CoverLocale ℝ)` along `localicRealLocaleIso.symm`. -/
instance instIsProperLocaleLocalicRealLocale : IsProperLocale LocalicRealLocale :=
  IsProperLocale.of_iso localicRealLocaleIso.symm

/-- Canonical cover equivalence $\mathbb{R} \simeq P(\mathbb{R}_l)$ between the cover space of
real numbers and the space of points of `LocalicRealLocale`. -/
noncomputable def realCoverEquivLocalePointLocalicReal :
    CoverEquiv ℝ (LocalePoint LocalicRealLocale) :=
  (coverLocaleUnitEquiv ℝ).trans (localePointCoverEquivOfIso localicRealLocaleIso.symm)

/-- Unapplied definitional formula for `realCoverEquivLocalePointLocalicReal`. -/
theorem realCoverEquivLocalePointLocalicReal_def :
    realCoverEquivLocalePointLocalicReal =
      (coverLocaleUnitEquiv ℝ).trans (localePointCoverEquivOfIso localicRealLocaleIso.symm) := by
  rfl

/-- Pointwise evaluation of `realCoverEquivLocalePointLocalicReal` on `x : ℝ`. -/
theorem realCoverEquivLocalePointLocalicReal_apply (x : ℝ) :
    realCoverEquivLocalePointLocalicReal x =
      localePointMap localicRealLocaleIso.inv (coverLocaleUnit x) := by rfl

/-- Concrete Dedekind-point characterization of `realCoverEquivLocalePointLocalicReal`: for any
`x : ℝ` and rational endpoints `a < b`, the interval open `localicRealInterval a b h` belongs to
`realCoverEquivLocalePointLocalicReal x` if and only if `(a : ℝ) < x ∧ x < (b : ℝ)`. -/
@[simp] theorem localicRealInterval_mem_realCoverEquivLocalePointLocalicReal_iff (x : ℝ)
    (a b : ℚ) (h : a < b) :
    (localicRealInterval a b h : LocalicRealLocale) ∈ realCoverEquivLocalePointLocalicReal x ↔
      (a : ℝ) < x ∧ x < (b : ℝ) := by
  rw [realCoverEquivLocalePointLocalicReal_apply]
  have h₁ : (localicRealInterval a b h : LocalicRealLocale) ∈
      localePointMap localicRealLocaleIso.inv (coverLocaleUnit x) ↔
      localeFrameHom localicRealLocaleIso.inv (localicRealInterval a b h : LocalicRealLocale) ∈
        coverLocaleUnit x :=
    mem_localePointMap_iff
  have h₂ : localeFrameHom localicRealLocaleIso.inv
      (localicRealInterval a b h : LocalicRealLocale) =
      (coverLocalePrincipal (Set.Ioo (a : ℝ) (b : ℝ)) : CoverLocale ℝ) :=
    (DFunLike.congr_fun (localeFrameHom_def localicRealLocaleIso.inv)
      (localicRealInterval a b h)).trans (localicRealToCoverLocaleFrameHom_interval a b h)
  rw [h₁, h₂]
  exact coverLocalePrincipal_mem_coverLocaleUnit_iff.trans
    (isCoverNhds_real_iff_mem_nhds.trans isOpen_Ioo.mem_nhds_iff)

/-- Isomorphism `CovCat.of ℝ ≅ CovCat.of (LocalePoint LocalicRealLocale)` in `CovCat`. -/
noncomputable def realCovCatIsoLocalePointLocalicReal :
    CovCat.of ℝ ≅ CovCat.of (LocalePoint LocalicRealLocale) :=
  realCoverEquivLocalePointLocalicReal.toCovCatIso

/-- Isomorphism `ProperStrongComplCovCat.of ℝ ≅
ProperStrongComplCovCat.of (LocalePoint LocalicRealLocale)` in `ProperStrongComplCovCat`. -/
noncomputable def realProperStrongComplCovCatIsoLocalePointLocalicReal :
    ProperStrongComplCovCat.of ℝ ≅ ProperStrongComplCovCat.of (LocalePoint LocalicRealLocale) :=
  realCoverEquivLocalePointLocalicReal.toProperStrongComplCovCatIso

/-- Bijection `(M ⟶ LocalicRealLocale) ≃ CoverMap (LocalePoint M) ℝ` between localic maps from a
proper locale `M` into `LocalicRealLocale` and real-valued cover maps on `LocalePoint M`. -/
noncomputable def localeHomToLocalicRealEquivCoverMap (M : Locale.{0}) [IsProperLocale M] :
    (M ⟶ LocalicRealLocale) ≃ CoverMap (LocalePoint M) ℝ :=
  (localeHomEquivCoverMap M LocalicRealLocale).trans
    (realCoverEquivLocalePointLocalicReal.symm.postcompCoverMapEquiv (LocalePoint M))

/-- Unapplied definitional formula for `localeHomToLocalicRealEquivCoverMap`. -/
theorem localeHomToLocalicRealEquivCoverMap_def (M : Locale.{0}) [IsProperLocale M] :
    localeHomToLocalicRealEquivCoverMap M =
      (localeHomEquivCoverMap M LocalicRealLocale).trans
        (realCoverEquivLocalePointLocalicReal.symm.postcompCoverMapEquiv (LocalePoint M)) := by
  rfl

/-- Forward action of `localeHomToLocalicRealEquivCoverMap M` on a locale morphism
`f : M ⟶ LocalicRealLocale`. -/
@[simp] theorem localeHomToLocalicRealEquivCoverMap_apply {M : Locale.{0}} [IsProperLocale M]
    (f : M ⟶ LocalicRealLocale) :
    localeHomToLocalicRealEquivCoverMap M f =
      realCoverEquivLocalePointLocalicReal.symm.toCoverMap.comp (localePointCoverMap f) := by
  rw [localeHomToLocalicRealEquivCoverMap_def, Equiv.trans_apply, localeHomEquivCoverMap_apply,
    CoverEquiv.postcompCoverMapEquiv_apply]

/-- Pointwise evaluation of `localeHomToLocalicRealEquivCoverMap M f` on `F : LocalePoint M`. -/
theorem localeHomToLocalicRealEquivCoverMap_apply_apply {M : Locale.{0}}
    [IsProperLocale M] (f : M ⟶ LocalicRealLocale) (F : LocalePoint M) :
    localeHomToLocalicRealEquivCoverMap M f F =
      realCoverEquivLocalePointLocalicReal.symm (localePointMap f F) := by
  rw [localeHomToLocalicRealEquivCoverMap_apply]
  exact congrArg realCoverEquivLocalePointLocalicReal.symm (localePointCoverMap_apply f F)

/-- Inverse action of `localeHomToLocalicRealEquivCoverMap M` on a real-valued cover map
`g : CoverMap (LocalePoint M) ℝ`. -/
@[simp] theorem localeHomToLocalicRealEquivCoverMap_symm_apply {M : Locale.{0}} [IsProperLocale M]
    (g : CoverMap (LocalePoint M) ℝ) :
    (localeHomToLocalicRealEquivCoverMap M).symm g =
      (localeHomEquivCoverMap M LocalicRealLocale).symm
        (realCoverEquivLocalePointLocalicReal.toCoverMap.comp g) := by
  rw [localeHomToLocalicRealEquivCoverMap_def, Equiv.symm_trans_apply,
    CoverEquiv.postcompCoverMapEquiv_symm_apply]
  rfl

end Papers.arxiv_2412_20835
