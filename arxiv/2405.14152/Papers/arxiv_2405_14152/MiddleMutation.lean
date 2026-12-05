module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Yoshizawa, "Mutations of ordinary
   torsion theories and generalized torsion theories connected by a Serre subcategory",
   arXiv:2405.14152, https://arxiv.org/abs/2405.14152, DOI:
   https://doi.org/10.1080/00927872.2025.2580536. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14152.LeftRightMutation

import TauCeti.CategoryTheory.Exact.Abelian

/-!
# The Middle Mutation of Serre Torsion Theories

This module formalizes the middle-mutation characterization from Section 4 of Takeshi Yoshizawa,
*Mutations of ordinary torsion theories and generalized torsion theories connected by a Serre
subcategory* (`arXiv:2405.14152`), characterizing when a middle
$(\mathcal{S}, \mathcal{U}, \mathcal{V})$-separation
$\Psi^{M}_{(\mathcal{S}, \mathcal{U}, \mathcal{V})}(\mathcal{T}, \mathcal{F})$ of an
$\mathcal{S}$-torsion theory $(\mathcal{T}, \mathcal{F})$ is an ordinary torsion theory (both
in general abelian categories via Dickson torsion pairs and in well-powered abelian categories
with coproducts, including `ModuleCat R`). The specialization $(\mathcal{U}, \mathcal{V}) = (0,
\mathcal{S}), (\mathcal{S}, 0)$ and unified Section 1 main statements live in `MainResults.lean`.

## Main declarations

* `isCanonicalPair_of_isDicksonTorsionPair_middleSeparation`,
  `isCanonicalPair_of_isMiddleHeartMutation_of_wellPowered`,
  `isCanonicalPair_of_isMiddleHeartMutation`: if the middle
  $(\mathcal{S}, \mathcal{U}, \mathcal{V})$-separation is a torsion theory, then
  $(\mathcal{T}, \mathcal{F})$ is canonical.
* `isLeftCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`,
  `isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`,
  `isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation`:
  the heart $\mathcal{S}$ is left and right canonical when the middle separation is a torsion
  theory.
* `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair`,
  `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation`:
  necessary conditions $\mathrm{Hom}(\mathcal{U}, \mathcal{V}) = 0$ and
  $\mathcal{U} * \mathcal{V} = \mathcal{S}$.
* `Papers.arxiv_2405_14152.isDicksonTorsionPair_middleSeparation_iff`,
  `Papers.arxiv_2405_14152.isMiddleHeartMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isMiddleHeartMutation_moduleCat_iff`: full characterization of
  middle mutations of an $\mathcal{S}$-torsion theory.
* `Papers.arxiv_2405_14152.isDicksonTorsionPair_middleConnectedSeparation_iff`,
  `Papers.arxiv_2405_14152.isMiddleSerreMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isMiddleSerreMutation_moduleCat_iff`: specialization to the
  connected middle $(\mathcal{S}, \mathcal{U}, \mathcal{V})$-mutation of an ordinary torsion
  theory $(\mathcal{X}, \mathcal{Y})$.

## Source correspondence

* Section `\label{section-middle-mutation}` (`main.tex`,
  lines 1093–1574):
  - `\label{canonical-pair-lemma}` (lines 1115–1125):
    `isCanonicalPair_of_isDicksonTorsionPair_middleSeparation`,
    `isCanonicalPair_of_isMiddleHeartMutation_of_wellPowered`,
    `isCanonicalPair_of_isMiddleHeartMutation`.
  - `\label{canonical-heart-lemma}` (lines 1142–1215):
    `isLeftCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`,
    `isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`,
    `isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`,
    `isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation_of_wellPowered`,
    `isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation`.
  - `\label{torsion-pair-heart-lemma}` (lines 1232–1268):
    `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair`,
    `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation_of_wellPowered`,
    `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation`.
  - `\label{middle-mutation}` (lines 1305–1485):
    `isDicksonTorsionPair_middleSeparation_iff`, `isMiddleHeartMutation_iff_of_wellPowered`,
    `isMiddleHeartMutation_moduleCat_iff`.
  - `\label{corollary-middle-mutation}` (lines 1553–1574):
    `isDicksonTorsionPair_middleConnectedSeparation_iff`,
    `isMiddleSerreMutation_iff_of_wellPowered`, `isMiddleSerreMutation_moduleCat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w v u

section Helpers

private theorem isDicksonTorsionPair_iff_torsionTheory_wellPowered
    {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] {X Y : ObjectProperty C} :
    Abelian.IsDicksonTorsionPair X Y ↔ Abelian.TorsionTheory X Y := by
  refine ⟨Abelian.IsDicksonTorsionPair.torsionTheory, fun hXY ↦ ?_⟩
  have hXiso : X.IsClosedUnderIsomorphisms := by
    rw [← hXY.leftOrthogonal_eq]
    infer_instance
  rw [← hXY.rightOrthogonal_eq]
  exact (Abelian.isDicksonTorsionPair_iff_torsionTheory_of_wellPowered.{w} X).mpr
    (hXY.rightOrthogonal_eq.symm ▸ hXY)

private theorem middleSeparation_le_left {C : Type*} [Category* C] [Abelian C]
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) :
    (middleSeparation S U V (T, F)).1 ≤ T := by
  rw [middleSeparation_fst]
  exact (extensionSubcategory_mono inf_le_left hU).trans hTF.extensionSubcategory_heart_right.le

private theorem middleSeparation_le_right {C : Type*} [Category* C] [Abelian C]
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) (hV : V ≤ S) :
    (middleSeparation S U V (T, F)).2 ≤ F := by
  rw [middleSeparation_snd]
  exact (extensionSubcategory_mono hV inf_le_right).trans hTF.extensionSubcategory_heart_left.le

end Helpers

/-! ### Canonical Pair Lemma -/

section CanonicalPairLemma

variable {C : Type*} [Category* C] [Abelian C]

/-- If the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is
a Dickson torsion pair, then `(T, F)` is canonical. -/
theorem isCanonicalPair_of_isDicksonTorsionPair_middleSeparation
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S)
    (hMut : Abelian.IsDicksonTorsionPair
      (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2) :
    IsCanonicalPair T F := by
  rw [isCanonicalPair_iff]
  refine eq_top_iff.mpr fun M _ ↦ ?_
  rcases hMut.exists_shortExact M with ⟨E, rfl, hE, hX, hY⟩
  exact extensionSubcategory_iff.mpr ⟨E, rfl, hE,
    middleSeparation_le_left hTF hU _ hX, middleSeparation_le_right hTF hV _ hY⟩

/-- In a well-powered abelian category with coproducts, if the middle `(S, U, V)`-separation of
an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is a torsion theory, then `(T, F)` is
canonical. -/
theorem isCanonicalPair_of_isMiddleHeartMutation_of_wellPowered
    {S T F U V : ObjectProperty C} [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S)
    (hMut : IsMiddleHeartMutation S U V (T, F)) :
    IsCanonicalPair T F := by
  rw [isMiddleHeartMutation_def] at hMut
  exact isCanonicalPair_of_isDicksonTorsionPair_middleSeparation hTF hU hV
    (isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}.mpr hMut)

/-- In `ModuleCat R`, if `(T, F)` has the middle mutation at `(S, U, V)` with `U, V ≤ S`, then
`(T, F)` is canonical. -/
theorem isCanonicalPair_of_isMiddleHeartMutation {R : Type u} [Ring R]
    {S T F U V : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S) (hMut : IsMiddleHeartMutation S U V (T, F)) :
    IsCanonicalPair T F := by
  rw [isMiddleHeartMutation_def] at hMut
  exact isCanonicalPair_of_isDicksonTorsionPair_middleSeparation hTF hU hV
    (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hMut)

end CanonicalPairLemma

/-! ### Canonical Heart Lemma -/

section CanonicalHeartLemma

variable {C : Type*} [Category* C] [Abelian C]

/-- If the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is
a Dickson torsion pair, then `S` is left canonical for `T`. -/
theorem isLeftCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S)
    (hMut : Abelian.IsDicksonTorsionPair
      (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2) :
    IsLeftCanonicalHeart S T := by
  have := hTF.isSerreClass
  rw [isLeftCanonicalHeart_iff]
  refine le_antisymm hTF.left_canonical_le fun M hTM ↦ ?_
  rcases hMut.exists_shortExact M with ⟨E₀, rfl, hE₀, hX, hY⟩
  rw [middleSeparation_fst, extensionSubcategory_iff_exists_shortExact] at hX
  rw [middleSeparation_snd, extensionSubcategory_iff_exists_shortExact] at hY
  rcases hX with ⟨T', U₀, i₁, p₁, w₁, hS₁, hT', hU₀⟩
  rcases hY with ⟨V₀, F', i₂, p₂, w₂, hS₂, hV₀, hF'⟩
  have := hE₀.epi_g
  have := hS₂.epi_g
  have : Epi (E₀.g ≫ p₂) := epi_comp E₀.g p₂
  have himS : S (Limits.image (E₀.g ≫ p₂)) := hTF.image_mem (E₀.g ≫ p₂) hTM hF'.2
  have : Epi (Limits.image.ι (E₀.g ≫ p₂)) := Limits.epi_image_of_epi (E₀.g ≫ p₂)
  have : IsIso (Limits.image.ι (E₀.g ≫ p₂)) := isIso_of_mono_of_epi _
  have hSF' : S F' := S.prop_of_iso (asIso (Limits.image.ι (E₀.g ≫ p₂))) himS
  have hid : (𝟙 F' : F' ⟶ F') = 0 := (S.rightOrthogonal_iff F').mp hF'.1 (𝟙 F') hSF'
  have hZF' : IsZero F' := (IsZero.iff_id_eq_zero F').mpr hid
  have : IsIso i₂ := hS₂.isIso_f_iff.mpr hZF'
  have hw₀' : E₀.f ≫ (E₀.g ≫ inv i₂) = 0 := by rw [← Category.assoc, E₀.zero, zero_comp]
  let e : E₀ ≅ ShortComplex.mk E₀.f (E₀.g ≫ inv i₂) hw₀' :=
    ShortComplex.isoMk (Iso.refl E₀.X₁) (Iso.refl E₀.X₂) (asIso i₂).symm (by simp) (by simp)
  have hE₀' : (ShortComplex.mk E₀.f (E₀.g ≫ inv i₂) hw₀').ShortExact :=
    ShortComplex.shortExact_of_iso e hE₀
  obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, -, -⟩ :=
    (TauCeti.ExactStructure.abelian C).exists_conflation_comp
      ((TauCeti.ExactStructure.abelian_conflation _).mpr hS₁)
      ((TauCeti.ExactStructure.abelian_conflation _).mpr hE₀')
  have hQ₁' : (ShortComplex.mk (i₁ ≫ E₀.f) c hc).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp hQ₁
  have hQ₂' : (ShortComplex.mk α β hβ).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp hQ₂
  have hSQ : S Q := S.prop_X₂_of_shortExact hQ₂' (hU _ hU₀) (hV _ hV₀)
  exact extensionSubcategory_iff.mpr
    ⟨ShortComplex.mk (i₁ ≫ E₀.f) c hc, rfl, hQ₁', hT', ⟨hTF.le_left Q hSQ, hSQ⟩⟩

/-- If the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is
a Dickson torsion pair, then `S` is right canonical for `F`. -/
theorem isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S)
    (hMut : Abelian.IsDicksonTorsionPair
      (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2) :
    IsRightCanonicalHeart S F := by
  have := hTF.isSerreClass
  rw [isRightCanonicalHeart_iff]
  refine le_antisymm hTF.right_canonical_le fun M hFM ↦ ?_
  rcases hMut.exists_shortExact M with ⟨E₀, rfl, hE₀, hX, hY⟩
  rw [middleSeparation_fst, extensionSubcategory_iff_exists_shortExact] at hX
  rw [middleSeparation_snd, extensionSubcategory_iff_exists_shortExact] at hY
  rcases hX with ⟨T', U₀, i₁, p₁, w₁, hS₁, hT', hU₀⟩
  rcases hY with ⟨V₀, F', i₂, p₂, w₂, hS₂, hV₀, hF'⟩
  have := hE₀.mono_f
  have := hS₁.mono_f
  have : Mono (i₁ ≫ E₀.f) := mono_comp i₁ E₀.f
  have himS : S (Limits.image (i₁ ≫ E₀.f)) := hTF.image_mem (i₁ ≫ E₀.f) hT'.1 hFM
  have hST' : S T' := S.prop_of_iso (Limits.imageMonoIsoSource (i₁ ≫ E₀.f)) himS
  have hid : (𝟙 T' : T' ⟶ T') = 0 := (S.leftOrthogonal_iff T').mp hT'.2 (𝟙 T') hST'
  have hZT' : IsZero T' := (IsZero.iff_id_eq_zero T').mpr hid
  have : IsIso p₁ := hS₁.isIso_g_iff.mpr hZT'
  have hw₀' : (inv p₁ ≫ E₀.f) ≫ E₀.g = 0 := by rw [Category.assoc, E₀.zero, comp_zero]
  let e : E₀ ≅ ShortComplex.mk (inv p₁ ≫ E₀.f) E₀.g hw₀' :=
    ShortComplex.isoMk (asIso p₁) (Iso.refl E₀.X₂) (Iso.refl E₀.X₃) (by simp) (by simp)
  have hE₀' : (ShortComplex.mk (inv p₁ ≫ E₀.f) E₀.g hw₀').ShortExact :=
    ShortComplex.shortExact_of_iso e hE₀
  obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, -, -⟩ :=
    (TauCeti.ExactStructure.abelian C).exists_conflation_comp'
      ((TauCeti.ExactStructure.abelian_conflation _).mpr hS₂)
      ((TauCeti.ExactStructure.abelian_conflation _).mpr hE₀')
  have hQ₁' : (ShortComplex.mk c (E₀.g ≫ p₂) hc).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp hQ₁
  have hQ₂' : (ShortComplex.mk β α hβ).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp hQ₂
  have hSQ : S Q := S.prop_X₂_of_shortExact hQ₂' (hU _ hU₀) (hV _ hV₀)
  exact extensionSubcategory_iff.mpr
    ⟨ShortComplex.mk c (E₀.g ≫ p₂) hc, rfl, hQ₁', ⟨hSQ, hTF.le_right Q hSQ⟩, hF'⟩

/-- If the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is
a Dickson torsion pair, then `S` is both left canonical for `T` and right canonical for `F`. -/
theorem isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S)
    (hMut : Abelian.IsDicksonTorsionPair
      (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2) :
    IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F :=
  ⟨isLeftCanonicalHeart_of_isDicksonTorsionPair_middleSeparation hTF hU hV hMut,
    isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation hTF hU hV hMut⟩

/-- In a well-powered abelian category with coproducts, if `(T, F)` has the middle mutation at
`(S, U, V)` with `U, V ≤ S`, then `S` is left canonical for `T` and right canonical for `F`. -/
theorem isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation_of_wellPowered
    {S T F U V : ObjectProperty C} [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S)
    (hMut : IsMiddleHeartMutation S U V (T, F)) :
    IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
  rw [isMiddleHeartMutation_def] at hMut
  exact isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
    hTF hU hV (isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}.mpr hMut)

/-- In `ModuleCat R`, if `(T, F)` has the middle mutation at `(S, U, V)` with `U, V ≤ S`, then
`S` is left canonical for `T` and right canonical for `F`. -/
theorem isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation
    {R : Type u} [Ring R] {S T F U V : ObjectProperty (ModuleCat.{v} R)}
    (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S)
    (hMut : IsMiddleHeartMutation S U V (T, F)) :
    IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
  rw [isMiddleHeartMutation_def] at hMut
  exact isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
    hTF hU hV (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hMut)

end CanonicalHeartLemma

/-! ### Torsion-Pair-in-Heart Lemma -/

section TorsionPairHeartLemma

variable {C : Type*} [Category* C] [Abelian C]

/-- If the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)` (with `U, V ≤ S`) is
a Dickson torsion pair, then `Hom(U, V) = 0` and `extensionSubcategory U V = S`. -/
theorem hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S)
    (hMut : Abelian.IsDicksonTorsionPair
      (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2) :
    (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  have := hTF.isSerreClass
  have hZ_TL : (T ⊓ S.leftOrthogonal).ContainsZero :=
    ⟨⟨0, isZero_zero C, hTF.le_left 0 (S.prop_of_isZero (isZero_zero C)),
      S.leftOrthogonal_of_isZero (isZero_zero C)⟩⟩
  have hZ_RF : (S.rightOrthogonal ⊓ F).ContainsZero :=
    ⟨⟨0, isZero_zero C, S.rightOrthogonal_of_isZero (isZero_zero C),
      hTF.le_right 0 (S.prop_of_isZero (isZero_zero C))⟩⟩
  refine ⟨fun u v φ hu hv ↦ ?_, le_antisymm ?_ fun M hSM ↦ ?_⟩
  · have hu' : (middleSeparation S U V (T, F)).1 u :=
      middleSeparation_fst S U V (T, F) ▸
        le_extensionSubcategory_right (T ⊓ S.leftOrthogonal) U u hu
    have hv' : (middleSeparation S U V (T, F)).2 v :=
      middleSeparation_snd S U V (T, F) ▸
        le_extensionSubcategory_left V (S.rightOrthogonal ⊓ F) v hv
    exact hMut.hom_eq_zero φ hu' hv'
  · intro M hM
    rcases extensionSubcategory_iff.mp hM with ⟨E, rfl, hE, hEU, hEV⟩
    exact S.prop_X₂_of_shortExact hE (hU _ hEU) (hV _ hEV)
  · rcases hMut.exists_shortExact M with ⟨E₀, rfl, hE₀, hX, hY⟩
    rw [middleSeparation_fst, extensionSubcategory_iff_exists_shortExact] at hX
    rw [middleSeparation_snd, extensionSubcategory_iff_exists_shortExact] at hY
    rcases hX with ⟨T', U₀, i₁, p₁, w₁, hS₁, hT', hU₀⟩
    rcases hY with ⟨V₀, F', i₂, p₂, w₂, hS₂, hV₀, hF'⟩
    have := hE₀.mono_f
    have hi₁ : i₁ ≫ E₀.f = 0 := (S.leftOrthogonal_iff T').mp hT'.2 (i₁ ≫ E₀.f) hSM
    have hi₁_zero : i₁ = 0 := (cancel_mono E₀.f).mp (by rw [hi₁, zero_comp])
    have : IsIso p₁ := hS₁.isIso_g_of_f_eq_zero hi₁_zero
    have := hE₀.epi_g
    have hp₂ : E₀.g ≫ p₂ = 0 := (S.rightOrthogonal_iff F').mp hF'.1 (E₀.g ≫ p₂) hSM
    have hp₂_zero : p₂ = 0 := (cancel_epi E₀.g).mp (by rw [hp₂, comp_zero])
    have : IsIso i₂ := hS₂.isIso_f_of_g_eq_zero hp₂_zero
    have hw' : (inv p₁ ≫ E₀.f) ≫ (E₀.g ≫ inv i₂) = 0 := by
      rw [Category.assoc, E₀.zero_assoc, zero_comp, comp_zero]
    let e : E₀ ≅ ShortComplex.mk (inv p₁ ≫ E₀.f) (E₀.g ≫ inv i₂) hw' :=
      ShortComplex.isoMk (asIso p₁) (Iso.refl E₀.X₂) (asIso i₂).symm (by simp) (by simp)
    exact extensionSubcategory_iff.mpr
      ⟨ShortComplex.mk (inv p₁ ≫ E₀.f) (E₀.g ≫ inv i₂) hw', rfl,
        ShortComplex.shortExact_of_iso e hE₀, hU₀, hV₀⟩

/-- In a well-powered abelian category with coproducts, if `(T, F)` has the middle mutation at
`(S, U, V)` with `U, V ≤ S`, then `Hom(U, V) = 0` and `extensionSubcategory U V = S`. -/
theorem hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation_of_wellPowered
    {S T F U V : ObjectProperty C} [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S)
    (hMut : IsMiddleHeartMutation S U V (T, F)) :
    (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  rw [isMiddleHeartMutation_def] at hMut
  exact hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair hTF hU hV
    (isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}.mpr hMut)

/-- In `ModuleCat R`, if `(T, F)` has the middle mutation at `(S, U, V)` with `U, V ≤ S`, then
`Hom_R(U, V) = 0` and `extensionSubcategory U V = S`. -/
theorem hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation
    {R : Type u} [Ring R] {S T F U V : ObjectProperty (ModuleCat.{v} R)}
    (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S)
    (hMut : IsMiddleHeartMutation S U V (T, F)) :
    (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧
      extensionSubcategory U V = S := by
  rw [isMiddleHeartMutation_def] at hMut
  exact hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair hTF hU hV
    (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hMut)

end TorsionPairHeartLemma

/-! ### The Middle Mutation Theorem -/

section MiddleMutationTheorem

variable {C : Type*} [Category* C] [Abelian C]

/-- Characterization of when the middle `(S, U, V)`-separation of an `S`-torsion theory `(T, F)`
(with `U, V ≤ S`) is a Dickson torsion pair in an abelian category. -/
theorem isDicksonTorsionPair_middleSeparation_iff
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S) :
    Abelian.IsDicksonTorsionPair
        (middleSeparation S U V (T, F)).1 (middleSeparation S U V (T, F)).2 ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F ∧
        (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  constructor
  · intro hMut
    obtain ⟨hL, hR⟩ :=
      isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation
        hTF hU hV hMut
    obtain ⟨hUV0, hUVS⟩ :=
      hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair hTF hU hV hMut
    exact ⟨isCanonicalPair_of_isDicksonTorsionPair_middleSeparation hTF hU hV hMut,
      hL, hR, hUV0, hUVS⟩
  · rintro ⟨hCan, hL, hR, hUV0, hUVS⟩
    have := hTF.isSerreClass
    rw [middleSeparation_fst, middleSeparation_snd]
    refine Abelian.IsDicksonTorsionPair.of_exists_shortExact ?_ ?_
    · intro A B φ hA hB
      rcases extensionSubcategory_iff_exists_shortExact.mp hA with
        ⟨T', U₀, α, β, w₁, hS₁, hT', hU₀⟩
      rcases extensionSubcategory_iff_exists_shortExact.mp hB with
        ⟨V₀, F', γ, δ, w₂, hS₂, hV₀, hF'⟩
      have hS_im : S (Limits.image (α ≫ φ ≫ δ)) := hTF.image_mem (α ≫ φ ≫ δ) hT'.1 hF'.2
      have hiota : Limits.image.ι (α ≫ φ ≫ δ) = 0 :=
        (S.rightOrthogonal_iff F').mp hF'.1 _ hS_im
      have hcomp : α ≫ φ ≫ δ = 0 := by
        rw [← Limits.image.fac (α ≫ φ ≫ δ), hiota, comp_zero]
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hS₂.fIsKernel (α ≫ φ)
        (by rw [Category.assoc, hcomp])
      have hl0 : l = 0 := (S.leftOrthogonal_iff T').mp hT'.2 l (hV _ hV₀)
      have hαφ : α ≫ φ = 0 := by rw [← hl, hl0, zero_comp]
      obtain ⟨μ, hμ⟩ := CokernelCofork.IsColimit.desc' hS₁.gIsCokernel φ hαφ
      have hμδ : μ ≫ δ = 0 := (S.rightOrthogonal_iff F').mp hF'.1 (μ ≫ δ) (hU _ hU₀)
      obtain ⟨ν, hν⟩ := KernelFork.IsLimit.lift' hS₂.fIsKernel μ hμδ
      have hν0 : ν = 0 := hUV0 ν hU₀ hV₀
      rw [← hμ, ← hν, hν0, zero_comp, comp_zero]
    · have hXY_top :
          extensionSubcategory
            (extensionSubcategory (T ⊓ S.leftOrthogonal) U)
            (extensionSubcategory V (S.rightOrthogonal ⊓ F)) = ⊤ := by
        refine eq_top_iff.mpr ?_
        calc
          (⊤ : ObjectProperty C) = extensionSubcategory T F := (isCanonicalPair_iff.mp hCan).symm
          _ = extensionSubcategory
                (extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S))
                (extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F)) := by
              rw [isLeftCanonicalHeart_iff.mp hL, isRightCanonicalHeart_iff.mp hR]
          _ ≤ extensionSubcategory
                (extensionSubcategory (T ⊓ S.leftOrthogonal) S)
                (extensionSubcategory S (S.rightOrthogonal ⊓ F)) :=
              extensionSubcategory_mono
                (extensionSubcategory_mono_right _ inf_le_right)
                (extensionSubcategory_mono_left inf_le_left _)
          _ = extensionSubcategory (T ⊓ S.leftOrthogonal)
                (extensionSubcategory S (extensionSubcategory S (S.rightOrthogonal ⊓ F))) :=
              extensionSubcategory_assoc _ _ _
          _ = extensionSubcategory (T ⊓ S.leftOrthogonal)
                (extensionSubcategory (extensionSubcategory S S) (S.rightOrthogonal ⊓ F)) :=
              congrArg (extensionSubcategory (T ⊓ S.leftOrthogonal))
                (extensionSubcategory_assoc S S (S.rightOrthogonal ⊓ F)).symm
          _ = extensionSubcategory (T ⊓ S.leftOrthogonal)
                (extensionSubcategory S (S.rightOrthogonal ⊓ F)) := by
              rw [extensionSubcategory_self S]
          _ = extensionSubcategory (T ⊓ S.leftOrthogonal)
                (extensionSubcategory (extensionSubcategory U V) (S.rightOrthogonal ⊓ F)) := by
              rw [hUVS]
          _ = extensionSubcategory (T ⊓ S.leftOrthogonal)
                (extensionSubcategory U (extensionSubcategory V (S.rightOrthogonal ⊓ F))) := by
              rw [extensionSubcategory_assoc]
          _ = extensionSubcategory
                (extensionSubcategory (T ⊓ S.leftOrthogonal) U)
                (extensionSubcategory V (S.rightOrthogonal ⊓ F)) :=
              (extensionSubcategory_assoc _ _ _).symm
      intro M
      have hM : extensionSubcategory
          (extensionSubcategory (T ⊓ S.leftOrthogonal) U)
          (extensionSubcategory V (S.rightOrthogonal ⊓ F)) M := hXY_top ▸ trivial
      rcases extensionSubcategory_iff_exists_shortExact.mp hM with
        ⟨X, Y, σ, τ, w, hS, hX, hY⟩
      exact ⟨X, Y, σ, τ, w, hS, hX, hY⟩

/-- **Theorem** in well-powered abelian categories with coproducts:
an `S`-torsion theory `(T, F)` has the middle mutation at `(S, U, V)` (with `U, V ≤ S`) if and
only if `(T, F)` is canonical, `S` is left and right canonical, `Hom(U, V) = 0`, and
`U * V = S`. -/
theorem isMiddleHeartMutation_iff_of_wellPowered
    {S T F U V : ObjectProperty C} [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S) :
    IsMiddleHeartMutation S U V (T, F) ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F ∧
        (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  rw [isMiddleHeartMutation_def, ← isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}]
  exact isDicksonTorsionPair_middleSeparation_iff hTF hU hV

/-- **Theorem** in `ModuleCat R`: an `S`-torsion theory `(T, F)`
has the middle mutation at `(S, U, V)` (with `U, V ≤ S`) if and only if `(T, F)` is canonical,
`S` is left and right canonical, `Hom_R(U, V) = 0`, and `U * V = S`. -/
theorem isMiddleHeartMutation_moduleCat_iff {R : Type u} [Ring R]
    {S T F U V : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S) :
    IsMiddleHeartMutation S U V (T, F) ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F ∧
        (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧
        extensionSubcategory U V = S := by
  rw [isMiddleHeartMutation_def, ← isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  exact isDicksonTorsionPair_middleSeparation_iff hTF hU hV

end MiddleMutationTheorem

/-! ### Middle `S`-Mutation of an Ordinary Torsion Theory -/

section MiddleSerreMutationCorollary

variable {C : Type*} [Category* C] [Abelian C]

/-- Characterization of when the connected middle `(S, U, V)`-separation of a Dickson torsion
pair `(X, Y)` (with `U, V ≤ S`) is a Dickson torsion pair. -/
theorem isDicksonTorsionPair_middleConnectedSeparation_iff
    {S X Y U V : ObjectProperty C} [S.IsSerreClass]
    (hU : U ≤ S) (hV : V ≤ S) (hXY : Abelian.IsDicksonTorsionPair X Y) :
    Abelian.IsDicksonTorsionPair
        (middleConnectedSeparation S U V (X, Y)).1
        (middleConnectedSeparation S U V (X, Y)).2 ↔
      IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 ∧
        IsRightCanonicalHeart S (serreConnection S (X, Y)).2 ∧
        (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  have hTF := isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  have hCan := isCanonicalPair_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  rw [middleConnectedSeparation_def, isDicksonTorsionPair_middleSeparation_iff hTF hU hV]
  exact ⟨fun ⟨_, hL, hR, hUV0, hUVS⟩ ↦ ⟨hL, hR, hUV0, hUVS⟩,
    fun ⟨hL, hR, hUV0, hUVS⟩ ↦ ⟨hCan, hL, hR, hUV0, hUVS⟩⟩

/-- **Corollary** in well-powered abelian categories with
coproducts: an ordinary torsion theory `(X, Y)` has the middle `(S, U, V)`-mutation (with
`U, V ≤ S`) iff the heart `S` of `Φ_S(X, Y)` is left and right canonical, `Hom(U, V) = 0`, and
`U * V = S`. -/
theorem isMiddleSerreMutation_iff_of_wellPowered
    {S X Y U V : ObjectProperty C} [S.IsSerreClass]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    (hU : U ≤ S) (hV : V ≤ S) (hXY : Abelian.TorsionTheory X Y) :
    IsMiddleSerreMutation S U V (X, Y) ↔
      IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 ∧
        IsRightCanonicalHeart S (serreConnection S (X, Y)).2 ∧
        (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S := by
  have hXY' : Abelian.IsDicksonTorsionPair X Y :=
    isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}.mpr hXY
  rw [isMiddleSerreMutation_def, ← isDicksonTorsionPair_iff_torsionTheory_wellPowered.{w}]
  exact isDicksonTorsionPair_middleConnectedSeparation_iff (S := S) hU hV hXY'

/-- **Corollary** in `ModuleCat R`: a torsion theory
`(X, Y)` has the middle `(S, U, V)`-mutation (with `U, V ≤ S`) iff the heart `S` of `Φ_S(X, Y)`
is left and right canonical, `Hom_R(U, V) = 0`, and `U * V = S`. -/
theorem isMiddleSerreMutation_moduleCat_iff {R : Type u} [Ring R]
    {S X Y U V : ObjectProperty (ModuleCat.{v} R)} [S.IsSerreClass]
    (hU : U ≤ S) (hV : V ≤ S) (hXY : Abelian.TorsionTheory X Y) :
    IsMiddleSerreMutation S U V (X, Y) ↔
      IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 ∧
        IsRightCanonicalHeart S (serreConnection S (X, Y)).2 ∧
        (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧
        extensionSubcategory U V = S := by
  have hXY' : Abelian.IsDicksonTorsionPair X Y :=
    isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hXY
  rw [isMiddleSerreMutation_def, ← isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  exact isDicksonTorsionPair_middleConnectedSeparation_iff (S := S) hU hV hXY'

end MiddleSerreMutationCorollary

end Papers.arxiv_2405_14152
