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

public import Papers.arxiv_2405_14152.MiddleMutation
public import Papers.arxiv_2405_14152.StableHeart
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Support-Torsion Mutation Example and Concrete Witnesses

This module formalizes `Example \ref{example-mutations}` from Section 5 of Takeshi Yoshizawa,
*Mutations of ordinary torsion theories and generalized torsion theories connected by a Serre
subcategory* (`arXiv:2405.14152`), constructing the full six-part family of support-torsion
mutations over commutative Noetherian local rings together with concrete non-vacuity and pairwise
separation witnesses over $\mathbb{Z}_{(2)}$.

## Main declarations

* `Papers.arxiv_2405_14152.example_isSerreTorsionTheory_and_isCanonicalPair`,
  `Papers.arxiv_2405_14152.example_rightOrthogonal_inter_eq`,
  `Papers.arxiv_2405_14152.example_isRightCanonicalHeart_and_rightMutation`,
  `Papers.arxiv_2405_14152.example_leftMutation_tfae`,
  `Papers.arxiv_2405_14152.example_leftSeparation_eq_isZero_top`,
  `Papers.arxiv_2405_14152.example_middle_heart_pair`,
  `Papers.arxiv_2405_14152.example_middleMutation_iff`,
  `Papers.arxiv_2405_14152.example_middleSeparation_eq_of_isLeftCanonicalHeart`,
  `Papers.arxiv_2405_14152.example_mutations_subset`:
  all six parts of the support-torsion mutation example over commutative Noetherian local rings.
* `Papers.arxiv_2405_14152.int_span_two_isPrime`, `Papers.arxiv_2405_14152.IntLocTwo`,
  `Papers.arxiv_2405_14152.intLocTwo_mutations_pairwise_ne`,
  `Papers.arxiv_2405_14152.intLocTwo_proper_stable_serre_witness`:
  concrete non-vacuity and pairwise separation witnesses over
  `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.

## Source correspondence

* Section `\label{section-example}` (`main.tex`,
  lines 1770–1979):
  - `\label{example-mutations}`:
    - (1): `example_isSerreTorsionTheory_and_isCanonicalPair`.
    - (2): `example_rightOrthogonal_inter_eq`,
      `example_isRightCanonicalHeart_and_rightMutation`.
    - (3): `example_leftMutation_tfae`, `example_leftSeparation_eq_isZero_top`.
    - (4): `example_middle_heart_pair`.
    - (5): `example_middleMutation_iff`, `example_middleSeparation_eq_of_isLeftCanonicalHeart`.
    - (6): `example_mutations_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v

/-! ### Support-Torsion Mutation Example -/

section SupportTorsionExample

private lemma support_quotient_maximalIdeal_eq {R : Type u} [CommRing R] [IsLocalRing R] :
    Module.support R (R ⧸ IsLocalRing.maximalIdeal R) =
      {⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩} := by
  rw [Module.support_quotient_ideal]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff,
    PrimeSpectrum.ext_iff]
  exact ⟨fun hle ↦ ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le p.isPrime.ne_top hle).symm,
    fun heq ↦ heq ▸ le_rfl⟩

private lemma quotient_maximalIdeal_mem_supportTorsionClass
    {R : Type u} [CommRing R] [IsLocalRing R]
    {W : Set (PrimeSpectrum R)} (hW : StableUnderSpecialization W) (hWne : W.Nonempty) :
    supportTorsionClass.{u, u} W (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) := by
  obtain ⟨p, hpW⟩ := hWne
  let mSpec : PrimeSpectrum R :=
    ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  have hle : p ≤ mSpec := IsLocalRing.le_maximalIdeal p.isPrime.ne_top
  have hmW : mSpec ∈ W := hW ((PrimeSpectrum.le_iff_specializes p mSpec).mp hle) hpW
  rw [supportTorsionClass_iff_support_subset, support_quotient_maximalIdeal_eq]
  exact Set.singleton_subset_iff.mpr hmW

private lemma exists_injectiveEnvelope_quotient_maximalIdeal_mem_supportTorsion
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {W : Set (PrimeSpectrum R)} (hW : StableUnderSpecialization W) (hWne : W.Nonempty) :
    ∃ (E : ModuleCat.{v} R) (ι : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] E),
      TauCeti.IsInjectiveEnvelope ι ∧ supportTorsionClass.{u, v} W E := by
  have : IsStableSerreClass (supportTorsionClass.{u, v} W) :=
    isStableSerreClass_supportTorsionClass hW
  let Q₀ : ModuleCat.{v} R := ModuleCat.of R (Shrink.{v} (R ⧸ IsLocalRing.maximalIdeal R))
  have eQ : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] Q₀ :=
    (Shrink.linearEquiv R (R ⧸ IsLocalRing.maximalIdeal R)).symm
  have hQ_supp : Module.support R Q₀ =
      {⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩} := by
    rw [← eQ.support_eq, support_quotient_maximalIdeal_eq]
  have hSQ : supportTorsionClass.{u, v} W Q₀ := by
    obtain ⟨p, hpW⟩ := hWne
    let mSpec : PrimeSpectrum R :=
      ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
    have hle : p ≤ mSpec := IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    have hmW : mSpec ∈ W := hW ((PrimeSpectrum.le_iff_specializes p mSpec).mp hle) hpW
    rw [supportTorsionClass_iff_support_subset, hQ_supp]
    exact Set.singleton_subset_iff.mpr hmW
  obtain ⟨E, _, _, ι₀, hι₀⟩ := TauCeti.exists_isInjectiveEnvelope R Q₀
  let EM : ModuleCat.{v} R := ModuleCat.of R E
  have hSE : supportTorsionClass.{u, v} W EM :=
    IsStableSerreClass.prop_of_injectiveHull hι₀ hSQ
  exact ⟨EM, ι₀ ∘ₗ eQ.toLinearMap,
    hι₀.comp eQ.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top), hSE⟩

variable {R : Type u} [CommRing R]

/-- **`Example \ref{example-mutations}` (1)**: `(T, F) = (T_V * T_W, T_W * F_V)` is a canonical
`T_W`-torsion theory. -/
theorem example_isSerreTorsionTheory_and_isCanonicalPair
    (V W : Set (PrimeSpectrum R)) :
    IsSerreTorsionTheory (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))
        (extensionSubcategory (supportTorsionClass.{u, v} W) (supportTorsionFreeClass.{u, v} V)) ∧
      IsCanonicalPair
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))
        (extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) := by
  have hTT := torsionTheory_supportTorsion.{u, v} (R := R) V
  exact ⟨by simpa only [serreConnection_fst, serreConnection_snd] using
      isSerreTorsionTheory_serreConnection (S := supportTorsionClass.{u, v} W) hTT,
    by simpa only [serreConnection_fst, serreConnection_snd] using
      isCanonicalPair_serreConnection (S := supportTorsionClass.{u, v} W) hTT⟩

/-- **`Example \ref{example-mutations}` (2), orthogonal formula**:
`T_W^⊥ ∩ (T_W * F_V) = F_V ∩ F_W`. -/
theorem example_rightOrthogonal_inter_eq
    (V W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).rightOrthogonal ⊓
        extensionSubcategory (supportTorsionClass.{u, v} W) (supportTorsionFreeClass.{u, v} V) =
      supportTorsionFreeClass.{u, v} V ⊓ supportTorsionFreeClass.{u, v} W := by
  rw [← supportTorsionFreeClass_eq_rightOrthogonal.{u, v} W]
  refine le_antisymm ?_ (le_inf inf_le_right
    (inf_le_left.trans (le_extensionSubcategory_right _ _)))
  rintro M ⟨hFW, hExt⟩
  rcases extensionSubcategory_iff.mp hExt with ⟨E, rfl, hE, hT, hFV⟩
  have hzero : E.f = 0 := hom_eq_zero_of_supportTorsion_of_supportTorsionFree E.f hT hFW
  have : IsIso E.g := hE.isIso_g_of_f_eq_zero hzero
  exact ⟨(supportTorsionFreeClass.{u, v} V).prop_of_iso (asIso E.g).symm hFV, hFW⟩

/-- **`Example \ref{example-mutations}` (2)**: for specialization-closed subsets `V, W`, the heart
`S = T_W` is right canonical for `F = T_W * F_V`, and `(T, S^⊥ ∩ F)` is a torsion theory. -/
theorem example_isRightCanonicalHeart_and_rightMutation [IsNoetherianRing R]
    {V W : Set (PrimeSpectrum R)}
    (hV : StableUnderSpecialization V) (hW : StableUnderSpecialization W) :
    IsRightCanonicalHeart (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) ∧
      Abelian.TorsionTheory
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))
        ((supportTorsionClass.{u, v} W).rightOrthogonal ⊓
          extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} V)) := by
  have hTF := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).1
  have hCan := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).2
  have hRight : IsRightCanonicalHeart (supportTorsionClass.{u, v} W)
      (extensionSubcategory (supportTorsionClass.{u, v} W)
        (supportTorsionFreeClass.{u, v} V)) := by
    rw [isRightCanonicalHeart_iff]
    refine le_antisymm hTF.right_canonical_le fun M hFM ↦ ?_
    rw [hTF.heart_inf_right, example_rightOrthogonal_inter_eq]
    rcases extensionSubcategory_iff_exists_shortExact.mp hFM with
      ⟨T₂, F₂, i₂, p₂, w₂, hE₂, hT₂, hF₂⟩
    let Q := Module.supportTorsion W F₂
    let S₁ := Q.quotientShortComplex
    have hS₁ : S₁.ShortExact := Q.shortExact_quotientShortComplex
    obtain ⟨T₃, c, α, β, hc, hβ, hQ₁, hQ₂, -, -⟩ :=
      (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).exists_conflation_comp'
        ((TauCeti.ExactStructure.abelian_conflation _).mpr hS₁)
        ((TauCeti.ExactStructure.abelian_conflation _).mpr hE₂)
    have hQ₁' : (ShortComplex.mk c (p₂ ≫ S₁.g) hc).ShortExact :=
      (TauCeti.ExactStructure.abelian_conflation _).mp hQ₁
    have hQ₂' : (ShortComplex.mk β α hβ).ShortExact :=
      (TauCeti.ExactStructure.abelian_conflation _).mp hQ₂
    have hT₃ : supportTorsionClass.{u, v} W T₃ := by
      have hExt : extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionClass.{u, v} W) T₃ :=
        extensionSubcategory_iff.mpr ⟨ShortComplex.mk β α hβ, rfl, hQ₂', hT₂,
          supportTorsionClass_iff_isSupportTorsion.mpr
            (Module.isSupportTorsion_supportTorsion W F₂)⟩
      rwa [extensionSubcategory_self] at hExt
    have hQuotFW : supportTorsionFreeClass.{u, v} W S₁.X₃ :=
      supportTorsionFreeClass_iff_isSupportTorsionfree.mpr
        (Module.isSupportTorsionfree_quotient_supportTorsion W F₂)
    have hQuotFV : supportTorsionFreeClass.{u, v} V S₁.X₃ := by
      rw [supportTorsionFreeClass_iff_disjoint_associatedPrimeSpectrum hV]
      have hAss : Module.associatedPrimeSpectrum R F₂ =
          Module.associatedPrimeSpectrum R S₁.X₁ ∪
            Module.associatedPrimeSpectrum R S₁.X₃ :=
        associatedPrimeSpectrum_eq_union_supportTorsion hW (M := F₂)
      exact Disjoint.mono_left (hAss ▸ Set.subset_union_right)
        ((supportTorsionFreeClass_iff_disjoint_associatedPrimeSpectrum hV).mp hF₂)
    exact extensionSubcategory_iff.mpr
      ⟨ShortComplex.mk c (p₂ ≫ S₁.g) hc, rfl, hQ₁', hT₃, ⟨hQuotFV, hQuotFW⟩⟩
  refine ⟨hRight, ?_⟩
  have hMut := (isRightHeartMutation_moduleCat_iff hTF).mpr ⟨hCan, hRight⟩
  rwa [isRightHeartMutation_iff] at hMut

/-- **`Example \ref{example-mutations}` (3)**: for nonempty specialization-closed `W`,
`Ψ^L_S(T, F)` is a torsion theory iff `S` is left canonical for `T` iff `T = S`. -/
theorem example_leftMutation_tfae [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    (V : Set (PrimeSpectrum R)) {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) (hWne : W.Nonempty) :
    List.TFAE [
      IsLeftHeartMutation (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W),
          extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} V)),
      IsLeftCanonicalHeart (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W)),
      extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) =
        supportTorsionClass.{u, v} W
    ] := by
  have hTF := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).1
  have hCan := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).2
  obtain ⟨E, ι, hι, hSE⟩ :=
    exists_injectiveEnvelope_quotient_maximalIdeal_mem_supportTorsion.{u, v} hW hWne
  have h12 : IsLeftHeartMutation (supportTorsionClass.{u, v} W)
      (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W),
        extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) ↔
      IsLeftCanonicalHeart (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} V)
          (supportTorsionClass.{u, v} W)) := by
    rw [isLeftHeartMutation_moduleCat_iff hTF]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hCan, h⟩⟩
  have h23 : IsLeftCanonicalHeart (supportTorsionClass.{u, v} W)
      (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W)) ↔
      extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) =
        supportTorsionClass.{u, v} W :=
    isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope hTF hι hSE
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- **`Example \ref{example-mutations}` (3), explicit pair identity**: if `T = S`, then
`Ψ^L_S(T, F) = (0, R-Mod)`. -/
theorem example_leftSeparation_eq_isZero_top
    (V W : Set (PrimeSpectrum R))
    (hEq : extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) =
      supportTorsionClass.{u, v} W) :
    leftSeparation (supportTorsionClass.{u, v} W)
      (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W),
        extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) =
      (IsZero, ⊤) := by
  refine Prod.ext ?_ ?_
  · rw [leftSeparation_fst, hEq, inf_leftOrthogonal_eq_isZero]
  · rw [leftSeparation_snd]
    refine eq_top_iff.mpr fun M _ ↦ ?_
    have hM_top : extensionSubcategory (supportTorsionClass.{u, v} V)
        (supportTorsionFreeClass.{u, v} V) M :=
      extensionSubcategory_supportTorsion_supportTorsionFree.{u, v} V ▸ trivial
    have h_assoc : extensionSubcategory
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))
        (supportTorsionFreeClass.{u, v} V) =
        extensionSubcategory (supportTorsionClass.{u, v} V)
          (extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} V)) :=
      extensionSubcategory_assoc _ _ _
    have h_le : extensionSubcategory (supportTorsionClass.{u, v} V)
        (supportTorsionFreeClass.{u, v} V) ≤
        extensionSubcategory
          (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))
          (supportTorsionFreeClass.{u, v} V) :=
      extensionSubcategory_mono_left (le_extensionSubcategory_left _ _) _
    have h_mem : extensionSubcategory (supportTorsionClass.{u, v} V)
        (extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) M :=
      h_assoc ▸ h_le _ hM_top
    have h_sub : extensionSubcategory (supportTorsionClass.{u, v} V)
        (extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) ≤
        extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V) := by
      have h1 : supportTorsionClass.{u, v} V ≤ supportTorsionClass.{u, v} W :=
        (le_extensionSubcategory_left _ _).trans hEq.le
      have hTF := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).1
      exact (extensionSubcategory_mono_left h1 _).trans hTF.extensionSubcategory_heart_left.le
    exact h_sub _ h_mem

/-- **`Example \ref{example-mutations}` (4)**: for `U = S ∩ T_Z` and `V' = S ∩ F_Z`,
`Hom_R(U, V') = 0` and `U * V' = S`. -/
theorem example_middle_heart_pair (W Z : Set (PrimeSpectrum R)) :
    (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v),
        (supportTorsionClass.{u, v} W ⊓ supportTorsionClass.{u, v} Z) u →
        (supportTorsionClass.{u, v} W ⊓ supportTorsionFreeClass.{u, v} Z) v → φ = 0) ∧
      extensionSubcategory
          (supportTorsionClass.{u, v} W ⊓ supportTorsionClass.{u, v} Z)
          (supportTorsionClass.{u, v} W ⊓ supportTorsionFreeClass.{u, v} Z) =
        supportTorsionClass.{u, v} W := by
  refine ⟨fun _ _ φ hu hv ↦
      hom_eq_zero_of_supportTorsion_of_supportTorsionFree φ hu.2 hv.2,
    le_antisymm ?_ fun M hSM ↦ ?_⟩
  · exact (extensionSubcategory_mono inf_le_left inf_le_left).trans
      (extensionSubcategory_self (supportTorsionClass.{u, v} W)).le
  · let Q := Module.supportTorsion Z M
    have hQ : Q.quotientShortComplex.ShortExact := Q.shortExact_quotientShortComplex
    have hSX₁ : supportTorsionClass.{u, v} W Q.quotientShortComplex.X₁ :=
      (supportTorsionClass.{u, v} W).prop_of_mono Q.quotientShortComplex.f hSM
    have hSX₃ : supportTorsionClass.{u, v} W Q.quotientShortComplex.X₃ :=
      (supportTorsionClass.{u, v} W).prop_of_epi Q.quotientShortComplex.g hSM
    exact extensionSubcategory_iff.mpr ⟨Q.quotientShortComplex, rfl, hQ,
      ⟨hSX₁, supportTorsionClass_iff_isSupportTorsion.mpr
        (Module.isSupportTorsion_supportTorsion Z M)⟩,
      ⟨hSX₃, supportTorsionFreeClass_iff_isSupportTorsionfree.mpr
        (Module.isSupportTorsionfree_quotient_supportTorsion Z M)⟩⟩

/-- **`Example \ref{example-mutations}` (5)**: for `U = S ∩ T_Z` and `V' = S ∩ F_Z`,
`Ψ^M_{(S, U, V')}(T, F)` is a torsion theory iff `S` is left canonical for `T`. -/
theorem example_middleMutation_iff [IsNoetherianRing R]
    {V W : Set (PrimeSpectrum R)} (Z : Set (PrimeSpectrum R))
    (hV : StableUnderSpecialization V) (hW : StableUnderSpecialization W) :
    IsMiddleHeartMutation (supportTorsionClass.{u, v} W)
        (supportTorsionClass.{u, v} W ⊓ supportTorsionClass.{u, v} Z)
        (supportTorsionClass.{u, v} W ⊓ supportTorsionFreeClass.{u, v} Z)
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W),
          extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} V)) ↔
      IsLeftCanonicalHeart (supportTorsionClass.{u, v} W)
        (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W)) := by
  have hTF := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).1
  have hCan := (example_isSerreTorsionTheory_and_isCanonicalPair.{u, v} (R := R) V W).2
  have hRight := (example_isRightCanonicalHeart_and_rightMutation.{u, v} (R := R) hV hW).1
  obtain ⟨hUV0, hUVS⟩ := example_middle_heart_pair.{u, v} (R := R) W Z
  rw [isMiddleHeartMutation_moduleCat_iff hTF inf_le_left inf_le_left]
  exact ⟨fun h ↦ h.2.1, fun hL ↦ ⟨hCan, hL, hRight, hUV0, hUVS⟩⟩

/-- **`Example \ref{example-mutations}` (5), explicit component identities**: when `S` is left
canonical for `T` (with `W` nonempty and specialization-closed),
`Ψ^M_{(S, U, V')}(T, F) = (T_W ∩ T_Z, (T_W ∩ F_Z) * (F_V ∩ F_W))`. -/
theorem example_middleSeparation_eq_of_isLeftCanonicalHeart
    [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {V W : Set (PrimeSpectrum R)} (Z : Set (PrimeSpectrum R))
    (hW : StableUnderSpecialization W) (hWne : W.Nonempty)
    (hLeft : IsLeftCanonicalHeart (supportTorsionClass.{u, v} W)
      (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W))) :
    middleSeparation (supportTorsionClass.{u, v} W)
      (supportTorsionClass.{u, v} W ⊓ supportTorsionClass.{u, v} Z)
      (supportTorsionClass.{u, v} W ⊓ supportTorsionFreeClass.{u, v} Z)
      (extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W),
        extensionSubcategory (supportTorsionClass.{u, v} W)
          (supportTorsionFreeClass.{u, v} V)) =
      (supportTorsionClass.{u, v} W ⊓ supportTorsionClass.{u, v} Z,
        extensionSubcategory
          (supportTorsionClass.{u, v} W ⊓ supportTorsionFreeClass.{u, v} Z)
          (supportTorsionFreeClass.{u, v} V ⊓ supportTorsionFreeClass.{u, v} W)) := by
  have hEq : extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) =
      supportTorsionClass.{u, v} W :=
    ((example_leftMutation_tfae V hW hWne).out 2 3).mp hLeft
  have hLsep := example_leftSeparation_eq_isZero_top.{u, v} (R := R) V W hEq
  have h1 : extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) ⊓
      (supportTorsionClass.{u, v} W).leftOrthogonal = IsZero := by
    simpa only [leftSeparation_fst] using congrArg Prod.fst hLsep
  refine Prod.ext ?_ ?_
  · rw [middleSeparation_fst, h1, isZero_extensionSubcategory]
  · rw [middleSeparation_snd, example_rightOrthogonal_inter_eq]

/-- **`Example \ref{example-mutations}` (6)(a)–(d)**: when `V, Z ⊆ W` are specialization-closed
subsets with `W` nonempty:
- (a) `(T, F) = Φ_S(X, Y) = (T_W, R-Mod)`
- (b) `Ψ^{CL}_S(X, Y) = Ψ^L_S(T, F) = (0, R-Mod)` and is a torsion theory
- (c) `Ψ^{CR}_S(X, Y) = Ψ^R_S(T, F) = (T_W, F_W)` and is a torsion theory
- (d) `Ψ^{CM}_{(S, U, V')}(X, Y) = Ψ^M_{(S, U, V')}(T, F) = (T_Z, F_Z)` and is a torsion theory. -/
theorem example_mutations_subset [IsNoetherianRing R]
    {V W Z : Set (PrimeSpectrum R)}
    (hV : StableUnderSpecialization V) (hW : StableUnderSpecialization W)
    (hVW : V ⊆ W) (hZW : Z ⊆ W) :
    let X := supportTorsionClass.{u, v} V
    let Y := supportTorsionFreeClass.{u, v} V
    let S := supportTorsionClass.{u, v} W
    let U := S ⊓ supportTorsionClass.{u, v} Z
    let V' := S ⊓ supportTorsionFreeClass.{u, v} Z
    let T := extensionSubcategory X S
    let F := extensionSubcategory S Y
    (T, F) = (S, ⊤) ∧
      serreConnection S (X, Y) = (S, ⊤) ∧
      (leftConnectedSeparation S (X, Y) = (IsZero, ⊤) ∧
        leftSeparation S (T, F) = (IsZero, ⊤) ∧
        IsLeftSerreMutation S (X, Y) ∧ IsLeftHeartMutation S (T, F)) ∧
      (rightConnectedSeparation S (X, Y) = (S, supportTorsionFreeClass.{u, v} W) ∧
        rightSeparation S (T, F) = (S, supportTorsionFreeClass.{u, v} W) ∧
        IsRightSerreMutation S (X, Y) ∧ IsRightHeartMutation S (T, F)) ∧
      (middleConnectedSeparation S U V' (X, Y) =
          (supportTorsionClass.{u, v} Z, supportTorsionFreeClass.{u, v} Z) ∧
        middleSeparation S U V' (T, F) =
          (supportTorsionClass.{u, v} Z, supportTorsionFreeClass.{u, v} Z) ∧
        IsMiddleSerreMutation S U V' (X, Y) ∧ IsMiddleHeartMutation S U V' (T, F)) := by
  intro X Y S U V' T F
  have hT_eq : T = S := by
    dsimp [T, X, S]
    rw [extensionSubcategory_supportTorsionClass hV hW, Set.union_eq_right.mpr hVW]
  have hF_eq : F = ⊤ := by
    dsimp [F, S, Y]
    refine eq_top_iff.mpr ?_
    calc
      (⊤ : ObjectProperty (ModuleCat.{v} R)) =
          extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} W) :=
        (extensionSubcategory_supportTorsion_supportTorsionFree.{u, v} W).symm
      _ ≤ extensionSubcategory (supportTorsionClass.{u, v} W)
            (supportTorsionFreeClass.{u, v} V) :=
        extensionSubcategory_mono_right _ (supportTorsionFreeClass_anti hVW)
  have hTF_eq : (T, F) = (S, ⊤) := Prod.ext hT_eq hF_eq
  have hSerreConn : serreConnection S (X, Y) = (S, ⊤) := by
    rw [serreConnection_def]
    exact hTF_eq
  have hLsep : leftSeparation S (T, F) = (IsZero, ⊤) := by
    rw [hTF_eq]
    exact Prod.ext (by rw [leftSeparation_fst, inf_leftOrthogonal_eq_isZero S])
      (leftSeparation_snd S (S, ⊤))
  have hLconn : leftConnectedSeparation S (X, Y) = (IsZero, ⊤) := by
    rw [leftConnectedSeparation_eq_leftSeparation_serreConnection, hSerreConn, ← hTF_eq]
    exact hLsep
  have hLmut : IsLeftHeartMutation S (T, F) := by
    rw [isLeftHeartMutation_def, hLsep]
    exact Abelian.isHereditaryTorsionPair_isZero_top.1.torsionTheory
  have hLserre : IsLeftSerreMutation S (X, Y) := by
    rw [isLeftSerreMutation_iff_isLeftHeartMutation_serreConnection, hSerreConn, ← hTF_eq]
    exact hLmut
  have hRsep : rightSeparation S (T, F) = (S, supportTorsionFreeClass.{u, v} W) := by
    rw [hTF_eq, rightSeparation_def, ← supportTorsionFreeClass_eq_rightOrthogonal.{u, v} W,
      inf_top_eq]
  have hRconn : rightConnectedSeparation S (X, Y) = (S, supportTorsionFreeClass.{u, v} W) := by
    rw [rightConnectedSeparation_eq_rightSeparation_serreConnection, hSerreConn, ← hTF_eq]
    exact hRsep
  have hRmut : IsRightHeartMutation S (T, F) := by
    rw [isRightHeartMutation_def, hRsep]
    exact torsionTheory_supportTorsion.{u, v} W
  have hRserre : IsRightSerreMutation S (X, Y) := by
    rw [isRightSerreMutation_iff_isRightHeartMutation_serreConnection, hSerreConn, ← hTF_eq]
    exact hRmut
  have hTZ_le : supportTorsionClass.{u, v} Z ≤ S := supportTorsionClass_mono hZW
  have hFW_le : supportTorsionFreeClass.{u, v} W ≤ supportTorsionFreeClass.{u, v} Z :=
    supportTorsionFreeClass_anti hZW
  have hU_eq : U = supportTorsionClass.{u, v} Z := inf_eq_right.mpr hTZ_le
  have hV_tail : extensionSubcategory V' (supportTorsionFreeClass.{u, v} W) =
      supportTorsionFreeClass.{u, v} Z := by
    refine le_antisymm ?_ fun M hMZ ↦ ?_
    · have h_sub : extensionSubcategory V' (supportTorsionFreeClass.{u, v} W) ≤
          extensionSubcategory (supportTorsionFreeClass.{u, v} Z)
            (supportTorsionFreeClass.{u, v} Z) :=
        extensionSubcategory_mono inf_le_right hFW_le
      simpa only [extensionSubcategory_self] using h_sub
    · let Q := Module.supportTorsion W M
      have hQ : Q.quotientShortComplex.ShortExact := Q.shortExact_quotientShortComplex
      have hZM : (supportTorsionFreeClass.{u, v} Z) Q.quotientShortComplex.X₁ :=
        (supportTorsionFreeClass.{u, v} Z).prop_of_mono Q.quotientShortComplex.f hMZ
      exact extensionSubcategory_iff.mpr ⟨Q.quotientShortComplex, rfl, hQ,
        ⟨supportTorsionClass_iff_isSupportTorsion.mpr
            (Module.isSupportTorsion_supportTorsion W M), hZM⟩,
        supportTorsionFreeClass_iff_isSupportTorsionfree.mpr
          (Module.isSupportTorsionfree_quotient_supportTorsion W M)⟩
  have hMsep : middleSeparation S U V' (T, F) =
      (supportTorsionClass.{u, v} Z, supportTorsionFreeClass.{u, v} Z) := by
    rw [hTF_eq, middleSeparation_def, inf_leftOrthogonal_eq_isZero S, isZero_extensionSubcategory,
      hU_eq, ← supportTorsionFreeClass_eq_rightOrthogonal.{u, v} W, inf_top_eq, hV_tail]
  have hMconn : middleConnectedSeparation S U V' (X, Y) =
      (supportTorsionClass.{u, v} Z, supportTorsionFreeClass.{u, v} Z) := by
    rw [middleConnectedSeparation_def, hSerreConn, ← hTF_eq]
    exact hMsep
  have hMmut : IsMiddleHeartMutation S U V' (T, F) := by
    rw [isMiddleHeartMutation_def, hMsep]
    exact torsionTheory_supportTorsion.{u, v} Z
  have hMserre : IsMiddleSerreMutation S U V' (X, Y) := by
    rw [isMiddleSerreMutation_def, middleConnectedSeparation_def, hSerreConn, ← hTF_eq,
      ← isMiddleHeartMutation_def]
    exact hMmut
  exact ⟨hTF_eq, hSerreConn, ⟨hLconn, hLsep, hLserre, hLmut⟩,
    ⟨hRconn, hRsep, hRserre, hRmut⟩, ⟨hMconn, hMsep, hMserre, hMmut⟩⟩

end SupportTorsionExample

/-! ### Concrete Non-Vacuity and Pairwise Separation Witness over `ℤ_{(2)}` -/

section ConcreteWitness

/-- The ideal `(2)` of `ℤ` is prime. -/
theorem int_span_two_isPrime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two

/-- The local Noetherian ring `ℤ_{(2)}`, localization of `ℤ` at the prime ideal `(2)`. -/
abbrev IntLocTwo : Type :=
  @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) int_span_two_isPrime

private lemma intLocTwo_maximalIdeal_ne_bot :
    have : (Ideal.span {(2 : ℤ)}).IsPrime := int_span_two_isPrime
    IsLocalRing.maximalIdeal IntLocTwo ≠ ⊥ := by
  intro _ hbot
  have : (Ideal.span {(2 : ℤ)}).IsPrime := int_span_two_isPrime
  have h2_mem : algebraMap ℤ IntLocTwo 2 ∈ IsLocalRing.maximalIdeal IntLocTwo := by
    have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff IntLocTwo (Ideal.span {(2 : ℤ)}) 2).mpr
      h2
  have h2_zero : algebraMap ℤ IntLocTwo 2 = 0 := Ideal.mem_bot.mp (hbot ▸ h2_mem)
  have hinj : Function.Injective (algebraMap ℤ IntLocTwo) :=
    IsLocalization.injective IntLocTwo
      (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have : (2 : ℤ) = 0 := hinj (by simpa using h2_zero)
  omega

private lemma stableUnderSpecialization_singleton_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] :
    StableUnderSpecialization
      ({⟨IsLocalRing.maximalIdeal A,
        (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩} : Set (PrimeSpectrum A)) := by
  intro p q hpq hp
  rw [Set.mem_singleton_iff] at hp ⊢
  subst hp
  have hle : IsLocalRing.maximalIdeal A ≤ q.asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr hpq
  exact PrimeSpectrum.ext
    ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le q.isPrime.ne_top hle).symm

/-- Over the local Noetherian ring `R = ℤ_{(2)}`, with `V = ∅`, `Z = {m}`, `W = Spec(R)`, the
left, right, and middle mutations in `Example \ref{example-mutations}` (6) are all torsion
theories and are pairwise distinct. -/
theorem intLocTwo_mutations_pairwise_ne :
    have : (Ideal.span {(2 : ℤ)}).IsPrime := int_span_two_isPrime
    let mSpec : PrimeSpectrum IntLocTwo :=
      ⟨IsLocalRing.maximalIdeal IntLocTwo,
        (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).isPrime⟩
    let V : Set (PrimeSpectrum IntLocTwo) := ∅
    let Z : Set (PrimeSpectrum IntLocTwo) := {mSpec}
    let W : Set (PrimeSpectrum IntLocTwo) := Set.univ
    let X := supportTorsionClass.{0, 0} V
    let Y := supportTorsionFreeClass.{0, 0} V
    let S := supportTorsionClass.{0, 0} W
    let U := S ⊓ supportTorsionClass.{0, 0} Z
    let V' := S ⊓ supportTorsionFreeClass.{0, 0} Z
    leftConnectedSeparation S (X, Y) ≠ rightConnectedSeparation S (X, Y) ∧
      leftConnectedSeparation S (X, Y) ≠ middleConnectedSeparation S U V' (X, Y) ∧
      rightConnectedSeparation S (X, Y) ≠ middleConnectedSeparation S U V' (X, Y) := by
  intro _ mSpec V Z W X Y S U V'
  have hZ : StableUnderSpecialization Z := stableUnderSpecialization_singleton_maximalIdeal
  have hW : StableUnderSpecialization W := fun _ _ _ _ ↦ Set.mem_univ _
  have hEx := example_mutations_subset.{0, 0} (R := IntLocTwo)
    (fun _ _ _ h ↦ False.elim h) hW (Set.empty_subset W) (Set.subset_univ Z)
  rcases hEx with ⟨_, _, ⟨hLconn, _, _, _⟩, ⟨hRconn, _, _, _⟩, ⟨hMconn, _, _, _⟩⟩
  rw [hLconn, hRconn, hMconn, supportTorsionClass_univ_eq_top,
    supportTorsionFreeClass_univ_eq_isZero]
  let M0 : ModuleCat.{0} IntLocTwo := ModuleCat.of IntLocTwo IntLocTwo
  let M1 : ModuleCat.{0} IntLocTwo :=
    ModuleCat.of IntLocTwo (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo)
  have hM0_nzero : ¬ IsZero M0 := by
    intro h0
    have : Subsingleton IntLocTwo := (ModuleCat.isZero_iff_subsingleton (M := M0)).mp h0
    exact (one_ne_zero : (1 : IntLocTwo) ≠ 0) (Subsingleton.elim 1 0)
  have hM1_nzero : ¬ IsZero M1 := by
    intro h0
    have : Subsingleton (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) :=
      (ModuleCat.isZero_iff_subsingleton (M := M1)).mp h0
    exact (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).ne_top
      ((Ideal.eq_top_iff_one _).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp (Subsingleton.elim 1 0)))
  have hpBot : (⊥ : Ideal IntLocTwo).IsPrime := Ideal.isPrime_bot
  let pBot : PrimeSpectrum IntLocTwo := ⟨⊥, hpBot⟩
  have hpBot_ne : pBot ≠ mSpec := fun h ↦
    intLocTwo_maximalIdeal_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm
  have hpBot_ass : pBot ∈ Module.associatedPrimeSpectrum IntLocTwo M0 := by
    rw [Module.mem_associatedPrimeSpectrum_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    refine ⟨hpBot, 1, le_antisymm bot_le ?_⟩
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_one] at hr
    exact hr
  have hM0_nTZ : ¬ supportTorsionClass.{0, 0} Z M0 := by
    rw [supportTorsionClass_iff_associatedPrimeSpectrum_subset hZ]
    intro hsub
    exact hpBot_ne (Set.mem_singleton_iff.mp (hsub hpBot_ass))
  have hM1_TZ : supportTorsionClass.{0, 0} Z M1 := by
    rw [supportTorsionClass_iff_support_subset, support_quotient_maximalIdeal_eq]
  have hM1_nFZ : ¬ supportTorsionFreeClass.{0, 0} Z M1 := by
    rw [supportTorsionFreeClass_iff_disjoint_associatedPrimeSpectrum hZ, Set.disjoint_left]
    intro hdisj
    have hm_ass : mSpec ∈ Module.associatedPrimeSpectrum IntLocTwo M1 := by
      change mSpec ∈ Module.associatedPrimeSpectrum IntLocTwo (IntLocTwo ⧸ mSpec.asIdeal)
      rw [Module.associatedPrimeSpectrum_quotient_prime]
      exact Set.mem_singleton mSpec
    exact hdisj hm_ass (Set.mem_singleton mSpec)
  refine ⟨?_, ?_, ?_⟩
  · intro hLR
    have h1 : (IsZero (C := ModuleCat.{0} IntLocTwo)) M0 :=
      (congrArg (fun p ↦ p.1 M0) hLR).mpr trivial
    exact hM0_nzero h1
  · intro hLM
    have h1 : (IsZero (C := ModuleCat.{0} IntLocTwo)) M1 :=
      (congrArg (fun p ↦ p.1 M1) hLM).mpr hM1_TZ
    exact hM1_nzero h1
  · intro hRM
    have h1 : supportTorsionClass.{0, 0} Z M0 :=
      (congrArg (fun p ↦ p.1 M0) hRM).mp trivial
    exact hM0_nTZ h1

/-- Over `R = ℤ_{(2)}`, `S = T_{m}` is a proper, non-trivial stable Serre subcategory
(`IsZero ≠ S ≠ ⊤`) satisfying `^⊥ S = 0` and all hypotheses of `Example \ref{example-mutations}`
with `V = ∅`, `Z = {m}`, `W = {m}`. -/
theorem intLocTwo_proper_stable_serre_witness :
    have : (Ideal.span {(2 : ℤ)}).IsPrime := int_span_two_isPrime
    let mSpec : PrimeSpectrum IntLocTwo :=
      ⟨IsLocalRing.maximalIdeal IntLocTwo,
        (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).isPrime⟩
    let W : Set (PrimeSpectrum IntLocTwo) := {mSpec}
    let S := supportTorsionClass.{0, 0} W
    IsStableSerreClass S ∧
      S ≠ IsZero ∧
      S ≠ ⊤ ∧
      S.leftOrthogonal = IsZero := by
  intro _ mSpec W S
  have hW : StableUnderSpecialization W := stableUnderSpecialization_singleton_maximalIdeal
  have hStab : IsStableSerreClass S := isStableSerreClass_supportTorsionClass hW
  let M0 : ModuleCat.{0} IntLocTwo := ModuleCat.of IntLocTwo IntLocTwo
  let M1 : ModuleCat.{0} IntLocTwo :=
    ModuleCat.of IntLocTwo (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo)
  have hM1_S : S M1 := quotient_maximalIdeal_mem_supportTorsionClass hW ⟨mSpec, rfl⟩
  have hM1_nz : ¬ IsZero M1 := by
    intro h0
    have : Subsingleton (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) :=
      (ModuleCat.isZero_iff_subsingleton (M := M1)).mp h0
    exact (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).ne_top
      ((Ideal.eq_top_iff_one _).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp (Subsingleton.elim 1 0)))
  have hS_ne_zero : S ≠ IsZero := fun h ↦ hM1_nz (h ▸ hM1_S)
  have hpBot : (⊥ : Ideal IntLocTwo).IsPrime := Ideal.isPrime_bot
  let pBot : PrimeSpectrum IntLocTwo := ⟨⊥, hpBot⟩
  have hpBot_ne : pBot ≠ mSpec := fun h ↦
    intLocTwo_maximalIdeal_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm
  have hpBot_ass : pBot ∈ Module.associatedPrimeSpectrum IntLocTwo M0 := by
    rw [Module.mem_associatedPrimeSpectrum_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    refine ⟨hpBot, 1, le_antisymm bot_le ?_⟩
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_one] at hr
    exact hr
  have hM0_nS : ¬ S M0 := by
    rw [show S = supportTorsionClass.{0, 0} W from rfl,
      supportTorsionClass_iff_associatedPrimeSpectrum_subset hW]
    intro hsub
    exact hpBot_ne (Set.mem_singleton_iff.mp (hsub hpBot_ass))
  have hS_ne_top : S ≠ ⊤ := fun h ↦ hM0_nS (h ▸ trivial)
  have hOrth : S.leftOrthogonal = IsZero :=
    leftOrthogonal_eq_isZero_of_isStableSerreClass ⟨M1, hM1_S, hM1_nz⟩
  exact ⟨hStab, hS_ne_zero, hS_ne_top, hOrth⟩

end ConcreteWitness

end Papers.arxiv_2405_14152
