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

public import Papers.arxiv_2405_14152.Mutations
public import Papers.arxiv_2405_14152.SupportTorsion
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Vanishing Left Orthogonals and Left-Canonical Stable Hearts

This module formalizes the local-ring orthogonal-vanishing and stable-heart lemmas from Section 5
of Takeshi Yoshizawa, *Mutations of ordinary torsion theories and generalized torsion theories
connected by a Serre subcategory* (`arXiv:2405.14152`).

## Main declarations

* `Papers.arxiv_2405_14152.leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope`,
  `Papers.arxiv_2405_14152.leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope_residueField`,
  `Papers.arxiv_2405_14152.leftOrthogonal_eq_isZero_of_isStableSerreClass`:
  left-orthogonal vanishing ${}^{\perp}\mathcal{C} = 0$ and ${}^{\perp}\mathcal{S} = 0$.
* `Papers.arxiv_2405_14152.inf_leftOrthogonal_eq_isZero`,
  `Papers.arxiv_2405_14152.isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope`,
  `Papers.arxiv_2405_14152.isLeftCanonicalHeart_iff_eq_of_isStableSerreClass`:
  a heart $\mathcal{S}$ containing $E_R(R/\mathfrak{m})$ (or a non-zero stable Serre heart) is
  left canonical iff $\mathcal{T} = \mathcal{S}$.

## Source correspondence

* Section `\label{section-example}` (`main.tex`,
  lines 1661–1717):
  - `\label{orthogonal-vanish-lemma}` (lines 1661–1682):
    `leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope`,
    `leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope_residueField`,
    `leftOrthogonal_eq_isZero_of_isStableSerreClass`.
  - `\label{stable-heart}` (lines 1695–1717):
    `inf_leftOrthogonal_eq_isZero`,
    `isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope`,
    `isLeftCanonicalHeart_iff_eq_of_isStableSerreClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v

/-! ### Left-Orthogonal Vanishing -/

section OrthogonalVanish

private lemma isZero_of_leftOrthogonal_of_injective_map
    {R : Type u} [CommRing R] [IsLocalRing R]
    {C : ObjectProperty (ModuleCat.{v} R)} {E : ModuleCat.{v} R}
    (hEinj : Module.Injective R E)
    {ι : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] E}
    (hιinj : Function.Injective ι) (hCE : C E)
    {M : ModuleCat.{v} R} (hM : C.leftOrthogonal M) :
    IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
  intro m
  by_contra hm0
  let fSpan : R →ₗ[R] Submodule.span R ({m} : Set M) :=
    (LinearMap.toSpanSingleton R M m).codRestrict (Submodule.span R ({m} : Set M)) fun r ↦
      Submodule.smul_mem _ r (Submodule.subset_span rfl)
  have hfSpan_surj : Function.Surjective fSpan := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, Subtype.ext rfl⟩
  let K : Ideal R := LinearMap.ker fSpan
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    have hm1 : (1 : R) • m = 0 := congrArg Subtype.val h1
    rw [one_smul] at hm1
    exact hm0 hm1
  have hKle : K ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hK_ne_top
  let eK : (R ⧸ K) ≃ₗ[R] Submodule.span R ({m} : Set M) :=
    fSpan.quotKerEquivOfSurjective hfSpan_surj
  let ψ : Submodule.span R ({m} : Set M) →ₗ[R] E :=
    ι ∘ₗ (Submodule.factor hKle) ∘ₗ eK.symm.toLinearMap
  obtain ⟨g, hg⟩ := hEinj.out (Submodule.span R ({m} : Set M)).subtype
    (Submodule.span R ({m} : Set M)).injective_subtype ψ
  have hg_m : g m = ι (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1) := by
    have hm_mem : m ∈ Submodule.span R ({m} : Set M) := Submodule.subset_span rfl
    have h1 : g ((Submodule.span R ({m} : Set M)).subtype ⟨m, hm_mem⟩) = ψ ⟨m, hm_mem⟩ :=
      hg ⟨m, hm_mem⟩
    have heK_one : eK (K.mkQ 1) = ⟨m, hm_mem⟩ := by
      change (fSpan.quotKerEquivOfSurjective hfSpan_surj) (Submodule.Quotient.mk 1) = ⟨m, hm_mem⟩
      rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
      exact Subtype.ext (one_smul R m)
    have heK_symm : eK.symm ⟨m, hm_mem⟩ = K.mkQ 1 := by
      rw [← heK_one, LinearEquiv.symm_apply_apply]
    change g m = ι (Submodule.factor hKle (eK.symm ⟨m, hm_mem⟩)) at h1
    rw [h1, heK_symm, Submodule.factor_mk]
    rfl
  have hι1_ne : ι (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1) ≠ 0 := by
    intro h0
    have hq0 : (1 : R ⧸ IsLocalRing.maximalIdeal R) = 0 := hιinj (by simpa using h0)
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hq0) |> fun hmem ↦
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        ((Ideal.eq_top_iff_one _).mpr hmem)
  have hgm_ne : g m ≠ 0 := hg_m ▸ hι1_ne
  have hg_zero : ModuleCat.ofHom g = (0 : M ⟶ E) :=
    (C.leftOrthogonal_iff M).mp hM (ModuleCat.ofHom g) hCE
  have hgm0 : g m = 0 := congrArg (fun φ : M ⟶ E ↦ φ.hom m) hg_zero
  exact hgm_ne hgm0

/-- **Lemma (`\label{orthogonal-vanish-lemma}`, part 1)**: over a local ring `R` with maximal ideal
`m`, if an injective hull `E` of `R ⧸ m` lies in a subcategory `C` of `ModuleCat R`, then
`^⊥ C = 0`. -/
theorem leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope
    {R : Type u} [CommRing R] [IsLocalRing R]
    {C : ObjectProperty (ModuleCat.{v} R)} {E : ModuleCat.{v} R}
    {ι : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] E}
    (hι : TauCeti.IsInjectiveEnvelope ι) (hCE : C E) :
    C.leftOrthogonal = IsZero :=
  le_antisymm
    (fun _ hM ↦ isZero_of_leftOrthogonal_of_injective_map hι.moduleInjective hι.injective hCE hM)
    (fun _ hZ ↦ C.leftOrthogonal_of_isZero hZ)

/-- **Lemma (`\label{orthogonal-vanish-lemma}`, residue-field variant)**: if an injective hull `E`
of `IsLocalRing.ResidueField R` lies in `C`, then `^⊥ C = 0`. -/
theorem leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope_residueField
    {R : Type u} [CommRing R] [IsLocalRing R]
    {C : ObjectProperty (ModuleCat.{v} R)} {E : ModuleCat.{v} R}
    {ι : IsLocalRing.ResidueField R →ₗ[R] E}
    (hι : TauCeti.IsInjectiveEnvelope ι) (hCE : C E) :
    C.leftOrthogonal = IsZero := by
  let e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] IsLocalRing.ResidueField R :=
    TauCeti.quotientEquivResidueField (IsLocalRing.maximalIdeal.isMaximal R)
  exact leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope
    (hι.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)) hCE

private lemma exists_injectiveEnvelope_quotient_maximalIdeal_of_isStableSerreClass
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {S : ObjectProperty (ModuleCat.{v} R)} [hS : IsStableSerreClass S]
    (hNonzero : ∃ M : ModuleCat.{v} R, S M ∧ ¬ IsZero M) :
    ∃ (E : ModuleCat.{v} R) (ι : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] E),
      TauCeti.IsInjectiveEnvelope ι ∧ S E := by
  have := hS.isSerreClass
  obtain ⟨M, hSM, hM_nz⟩ := hNonzero
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.mp ((ModuleCat.isZero_iff_subsingleton (M := M)).not.mp hM_nz)
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
  rcases hp with ⟨hp_prime, x, hxp⟩
  let N := Submodule.span R ({x} : Set M)
  have hSN : S (ModuleCat.of R N) :=
    S.prop_of_mono (ModuleCat.ofHom N.subtype) hSM
  let f₀ : R →ₗ[R] N :=
    (LinearMap.toSpanSingleton R M x).codRestrict N fun r ↦
      Submodule.smul_mem _ r (Submodule.subset_span rfl)
  have hf₀_surj : Function.Surjective f₀ := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, Subtype.ext rfl⟩
  have hker_f₀ : LinearMap.ker f₀ = p := by
    ext r
    rw [LinearMap.mem_ker, hxp, Submodule.mem_colon_singleton, Submodule.mem_bot,
      Subtype.ext_iff, Submodule.coe_zero]
    rfl
  have hple : p ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hp_prime.ne_top
  let K : Submodule R N := Submodule.map f₀ (IsLocalRing.maximalIdeal R)
  let Q₀ : ModuleCat.{v} R := ModuleCat.of R (N ⧸ K)
  have hEpiQ₀ : Epi (ModuleCat.ofHom K.mkQ : ModuleCat.of R N ⟶ Q₀) :=
    (ModuleCat.epi_iff_surjective _).mpr K.mkQ_surjective
  have hSQ₀ : S Q₀ := S.prop_of_epi (ModuleCat.ofHom K.mkQ) hSN
  have hcomap_K : K.comap f₀ = IsLocalRing.maximalIdeal R := by
    rw [Submodule.comap_map_eq, hker_f₀, sup_eq_left.mpr hple]
  let g₀ : R →ₗ[R] Q₀ := K.mkQ.comp f₀
  have hg₀_surj : Function.Surjective g₀ := K.mkQ_surjective.comp hf₀_surj
  have hker_g₀ : LinearMap.ker g₀ = IsLocalRing.maximalIdeal R := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcomap_K]
  let e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] Q₀ :=
    (Submodule.quotEquivOfEq _ _ hker_g₀.symm).trans (g₀.quotKerEquivOfSurjective hg₀_surj)
  obtain ⟨E, _, _, ι₀, hι₀⟩ := TauCeti.exists_isInjectiveEnvelope R Q₀
  let EM : ModuleCat.{v} R := ModuleCat.of R E
  have hSE : S EM := IsStableSerreClass.prop_of_injectiveHull hι₀ hSQ₀
  exact ⟨EM, ι₀ ∘ₗ e.toLinearMap,
    hι₀.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top), hSE⟩

/-- **Lemma (`\label{orthogonal-vanish-lemma}`, part 2)**: over a commutative Noetherian local
ring `R`, every stable Serre subcategory `S` of `ModuleCat R` containing a non-zero module
satisfies `^⊥ S = 0`. -/
theorem leftOrthogonal_eq_isZero_of_isStableSerreClass
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {S : ObjectProperty (ModuleCat.{v} R)}
    (hNonzero : ∃ M : ModuleCat.{v} R, S M ∧ ¬ IsZero M) [IsStableSerreClass S] :
    S.leftOrthogonal = IsZero := by
  obtain ⟨E, ι, hι, hSE⟩ :=
    exists_injectiveEnvelope_quotient_maximalIdeal_of_isStableSerreClass hNonzero
  exact leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope hι hSE

end OrthogonalVanish

/-! ### Left-Canonical Stable Hearts -/

section StableHeart

/-- For any object property `C` closed under isomorphisms and containing a zero object,
`C ⊓ ^⊥ C = 0`. -/
theorem inf_leftOrthogonal_eq_isZero {C' : Type*} [Category* C'] [Abelian C']
    (P : ObjectProperty C') [P.ContainsZero] [P.IsClosedUnderIsomorphisms] :
    P ⊓ P.leftOrthogonal = IsZero := by
  refine eq_isZero_of_le_isZero (U := P ⊓ P.leftOrthogonal)
    (fun M ⟨hPM, hLM⟩ ↦ (IsZero.iff_id_eq_zero M).mpr
      ((P.leftOrthogonal_iff M).mp hLM (𝟙 M) hPM))

/-- **Lemma**: over a local ring `R`, if the heart `S` of an `S`-torsion
theory `(T, F)` contains an injective hull `E` of `R ⧸ m`, then `S` is left canonical for `T`
if and only if `T = S`. -/
theorem isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope
    {R : Type u} [CommRing R] [IsLocalRing R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    {E : ModuleCat.{v} R} {ι : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] E}
    (hι : TauCeti.IsInjectiveEnvelope ι) (hSE : S E) :
    IsLeftCanonicalHeart S T ↔ T = S := by
  have := hTF.isSerreClass
  have := hTF.containsZero_left
  have := hTF.isClosedUnderIsomorphisms_left
  constructor
  · intro hLeft
    have hOrth : S.leftOrthogonal = IsZero :=
      leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope hι hSE
    have hT0 : T ⊓ S.leftOrthogonal = IsZero := by
      rw [hOrth]
      exact eq_isZero_of_le_isZero (U := T ⊓ IsZero) inf_le_right
    rw [isLeftCanonicalHeart_iff, hT0, hTF.left_inf_heart, isZero_extensionSubcategory] at hLeft
    exact hLeft.symm
  · intro hTS
    rw [isLeftCanonicalHeart_iff, hTS, inf_leftOrthogonal_eq_isZero S, inf_idem,
      isZero_extensionSubcategory]

/-- **Lemma (`\label{stable-heart}`, stable-Serre variant)**: over a commutative Noetherian local
ring `R`, if the heart `S` of an `S`-torsion theory `(T, F)` is a stable Serre subcategory
containing a non-zero module, then `S` is left canonical for `T` if and only if `T = S`. -/
theorem isLeftCanonicalHeart_iff_eq_of_isStableSerreClass
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {S T F : ObjectProperty (ModuleCat.{v} R)}
    (hTF : IsSerreTorsionTheory S T F)
    (hNonzero : ∃ M : ModuleCat.{v} R, S M ∧ ¬ IsZero M) [IsStableSerreClass S] :
    IsLeftCanonicalHeart S T ↔ T = S := by
  obtain ⟨E, ι, hι, hSE⟩ :=
    exists_injectiveEnvelope_quotient_maximalIdeal_of_isStableSerreClass hNonzero
  exact isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope hTF hι hSE

end StableHeart

end Papers.arxiv_2405_14152
