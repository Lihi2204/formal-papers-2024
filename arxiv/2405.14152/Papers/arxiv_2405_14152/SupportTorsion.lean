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

public import Papers.arxiv_2405_14152.Defs
public import PaperLib.RingTheory.Support.Torsion
public import TauCeti.Algebra.Module.Injective.Envelope.Basic

import PaperLib.RingTheory.MatlisDuality.InjectiveStructure
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Stable Serre Subcategories and Support Torsion Pairs

This module formalizes the Section 5 foundations of Takeshi Yoshizawa, *Mutations of ordinary
torsion theories and generalized torsion theories connected by a Serre subcategory*
(`arXiv:2405.14152`), proved under standard Lean axioms by building on
`PaperLib.RingTheory.Support.Torsion` and
`PaperLib.RingTheory.MatlisDuality.InjectiveStructure`.

## Main declarations

* `Papers.arxiv_2405_14152.IsStableSerreClass`: Serre subcategories of `ModuleCat R` closed
  under injective envelopes (`TauCeti.IsInjectiveEnvelope`).
* `Papers.arxiv_2405_14152.supportTorsionClass` and
  `Papers.arxiv_2405_14152.supportTorsionFreeClass`: the support torsion class $\mathcal{T}_W$
  and torsion-free class $\mathcal{F}_W$ associated to $W \subseteq \mathrm{Spec}(R)$, with
  their support and associated-prime characterizations, Serre-class and closure instances,
  monotonicity, empty/universal bounds, Dickson torsion pair
  `isDicksonTorsionPair_supportTorsion`, `torsionTheory_supportTorsion`, orthogonal identities,
  and `isStableSerreClass_supportTorsionClass`.
* `Papers.arxiv_2405_14152.associatedPrimeSpectrum_eq_union_supportTorsion`
  (`[Y-2012, Lemma 2.1]`) and `Papers.arxiv_2405_14152.extensionSubcategory_supportTorsionClass`
  (`[Y-2012, Lemma 2.2(1)]`): associated-prime decomposition for $\Gamma_W(M)$ and the
  extension-subcategory identity $\mathcal{T}_V * \mathcal{T}_W = \mathcal{T}_{V \cup W}$.

## Source correspondence

* Section `\label{section-example}` (`main.tex`):
  - Line 1659 (definition of stable Serre subcategory): `IsStableSerreClass`,
    `IsStableSerreClass.isSerreClass`, `IsStableSerreClass.prop_of_injectiveHull`.
  - Lines 1748–1756 (`\mathcal{T}_W`, `\mathcal{F}_W`, torsion theory, stable Serre property):
    `supportTorsionClass`, `supportTorsionFreeClass`, `supportTorsionClass_iff_support_subset`,
    `supportTorsionClass_iff_associatedPrimeSpectrum_subset`,
    `supportTorsionFreeClass_iff_disjoint_associatedPrimeSpectrum`,
    `instIsSerreClassSupportTorsionClass`, `isDicksonTorsionPair_supportTorsion`,
    `torsionTheory_supportTorsion`, `supportTorsionFreeClass_eq_rightOrthogonal`,
    `supportTorsionClass_eq_leftOrthogonal`, `isStableSerreClass_supportTorsionClass`.
  - Line 1859 (citing `[Y-2012, Lemma 2.1]`): `associatedPrimeSpectrum_eq_union_supportTorsion`.
  - Line 1942 (citing `[Y-2012, Lemma 2.2(1)]`): `extensionSubcategory_supportTorsionClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v

/-! ### Stable Serre Subcategories -/

section StableSerre

/-- A Serre subcategory `S` of `ModuleCat R` is **stable** if it is closed under injective
envelopes: whenever `f : M →ₗ[R] E` is an injective envelope (`TauCeti.IsInjectiveEnvelope f`)
and `M ∈ S`, we also have `E ∈ S`. -/
class IsStableSerreClass {R : Type u} [Ring R] (S : ObjectProperty (ModuleCat.{v} R)) :
    Prop extends S.IsSerreClass where
  prop_of_isInjectiveEnvelope :
    ∀ ⦃M E : ModuleCat.{v} R⦄ {f : M →ₗ[R] E},
      TauCeti.IsInjectiveEnvelope f → S M → S E

variable {R : Type u} [Ring R]

/-- Characterization of `IsStableSerreClass S` in terms of `S.IsSerreClass` and closure under
injective envelopes. -/
@[grind =]
theorem isStableSerreClass_iff {S : ObjectProperty (ModuleCat.{v} R)} :
    IsStableSerreClass S ↔
      S.IsSerreClass ∧
        ∀ ⦃M E : ModuleCat.{v} R⦄ {f : M →ₗ[R] E},
          TauCeti.IsInjectiveEnvelope f → S M → S E :=
  ⟨fun h ↦ ⟨h.toIsSerreClass, h.prop_of_isInjectiveEnvelope⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsStableSerreClass.mk _ _ _ h₁ h₂⟩

/-- Every stable Serre class `S` is a Serre class. -/
theorem IsStableSerreClass.isSerreClass (S : ObjectProperty (ModuleCat.{v} R))
    [hS : IsStableSerreClass S] :
    S.IsSerreClass :=
  hS.toIsSerreClass

/-- An injective hull `f : M →ₗ[R] E` of an unbundled module `M ∈ S` lies in any stable Serre
class `S`. -/
theorem IsStableSerreClass.prop_of_injectiveHull {S : ObjectProperty (ModuleCat.{v} R)}
    {M E : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f)
    (hM : S (ModuleCat.of R M)) [IsStableSerreClass S] :
    S (ModuleCat.of R E) :=
  IsStableSerreClass.prop_of_isInjectiveEnvelope (M := ModuleCat.of R M)
    (E := ModuleCat.of R E) hf hM

/-- A morphism `f : M ⟶ E` in `ModuleCat R` whose underlying linear map is an injective envelope
transports membership in a stable Serre class `S` from `M` to `E`. -/
theorem IsStableSerreClass.prop_of_hom_isInjectiveEnvelope {S : ObjectProperty (ModuleCat.{v} R)}
    {M E : ModuleCat.{v} R} {f : M ⟶ E}
    (hf : TauCeti.IsInjectiveEnvelope f.hom) (hM : S M) [IsStableSerreClass S] :
    S E :=
  IsStableSerreClass.prop_of_isInjectiveEnvelope hf hM

end StableSerre

/-! ### Support Torsion and Torsion-Free Classes -/

section SupportTorsionClasses

variable {R : Type u} [CommRing R]

/-- The support torsion class $\mathcal{T}_W = \{M \in \mathrm{Mod}_R \mid \Gamma_W(M) = M\}$
on `ModuleCat.{v} R` associated to $W \subseteq \mathrm{Spec}(R)$. -/
def supportTorsionClass (W : Set (PrimeSpectrum R)) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.IsSupportTorsion W M

/-- Definitional formula for `supportTorsionClass W`. -/
lemma supportTorsionClass_def (W : Set (PrimeSpectrum R)) :
    supportTorsionClass.{u, v} W = fun (M : ModuleCat.{v} R) ↦ Module.IsSupportTorsion W M := by
  unfold supportTorsionClass
  rfl

/-- Membership in `supportTorsionClass W` means $\Gamma_W(M) = \top$. -/
@[simp, grind =]
theorem supportTorsionClass_iff {W : Set (PrimeSpectrum R)} {M : ModuleCat.{v} R} :
    supportTorsionClass.{u, v} W M ↔ Module.supportTorsion W M = ⊤ :=
  Iff.rfl

/-- Characterization of `supportTorsionClass W` via `Module.IsSupportTorsion`. -/
theorem supportTorsionClass_iff_isSupportTorsion {W : Set (PrimeSpectrum R)}
    {M : ModuleCat.{v} R} :
    supportTorsionClass.{u, v} W M ↔ Module.IsSupportTorsion W M :=
  Iff.rfl

/-- For any commutative ring `R` and any subset `W : Set (PrimeSpectrum R)`, an `R`-module `M`
belongs to `supportTorsionClass W` if and only if $\mathrm{Supp}_R(M) \subseteq W$. -/
theorem supportTorsionClass_iff_support_subset {W : Set (PrimeSpectrum R)} {M : ModuleCat.{v} R} :
    supportTorsionClass.{u, v} W M ↔ Module.support R M ⊆ W :=
  Module.isSupportTorsion_iff_support_subset

/-- The support torsion-free class $\mathcal{F}_W = \{M \in \mathrm{Mod}_R \mid \Gamma_W(M) = 0\}$
on `ModuleCat.{v} R` associated to $W \subseteq \mathrm{Spec}(R)$. -/
def supportTorsionFreeClass (W : Set (PrimeSpectrum R)) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.IsSupportTorsionfree W M

/-- Definitional formula for `supportTorsionFreeClass W`. -/
lemma supportTorsionFreeClass_def (W : Set (PrimeSpectrum R)) :
    supportTorsionFreeClass.{u, v} W =
      fun (M : ModuleCat.{v} R) ↦ Module.IsSupportTorsionfree W M := by
  unfold supportTorsionFreeClass
  rfl

/-- Membership in `supportTorsionFreeClass W` means $\Gamma_W(M) = \bot$. -/
@[simp, grind =]
theorem supportTorsionFreeClass_iff {W : Set (PrimeSpectrum R)} {M : ModuleCat.{v} R} :
    supportTorsionFreeClass.{u, v} W M ↔ Module.supportTorsion W M = ⊥ :=
  Iff.rfl

/-- Characterization of `supportTorsionFreeClass W` via `Module.IsSupportTorsionfree`. -/
theorem supportTorsionFreeClass_iff_isSupportTorsionfree {W : Set (PrimeSpectrum R)}
    {M : ModuleCat.{v} R} :
    supportTorsionFreeClass.{u, v} W M ↔ Module.IsSupportTorsionfree W M :=
  Iff.rfl

section NoetherianCharacterization

variable [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, for a specialization-stable subset `W`,
`M ∈ supportTorsionClass W` if and only if $\mathrm{Ass}_R(M) \subseteq W$. -/
theorem supportTorsionClass_iff_associatedPrimeSpectrum_subset {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) {M : ModuleCat.{v} R} :
    supportTorsionClass.{u, v} W M ↔ Module.associatedPrimeSpectrum R M ⊆ W :=
  Module.isSupportTorsion_iff_associatedPrimeSpectrum_subset hW

/-- Over a Noetherian ring `R`, for a specialization-stable subset `W`,
`M ∈ supportTorsionFreeClass W` if and only if $\mathrm{Ass}_R(M) \cap W = \emptyset$. -/
theorem supportTorsionFreeClass_iff_disjoint_associatedPrimeSpectrum {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) {M : ModuleCat.{v} R} :
    supportTorsionFreeClass.{u, v} W M ↔ Disjoint (Module.associatedPrimeSpectrum R M) W :=
  Module.isSupportTorsionfree_iff_disjoint_associatedPrimeSpectrum hW

end NoetherianCharacterization

/-! ### Serre Class Structure and Categorical Closure -/

/-- `supportTorsionClass W` is closed under isomorphisms for arbitrary `R` and `W`. -/
instance instIsClosedUnderIsomorphismsSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).IsClosedUnderIsomorphisms where
  of_iso e hX :=
    (Module.isSupportTorsion_congr e.toLinearEquiv).mp hX

/-- `supportTorsionFreeClass W` is closed under isomorphisms for arbitrary `R` and `W`. -/
instance instIsClosedUnderIsomorphismsSupportTorsionFreeClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionFreeClass.{u, v} W).IsClosedUnderIsomorphisms where
  of_iso e hX :=
    (Module.isSupportTorsionfree_congr e.toLinearEquiv).mp hX

/-- `supportTorsionClass W` contains zero objects for arbitrary `R` and `W`. -/
instance instContainsZeroSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).ContainsZero where
  exists_zero :=
    ⟨ModuleCat.of R PUnit, ModuleCat.isZero_iff_subsingleton.mpr inferInstance, by
      rw [supportTorsionClass_iff_support_subset, Module.support_eq_empty]
      exact Set.empty_subset W⟩

/-- `supportTorsionFreeClass W` contains zero objects for arbitrary `R` and `W`. -/
instance instContainsZeroSupportTorsionFreeClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionFreeClass.{u, v} W).ContainsZero where
  exists_zero :=
    ⟨ModuleCat.of R PUnit, ModuleCat.isZero_iff_subsingleton.mpr inferInstance, by
      rw [supportTorsionFreeClass_iff, Submodule.eq_bot_iff]
      intro x _
      exact Subsingleton.elim x 0⟩

/-- `supportTorsionClass W` is closed under subobjects for arbitrary `R` and `W`. -/
instance instIsClosedUnderSubobjectsSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := by
    rw [supportTorsionClass_iff_support_subset] at hY ⊢
    exact (Module.support_subset_of_injective f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance)).trans hY

/-- `supportTorsionClass W` is closed under quotients for arbitrary `R` and `W`. -/
instance instIsClosedUnderQuotientsSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    rw [supportTorsionClass_iff_support_subset] at hX ⊢
    exact (Module.support_subset_of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp inferInstance)).trans hX

/-- `supportTorsionClass W` is closed under extensions for arbitrary `R` and `W`. -/
instance instIsClosedUnderExtensionsSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [supportTorsionClass_iff_support_subset] at h₁ h₃ ⊢
    have hEx : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    exact (Module.support_subset_union_of_exact hEx).trans (Set.union_subset h₁ h₃)

/-- `supportTorsionClass W` is a Serre subcategory of `ModuleCat R` for any commutative ring `R`
and any subset `W : Set (PrimeSpectrum R)`. -/
instance instIsSerreClassSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    (supportTorsionClass.{u, v} W).IsSerreClass where

/-! ### Monotonicity, Degenerate Bounds, and Torsion Theory -/

/-- `supportTorsionClass` is monotone with respect to `W : Set (PrimeSpectrum R)`. -/
theorem supportTorsionClass_mono {V W : Set (PrimeSpectrum R)} (hVW : V ⊆ W) :
    supportTorsionClass.{u, v} V ≤ supportTorsionClass.{u, v} W := fun _ hM ↦
  supportTorsionClass_iff_support_subset.mpr
    ((supportTorsionClass_iff_support_subset.mp hM).trans hVW)

/-- `supportTorsionFreeClass` is antitone with respect to `W : Set (PrimeSpectrum R)`. -/
theorem supportTorsionFreeClass_anti {V W : Set (PrimeSpectrum R)} (hVW : V ⊆ W) :
    supportTorsionFreeClass.{u, v} W ≤ supportTorsionFreeClass.{u, v} V := by
  intro M hM
  rw [supportTorsionFreeClass_iff] at hM ⊢
  refine le_bot_iff.mp ?_
  intro x hx
  have hxW : x ∈ Module.supportTorsion W M :=
    (Module.mem_supportTorsion_iff.mp hx).trans hVW
  simpa [hM] using hxW

/-- For `W = ∅`, `supportTorsionClass ∅` consists precisely of the zero objects. -/
theorem supportTorsionClass_empty_eq_isZero :
    supportTorsionClass.{u, v} (∅ : Set (PrimeSpectrum R)) = IsZero := by
  ext M
  rw [supportTorsionClass_iff_support_subset, Set.subset_empty_iff,
    Module.support_eq_empty_iff, ModuleCat.isZero_iff_subsingleton]

/-- For `W = ∅`, `supportTorsionFreeClass ∅` is the entire category `ModuleCat R`. -/
theorem supportTorsionFreeClass_empty_eq_top :
    supportTorsionFreeClass.{u, v} (∅ : Set (PrimeSpectrum R)) = ⊤ := by
  refine eq_top_iff.mpr fun M _ ↦ ?_
  rw [supportTorsionFreeClass_iff, Submodule.eq_bot_iff]
  intro x hx
  have hSub : Subsingleton (Submodule.span R {x}) :=
    Module.support_eq_empty_iff.mp (Set.subset_empty_iff.mp (Module.mem_supportTorsion_iff.mp hx))
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, Submodule.subset_span rfl⟩ : Submodule.span R {x}) 0)

/-- For `W = Set.univ`, `supportTorsionClass Set.univ` is the entire category `ModuleCat R`. -/
theorem supportTorsionClass_univ_eq_top :
    supportTorsionClass.{u, v} (Set.univ : Set (PrimeSpectrum R)) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ supportTorsionClass_iff_support_subset.mpr (Set.subset_univ _)

/-- For `W = Set.univ`, `supportTorsionFreeClass Set.univ` consists precisely of zero objects. -/
theorem supportTorsionFreeClass_univ_eq_isZero :
    supportTorsionFreeClass.{u, v} (Set.univ : Set (PrimeSpectrum R)) = IsZero := by
  ext M
  have hTop : Module.supportTorsion (Set.univ : Set (PrimeSpectrum R)) M = ⊤ :=
    supportTorsionClass_iff.mp (supportTorsionClass_univ_eq_top (R := R) ▸ trivial)
  rw [supportTorsionFreeClass_iff, hTop, ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_,
    fun _ ↦ Submodule.ext fun _ ↦ ⟨fun _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim _ _),
      fun _ ↦ Submodule.mem_top⟩⟩
  exact (Submodule.mem_bot R).mp (h ▸ Submodule.mem_top)

/-- Every morphism from `X ∈ supportTorsionClass W` to `Y ∈ supportTorsionFreeClass W` is zero. -/
theorem hom_eq_zero_of_supportTorsion_of_supportTorsionFree {W : Set (PrimeSpectrum R)}
    {X Y : ModuleCat.{v} R} (φ : X ⟶ Y) (hX : supportTorsionClass W X)
    (hY : supportTorsionFreeClass W Y) :
    φ = 0 := by
  ext x
  have hx : x ∈ Module.supportTorsion W X := by rw [supportTorsionClass_iff.mp hX]; trivial
  have hfx : φ.hom x ∈ Module.supportTorsion W Y :=
    Module.map_supportTorsion_le W φ.hom ⟨x, hx, rfl⟩
  rw [supportTorsionFreeClass_iff.mp hY, Submodule.mem_bot] at hfx
  exact hfx

/-- `(supportTorsionClass W, supportTorsionFreeClass W)` is a Dickson torsion pair in
`ModuleCat.{v} R` for any commutative ring `R` and any subset `W : Set (PrimeSpectrum R)`. -/
theorem isDicksonTorsionPair_supportTorsion (W : Set (PrimeSpectrum R)) :
    Abelian.IsDicksonTorsionPair (supportTorsionClass.{u, v} W)
      (supportTorsionFreeClass.{u, v} W) :=
  ModuleCat.isDicksonTorsionPair_of_exists_submodule _ _
    (fun _ _ φ hX hY ↦ hom_eq_zero_of_supportTorsion_of_supportTorsionFree φ hX hY) fun M ↦
      ⟨Module.supportTorsion W M, Module.isSupportTorsion_supportTorsion W M,
        Module.isSupportTorsionfree_quotient_supportTorsion W M⟩

/-- `(supportTorsionClass W, supportTorsionFreeClass W)` is an ordinary torsion theory in
`ModuleCat.{v} R` for any commutative ring `R` and any `W : Set (PrimeSpectrum R)`. -/
theorem torsionTheory_supportTorsion (W : Set (PrimeSpectrum R)) :
    Abelian.TorsionTheory (supportTorsionClass.{u, v} W) (supportTorsionFreeClass.{u, v} W) :=
  (isDicksonTorsionPair_supportTorsion W).torsionTheory

/-- `(supportTorsionClass W, supportTorsionFreeClass W)` is a hereditary Dickson torsion pair. -/
theorem isHereditaryTorsionPair_supportTorsion (W : Set (PrimeSpectrum R)) :
    Abelian.IsHereditaryTorsionPair (supportTorsionClass.{u, v} W)
      (supportTorsionFreeClass.{u, v} W) :=
  ⟨isDicksonTorsionPair_supportTorsion W, inferInstance⟩

/-- `supportTorsionFreeClass W` equals the right Hom-orthogonal `(supportTorsionClass W)^⊥`. -/
theorem supportTorsionFreeClass_eq_rightOrthogonal (W : Set (PrimeSpectrum R)) :
    supportTorsionFreeClass.{u, v} W = (supportTorsionClass.{u, v} W).rightOrthogonal :=
  (isDicksonTorsionPair_supportTorsion W).rightOrthogonal_eq.symm

/-- `supportTorsionClass W` equals the left Hom-orthogonal `^⊥(supportTorsionFreeClass W)`. -/
theorem supportTorsionClass_eq_leftOrthogonal (W : Set (PrimeSpectrum R)) :
    supportTorsionClass.{u, v} W = (supportTorsionFreeClass.{u, v} W).leftOrthogonal :=
  (isDicksonTorsionPair_supportTorsion W).leftOrthogonal_eq.symm

/-- `supportTorsionClass W` is a torsion class in `ModuleCat R`. -/
instance instIsTorsionClassSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    Abelian.IsTorsionClass (supportTorsionClass.{u, v} W) :=
  (torsionTheory_supportTorsion W).isTorsionClass

/-- `supportTorsionFreeClass W` is a torsion-free class in `ModuleCat R`. -/
instance instIsTorsionFreeClassSupportTorsionFreeClass (W : Set (PrimeSpectrum R)) :
    Abelian.IsTorsionFreeClass (supportTorsionFreeClass.{u, v} W) :=
  (torsionTheory_supportTorsion W).isTorsionFreeClass

/-- `supportTorsionClass W` is a hereditary torsion class in `ModuleCat R`. -/
instance instIsHereditaryTorsionClassSupportTorsionClass (W : Set (PrimeSpectrum R)) :
    Abelian.IsHereditaryTorsionClass (supportTorsionClass.{u, v} W) where

/-- For any `M : ModuleCat R`, the canonical short exact sequence
`0 ⟶ Γ_W(M) ⟶ M ⟶ M / Γ_W(M) ⟶ 0` exhibits `M` in
`supportTorsionClass W * supportTorsionFreeClass W`. -/
theorem mem_extensionSubcategory_supportTorsion_supportTorsionFree (W : Set (PrimeSpectrum R))
    (M : ModuleCat.{v} R) :
    extensionSubcategory (supportTorsionClass.{u, v} W) (supportTorsionFreeClass.{u, v} W) M :=
  (moduleCat_extensionSubcategory_iff_exists_submodule M).mpr
    ⟨Module.supportTorsion W M, Module.isSupportTorsion_supportTorsion W M,
      Module.isSupportTorsionfree_quotient_supportTorsion W M⟩

/-- The extension subcategory `supportTorsionClass W * supportTorsionFreeClass W` is all of
`ModuleCat R`. -/
theorem extensionSubcategory_supportTorsion_supportTorsionFree (W : Set (PrimeSpectrum R)) :
    extensionSubcategory (supportTorsionClass.{u, v} W) (supportTorsionFreeClass.{u, v} W) =
      ⊤ :=
  extensionSubcategory_eq_top_of_torsionTheory (torsionTheory_supportTorsion W)

/-- Inclusion $\mathcal{T}_V * \mathcal{T}_W \subseteq \mathcal{T}_{V \cup W}$ for arbitrary
commutative rings `R` and arbitrary subsets `V, W : Set (PrimeSpectrum R)`. -/
theorem extensionSubcategory_supportTorsionClass_le (V W : Set (PrimeSpectrum R)) :
    extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) ≤
      supportTorsionClass.{u, v} (V ∪ W) := by
  intro M hM
  rw [extensionSubcategory_iff] at hM
  rcases hM with ⟨S, rfl, hS, hV₁, hW₃⟩
  rw [supportTorsionClass_iff_support_subset] at hV₁ hW₃ ⊢
  have hEx : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  exact (Module.support_subset_union_of_exact hEx).trans
    (Set.union_subset (hV₁.trans Set.subset_union_left) (hW₃.trans Set.subset_union_right))

/-! ### Stability Under Injective Envelopes and Yoshizawa's `[Y-2012]` Lemmas -/

section NoetherianResults

variable [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, an injective envelope preserves
`Module.associatedPrimeSpectrum`. -/
theorem associatedPrimeSpectrum_eq_of_isInjectiveEnvelope {M E : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup E] [Module R E] {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.associatedPrimeSpectrum R M = Module.associatedPrimeSpectrum R E := by
  ext p
  simp only [Module.mem_associatedPrimeSpectrum_iff, hf.associatedPrimes_eq]

/-- Over a commutative Noetherian ring `R`, for every specialization-closed subset
`W : Set (PrimeSpectrum R)`, `supportTorsionClass W` is a stable Serre subcategory of
`ModuleCat R`. -/
theorem isStableSerreClass_supportTorsionClass {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    IsStableSerreClass (supportTorsionClass.{u, v} W) where
  prop_of_isInjectiveEnvelope {M E} f hf hM := by
    rw [supportTorsionClass_iff_associatedPrimeSpectrum_subset hW] at hM ⊢
    rwa [← associatedPrimeSpectrum_eq_of_isInjectiveEnvelope hf]

/-- **`[Y-2012, Lemma 2.1]`**: over a commutative Noetherian ring `R`, for any
specialization-closed subset `W : Set (PrimeSpectrum R)` and any `R`-module `M`,
$\mathrm{Ass}_R(M) = \mathrm{Ass}_R(\Gamma_W(M)) \cup \mathrm{Ass}_R(M / \Gamma_W(M))$. -/
theorem associatedPrimeSpectrum_eq_union_supportTorsion {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) {M : Type*} [AddCommGroup M] [Module R M] :
    Module.associatedPrimeSpectrum R M =
      Module.associatedPrimeSpectrum R (Module.supportTorsion W M) ∪
        Module.associatedPrimeSpectrum R (M ⧸ Module.supportTorsion W M) := by
  rw [Module.associatedPrimeSpectrum_supportTorsion hW,
    Module.associatedPrimeSpectrum_quotient_supportTorsion hW, Set.inter_union_sdiff]

/-- **`[Y-2012, Lemma 2.2(1)]`**: over a commutative Noetherian ring `R`, for
specialization-closed subsets `V, W : Set (PrimeSpectrum R)`, one has the extension-subcategory
equality $\mathcal{T}_V * \mathcal{T}_W = \mathcal{T}_{V \cup W}$. -/
theorem extensionSubcategory_supportTorsionClass {V W : Set (PrimeSpectrum R)}
    (hV : StableUnderSpecialization V) (hW : StableUnderSpecialization W) :
    extensionSubcategory (supportTorsionClass.{u, v} V) (supportTorsionClass.{u, v} W) =
      supportTorsionClass.{u, v} (V ∪ W) := by
  refine le_antisymm (extensionSubcategory_supportTorsionClass_le V W) fun M hM ↦ ?_
  have hVW : StableUnderSpecialization (V ∪ W) :=
    fun _ _ hpq ↦ Or.imp (hV hpq) (hW hpq)
  rw [supportTorsionClass_iff_associatedPrimeSpectrum_subset hVW] at hM
  refine (moduleCat_extensionSubcategory_iff_exists_submodule M).mpr
    ⟨Module.supportTorsion V M, Module.isSupportTorsion_supportTorsion V M, ?_⟩
  rw [supportTorsionClass_iff_associatedPrimeSpectrum_subset hW,
    Module.associatedPrimeSpectrum_quotient_supportTorsion hV]
  exact Set.sdiff_subset_iff.mpr hM

end NoetherianResults

end SupportTorsionClasses

end Papers.arxiv_2405_14152
