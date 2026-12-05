module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi,
   Mohammad Amin Hamlehdari, Shokrollah Salarian, "The stable category of monomorphisms between
   (Gorenstein) projective modules with applications", arXiv:2405.16514,
   https://arxiv.org/abs/2405.16514, DOI: https://doi.org/10.1515/forum-2023-0317. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16514.Basic
public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.Stable.FullSubcategory

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Category.FGModuleCat.Injective
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.GorensteinProjective.Extension

/-!
# Frobenius Structure on `Mon(ω, G)` and `Mon(ω, P)` (`arXiv:2405.16514`)

Formalization of the Frobenius exact structure on $\mathrm{Mon}(\omega, \mathcal{G})$ and
$\mathrm{Mon}(\omega, \mathcal{P})$, the null-homotopy characterization in
$\mathrm{Mon}(\omega, \mathcal{P})$, and the fully faithful triangulated inclusion
$\underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \hookrightarrow
\underline{\mathrm{Mon}}(\omega, \mathcal{G})$ from Section 2 (and Theorem 1.1(1)) of
Bahlekeh, Fotouhi, Hamlehdari, and Salarian, *The stable category of monomorphisms between
(Gorenstein) projective modules with applications* (`arXiv:2405.16514`).

## Main declarations

- `Papers.arxiv_2405_16514.exists_factor_shortExact_hom`: factorization of a morphism of short
  exact sequences of modules through a pushout-pullback middle short exact sequence.
- `Papers.arxiv_2405_16514.nonempty_splitting_cobaseChange_smul`,
  `Papers.arxiv_2405_16514.exists_comp_eq_smul_of_shortExact`: the pushout of a short exact
  sequence of $S$-modules along multiplication by $\omega$ splits whenever $\omega$ annihilates the
  quotient term.
- `Papers.arxiv_2405_16514.sigmaHom`, `Papers.arxiv_2405_16514.existsUnique_sigmaHom`,
  `Papers.arxiv_2405_16514.sigmaHom_naturality`: for every $(G \xrightarrow{g} P) \in
  \mathrm{Mon}(\omega, \mathcal{G})$, the unique natural companion morphism $g_\Sigma : P \to G$
  satisfying $g \circ g_\Sigma = \omega \cdot \mathrm{id}_P$,
  $g_\Sigma \circ g = \omega \cdot \mathrm{id}_G$, and $\omega \cdot \mathrm{Coker}(g_\Sigma) = 0$.
- `Papers.arxiv_2405_16514.idObj`, `Papers.arxiv_2405_16514.smulObj`,
  `Papers.arxiv_2405_16514.idObjProj`, `Papers.arxiv_2405_16514.smulObjProj`: the canonical
  projective-injective objects $(Q \xrightarrow{\mathrm{id}} Q)$ and
  $(Q \xrightarrow{\omega} Q)$ for finitely generated projective $Q$.
- `Papers.arxiv_2405_16514.isProjective_idObj`, `Papers.arxiv_2405_16514.isInjective_idObj`,
  `Papers.arxiv_2405_16514.isProjective_smulObj`,
  `Papers.arxiv_2405_16514.isInjective_smulObj`: projectivity and injectivity of the canonical
  objects in `exactStructure S ω`.
- `Papers.arxiv_2405_16514.enoughProjectives`, `Papers.arxiv_2405_16514.enoughInjectives`:
  $\mathrm{Mon}(\omega, \mathcal{G})$ has enough projectives and injectives.
- `Papers.arxiv_2405_16514.isProjective_iff_exists_retract_idObj_biprod_smulObj`,
  `Papers.arxiv_2405_16514.isInjective_iff_exists_retract_idObj_biprod_smulObj`,
  `Papers.arxiv_2405_16514.isProjective_iff_isInjective`: characterization of projective and
  injective objects of $\mathrm{Mon}(\omega, \mathcal{G})$ as retracts of
  $(Q \xrightarrow{\mathrm{id}} Q) \oplus (P \xrightarrow{\omega} P)$.
- `Papers.arxiv_2405_16514.exactStructure_isFrobenius`: $\mathrm{Mon}(\omega, \mathcal{G})$ is a
  Frobenius category.
- `Papers.arxiv_2405_16514.isFrobeniusSubcategory_isMonProjectiveInG`,
  `Papers.arxiv_2405_16514.projectiveSubExactStructure_isFrobenius`,
  `Papers.arxiv_2405_16514.projectiveExactStructure_isFrobenius`,
  `Papers.arxiv_2405_16514.projectiveExactStructure_isProjective_iff`:
  $\mathrm{Mon}(\omega, \mathcal{P})$ is a Frobenius subcategory of
  $\mathrm{Mon}(\omega, \mathcal{G})$ with the same projective objects.
- `Papers.arxiv_2405_16514.IsNullHomotopicMonProj`,
  `Papers.arxiv_2405_16514.isNullHomotopicMonProj_iff_mem_projectiveStableIdeal`:
  null-homotopic morphisms in $\mathrm{Mon}(\omega, \mathcal{P})$ coincide with morphisms factoring
  through projective objects.
- `Papers.arxiv_2405_16514.stableConflationExact_monProjectiveToMonGorensteinProjective`,
  `Papers.arxiv_2405_16514.stableMonProjectiveInclusion`,
  `Papers.arxiv_2405_16514.stableMonProjectiveInclusion_full`,
  `Papers.arxiv_2405_16514.stableMonProjectiveInclusion_faithful`,
  `Papers.arxiv_2405_16514.stableMonProjectiveInclusionCommShift`,
  `Papers.arxiv_2405_16514.stableMonProjectiveInclusion_isTriangulated`: the inclusion
  $i : \mathrm{Mon}(\omega, \mathcal{P}) \hookrightarrow \mathrm{Mon}(\omega, \mathcal{G})$
  induces a fully faithful triangulated functor
  $\underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \hookrightarrow
  \underline{\mathrm{Mon}}(\omega, \mathcal{G})$.

## Source correspondence

`main.tex`:
- Theorem 1.1(1) (line 240) and Theorem 2.19 (lines 409–412):
  `stableConflationExact_monProjectiveToMonGorensteinProjective`,
  `stableMonProjectiveInclusion`, `stableMonProjectiveInclusion_full`,
  `stableMonProjectiveInclusion_faithful`, `stableMonProjectiveInclusionCommShift`,
  `stableMonProjectiveInclusion_isTriangulated`.
- `\label{1.1}` (Lemma 2.10, lines 344–348): `exists_factor_shortExact_hom`.
- `\label{split}` (Lemma 2.11, lines 351–357): `nonempty_splitting_cobaseChange_smul`,
  `exists_comp_eq_smul_of_shortExact`.
- `\label{proj}` (Lemma 2.12, lines 360–369): `isProjective_idObj`, `isInjective_idObj`,
  `isProjective_smulObj`, `isInjective_smulObj`.
- `\label{si}` (Lemma 2.13, lines 371–375): `sigmaHom`, `hom_comp_sigmaHom`,
  `sigmaHom_comp_hom`, `cokernelAnnihilatedBy_sigmaHom`, `mono_sigmaHom`, `sigmaHom_unique`,
  `existsUnique_sigmaHom`, `sigmaHom_naturality`.
- `\label{eno}` (Proposition 2.14, lines 378–381): `enoughProjectives`, `enoughInjectives`.
- `\label{inj}` (Lemma 2.15, lines 383–387):
  `isProjective_iff_exists_retract_idObj_biprod_smulObj`,
  `isInjective_iff_exists_retract_idObj_biprod_smulObj`, `isProjective_iff_isInjective`.
- `\label{frob}` (Theorem 2.16, lines 389–392): `exactStructure_isFrobenius`.
- `\label{s1}` (Corollary 2.17, lines 396–400): `isFrobeniusSubcategory_isMonProjectiveInG`,
  `projectiveSubExactStructure_isFrobenius`, `projectiveExactStructure_isFrobenius`,
  `projectiveExactStructure_isProjective_iff`.
- Remark 2.18 (lines 405–406): `IsNullHomotopicMonProj`,
  `isNullHomotopicMonProj_iff_mem_projectiveStableIdeal`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace Papers.arxiv_2405_16514

open scoped ArrowAbelian

universe u

/-! ### 1. Factorization and Splitting Lemmas for Short Exact Sequences of Modules -/

section ShortExactLemmas

/-- Any morphism `φ : E ⟶ E'` between short exact sequences of modules factors through a middle
short exact sequence `0 ⟶ E'.X₁ ⟶ T ⟶ E.X₃ ⟶ 0` whose left square from `E` is a pushout and
whose right square into `E'` is a pullback. -/
theorem exists_factor_shortExact_hom {R : Type u} [Ring R]
    {E E' : ShortComplex (ModuleCat.{u} R)} (hE : E.ShortExact) (hE' : E'.ShortExact)
    (φ : E ⟶ E') :
    ∃ (T : ModuleCat.{u} R) (f'' : E'.X₁ ⟶ T) (g'' : T ⟶ E.X₃) (hfg'' : f'' ≫ g'' = 0)
      (β₁ : E.X₂ ⟶ T) (β₂ : T ⟶ E'.X₂),
      (ShortComplex.mk f'' g'' hfg'').ShortExact ∧
      CategoryTheory.IsPushout E.f φ.τ₁ β₁ f'' ∧
      CategoryTheory.IsPullback β₂ g'' E'.g φ.τ₃ ∧
      β₁ ≫ g'' = E.g ∧
      f'' ≫ β₂ = E'.f ∧
      β₂ ≫ E'.g = g'' ≫ φ.τ₃ ∧
      β₁ ≫ β₂ = φ.τ₂ := by
  let E_ab := ExactStructure.abelian (ModuleCat.{u} R)
  have sq : CategoryTheory.IsPushout E.f φ.τ₁ (pushout.inl E.f φ.τ₁) (pushout.inr E.f φ.τ₁) :=
    CategoryTheory.IsPushout.of_hasPushout E.f φ.τ₁
  have hE''_conf : E_ab.Conflation (cobaseChange E sq) :=
    E_ab.conflation_cobaseChange ((ExactStructure.abelian_conflation E).mpr hE) sq
  rw [cobaseChange_def] at hE''_conf
  have hE'' : (ShortComplex.mk (pushout.inr E.f φ.τ₁) (cobaseChangeπ E sq) (by simp)).ShortExact :=
    (ExactStructure.abelian_conflation _).mp hE''_conf
  let β₂ : pushout E.f φ.τ₁ ⟶ E'.X₂ := sq.desc φ.τ₂ E'.f φ.comm₁₂.symm
  have hcomm₂₃ : β₂ ≫ E'.g = cobaseChangeπ E sq ≫ φ.τ₃ := by
    apply sq.hom_ext
    · simp [β₂, φ.comm₂₃]
    · simp [β₂]
  let ψ₂ : ShortComplex.mk (pushout.inr E.f φ.τ₁) (cobaseChangeπ E sq) (by simp) ⟶ E' :=
    { τ₁ := 𝟙 E'.X₁
      τ₂ := β₂
      τ₃ := φ.τ₃
      comm₁₂ := by simp [β₂]
      comm₂₃ := hcomm₂₃ }
  have hpb : CategoryTheory.IsPullback β₂ (cobaseChangeπ E sq) E'.g φ.τ₃ :=
    E_ab.isPullback_of_conflation_of_isIso₁ ψ₂ hE''_conf
      ((ExactStructure.abelian_conflation E').mpr hE')
  exact ⟨pushout E.f φ.τ₁, pushout.inr E.f φ.τ₁, cobaseChangeπ E sq, by simp,
    pushout.inl E.f φ.τ₁, β₂, hE'', sq, hpb, inl_cobaseChangeπ E sq, sq.inr_desc _ _ _,
    hcomm₂₃, sq.inl_desc _ _ _⟩

/-- If `0 ⟶ M' ⟶ M ⟶ M'' ⟶ 0` is a short exact sequence of `S`-modules with `ω • M'' = 0`, then
the pushout (cobase change) of the sequence along `ω • 𝟙 M'` splits. -/
theorem nonempty_splitting_cobaseChange_smul {S : Type u} [CommRing S] {ω : S}
    {E : ShortComplex (ModuleCat.{u} S)} (hE : E.ShortExact)
    (hω : ∀ z : E.X₃, ω • z = 0)
    {T : ModuleCat.{u} S} {v : E.X₂ ⟶ T} {w : E.X₁ ⟶ T}
    (sq : CategoryTheory.IsPushout E.f (ω • 𝟙 E.X₁) v w) :
    Nonempty (cobaseChange E sq).Splitting := by
  let φ : E ⟶ E :=
    { τ₁ := ω • 𝟙 E.X₁
      τ₂ := ω • 𝟙 E.X₂
      τ₃ := ω • 𝟙 E.X₃
      comm₁₂ := by simp
      comm₂₃ := by simp }
  obtain ⟨T', f'', g'', hfg'', β₁, β₂, hE'', sq', _, _, hf''β₂, hβ₂g, _⟩ :=
    exists_factor_shortExact_hom hE hE φ
  have hω₃ : ω • 𝟙 E.X₃ = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact hω z
  have hβ₂_zero : β₂ ≫ E.g = 0 := by
    rw [hβ₂g]
    change g'' ≫ (ω • 𝟙 E.X₃) = 0
    rw [hω₃, comp_zero]
  have : Mono E.f := hE.mono_f
  let r' : T' ⟶ E.X₁ := hE.exact.lift β₂ hβ₂_zero
  have hr'f : r' ≫ E.f = β₂ := hE.exact.lift_f β₂ hβ₂_zero
  have hret' : f'' ≫ r' = 𝟙 E.X₁ := by
    rw [← cancel_mono E.f, Category.assoc, hr'f, hf''β₂, Category.id_comp]
  let e : T ≅ T' := sq.isoIsPushout _ _ sq'
  have hret : w ≫ (e.hom ≫ r') = 𝟙 E.X₁ := by
    rw [← Category.assoc, sq.inr_isoIsPushout_hom _ _ sq', hret']
  have hC : (cobaseChange E sq).ShortExact :=
    (ExactStructure.abelian_conflation _).mp
      ((ExactStructure.abelian (ModuleCat.{u} S)).conflation_cobaseChange
        ((ExactStructure.abelian_conflation E).mpr hE) sq)
  rw [cobaseChange_def] at hC ⊢
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction _ hC.exact (e.hom ≫ r') hret hC.epi_g⟩

/-- If `0 ⟶ M' ⟶ M ⟶ M'' ⟶ 0` is a short exact sequence of `S`-modules with `ω • M'' = 0`, then
there exists `r : M ⟶ M'` satisfying `f ≫ r = ω • 𝟙 M'`. -/
theorem exists_comp_eq_smul_of_shortExact {S : Type u} [CommRing S] {ω : S}
    {E : ShortComplex (ModuleCat.{u} S)} (hE : E.ShortExact)
    (hω : ∀ z : E.X₃, ω • z = 0) :
    ∃ r : E.X₂ ⟶ E.X₁, E.f ≫ r = ω • 𝟙 E.X₁ := by
  have sq : CategoryTheory.IsPushout E.f (ω • 𝟙 E.X₁)
      (pushout.inl E.f (ω • 𝟙 E.X₁)) (pushout.inr E.f (ω • 𝟙 E.X₁)) :=
    CategoryTheory.IsPushout.of_hasPushout E.f (ω • 𝟙 E.X₁)
  have hsp : Nonempty (cobaseChange E sq).Splitting :=
    nonempty_splitting_cobaseChange_smul hE hω sq
  rw [cobaseChange_def] at hsp
  obtain ⟨sp⟩ := hsp
  refine ⟨pushout.inl E.f (ω • 𝟙 E.X₁) ≫ sp.r, ?_⟩
  rw [← Category.assoc, sq.w, Category.assoc]
  have hfr : pushout.inr E.f (ω • 𝟙 E.X₁) ≫ sp.r = 𝟙 E.X₁ := sp.f_r
  rw [hfr, Category.comp_id]

end ShortExactLemmas

/-! ### 2. The Companion Morphism `sigmaHom` and Canonical Projective-Injective Objects -/

section SigmaHomAndCanonicalObjects

variable {S : Type u} [CommRing S] {ω : S}

/-- Multiplication by a nonzerodivisor `ω` on a finitely generated projective `S`-module is a
monomorphism in `FGModuleCat.{u} S`. -/
theorem mono_smul_id_of_projective (hω : ω ∈ nonZeroDivisors S)
    (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    Mono (ω • 𝟙 Q) := by
  have hreg : IsSMulRegular Q ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  refine (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).mono_of_mono_map ?_
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  exact hreg hxy

/-- Every monomorphism in `FGModuleCat.{u} S` has an injective underlying linear map. -/
theorem injective_of_mono_fgModule {X Y : FGModuleCat.{u} S} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective
    ((forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).map f)).mp
    ((forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).map_mono f)

/-- For any object `X = (G ⟶ P)` in `Mon(ω, G)`, the unique morphism `g_Σ : P ⟶ G` in
`FGModuleCat.{u} S` satisfying `g_Σ ≫ X.obj.hom = ω • 𝟙 P` and `X.obj.hom ≫ g_Σ = ω • 𝟙 G`. -/
noncomputable def sigmaHom (X : MonGorensteinProjectiveCat S ω) :
    X.obj.right ⟶ X.obj.left := by
  have hinj : Function.Injective X.obj.hom.hom.hom := injective_of_mono_fgModule X.obj.hom
  have hrange : ∀ p : X.obj.right, ∃ g : X.obj.left, X.obj.hom.hom.hom g = ω • p :=
    X.property.2.2.2
  let fFun : X.obj.right → X.obj.left := fun p ↦ (hrange p).choose
  have hfFun : ∀ p : X.obj.right, X.obj.hom.hom.hom (fFun p) = ω • p :=
    fun p ↦ (hrange p).choose_spec
  exact FGModuleCat.ofHom
    { toFun := fFun
      map_add' := fun p q ↦ hinj (by rw [map_add, hfFun, hfFun, hfFun, smul_add])
      map_smul' := fun r p ↦ hinj (by
        rw [map_smul, hfFun, RingHom.id_apply, hfFun, smul_comm]) }

/-- Defining identity `sigmaHom X ≫ X.obj.hom = ω • 𝟙 X.obj.right`. -/
@[reassoc (attr := simp)]
theorem sigmaHom_comp_hom (X : MonGorensteinProjectiveCat S ω) :
    sigmaHom X ≫ X.obj.hom = ω • 𝟙 X.obj.right := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact (X.property.2.2.2 p).choose_spec

/-- Defining identity `X.obj.hom ≫ sigmaHom X = ω • 𝟙 X.obj.left`. -/
@[reassoc (attr := simp)]
theorem hom_comp_sigmaHom (X : MonGorensteinProjectiveCat S ω) :
    X.obj.hom ≫ sigmaHom X = ω • 𝟙 X.obj.left := by
  rw [← cancel_mono X.obj.hom, Category.assoc, sigmaHom_comp_hom, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The cokernel of `sigmaHom X` is annihilated by `ω`. -/
theorem cokernelAnnihilatedBy_sigmaHom (X : MonGorensteinProjectiveCat S ω) :
    CokernelAnnihilatedBy S ω (Arrow.mk (sigmaHom X)) := by
  intro g
  refine ⟨X.obj.hom.hom.hom g, ?_⟩
  exact congrArg (fun k : X.obj.left ⟶ X.obj.left ↦ k.hom.hom g) (hom_comp_sigmaHom X)

/-- When `ω` is a nonzerodivisor, `sigmaHom X` is a monomorphism. -/
theorem mono_sigmaHom (hω : ω ∈ nonZeroDivisors S) (X : MonGorensteinProjectiveCat S ω) :
    Mono (sigmaHom X) := by
  have hmono : Mono (sigmaHom X ≫ X.obj.hom) := by
    rw [sigmaHom_comp_hom]
    exact mono_smul_id_of_projective hω X.obj.right
  exact mono_of_mono (sigmaHom X) X.obj.hom

/-- Uniqueness of `sigmaHom X` from the single relation `g ≫ X.obj.hom = ω • 𝟙 X.obj.right`. -/
theorem eq_sigmaHom_of_comp_hom (X : MonGorensteinProjectiveCat S ω)
    {g : X.obj.right ⟶ X.obj.left} (hg : g ≫ X.obj.hom = ω • 𝟙 X.obj.right) :
    g = sigmaHom X := by
  rw [← cancel_mono X.obj.hom, hg, sigmaHom_comp_hom]

/-- Uniqueness of `sigmaHom X` under the conditions of the companion-morphism lemma. -/
theorem sigmaHom_unique (X : MonGorensteinProjectiveCat S ω)
    {g : X.obj.right ⟶ X.obj.left} (hg : g ≫ X.obj.hom = ω • 𝟙 X.obj.right) :
    g = sigmaHom X :=
  eq_sigmaHom_of_comp_hom X hg

/-- For every object `X = (G ⟶ P)` in `Mon(ω, G)`, there is a unique morphism `g_Σ : P ⟶ G`
whose cokernel is annihilated by `ω` and which satisfies `X.obj.hom ≫ g_Σ = ω • 𝟙 G` and
`g_Σ ≫ X.obj.hom = ω • 𝟙 P`. -/
theorem existsUnique_sigmaHom (X : MonGorensteinProjectiveCat S ω) :
    ∃! g : X.obj.right ⟶ X.obj.left,
      CokernelAnnihilatedBy S ω (Arrow.mk g) ∧
      X.obj.hom ≫ g = ω • 𝟙 X.obj.left ∧
      g ≫ X.obj.hom = ω • 𝟙 X.obj.right :=
  ⟨sigmaHom X, ⟨cokernelAnnihilatedBy_sigmaHom X, hom_comp_sigmaHom X, sigmaHom_comp_hom X⟩,
    fun _ ⟨_, _, hcomp⟩ ↦ eq_sigmaHom_of_comp_hom X hcomp⟩

/-- Naturality of `sigmaHom`: every morphism `ψ : X ⟶ Y` in `Mon(ω, G)` intertwines
`sigmaHom X` and `sigmaHom Y`. -/
@[reassoc]
theorem sigmaHom_naturality {X Y : MonGorensteinProjectiveCat S ω} (ψ : X ⟶ Y) :
    ψ.hom.right ≫ sigmaHom Y = sigmaHom X ≫ ψ.hom.left := by
  rw [← cancel_mono Y.obj.hom, Category.assoc, sigmaHom_comp_hom, Category.assoc, ψ.hom.w,
    sigmaHom_comp_hom_assoc, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.id_comp]

/-- Every finitely generated projective `S`-module is Gorenstein-projective. -/
theorem isGorensteinProjective_of_fgProjective (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    IsGorensteinProjective S Q.obj := by
  have : Projective Q.obj :=
    @ModuleCat.projective_of_categoryTheory_projective S _ Q.obj
      (inferInstanceAs (Module.Projective S Q))
  exact TauCeti.isGorensteinProjective_of_projective Q.obj

variable (ω) in
/-- The canonical object `(Q --𝟙 Q--> Q)` in `Mon(ω, G)` for a finitely generated projective
`S`-module `Q`. -/
def idObj (Q : FGModuleCat.{u} S) [Module.Projective S Q] : MonGorensteinProjectiveCat S ω :=
  mkMonGorensteinProjective (𝟙 Q) (isGorensteinProjective_of_fgProjective Q)
    inferInstance (fun p ↦ ⟨ω • p, rfl⟩)

/-- The canonical object `(Q --ω • 𝟙 Q--> Q)` in `Mon(ω, G)` for a finitely generated projective
`S`-module `Q` and a nonzerodivisor `ω`. -/
def smulObj (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    MonGorensteinProjectiveCat S ω :=
  @mkMonGorensteinProjective S _ ω Q Q (ω • 𝟙 Q) (mono_smul_id_of_projective hω Q)
    (isGorensteinProjective_of_fgProjective Q) inferInstance (fun p ↦ ⟨p, rfl⟩)

variable (ω) in
/-- The canonical object `(Q --𝟙 Q--> Q)` in `Mon(ω, P)` for a finitely generated projective
`S`-module `Q`. -/
def idObjProj (Q : FGModuleCat.{u} S) [Module.Projective S Q] : MonProjectiveCat S ω :=
  mkMonProjective (𝟙 Q) inferInstance inferInstance (fun p ↦ ⟨ω • p, rfl⟩)

/-- The canonical object `(Q --ω • 𝟙 Q--> Q)` in `Mon(ω, P)` for a finitely generated projective
`S`-module `Q` and a nonzerodivisor `ω`. -/
def smulObjProj (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    MonProjectiveCat S ω :=
  @mkMonProjective S _ ω Q Q (ω • 𝟙 Q) (mono_smul_id_of_projective hω Q)
    inferInstance inferInstance (fun p ↦ ⟨p, rfl⟩)

@[simp] theorem idObj_left (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObj ω Q).obj.left = Q := rfl

@[simp] theorem idObj_right (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObj ω Q).obj.right = Q := rfl

@[simp] theorem idObj_hom (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObj ω Q).obj.hom = 𝟙 Q := rfl

@[simp] theorem smulObj_left (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObj hω Q).obj.left = Q := rfl

@[simp] theorem smulObj_right (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObj hω Q).obj.right = Q := rfl

@[simp] theorem smulObj_hom (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObj hω Q).obj.hom = ω • 𝟙 Q := rfl

@[simp] theorem idObjProj_left (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObjProj ω Q).obj.left = Q := rfl

@[simp] theorem idObjProj_right (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObjProj ω Q).obj.right = Q := rfl

@[simp] theorem idObjProj_hom (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (idObjProj ω Q).obj.hom = 𝟙 Q := rfl

@[simp] theorem smulObjProj_left (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObjProj hω Q).obj.left = Q := rfl

@[simp] theorem smulObjProj_right (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObjProj hω Q).obj.right = Q := rfl

@[simp] theorem smulObjProj_hom (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : (smulObjProj hω Q).obj.hom = ω • 𝟙 Q := rfl

@[simp] theorem monProjectiveToMonGorensteinProjective_obj_idObjProj
    (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj (idObjProj ω Q) =
      idObj ω Q := rfl

@[simp] theorem monProjectiveToMonGorensteinProjective_obj_smulObjProj
    (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj (smulObjProj hω Q) =
      smulObj hω Q := rfl

@[simp] theorem sigmaHom_idObj (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    sigmaHom (idObj ω Q) = ω • 𝟙 Q :=
  (eq_sigmaHom_of_comp_hom (idObj ω Q) (by
    change (ω • 𝟙 Q) ≫ 𝟙 Q = ω • 𝟙 Q
    simp)).symm

@[simp] theorem sigmaHom_smulObj (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] : sigmaHom (smulObj hω Q) = 𝟙 Q :=
  (eq_sigmaHom_of_comp_hom (smulObj hω Q) (by
    change 𝟙 Q ≫ (ω • 𝟙 Q) = ω • 𝟙 Q
    simp)).symm

end SigmaHomAndCanonicalObjects

/-! ### 3. Projectivity and Injectivity of `(Q --𝟙--> Q)` and `(Q --ω--> Q)` -/

section CanonicalProjectiveInjective

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- For every finitely generated projective `S`-module `Q`, the object `(Q --𝟙 Q--> Q)` is
relatively projective in `Mon(ω, G)`. -/
theorem isProjective_idObj (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (exactStructure S ω).isProjective (idObj ω Q) := by
  rw [ExactStructure.isProjective_iff]
  intro X Y p hp f
  have hepi : Epi p.hom := (exactStructure_isDeflation_iff p).mp hp
  have : Epi p.hom.left := ((ArrowAbelian.epi_iff p.hom).mp hepi).1
  have : Projective Q := FGModuleCat.projective_of_moduleProjective S Q
  let f₁ : Q ⟶ Y.obj.left := f.hom.left
  let f₀ : Q ⟶ Y.obj.right := f.hom.right
  let g₁ : Q ⟶ X.obj.left := Projective.factorThru f₁ p.hom.left
  have hg₁ : g₁ ≫ p.hom.left = f₁ := Projective.factorThru_comp _ _
  let g : idObj ω Q ⟶ X := ObjectProperty.homMk (Arrow.homMk g₁ (g₁ ≫ X.obj.hom) (by simp))
  refine ⟨g, ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ hg₁ ?_)⟩
  change (g₁ ≫ X.obj.hom) ≫ p.hom.right = f₀
  rw [Category.assoc, ← p.hom.w, ← Category.assoc, hg₁]
  have hw : f₁ ≫ Y.obj.hom = 𝟙 Q ≫ f₀ := f.hom.w
  simpa using hw

/-- For every finitely generated projective `S`-module `Q`, the object `(Q --𝟙 Q--> Q)` is
relatively injective in `Mon(ω, G)`. -/
theorem isInjective_idObj (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    (exactStructure S ω).isInjective (idObj ω Q) := by
  rw [ExactStructure.isInjective_iff]
  intro X Y i hi f
  obtain ⟨Z, p, hip, hT⟩ := (ConflationClass.isInflation_iff _ _).mp hi
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hR : (((ShortComplex.mk i p hip).map ((isMonGorensteinProjective S ω).ι ⋙
      Arrow.rightFunc)).map F).ShortExact :=
    ((exactStructure_conflation_iff_left_right _).mp hT).2.map_of_exact F
  have hGZ : IsGorensteinProjective S Z.obj.right.obj :=
    isGorensteinProjective_of_fgProjective Z.obj.right
  have : Module.Projective S Q.obj := inferInstanceAs (Module.Projective S Q)
  let f₁ : X.obj.left ⟶ Q := f.hom.left
  let f₀ : X.obj.right ⟶ Q := f.hom.right
  obtain ⟨g₀', hg₀'⟩ := hGZ.exists_extend hR Q.obj f₀.hom
  let g₀ : Y.obj.right ⟶ Q := ObjectProperty.homMk g₀'
  have hg₀ : i.hom.right ≫ g₀ = f₀ := ObjectProperty.hom_ext _ hg₀'
  let g : Y ⟶ idObj ω Q := ObjectProperty.homMk (Arrow.homMk (Y.obj.hom ≫ g₀) g₀ (by simp))
  refine ⟨g, ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ ?_ hg₀)⟩
  change i.hom.left ≫ Y.obj.hom ≫ g₀ = f₁
  rw [← Category.assoc, i.hom.w, Category.assoc, hg₀]
  have hw : f₁ ≫ 𝟙 Q = X.obj.hom ≫ f₀ := f.hom.w
  simpa using hw.symm

/-- For every finitely generated projective `S`-module `Q` and nonzerodivisor `ω`, the object
`(Q --ω • 𝟙 Q--> Q)` is relatively projective in `Mon(ω, G)`. -/
theorem isProjective_smulObj (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] :
    (exactStructure S ω).isProjective (smulObj hω Q) := by
  rw [ExactStructure.isProjective_iff]
  intro X Y p hp f
  have hepi : Epi p.hom := (exactStructure_isDeflation_iff p).mp hp
  have : Epi p.hom.right := ((ArrowAbelian.epi_iff p.hom).mp hepi).2
  have : Projective Q := FGModuleCat.projective_of_moduleProjective S Q
  let f₁ : Q ⟶ Y.obj.left := f.hom.left
  let f₀ : Q ⟶ Y.obj.right := f.hom.right
  let g₀ : Q ⟶ X.obj.right := Projective.factorThru f₀ p.hom.right
  have hg₀ : g₀ ≫ p.hom.right = f₀ := Projective.factorThru_comp _ _
  let g : smulObj hω Q ⟶ X :=
    ObjectProperty.homMk (Arrow.homMk (g₀ ≫ sigmaHom X) g₀ (by simp))
  refine ⟨g, ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ ?_ hg₀)⟩
  change (g₀ ≫ sigmaHom X) ≫ p.hom.left = f₁
  rw [← cancel_mono Y.obj.hom, Category.assoc, p.hom.w, Category.assoc, sigmaHom_comp_hom_assoc,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, hg₀]
  have hw : f₁ ≫ Y.obj.hom = (ω • 𝟙 Q) ≫ f₀ := f.hom.w
  simpa using hw.symm

/-- For every finitely generated projective `S`-module `Q` and nonzerodivisor `ω`, the object
`(Q --ω • 𝟙 Q--> Q)` is relatively injective in `Mon(ω, G)`. -/
theorem isInjective_smulObj (hω : ω ∈ nonZeroDivisors S) (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] :
    (exactStructure S ω).isInjective (smulObj hω Q) := by
  rw [ExactStructure.isInjective_iff]
  intro X Y i hi f
  obtain ⟨Z, p, hip, hT⟩ := (ConflationClass.isInflation_iff _ _).mp hi
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hL : (((ShortComplex.mk i p hip).map ((isMonGorensteinProjective S ω).ι ⋙
      Arrow.leftFunc)).map F).ShortExact :=
    ((exactStructure_conflation_iff_left_right _).mp hT).1.map_of_exact F
  have : Module.Projective S Q.obj := inferInstanceAs (Module.Projective S Q)
  let f₁ : X.obj.left ⟶ Q := f.hom.left
  let f₀ : X.obj.right ⟶ Q := f.hom.right
  obtain ⟨g₁', hg₁'⟩ := Z.property.2.1.exists_extend hL Q.obj f₁.hom
  let g₁ : Y.obj.left ⟶ Q := ObjectProperty.homMk g₁'
  have hg₁ : i.hom.left ≫ g₁ = f₁ := ObjectProperty.hom_ext _ hg₁'
  let g : Y ⟶ smulObj hω Q :=
    ObjectProperty.homMk (Arrow.homMk g₁ (sigmaHom Y ≫ g₁) (by simp))
  refine ⟨g, ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ hg₁ ?_)⟩
  change i.hom.right ≫ sigmaHom Y ≫ g₁ = f₀
  have : Mono (ω • 𝟙 Q) := mono_smul_id_of_projective hω Q
  rw [← cancel_mono (ω • 𝟙 Q), sigmaHom_naturality_assoc, hg₁, Category.assoc]
  have hw : f₁ ≫ (ω • 𝟙 Q) = X.obj.hom ≫ f₀ := f.hom.w
  rw [hw, sigmaHom_comp_hom_assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

end CanonicalProjectiveInjective

/-! ### 4. Enough Projectives and Enough Injectives in `Mon(ω, G)` -/

section EnoughProjectivesInjectives

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- Helper: a short complex in `FGModuleCat.{u} S` is short exact if its image in `ModuleCat.{u} S`
is short exact. -/
private theorem fgModule_shortExact_of_map_forget₂
    {T : ShortComplex (FGModuleCat.{u} S)}
    (hT : (T.map (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S))).ShortExact) :
    T.ShortExact := by
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hmf : Mono T.f := F.mono_of_mono_map hT.mono_f
  have heg : Epi T.g := F.epi_of_epi_map hT.epi_g
  refine ShortComplex.ShortExact.mk' ?_ hmf heg
  rw [ShortComplex.exact_iff_isZero_homology]
  have hz : IsZero (F.obj T.homology) :=
    IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp hT.exact)
      (T.mapHomologyIso F).symm
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  exact F.map_injective (by simpa [F.map_id, F.map_zero] using hz)

/-- Helper: every object `X` in `Mon(ω, G)` admits a deflation from
`idObj ω Q ⊞ smulObj hω X.obj.right` for a finitely generated projective module `Q`. -/
private theorem exists_deflation_from_idObj_biprod_smulObj (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    ∃ (Q : FGModuleCat.{u} S) (_ : Module.Projective S Q)
      (p : idObj ω Q ⊞ smulObj hω X.obj.right ⟶ X),
      (exactStructure S ω).IsDeflation p := by
  let Q : FGModuleCat.{u} S := Projective.over X.obj.left
  have hPQ : Module.Projective S Q := FGModuleCat.moduleProjective_of_projective Q
  let π : Q ⟶ X.obj.left := Projective.π X.obj.left
  have hEpiπ : Epi π := inferInstanceAs (Epi (Projective.π X.obj.left))
  let p₁ : idObj ω Q ⟶ X :=
    ObjectProperty.homMk (Arrow.homMk π (π ≫ X.obj.hom) (by simp))
  let p₂ : smulObj hω X.obj.right ⟶ X :=
    ObjectProperty.homMk (Arrow.homMk (sigmaHom X) (𝟙 X.obj.right) (by simp))
  let p : idObj ω Q ⊞ smulObj hω X.obj.right ⟶ X := biprod.desc p₁ p₂
  have hp : (exactStructure S ω).IsDeflation p := by
    rw [exactStructure_isDeflation_iff, ArrowAbelian.epi_iff]
    constructor
    · have h1 : (biprod.inl : idObj ω Q ⟶ _).hom.left ≫ p.hom.left = π :=
        congrArg (fun k : idObj ω Q ⟶ X ↦ k.hom.left) (biprod.inl_desc p₁ p₂)
      have : Epi ((biprod.inl : idObj ω Q ⟶ _).hom.left ≫ p.hom.left) := by
        rw [h1]
        exact hEpiπ
      exact epi_of_epi (biprod.inl : idObj ω Q ⟶ _).hom.left p.hom.left
    · have h2 : (biprod.inr : smulObj hω X.obj.right ⟶ _).hom.right ≫ p.hom.right =
          𝟙 X.obj.right :=
        congrArg (fun k : smulObj hω X.obj.right ⟶ X ↦ k.hom.right) (biprod.inr_desc p₁ p₂)
      have : Epi ((biprod.inr : smulObj hω X.obj.right ⟶ _).hom.right ≫ p.hom.right) := by
        rw [h2]
        exact IsIso.epi_of_iso (𝟙 X.obj.right)
      exact epi_of_epi (biprod.inr : smulObj hω X.obj.right ⟶ _).hom.right p.hom.right
  exact ⟨Q, hPQ, p, hp⟩

/-- The exact category `Mon(ω, G)` has enough projectives. -/
theorem enoughProjectives (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).EnoughProjectives where
  presentation X := by
    obtain ⟨Q, hPQ, p, hp⟩ := exists_deflation_from_idObj_biprod_smulObj hω X
    obtain ⟨K, i, hip, hConf⟩ := (ConflationClass.isDeflation_iff _ _).mp hp
    exact ⟨{
      K := K
      P := idObj ω Q ⊞ smulObj hω X.obj.right
      i := i
      p := p
      zero := hip
      conflation := hConf
      isProjective := ExactStructure.isProjective_biprod (isProjective_idObj Q)
        (isProjective_smulObj hω X.obj.right) }⟩

open ZeroObject in
/-- Helper: given a short exact sequence `0 ⟶ G --h--> Q --h'--> G' ⟶ 0` in `FGModuleCat.{u} S`
and `α : Q ⟶ P` with `h ≫ α = g`, the twisted sequence
`0 ⟶ G --(h, g)--> Q ⊞ P --[[h', 0], [-α, 1]]--> G' ⊞ P ⟶ 0` is short exact. -/
private theorem shortExact_twisted_biprod {G Q G' P : FGModuleCat.{u} S}
    {h : G ⟶ Q} {h' : Q ⟶ G'} {hhh' : h ≫ h' = 0}
    (hS : (ShortComplex.mk h h' hhh').ShortExact)
    {g : G ⟶ P} {α : Q ⟶ P} (hα : h ≫ α = g) :
    (ShortComplex.mk
      (biprod.lift h g)
      (biprod.desc (biprod.lift h' (-α)) (biprod.inr : P ⟶ G' ⊞ P))
      (by
        rw [biprod.lift_desc]
        apply biprod.hom_ext <;> simp [hhh', hα])).ShortExact := by
  let E_fg := ExactStructure.abelian (FGModuleCat.{u} S)
  let S₁ : ShortComplex (FGModuleCat.{u} S) := ShortComplex.mk h h' hhh'
  let S₂ : ShortComplex (FGModuleCat.{u} S) :=
    ShortComplex.mk (0 : (0 : FGModuleCat.{u} S) ⟶ P) (𝟙 P) (by simp)
  have hS₁ : E_fg.Conflation S₁ := (ExactStructure.abelian_conflation S₁).mpr hS
  have hS₂ : E_fg.Conflation S₂ := E_fg.conflation_zero_id P
  have hBiprod : (S₁.biprod S₂).ShortExact :=
    (ExactStructure.abelian_conflation _).mp (E_fg.conflation_biprod hS₁ hS₂)
  let eG : G ⊞ (0 : FGModuleCat.{u} S) ≅ G :=
    { hom := biprod.fst
      inv := biprod.inl
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · exact (isZero_zero _).eq_of_src _ _
      inv_hom_id := by simp }
  let u : Q ⊞ P ≅ Q ⊞ P :=
    { hom := biprod.desc (biprod.lift (𝟙 Q) α) biprod.inr
      inv := biprod.desc (biprod.lift (𝟙 Q) (-α)) biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, biprod.lift_desc]
          apply biprod.hom_ext <;> simp
        · rw [biprod.inr_desc_assoc, biprod.inr_desc, Category.comp_id]
      inv_hom_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, biprod.lift_desc]
          apply biprod.hom_ext <;> simp
        · rw [biprod.inr_desc_assoc, biprod.inr_desc, Category.comp_id] }
  have e : S₁.biprod S₂ ≅
      ShortComplex.mk (biprod.lift h g)
        (biprod.desc (biprod.lift h' (-α)) (biprod.inr : P ⟶ G' ⊞ P))
        (by rw [biprod.lift_desc]; apply biprod.hom_ext <;> simp [hhh', hα]) :=
    ShortComplex.isoMk eG u (Iso.refl (G' ⊞ P))
      (by
        change eG.hom ≫ biprod.lift h g = biprod.map h (0 : (0 : FGModuleCat.{u} S) ⟶ P) ≫ u.hom
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc]
          dsimp only [eG, u]
          rw [biprod.inl_desc, biprod.inl_fst_assoc]
          apply biprod.hom_ext <;> simp [hα]
        · exact (isZero_zero _).eq_of_src _ _)
      (by
        change u.hom ≫ biprod.desc (biprod.lift h' (-α)) biprod.inr =
          biprod.map h' (𝟙 P) ≫ 𝟙 (G' ⊞ P)
        apply biprod.hom_ext'
        · dsimp only [u]
          rw [biprod.inl_desc_assoc, biprod.lift_desc, Category.comp_id, biprod.inl_map]
          apply biprod.hom_ext <;> simp
        · dsimp only [u]
          rw [biprod.inr_desc_assoc, biprod.inr_desc, Category.comp_id, biprod.inr_map]
          apply biprod.hom_ext <;> simp)
  exact ShortComplex.shortExact_of_iso e hBiprod

/-- Helper: projection of a biproduct in `Mon(ω, G)` to its left component is a biproduct in
`FGModuleCat.{u} S`. -/
private noncomputable def biprodLeftIso (A B : MonGorensteinProjectiveCat S ω) :
    (A ⊞ B).obj.left ≅ A.obj.left ⊞ B.obj.left where
  hom := biprod.lift (biprod.fst : A ⊞ B ⟶ A).hom.left (biprod.snd : A ⊞ B ⟶ B).hom.left
  inv := biprod.desc (biprod.inl : A ⟶ A ⊞ B).hom.left (biprod.inr : B ⟶ A ⊞ B).hom.left
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact congrArg (fun k : A ⊞ B ⟶ A ⊞ B ↦ k.hom.left) (biprod.total (X := A) (Y := B))
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inl_fst]
        exact congrArg (fun k : A ⟶ A ↦ k.hom.left) (biprod.inl_fst (X := A) (Y := B))
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inl_snd]
        exact congrArg (fun k : A ⟶ B ↦ k.hom.left) (biprod.inl_snd (X := A) (Y := B))
    · apply biprod.hom_ext
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inr_fst]
        exact congrArg (fun k : B ⟶ A ↦ k.hom.left) (biprod.inr_fst (X := A) (Y := B))
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inr_snd]
        exact congrArg (fun k : B ⟶ B ↦ k.hom.left) (biprod.inr_snd (X := A) (Y := B))

/-- Helper: projection of a biproduct in `Mon(ω, G)` to its right component is a biproduct in
`FGModuleCat.{u} S`. -/
private noncomputable def biprodRightIso (A B : MonGorensteinProjectiveCat S ω) :
    (A ⊞ B).obj.right ≅ A.obj.right ⊞ B.obj.right where
  hom := biprod.lift (biprod.fst : A ⊞ B ⟶ A).hom.right (biprod.snd : A ⊞ B ⟶ B).hom.right
  inv := biprod.desc (biprod.inl : A ⟶ A ⊞ B).hom.right (biprod.inr : B ⟶ A ⊞ B).hom.right
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact congrArg (fun k : A ⊞ B ⟶ A ⊞ B ↦ k.hom.right) (biprod.total (X := A) (Y := B))
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inl_fst]
        exact congrArg (fun k : A ⟶ A ↦ k.hom.right) (biprod.inl_fst (X := A) (Y := B))
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inl_snd]
        exact congrArg (fun k : A ⟶ B ↦ k.hom.right) (biprod.inl_snd (X := A) (Y := B))
    · apply biprod.hom_ext
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inr_fst]
        exact congrArg (fun k : B ⟶ A ↦ k.hom.right) (biprod.inr_fst (X := A) (Y := B))
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inr_snd]
        exact congrArg (fun k : B ⟶ B ↦ k.hom.right) (biprod.inr_snd (X := A) (Y := B))

/-- Helper: a short complex `X --(i₁, i₂)--> A ⊞ B --(p₁, p₂)--> K` in `Mon(ω, G)` is a conflation
whenever its left and right component biproduct short complexes in `FGModuleCat.{u} S` are short
exact. -/
private theorem conflation_of_biprod_lift_desc {X A B K : MonGorensteinProjectiveCat S ω}
    (i₁ : X ⟶ A) (i₂ : X ⟶ B) (p₁ : A ⟶ K) (p₂ : B ⟶ K)
    (hip : biprod.lift i₁ i₂ ≫ biprod.desc p₁ p₂ = 0)
    (hL : (ShortComplex.mk (biprod.lift i₁.hom.left i₂.hom.left)
      (biprod.desc p₁.hom.left p₂.hom.left) (by
        rw [biprod.lift_desc]
        exact congrArg (fun k : X ⟶ K ↦ k.hom.left) (by simpa using hip))).ShortExact)
    (hR : (ShortComplex.mk (biprod.lift i₁.hom.right i₂.hom.right)
      (biprod.desc p₁.hom.right p₂.hom.right) (by
        rw [biprod.lift_desc]
        exact congrArg (fun k : X ⟶ K ↦ k.hom.right) (by simpa using hip))).ShortExact) :
    (exactStructure S ω).Conflation
      (ShortComplex.mk (biprod.lift i₁ i₂) (biprod.desc p₁ p₂) hip) := by
  rw [exactStructure_conflation_iff_left_right]
  let FL := (isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc
  let FR := (isMonGorensteinProjective S ω).ι ⋙ Arrow.rightFunc
  constructor
  · have hzeroL :
        biprod.lift i₁.hom.left i₂.hom.left ≫ biprod.desc p₁.hom.left p₂.hom.left = 0 := by
      rw [biprod.lift_desc]
      exact congrArg (fun k : X ⟶ K ↦ k.hom.left) (by simpa using hip)
    have eL : (ShortComplex.mk (biprod.lift i₁ i₂) (biprod.desc p₁ p₂) hip).map FL ≅
        ShortComplex.mk (biprod.lift i₁.hom.left i₂.hom.left)
          (biprod.desc p₁.hom.left p₂.hom.left) hzeroL :=
      ShortComplex.isoMk (Iso.refl X.obj.left) (biprodLeftIso A B) (Iso.refl K.obj.left)
        (by
          apply biprod.hom_ext
          · simp only [ShortComplex.map_f, Iso.refl_hom, Category.assoc,
              biprod.lift_fst, biprodLeftIso]
            exact (congrArg (fun k : X ⟶ A ↦ k.hom.left) (biprod.lift_fst i₁ i₂)).symm
          · simp only [ShortComplex.map_f, Iso.refl_hom, Category.assoc,
              biprod.lift_snd, biprodLeftIso]
            exact (congrArg (fun k : X ⟶ B ↦ k.hom.left) (biprod.lift_snd i₁ i₂)).symm)
        (by
          rw [← cancel_epi (biprodLeftIso A B).inv]
          simp only [Iso.inv_hom_id_assoc, ShortComplex.map_g, Iso.refl_hom]
          apply biprod.hom_ext'
          · simp only [biprod.inl_desc, biprodLeftIso, biprod.inl_desc_assoc]
            exact (congrArg (fun k : A ⟶ K ↦ k.hom.left) (biprod.inl_desc p₁ p₂)).symm
          · simp only [biprod.inr_desc, biprodLeftIso, biprod.inr_desc_assoc]
            exact (congrArg (fun k : B ⟶ K ↦ k.hom.left) (biprod.inr_desc p₁ p₂)).symm)
    exact ShortComplex.shortExact_of_iso eL.symm hL
  · have hzeroR :
        biprod.lift i₁.hom.right i₂.hom.right ≫ biprod.desc p₁.hom.right p₂.hom.right = 0 := by
      rw [biprod.lift_desc]
      exact congrArg (fun k : X ⟶ K ↦ k.hom.right) (by simpa using hip)
    have eR : (ShortComplex.mk (biprod.lift i₁ i₂) (biprod.desc p₁ p₂) hip).map FR ≅
        ShortComplex.mk (biprod.lift i₁.hom.right i₂.hom.right)
          (biprod.desc p₁.hom.right p₂.hom.right) hzeroR :=
      ShortComplex.isoMk (Iso.refl X.obj.right) (biprodRightIso A B) (Iso.refl K.obj.right)
        (by
          apply biprod.hom_ext
          · simp only [ShortComplex.map_f, Iso.refl_hom, Category.assoc,
              biprod.lift_fst, biprodRightIso]
            exact (congrArg (fun k : X ⟶ A ↦ k.hom.right) (biprod.lift_fst i₁ i₂)).symm
          · simp only [ShortComplex.map_f, Iso.refl_hom, Category.assoc,
              biprod.lift_snd, biprodRightIso]
            exact (congrArg (fun k : X ⟶ B ↦ k.hom.right) (biprod.lift_snd i₁ i₂)).symm)
        (by
          rw [← cancel_epi (biprodRightIso A B).inv]
          simp only [Iso.inv_hom_id_assoc, ShortComplex.map_g, Iso.refl_hom]
          apply biprod.hom_ext'
          · simp only [biprod.inl_desc, biprodRightIso, biprod.inl_desc_assoc]
            exact (congrArg (fun k : A ⟶ K ↦ k.hom.right) (biprod.inl_desc p₁ p₂)).symm
          · simp only [biprod.inr_desc, biprodRightIso, biprod.inr_desc_assoc]
            exact (congrArg (fun k : B ⟶ K ↦ k.hom.right) (biprod.inr_desc p₁ p₂)).symm)
    exact ShortComplex.shortExact_of_iso eR.symm hR

/-- Helper: every object `X` in `Mon(ω, G)` admits an inflation into
`smulObj hω Q ⊞ idObj ω X.obj.right` for a finitely generated projective module `Q`. -/
private theorem exists_inflation_into_smulObj_biprod_idObj (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    ∃ (Q : FGModuleCat.{u} S) (_ : Module.Projective S Q)
      (i : X ⟶ smulObj hω Q ⊞ idObj ω X.obj.right),
      (exactStructure S ω).IsInflation i := by
  let G : FGModuleCat.{u} S := X.obj.left
  let P : FGModuleCat.{u} S := X.obj.right
  let g : G ⟶ P := X.obj.hom
  let gSigma : P ⟶ G := sigmaHom X
  -- Step 1: Take a projective copresentation `0 ⟶ G --h--> Q --h'--> G' ⟶ 0` in `FGModuleCat S`.
  obtain ⟨S₀, hS₀, ⟨e₀⟩, hfinQ, hprojQ, hG'⟩ := X.property.2.1.exists_projectiveCopresentation
  have hfinG' : Module.Finite S S₀.X₃ := hG'.finite
  let Q : FGModuleCat.{u} S := ⟨S₀.X₂, hfinQ⟩
  let G' : FGModuleCat.{u} S := ⟨S₀.X₃, hfinG'⟩
  have : Projective S₀.X₂ := hprojQ
  have hPQ : Module.Projective S Q := ModuleCat.projective_of_module_projective S₀.X₂
  let h : G ⟶ Q := ObjectProperty.homMk (e₀.inv ≫ S₀.f)
  let h' : Q ⟶ G' := ObjectProperty.homMk S₀.g
  have hhh' : h ≫ h' = 0 := ObjectProperty.hom_ext _ (by simp [h, h'])
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hModSE : ((ShortComplex.mk h h' hhh').map F).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk e₀ (Iso.refl _) (Iso.refl _)
        (by change e₀.hom ≫ e₀.inv ≫ S₀.f = S₀.f ≫ 𝟙 _; simp)
        (by change S₀.g ≫ 𝟙 _ = 𝟙 _ ≫ S₀.g; simp)) hS₀
  have hFGSE : (ShortComplex.mk h h' hhh').ShortExact :=
    fgModule_shortExact_of_map_forget₂ hModSE
  have : Epi h' := hFGSE.epi_g
  -- Step 2: Extend `g : G ⟶ P` along `h : G ⟶ Q` to `α : Q ⟶ P`, and factor `ω - α ≫ gSigma ≫ h`.
  have : Module.Projective S P.obj := inferInstanceAs (Module.Projective S P)
  have hG'X₃ : IsGorensteinProjective S ((ShortComplex.mk h h' hhh').map F).X₃ := hG'
  obtain ⟨α', hα'⟩ := hG'X₃.exists_extend hModSE P.obj g.hom
  let α : Q ⟶ P := ObjectProperty.homMk α'
  have hα : h ≫ α = g := ObjectProperty.hom_ext _ hα'
  have hfac0 : h ≫ (ω • 𝟙 Q - α ≫ gSigma ≫ h) = 0 := by
    rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, ← Category.assoc,
      ← Category.assoc, hα]
    have hgSigma : g ≫ gSigma = ω • 𝟙 G := hom_comp_sigmaHom X
    rw [hgSigma, Linear.smul_comp, Category.id_comp, sub_self]
  let β : G' ⟶ Q := hFGSE.exact.desc (ω • 𝟙 Q - α ≫ gSigma ≫ h) hfac0
  have hβ : h' ≫ β = ω • 𝟙 Q - α ≫ gSigma ≫ h := hFGSE.exact.g_desc _ hfac0
  -- Step 3: Build the cokernel object `K = (G' ⊞ P --l--> Q)` in `Mon(ω, G)`.
  let l : G' ⊞ P ⟶ Q := biprod.desc β (-(gSigma ≫ h))
  let l₀ : Q ⟶ G' ⊞ P := biprod.lift h' (-α)
  have hl₀l : l₀ ≫ l = ω • 𝟙 Q := by
    dsimp [l₀, l]
    rw [biprod.lift_desc, hβ, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, sub_add_cancel]
  have hβh' : β ≫ h' = ω • 𝟙 G' := by
    rw [← cancel_epi h', ← Category.assoc, hβ, Preadditive.sub_comp, Linear.smul_comp,
      Category.id_comp, Category.assoc, Category.assoc, hhh', comp_zero, comp_zero, sub_zero,
      Linear.comp_smul, Category.comp_id]
  have hβα : β ≫ (-α) = 0 := by
    rw [← cancel_epi h', ← Category.assoc, hβ, Preadditive.sub_comp, Linear.smul_comp,
      Category.id_comp, Category.assoc, Category.assoc, Preadditive.comp_neg, hα,
      Preadditive.comp_neg]
    have hgSigma : gSigma ≫ g = ω • 𝟙 P := sigmaHom_comp_hom X
    rw [hgSigma]
    simp
  have hll₀ : l ≫ l₀ = ω • 𝟙 (G' ⊞ P) := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [l, l₀, hβh', hβα]
    · apply biprod.hom_ext
      · simp [l, l₀, Category.assoc, hhh']
      · have hgSigma : gSigma ≫ g = ω • 𝟙 P := sigmaHom_comp_hom X
        simp [l, l₀, Category.assoc, hα, hgSigma]
  have hG'P : IsGorensteinProjective S (G' ⊞ P).obj := by
    have hSp :
        ((ShortComplex.mk (biprod.inl : G' ⟶ G' ⊞ P) biprod.snd (by simp)).map F).ShortExact :=
      (ShortComplex.Splitting.ofHasBinaryBiproduct G' P).shortExact.map_of_exact F
    exact TauCeti.isGorensteinProjective_X₂_of_shortExact hSp hG'
      (isGorensteinProjective_of_fgProjective P)
  have hMonoL : Mono l := by
    have hreg : IsSMulRegular (G' ⊞ P).obj ω :=
      isSMulRegular_of_isGorensteinProjective hG'P hω
    have hMonoω : Mono (ω • 𝟙 (G' ⊞ P)) := by
      refine F.mono_of_mono_map ?_
      rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      exact hreg hxy
    have : Mono (l ≫ l₀) := by rwa [hll₀]
    exact mono_of_mono l l₀
  have hCokL : ∀ q : Q, ω • q ∈ LinearMap.range l.hom.hom := fun q ↦
    ⟨l₀.hom.hom q, congrArg (fun k : Q ⟶ Q ↦ k.hom.hom q) hl₀l⟩
  let K : MonGorensteinProjectiveCat S ω := mkMonGorensteinProjective l hG'P hPQ hCokL
  -- Step 4: Construct `0 ⟶ X --i--> smulObj hω Q ⊞ idObj ω P --p--> K ⟶ 0`.
  let i₁ : X ⟶ smulObj hω Q :=
    ObjectProperty.homMk (Arrow.homMk h (gSigma ≫ h) (by
      change h ≫ (ω • 𝟙 Q) = g ≫ gSigma ≫ h
      rw [← Category.assoc, hom_comp_sigmaHom X, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp]))
  let i₂ : X ⟶ idObj ω P :=
    ObjectProperty.homMk (Arrow.homMk g (𝟙 P) (by change g ≫ 𝟙 P = g ≫ 𝟙 P; rfl))
  let p₁ : smulObj hω Q ⟶ K :=
    ObjectProperty.homMk (Arrow.homMk l₀ (𝟙 Q) (by
      change l₀ ≫ l = (ω • 𝟙 Q) ≫ 𝟙 Q
      rw [hl₀l, Category.comp_id]))
  let p₂ : idObj ω P ⟶ K :=
    ObjectProperty.homMk (Arrow.homMk (biprod.inr : P ⟶ G' ⊞ P) (-(gSigma ≫ h)) (by
      change biprod.inr ≫ l = 𝟙 P ≫ (-(gSigma ≫ h))
      simp [l]))
  have hip : biprod.lift i₁ i₂ ≫ biprod.desc p₁ p₂ = 0 := by
    rw [biprod.lift_desc]
    have hipL : h ≫ l₀ + g ≫ biprod.inr = (0 : G ⟶ G' ⊞ P) := by
      apply biprod.hom_ext
      · rw [Preadditive.add_comp, Category.assoc, Category.assoc]; simp [l₀, hhh']
      · rw [Preadditive.add_comp, Category.assoc, Category.assoc]; simp [l₀, hα]
    have hipR : (gSigma ≫ h) ≫ 𝟙 Q + 𝟙 P ≫ (-(gSigma ≫ h)) = (0 : P ⟶ Q) := by simp
    exact ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ hipL hipR)
  have hSR : (ShortComplex.mk (biprod.lift (gSigma ≫ h) (𝟙 P))
      (biprod.desc (𝟙 Q) (-(gSigma ≫ h))) (by simp)).ShortExact :=
    ({ r := biprod.snd
       s := biprod.inl
       f_r := by simp
       s_g := by simp
       id := by
         apply biprod.hom_ext' <;> (apply biprod.hom_ext <;> simp) } :
      (ShortComplex.mk (biprod.lift (gSigma ≫ h) (𝟙 P))
        (biprod.desc (𝟙 Q) (-(gSigma ≫ h))) (by simp)).Splitting).shortExact
  have hConf : (exactStructure S ω).Conflation
      (ShortComplex.mk (biprod.lift i₁ i₂) (biprod.desc p₁ p₂) hip) :=
    conflation_of_biprod_lift_desc i₁ i₂ p₁ p₂ hip (shortExact_twisted_biprod hFGSE hα) hSR
  exact ⟨Q, hPQ, biprod.lift i₁ i₂,
    (ConflationClass.isInflation_iff _ _).mpr ⟨K, biprod.desc p₁ p₂, hip, hConf⟩⟩

/-- The exact category `Mon(ω, G)` has enough injectives. -/
theorem enoughInjectives (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).EnoughInjectives where
  presentation X := by
    obtain ⟨Q, hPQ, i, hi⟩ := exists_inflation_into_smulObj_biprod_idObj hω X
    obtain ⟨K, p, hip, hConf⟩ := (ConflationClass.isInflation_iff _ _).mp hi
    exact ⟨{
      I := smulObj hω Q ⊞ idObj ω X.obj.right
      K := K
      i := i
      p := p
      zero := hip
      conflation := hConf
      isInjective := ExactStructure.isInjective_biprod (isInjective_smulObj hω Q)
        (isInjective_idObj X.obj.right) }⟩

end EnoughProjectivesInjectives

/-! ### 5. Characterization of Projective-Injective Objects and Frobenius Structure -/

section FrobeniusMonGorenstein

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- An object of `Mon(ω, G)` is relatively projective iff it is a retract (direct summand) of
`idObj ω Q ⊞ smulObj hω P` for some finitely generated projective `S`-modules `Q, P`. -/
theorem isProjective_iff_exists_retract_idObj_biprod_smulObj (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    (exactStructure S ω).isProjective X ↔
      ∃ (Q P : FGModuleCat.{u} S) (_ : Module.Projective S Q) (_ : Module.Projective S P),
        Nonempty (Retract X (idObj ω Q ⊞ smulObj hω P)) := by
  constructor
  · intro hX
    obtain ⟨Q, hPQ, p, hp⟩ := exists_deflation_from_idObj_biprod_smulObj hω X
    obtain ⟨K, i, hip, hConf⟩ := (ConflationClass.isDeflation_iff _ _).mp hp
    let sp := (exactStructure S ω).splittingOfProjective hConf hX
    exact ⟨Q, X.obj.right, hPQ, inferInstance, ⟨Retract.mk sp.s p sp.s_g⟩⟩
  · rintro ⟨Q, P, _, _, ⟨r⟩⟩
    exact (exactStructure S ω).isProjective.prop_of_retract r
      (ExactStructure.isProjective_biprod (isProjective_idObj Q) (isProjective_smulObj hω P))

/-- An object of `Mon(ω, G)` is relatively injective iff it is a retract (direct summand) of
`idObj ω Q ⊞ smulObj hω P` for some finitely generated projective `S`-modules `Q, P`. -/
theorem isInjective_iff_exists_retract_idObj_biprod_smulObj (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    (exactStructure S ω).isInjective X ↔
      ∃ (Q P : FGModuleCat.{u} S) (_ : Module.Projective S Q) (_ : Module.Projective S P),
        Nonempty (Retract X (idObj ω Q ⊞ smulObj hω P)) := by
  constructor
  · intro hX
    obtain ⟨P, hPP, i, hi⟩ := exists_inflation_into_smulObj_biprod_idObj hω X
    obtain ⟨K, p, hip, hConf⟩ := (ConflationClass.isInflation_iff _ _).mp hi
    let sp := (exactStructure S ω).splittingOfInjective hConf hX
    let e := biprod.braiding (smulObj hω P) (idObj ω X.obj.right)
    exact ⟨X.obj.right, P, inferInstance, hPP,
      ⟨Retract.mk (i ≫ e.hom) (e.inv ≫ sp.r) (by simp [sp.f_r])⟩⟩
  · rintro ⟨Q, P, _, _, ⟨r⟩⟩
    exact (exactStructure S ω).isInjective.prop_of_retract r
      (ExactStructure.isInjective_biprod (isInjective_idObj Q) (isInjective_smulObj hω P))

/-- In `Mon(ω, G)`, an object is relatively projective iff it is relatively injective. -/
theorem isProjective_iff_isInjective (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    (exactStructure S ω).isProjective X ↔ (exactStructure S ω).isInjective X := by
  rw [isProjective_iff_exists_retract_idObj_biprod_smulObj hω X,
    isInjective_iff_exists_retract_idObj_biprod_smulObj hω X]

/-- The exact category `Mon(ω, G)` is a Frobenius category. -/
theorem exactStructure_isFrobenius (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).IsFrobenius where
  enoughProjectives := enoughProjectives hω
  enoughInjectives := enoughInjectives hω
  projective_iff_injective := isProjective_iff_isInjective hω

end FrobeniusMonGorenstein

/-! ### 6. Frobenius Subcategory Structure of `Mon(ω, P)` and Stable Inclusion -/

section FrobeniusMonProjective

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- Every projective-injective object of `Mon(ω, G)` has a projective source module, i.e., lies in
`Mon(ω, P)`. -/
theorem moduleProjective_left_of_isProjective (hω : ω ∈ nonZeroDivisors S)
    {X : MonGorensteinProjectiveCat S ω} (hX : (exactStructure S ω).isProjective X) :
    Module.Projective S X.obj.left := by
  obtain ⟨Q, P, hPQ, hPP, ⟨r⟩⟩ :=
    (isProjective_iff_exists_retract_idObj_biprod_smulObj hω X).mp hX
  let eL : (idObj ω Q ⊞ smulObj hω P).obj.left ≅ Q ⊞ P :=
    biprodLeftIso (idObj ω Q) (smulObj hω P)
  have hQP : Module.Projective S ((Q ⊞ P : FGModuleCat.{u} S) : Type u) :=
    FGModuleCat.projective_biprod S Q P
  have hcomp : (r.i.hom.left ≫ eL.hom) ≫ (eL.inv ≫ r.r.hom.left) = 𝟙 X.obj.left := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun k : X ⟶ X ↦ k.hom.left) r.retract
  exact Module.Projective.of_split (r.i.hom.left ≫ eL.hom).hom.hom
    (eL.inv ≫ r.r.hom.left).hom.hom
    (by
      apply LinearMap.ext
      intro x
      exact congrArg (fun k : X.obj.left ⟶ X.obj.left ↦ k.hom.hom x) hcomp)

/-- `Mon(ω, P)` is a Frobenius subcategory of `Mon(ω, G)`: it is extension-closed, contains all
projective-injective objects, and is closed under kernels and cokernels of conflations with
projective-injective middle term. -/
theorem isFrobeniusSubcategory_isMonProjectiveInG (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).IsFrobeniusSubcategory (isMonProjectiveInG S ω) where
  extensionClosed := isExtensionClosed_isMonProjectiveInG
  contains_projectiveInjective X hX :=
    moduleProjective_left_of_isProjective hω
      ((ExactStructure.projectiveInjective_iff _ _).mp hX).1
  kernel_mem {T} hT h₂ h₃ := by
    let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
    have hL : ((T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc)).map F).ShortExact :=
      ((exactStructure_conflation_iff_left_right T).mp hT).1.map_of_exact F
    exact moduleProjective_X₁_of_shortExact hL
      (moduleProjective_left_of_isProjective hω
        ((ExactStructure.projectiveInjective_iff _ _).mp h₂).1) h₃
  cokernel_mem {T} hT h₂ h₁ := by
    let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
    let TL := (T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc)).map F
    have hL : TL.ShortExact :=
      ((exactStructure_conflation_iff_left_right T).mp hT).1.map_of_exact F
    have : Module.Projective S TL.X₁ := h₁
    have hP₂ : Module.Projective S TL.X₂ :=
      moduleProjective_left_of_isProjective hω
        ((ExactStructure.projectiveInjective_iff _ _).mp h₂).1
    have hG₃ : IsGorensteinProjective S TL.X₃ := T.X₃.property.2.1
    obtain ⟨sp⟩ := IsGorensteinProjective.nonempty_splitting_of_projective hG₃ hL
    exact Module.Projective.of_split sp.s.hom TL.g.hom (congrArg ModuleCat.Hom.hom sp.s_g)

/-- `(isMonProjectiveInG S ω).FullSubcategory` inherits a Frobenius exact structure from
`Mon(ω, G)`. -/
theorem projectiveSubExactStructure_isFrobenius (hω : ω ∈ nonZeroDivisors S) :
    (projectiveSubExactStructure S ω).IsFrobenius :=
  (isFrobeniusSubcategory_isMonProjectiveInG hω).isFrobenius (exactStructure_isFrobenius hω)

/-- The exact category `Mon(ω, P)` is a Frobenius category. -/
theorem projectiveExactStructure_isFrobenius (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).IsFrobenius :=
  (projectiveSubExactStructure_isFrobenius hω).of_equivalence
    (monProjectiveSubEquiv (S := S) (ω := ω))
    (ExactStructure.isConflationExact_functor_transport _ _)
    (ExactStructure.isConflationExact_inverse_transport _ _)

/-- `Mon(ω, P)` and `Mon(ω, G)` have the same relative projective objects. -/
theorem projectiveExactStructure_isProjective_iff (hω : ω ∈ nonZeroDivisors S)
    (X : MonProjectiveCat S ω) :
    (projectiveExactStructure S ω).isProjective X ↔
      (exactStructure S ω).isProjective
        ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) := by
  let e := monProjectiveSubEquiv (S := S) (ω := ω)
  have h1 : (projectiveExactStructure S ω).isProjective (e.functor.obj (e.inverse.obj X)) ↔
      (projectiveSubExactStructure S ω).isProjective (e.inverse.obj X) :=
    (projectiveSubExactStructure S ω).isProjective_map_equivalence_iff
      (projectiveExactStructure S ω) e
      (ExactStructure.isConflationExact_functor_transport _ _)
      (ExactStructure.isConflationExact_inverse_transport _ _) (e.inverse.obj X)
  have h2 : (projectiveSubExactStructure S ω).isProjective (e.inverse.obj X) ↔
      (exactStructure S ω).isProjective (e.inverse.obj X).obj :=
    (isFrobeniusSubcategory_isMonProjectiveInG hω).isProjective_iff
      (exactStructure_isFrobenius hω) (e.inverse.obj X)
  exact h1.trans h2

/-- The full inclusion functor `i : Mon(ω, P) ↪ Mon(ω, G)` is stable conflation-exact: it
preserves conflations and projective-injective objects. -/
theorem stableConflationExact_monProjectiveToMonGorensteinProjective
    (hω : ω ∈ nonZeroDivisors S) :
    StableConflationExact (projectiveExactStructure S ω) (exactStructure S ω)
      (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)) where
  isConflationExact := isConflationExact_monProjectiveToMonGorensteinProjective
  map_projectiveInjective {X} hX := by
    rw [ExactStructure.projectiveInjective_iff] at hX ⊢
    have hP : (exactStructure S ω).isProjective
        ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) :=
      (projectiveExactStructure_isProjective_iff hω X).mp hX.1
    exact ⟨hP, (isProjective_iff_isInjective hω _).mp hP⟩

/-- The projective stable ideal of `Mon(ω, P)` is the inverse image along
`monProjectiveToMonGorensteinProjective` of the projective stable ideal of `Mon(ω, G)`. -/
theorem projectiveExactStructure_projectiveStableIdeal_eq_comap
    (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).projectiveStableIdeal =
      (exactStructure S ω).projectiveStableIdeal.comap
        (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)) := by
  have hle :=
    (stableConflationExact_monProjectiveToMonGorensteinProjective hω).projectiveStableIdeal_le_comap
      (projectiveExactStructure_isFrobenius hω)
  refine le_antisymm hle ?_
  intro X Y f hf
  rw [MorphismIdeal.mem_comap_hom, ExactStructure.mem_projectiveStableIdeal_iff] at hf
  obtain ⟨Q, hQ, a, b, hab⟩ := (ObjectProperty.factorsThrough_iff _ _).mp hf
  have hQproj : Module.Projective S Q.obj.left := moduleProjective_left_of_isProjective hω hQ
  let Q' : MonProjectiveCat S ω :=
    ⟨Q.obj, Q.property.1, hQproj, Q.property.2.2.1, Q.property.2.2.2⟩
  rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
  refine ⟨Q', (projectiveExactStructure_isProjective_iff hω Q').mpr hQ,
    ObjectProperty.homMk a.hom, ObjectProperty.homMk b.hom, ?_⟩
  exact ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) hab)

/-- The induced stable inclusion functor
$\underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \longrightarrow
\underline{\mathrm{Mon}}(\omega, \mathcal{G})$. -/
noncomputable def stableMonProjectiveInclusion (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).ProjectiveStableCategory ⥤
      (exactStructure S ω).ProjectiveStableCategory :=
  (stableConflationExact_monProjectiveToMonGorensteinProjective hω).stableFunctor
    (projectiveExactStructure_isFrobenius hω)

/-- The stable inclusion functor $\underline{i}$ is full. -/
theorem stableMonProjectiveInclusion_full (hω : ω ∈ nonZeroDivisors S) :
    (stableMonProjectiveInclusion hω).Full := by
  have : (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).Full :=
    inferInstanceAs (ObjectProperty.ιOfLE _).Full
  exact StableConflationExact.stableFunctor_full
    (stableConflationExact_monProjectiveToMonGorensteinProjective hω)
    (projectiveExactStructure_isFrobenius hω)

/-- The stable inclusion functor $\underline{i}$ is faithful. -/
theorem stableMonProjectiveInclusion_faithful (hω : ω ∈ nonZeroDivisors S) :
    (stableMonProjectiveInclusion hω).Faithful := by
  dsimp only [stableMonProjectiveInclusion]
  rw [StableConflationExact.stableFunctor_eq_map]
  exact (MorphismIdeal.faithful_map_iff _ _ _ _).mpr
    (le_of_eq (projectiveExactStructure_projectiveStableIdeal_eq_comap hω).symm)

/-- The shift-commutation structure on the stable inclusion functor $\underline{i}$. -/
@[instance_reducible]
noncomputable def stableMonProjectiveInclusionCommShift (hω : ω ∈ nonZeroDivisors S) :
    let : HasShift (projectiveExactStructure S ω).ProjectiveStableCategory ℤ :=
      (projectiveExactStructure_isFrobenius hω).stableHasShift
    let : HasShift (exactStructure S ω).ProjectiveStableCategory ℤ :=
      (exactStructure_isFrobenius hω).stableHasShift
    (stableMonProjectiveInclusion hω).CommShift ℤ :=
  (stableConflationExact_monProjectiveToMonGorensteinProjective hω).stableFunctorCommShift
    (projectiveExactStructure_isFrobenius hω) (exactStructure_isFrobenius hω)

/-- The stable inclusion functor $\underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P})
\longrightarrow \underline{\mathrm{Mon}}(\omega, \mathcal{G})$ is a triangle functor. -/
theorem stableMonProjectiveInclusion_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let : HasShift (projectiveExactStructure S ω).ProjectiveStableCategory ℤ :=
      (projectiveExactStructure_isFrobenius hω).stableHasShift
    let : HasShift (exactStructure S ω).ProjectiveStableCategory ℤ :=
      (exactStructure_isFrobenius hω).stableHasShift
    let : ∀ n : ℤ,
        (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
      (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
    let : ∀ n : ℤ,
        (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
      (exactStructure_isFrobenius hω).stableShiftFunctor_additive
    let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
    let := (exactStructure_isFrobenius hω).stablePretriangulated
    let := stableMonProjectiveInclusionCommShift hω
    (stableMonProjectiveInclusion hω).IsTriangulated :=
  (stableConflationExact_monProjectiveToMonGorensteinProjective hω).stableFunctorIsTriangulated
    (projectiveExactStructure_isFrobenius hω) (exactStructure_isFrobenius hω)

end FrobeniusMonProjective

/-! ### 7. Null-Homotopic Morphisms in `Mon(ω, P)` -/

section NullHomotopy

variable {S : Type u} [CommRing S] {ω : S}

/-- A morphism `ψ = (ψ₁, ψ₀) : (P --f--> Q) ⟶ (P' --f'--> Q')` in `Mon(ω, P)` is null-homotopic
if there exist `s₁ : P ⟶ Q'` and `s₀ : Q ⟶ P'` such that `ψ₁ ≫ f' - f ≫ s₀ ≫ f' = ω • s₁`. -/
def IsNullHomotopicMonProj {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) : Prop :=
  ∃ (s₁ : X.obj.left ⟶ Y.obj.right) (s₀ : X.obj.right ⟶ Y.obj.left),
    ψ.hom.left ≫ Y.obj.hom - X.obj.hom ≫ s₀ ≫ Y.obj.hom = ω • s₁

/-- Definitional characterization of `IsNullHomotopicMonProj`. -/
@[simp, grind =]
theorem isNullHomotopicMonProj_iff {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    IsNullHomotopicMonProj ψ ↔
      ∃ (s₁ : X.obj.left ⟶ Y.obj.right) (s₀ : X.obj.right ⟶ Y.obj.left),
        ψ.hom.left ≫ Y.obj.hom - X.obj.hom ≫ s₀ ≫ Y.obj.hom = ω • s₁ := Iff.rfl

/-- Equivalent formulation of `IsNullHomotopicMonProj` using the right component `ψ₀`:
`f ≫ ψ₀ - f ≫ s₀ ≫ f' = ω • s₁`. -/
theorem isNullHomotopicMonProj_iff_hom_comp_right {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    IsNullHomotopicMonProj ψ ↔
      ∃ (s₁ : X.obj.left ⟶ Y.obj.right) (s₀ : X.obj.right ⟶ Y.obj.left),
        X.obj.hom ≫ ψ.hom.right - X.obj.hom ≫ s₀ ≫ Y.obj.hom = ω • s₁ := by
  simp only [isNullHomotopicMonProj_iff, ψ.hom.w]

/-- Over a commutative Noetherian ring `S` with nonzerodivisor `ω`, a morphism `ψ` in `Mon(ω, P)`
is null-homotopic iff it belongs to the projective stable ideal (i.e., factors through a projective
object of `Mon(ω, P)`). -/
theorem isNullHomotopicMonProj_iff_mem_projectiveStableIdeal [IsNoetherianRing S]
    (hω : ω ∈ nonZeroDivisors S) {X Y : MonProjectiveCat S ω} (ψ : X ⟶ Y) :
    IsNullHomotopicMonProj ψ ↔
      ψ ∈ (projectiveExactStructure S ω).projectiveStableIdeal.hom X Y := by
  rw [projectiveExactStructure_projectiveStableIdeal_eq_comap hω, MorphismIdeal.mem_comap_hom,
    ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
  let i := monProjectiveToMonGorensteinProjective (S := S) (ω := ω)
  constructor
  · rintro ⟨s₁, s₀, hs⟩
    let X' := i.obj X
    let Y' := i.obj Y
    let fSigma : X.obj.right ⟶ X.obj.left := sigmaHom X'
    let f'Sigma : Y.obj.right ⟶ Y.obj.left := sigmaHom Y'
    let a₁ : X' ⟶ idObj ω X.obj.right :=
      ObjectProperty.homMk (Arrow.homMk X.obj.hom (𝟙 X.obj.right) (by
        change X.obj.hom ≫ 𝟙 X.obj.right = X.obj.hom ≫ 𝟙 X.obj.right
        rfl))
    let a₂ : X' ⟶ smulObj hω X.obj.left :=
      ObjectProperty.homMk (Arrow.homMk (𝟙 X.obj.left) fSigma (by
        change 𝟙 X.obj.left ≫ (ω • 𝟙 X.obj.left) = X.obj.hom ≫ fSigma
        rw [Category.id_comp]
        exact (hom_comp_sigmaHom X').symm))
    let b₁ : idObj ω X.obj.right ⟶ Y' :=
      ObjectProperty.homMk (Arrow.homMk s₀ (s₀ ≫ Y.obj.hom) (by
        change s₀ ≫ Y.obj.hom = 𝟙 X.obj.right ≫ s₀ ≫ Y.obj.hom
        rw [Category.id_comp]))
    let b₂ : smulObj hω X.obj.left ⟶ Y' :=
      ObjectProperty.homMk (Arrow.homMk (s₁ ≫ f'Sigma) s₁ (by
        change (s₁ ≫ f'Sigma) ≫ Y.obj.hom = (ω • 𝟙 X.obj.left) ≫ s₁
        rw [Category.assoc]
        have hf' : f'Sigma ≫ Y.obj.hom = ω • 𝟙 Y.obj.right := sigmaHom_comp_hom Y'
        rw [hf', Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]))
    refine ⟨idObj ω X.obj.right ⊞ smulObj hω X.obj.left,
      ExactStructure.isProjective_biprod (isProjective_idObj X.obj.right)
        (isProjective_smulObj hω X.obj.left),
      biprod.lift a₁ a₂, biprod.desc b₁ b₂, ?_⟩
    rw [biprod.lift_desc]
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · symm
      change X.obj.hom ≫ s₀ + 𝟙 X.obj.left ≫ s₁ ≫ f'Sigma = ψ.hom.left
      rw [Category.id_comp, ← cancel_mono Y.obj.hom, Preadditive.add_comp, Category.assoc,
        Category.assoc]
      have hf' : f'Sigma ≫ Y.obj.hom = ω • 𝟙 Y.obj.right := sigmaHom_comp_hom Y'
      rw [hf', Linear.comp_smul, Category.comp_id, ← hs, add_sub_cancel]
    · symm
      change 𝟙 X.obj.right ≫ s₀ ≫ Y.obj.hom + fSigma ≫ s₁ = ψ.hom.right
      rw [Category.id_comp]
      have : Mono (ω • 𝟙 Y.obj.right) := mono_smul_id_of_projective hω Y.obj.right
      rw [← cancel_mono (ω • 𝟙 Y.obj.right), Linear.comp_smul, Category.comp_id,
        Linear.comp_smul, Category.comp_id]
      have hleft : X.obj.hom ≫ (s₀ ≫ Y.obj.hom + fSigma ≫ s₁) = X.obj.hom ≫ ψ.hom.right := by
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
        have hf : X.obj.hom ≫ fSigma = ω • 𝟙 X.obj.left := hom_comp_sigmaHom X'
        rw [hf, Linear.smul_comp, Category.id_comp, Category.assoc, ← hs, add_sub_cancel,
          ψ.hom.w]
      have hmul := congrArg (fSigma ≫ ·) hleft
      rw [← Category.assoc, ← Category.assoc] at hmul
      have hf : fSigma ≫ X.obj.hom = ω • 𝟙 X.obj.right := sigmaHom_comp_hom X'
      simpa [hf, Linear.smul_comp] using hmul
  · rintro ⟨Z, hZ, a, b, hab⟩
    obtain ⟨Q, P, _, _, ⟨r⟩⟩ :=
      (isProjective_iff_exists_retract_idObj_biprod_smulObj hω Z).mp hZ
    let c₁ : i.obj X ⟶ idObj ω Q := a ≫ r.i ≫ biprod.fst
    let d₁ : idObj ω Q ⟶ i.obj Y := biprod.inl ≫ r.r ≫ b
    let c₂ : i.obj X ⟶ smulObj hω P := a ≫ r.i ≫ biprod.snd
    let d₂ : smulObj hω P ⟶ i.obj Y := biprod.inr ≫ r.r ≫ b
    have hsplit : i.map ψ = c₁ ≫ d₁ + c₂ ≫ d₂ := by
      have htot : (biprod.fst : idObj ω Q ⊞ smulObj hω P ⟶ _) ≫ biprod.inl +
          (biprod.snd : idObj ω Q ⊞ smulObj hω P ⟶ _) ≫ biprod.inr = 𝟙 _ := biprod.total
      calc i.map ψ = a ≫ b := hab
        _ = a ≫ (r.i ≫ r.r) ≫ b := by rw [r.retract, Category.id_comp]
        _ = a ≫ r.i ≫ 𝟙 (idObj ω Q ⊞ smulObj hω P) ≫ r.r ≫ b := by simp
        _ = a ≫ r.i ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r.r ≫ b := by
          rw [htot]
        _ = c₁ ≫ d₁ + c₂ ≫ d₂ := by
          simp only [c₁, d₁, c₂, d₂, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    let c₁L : X.obj.left ⟶ Q := c₁.hom.left
    let c₁R : X.obj.right ⟶ Q := c₁.hom.right
    let d₁L : Q ⟶ Y.obj.left := d₁.hom.left
    let c₂L : X.obj.left ⟶ P := c₂.hom.left
    let d₂L : P ⟶ Y.obj.left := d₂.hom.left
    let d₂R : P ⟶ Y.obj.right := d₂.hom.right
    refine ⟨c₂L ≫ d₂R, c₁R ≫ d₁L, ?_⟩
    have hL : ψ.hom.left = c₁L ≫ d₁L + c₂L ≫ d₂L :=
      congrArg (fun k : i.obj X ⟶ i.obj Y ↦ k.hom.left) hsplit
    have hc₁w : c₁L ≫ 𝟙 Q = X.obj.hom ≫ c₁R := c₁.hom.w
    have hd₂w : d₂L ≫ Y.obj.hom = (ω • 𝟙 P) ≫ d₂R := d₂.hom.w
    rw [hL, Preadditive.add_comp, Category.assoc, Category.assoc, hd₂w]
    have hc₁ : c₁L = X.obj.hom ≫ c₁R := by simpa using hc₁w
    rw [hc₁, Category.assoc, Category.assoc, add_sub_cancel_left, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul]

end NullHomotopy

end Papers.arxiv_2405_16514
