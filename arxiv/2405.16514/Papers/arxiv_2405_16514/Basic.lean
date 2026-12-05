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

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.Algebra.Homology.GorensteinProjective.TotallyReflexive
public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.GorensteinProjective.Extension
import TauCeti.CategoryTheory.Exact.Bicartesian

/-!
# Monomorphism Categories `Mon(ω, G)` and `Mon(ω, P)` (`arXiv:2405.16514`)

Formalization of the foundational definitions and Quillen exact category structure from Section 2
of Bahlekeh, Fotouhi, Hamlehdari, and Salarian, *The stable category of monomorphisms between
(Gorenstein) projective modules with applications* (`arXiv:2405.16514`).

Let $S$ be a commutative Noetherian ring and $\omega \in S$ a non-zerodivisor (in the paper,
$(S, \mathfrak{n})$ is a commutative Noetherian local ring with $\omega \in \mathfrak{n}$ a
non-zerodivisor; the constructions in Section 2 hold more generally for any commutative Noetherian
ring $S$ and $\omega \in S$, with $\omega$ a non-zerodivisor needed where regularity is used).
We work inside the abelian arrow category
$\mathsf{Mor}(S) = \mathrm{Arrow}(\mathrm{FGModuleCat}\,S)$ of finitely generated $S$-modules,
and define:
- `Papers.arxiv_2405_16514.isMonGorensteinProjective S ω`: the full subcategory
  $\mathrm{Mon}(\omega, \mathcal{G})$ consisting of monomorphisms $f : G \to P$ in
  $\mathrm{FGModuleCat}\,S$ where $G$ is finitely generated Gorenstein-projective, $P$ is
  projective, and $\omega \cdot \mathrm{Coker}(f) = 0$ (equivalently, $\omega P \subseteq
  \mathrm{Im}(f)$).
- `Papers.arxiv_2405_16514.isMonProjective S ω`: the full subcategory
  $\mathrm{Mon}(\omega, \mathcal{P})$ of $\mathrm{Mon}(\omega, \mathcal{G})$ where both $G$ and
  $P$ are finitely generated projective $S$-modules.

As shown in Example 2.3 (`\label{non}`) of the paper, $\mathrm{Mon}(\omega, \mathcal{G})$ is
**not** an extension-closed subcategory of $\mathsf{Mor}(S)$ (we prove this explicitly for
$S = \mathbb{Z}_{(2)}$ and $\omega = 2$ via $M = \mathbb{Z}_{(2)}/(4)$). Consequently, the
exact category structure on $\mathrm{Mon}(\omega, \mathcal{G})$ cannot be obtained from
`ExactStructure.fullSubcategory`; instead, we verify Quillen's axioms `(E0)`, `(E0^op)`, `(E1)`,
`(E1^op)`, `(E2)`, and `(E2^op)` directly:
- Lemma 2.4 (`\label{admono}`): composition of inflations is an inflation;
- Remark 2.5 (`\label{epi}`): closure under kernels of epimorphisms (yielding `(E1^op)`);
- Proposition 2.6 (`\label{pushout}`): existence and stability of pushouts along inflations;
- Proposition 2.7 (`\label{pullback}`): existence and stability of pullbacks along deflations;
- Proposition 2.8 (`\label{sexact}`):
  `exactStructure S ω : ExactStructure (MonGorensteinProjectiveCat S ω)`;
- Corollary 2.9 (`\label{ccor}`): $\mathrm{Mon}(\omega, \mathcal{P})$ is an extension-closed
  exact subcategory of $\mathrm{Mon}(\omega, \mathcal{G})$.

## Main declarations

- `Papers.arxiv_2405_16514.ArrowAbelian.instAbelian`,
  `Papers.arxiv_2405_16514.ArrowAbelian.shortExact_iff`: the arrow category `Arrow C` of an
  abelian category `C` is abelian, with componentwise short exact sequences.
- `Papers.arxiv_2405_16514.isGorensteinProjective_X₁_of_shortExact`: over a commutative
  Noetherian ring, the kernel of an epimorphism between finitely generated Gorenstein-projective
  modules is Gorenstein-projective.
- `Papers.arxiv_2405_16514.isMonGorensteinProjective`,
  `Papers.arxiv_2405_16514.MonGorensteinProjectiveCat`,
  `Papers.arxiv_2405_16514.isMonProjective`, `Papers.arxiv_2405_16514.MonProjectiveCat`:
  the categories $\mathrm{Mon}(\omega, \mathcal{G})$ and $\mathrm{Mon}(\omega, \mathcal{P})$ and
  the inclusion functor `monProjectiveToMonGorensteinProjective`.
- `Papers.arxiv_2405_16514.not_isExtensionClosed_isMonGorensteinProjective_intLocTwo`: Example 2.3
  (`\label{non}`), proving $\mathrm{Mon}(2, \mathcal{G})$ over $\mathbb{Z}_{(2)}$ is not
  extension-closed in $\mathsf{Mor}(\mathbb{Z}_{(2)})$.
- `Papers.arxiv_2405_16514.isMonGorensteinProjective_cokernel_comp` (Lemma 2.4, `\label{admono}`),
  `Papers.arxiv_2405_16514.isMonGorensteinProjective_X₁_of_shortExact` (Remark 2.5, `\label{epi}`),
  `Papers.arxiv_2405_16514.exists_isPushout_of_isInflation` (Proposition 2.6, `\label{pushout}`),
  `Papers.arxiv_2405_16514.exists_isPullback_of_isDeflation` (Proposition 2.7, `\label{pullback}`).
- `Papers.arxiv_2405_16514.exactStructure` (Proposition 2.8, `\label{sexact}`): the Quillen exact
  structure on $\mathrm{Mon}(\omega, \mathcal{G})$.
- `Papers.arxiv_2405_16514.isExtensionClosed_isMonProjectiveInG`,
  `Papers.arxiv_2405_16514.projectiveExactStructure` (Corollary 2.9, `\label{ccor}`):
  $\mathrm{Mon}(\omega, \mathcal{P})$ as an extension-closed exact subcategory of
  $\mathrm{Mon}(\omega, \mathcal{G})$.

## Source correspondence

`main.tex` (Section 2, lines 266–340):
- Definition 2.1 (lines 269–271): `isMonGorensteinProjective`, `MonGorensteinProjectiveCat`,
  `isMonProjective`, `MonProjectiveCat`, `monProjectiveToMonGorensteinProjective`.
- Definition 2.2 (lines 275–282): `TauCeti.ExactStructure`.
- Example 2.3 (`\label{non}`, lines 289–291):
  `not_isExtensionClosed_isMonGorensteinProjective_intLocTwo`.
- Lemma 2.4 (`\label{admono}`, lines 294–307): `isMonGorensteinProjective_cokernel_comp`,
  `isInflation_comp_monGorensteinProjective`.
- Remark 2.5 (`\label{epi}`, lines 309–311): `isMonGorensteinProjective_X₁_of_shortExact`,
  `isDeflation_comp_monGorensteinProjective`.
- Proposition 2.6 (`\label{pushout}`, lines 313–325): `exists_isPushout_of_isInflation`.
- Proposition 2.7 (`\label{pullback}`, lines 328–329): `exists_isPullback_of_isDeflation`.
- Proposition 2.8 (`\label{sexact}`, lines 331–334): `exactStructure`,
  `exactStructure_conflation_iff`.
- Corollary 2.9 (`\label{ccor}`, lines 337–340): `isMonProjectiveInG`,
  `isExtensionClosed_isMonProjectiveInG`, `projectiveExactStructure`,
  `projectiveExactStructure_conflation_iff`.

Note that Remark 2.5 (`\label{epi}`) states that the kernel of an epimorphism in
$\mathrm{Mon}(\omega, \mathcal{G})$ lies in $\mathrm{Mon}(\omega, \mathcal{G})$, where
"epimorphism" means an epimorphism in the ambient abelian category $\mathsf{Mor}(S)$ (i.e.,
componentwise surjective, the deflations of the exact structure). We state Remark 2.5 and
Proposition 2.7 explicitly for ambient epimorphisms in $\mathsf{Mor}(S)$, matching the paper's
diagram and proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti

/-! ### 1. Abelian Structure of the Morphism Category `Arrow C` -/

namespace Papers.arxiv_2405_16514

namespace ArrowAbelian

open CategoryTheory.Arrow

universe v u

section AbelianArrow

variable {C : Type u} [Category.{v} C]

/-- `Arrow.leftFunc` preserves all limits of shape `J` whenever `C` has them. -/
noncomputable scoped instance preservesLimitsOfShape_leftFunc (J : Type*) [Category* J]
    [HasLimitsOfShape J C] : PreservesLimitsOfShape J (leftFunc : Arrow C ⥤ C) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

/-- `Arrow.rightFunc` preserves all limits of shape `J` whenever `C` has them. -/
noncomputable scoped instance preservesLimitsOfShape_rightFunc (J : Type*) [Category* J]
    [HasLimitsOfShape J C] : PreservesLimitsOfShape J (rightFunc : Arrow C ⥤ C) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

/-- `Arrow.leftFunc` preserves all finite limits when `C` has finite limits. -/
noncomputable scoped instance preservesFiniteLimits_leftFunc [HasFiniteLimits C] :
    PreservesFiniteLimits (leftFunc : Arrow C ⥤ C) where
  preservesFiniteLimits _ _ _ := inferInstance

/-- `Arrow.rightFunc` preserves all finite limits when `C` has finite limits. -/
noncomputable scoped instance preservesFiniteLimits_rightFunc [HasFiniteLimits C] :
    PreservesFiniteLimits (rightFunc : Arrow C ⥤ C) where
  preservesFiniteLimits _ _ _ := inferInstance

/-- `Arrow.leftFunc` preserves all finite colimits when `C` has finite colimits. -/
noncomputable scoped instance preservesFiniteColimits_leftFunc [HasFiniteColimits C] :
    PreservesFiniteColimits (leftFunc : Arrow C ⥤ C) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- `Arrow.rightFunc` preserves all finite colimits when `C` has finite colimits. -/
noncomputable scoped instance preservesFiniteColimits_rightFunc [HasFiniteColimits C] :
    PreservesFiniteColimits (rightFunc : Arrow C ⥤ C) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- In `Arrow C`, a morphism `f` is a monomorphism if both `f.left` and `f.right` are
monomorphisms in `C`. -/
theorem mono_of_mono_left_right {X Y : Arrow C} (f : X ⟶ Y) [Mono f.left] [Mono f.right] :
    Mono f where
  right_cancellation g h hgh := by
    apply Arrow.hom_ext
    · exact (cancel_mono f.left).mp (congrArg Arrow.Hom.left hgh)
    · exact (cancel_mono f.right).mp (congrArg Arrow.Hom.right hgh)

/-- In `Arrow C`, a morphism `f` is an epimorphism if both `f.left` and `f.right` are
epimorphisms in `C`. -/
theorem epi_of_epi_left_right {X Y : Arrow C} (f : X ⟶ Y) [Epi f.left] [Epi f.right] :
    Epi f where
  left_cancellation g h hgh := by
    apply Arrow.hom_ext
    · exact (cancel_epi f.left).mp (congrArg Arrow.Hom.left hgh)
    · exact (cancel_epi f.right).mp (congrArg Arrow.Hom.right hgh)

variable [Abelian C]

/-- The arrow category `Arrow C` of an abelian category `C` has finite biproducts. -/
noncomputable scoped instance hasFiniteBiproducts : HasFiniteBiproducts (Arrow C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The arrow category `Arrow C` of an abelian category `C` has binary biproducts. -/
noncomputable scoped instance hasBinaryBiproducts : HasBinaryBiproducts (Arrow C) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts (Arrow C)

/-- The arrow category `Arrow C` of an abelian category `C` has a zero object. -/
noncomputable scoped instance hasZeroObject : HasZeroObject (Arrow C) :=
  Limits.hasZeroObject_of_hasFiniteBiproducts (Arrow C)

/-- The arrow category `Arrow C` of an abelian category `C` is abelian: finite limits and
colimits are computed componentwise by `Arrow.leftFunc` and `Arrow.rightFunc`, which jointly
reflect isomorphisms. -/
noncomputable scoped instance instAbelian : Abelian (Arrow C) := by
  have hIso : ∀ {X Y : Arrow C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    have hL : IsIso (Abelian.coimageImageComparison f).left :=
      IsIso.of_isIso_fac_right (Abelian.PreservesCoimage.hom_coimageImageComparison leftFunc f).symm
    have hR : IsIso (Abelian.coimageImageComparison f).right :=
      IsIso.of_isIso_fac_right
        (Abelian.PreservesCoimage.hom_coimageImageComparison rightFunc f).symm
    exact Arrow.isIso_of_isIso_left_of_isIso_right (Abelian.coimageImageComparison f)
  exact Abelian.ofCoimageImageComparisonIsIso

/-- `Arrow.leftFunc` preserves homology when `C` is abelian. -/
noncomputable scoped instance preservesHomology_leftFunc :
    (leftFunc : Arrow C ⥤ C).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels leftFunc

/-- `Arrow.rightFunc` preserves homology when `C` is abelian. -/
noncomputable scoped instance preservesHomology_rightFunc :
    (rightFunc : Arrow C ⥤ C).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels rightFunc

/-- A morphism in `Arrow C` is a monomorphism iff both its left and right components are
monomorphisms in `C`. -/
theorem mono_iff {X Y : Arrow C} (f : X ⟶ Y) : Mono f ↔ Mono f.left ∧ Mono f.right :=
  ⟨fun _ ↦ ⟨inferInstanceAs (Mono (leftFunc.map f)), inferInstanceAs (Mono (rightFunc.map f))⟩,
    fun ⟨_, _⟩ ↦ mono_of_mono_left_right f⟩

/-- A morphism in `Arrow C` is an epimorphism iff both its left and right components are
epimorphisms in `C`. -/
theorem epi_iff {X Y : Arrow C} (f : X ⟶ Y) : Epi f ↔ Epi f.left ∧ Epi f.right :=
  ⟨fun _ ↦ ⟨inferInstanceAs (Epi (leftFunc.map f)), inferInstanceAs (Epi (rightFunc.map f))⟩,
    fun ⟨_, _⟩ ↦ epi_of_epi_left_right f⟩

/-- A short complex in `Arrow C` is exact iff its left and right projections in `C` are both
exact. -/
theorem exact_iff (S : ShortComplex (Arrow C)) :
    S.Exact ↔ (S.map leftFunc).Exact ∧ (S.map rightFunc).Exact := by
  refine ⟨fun hS ↦ ⟨hS.map leftFunc, hS.map rightFunc⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology]
  have hzL : IsZero (leftFunc.obj S.homology) :=
    IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp hL)
      (S.mapHomologyIso leftFunc).symm
  have hzR : IsZero (rightFunc.obj S.homology) :=
    IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp hR)
      (S.mapHomologyIso rightFunc).symm
  rw [IsZero.iff_id_eq_zero] at hzL hzR ⊢
  exact Arrow.hom_ext _ _ hzL hzR

/-- A short complex in `Arrow C` is short exact iff its left and right projections in `C` are both
short exact. -/
theorem shortExact_iff (S : ShortComplex (Arrow C)) :
    S.ShortExact ↔ (S.map leftFunc).ShortExact ∧ (S.map rightFunc).ShortExact := by
  refine ⟨fun hS ↦ ⟨hS.map_of_exact leftFunc, hS.map_of_exact rightFunc⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  have hmf : Mono S.f := (mono_iff S.f).mpr ⟨hL.mono_f, hR.mono_f⟩
  have heg : Epi S.g := (epi_iff S.g).mpr ⟨hL.epi_g, hR.epi_g⟩
  exact ShortComplex.ShortExact.mk' ((exact_iff S).mpr ⟨hL.exact, hR.exact⟩) hmf heg

/-- An object `X : Arrow C` is zero iff both `X.left` and `X.right` are zero objects in `C`. -/
theorem isZero_iff (X : Arrow C) : IsZero X ↔ IsZero X.left ∧ IsZero X.right := by
  simp only [IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ ⟨congrArg Arrow.Hom.left h, congrArg Arrow.Hom.right h⟩,
    fun ⟨hL, hR⟩ ↦ Arrow.hom_ext _ _ hL hR⟩

/-- In a short exact sequence in `Arrow C`, if the outer arrows are monomorphisms, so is the
middle arrow. -/
theorem mono_X₂_hom_of_shortExact {S : ShortComplex (Arrow C)} (hS : S.ShortExact)
    (h₁ : Mono S.X₁.hom) (h₃ : Mono S.X₃.hom) : Mono S.X₂.hom := by
  have hL : (S.map leftFunc).ShortExact := (shortExact_iff S).mp hS |>.1
  have hR : (S.map rightFunc).ShortExact := (shortExact_iff S).mp hS |>.2
  let φ : S.map leftFunc ⟶ S.map rightFunc :=
    { τ₁ := S.X₁.hom, τ₂ := S.X₂.hom, τ₃ := S.X₃.hom,
      comm₁₂ := S.f.w.symm, comm₂₃ := S.g.w.symm }
  exact ShortComplex.mono_of_mono_of_mono_of_mono φ hL.exact hR.mono_f h₁ h₃

/-- In a short exact sequence in `Arrow C`, if the middle arrow is a monomorphism, so is the
first arrow. -/
theorem mono_X₁_hom_of_shortExact {S : ShortComplex (Arrow C)} (hS : S.ShortExact)
    (h₂ : Mono S.X₂.hom) : Mono S.X₁.hom := by
  have hL : (S.map leftFunc).ShortExact := (shortExact_iff S).mp hS |>.1
  have : Mono S.f.left := hL.mono_f
  have : Mono (S.X₁.hom ≫ S.f.right) := by
    rw [← S.f.w]
    exact mono_comp S.f.left S.X₂.hom
  exact mono_of_mono S.X₁.hom S.f.right

end AbelianArrow

end ArrowAbelian

open scoped ArrowAbelian

/-! ### 2. Closure of Gorenstein-Projective and Projective Modules under Kernels of Epimorphisms -/

universe u

section ModuleClosure

variable {S : Type u} [CommRing S]

/-- Over a ring, the kernel of an epimorphism between projective modules is projective (since the
sequence splits). -/
theorem moduleProjective_X₁_of_shortExact {T : ShortComplex (ModuleCat.{u} S)}
    (hT : T.ShortExact) (h₂ : Module.Projective S T.X₂) (h₃ : Module.Projective S T.X₃) :
    Module.Projective S T.X₁ := by
  have : Projective T.X₃ := ModuleCat.projective_of_categoryTheory_projective T.X₃
  have : Epi T.g := hT.epi_g
  let s : T.X₃ ⟶ T.X₂ := Projective.factorThru (𝟙 T.X₃) T.g
  have hs : s ≫ T.g = 𝟙 T.X₃ := Projective.factorThru_comp (𝟙 T.X₃) T.g
  let sp : T.Splitting := ShortComplex.Splitting.ofExactOfSection T hT.exact s hs hT.mono_f
  exact Module.Projective.of_split T.f.hom sp.r.hom (congrArg ModuleCat.Hom.hom sp.f_r)

/-- Over a ring, an extension of projective modules is projective (since the sequence splits). -/
theorem moduleProjective_X₂_of_shortExact {T : ShortComplex (ModuleCat.{u} S)}
    (hT : T.ShortExact) (h₁ : Module.Projective S T.X₁) (h₃ : Module.Projective S T.X₃) :
    Module.Projective S T.X₂ := by
  have : Projective T.X₃ := ModuleCat.projective_of_categoryTheory_projective T.X₃
  have : Epi T.g := hT.epi_g
  let s : T.X₃ ⟶ T.X₂ := Projective.factorThru (𝟙 T.X₃) T.g
  have hs : s ≫ T.g = 𝟙 T.X₃ := Projective.factorThru_comp (𝟙 T.X₃) T.g
  let sp : T.Splitting := ShortComplex.Splitting.ofExactOfSection T hT.exact s hs hT.mono_f
  let e : T.X₂ ≅ T.X₁ ⊞ T.X₃ := sp.isoBinaryBiproduct
  have hprod : Module.Projective S (T.X₁ × T.X₃) := inferInstance
  exact Module.Projective.of_equiv'
    ((ModuleCat.biprodIsoProd T.X₁ T.X₃).symm ≪≫ e.symm).toLinearEquiv

/-- Over a commutative Noetherian ring `S`, the kernel `T.X₁` of a short exact sequence
`0 ⟶ T.X₁ ⟶ T.X₂ ⟶ T.X₃ ⟶ 0` whose middle and right terms are finitely generated
Gorenstein-projective modules is again finitely generated Gorenstein-projective.

The proof uses the Auslander–Bridger characterization
(`TauCeti.isTotallyReflexive_iff_isGorensteinProjective`): `Ext^{>0}(T.X₁, S) = 0` follows from
the contravariant long exact `Ext` sequence, dualizing gives a short exact sequence
`0 ⟶ T.X₃* ⟶ T.X₂* ⟶ T.X₁* ⟶ 0` (since `Ext¹(T.X₃, S) = 0`), reflexivity passes to kernels
(`TauCeti.opDualEval_bijective_of_exact`), and `Ext^{>0}(T.X₁*, S) = 0` follows from the
contravariant long exact `Ext` sequence of the dual sequence. -/
theorem isGorensteinProjective_X₁_of_shortExact [IsNoetherianRing S]
    {T : ShortComplex (ModuleCat.{u} S)} (hT : T.ShortExact)
    (h₂ : IsGorensteinProjective S T.X₂) (h₃ : IsGorensteinProjective S T.X₃) :
    IsGorensteinProjective S T.X₁ := by
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_of_ringEquiv S
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := MulOpposite.unop_op
      right_inv := MulOpposite.op_unop
      map_mul' := fun x y ↦ by rw [MulOpposite.op_mul, mul_comm]
      map_add' := fun _ _ ↦ rfl }
  have hTR₂ : IsTotallyReflexive S T.X₂ := h₂.isTotallyReflexive
  have hTR₃ : IsTotallyReflexive S T.X₃ := h₃.isTotallyReflexive
  have hfin₂ : Module.Finite S T.X₂ := h₂.finite
  have hfin₁ : Module.Finite S T.X₁ :=
    Module.Finite.of_injective T.f.hom hT.moduleCat_injective_f
  -- Step 1: `Ext^{n+1}(T.X₁, S) = 0` from the contravariant long exact `Ext` sequence.
  have hext₁ : ∀ (n : ℕ) (e : Abelian.Ext.{u} T.X₁ (ModuleCat.of S S) (n + 1)), e = 0 := by
    intro n e
    have hcomp : hT.extClass.comp e (by omega : 1 + (n + 1) = n + 2) = 0 :=
      h₃.ext_eq_zero (ModuleCat.of S S) _
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hT (ModuleCat.of S S) e
      (by omega : 1 + (n + 1) = n + 2) hcomp
    rw [← hy, h₂.ext_eq_zero (ModuleCat.of S S) y, Abelian.Ext.comp_zero]
  -- Step 2: Every functional on `T.X₁` extends to `T.X₂` since `Ext¹(T.X₃, S) = 0`.
  have hext : Function.Surjective (T.f.hom.lcomp Sᵐᵒᵖ S) := fun φ ↦
    hT.moduleCat_exists_comp_eq_of_ext_eq_zero (fun e ↦ h₃.ext_eq_zero (ModuleCat.of S S) e) φ
  -- Step 3: `T.X₁` is reflexive by `TauCeti.opDualEval_bijective_of_exact`.
  have hrefl₁ : Function.Bijective (opDualEval S T.X₁) :=
    opDualEval_bijective_of_exact S hT.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact)
      hext hTR₂.bijective_opDualEval hTR₃.bijective_opDualEval.injective
  -- Step 4: Dual sequence `0 ⟶ T.X₃* ⟶ T.X₂* ⟶ T.X₁* ⟶ 0` is short exact.
  have hD : T.moduleCatOpDual.ShortExact := hT.moduleCatOpDual hext
  -- Step 5: `Ext^{n+1}(T.X₁*, S) = 0` from the contravariant `Ext` sequence of `T.moduleCatOpDual`.
  have hextDual₁ : ∀ (n : ℕ)
      (e : Abelian.Ext.{u} (ModuleCat.of Sᵐᵒᵖ (Module.Dual S T.X₁))
        (ModuleCat.of Sᵐᵒᵖ S) (n + 1)), e = 0 := by
    intro n e
    cases n with
    | zero =>
      have hcomp_zero : (Abelian.Ext.mk₀ T.moduleCatOpDual.g).comp e (zero_add 1) = 0 :=
        hTR₂.ext_dual_eq_zero 0 _
      obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hD (ModuleCat.of Sᵐᵒᵖ S) e
        hcomp_zero (n₀ := 0) rfl
      let φ : T.moduleCatOpDual.X₁ ⟶ ModuleCat.of Sᵐᵒᵖ S := Abelian.Ext.addEquiv₀ y
      have hyφ : Abelian.Ext.mk₀ φ = y := Abelian.Ext.mk₀_addEquiv₀_apply y
      obtain ⟨x₃, hx₃⟩ := hTR₃.bijective_opDualEval.surjective φ.hom
      obtain ⟨x₂, hx₂⟩ := hT.moduleCat_surjective_g x₃
      let ψ : T.moduleCatOpDual.X₂ ⟶ ModuleCat.of Sᵐᵒᵖ S :=
        ModuleCat.ofHom (opDualEval S T.X₂ x₂)
      have hψ : T.moduleCatOpDual.f ≫ ψ = φ := by
        apply ModuleCat.hom_ext
        ext (α : Module.Dual S T.X₃)
        change opDualEval S T.X₂ x₂ (T.g.hom.lcomp Sᵐᵒᵖ S α) = φ.hom α
        rw [opDualEval_apply, LinearMap.lcomp_apply', LinearMap.comp_apply, hx₂]
        rw [← opDualEval_apply S T.X₃ x₃ α]
        exact LinearMap.congr_fun hx₃ α
      rw [← hy, ← hyφ, ← hψ, ← Abelian.Ext.mk₀_comp_mk₀]
      exact hD.extClass_comp_assoc (Abelian.Ext.mk₀ ψ)
    | succ n =>
      have hcomp_zero : (Abelian.Ext.mk₀ T.moduleCatOpDual.g).comp e (zero_add (n + 2)) = 0 :=
        hTR₂.ext_dual_eq_zero (n + 1) _
      obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hD (ModuleCat.of Sᵐᵒᵖ S) e
        hcomp_zero (n₀ := n + 1) (by omega)
      have hy0 : y = 0 := hTR₃.ext_dual_eq_zero n y
      rw [← hy, hy0, Abelian.Ext.comp_zero]
      rfl
  exact (isTotallyReflexive_iff_isGorensteinProjective T.X₁).mp
    ⟨hfin₁, hrefl₁, hext₁, hextDual₁⟩

/-- Over a commutative ring `S`, every Gorenstein-projective module is torsion-free for
nonzerodivisors `ω ∈ nonZeroDivisors S`. -/
theorem isSMulRegular_of_isGorensteinProjective {M : ModuleCat.{u} S}
    (hM : IsGorensteinProjective S M) {ω : S} (hω : ω ∈ nonZeroDivisors S) :
    IsSMulRegular M ω := by
  obtain ⟨T, hT, ⟨e⟩, _, hP, _⟩ := hM.exists_projectiveCopresentation
  have : Projective T.X₂ := hP
  have : Module.Projective S T.X₂ := ModuleCat.projective_of_module_projective T.X₂
  have hregP : IsSMulRegular T.X₂ ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  have hinj : Function.Injective (T.f.hom.comp e.inv.hom) :=
    hT.moduleCat_injective_f.comp e.symm.toLinearEquiv.injective
  intro m₁ m₂ hm
  apply hinj
  apply hregP
  simp only [LinearMap.comp_apply, ← map_smul, hm]

end ModuleClosure

/-! ### 3. The Categories `Mon(ω, G)` and `Mon(ω, P)` -/

section Definitions

variable (S : Type u) [CommRing S] (ω : S)

/-- Predicate on an object `X = (G → P)` of `Arrow (FGModuleCat.{u} S)` saying that the cokernel
of `X.hom` is annihilated by `ω`, stated elementwise as `∀ p : X.right, ω • p ∈ range X.hom`.
This is equivalent to `ω • (cokernel X.hom) = 0`. -/
def CokernelAnnihilatedBy (X : Arrow (FGModuleCat.{u} S)) : Prop :=
  ∀ p : X.right, ω • p ∈ LinearMap.range X.hom.hom.hom

/-- The object property on `Arrow (FGModuleCat.{u} S)` defining $\mathrm{Mon}(\omega, \mathcal{G})$:
monomorphisms `f : G ⟶ P` between finitely generated `S`-modules such that `G` is
Gorenstein-projective, `P` is projective, and `ω • Coker(f) = 0`. -/
def isMonGorensteinProjective : ObjectProperty (Arrow (FGModuleCat.{u} S)) :=
  fun X ↦ Mono X.hom ∧ IsGorensteinProjective S X.left.obj ∧
    Module.Projective S X.right ∧ CokernelAnnihilatedBy S ω X

/-- The category $\mathrm{Mon}(\omega, \mathcal{G})$: the full subcategory of
`Arrow (FGModuleCat.{u} S)` spanned by monomorphisms `G ⟶ P` with `G` Gorenstein-projective, `P`
projective, and `ω • Coker(f) = 0`. -/
abbrev MonGorensteinProjectiveCat := (isMonGorensteinProjective S ω).FullSubcategory

/-- The object property on `Arrow (FGModuleCat.{u} S)` defining $\mathrm{Mon}(\omega, \mathcal{P})$:
monomorphisms `f : P ⟶ Q` between finitely generated projective `S`-modules with
`ω • Coker(f) = 0`. -/
def isMonProjective : ObjectProperty (Arrow (FGModuleCat.{u} S)) :=
  fun X ↦ Mono X.hom ∧ Module.Projective S X.left ∧
    Module.Projective S X.right ∧ CokernelAnnihilatedBy S ω X

/-- The category $\mathrm{Mon}(\omega, \mathcal{P})$: the full subcategory of
`Arrow (FGModuleCat.{u} S)` spanned by monomorphisms `P ⟶ Q` with `P, Q` finitely generated
projective and `ω • Coker(f) = 0`. -/
abbrev MonProjectiveCat := (isMonProjective S ω).FullSubcategory

variable {S ω}

/-- Definitional characterization of `CokernelAnnihilatedBy`. -/
@[simp, grind =]
theorem cokernelAnnihilatedBy_iff (X : Arrow (FGModuleCat.{u} S)) :
    CokernelAnnihilatedBy S ω X ↔ ∀ p : X.right, ω • p ∈ LinearMap.range X.hom.hom.hom := Iff.rfl

/-- `CokernelAnnihilatedBy S ω X` is equivalent to `ω` annihilating the categorical cokernel
`cokernel X.hom.hom` in `ModuleCat.{u} S`. -/
theorem cokernelAnnihilatedBy_iff_cokernel_smul_eq_zero (X : Arrow (FGModuleCat.{u} S)) :
    CokernelAnnihilatedBy S ω X ↔ ∀ y : (cokernel X.hom.hom : ModuleCat.{u} S), ω • y = 0 := by
  have hS : (ShortComplex.mk X.hom.hom (cokernel.π X.hom.hom) (cokernel.condition _)).Exact :=
    ShortComplex.exact_cokernel X.hom.hom
  have hex : Function.Exact X.hom.hom.hom (cokernel.π X.hom.hom).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS
  have hsurj : Function.Surjective (cokernel.π X.hom.hom).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  constructor
  · intro h y
    obtain ⟨p, rfl⟩ := hsurj y
    obtain ⟨g, hg⟩ := h p
    rw [← map_smul, ← hg]
    exact hex.apply_apply_eq_zero g
  · intro h p
    have h0 : (cokernel.π X.hom.hom).hom (ω • p) = 0 := by
      rw [map_smul]
      exact h _
    exact (hex (ω • p)).mp h0

/-- Definitional characterization of `isMonGorensteinProjective`. -/
@[simp, grind =]
theorem isMonGorensteinProjective_iff (X : Arrow (FGModuleCat.{u} S)) :
    isMonGorensteinProjective S ω X ↔
      Mono X.hom ∧ IsGorensteinProjective S X.left.obj ∧
        Module.Projective S X.right ∧ CokernelAnnihilatedBy S ω X := Iff.rfl

/-- Definitional characterization of `isMonProjective`. -/
@[simp, grind =]
theorem isMonProjective_iff (X : Arrow (FGModuleCat.{u} S)) :
    isMonProjective S ω X ↔
      Mono X.hom ∧ Module.Projective S X.left ∧
        Module.Projective S X.right ∧ CokernelAnnihilatedBy S ω X := Iff.rfl

/-- Every object of $\mathrm{Mon}(\omega, \mathcal{P})$ lies in
$\mathrm{Mon}(\omega, \mathcal{G})$. -/
theorem isMonProjective_le_isMonGorensteinProjective :
    isMonProjective S ω ≤ isMonGorensteinProjective S ω := by
  intro X ⟨hm, hP, hQ, hω⟩
  have : Projective X.left.obj :=
    @ModuleCat.projective_of_categoryTheory_projective S _ X.left.obj hP
  exact ⟨hm, TauCeti.isGorensteinProjective_of_projective X.left.obj, hQ, hω⟩

/-- The full inclusion functor $i : \mathrm{Mon}(\omega, \mathcal{P}) \hookrightarrow
\mathrm{Mon}(\omega, \mathcal{G})$. -/
def monProjectiveToMonGorensteinProjective :
    MonProjectiveCat S ω ⥤ MonGorensteinProjectiveCat S ω :=
  ObjectProperty.ιOfLE isMonProjective_le_isMonGorensteinProjective

/-- The inclusion functor $i : \mathrm{Mon}(\omega, \mathcal{P}) \hookrightarrow
\mathrm{Mon}(\omega, \mathcal{G})$ is additive. -/
instance : (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).Additive :=
  ObjectProperty.ιOfLE_additive _

/-- Constructor for objects of $\mathrm{Mon}(\omega, \mathcal{G})$. -/
def mkMonGorensteinProjective {G P : FGModuleCat.{u} S} (f : G ⟶ P) [Mono f]
    (hG : IsGorensteinProjective S G.obj) (hP : Module.Projective S P)
    (hω : ∀ p : P, ω • p ∈ LinearMap.range f.hom.hom) :
    MonGorensteinProjectiveCat S ω :=
  ⟨Arrow.mk f, inferInstanceAs (Mono f), hG, hP, hω⟩

@[simp]
theorem mkMonGorensteinProjective_obj {G P : FGModuleCat.{u} S} (f : G ⟶ P) [Mono f]
    (hG : IsGorensteinProjective S G.obj) (hP : Module.Projective S P)
    (hω : ∀ p : P, ω • p ∈ LinearMap.range f.hom.hom) :
    (mkMonGorensteinProjective f hG hP hω).obj = Arrow.mk f := rfl

/-- Constructor for objects of $\mathrm{Mon}(\omega, \mathcal{P})$. -/
def mkMonProjective {P Q : FGModuleCat.{u} S} (f : P ⟶ Q) [Mono f]
    (hP : Module.Projective S P) (hQ : Module.Projective S Q)
    (hω : ∀ q : Q, ω • q ∈ LinearMap.range f.hom.hom) :
    MonProjectiveCat S ω :=
  ⟨Arrow.mk f, inferInstanceAs (Mono f), hP, hQ, hω⟩

@[simp]
theorem mkMonProjective_obj {P Q : FGModuleCat.{u} S} (f : P ⟶ Q) [Mono f]
    (hP : Module.Projective S P) (hQ : Module.Projective S Q)
    (hω : ∀ q : Q, ω • q ∈ LinearMap.range f.hom.hom) :
    (mkMonProjective f hP hQ hω).obj = Arrow.mk f := rfl

/-- Underlying arrow monomorphism instance for `MonGorensteinProjectiveCat S ω`. -/
instance (X : MonGorensteinProjectiveCat S ω) : Mono X.obj.hom := X.property.1

/-- Underlying arrow monomorphism instance for `MonProjectiveCat S ω`. -/
instance (X : MonProjectiveCat S ω) : Mono X.obj.hom := X.property.1

/-- Target projectivity instance for `MonGorensteinProjectiveCat S ω`. -/
instance (X : MonGorensteinProjectiveCat S ω) : Module.Projective S X.obj.right := X.property.2.2.1

/-- Source projectivity instance for `MonProjectiveCat S ω`. -/
instance (X : MonProjectiveCat S ω) : Module.Projective S X.obj.left := X.property.2.1

/-- Target projectivity instance for `MonProjectiveCat S ω`. -/
instance (X : MonProjectiveCat S ω) : Module.Projective S X.obj.right := X.property.2.2.1

/-- The source module of an object of `MonGorensteinProjectiveCat S ω` is Gorenstein-projective. -/
theorem isGorensteinProjective_left (X : MonGorensteinProjectiveCat S ω) :
    IsGorensteinProjective S X.obj.left.obj := X.property.2.1

/-- The cokernel of an object of `MonGorensteinProjectiveCat S ω` is annihilated by `ω`. -/
theorem cokernelAnnihilatedBy_of_monGorensteinProjective (X : MonGorensteinProjectiveCat S ω) :
    CokernelAnnihilatedBy S ω X.obj := X.property.2.2.2

/-- `CokernelAnnihilatedBy S ω` is closed under isomorphisms in `Arrow (FGModuleCat.{u} S)`. -/
theorem cokernelAnnihilatedBy_of_iso {X Y : Arrow (FGModuleCat.{u} S)} (e : X ≅ Y)
    (hX : CokernelAnnihilatedBy S ω X) : CokernelAnnihilatedBy S ω Y := by
  intro y
  obtain ⟨g, hg⟩ := hX (e.inv.right.hom.hom y)
  refine ⟨e.hom.left.hom.hom g, ?_⟩
  have h1 : Y.hom.hom.hom (e.hom.left.hom.hom g) = e.hom.right.hom.hom (X.hom.hom.hom g) :=
    congrArg (fun k : X.left ⟶ Y.right ↦ k.hom.hom g) e.hom.w
  rw [h1, hg, map_smul]
  have hid : e.hom.right.hom.hom (e.inv.right.hom.hom y) = y :=
    congrArg (fun k : Y.right ⟶ Y.right ↦ k.hom.hom y) (congrArg Arrow.Hom.right e.inv_hom_id)
  rw [hid]

/-- `isMonGorensteinProjective S ω` is closed under isomorphisms. -/
instance : (isMonGorensteinProjective S ω).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : Mono X.hom := hX.1
    have hmonoY : Mono Y.hom := by
      rw [Arrow.iso_w e]
      infer_instance
    refine ⟨hmonoY, ?_, ?_, cokernelAnnihilatedBy_of_iso e hX.2.2.2⟩
    · exact (IsGorensteinProjective S).prop_of_iso
        ((forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).mapIso (Arrow.leftFunc.mapIso e)) hX.2.1
    · exact @Module.Projective.of_equiv' S _ _ _ _ _ _ _ hX.2.2.1
        (FGModuleCat.isoToLinearEquiv (Arrow.rightFunc.mapIso e))

/-- `isMonProjective S ω` is closed under isomorphisms. -/
instance : (isMonProjective S ω).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : Mono X.hom := hX.1
    have hmonoY : Mono Y.hom := by
      rw [Arrow.iso_w e]
      infer_instance
    exact ⟨hmonoY,
      @Module.Projective.of_equiv' S _ _ _ _ _ _ _ hX.2.1
        (FGModuleCat.isoToLinearEquiv (Arrow.leftFunc.mapIso e)),
      @Module.Projective.of_equiv' S _ _ _ _ _ _ _ hX.2.2.1
        (FGModuleCat.isoToLinearEquiv (Arrow.rightFunc.mapIso e)),
      cokernelAnnihilatedBy_of_iso e hX.2.2.2⟩

end Definitions

/-! ### 4. Additivity of `Mon(ω, G)` and `Mon(ω, P)` -/

section AdditiveStructure

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- `isMonGorensteinProjective S ω` contains a zero object (`0 ⟶ 0`). -/
instance : (isMonGorensteinProjective S ω).ContainsZero where
  exists_zero := by
    let Z : FGModuleCat.{u} S := FGModuleCat.of S PUnit
    have hZ : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext ⟨⟩
    have hZmod : IsZero Z.obj := ModuleCat.isZero_of_subsingleton _
    have hPZ : Module.Projective S Z := inferInstanceAs (Module.Projective S PUnit)
    refine ⟨Arrow.mk (𝟙 Z), (ArrowAbelian.isZero_iff _).mpr ⟨hZ, hZ⟩, inferInstanceAs (Mono (𝟙 Z)),
      TauCeti.isGorensteinProjective_of_isZero hZmod, hPZ, fun p ↦ ⟨p, rfl⟩⟩

/-- `isMonProjective S ω` contains a zero object (`0 ⟶ 0`). -/
instance : (isMonProjective S ω).ContainsZero where
  exists_zero := by
    let Z : FGModuleCat.{u} S := FGModuleCat.of S PUnit
    have hZ : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext ⟨⟩
    have hPZ : Module.Projective S Z := inferInstanceAs (Module.Projective S PUnit)
    refine ⟨Arrow.mk (𝟙 Z), (ArrowAbelian.isZero_iff _).mpr ⟨hZ, hZ⟩, inferInstanceAs (Mono (𝟙 Z)),
      hPZ, hPZ, fun p ↦ ⟨p, rfl⟩⟩

/-- Helper: `CokernelAnnihilatedBy S ω` is preserved by binary biproducts in
`Arrow (FGModuleCat.{u} S)`. -/
private theorem cokernelAnnihilatedBy_biprod {X Y : Arrow (FGModuleCat.{u} S)}
    (hX : CokernelAnnihilatedBy S ω X) (hY : CokernelAnnihilatedBy S ω Y) :
    CokernelAnnihilatedBy S ω (X ⊞ Y) := by
  intro p
  let fstR : (X ⊞ Y).right ⟶ X.right := (biprod.fst : X ⊞ Y ⟶ X).right
  let sndR : (X ⊞ Y).right ⟶ Y.right := (biprod.snd : X ⊞ Y ⟶ Y).right
  let inlR : X.right ⟶ (X ⊞ Y).right := (biprod.inl : X ⟶ X ⊞ Y).right
  let inrR : Y.right ⟶ (X ⊞ Y).right := (biprod.inr : Y ⟶ X ⊞ Y).right
  let inlL : X.left ⟶ (X ⊞ Y).left := (biprod.inl : X ⟶ X ⊞ Y).left
  let inrL : Y.left ⟶ (X ⊞ Y).left := (biprod.inr : Y ⟶ X ⊞ Y).left
  obtain ⟨gx, hgx⟩ := hX (fstR.hom.hom p)
  obtain ⟨gy, hgy⟩ := hY (sndR.hom.hom p)
  refine ⟨inlL.hom.hom gx + inrL.hom.hom gy, ?_⟩
  have htot :
      inlR.hom.hom (fstR.hom.hom (ω • p)) + inrR.hom.hom (sndR.hom.hom (ω • p)) = ω • p := by
    have h := congrArg (fun k : (X ⊞ Y).right ⟶ (X ⊞ Y).right ↦ k.hom.hom (ω • p))
      (congrArg Arrow.Hom.right (biprod.total (X := X) (Y := Y)))
    exact h
  rw [map_add]
  change (inlL ≫ (X ⊞ Y).hom).hom.hom gx + (inrL ≫ (X ⊞ Y).hom).hom.hom gy = ω • p
  rw [show inlL ≫ (X ⊞ Y).hom = X.hom ≫ inlR from (biprod.inl : X ⟶ X ⊞ Y).w,
    show inrL ≫ (X ⊞ Y).hom = Y.hom ≫ inrR from (biprod.inr : Y ⟶ X ⊞ Y).w]
  change inlR.hom.hom (X.hom.hom.hom gx) + inrR.hom.hom (Y.hom.hom.hom gy) = ω • p
  rw [hgx, hgy, ← map_smul fstR.hom.hom, ← map_smul sndR.hom.hom]
  exact htot

/-- `isMonGorensteinProjective S ω` is closed under binary biproducts. -/
theorem isMonGorensteinProjective_biprod {X Y : Arrow (FGModuleCat.{u} S)}
    (hX : isMonGorensteinProjective S ω X) (hY : isMonGorensteinProjective S ω Y) :
    isMonGorensteinProjective S ω (X ⊞ Y) := by
  have hS : (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y)
      (by simp)).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
  have hmono : Mono (X ⊞ Y).hom := ArrowAbelian.mono_X₂_hom_of_shortExact hS hX.1 hY.1
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hLmod : (((ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)).map
      Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hS).1.map_of_exact F
  have hRmod : (((ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)).map
      Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hS).2.map_of_exact F
  exact ⟨hmono,
    TauCeti.isGorensteinProjective_X₂_of_shortExact hLmod hX.2.1 hY.2.1,
    moduleProjective_X₂_of_shortExact hRmod hX.2.2.1 hY.2.2.1,
    cokernelAnnihilatedBy_biprod hX.2.2.2 hY.2.2.2⟩

/-- `isMonProjective S ω` is closed under binary biproducts. -/
theorem isMonProjective_biprod {X Y : Arrow (FGModuleCat.{u} S)}
    (hX : isMonProjective S ω X) (hY : isMonProjective S ω Y) :
    isMonProjective S ω (X ⊞ Y) := by
  have hS : (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y)
      (by simp)).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
  have hmono : Mono (X ⊞ Y).hom := ArrowAbelian.mono_X₂_hom_of_shortExact hS hX.1 hY.1
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hLmod : (((ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)).map
      Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hS).1.map_of_exact F
  have hRmod : (((ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)).map
      Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hS).2.map_of_exact F
  exact ⟨hmono,
    moduleProjective_X₂_of_shortExact hLmod hX.2.1 hY.2.1,
    moduleProjective_X₂_of_shortExact hRmod hX.2.2.1 hY.2.2.1,
    cokernelAnnihilatedBy_biprod hX.2.2.2 hY.2.2.2⟩

/-- `isMonGorensteinProjective S ω` is closed under binary products. -/
instance : (isMonGorensteinProjective S ω).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ↦
    isMonGorensteinProjective_biprod

/-- `isMonProjective S ω` is closed under binary products. -/
instance : (isMonProjective S ω).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ↦
    isMonProjective_biprod

end AdditiveStructure

/-! ### 5. Exact Structure on `Mon(ω, G)` -/

section ExactCategory

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `Arrow (FGModuleCat.{u} S)` whose
middle arrow `X₂.hom` has cokernel annihilated by `ω` and whose third arrow `X₃.hom` is a
monomorphism, both `X₁.hom` and `X₃.hom` have cokernels annihilated by `ω`.

By the snake lemma, the cokernels form a short exact sequence
`0 ⟶ Coker X₁ → Coker X₂ → Coker X₃ → 0`, so annihilation by `ω` passes from the middle cokernel
to both outer cokernels. -/
theorem cokernelAnnihilatedBy_X₁_and_X₃_of_shortExact
    {T : ShortComplex (Arrow (FGModuleCat.{u} S))} (hT : T.ShortExact)
    (h₂ : CokernelAnnihilatedBy S ω T.X₂) (hm₃ : Mono T.X₃.hom) :
    CokernelAnnihilatedBy S ω T.X₁ ∧ CokernelAnnihilatedBy S ω T.X₃ := by
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hL : ((T.map Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff T).mp hT).1.map_of_exact F
  have hR : ((T.map Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff T).mp hT).2.map_of_exact F
  have hexL : Function.Exact T.f.left.hom.hom T.g.left.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hL.exact
  have hexR : Function.Exact T.f.right.hom.hom T.g.right.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hR.exact
  have hsurjR : Function.Surjective T.g.right.hom.hom := hR.moduleCat_surjective_g
  have hinjR : Function.Injective T.f.right.hom.hom := hR.moduleCat_injective_f
  have hinj₃ : Function.Injective T.X₃.hom.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map T.X₃.hom)).mp inferInstance
  constructor
  · intro p₁
    obtain ⟨g₂, hg₂⟩ := h₂ (T.f.right.hom.hom p₁)
    have hcomp_zero : T.X₃.hom.hom.hom (T.g.left.hom.hom g₂) = 0 := by
      change (T.g.left ≫ T.X₃.hom).hom.hom g₂ = 0
      rw [T.g.w]
      change T.g.right.hom.hom (T.X₂.hom.hom.hom g₂) = 0
      rw [hg₂, map_smul, hexR.apply_apply_eq_zero p₁, smul_zero]
    have hg₂_ker : T.g.left.hom.hom g₂ = 0 := hinj₃ (hcomp_zero.trans (map_zero _).symm)
    obtain ⟨g₁, hg₁⟩ := (hexL g₂).mp hg₂_ker
    refine ⟨g₁, hinjR ?_⟩
    change (T.X₁.hom ≫ T.f.right).hom.hom g₁ = T.f.right.hom.hom (ω • p₁)
    rw [← T.f.w]
    change T.X₂.hom.hom.hom (T.f.left.hom.hom g₁) = T.f.right.hom.hom (ω • p₁)
    rw [hg₁, hg₂, map_smul]
  · intro p₃
    obtain ⟨p₂, rfl⟩ := hsurjR p₃
    obtain ⟨g₂, hg₂⟩ := h₂ p₂
    refine ⟨T.g.left.hom.hom g₂, ?_⟩
    change (T.g.left ≫ T.X₃.hom).hom.hom g₂ = ω • T.g.right.hom.hom p₂
    rw [T.g.w]
    change T.g.right.hom.hom (T.X₂.hom.hom.hom g₂) = ω • T.g.right.hom.hom p₂
    rw [hg₂, map_smul]

/-- The category $\mathrm{Mon}(\omega, \mathcal{G})$ is closed under kernels of epimorphisms in
`Arrow (FGModuleCat.{u} S)`: if `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact in
`Arrow (FGModuleCat.{u} S)` with `X₂, X₃ ∈ Mon(ω, G)`, then `X₁ ∈ Mon(ω, G)`. -/
theorem isMonGorensteinProjective_X₁_of_shortExact
    {T : ShortComplex (Arrow (FGModuleCat.{u} S))} (hT : T.ShortExact)
    (h₂ : isMonGorensteinProjective S ω T.X₂) (h₃ : isMonGorensteinProjective S ω T.X₃) :
    isMonGorensteinProjective S ω T.X₁ := by
  have hm₁ : Mono T.X₁.hom := ArrowAbelian.mono_X₁_hom_of_shortExact hT h₂.1
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hL : ((T.map Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff T).mp hT).1.map_of_exact F
  have hR : ((T.map Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff T).mp hT).2.map_of_exact F
  exact ⟨hm₁,
    isGorensteinProjective_X₁_of_shortExact hL h₂.2.1 h₃.2.1,
    moduleProjective_X₁_of_shortExact hR h₂.2.2.1 h₃.2.2.1,
    (cokernelAnnihilatedBy_X₁_and_X₃_of_shortExact hT h₂.2.2.2 h₃.1).1⟩

variable (S ω) in
/-- The conflation class on $\mathrm{Mon}(\omega, \mathcal{G})$: short complexes whose image in
`Arrow (FGModuleCat.{u} S)` is short exact. -/
def conflationClass : ConflationClass (MonGorensteinProjectiveCat S ω) where
  Conflation T := (T.map (isMonGorensteinProjective S ω).ι).ShortExact
  isKernelCokernelPair _ hT :=
    (IsKernelCokernelPair.of_shortExact hT).of_map (isMonGorensteinProjective S ω).ι
  isClosedUnderIsomorphisms :=
    ⟨fun e hT ↦ ShortComplex.shortExact_of_iso
      ((isMonGorensteinProjective S ω).ι.mapShortComplex.mapIso e) hT⟩

@[simp]
theorem conflationClass_conflation_iff (T : ShortComplex (MonGorensteinProjectiveCat S ω)) :
    (conflationClass S ω).Conflation T ↔ (T.map (isMonGorensteinProjective S ω).ι).ShortExact :=
  Iff.rfl

/-- Composition of inflations preserves membership of cokernels in
$\mathrm{Mon}(\omega, \mathcal{G})$: if `φ : X ⟶ Y` and `θ : Y ⟶ Z` are monomorphisms in
`Arrow (FGModuleCat.{u} S)` whose cokernels `L` and `E` lie in $\mathrm{Mon}(\omega, \mathcal{G})$,
and `Q` is the cokernel of `φ ≫ θ` sitting in the Noether short exact sequence
`0 ⟶ L ⟶ Q ⟶ E ⟶ 0`, then `Q` lies in $\mathrm{Mon}(\omega, \mathcal{G})$. -/
theorem isMonGorensteinProjective_cokernel_comp
    {X Y Z L E Q : Arrow (FGModuleCat.{u} S)}
    {φ : X ⟶ Y} {θ : Y ⟶ Z}
    {α' : Z ⟶ Q} {hcomp : (φ ≫ θ) ≫ α' = 0}
    (h₃ : (ShortComplex.mk (φ ≫ θ) α' hcomp).ShortExact)
    {hL_map : L ⟶ Q} {hE_map : Q ⟶ E} {hh : hL_map ≫ hE_map = 0}
    (hN : (ShortComplex.mk hL_map hE_map hh).ShortExact)
    (hZ : isMonGorensteinProjective S ω Z)
    (hL : isMonGorensteinProjective S ω L)
    (hE : isMonGorensteinProjective S ω E) :
    isMonGorensteinProjective S ω Q := by
  have hmQ : Mono Q.hom := ArrowAbelian.mono_X₂_hom_of_shortExact hN hL.1 hE.1
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hNL : ((ShortComplex.mk hL_map hE_map hh |>.map Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hN).1.map_of_exact F
  have hNR : ((ShortComplex.mk hL_map hE_map hh |>.map Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hN).2.map_of_exact F
  exact ⟨hmQ,
    TauCeti.isGorensteinProjective_X₂_of_shortExact hNL hL.2.1 hE.2.1,
    moduleProjective_X₂_of_shortExact hNR hL.2.2.1 hE.2.2.1,
    (cokernelAnnihilatedBy_X₁_and_X₃_of_shortExact h₃ hZ.2.2.2 hmQ).2⟩

/-- Quillen axiom `(E1)` for $\mathrm{Mon}(\omega, \mathcal{G})$: the composite of two inflations
in $\mathrm{Mon}(\omega, \mathcal{G})$ is an inflation. -/
theorem isInflation_comp_monGorensteinProjective
    {X Y Z : MonGorensteinProjectiveCat S ω} (φ : X ⟶ Y) (θ : Y ⟶ Z)
    (hφ : (conflationClass S ω).IsInflation φ) (hθ : (conflationClass S ω).IsInflation θ) :
    (conflationClass S ω).IsInflation (φ ≫ θ) := by
  obtain ⟨L, α, hφα, hS₁⟩ := (ConflationClass.isInflation_iff _ _).mp hφ
  obtain ⟨E, γ, hθγ, hS₂⟩ := (ConflationClass.isInflation_iff _ _).mp hθ
  have h₁ : (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).Conflation
      (ShortComplex.mk φ.hom α.hom (congrArg (fun f ↦ f.hom) hφα)) :=
    (ExactStructure.abelian_conflation _).mpr hS₁
  have h₂ : (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).Conflation
      (ShortComplex.mk θ.hom γ.hom (congrArg (fun f ↦ f.hom) hθγ)) :=
    (ExactStructure.abelian_conflation _).mpr hS₂
  obtain ⟨Q, α', h₁', h₂', hcomp, hh, hQ₁, hQ₂, -, -⟩ :=
    (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).exists_conflation_comp h₁ h₂
  have hQ₁' : (ShortComplex.mk (φ.hom ≫ θ.hom) α' hcomp).ShortExact :=
    (ExactStructure.abelian_conflation _).mp hQ₁
  have hQ₂' : (ShortComplex.mk h₁' h₂' hh).ShortExact :=
    (ExactStructure.abelian_conflation _).mp hQ₂
  have hQmem : isMonGorensteinProjective S ω Q :=
    isMonGorensteinProjective_cokernel_comp hQ₁' hQ₂' Z.property L.property E.property
  refine (ConflationClass.isInflation_iff _ _).mpr
    ⟨⟨Q, hQmem⟩, ObjectProperty.homMk α', ObjectProperty.hom_ext _ (by simpa using hcomp), hQ₁'⟩

/-- Quillen axiom `(E1^op)` for $\mathrm{Mon}(\omega, \mathcal{G})$: the composite of two
deflations in $\mathrm{Mon}(\omega, \mathcal{G})$ is a deflation. -/
theorem isDeflation_comp_monGorensteinProjective
    {X Y Z : MonGorensteinProjectiveCat S ω} (q : X ⟶ Y) (p : Y ⟶ Z)
    (hq : (conflationClass S ω).IsDeflation q) (hp : (conflationClass S ω).IsDeflation p) :
    (conflationClass S ω).IsDeflation (q ≫ p) := by
  obtain ⟨V, v, hvq, hS₂⟩ := (ConflationClass.isDeflation_iff _ _).mp hq
  obtain ⟨K, i, hip, hS₁⟩ := (ConflationClass.isDeflation_iff _ _).mp hp
  have h₁ : (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).Conflation
      (ShortComplex.mk i.hom p.hom (congrArg (fun f ↦ f.hom) hip)) :=
    (ExactStructure.abelian_conflation _).mpr hS₁
  have h₂ : (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).Conflation
      (ShortComplex.mk v.hom q.hom (congrArg (fun f ↦ f.hom) hvq)) :=
    (ExactStructure.abelian_conflation _).mpr hS₂
  obtain ⟨Q, c, α, β, hcomp, hh, hQ₁, -, -, -⟩ :=
    (ExactStructure.abelian (Arrow (FGModuleCat.{u} S))).exists_conflation_comp' h₁ h₂
  have hQ₁' : (ShortComplex.mk c (q.hom ≫ p.hom) hcomp).ShortExact :=
    (ExactStructure.abelian_conflation _).mp hQ₁
  have hQmem : isMonGorensteinProjective S ω Q :=
    isMonGorensteinProjective_X₁_of_shortExact hQ₁' X.property Z.property
  refine (ConflationClass.isDeflation_iff _ _).mpr
    ⟨⟨Q, hQmem⟩, ObjectProperty.homMk c, ObjectProperty.hom_ext _ (by simpa using hcomp), hQ₁'⟩

/-- The pushout in `Arrow (FGModuleCat.{u} S)` of an inflation `φ : X ⟶ Y` along any morphism
`θ : X ⟶ W` in $\mathrm{Mon}(\omega, \mathcal{G})$ lies in $\mathrm{Mon}(\omega, \mathcal{G})$,
and its cobase-changed arrow `W ⟶ Q` is again an inflation in $\mathrm{Mon}(\omega, \mathcal{G})$.

This proves the exactness axiom `(E2)` directly without extension closure in `Mor(S)`:
`Q` is an extension of `L = Coker φ` by `W` (giving `G(S)` on the left, `P(S)` on the right, and
monicity of `Q.hom`), and since `Y ⊞ W ⟶ Q` is surjective on target modules, every element
`x ∈ Q.right` has the form `v_R(z) + w_R(y)` with `z ∈ Y.right`, `y ∈ W.right`, whence
`ω • x ∈ Im(Q.hom)`. -/
theorem exists_isPushout_of_isInflation
    {X Y W : MonGorensteinProjectiveCat S ω}
    {φ : X ⟶ Y} (hφ : (conflationClass S ω).IsInflation φ) (θ : X ⟶ W) :
    ∃ (Q : MonGorensteinProjectiveCat S ω) (v : Y ⟶ Q) (w : W ⟶ Q),
      CategoryTheory.IsPushout φ θ v w ∧ (conflationClass S ω).IsInflation w := by
  obtain ⟨L, β, hφβ, hS⟩ := (ConflationClass.isInflation_iff _ _).mp hφ
  let E_amb := ExactStructure.abelian (Arrow (FGModuleCat.{u} S))
  have hS' : E_amb.Conflation ((ShortComplex.mk φ β hφβ).map (isMonGorensteinProjective S ω).ι) :=
    (ExactStructure.abelian_conflation _).mpr hS
  have sqC : CategoryTheory.IsPushout φ.hom θ.hom (pushout.inl φ.hom θ.hom)
      (pushout.inr φ.hom θ.hom) :=
    CategoryTheory.IsPushout.of_hasPushout φ.hom θ.hom
  have hconf : (cobaseChange ((ShortComplex.mk φ β hφβ).map (isMonGorensteinProjective S ω).ι)
      sqC).ShortExact :=
    (ExactStructure.abelian_conflation _).mp (E_amb.conflation_cobaseChange hS' sqC)
  rw [cobaseChange_def] at hconf
  -- `Q₀ = pushout φ.hom θ.hom` lies in `Mon(ω, G)`.
  let Q₀ : Arrow (FGModuleCat.{u} S) := pushout φ.hom θ.hom
  have hmQ : Mono Q₀.hom := ArrowAbelian.mono_X₂_hom_of_shortExact hconf W.property.1 L.property.1
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  have hLmod : ((ShortComplex.mk (pushout.inr φ.hom θ.hom)
      (cobaseChangeπ ((ShortComplex.mk φ β hφβ).map (isMonGorensteinProjective S ω).ι) sqC)
      (by simp) |>.map Arrow.leftFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hconf).1.map_of_exact F
  have hRmod : ((ShortComplex.mk (pushout.inr φ.hom θ.hom)
      (cobaseChangeπ ((ShortComplex.mk φ β hφβ).map (isMonGorensteinProjective S ω).ι) sqC)
      (by simp) |>.map Arrow.rightFunc).map F).ShortExact :=
    ((ArrowAbelian.shortExact_iff _).mp hconf).2.map_of_exact F
  have hGQ : IsGorensteinProjective S Q₀.left.obj :=
    TauCeti.isGorensteinProjective_X₂_of_shortExact hLmod W.property.2.1 L.property.2.1
  have hPQ : Module.Projective S Q₀.right :=
    moduleProjective_X₂_of_shortExact hRmod W.property.2.2.1 L.property.2.2.1
  -- Cokernel annihilation by `ω`: use surjectivity of `(inl_R, inr_R)` onto `Q₀.right`.
  have hωQ : CokernelAnnihilatedBy S ω Q₀ := by
    have sqR : CategoryTheory.IsPushout φ.hom.right.hom θ.hom.right.hom
        (pushout.inl φ.hom θ.hom).right.hom (pushout.inr φ.hom θ.hom).right.hom :=
      (Arrow.rightFunc ⋙ F).map_isPushout sqC
    have hepiR : Epi (biprod.desc (pushout.inl φ.hom θ.hom).right.hom
        (pushout.inr φ.hom θ.hom).right.hom) := sqR.epi_shortComplex_g
    have hsurj : Function.Surjective
        (biprod.desc (pushout.inl φ.hom θ.hom).right.hom
          (pushout.inr φ.hom θ.hom).right.hom).hom :=
      (ModuleCat.epi_iff_surjective _).mp hepiR
    intro x
    obtain ⟨u, hu⟩ := hsurj x
    let z : Y.obj.right := (biprod.fst : Y.obj.right.obj ⊞ W.obj.right.obj ⟶ Y.obj.right.obj).hom u
    let y : W.obj.right := (biprod.snd : Y.obj.right.obj ⊞ W.obj.right.obj ⟶ W.obj.right.obj).hom u
    have hsplit : (pushout.inl φ.hom θ.hom).right.hom.hom z +
        (pushout.inr φ.hom θ.hom).right.hom.hom y = x := by
      have htot := congrArg (fun k : Y.obj.right.obj ⊞ W.obj.right.obj ⟶ Q₀.right.obj ↦ k.hom u)
        (show biprod.fst ≫ (pushout.inl φ.hom θ.hom).right.hom +
            biprod.snd ≫ (pushout.inr φ.hom θ.hom).right.hom =
            biprod.desc (pushout.inl φ.hom θ.hom).right.hom
              (pushout.inr φ.hom θ.hom).right.hom by
          apply biprod.hom_ext' <;> simp)
      exact htot.trans hu
    obtain ⟨t', ht'⟩ := Y.property.2.2.2 z
    obtain ⟨t, ht⟩ := W.property.2.2.2 y
    refine ⟨(pushout.inl φ.hom θ.hom).left.hom.hom t' +
        (pushout.inr φ.hom θ.hom).left.hom.hom t, ?_⟩
    rw [map_add]
    have h1 : Q₀.hom.hom.hom ((pushout.inl φ.hom θ.hom).left.hom.hom t') =
        (pushout.inl φ.hom θ.hom).right.hom.hom (Y.obj.hom.hom.hom t') :=
      congrArg (fun k : Y.obj.left ⟶ Q₀.right ↦ k.hom.hom t') (pushout.inl φ.hom θ.hom).w
    have h2 : Q₀.hom.hom.hom ((pushout.inr φ.hom θ.hom).left.hom.hom t) =
        (pushout.inr φ.hom θ.hom).right.hom.hom (W.obj.hom.hom.hom t) :=
      congrArg (fun k : W.obj.left ⟶ Q₀.right ↦ k.hom.hom t) (pushout.inr φ.hom θ.hom).w
    rw [h1, h2, ht', ht, map_smul, map_smul, ← smul_add, hsplit]
  have hQmem : isMonGorensteinProjective S ω Q₀ := ⟨hmQ, hGQ, hPQ, hωQ⟩
  refine ⟨⟨Q₀, hQmem⟩, ObjectProperty.homMk (pushout.inl φ.hom θ.hom),
    ObjectProperty.homMk (pushout.inr φ.hom θ.hom),
    CategoryTheory.IsPushout.of_map_of_faithful (isMonGorensteinProjective S ω).ι sqC,
    (ConflationClass.isInflation_iff _ _).mpr ⟨L,
      ObjectProperty.homMk (cobaseChangeπ
        ((ShortComplex.mk φ β hφβ).map (isMonGorensteinProjective S ω).ι) sqC),
      ObjectProperty.hom_ext _ (inr_cobaseChangeπ _ sqC), hconf⟩⟩

/-- The pullback in `Arrow (FGModuleCat.{u} S)` of a deflation `φ : X ⟶ Y` along any morphism
`θ : W ⟶ Y` in $\mathrm{Mon}(\omega, \mathcal{G})$ lies in $\mathrm{Mon}(\omega, \mathcal{G})$,
and its base-changed arrow `Q ⟶ W` is again a deflation in $\mathrm{Mon}(\omega, \mathcal{G})$.

The pullback `Q₀` sits in a short exact sequence `0 ⟶ Q₀ ⟶ X ⊞ W ⟶ Y ⟶ 0` in
`Arrow (FGModuleCat.{u} S)` (since `φ` is an epimorphism), so `Q₀ ∈ Mon(ω, G)` follows immediately
from `isMonGorensteinProjective_biprod` and `isMonGorensteinProjective_X₁_of_shortExact`. -/
theorem exists_isPullback_of_isDeflation
    {X Y W : MonGorensteinProjectiveCat S ω}
    {φ : X ⟶ Y} (hφ : (conflationClass S ω).IsDeflation φ) (θ : W ⟶ Y) :
    ∃ (Q : MonGorensteinProjectiveCat S ω) (v : Q ⟶ X) (w : Q ⟶ W),
      CategoryTheory.IsPullback v w φ θ ∧ (conflationClass S ω).IsDeflation w := by
  obtain ⟨K, i, hiφ, hS⟩ := (ConflationClass.isDeflation_iff _ _).mp hφ
  let E_amb := ExactStructure.abelian (Arrow (FGModuleCat.{u} S))
  have hS' : E_amb.Conflation ((ShortComplex.mk i φ hiφ).map (isMonGorensteinProjective S ω).ι) :=
    (ExactStructure.abelian_conflation _).mpr hS
  have sqC : CategoryTheory.IsPullback (pullback.fst φ.hom θ.hom) (pullback.snd φ.hom θ.hom)
      φ.hom θ.hom :=
    CategoryTheory.IsPullback.of_hasPullback φ.hom θ.hom
  have hconf : (baseChange ((ShortComplex.mk i φ hiφ).map (isMonGorensteinProjective S ω).ι)
      sqC).ShortExact :=
    (ExactStructure.abelian_conflation _).mp (E_amb.conflation_baseChange hS' sqC)
  rw [baseChange_def] at hconf
  -- `Q₀ = pullback φ.hom θ.hom` is the kernel of the epimorphism `(φ.hom, -θ.hom) : X ⊞ W ⟶ Y`.
  have hpbSq : sqC.toCommSq.shortComplex'.ShortExact :=
    (ExactStructure.abelian_conflation _).mp
      (E_amb.conflation_shortComplex'_of_isPullback_of_isDeflation (E_amb.isDeflation_g hS') sqC)
  have hQmem : isMonGorensteinProjective S ω (pullback φ.hom θ.hom) :=
    isMonGorensteinProjective_X₁_of_shortExact hpbSq
      (isMonGorensteinProjective_biprod X.property W.property) Y.property
  refine ⟨⟨pullback φ.hom θ.hom, hQmem⟩,
    ObjectProperty.homMk (pullback.fst φ.hom θ.hom),
    ObjectProperty.homMk (pullback.snd φ.hom θ.hom),
    CategoryTheory.IsPullback.of_map_of_faithful (isMonGorensteinProjective S ω).ι sqC,
    (ConflationClass.isDeflation_iff _ _).mpr ⟨K,
      ObjectProperty.homMk (baseChangeι
        ((ShortComplex.mk i φ hiφ).map (isMonGorensteinProjective S ω).ι) sqC),
      ObjectProperty.hom_ext _ (baseChangeι_snd _ sqC), hconf⟩⟩

variable (S ω) in
open ZeroObject in
/-- $\mathrm{Mon}(\omega, \mathcal{G})$ is a Quillen exact category (`TauCeti.ExactStructure`),
whose conflations are the short complexes in $\mathrm{Mon}(\omega, \mathcal{G})$ that are short
exact in `Arrow (FGModuleCat.{u} S)`. -/
noncomputable def exactStructure : ExactStructure (MonGorensteinProjectiveCat S ω) where
  toConflationClass := conflationClass S ω
  isInflation_id X := by
    refine (ConflationClass.isInflation_iff _ _).mpr ⟨0, 0, by simp, ?_⟩
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero
      (S := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp))
      inferInstance (isZero_zero _)).map (isMonGorensteinProjective S ω).ι |>.shortExact
  isDeflation_id X := by
    refine (ConflationClass.isDeflation_iff _ _).mpr ⟨0, 0, by simp, ?_⟩
    exact (ShortComplex.Splitting.ofIsZeroOfIsIso
      (S := ShortComplex.mk (0 : (0 : MonGorensteinProjectiveCat S ω) ⟶ X) (𝟙 X) (by simp))
      (isZero_zero _) inferInstance).map (isMonGorensteinProjective S ω).ι |>.shortExact
  isInflation_comp := isInflation_comp_monGorensteinProjective
  isDeflation_comp := isDeflation_comp_monGorensteinProjective
  hasPushouts_inflations := ⟨fun {_ _ _ _} g hf ↦
    let ⟨_, _, _, sq, _⟩ := exists_isPushout_of_isInflation hf g
    sq.hasPushout⟩
  isStableUnderCobaseChange_inflations := ⟨fun {_ _ _ _ _ g _ _} sq hf ↦ by
    obtain ⟨_, _, w, sq₀, hw⟩ := exists_isPushout_of_isInflation hf g
    rw [← sq₀.inr_isoIsPushout_hom _ _ sq.flip]
    exact ((conflationClass S ω).inflations.cancel_right_of_respectsIso w
      (sq₀.isoIsPushout _ _ sq.flip).hom).mpr hw⟩
  hasPullbacks_deflations := ⟨fun {_ _ _ _} g hf ↦
    let ⟨_, _, _, sq, _⟩ := exists_isPullback_of_isDeflation hf g
    sq.hasPullback⟩
  isStableUnderBaseChange_deflations := ⟨fun {_ _ _ _ f _ _ _} sq hg ↦ by
    obtain ⟨_, _, w, sq₀, hw⟩ := exists_isPullback_of_isDeflation hg f
    rw [← sq₀.isoIsPullback_inv_snd _ _ sq]
    exact ((conflationClass S ω).deflations.cancel_left_of_respectsIso
      (sq₀.isoIsPullback _ _ sq).inv w).mpr hw⟩

/-- Conflations of `exactStructure S ω` are exactly the short complexes in
$\mathrm{Mon}(\omega, \mathcal{G})$ that are short exact in `Arrow (FGModuleCat.{u} S)`. -/
@[simp, grind =]
theorem exactStructure_conflation_iff (T : ShortComplex (MonGorensteinProjectiveCat S ω)) :
    (exactStructure S ω).Conflation T ↔
      (T.map (isMonGorensteinProjective S ω).ι).ShortExact := Iff.rfl

/-- A short complex in $\mathrm{Mon}(\omega, \mathcal{G})$ is a conflation iff both its source and
target short complexes in `FGModuleCat.{u} S` are short exact. -/
theorem exactStructure_conflation_iff_left_right
    (T : ShortComplex (MonGorensteinProjectiveCat S ω)) :
    (exactStructure S ω).Conflation T ↔
      (T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc)).ShortExact ∧
        (T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.rightFunc)).ShortExact := by
  rw [exactStructure_conflation_iff, ArrowAbelian.shortExact_iff, ShortComplex.map_comp,
    ShortComplex.map_comp]

/-- A morphism `φ : X ⟶ Y` in $\mathrm{Mon}(\omega, \mathcal{G})$ is a deflation iff its image in
`Arrow (FGModuleCat.{u} S)` is an epimorphism. -/
theorem exactStructure_isDeflation_iff {X Y : MonGorensteinProjectiveCat S ω} (φ : X ⟶ Y) :
    (exactStructure S ω).IsDeflation φ ↔ Epi φ.hom := by
  constructor
  · intro hφ
    obtain ⟨K, i, hiφ, hT⟩ := (ConflationClass.isDeflation_iff _ _).mp hφ
    exact hT.epi_g
  · intro hepi
    have hK_se : (ShortComplex.mk (kernel.ι φ.hom) φ.hom (kernel.condition φ.hom)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel φ.hom) inferInstance hepi
    have hKmem : isMonGorensteinProjective S ω (kernel φ.hom) :=
      isMonGorensteinProjective_X₁_of_shortExact hK_se X.property Y.property
    refine (ConflationClass.isDeflation_iff _ _).mpr
      ⟨⟨kernel φ.hom, hKmem⟩, ObjectProperty.homMk (kernel.ι φ.hom),
        ObjectProperty.hom_ext _ (kernel.condition φ.hom), hK_se⟩

end ExactCategory

/-! ### 6. Extension Closure and Exact Structure of `Mon(ω, P)` -/

section MonProjectiveExact

variable {S : Type u} [CommRing S] {ω : S}

variable (S ω) in
/-- The object property on `MonGorensteinProjectiveCat S ω` picking out
$\mathrm{Mon}(\omega, \mathcal{P})$ (objects whose source module is projective). -/
def isMonProjectiveInG : ObjectProperty (MonGorensteinProjectiveCat S ω) :=
  fun X ↦ Module.Projective S X.obj.left

/-- Definitional characterization of `isMonProjectiveInG`. -/
@[simp, grind =]
theorem isMonProjectiveInG_iff (X : MonGorensteinProjectiveCat S ω) :
    isMonProjectiveInG S ω X ↔ Module.Projective S X.obj.left := Iff.rfl

/-- `isMonProjectiveInG S ω` is closed under isomorphisms. -/
instance : (isMonProjectiveInG S ω).IsClosedUnderIsomorphisms where
  of_iso e hX :=
    @Module.Projective.of_equiv' S _ _ _ _ _ _ _ hX
      (FGModuleCat.isoToLinearEquiv (Arrow.leftFunc.mapIso
        ((isMonGorensteinProjective S ω).ι.mapIso e)))

variable [IsNoetherianRing S]

/-- `isMonProjectiveInG S ω` contains a zero object. -/
instance : (isMonProjectiveInG S ω).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ, hZmem⟩ := (isMonProjective S ω).exists_prop_of_containsZero
    refine ⟨⟨Z, isMonProjective_le_isMonGorensteinProjective Z hZmem⟩, ?_, hZmem.2.1⟩
    rw [IsZero.iff_id_eq_zero] at hZ ⊢
    exact ObjectProperty.hom_ext _ hZ

/-- $\mathrm{Mon}(\omega, \mathcal{P})$ is an extension-closed subcategory of the exact category
$\mathrm{Mon}(\omega, \mathcal{G})$. -/
theorem isExtensionClosed_isMonProjectiveInG :
    (exactStructure S ω).IsExtensionClosed (isMonProjectiveInG S ω) where
  prop_X₂ {T} hT h₁ h₃ := by
    let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
    have hL : ((T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc)).map F).ShortExact :=
      ((exactStructure_conflation_iff_left_right T).mp hT).1.map_of_exact F
    exact moduleProjective_X₂_of_shortExact hL h₁ h₃

/-- `isMonProjectiveInG S ω` is closed under binary products. -/
instance : (isMonProjectiveInG S ω).IsClosedUnderBinaryProducts :=
  isExtensionClosed_isMonProjectiveInG.isClosedUnderBinaryProducts

variable (S ω) in
/-- The Quillen exact structure on `(isMonProjectiveInG S ω).FullSubcategory` inherited from
$\mathrm{Mon}(\omega, \mathcal{G})$ by extension closure. -/
noncomputable def projectiveSubExactStructure :
    ExactStructure (isMonProjectiveInG S ω).FullSubcategory :=
  (exactStructure S ω).fullSubcategory (isMonProjectiveInG S ω) isExtensionClosed_isMonProjectiveInG

/-- Equivalence between `(isMonProjectiveInG S ω).FullSubcategory` and `MonProjectiveCat S ω`. -/
def monProjectiveSubEquiv :
    (isMonProjectiveInG S ω).FullSubcategory ≌ MonProjectiveCat S ω where
  functor :=
    { obj X := ⟨X.obj.obj, X.obj.property.1, X.property, X.obj.property.2.2.1,
        X.obj.property.2.2.2⟩
      map f := ObjectProperty.homMk f.hom.hom }
  inverse :=
    { obj X := ⟨⟨X.obj, isMonProjective_le_isMonGorensteinProjective X.obj X.property⟩,
        X.property.2.1⟩
      map f := ObjectProperty.homMk (ObjectProperty.homMk f.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The forward functor of `monProjectiveSubEquiv` is additive. -/
instance : (monProjectiveSubEquiv (S := S) (ω := ω)).functor.Additive where

/-- The inverse functor of `monProjectiveSubEquiv` is additive. -/
instance : (monProjectiveSubEquiv (S := S) (ω := ω)).inverse.Additive where

variable (S ω) in
/-- The Quillen exact structure on $\mathrm{Mon}(\omega, \mathcal{P})$, transported from the
extension-closed full subcategory of $\mathrm{Mon}(\omega, \mathcal{G})$. Its conflations are the
short complexes in $\mathrm{Mon}(\omega, \mathcal{P})$ that are short exact in
`Arrow (FGModuleCat.{u} S)`. -/
noncomputable def projectiveExactStructure : ExactStructure (MonProjectiveCat S ω) :=
  (projectiveSubExactStructure S ω).transport (monProjectiveSubEquiv (S := S) (ω := ω))

/-- Conflations of `projectiveExactStructure S ω` are exactly the short complexes in
$\mathrm{Mon}(\omega, \mathcal{P})$ that are short exact in `Arrow (FGModuleCat.{u} S)`. -/
@[simp, grind =]
theorem projectiveExactStructure_conflation_iff (T : ShortComplex (MonProjectiveCat S ω)) :
    (projectiveExactStructure S ω).Conflation T ↔
      (T.map (isMonProjective S ω).ι).ShortExact := by
  rw [projectiveExactStructure, ExactStructure.transport_conflation_iff,
    projectiveSubExactStructure, ExactStructure.fullSubcategory_conflation_iff,
    exactStructure_conflation_iff]
  rfl

/-- The inclusion functor $i : \mathrm{Mon}(\omega, \mathcal{P}) \hookrightarrow
\mathrm{Mon}(\omega, \mathcal{G})$ is conflation-exact. -/
theorem isConflationExact_monProjectiveToMonGorensteinProjective :
    (projectiveExactStructure S ω).IsConflationExact (exactStructure S ω)
      (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)) where
  map_conflation {T} hT := by
    rw [projectiveExactStructure_conflation_iff] at hT
    rw [exactStructure_conflation_iff]
    exact hT

end MonProjectiveExact

/-! ### 7. Non-Extension-Closure Counterexample in `Mor(S)` and Non-Vacuity Witness -/

section ExampleAndWitnesses

/-- Over the 1-dimensional commutative Gorenstein local ring $S = \mathbb{Z}_{(2)}$ with
non-zerodivisor $\omega = 2 \in \mathfrak{n}$, the subcategory $\mathrm{Mon}(2, \mathcal{G})$ is
**not** extension-closed in $\mathsf{Mor}(S) = \mathrm{Arrow}(\mathrm{FGModuleCat}\,S)$: the
horseshoe extension
$$0 \longrightarrow (S \xrightarrow{\cdot 2} S) \xrightarrow{\mathrm{inl}}
(S \oplus S \xrightarrow{g} S \oplus S) \xrightarrow{\mathrm{snd}}
(S \xrightarrow{\cdot 2} S) \longrightarrow 0$$
with $g(a, b) = (2a + b, 2b)$ has outer terms in $\mathrm{Mon}(2, \mathcal{P}) \subseteq
\mathrm{Mon}(2, \mathcal{G})$, whereas its middle term has cokernel $S/(4)$ which is not
annihilated by $2$. -/
theorem not_isExtensionClosed_isMonGorensteinProjective_intLocTwo :
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let ω : R := algebraMap ℤ R 2
    ¬ (ExactStructure.abelian (Arrow (FGModuleCat.{0} R))).IsExtensionClosed
        (isMonGorensteinProjective R ω) := by
  intro R ω hExt
  have hDom : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hinj := FaithfulSMul.algebraMap_injective ℤ R
    exact (by decide : (2 : ℤ) ≠ 0) (hinj (h0.trans (map_zero _).symm))
  have hω_not_unit : ¬ IsUnit ω := by
    have hmem : ω ∈ IsLocalRing.maximalIdeal R := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))
    exact (IsLocalRing.mem_maximalIdeal ω).mp hmem
  let M : FGModuleCat.{0} R := FGModuleCat.of R R
  let M2 : FGModuleCat.{0} R := FGModuleCat.of R (R × R)
  -- Outer object `X = (R --·ω--> R)` in `Mon(ω, P) ⊆ Mon(ω, G)`.
  let mulω : R →ₗ[R] R := LinearMap.lsmul R R ω
  have hmulω_inj : Function.Injective mulω := mul_right_injective₀ hω_ne
  let fX : M ⟶ M := FGModuleCat.ofHom mulω
  have hfX_mono : Mono fX :=
    (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective (ModuleCat.ofHom mulω)).mpr hmulω_inj)
  have hG : IsGorensteinProjective R M.obj := TauCeti.isGorensteinProjective_of_projective M.obj
  have hPR : Module.Projective R M := inferInstanceAs (Module.Projective R R)
  have hXmem : isMonGorensteinProjective R ω (Arrow.mk fX) :=
    ⟨hfX_mono, hG, hPR, fun p ↦ ⟨p, rfl⟩⟩
  -- Middle object `Y = (R × R --g--> R × R)` with `g(a, b) = (ω * a + b, ω * b)`.
  let gLin : (R × R) →ₗ[R] (R × R) :=
    { toFun := fun p ↦ (ω * p.1 + p.2, ω * p.2)
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring
      map_smul' := fun r p ↦ by ext <;> dsimp <;> ring }
  let fY : M2 ⟶ M2 := FGModuleCat.ofHom gLin
  -- Horizontal maps `inl : R → R × R`, `snd : R × R → R` on both left and right.
  let inlFG : M ⟶ M2 := FGModuleCat.ofHom (LinearMap.inl R R R)
  let sndFG : M2 ⟶ M := FGModuleCat.ofHom (LinearMap.snd R R R)
  let iArr : Arrow.mk fX ⟶ Arrow.mk fY := Arrow.homMk inlFG inlFG (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (a : R)
    change (ω * a + 0, ω * 0) = (ω * a, 0)
    simp)
  let pArr : Arrow.mk fY ⟶ Arrow.mk fX := Arrow.homMk sndFG sndFG (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ⟨a, b⟩
    rfl)
  have hip : iArr ≫ pArr = 0 := by
    apply Arrow.hom_ext <;>
    · apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl
  -- Exactness of `0 ⟶ R --inl--> R × R --snd--> R ⟶ 0` in `FGModuleCat R` (split sequence).
  let fstFG : M2 ⟶ M := FGModuleCat.ofHom (LinearMap.fst R R R)
  let inrFG : M ⟶ M2 := FGModuleCat.ofHom (LinearMap.inr R R R)
  have hcompFG : inlFG ≫ sndFG = 0 := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
  let spFG : (ShortComplex.mk inlFG sndFG hcompFG).Splitting :=
    { r := fstFG
      s := inrFG
      f_r := by
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
      s_g := by
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
      id := by
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro ⟨a, b⟩
        change (a, 0) + (0, b) = (a, b)
        ext <;> simp }
  have hFGSE : (ShortComplex.mk inlFG sndFG hcompFG).ShortExact := spFG.shortExact
  have hArrSE : (ShortComplex.mk iArr pArr hip).ShortExact :=
    (ArrowAbelian.shortExact_iff _).mpr ⟨hFGSE, hFGSE⟩
  have hYmem : isMonGorensteinProjective R ω (Arrow.mk fY) :=
    hExt.prop_X₂ ((ExactStructure.abelian_conflation _).mpr hArrSE) hXmem hXmem
  -- Contradiction: `ω • (0, 1) = (0, ω)` must lie in `Im(gLin)`, forcing `ω` to be a unit!
  obtain ⟨⟨a', b'⟩, hab'⟩ := hYmem.2.2.2 (0, 1)
  have hab'' : (ω * a' + b', ω * b') = (0, ω) := by
    change (ω * a' + b', ω * b') = (ω * 0, ω * 1) at hab'
    simpa using hab'
  have h1' : ω * a' + b' = 0 := congrArg Prod.fst hab''
  have h2' : ω * b' = ω := congrArg Prod.snd hab''
  have hb'1 : b' = 1 := mul_left_cancel₀ hω_ne (h2'.trans (mul_one ω).symm)
  rw [hb'1] at h1'
  have hunit : IsUnit ω := IsUnit.of_mul_eq_one (-a') (by linear_combination -h1')
  exact hω_not_unit hunit

/-- Non-vacuity witness: over $S = \mathbb{Z}_{(2)}$ with non-zerodivisor $\omega = 2$,
multiplication by `2` on `ℤ_{(2)}` defines a genuine nontrivial non-isomorphic object of
$\mathrm{Mon}(2, \mathcal{P}) \subseteq \mathrm{Mon}(2, \mathcal{G})$. -/
theorem nonempty_monProjective_intLocTwo :
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let ω : R := algebraMap ℤ R 2
    ∃ X : MonProjectiveCat R ω,
      ¬ IsZero X.obj.left ∧ ¬ IsZero X.obj.right ∧ ¬ IsIso X.obj.hom := by
  intro R ω
  have hDom : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hinj := FaithfulSMul.algebraMap_injective ℤ R
    exact (by decide : (2 : ℤ) ≠ 0) (hinj (h0.trans (map_zero _).symm))
  have hω_not_unit : ¬ IsUnit ω := by
    have hmem : ω ∈ IsLocalRing.maximalIdeal R := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))
    exact (IsLocalRing.mem_maximalIdeal ω).mp hmem
  let M : FGModuleCat.{0} R := FGModuleCat.of R R
  let mulω : R →ₗ[R] R := LinearMap.lsmul R R ω
  let f : M ⟶ M := FGModuleCat.ofHom mulω
  have hmono : Mono f :=
    (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective (ModuleCat.ofHom mulω)).mpr (mul_right_injective₀ hω_ne))
  refine ⟨mkMonProjective f inferInstance inferInstance (fun p ↦ ⟨p, rfl⟩), ?_, ?_, ?_⟩
  · intro hz
    have hsub : Subsingleton R :=
      ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map_isZero hz)
    exact zero_ne_one (Subsingleton.elim (0 : R) 1)
  · intro hz
    have hsub : Subsingleton R :=
      ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map_isZero hz)
    exact zero_ne_one (Subsingleton.elim (0 : R) 1)
  · intro hiso
    have : IsIso f := hiso
    have hmapiso : IsIso ((forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map f) := inferInstance
    have hepi : Epi (ModuleCat.ofHom mulω) := by
      change Epi ((forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map f)
      infer_instance
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom mulω)).mp hepi 1
    exact hω_not_unit (IsUnit.of_mul_eq_one u hu)

end ExampleAndWitnesses

end Papers.arxiv_2405_16514
