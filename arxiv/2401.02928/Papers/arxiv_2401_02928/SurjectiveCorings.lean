module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Positselski, "The categories of
   corings and coalgebras over a ring are locally countably presentable", arXiv:2401.02928,
   https://arxiv.org/abs/2401.02928, DOI: https://doi.org/10.1007/s10474-025-01538-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Presentable.ModuleCat
public import PaperLib.CategoryTheory.Presentable.Pseudopullback
public import PaperLib.RingTheory.Coherent.CardinalPresentability
public import Papers.arxiv_2401_02928.Corings
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.Preliminaries

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Countably Noetherian Rings and Corings with Surjective Counit (Section 7, Part 1)

Formalizes the first half of Section 7 (*Corings with Flat Kernel*) of Leonid Positselski's
*The categories of corings and coalgebras over a ring are locally countably presentable*
(`arXiv:2401.02928`):

1. **Morphisms and epimorphisms of modules** (Propositions 7.1 and 7.2): `morphisms_of_modules`,
   `morphisms_of_modules_iff_module`, `epimorphisms_of_modules`, and
   `epimorphisms_of_modules_iff_module`.
2. **Countably Noetherian rings**: `IsLeftCountablyNoetherianRing`,
   `IsRightCountablyNoetherianRing`, `isLeftCountablyNoetherianRing_iff_isCardinalCoherent`,
   `isLeftCountablyNoetherianRing_iff_forall_submodule`,
   `IsLeftCountablyNoetherianRing.isCardinalGenerated_iff_isCardinalPresentable`,
   `isLeftCountablyNoetherianRing_of_isNoetherianRing`, `envelopingRingEquivOp`,
   `isLeftCountablyNoetherianRing_enveloping_iff_op`, `regEnvelopingMod_isCardinalPresentable`,
   and `regCoringEnvelopingMod_isCardinalPresentable`.
3. **Corings with surjective counit** (Theorem 7.3(a)): `isSurjectiveCoringProp`,
   `SurjectiveCoringCat`, `surjectiveCorings_hasColimitsOfShape`, `surjectiveCorings_no_initial`,
   `corings_with_surjective_counit_accessible_theorem`, and
   `surjectiveCorings_isCardinalPresentable_iff_module`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 7
(`arXiv:2401.02928`):
- `\label{morphisms-of-modules}` (Proposition 7.1): `morphisms_of_modules`.
- `\label{epimorphisms-of-modules}` (Proposition 7.2): `epimorphisms_of_modules`.
- `\label{corings-with-flat-kernel-accessible-theorem}` (Theorem 7.3(a)):
  `corings_with_surjective_counit_accessible_theorem`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe w' w u

/-! ### 1. Morphisms and Epimorphisms of Modules (Propositions 7.1 and 7.2) -/

section ModuleArrows

/-- **Proposition 7.1** (`\label{morphisms-of-modules}`): For any associative unital ring
`S : Type u` and any regular cardinal `κ : Cardinal.{u}`, the category `Arrow (ModuleCat.{u} S)`
of morphisms of left `S`-modules is locally `κ`-presentable, and an arrow `f` is `κ`-presentable
iff both `f.left` and `f.right` are `κ`-presentable in `ModuleCat.{u} S`. -/
theorem morphisms_of_modules (S : Type u) [Ring S] (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (Arrow (ModuleCat.{u} S)) κ ∧
      ∀ f : Arrow (ModuleCat.{u} S),
        IsCardinalPresentable.{u} f κ ↔
          IsCardinalPresentable.{u} f.left κ ∧ IsCardinalPresentable.{u} f.right κ :=
  ⟨ModuleCat.Arrow.isCardinalLocallyPresentable S κ,
    fun f ↦ ModuleCat.Arrow.isCardinalPresentable_iff f κ⟩

/-- Algebraic characterization of `κ`-presentable morphisms of left `S`-modules. -/
theorem morphisms_of_modules_iff_module {S : Type u} [Ring S] (f : Arrow (ModuleCat.{u} S))
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      Module.IsCardinalPresentable S f.left κ ∧ Module.IsCardinalPresentable S f.right κ :=
  ModuleCat.Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable f κ

/-- **Proposition 7.2** (`\label{epimorphisms-of-modules}`): For any associative unital ring
`S : Type u` and any regular cardinal `κ : Cardinal.{u}`, the category `ModuleCat.EpiArrow S` of
epimorphisms of left `S`-modules is locally `κ`-presentable, and an epimorphism `f` is
`κ`-presentable iff both `f.obj.left` and `f.obj.right` are `κ`-presentable in
`ModuleCat.{u} S`. -/
theorem epimorphisms_of_modules (S : Type u) [Ring S] (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (ModuleCat.EpiArrow S) κ ∧
      ∀ f : ModuleCat.EpiArrow S,
        IsCardinalPresentable.{u} f κ ↔
          IsCardinalPresentable.{u} f.obj.left κ ∧ IsCardinalPresentable.{u} f.obj.right κ :=
  ⟨ModuleCat.EpiArrow.instIsCardinalLocallyPresentable S κ,
    fun f ↦ ModuleCat.EpiArrow.isCardinalPresentable_iff f κ⟩

/-- Algebraic characterization of `κ`-presentable epimorphisms of left `S`-modules. -/
theorem epimorphisms_of_modules_iff_module {S : Type u} [Ring S] (f : ModuleCat.EpiArrow S)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      Module.IsCardinalPresentable S f.obj.left κ ∧
        Module.IsCardinalPresentable S f.obj.right κ :=
  ModuleCat.EpiArrow.isCardinalPresentable_iff_moduleIsCardinalPresentable f κ

end ModuleArrows

/-! ### 2. Countably Noetherian Rings and Regular Enveloping Modules -/

section CountablyNoetherian

/-- A ring `S` is left countably Noetherian if every left ideal `I : Ideal S` is `< ℵ₁`-generated
(countably generated). -/
@[expose]
def IsLeftCountablyNoetherianRing (S : Type u) [Ring S] : Prop :=
  ∀ I : Ideal S, Module.IsCardinalGenerated S I alephOne.{u}

/-- Definitional expansion of `IsLeftCountablyNoetherianRing`. -/
theorem isLeftCountablyNoetherianRing_def (S : Type u) [Ring S] :
    IsLeftCountablyNoetherianRing S =
      ∀ I : Ideal S, Module.IsCardinalGenerated S I alephOne.{u} := rfl

/-- Logical characterization of `IsLeftCountablyNoetherianRing`. -/
@[simp]
theorem isLeftCountablyNoetherianRing_iff (S : Type u) [Ring S] :
    IsLeftCountablyNoetherianRing S ↔
      ∀ I : Ideal S, Module.IsCardinalGenerated S I alephOne.{u} := Iff.rfl

/-- A ring `S` is right countably Noetherian if its opposite ring `Sᵐᵒᵖ` is left countably
Noetherian. -/
@[expose]
def IsRightCountablyNoetherianRing (S : Type u) [Ring S] : Prop :=
  IsLeftCountablyNoetherianRing Sᵐᵒᵖ

/-- Definitional expansion of `IsRightCountablyNoetherianRing`. -/
theorem isRightCountablyNoetherianRing_def (S : Type u) [Ring S] :
    IsRightCountablyNoetherianRing S = IsLeftCountablyNoetherianRing Sᵐᵒᵖ := rfl

/-- Logical characterization of `IsRightCountablyNoetherianRing`. -/
@[simp]
theorem isRightCountablyNoetherianRing_iff (S : Type u) [Ring S] :
    IsRightCountablyNoetherianRing S ↔ IsLeftCountablyNoetherianRing Sᵐᵒᵖ := Iff.rfl

/-- Left countable Noetherianity of `S : Type u` coincides with `Ring.IsCardinalCoherent S ℵ₁`.
-/
theorem isLeftCountablyNoetherianRing_iff_isCardinalCoherent (S : Type u) [Ring S] :
    IsLeftCountablyNoetherianRing S ↔ Ring.IsCardinalCoherent S alephOne.{u} :=
  (Ring.isCardinalCoherent_iff_forall_ideal fact_isRegular_alephOne.out).symm

/-- A ring `S` is left countably Noetherian iff every submodule of every countably generated left
`S`-module is countably generated. -/
theorem isLeftCountablyNoetherianRing_iff_forall_submodule (S : Type u) [Ring S] :
    IsLeftCountablyNoetherianRing S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module S M],
        Module.IsCardinalGenerated S M alephOne.{u} →
          ∀ (K : Submodule S M), Module.IsCardinalGenerated S K alephOne.{u} := by
  constructor
  · intro hS M _ _ hM K
    rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hM with ⟨A, hA, f, hf⟩
    have hKpre : Module.IsCardinalGenerated S (K.comap f) alephOne.{u} :=
      Submodule.isCardinalGenerated_finsupp_of_forall_ideal fact_isRegular_alephOne.out hA hS _
    let φ : K.comap f →ₗ[S] K :=
      { toFun := fun x ↦ ⟨f x.1, x.2⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun r x ↦ by ext; simp }
    exact hKpre.of_surjective φ fun ⟨y, hy⟩ ↦ by obtain ⟨x, rfl⟩ := hf y; exact ⟨⟨x, hy⟩, rfl⟩
  · intro hSub I
    exact hSub S
      (Module.isCardinalGenerated_self (Cardinal.one_lt_aleph0.trans aleph0_lt_alephOne)) I

/-- Over a left countably Noetherian ring `S`, a left `S`-module is `< ℵ₁`-generated iff it is
`< ℵ₁`-presentable. -/
theorem IsLeftCountablyNoetherianRing.isCardinalGenerated_iff_isCardinalPresentable
    {S : Type u} [Ring S] (hS : IsLeftCountablyNoetherianRing S)
    {M : Type u} [AddCommGroup M] [Module S M] :
    Module.IsCardinalGenerated S M alephOne.{u} ↔ Module.IsCardinalPresentable S M alephOne.{u} :=
  ⟨fun hM ↦ (isLeftCountablyNoetherianRing_iff_isCardinalCoherent S).mp hS M hM,
    Module.IsCardinalPresentable.isCardinalGenerated⟩

/-- Every left Noetherian ring is left countably Noetherian. -/
theorem isLeftCountablyNoetherianRing_of_isNoetherianRing (S : Type u) [Ring S]
    [IsNoetherianRing S] : IsLeftCountablyNoetherianRing S :=
  (isLeftCountablyNoetherianRing_iff_isCardinalCoherent S).mpr
    (Ring.isCardinalCoherent_of_isNoetherianRing fact_isRegular_alephOne.out)

/-- Left countable Noetherianity is preserved under ring isomorphisms. -/
theorem isLeftCountablyNoetherianRing_congr {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) :
    IsLeftCountablyNoetherianRing S₁ ↔ IsLeftCountablyNoetherianRing S₂ := by
  suffices h : ∀ {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* B),
      IsLeftCountablyNoetherianRing A → IsLeftCountablyNoetherianRing B from ⟨h e, h e.symm⟩
  intro A B _ _ φ hA I
  let J : Ideal A := I.comap φ.toRingHom
  rcases (Module.isCardinalGenerated_iff A J alephOne.{u}).mp (hA J) with ⟨s, hs, hspan⟩
  let ψ : J ≃+ I :=
    { toFun := fun x ↦ ⟨φ x.1, x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        change φ (φ.symm y.1) ∈ I
        rw [φ.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add φ x₁.1 x₂.1) }
  have hsmul : ∀ (a : A) (x : J), ψ (a • x) = φ a • ψ x :=
    fun a x ↦ Subtype.ext (by simp [ψ, smul_eq_mul, map_mul])
  refine ⟨ψ '' s, Cardinal.mk_image_le.trans_lt hs, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hmem : ψ.symm y ∈ Submodule.span A s := hspan.symm ▸ Submodule.mem_top
  rw [← ψ.apply_symm_apply y]
  refine Submodule.span_induction (fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩)
    (by simp) (fun a b _ _ iha ihb ↦ by rw [map_add]; exact Submodule.add_mem _ iha ihb)
    (fun r a _ iha ↦ by rw [hsmul]; exact Submodule.smul_mem _ (φ r) iha) hmem

/-- Canonical ring isomorphism between the enveloping algebra `R ⊗[k] Rᵐᵒᵖ` and its opposite
ring `(R ⊗[k] Rᵐᵒᵖ)ᵐᵒᵖ`, given on pure tensors by `r ⊗ₜ s ↦ op (s.unop ⊗ₜ op r)`. -/
noncomputable def envelopingRingEquivOp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (R ⊗[k] Rᵐᵒᵖ) ≃+* (R ⊗[k] Rᵐᵒᵖ)ᵐᵒᵖ :=
  (((Algebra.TensorProduct.congr (AlgEquiv.opOp (R := k) (A := R)) AlgEquiv.refl).trans
    (Algebra.TensorProduct.comm k Rᵐᵒᵖᵐᵒᵖ Rᵐᵒᵖ)).trans
    (Algebra.TensorProduct.opAlgEquiv k k R Rᵐᵒᵖ)).toRingEquiv

@[simp]
theorem envelopingRingEquivOp_tmul (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (r : R) (s : Rᵐᵒᵖ) :
    envelopingRingEquivOp k R (r ⊗ₜ[k] s) = op (s.unop ⊗ₜ[k] op r) := by
  simp [envelopingRingEquivOp]

/-- Because `R ⊗[k] Rᵐᵒᵖ` is isomorphic to its own opposite ring, left and right countable
Noetherianity are equivalent for `R ⊗[k] Rᵐᵒᵖ`. -/
theorem isLeftCountablyNoetherianRing_enveloping_iff_op (k R : Type u)
    [CommRing k] [Ring R] [Algebra k R] :
    IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ) ↔
      IsRightCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ) :=
  (isLeftCountablyNoetherianRing_congr (envelopingRingEquivOp k R)).trans
    (isRightCountablyNoetherianRing_iff (R ⊗[k] Rᵐᵒᵖ)).symm

private lemma regEnvelopingMod_isCardinalGenerated (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] :
    Module.IsCardinalGenerated (R ⊗[k] Rᵐᵒᵖ) (regEnvelopingMod k R) alephOne.{u} := by
  rw [Module.isCardinalGenerated_iff]
  let oneReg : regEnvelopingMod k R := (1 : R)
  refine ⟨{oneReg}, ?_, eq_top_iff.mpr fun r _ ↦ ?_⟩
  · simp
  · let rR : R := r
    have hr : (rR ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • oneReg = r := by
      change rR * ((1 : R) * (1 : Rᵐᵒᵖ).unop) = rR
      rw [MulOpposite.unop_one, mul_one, mul_one]
    exact hr ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Under the hypothesis that `R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian, the canonical regular
enveloping module `regEnvelopingMod k R` is `ℵ₁`-presentable in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`.
-/
theorem regEnvelopingMod_isCardinalPresentable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ)) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} (regEnvelopingMod k R) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hMod : Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ) (regEnvelopingMod k R) alephOne.{u} :=
    hS.isCardinalGenerated_iff_isCardinalPresentable.mp (regEnvelopingMod_isCardinalGenerated k R)
  exact (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u}).mpr hMod

/-- Under the hypothesis that `R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian, the regular
bimodule `(CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R)` is `ℵ₁`-presentable in
`ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem regCoringEnvelopingMod_isCardinalPresentable (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ)) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} ((CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R))
      alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have _ : IsCardinalPresentable.{u} (regEnvelopingMod k R) alephOne.{u} :=
    regEnvelopingMod_isCardinalPresentable k R hS
  exact isCardinalPresentable_of_iso (regEnvIso k R).symm alephOne.{u}

end CountablyNoetherian

/-! ### 3. Corings with Surjective Counit (Theorem 7.3(a)) -/

section SurjectiveCorings

/-- The object property on `CoringCat k R` selecting corings whose counit is an epimorphism
(equivalently, surjective) in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
@[expose]
def isSurjectiveCoringProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (CoringCat k R) :=
  fun C ↦ Epi (CoringCat.counitEnvHom C)

/-- Definitional expansion of `isSurjectiveCoringProp`. -/
theorem isSurjectiveCoringProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isSurjectiveCoringProp k R = fun C : CoringCat k R ↦ Epi (CoringCat.counitEnvHom C) := rfl

/-- Logical characterization of `isSurjectiveCoringProp`. -/
@[simp, grind =]
theorem isSurjectiveCoringProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isSurjectiveCoringProp k R C ↔ Epi (CoringCat.counitEnvHom C) := Iff.rfl

/-- Surjectivity characterization of `isSurjectiveCoringProp`. -/
theorem isSurjectiveCoringProp_iff_surjective (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isSurjectiveCoringProp k R C ↔ Function.Surjective (CoringCat.counitEnvHom C) :=
  (isSurjectiveCoringProp_iff k R C).trans (ModuleCat.epi_iff_surjective _)

instance instIsClosedUnderIsomorphismsIsSurjectiveCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isSurjectiveCoringProp k R).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC := by
    rw [isSurjectiveCoringProp_iff] at hC ⊢
    rw [← CoringCat.counitEnvHom_naturality e.inv]; infer_instance

instance instIsClosedUnderColimitsOfShapeIsSurjectiveCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (J : Type w) [Category.{w'} J] [Nonempty J] :
    (isSurjectiveCoringProp k R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro C ⟨p⟩; rw [isSurjectiveCoringProp_iff]
    let j₀ : J := Classical.arbitrary J
    have hj₀ : Epi (CoringCat.counitEnvHom (p.diag.obj j₀)) := p.prop_diag_obj j₀
    exact epi_of_epi_fac (CoringCat.counitEnvHom_naturality (p.ι.app j₀))

instance instIsClosedUnderCardinalFilteredColimitsIsSurjectiveCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (isSurjectiveCoringProp k R).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ :=
    have _ : Nonempty J := (isFiltered_of_isCardinalFiltered J κ).nonempty
    inferInstance

/-- The full subcategory $R_k\mathsf{-Corings}_{\mathsf{sur}}$ of `R`-corings over `k` with
surjective counits. -/
abbrev SurjectiveCoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isSurjectiveCoringProp k R).FullSubcategory

namespace SurjectiveCoringCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `SurjectiveCoringCat k R` from a coring with epimorphic counit. -/
@[expose]
def mk (C : CoringCat k R) (hC : Epi (CoringCat.counitEnvHom C)) : SurjectiveCoringCat k R :=
  ⟨C, (isSurjectiveCoringProp_iff k R C).mpr hC⟩

theorem mk_def (C : CoringCat k R) (hC : Epi (CoringCat.counitEnvHom C)) :
    SurjectiveCoringCat.mk C hC = ⟨C, (isSurjectiveCoringProp_iff k R C).mpr hC⟩ := rfl

@[simp]
theorem mk_obj (C : CoringCat k R) (hC : Epi (CoringCat.counitEnvHom C)) :
    (SurjectiveCoringCat.mk C hC).obj = C := rfl

/-- Every object of `SurjectiveCoringCat k R` has an epimorphic counit. -/
theorem epi_counit (C : SurjectiveCoringCat k R) : Epi (CoringCat.counitEnvHom C.obj) :=
  (isSurjectiveCoringProp_iff k R C.obj).mp C.property

/-- Every object of `SurjectiveCoringCat k R` has a surjective counit. -/
theorem surjective_counit (C : SurjectiveCoringCat k R) :
    Function.Surjective (CoringCat.counitEnvHom C.obj) :=
  (isSurjectiveCoringProp_iff_surjective k R C.obj).mp C.property

end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion functor
$R_k\mathsf{-Corings}_{\mathsf{sur}} \hookrightarrow R_k\mathsf{-Corings}$. -/
@[expose]
noncomputable def forgetToCoring : SurjectiveCoringCat k R ⥤ CoringCat k R :=
  (isSurjectiveCoringProp k R).ι

theorem forgetToCoring_def : forgetToCoring k R = (isSurjectiveCoringProp k R).ι := rfl

@[simp]
theorem forgetToCoring_obj (C : SurjectiveCoringCat k R) :
    (forgetToCoring k R).obj C = C.obj := rfl

@[simp]
theorem forgetToCoring_map {C D : SurjectiveCoringCat k R} (f : C ⟶ D) :
    (forgetToCoring k R).map f = f.hom := rfl

instance : (forgetToCoring k R).Full := ObjectProperty.full_ι _
instance : (forgetToCoring k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToCoring k R)

/-- The forgetful functor
$R_k\mathsf{-Corings}_{\mathsf{sur}} \to (R \otimes_k R^{\mathrm{op}})\mathsf{-Mod}$. -/
@[expose]
noncomputable def forgetToEnvelopingMod :
    SurjectiveCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R := rfl

@[simp]
theorem forgetToEnvelopingMod_obj (C : SurjectiveCoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (CoringCat.forgetToEnvelopingMod k R).obj C.obj := rfl

@[simp]
theorem forgetToEnvelopingMod_map {C D : SurjectiveCoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (CoringCat.forgetToEnvelopingMod k R).map f.hom := rfl

instance : (forgetToEnvelopingMod k R).Faithful :=
  Functor.Faithful.comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

end SurjectiveCoringCat

private noncomputable instance instCreatesColimitsOfShapeSurjectiveForget
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (J : Type u) [SmallCategory J] [Nonempty J] [HasColimitsOfShape J (CoringCat k R)] :
    CreatesColimitsOfShape J (SurjectiveCoringCat.forgetToCoring k R) :=
  inferInstanceAs (CreatesColimitsOfShape J (isSurjectiveCoringProp k R).ι)

/-- For every nonempty small category `J : Type u`, `SurjectiveCoringCat k R` admits colimits of
shape `J`, and both `SurjectiveCoringCat.forgetToCoring k R` and
`SurjectiveCoringCat.forgetToEnvelopingMod k R` preserve colimits of shape `J`. -/
theorem surjectiveCorings_hasColimitsOfShape (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (J : Type u) [SmallCategory J] [Nonempty J] :
    HasColimitsOfShape J (SurjectiveCoringCat k R) ∧
      PreservesColimitsOfShape J (SurjectiveCoringCat.forgetToCoring k R) ∧
      PreservesColimitsOfShape J (SurjectiveCoringCat.forgetToEnvelopingMod k R) := by
  have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := (corings_cocomplete k R).1
  have _ : PreservesColimitsOfSize.{u, u} (CoringCat.forgetToEnvelopingMod k R) :=
    (corings_cocomplete k R).2.2
  have _ := hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (SurjectiveCoringCat.forgetToCoring k R) (J := J)
  have _ := preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (SurjectiveCoringCat.forgetToCoring k R) (J := J)
  have _ : PreservesColimitsOfShape J (SurjectiveCoringCat.forgetToEnvelopingMod k R) :=
    comp_preservesColimitsOfShape _ _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- When `R` is nontrivial, `SurjectiveCoringCat k R` has no initial object. -/
theorem surjectiveCorings_no_initial (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Nontrivial R] :
    (∀ I : SurjectiveCoringCat k R, IsEmpty (IsInitial I)) ∧
      ¬ HasInitial (SurjectiveCoringCat k R) := by
  have hno : ∀ I : SurjectiveCoringCat k R, IsEmpty (IsInitial I) := fun I ↦ ⟨fun hI ↦ by
    have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := (corings_cocomplete k R).1
    have _ : PreservesColimitsOfSize.{u, u} (CoringCat.forgetToEnvelopingMod k R) :=
      (corings_cocomplete k R).2.2
    let D : Discrete (ULift.{u} Bool) ⥤ CoringCat k R := Discrete.functor (fun _ ↦ I.obj)
    let C := colimit D
    let C_sur : SurjectiveCoringCat k R := ⟨C, ObjectProperty.prop_of_isColimit
      (P := isSurjectiveCoringProp k R) (colimit.isColimit D) fun _ ↦ I.property⟩
    let ι₁ : I.obj ⟶ C := colimit.ι D ⟨ULift.up false⟩
    let ι₂ : I.obj ⟶ C := colimit.ι D ⟨ULift.up true⟩
    let φ₁ : I ⟶ C_sur := ObjectProperty.homMk (P := isSurjectiveCoringProp k R) ι₁
    let φ₂ : I ⟶ C_sur := ObjectProperty.homMk (P := isSurjectiveCoringProp k R) ι₂
    have hfeq : ι₁ = ι₂ := congrArg (fun φ : I ⟶ C_sur ↦ φ.hom) (hI.hom_ext φ₁ φ₂)
    let F := CoringCat.forgetToEnvelopingMod k R
    have hcF : IsColimit (F.mapCocone (colimit.cocone D)) :=
      isColimitOfPreserves F (colimit.isColimit D)
    let s : Cocone (D ⋙ F) :=
      { pt := F.obj I.obj
        ι := Discrete.natTrans fun b ↦
          if b.as.down then (0 : F.obj I.obj ⟶ F.obj I.obj) else 𝟙 (F.obj I.obj) }
    have hinl : F.map ι₁ ≫ hcF.desc s = 𝟙 (F.obj I.obj) := by
      simpa [ι₁, s] using hcF.fac s ⟨ULift.up false⟩
    have hinr : F.map ι₂ ≫ hcF.desc s = 0 := by
      simpa [ι₂, s] using hcF.fac s ⟨ULift.up true⟩
    have hcounit0 : CoringCat.counitEnvHom I.obj = 0 := by
      rw [← Category.id_comp (CoringCat.counitEnvHom I.obj), ← hinl, hfeq, hinr, zero_comp]
    have hsubEnv : Subsingleton
        ((CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R)) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨x₀, rfl⟩ := I.surjective_counit x
      obtain ⟨y₀, rfl⟩ := I.surjective_counit y
      change (CoringCat.counitEnvHom I.obj).hom x₀ = (CoringCat.counitEnvHom I.obj).hom y₀
      rw [hcounit0]; rfl
    let eBase := (BimodCat.forgetToBaseModIso k R).app (𝟙_ (BimodCat k R))
    have hsubR : Subsingleton R := ⟨fun a b ↦
      eBase.toLinearEquiv.symm.injective (@Subsingleton.elim _ hsubEnv (eBase.inv a) (eBase.inv b))⟩
    exact absurd (@Subsingleton.elim R hsubR 0 1) zero_ne_one⟩
  exact ⟨hno, fun ⟨_⟩ ↦ (hno (⊥_ SurjectiveCoringCat k R)).false initialIsInitial⟩

private noncomputable def counitArrowFunctor (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    CoringCat k R ⥤ Arrow (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) where
  obj C := Arrow.mk (CoringCat.counitEnvHom C)
  map f := Arrow.homMk ((CoringCat.forgetToEnvelopingMod k R).map f) (𝟙 _)
    (by dsimp; rw [Category.comp_id]; exact CoringCat.counitEnvHom_naturality f)
  map_id _ := by apply Arrow.hom_ext <;> simp; rfl
  map_comp _ _ := by apply Arrow.hom_ext <;> simp

private lemma counitArrowFunctor_preservesFiltered (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (counitArrowFunctor k R) := by
  have _ : Nonempty J := IsFiltered.nonempty
  have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := (corings_cocomplete k R).1
  have _ : PreservesColimitsOfSize.{u, u} (CoringCat.forgetToEnvelopingMod k R) :=
    (corings_cocomplete k R).2.2
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let eL : counitArrowFunctor k R ⋙ Arrow.leftFunc ≅ CoringCat.forgetToEnvelopingMod k R :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
      dsimp [counitArrowFunctor]; rw [Category.comp_id, Category.id_comp]; rfl
  have _ : PreservesColimit D (counitArrowFunctor k R ⋙ Arrow.leftFunc) :=
    preservesColimit_of_natIso D eL.symm
  have hL : IsColimit (Arrow.leftFunc.mapCocone ((counitArrowFunctor k R).mapCocone c)) :=
    isColimitOfPreserves (counitArrowFunctor k R ⋙ Arrow.leftFunc) hc
  have hR : IsColimit (Arrow.rightFunc.mapCocone ((counitArrowFunctor k R).mapCocone c)) :=
    { desc := fun s ↦ s.ι.app (Classical.arbitrary J)
      fac := fun s j ↦ by
        change 𝟙 _ ≫ s.ι.app (Classical.arbitrary J) = s.ι.app j
        rw [Category.id_comp]
        have hf : 𝟙 _ ≫ s.ι.app (IsFiltered.max j (Classical.arbitrary J)) = s.ι.app j :=
          s.w (IsFiltered.leftToMax j (Classical.arbitrary J))
        have hg : 𝟙 _ ≫ s.ι.app (IsFiltered.max j (Classical.arbitrary J)) =
            s.ι.app (Classical.arbitrary J) :=
          s.w (IsFiltered.rightToMax j (Classical.arbitrary J))
        rw [Category.id_comp] at hf hg; exact hg.symm.trans hf
      uniq := fun s m hm ↦ by
        have hm0 : 𝟙 _ ≫ m = s.ι.app (Classical.arbitrary J) := hm (Classical.arbitrary J)
        rwa [Category.id_comp] at hm0 }
  exact ⟨Comma.fstSndJointlyReflectColimit hL hR⟩

/-- **Theorem 7.3(a)** (`\label{corings-with-flat-kernel-accessible-theorem}`): Suppose
`R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian. Then the category `SurjectiveCoringCat k R` of
`R`-corings over `k` with surjective counit is `ℵ₁`-accessible, and an object
`C : SurjectiveCoringCat k R` is `ℵ₁`-presentable iff
`(SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C` is `ℵ₁`-presentable in
`ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem corings_with_surjective_counit_accessible_theorem
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ)) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (SurjectiveCoringCat k R) alephOne.{u} ∧
      ∀ C : SurjectiveCoringCat k R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u}
            ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  let F₁ : CoringCat k R ⥤ Arrow (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) := counitArrowFunctor k R
  let F₂ : ModuleCat.EpiArrow (R ⊗[k] Rᵐᵒᵖ) ⥤ Arrow (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :=
    (ModuleCat.epiArrowProperty (R ⊗[k] Rᵐᵒᵖ)).ι
  have hcor := corings_locally_presentable_theorem k R
  have hepi := epimorphisms_of_modules (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have harr := morphisms_of_modules (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have _ := hcor.1; have _ := hepi.1; have _ := harr.1
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := (corings_cocomplete k R).1
  have _ := counitArrowFunctor_preservesFiltered k R Cardinal.aleph0.{u}.ord.ToType
  have _ : F₁.IsCardinalAccessible alephOne.{u} :=
    ⟨fun {J} _ _ ↦
      let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J alephOne.{u}
      counitArrowFunctor_preservesFiltered k R J⟩
  have hregPres := regCoringEnvelopingMod_isCardinalPresentable k R hS
  have hF₁_pres : ∀ S : CoringCat k R,
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₁.obj S) alephOne.{u} := fun S hC ↦ by
    rw [ModuleCat.Arrow.isCardinalPresentable_iff]; exact ⟨(hcor.2 S).mp hC, hregPres⟩
  have hF₂_pres : ∀ S : ModuleCat.EpiArrow (R ⊗[k] Rᵐᵒᵖ),
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₂.obj S) alephOne.{u} :=
    fun S hE ↦ (ModuleCat.EpiArrow.isCardinalPresentable_iff_obj S alephOne.{u}).mp hE
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl aleph0_lt_alephOne
  let e : CategoricalPullback F₁ F₂ ≌ SurjectiveCoringCat k R :=
    categoricalPullbackFullSubcategoryEquivOfIff F₁ (ModuleCat.epiArrowProperty (R ⊗[k] Rᵐᵒᵖ))
      (isSurjectiveCoringProp k R) fun C ↦ (isSurjectiveCoringProp_iff k R C).trans
        (ModuleCat.epiArrowProperty_iff (R ⊗[k] Rᵐᵒᵖ) (F₁.obj C)).symm
  have _ := hpb.1
  refine ⟨e.isCardinalAccessibleCategory alephOne.{u}, fun C ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj C
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence C alephOne.{u} e.inverse).symm.trans
    (hpb.2 X)
  have hfst : IsCardinalPresentable.{u} X.fst alephOne.{u} ↔
      IsCardinalPresentable.{u} ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C)
        alephOne.{u} := by
    dsimp only [X, e]
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_fst]; exact hcor.2 C.obj
  have hsnd : IsCardinalPresentable.{u} X.snd alephOne.{u} ↔
      IsCardinalPresentable.{u} ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C)
        alephOne.{u} := by
    have h1 := hepi.2 X.snd
    dsimp only [X, F₂, e] at h1 ⊢
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_snd_obj] at h1
    change IsCardinalPresentable.{u} X.snd alephOne.{u} ↔
      IsCardinalPresentable.{u} ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C)
        alephOne.{u} ∧ IsCardinalPresentable.{u}
          ((CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R)) alephOne.{u} at h1
    rw [h1]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hregPres⟩⟩
  exact hpbX.trans ((and_congr hfst hsnd).trans and_self_iff)

/-- Algebraic characterizations of `ℵ₁`-presentable corings with surjective counit when
`R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian. -/
theorem surjectiveCorings_isCardinalPresentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ))
    (C : SurjectiveCoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    (IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u}) ∧
      (IsCardinalPresentable.{u} C alephOne.{u} ↔
        Module.IsCardinalGenerated (R ⊗[k] Rᵐᵒᵖ)
          ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u}) := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hpres : IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
    ((corings_with_surjective_counit_accessible_theorem k R hS).2 C).trans
      (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u})
  exact ⟨hpres, hpres.trans hS.isCardinalGenerated_iff_isCardinalPresentable.symm⟩

end SurjectiveCorings

end Papers.arxiv_2401_02928
