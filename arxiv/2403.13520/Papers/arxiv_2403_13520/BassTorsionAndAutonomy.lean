module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Martsinkovsky, "The defect, the
   Malgrange functor, and linear control systems", arXiv:2403.13520 (v1),
   https://arxiv.org/abs/2403.13520v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Papers.arxiv_2403_13520.CovariantDefect
public import Papers.arxiv_2403_13520.LinearControlSystems
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# Bass Torsion, Stabilized Hom Functors, and Autonomy of Linear Control Systems

This module formalizes the main theorems of Section 4 (, lines 519–555 and
583–586) of Alex Martsinkovsky, *The defect, the Malgrange functor, and linear control systems*
(`arXiv:2403.13520v1`):

* the Bass torsion submodule `\mathfrak{t}(A) = \ker(A \to A^{**})`, its functoriality, and its
  coincidence with the classical torsion submodule `Submodule.torsion R A` for finitely presented
  modules over a commutative domain `R`;
* the defining short exact sequence `0 ⟶ P(A, -) ⟶ (A, -) ⟶ (\underline{A, -}) ⟶ 0` for the
  covariant Hom functor modulo projectives;
* **Theorem 4.10**: the canonical `Λ`-linear isomorphism
  `w(\underline{A, -}) ≃ₗ[Λ] \mathfrak{t}(A)`, natural in `A`;
* **Remark 4.11**: vanishing of the defect of the covariant Hom modulo injectives,
  `w(\overline{A, -}) ≃ 0`;
* **Theorem 4.16**: for any linear control system `A X = 0` over an arbitrary ring `D` with
  Malgrange module `M`, the autonomy `\mathfrak{t}(M)` (which equals the classical torsion
  submodule of `M` when `D` is a commutative domain) is canonically `D`-linearly isomorphic to the
  defect of the projectively stabilized Malgrange functor `w(\underline{M, -})`;
* non-vacuity checks on `ℤ / 2ℤ` and a concrete 1×1 linear control system `2 x = 0` over `ℤ`.

## Main declarations

* `Papers.arxiv_2403_13520.bassTorsion`, `Papers.arxiv_2403_13520.bidualEval`,
  `Papers.arxiv_2403_13520.bassTorsion_eq_ker_bidualEval`,
  `Papers.arxiv_2403_13520.bassTorsionMap`,
  `Papers.arxiv_2403_13520.bassTorsion_eq_torsion_of_finitePresentation`.
* `Papers.arxiv_2403_13520.projIdeal`, `Papers.arxiv_2403_13520.projHomSubfunctor`,
  `Papers.arxiv_2403_13520.stableCovHomι`, `Papers.arxiv_2403_13520.stableCovHomObj`,
  `Papers.arxiv_2403_13520.stableCovHomπ`, `Papers.arxiv_2403_13520.shortExact_stableCovHom`,
  `Papers.arxiv_2403_13520.stableCovHomMap`.
* `Papers.arxiv_2403_13520.defectStableCovHomLinearEquiv`,
  `Papers.arxiv_2403_13520.defectStableCovHomLinearEquiv_naturality`.
* `Papers.arxiv_2403_13520.injIdeal`, `Papers.arxiv_2403_13520.injStableCovHomObj`,
  `Papers.arxiv_2403_13520.subsingleton_defect_injStableCovHomObj`.
* `Papers.arxiv_2403_13520.malgrangeStableFunctor`,
  `Papers.arxiv_2403_13520.autonomyIsoDefectMalgrangeStable`,
  `Papers.arxiv_2403_13520.autonomyDomainIsoDefectMalgrangeStable`.
* `Papers.arxiv_2403_13520.bassTorsion_zmod_eq_top`,
  `Papers.arxiv_2403_13520.nontrivial_defect_stableCovHom_zmod`,
  `Papers.arxiv_2403_13520.nontrivial_autonomy_two_times_x_system`.

## Source correspondence

Formalizes Section 4 (, lines 519–555 and 583–586) of
`main.tex` (`arXiv:2403.13520v1`):
* Bass torsion `\mathfrak{t}(A) = \ker(A \to A^{**})` (line 519, Section 1 line 256):
  `bassTorsion`, `bidualEval`, `bassTorsion_eq_ker_bidualEval`, `bassTorsionMap`,
  `bassTorsion_eq_torsion_of_finitePresentation`.
* Exact sequence `\eqref{L:st}` (lines 530–533): `projIdeal`, `projHomSubfunctor`,
  `stableCovHomι`, `stableCovHomObj`, `stableCovHomπ`, `shortExact_stableCovHom`.
* Theorem 4.10 (, lines 521–549): `defectStableCovHomLinearEquiv`,
  `defectStableCovHomLinearEquiv_naturality`.
* Remark 4.11 (lines 551–554): `injIdeal`, `injStableCovHomObj`,
  `subsingleton_defect_injStableCovHomObj`.
* Theorem 4.16 (lines 583–586): `malgrangeStableFunctor`, `autonomyIsoDefectMalgrangeStable`,
  `autonomyDomainIsoDefectMalgrangeStable`.

## Formalization Notes

None.
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2403_13520

section BassTorsion

/-- The Bass torsion submodule `𝔱(A)` of a left `Λ`-module `A`, consisting of all elements
annihilated by every linear form `h : A →ₗ[Λ] Λ`. -/
def bassTorsion (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A] :
    Submodule Λ A where
  carrier := { a : A | ∀ h : A →ₗ[Λ] Λ, h a = 0 }
  zero_mem' h := map_zero h
  add_mem' ha hb h := by rw [map_add, ha h, hb h, add_zero]
  smul_mem' r _ ha h := by rw [map_smul, ha h, smul_zero]

@[simp]
theorem mem_bassTorsion_iff {Λ : Type u} [Ring Λ] {A : Type v} [AddCommGroup A] [Module Λ A]
    {a : A} : a ∈ bassTorsion Λ A ↔ ∀ h : A →ₗ[Λ] Λ, h a = 0 := by
  rfl

/-- Canonical evaluation map from a left `Λ`-module `A` into its opposite double dual
`Hom_{Λᵐᵒᵖ}(Hom_Λ(A, Λ), Λ)`. -/
def bidualEval (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A] :
    A →ₗ[Λ] ((A →ₗ[Λ] Λ) →ₗ[Λᵐᵒᵖ] Λ) where
  toFun a :=
    { toFun := fun h ↦ h a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r h ↦ by
        change h a * r.unop = r • h a
        rw [MulOpposite.smul_eq_mul_unop] }
  map_add' _ _ := LinearMap.ext fun h ↦ map_add h _ _
  map_smul' _ _ := LinearMap.ext fun h ↦ map_smul h _ _

@[simp]
theorem bidualEval_apply (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A]
    (a : A) (h : A →ₗ[Λ] Λ) : bidualEval Λ A a h = h a := by
  rfl

/-- The Bass torsion submodule `𝔱(A)` is the kernel of the canonical evaluation map
`A → A^{**}`. -/
theorem bassTorsion_eq_ker_bidualEval (Λ : Type u) [Ring Λ] (A : Type v)
    [AddCommGroup A] [Module Λ A] :
    bassTorsion Λ A = LinearMap.ker (bidualEval Λ A) := by
  ext a; simp [LinearMap.ext_iff]

/-- Functoriality of Bass torsion: any left `Λ`-linear map `u : A →ₗ[Λ] B` restricts to a
left `Λ`-linear map `𝔱(A) →ₗ[Λ] 𝔱(B)`. -/
def bassTorsionMap {Λ : Type u} [Ring Λ] {A B : Type v}
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (u : A →ₗ[Λ] B) :
    bassTorsion Λ A →ₗ[Λ] bassTorsion Λ B :=
  u.restrict fun _ ha h ↦ ha (h.comp u)

@[simp]
theorem bassTorsionMap_apply_coe {Λ : Type u} [Ring Λ] {A B : Type v}
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (u : A →ₗ[Λ] B)
    (a : bassTorsion Λ A) :
    ((bassTorsionMap u a : bassTorsion Λ B) : B) = u a := by
  rfl

@[simp]
theorem bassTorsionMap_id (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A] :
    bassTorsionMap (LinearMap.id : A →ₗ[Λ] A) = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

theorem bassTorsionMap_comp {Λ : Type u} [Ring Λ] {A B C : Type v}
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup C] [Module Λ C] (u : A →ₗ[Λ] B) (v : B →ₗ[Λ] C) :
    bassTorsionMap (v.comp u) = (bassTorsionMap v).comp (bassTorsionMap u) :=
  LinearMap.ext fun _ ↦ rfl

/-- Over a commutative domain `R`, the Bass torsion `𝔱(A)` of any finitely presented `R`-module
`A` coincides with the classical torsion submodule `Submodule.torsion R A`. -/
theorem bassTorsion_eq_torsion_of_finitePresentation (R : Type u) [CommRing R] [IsDomain R]
    (A : Type v) [AddCommGroup A] [Module R A] [Module.FinitePresentation R A] :
    bassTorsion R A = Submodule.torsion R A := by
  classical
  refine le_antisymm ?_ ?_
  · intro a ha
    let ι : A →ₗ[R] LocalizedModule (nonZeroDivisors R) A :=
      LocalizedModule.mkLinearMap (nonZeroDivisors R) A
    rw [Submodule.mem_torsion_iff]
    suffices hι : ι a = 0 by
      obtain ⟨r, hr, hra⟩ := (LocalizedModule.mem_ker_mkLinearMap_iff).mp hι
      exact ⟨⟨r, hr⟩, hra⟩
    by_contra hne
    let b := Module.Free.chooseBasis (FractionRing R) (LocalizedModule (nonZeroDivisors R) A)
    have hrepr : b.repr (ι a) ≠ 0 := fun h ↦ hne (b.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
    let ψ : LocalizedModule (nonZeroDivisors R) A →ₗ[FractionRing R] FractionRing R :=
      (Finsupp.lapply i).comp b.repr.toLinearMap
    have hψa : ψ (ι a) ≠ 0 := hi
    let ψ₀ : A →ₗ[R] FractionRing R := (ψ.restrictScalars R).comp ι
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
    have hfrac : ∀ x : s, ∃ p : R × nonZeroDivisors R,
        IsLocalization.mk' (FractionRing R) p.1 p.2 = ψ₀ x.1 :=
      fun x ↦ IsLocalization.mk'_surjective (nonZeroDivisors R) (ψ₀ x.1)
    choose p hp using hfrac
    let d : nonZeroDivisors R := ∏ x : s, (p x).2
    have hmem_range : ∀ y ∈ (s : Set A),
        (d : R) • ψ₀ y ∈ LinearMap.range (Algebra.linearMap R (FractionRing R)) := by
      intro y hy
      let x₀ : s := ⟨y, hy⟩
      have hdvd : ((p x₀).2 : R) ∣ (d : R) := by
        dsimp [d]
        push_cast
        exact Finset.dvd_prod_of_mem (fun x : s ↦ ((p x).2 : R)) (Finset.mem_univ x₀)
      obtain ⟨q, hq⟩ := hdvd
      have hmul : algebraMap R (FractionRing R) (p x₀).2 * ψ₀ y =
          algebraMap R (FractionRing R) (p x₀).1 := by
        rw [← hp x₀, IsLocalization.mul_mk'_eq_mk'_of_mul]
        exact IsLocalization.mk'_mul_cancel_left (M := nonZeroDivisors R)
          (S := FractionRing R) (p x₀).1 (p x₀).2
      refine ⟨q * (p x₀).1, ?_⟩
      change algebraMap R (FractionRing R) (q * (p x₀).1) = (d : R) • ψ₀ y
      rw [map_mul, ← hmul, ← mul_assoc, ← map_mul, mul_comm q, ← hq, Algebra.smul_def]
    have hall : ∀ y : A,
        (d : R) • ψ₀ y ∈ LinearMap.range (Algebra.linearMap R (FractionRing R)) := by
      intro y
      let P : Submodule R A :=
        (LinearMap.range (Algebra.linearMap R (FractionRing R))).comap ((d : R) • ψ₀)
      have hle : Submodule.span R (s : Set A) ≤ P :=
        Submodule.span_le.mpr fun z hz ↦ hmem_range z hz
      exact hle (hs ▸ Submodule.mem_top)
    let e : R ≃ₗ[R] LinearMap.range (Algebra.linearMap R (FractionRing R)) :=
      LinearEquiv.ofInjective (Algebra.linearMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))
    let h : A →ₗ[R] R := e.symm.toLinearMap.comp (((d : R) • ψ₀).codRestrict _ hall)
    have hda : (d : R) • ψ₀ a = 0 := by
      have happ := congrArg (fun r : R ↦ (e r : FractionRing R)) (ha h)
      have he_symm : (e (e.symm ⟨(d : R) • ψ₀ a, hall a⟩) : FractionRing R) = (d : R) • ψ₀ a :=
        congrArg Subtype.val (e.apply_symm_apply ⟨(d : R) • ψ₀ a, hall a⟩)
      rw [← he_symm]
      simpa [h] using happ
    rw [Algebra.smul_def, mul_eq_zero] at hda
    rcases hda with hd0 | hψ0
    · exact nonZeroDivisors.ne_zero d.property
        ((IsFractionRing.injective R (FractionRing R)) (hd0.trans (map_zero _).symm))
    · exact hψa hψ0
  · intro a ha h
    obtain ⟨r, hra⟩ := (Submodule.mem_torsion_iff a).mp ha
    rw [Submonoid.smul_def] at hra
    have hr : (r : R) * h a = 0 := by
      rw [← smul_eq_mul, ← map_smul, hra, map_zero]
    exact (mul_eq_zero.mp hr).resolve_left (nonZeroDivisors.ne_zero r.property)

end BassTorsion

section HomModProjectivesAndInjectives

/-- The two-sided morphism ideal `P(X, Y)` of morphisms in `ModuleCat.{v} Λ` factoring through
projective modules. -/
abbrev projIdeal (Λ : Type u) [Ring Λ] : TauCeti.MorphismIdeal (ModuleCat.{v} Λ) :=
  (CategoryTheory.isProjective (ModuleCat.{v} Λ)).factorIdeal

/-- The subfunctor `P(A, -)` of `(A, -)` consisting of morphisms out of `A` that lie in the
projective factorization ideal. -/
def projHomSubfunctor {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v} where
  obj V := AddCommGrpCat.of ((projIdeal Λ).hom A V)
  map u := AddCommGrpCat.ofHom
    { toFun := fun g ↦ ⟨g.1 ≫ u, (projIdeal Λ).comp_mem_right u g.2⟩
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [Preadditive.add_comp] }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

/-- The canonical inclusion `ι : P(A, -) ⟶ (A, -)`. -/
def stableCovHomι {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    projHomSubfunctor A ⟶ preadditiveCoyoneda.obj (op A) where
  app V := AddCommGrpCat.ofHom ((projIdeal Λ).hom A V).subtype
  naturality _ _ _ := rfl

instance instMonoStableCovHomι {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    Mono (stableCovHomι A) := by
  have (V : ModuleCat.{v} Λ) : Mono ((stableCovHomι A).app V) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact Subtype.val_injective
  exact NatTrans.mono_of_mono_app (stableCovHomι A)

/-- The covariant Hom functor modulo projectives `(A, -) / P(A, -)`, realized as the representable
functor on `A` in the projectively stable module category. -/
noncomputable abbrev stableCovHomObj {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v} :=
  (projIdeal Λ).quotientFunctor ⋙
    preadditiveCoyoneda.obj (op ((projIdeal Λ).quotientFunctor.obj A))

/-- The canonical quotient natural transformation `π : (A, -) ⟶ (A, -) / P(A, -)`. -/
noncomputable def stableCovHomπ {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    preadditiveCoyoneda.obj (op A) ⟶ stableCovHomObj A where
  app V := AddCommGrpCat.ofHom ((projIdeal Λ).quotientFunctor.mapAddHom (X := A) (Y := V))
  naturality _ _ u := by
    ext g
    exact (projIdeal Λ).quotientFunctor.map_comp g u

theorem stableCovHomπ_app_apply {Λ : Type u} [Ring Λ] (A V : ModuleCat.{v} Λ) (g : A ⟶ V) :
    (stableCovHomπ A).app V g = (projIdeal Λ).quotientFunctor.map g := by
  rfl

instance instEpiStableCovHomπ {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    Epi (stableCovHomπ A) := by
  have (V : ModuleCat.{v} Λ) : Epi ((stableCovHomπ A).app V) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact (projIdeal Λ).quotientFunctor.map_surjective
  exact NatTrans.epi_of_epi_app (stableCovHomπ A)

theorem stableCovHomι_comp_π {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    stableCovHomι A ≫ stableCovHomπ A = 0 := by
  ext V g
  exact ((projIdeal Λ).quotientFunctor_map_eq_zero_iff).mpr g.2

/-- The defining short exact sequence `0 ⟶ P(A, -) ⟶[ι] (A, -) ⟶[π] (\underline{A, -}) ⟶ 0`. -/
theorem shortExact_stableCovHom {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    (ShortComplex.mk (stableCovHomι A) (stableCovHomπ A) (stableCovHomι_comp_π A)).ShortExact where
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
    intro V
    refine IsZero.of_iso ?_ ((ShortComplex.mk (stableCovHomι A) (stableCovHomπ A)
      (stableCovHomι_comp_π A)).mapHomologyIso
      ((evaluation (ModuleCat.{v} Λ) AddCommGrpCat.{v}).obj V)).symm
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.ab_exact_iff]
    intro g hg
    have hg' : (projIdeal Λ).quotientFunctor.map g = 0 := hg
    exact ⟨⟨g, ((projIdeal Λ).quotientFunctor_map_eq_zero_iff).mp hg'⟩, rfl⟩

/-- Induced morphism `(stableCovHomObj B) ⟶ (stableCovHomObj A)` from `u : A ⟶ B`. -/
noncomputable def stableCovHomMap {Λ : Type u} [Ring Λ] {A B : ModuleCat.{v} Λ} (u : A ⟶ B) :
    stableCovHomObj B ⟶ stableCovHomObj A :=
  Functor.whiskerLeft (projIdeal Λ).quotientFunctor
    (preadditiveCoyoneda.map ((projIdeal Λ).quotientFunctor.map u).op)

theorem stableCovHomMap_app_apply {Λ : Type u} [Ring Λ] {A B V : ModuleCat.{v} Λ}
    (u : A ⟶ B) (g : (projIdeal Λ).quotientFunctor.obj B ⟶ (projIdeal Λ).quotientFunctor.obj V) :
    (stableCovHomMap u).app V g = (projIdeal Λ).quotientFunctor.map u ≫ g := by
  rfl

theorem stableCovHomπ_comp_map {Λ : Type u} [Ring Λ] {A B : ModuleCat.{v} Λ} (u : A ⟶ B) :
    stableCovHomπ B ≫ stableCovHomMap u = preadditiveCoyoneda.map u.op ≫ stableCovHomπ A := by
  ext V g
  exact ((projIdeal Λ).quotientFunctor.map_comp u g).symm

private def annihilatesSpanIdeal {Λ : Type v} [Ring Λ] {A : ModuleCat.{v} Λ}
    (b : A) : TauCeti.MorphismIdeal (ModuleCat.{v} Λ) where
  hom X Y :=
    { carrier := { g : X ⟶ Y | ∀ f : A ⟶ X,
        ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ f ≫ g = 0 }
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hg₁ hg₂ f ↦ by
        rw [Preadditive.comp_add, Preadditive.comp_add, hg₁ f, hg₂ f, add_zero]
      neg_mem' := fun hg f ↦ by
        rw [Preadditive.comp_neg, Preadditive.comp_neg, hg f, neg_zero] }
  comp_mem_left {X Y Z} u {g} hg := fun f ↦ by
    rw [← Category.assoc f u g]
    exact hg (f ≫ u)
  comp_mem_right {X Y Z} {g} v hg := fun f ↦ by
    rw [← Category.assoc f g v, ← Category.assoc, hg f, zero_comp]

private theorem toSpanSingleton_comp_eq_zero_of_mem_projIdeal {Λ : Type v} [Ring Λ]
    {A V : ModuleCat.{v} Λ} {b : A} (hb : b ∈ bassTorsion Λ A)
    {g : A ⟶ V} (hg : g ∈ (projIdeal Λ).hom A V) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ g = 0 := by
  have hle : projIdeal Λ ≤ annihilatesSpanIdeal b := by
    refine (ObjectProperty.factorIdeal_le_iff).mpr fun {X Y P} hP i q f ↦ ?_
    have : Projective P := hP
    let π : ModuleCat.of Λ (P →₀ Λ) ⟶ P := ModuleCat.ofHom (Finsupp.linearCombination Λ id)
    have hπ : Epi π := by
      rw [ModuleCat.epi_iff_surjective]
      exact fun y ↦ ⟨Finsupp.single y 1, by simp [π]⟩
    let s : P ⟶ ModuleCat.of Λ (P →₀ Λ) := Projective.factorThru (𝟙 P) π
    have hsπ : s ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
    have hfis : (f ≫ i ≫ s).hom b = 0 := by
      ext y
      exact hb ((Finsupp.lapply y).comp (f ≫ i ≫ s).hom)
    have hfi : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ (f ≫ i) = 0 := by
      calc ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ (f ≫ i)
        _ = ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ (f ≫ i) ≫ (s ≫ π) := by
            rw [hsπ, Category.comp_id]
        _ = (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ (f ≫ i ≫ s)) ≫ π := by
            simp [Category.assoc]
        _ = 0 ≫ π := by
            congr 1
            refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
            change (f ≫ i ≫ s).hom (r • b) = 0
            rw [map_smul, hfis, smul_zero]
        _ = 0 := zero_comp
    change ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b) ≫ f ≫ (i ≫ q) = 0
    rw [← Category.assoc f i q, ← Category.assoc, hfi, zero_comp]
  simpa using hle A V hg (𝟙 A)

/-- The defect of the covariant Hom modulo projectives is canonically `Λ`-linearly isomorphic to
the Bass torsion of the representing module: `w(\underline{A, -}) ≃ₗ[Λ] 𝔱(A)`. -/
noncomputable def defectStableCovHomLinearEquiv {Λ : Type v} [Ring Λ] (A : ModuleCat.{v} Λ) :
    defect (stableCovHomObj A) ≃ₗ[Λ] bassTorsion Λ A := by
  let idA : (preadditiveCoyoneda.obj (op A)).obj A := (𝟙 A : A ⟶ A)
  let toFun : defect (stableCovHomObj A) → bassTorsion Λ A :=
    fun α ↦ ⟨((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom) 1, by
      intro h
      let h' : A ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom h
      have hnat : α.toNatTrans.app (ModuleCat.of Λ Λ)
          ((stableCovHomObj A).map h' ((stableCovHomπ A).app A idA)) =
          (forgetfulCovFunctor Λ).map h' (α.toNatTrans.app A ((stableCovHomπ A).app A idA)) :=
        ConcreteCategory.congr_hom (α.toNatTrans.naturality h') ((stableCovHomπ A).app A idA)
      have hproj : (stableCovHomObj A).map h' ((stableCovHomπ A).app A idA) = 0 := by
        have h1 : (stableCovHomObj A).map h' ((stableCovHomπ A).app A idA) =
            (stableCovHomπ A).app (ModuleCat.of Λ Λ) h' := by
          change (projIdeal Λ).quotientFunctor.map (𝟙 A) ≫
            (projIdeal Λ).quotientFunctor.map h' = (projIdeal Λ).quotientFunctor.map h'
          rw [(projIdeal Λ).quotientFunctor.map_id, Category.id_comp]
        rw [h1, stableCovHomπ_app_apply]
        change (projIdeal Λ).quotientFunctor.map h' = 0
        rw [(projIdeal Λ).quotientFunctor_map_eq_zero_iff]
        have hmem : h' ≫ 𝟙 (ModuleCat.of Λ Λ) ∈ (projIdeal Λ).hom A (ModuleCat.of Λ Λ) :=
          ObjectProperty.comp_mem_factorIdeal
            (show CategoryTheory.isProjective (ModuleCat.{v} Λ) (ModuleCat.of Λ Λ) from
              inferInstance) h' (𝟙 (ModuleCat.of Λ Λ))
        simpa using hmem
      rw [hproj, map_zero] at hnat
      exact (congrArg (fun g : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ ↦ g.hom 1) hnat).symm⟩
  let spanLift {V : ModuleCat.{v} Λ} (b : bassTorsion Λ A) :
      ((projIdeal Λ).quotientFunctor.obj A ⟶ (projIdeal Λ).quotientFunctor.obj V) →+
        (ModuleCat.of Λ Λ ⟶ V) :=
    (QuotientAddGroup.lift ((projIdeal Λ).hom A V)
      ({ toFun := fun g ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b.1) ≫ g
         map_zero' := comp_zero
         map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _ } :
          (A ⟶ V) →+ (ModuleCat.of Λ Λ ⟶ V))
      (fun _ hg ↦ by
        rw [AddMonoidHom.mem_ker]
        exact toSpanSingleton_comp_eq_zero_of_mem_projIdeal b.2 hg)).comp
      ((projIdeal Λ).homAddEquiv A V).symm.toAddMonoidHom
  have spanLift_mk {V : ModuleCat.{v} Λ} (b : bassTorsion Λ A) (g : A ⟶ V) :
      spanLift b ((projIdeal Λ).quotientFunctor.map g) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A b.1) ≫ g := by
    dsimp [spanLift]
    have h1 : ((projIdeal Λ).homAddEquiv A V).symm ((projIdeal Λ).quotientFunctor.map g) =
        QuotientAddGroup.mk g :=
      ((projIdeal Λ).homAddEquiv A V).injective (by simp)
    rw [h1, QuotientAddGroup.lift_mk]
    rfl
  let invFun : bassTorsion Λ A → defect (stableCovHomObj A) :=
    fun b ↦
      ⟨{ app := fun V ↦ AddCommGrpCat.ofHom (spanLift (V := V) b)
         naturality := fun V W u ↦ by
           ext ubar
           obtain ⟨g, rfl⟩ := (projIdeal Λ).quotientFunctor.map_surjective ubar
           change spanLift b ((projIdeal Λ).quotientFunctor.map g ≫
               (projIdeal Λ).quotientFunctor.map u) =
             spanLift b ((projIdeal Λ).quotientFunctor.map g) ≫ u
           rw [← (projIdeal Λ).quotientFunctor.map_comp g u, spanLift_mk, spanLift_mk,
             Category.assoc] }⟩
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun α ↦ defect.ext <| by
        ext V ubar
        obtain ⟨g, rfl⟩ := (projIdeal Λ).quotientFunctor.map_surjective ubar
        have hnat : α.toNatTrans.app V ((stableCovHomObj A).map g ((stableCovHomπ A).app A idA)) =
            (forgetfulCovFunctor Λ).map g (α.toNatTrans.app A ((stableCovHomπ A).app A idA)) :=
          ConcreteCategory.congr_hom (α.toNatTrans.naturality g) ((stableCovHomπ A).app A idA)
        have hmap : (stableCovHomObj A).map g ((stableCovHomπ A).app A idA) =
            (projIdeal Λ).quotientFunctor.map g := by
          change (projIdeal Λ).quotientFunctor.map (𝟙 A) ≫ (projIdeal Λ).quotientFunctor.map g =
            (projIdeal Λ).quotientFunctor.map g
          rw [(projIdeal Λ).quotientFunctor.map_id, Category.id_comp]
        rw [hmap] at hnat
        refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
        change (spanLift (toFun α) ((projIdeal Λ).quotientFunctor.map g)).hom r =
          ((α.toNatTrans.app V ((projIdeal Λ).quotientFunctor.map g)).hom) r
        rw [spanLift_mk, hnat]
        change g.hom (r • ((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom 1)) =
          g.hom (((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom) r)
        congr 1
        have h2 : ((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom) (r • (1 : Λ)) =
            r • ((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom 1) :=
          LinearMap.map_smul_of_tower _ r 1
        rw [← h2, smul_eq_mul, mul_one]
      right_inv := fun b ↦ by
        apply Subtype.ext
        change (spanLift b ((stableCovHomπ A).app A idA)).hom 1 = b.1
        rw [stableCovHomπ_app_apply, spanLift_mk]
        simp
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun r α ↦ by
        apply Subtype.ext
        change ((mulRightRegularHom r ≫ α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom 1) =
          r • ((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom 1)
        have hm : ((mulRightRegularHom r ≫
              α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom 1) =
            (α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom (1 * r) := by
          change (α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom
            ((mulRightRegularHom r).hom 1) = _
          rw [mulRightRegularHom_hom_apply]
        rw [hm, one_mul, ← mul_one r, ← smul_eq_mul,
          LinearMap.map_smul ((α.toNatTrans.app A ((stableCovHomπ A).app A idA)).hom) r 1,
          smul_eq_mul, mul_one] }

@[simp]
theorem defectStableCovHomLinearEquiv_apply_val {Λ : Type v} [Ring Λ] (A : ModuleCat.{v} Λ)
    (α : defect (stableCovHomObj A)) :
    (defectStableCovHomLinearEquiv A α : A) =
      (α.toNatTrans.app A ((stableCovHomπ A).app A (𝟙 A : A ⟶ A))).hom 1 := by
  rfl

/-- Naturality of `defectStableCovHomLinearEquiv` in `A`: for any `u : A ⟶ B`, the isomorphism
intertwines the induced map on defects `α ↦ stableCovHomMap u ≫ α` with `bassTorsionMap u.hom`. -/
theorem defectStableCovHomLinearEquiv_naturality {Λ : Type v} [Ring Λ]
    {A B : ModuleCat.{v} Λ} (u : A ⟶ B) (α : defect (stableCovHomObj A)) :
    defectStableCovHomLinearEquiv B ⟨stableCovHomMap u ≫ α.toNatTrans⟩ =
      bassTorsionMap u.hom (defectStableCovHomLinearEquiv A α) := by
  apply Subtype.ext
  rw [defectStableCovHomLinearEquiv_apply_val, bassTorsionMap_apply_coe,
    defectStableCovHomLinearEquiv_apply_val]
  have h1 : (stableCovHomMap u).app B ((stableCovHomπ B).app B (𝟙 B : B ⟶ B)) =
      (stableCovHomObj A).map u ((stableCovHomπ A).app A (𝟙 A : A ⟶ A)) := by
    change (projIdeal Λ).quotientFunctor.map u ≫ (projIdeal Λ).quotientFunctor.map (𝟙 B) =
      (projIdeal Λ).quotientFunctor.map (𝟙 A) ≫ (projIdeal Λ).quotientFunctor.map u
    rw [(projIdeal Λ).quotientFunctor.map_id, (projIdeal Λ).quotientFunctor.map_id,
      Category.comp_id, Category.id_comp]
  have hnat := ConcreteCategory.congr_hom (α.toNatTrans.naturality u)
    ((stableCovHomπ A).app A (𝟙 A : A ⟶ A))
  change (α.toNatTrans.app B ((stableCovHomMap u).app B
      ((stableCovHomπ B).app B (𝟙 B : B ⟶ B)))).hom 1 =
    u.hom ((α.toNatTrans.app A ((stableCovHomπ A).app A (𝟙 A : A ⟶ A))).hom 1)
  rw [h1]
  exact congrArg (fun g : ModuleCat.of Λ Λ ⟶ B ↦ g.hom 1) hnat

/-- The two-sided morphism ideal of morphisms in `ModuleCat.{v} Λ` factoring through injective
modules. -/
abbrev injIdeal (Λ : Type u) [Ring Λ] : TauCeti.MorphismIdeal (ModuleCat.{v} Λ) :=
  (CategoryTheory.isInjective (ModuleCat.{v} Λ)).factorIdeal

/-- The covariant Hom functor modulo injectives `\overline{(A, -)}`. -/
noncomputable abbrev injStableCovHomObj {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v} :=
  (injIdeal Λ).quotientFunctor ⋙
    preadditiveCoyoneda.obj (op ((injIdeal Λ).quotientFunctor.obj A))

/-- The defect of the covariant Hom modulo injectives vanishes: `w(\overline{A, -}) ≃ 0`. -/
theorem subsingleton_defect_injStableCovHomObj {Λ : Type v} [Ring Λ] (A : ModuleCat.{v} Λ) :
    Subsingleton (defect (injStableCovHomObj A)) := by
  refine ⟨fun α β ↦ ?_⟩
  suffices hzero : ∀ γ : defect (injStableCovHomObj A), γ = 0 by rw [hzero α, hzero β]
  intro γ
  refine defect.ext ?_
  obtain ⟨pres⟩ := EnoughInjectives.presentation A
  let I := pres.J
  let i : A ⟶ I := pres.f
  have hI : CategoryTheory.Injective I := pres.injective
  have hi : Mono i := pres.mono
  have hinj : (injStableCovHomObj A).map i ((injIdeal Λ).quotientFunctor.map (𝟙 A)) = 0 := by
    change (injIdeal Λ).quotientFunctor.map (𝟙 A) ≫ (injIdeal Λ).quotientFunctor.map i = 0
    rw [(injIdeal Λ).quotientFunctor.map_id, Category.id_comp,
      (injIdeal Λ).quotientFunctor_map_eq_zero_iff]
    have hmem : i ≫ 𝟙 I ∈ (injIdeal Λ).hom A I :=
      ObjectProperty.comp_mem_factorIdeal hI i (𝟙 I)
    rwa [Category.comp_id] at hmem
  have hnat : γ.toNatTrans.app I
      ((injStableCovHomObj A).map i ((injIdeal Λ).quotientFunctor.map (𝟙 A))) =
      (γ.toNatTrans.app A ((injIdeal Λ).quotientFunctor.map (𝟙 A))) ≫ i :=
    ConcreteCategory.congr_hom (γ.toNatTrans.naturality i) ((injIdeal Λ).quotientFunctor.map (𝟙 A))
  rw [hinj, map_zero] at hnat
  have hg0 : γ.toNatTrans.app A ((injIdeal Λ).quotientFunctor.map (𝟙 A)) = 0 :=
    (cancel_mono i).mp (hnat.symm.trans zero_comp.symm)
  ext V ubar
  obtain ⟨u, rfl⟩ := (injIdeal Λ).quotientFunctor.map_surjective ubar
  have hnat_u : γ.toNatTrans.app V
      ((injStableCovHomObj A).map u ((injIdeal Λ).quotientFunctor.map (𝟙 A))) =
      (γ.toNatTrans.app A ((injIdeal Λ).quotientFunctor.map (𝟙 A))) ≫ u :=
    ConcreteCategory.congr_hom (γ.toNatTrans.naturality u) ((injIdeal Λ).quotientFunctor.map (𝟙 A))
  have hmap_u : (injStableCovHomObj A).map u ((injIdeal Λ).quotientFunctor.map (𝟙 A)) =
      (injIdeal Λ).quotientFunctor.map u := by
    change (injIdeal Λ).quotientFunctor.map (𝟙 A) ≫ (injIdeal Λ).quotientFunctor.map u =
      (injIdeal Λ).quotientFunctor.map u
    rw [(injIdeal Λ).quotientFunctor.map_id, Category.id_comp]
  rw [hmap_u, hg0] at hnat_u
  exact hnat_u.trans zero_comp

end HomModProjectivesAndInjectives

section LinearControlAutonomy

/-- The projectively stabilized Malgrange functor `(\underline{M, -})` of a homogeneous linear
control system `sys : MatrixLinearSystem D m n`, where `M = MalgrangeModule sys`. -/
noncomputable abbrev malgrangeStableFunctor {D : Type u} [Ring D] {m n : ℕ}
    (sys : MatrixLinearSystem D m n) : ModuleCat.{u} D ⥤ AddCommGrpCat.{u} :=
  stableCovHomObj (ModuleCat.of D (MalgrangeModule sys))

/-- Autonomy as defect of the stabilized Malgrange functor over an arbitrary ring: for any
homogeneous linear control system `A X = 0` over an arbitrary ring `D` with Malgrange module
`M = MalgrangeModule sys`, the Bass-torsion autonomy `\mathfrak{t}(M)` is canonically
`D`-linearly isomorphic to the defect `w(\underline{M, -})` of the projectively stabilized
Malgrange functor. -/
noncomputable def autonomyIsoDefectMalgrangeStable {D : Type u} [Ring D] {m n : ℕ}
    (sys : MatrixLinearSystem D m n) :
    bassTorsion D (MalgrangeModule sys) ≃ₗ[D] defect (malgrangeStableFunctor sys) :=
  (defectStableCovHomLinearEquiv (ModuleCat.of D (MalgrangeModule sys))).symm

/-- Commutative-domain specialization of autonomy via the defect: over any commutative integral
domain `D`, since `MalgrangeModule sys` is finitely presented, its classical torsion submodule
`Submodule.torsion D (MalgrangeModule sys)` (the autonomy of the linear control system) is
canonically `D`-linearly isomorphic to the defect `w(\underline{M, -})` of its projectively
stabilized Malgrange functor. -/
noncomputable def autonomyDomainIsoDefectMalgrangeStable {D : Type u} [CommRing D] [IsDomain D]
    {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    Submodule.torsion D (MalgrangeModule sys) ≃ₗ[D] defect (malgrangeStableFunctor sys) :=
  (LinearEquiv.ofEq _ _ (bassTorsion_eq_torsion_of_finitePresentation D (MalgrangeModule sys)).symm)
    |>.trans (autonomyIsoDefectMalgrangeStable sys)

end LinearControlAutonomy

section SanityChecks

/-- For the torsion `ℤ`-module `ℤ / 2ℤ`, every `ℤ`-linear functional `ℤ / 2ℤ →ₗ[ℤ] ℤ` vanishes,
so its Bass torsion equals the whole module. -/
theorem bassTorsion_zmod_eq_top : bassTorsion ℤ (ZMod 2) = ⊤ := by
  ext x
  simp only [mem_bassTorsion_iff, Submodule.mem_top, iff_true]
  intro h
  have h2 : (2 : ℤ) * h x = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    have hx : (2 : ℤ) • x = 0 := by fin_cases x <;> rfl
    rw [hx, map_zero]
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

/-- Non-vacuity check: the defect `w(\underline{ℤ / 2ℤ, -})` of the projectively stabilized
covariant Hom functor of `ℤ / 2ℤ` is nontrivial. -/
theorem nontrivial_defect_stableCovHom_zmod :
    Nontrivial (defect (stableCovHomObj (ModuleCat.of ℤ (ZMod 2)))) := by
  have : Nontrivial (bassTorsion ℤ (ModuleCat.of ℤ (ZMod 2))) := by
    change Nontrivial (bassTorsion ℤ (ZMod 2))
    rw [bassTorsion_zmod_eq_top]
    exact ⟨⟨0, trivial⟩, ⟨1, trivial⟩, by decide⟩
  exact (defectStableCovHomLinearEquiv (ModuleCat.of ℤ (ZMod 2))).toEquiv.nontrivial

/-- Intended-domain non-vacuity check for autonomy via the defect: for the `1 × 1` linear
control system `2 x = 0` over `ℤ`, the classical torsion autonomy of its Malgrange module
`ℤ / 2ℤ` and the defect `w(\underline{M, -})` of its stabilized Malgrange functor are both
nontrivial. -/
theorem nontrivial_autonomy_two_times_x_system :
    let sys : MatrixLinearSystem ℤ 1 1 := ⟨Matrix.of fun _ _ ↦ (2 : ℤ)⟩
    Nontrivial (Submodule.torsion ℤ (MalgrangeModule sys)) ∧
      Nontrivial (defect (malgrangeStableFunctor sys)) := by
  intro sys
  let e₁ : MalgrangeModule sys := Submodule.Quotient.mk (fun _ : Fin 1 ↦ (1 : ℤ))
  have hne : e₁ ≠ 0 := by
    intro h0
    have hmem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ LinearMap.range (malgrangePresentationMap sys) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases hmem with ⟨y, hy⟩
    have hy0 : y 0 * 2 = 1 := by
      simpa [sys, malgrangePresentationMap_apply] using congrFun hy 0
    omega
  have htor : e₁ ∈ Submodule.torsion ℤ (MalgrangeModule sys) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (2 : ℤ) • e₁ = 0
    change (2 : ℤ) • (LinearMap.range (malgrangePresentationMap sys)).mkQ
      (fun _ : Fin 1 ↦ (1 : ℤ)) = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun _ ↦ 1, ?_⟩
    ext j
    simp [sys, malgrangePresentationMap_apply]
  have hnt : Nontrivial (Submodule.torsion ℤ (MalgrangeModule sys)) :=
    ⟨⟨0, zero_mem _⟩, ⟨e₁, htor⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩
  exact ⟨hnt, Equiv.nontrivial (autonomyDomainIsoDefectMalgrangeStable sys).symm.toEquiv⟩

end SanityChecks

end Papers.arxiv_2403_13520
