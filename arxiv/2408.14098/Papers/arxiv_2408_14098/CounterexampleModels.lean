module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import Papers.arxiv_2408_14098.Defs
public import PaperLib.CategoryTheory.Extriangulated.ExactBridge
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Concrete Small Abelian Models for Standing Non-Vacuity and Errata Counterexamples

This module sets up the canonical small abelian category `FGModuleRepr.{0} ℚ`, the product
category `FinBoolProd := Discrete Bool ⥤ FGModuleRepr.{0} ℚ`, and the linear quiver
representation category `RepA3 := Fin 3 ⥤ FGModuleRepr.{0} ℚ`, together with explicit
projective covers and injective hulls used by the non-vacuity witness and source-errata
counterexamples for `arXiv:2408.14098`.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Opposite ZeroObject

namespace CounterexampleModels

section AbelianSetup

@[expose] public section

/-- Scoped `Preadditive` instance on `FGModuleRepr.{0} ℚ` induced by `FGModuleCat ℚ`. -/
scoped instance instPreadditiveFGModuleRepr : Preadditive (FGModuleRepr.{0} ℚ) :=
  Preadditive.ofFullyFaithful
    (fullyFaithfulInducedFunctor (fun x : FGModuleRepr.{0} ℚ ↦ FGModuleCat.of ℚ x))

/-- Scoped additive-functor instance for `FGModuleRepr.{0} ℚ ⥤ FGModuleCat ℚ`. -/
scoped instance instAdditiveInducedFGModuleRepr :
    (inducedFunctor (fun x : FGModuleRepr.{0} ℚ ↦ FGModuleCat.of ℚ x)).Additive :=
  (fullyFaithfulInducedFunctor
    (fun x : FGModuleRepr.{0} ℚ ↦ FGModuleCat.of ℚ x)).additive_ofFullyFaithful

/-- Scoped additive-functor instance for universe-lifting on `FGModuleCat ℚ`. -/
scoped instance instAdditiveUliftFGModuleCat : (FGModuleCat.ulift.{0, 0} ℚ).Additive where
  map_add {_ _} f g := by ext v; rfl

/-- Scoped additive-functor instance for `FGModuleRepr.embed.{0, 0} ℚ`. -/
scoped instance instAdditiveEmbedFGModuleRepr : (FGModuleRepr.embed.{0, 0} ℚ).Additive :=
  inferInstanceAs
    ((inducedFunctor (fun x : FGModuleRepr.{0} ℚ ↦ FGModuleCat.of ℚ x) ⋙
      FGModuleCat.ulift.{0, 0} ℚ).Additive)

/-- Scoped finite-products instance on `FGModuleRepr.{0} ℚ` via `FGModuleRepr.embed`. -/
scoped instance instHasFiniteProductsFGModuleRepr : HasFiniteProducts (FGModuleRepr.{0} ℚ) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence (FGModuleRepr.embed.{0, 0} ℚ)

/-- Scoped `Abelian` instance on `FGModuleRepr.{0} ℚ` transferred along `FGModuleRepr.embed`. -/
noncomputable scoped instance instAbelianFGModuleRepr : Abelian (FGModuleRepr.{0} ℚ) :=
  abelianOfEquivalence (FGModuleRepr.embed.{0, 0} ℚ)

/-- The small abelian category of pairs of finite-dimensional `ℚ`-vector spaces. -/
abbrev FinBoolProd : Type := Discrete Bool ⥤ FGModuleRepr.{0} ℚ

/-- The small abelian category of finite-dimensional `ℚ`-representations of the linear quiver
`0 → 1 → 2` (`Fin 3`). -/
abbrev RepA3 : Type := Fin 3 ⥤ FGModuleRepr.{0} ℚ

end

end AbelianSetup

public section

/-- One-dimensional `ℚ`-vector space object in `FGModuleRepr.{0} ℚ`. -/
@[expose]
noncomputable def fgOne : FGModuleRepr.{0} ℚ := FGModuleRepr.ofFinite ℚ ℚ

/-- Linear equivalence identifying `fgOne` with `ℚ`. -/
noncomputable def fgOneEquiv : fgOne ≃ₗ[ℚ] ℚ := FGModuleRepr.ofFiniteEquiv ℚ ℚ

/-- Construct a morphism in `FGModuleRepr.{0} ℚ` from a `ℚ`-linear map. -/
@[expose]
noncomputable def fgHomMk {A B : FGModuleRepr.{0} ℚ} (φ : A →ₗ[ℚ] B) : A ⟶ B :=
  ⟨FGModuleCat.ofHom φ⟩

/-- Underlying `ℚ`-linear map of a morphism in `FGModuleRepr.{0} ℚ`. -/
@[expose]
def fgToLinearMap {A B : FGModuleRepr.{0} ℚ} (f : A ⟶ B) : A →ₗ[ℚ] B :=
  f.hom.hom.hom

/-- Extensionality for morphisms in `FGModuleRepr.{0} ℚ`. -/
@[scoped ext]
lemma fgHom_ext {A B : FGModuleRepr.{0} ℚ} {f g : A ⟶ B}
    (h : fgToLinearMap f = fgToLinearMap g) : f = g :=
  InducedCategory.hom_ext (FGModuleCat.hom_ext h)

@[simp]
lemma fgToLinearMap_homMk {A B : FGModuleRepr.{0} ℚ} (φ : A →ₗ[ℚ] B) :
    fgToLinearMap (fgHomMk φ) = φ := rfl

@[simp]
lemma fgToLinearMap_id (A : FGModuleRepr.{0} ℚ) :
    fgToLinearMap (𝟙 A) = LinearMap.id := rfl

@[simp]
lemma fgToLinearMap_comp {A B D : FGModuleRepr.{0} ℚ} (f : A ⟶ B) (g : B ⟶ D) :
    fgToLinearMap (f ≫ g) = (fgToLinearMap g).comp (fgToLinearMap f) := rfl

@[simp]
lemma fgToLinearMap_zero (A B : FGModuleRepr.{0} ℚ) :
    fgToLinearMap (0 : A ⟶ B) = 0 := rfl

@[simp]
lemma fgToLinearMap_add {A B : FGModuleRepr.{0} ℚ} (f g : A ⟶ B) :
    fgToLinearMap (f + g) = fgToLinearMap f + fgToLinearMap g := rfl

/-- Monomorphisms in `FGModuleRepr.{0} ℚ` coincide with injective linear maps. -/
lemma fgMono_iff_injective {A B : FGModuleRepr.{0} ℚ} (f : A ⟶ B) :
    Mono f ↔ Function.Injective (fgToLinearMap f) := by
  let E := FGModuleRepr.embed.{0, 0} ℚ
  let U := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have h1 : Mono f ↔ Mono (E.map f) := ⟨fun _ ↦ inferInstance, fun h ↦ E.mono_of_mono_map h⟩
  have h2 : Mono (E.map f) ↔ Mono (U.map (E.map f)) :=
    ⟨fun _ ↦ inferInstance, fun h ↦ U.mono_of_mono_map h⟩
  rw [h1, h2, ModuleCat.mono_iff_injective]
  change Function.Injective (ULift.moduleEquiv.symm ∘ fgToLinearMap f ∘ ULift.moduleEquiv) ↔ _
  simp

/-- Epimorphisms in `FGModuleRepr.{0} ℚ` coincide with surjective linear maps. -/
lemma fgEpi_iff_surjective {A B : FGModuleRepr.{0} ℚ} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective (fgToLinearMap f) := by
  let E := FGModuleRepr.embed.{0, 0} ℚ
  let U := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have h1 : Epi f ↔ Epi (E.map f) := ⟨fun _ ↦ inferInstance, fun h ↦ E.epi_of_epi_map h⟩
  have h2 : Epi (E.map f) ↔ Epi (U.map (E.map f)) :=
    ⟨fun _ ↦ inferInstance, fun h ↦ U.epi_of_epi_map h⟩
  rw [h1, h2, ModuleCat.epi_iff_surjective]
  change Function.Surjective (ULift.moduleEquiv.symm ∘ fgToLinearMap f ∘ ULift.moduleEquiv) ↔ _
  simp

/-- Every monomorphism in `FGModuleRepr.{0} ℚ` splits. -/
lemma fg_isSplitMono_of_mono {A B : FGModuleRepr.{0} ℚ} (f : A ⟶ B) [Mono f] :
    IsSplitMono f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (fgToLinearMap f)
    (LinearMap.ker_eq_bot.mpr ((fgMono_iff_injective f).mp inferInstance))
  exact ⟨⟨fgHomMk g, by ext x; exact congrArg (fun m : A →ₗ[ℚ] A ↦ m x) hg⟩⟩

/-- Every epimorphism in `FGModuleRepr.{0} ℚ` splits. -/
lemma fg_isSplitEpi_of_epi {A B : FGModuleRepr.{0} ℚ} (f : A ⟶ B) [Epi f] :
    IsSplitEpi f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (fgToLinearMap f)
    (LinearMap.range_eq_top.mpr ((fgEpi_iff_surjective f).mp inferInstance))
  exact ⟨⟨fgHomMk g, by ext x; exact congrArg (fun m : B →ₗ[ℚ] B ↦ m x) hg⟩⟩

/-- Linear equivalence induced by an isomorphism in `FGModuleRepr.{0} ℚ`. -/
noncomputable def fgEquivOfIso {A B : FGModuleRepr.{0} ℚ} (e : A ≅ B) : A ≃ₗ[ℚ] B where
  toFun := fgToLinearMap e.hom
  invFun := fgToLinearMap e.inv
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    have h := congrArg (fun k ↦ fgToLinearMap k x) e.hom_inv_id
    rw [fgToLinearMap_comp, fgToLinearMap_id] at h
    exact h
  right_inv x := by
    have h := congrArg (fun k ↦ fgToLinearMap k x) e.inv_hom_id
    rw [fgToLinearMap_comp, fgToLinearMap_id] at h
    exact h

lemma fg_finrank_eq_of_iso {A B : FGModuleRepr.{0} ℚ} (e : A ≅ B) :
    Module.finrank ℚ A = Module.finrank ℚ B :=
  (fgEquivOfIso e).finrank_eq

lemma fg_zero_subsingleton : Subsingleton (0 : FGModuleRepr.{0} ℚ) := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 := congrArg fgToLinearMap ((isZero_zero (FGModuleRepr.{0} ℚ)).eq_of_src (𝟙 0) 0)
  have hx := congrArg (fun m : _ →ₗ[ℚ] _ ↦ m x) h1
  have hy := congrArg (fun m : _ →ₗ[ℚ] _ ↦ m y) h1
  simp only [fgToLinearMap_id, LinearMap.id_apply, fgToLinearMap_zero, LinearMap.zero_apply]
    at hx hy
  exact hx.trans hy.symm

lemma fg_finrank_zero : Module.finrank ℚ (0 : FGModuleRepr.{0} ℚ) = 0 := by
  have h0 : Subsingleton (0 : FGModuleRepr.{0} ℚ) := fg_zero_subsingleton
  exact Module.finrank_zero_of_subsingleton

lemma fg_finrank_one : Module.finrank ℚ fgOne = 1 :=
  fgOneEquiv.finrank_eq.trans (Module.finrank_self (R := ℚ))

lemma fg_id_ne_zero_fgOne : (𝟙 fgOne : fgOne ⟶ fgOne) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f ↦ fgOneEquiv (fgToLinearMap f (fgOneEquiv.symm 1))) h
  simp at h1

lemma fg_finrank_biprod (A B : FGModuleRepr.{0} ℚ) :
    Module.finrank ℚ (A ⊞ B : FGModuleRepr.{0} ℚ) =
      Module.finrank ℚ A + Module.finrank ℚ B := by
  let e : (A ⊞ B : FGModuleRepr.{0} ℚ) ≃ₗ[ℚ] A × B :=
    { toFun := fun v ↦ (fgToLinearMap biprod.fst v, fgToLinearMap biprod.snd v)
      invFun := fun p ↦ fgToLinearMap biprod.inl p.1 + fgToLinearMap biprod.inr p.2
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun v ↦ by
        have h := congrArg (fun f ↦ fgToLinearMap f v) (biprod.total (X := A) (Y := B))
        rw [fgToLinearMap_add, fgToLinearMap_comp, fgToLinearMap_comp, fgToLinearMap_id] at h
        exact h
      right_inv := fun p ↦ by
        ext
        · have h1 := congrArg (fun f ↦ fgToLinearMap f p.1) (biprod.inl_fst (X := A) (Y := B))
          have h2 := congrArg (fun f ↦ fgToLinearMap f p.2) (biprod.inr_fst (X := A) (Y := B))
          simp only [fgToLinearMap_comp, fgToLinearMap_id, fgToLinearMap_zero,
            LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
          simp [h1, h2]
        · have h1 := congrArg (fun f ↦ fgToLinearMap f p.1) (biprod.inl_snd (X := A) (Y := B))
          have h2 := congrArg (fun f ↦ fgToLinearMap f p.2) (biprod.inr_snd (X := A) (Y := B))
          simp only [fgToLinearMap_comp, fgToLinearMap_id, fgToLinearMap_zero,
            LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
          simp [h1, h2] }
  exact e.finrank_eq.trans Module.finrank_prod

lemma fg_finrank_shortExact {S : ShortComplex (FGModuleRepr.{0} ℚ)} (hS : S.ShortExact) :
    Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ = Module.finrank ℚ S.X₂ := by
  have := hS.mono_f
  obtain ⟨r, hr⟩ := fg_isSplitMono_of_mono S.f
  let sp := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
  let e : S.X₂ ≃ₗ[ℚ] S.X₁ × S.X₃ :=
    { toFun := fun v ↦ (fgToLinearMap sp.r v, fgToLinearMap S.g v)
      invFun := fun p ↦ fgToLinearMap S.f p.1 + fgToLinearMap sp.s p.2
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun v ↦ by
        have h := congrArg (fun m ↦ fgToLinearMap m v) sp.id
        rw [fgToLinearMap_add, fgToLinearMap_comp, fgToLinearMap_comp, fgToLinearMap_id] at h
        exact h
      right_inv := fun p ↦ by
        ext
        · have h1 := congrArg (fun m ↦ fgToLinearMap m p.1) sp.f_r
          have h2 := congrArg (fun m ↦ fgToLinearMap m p.2) sp.s_r
          simp only [fgToLinearMap_comp, fgToLinearMap_id, fgToLinearMap_zero,
            LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
          simp [h1, h2]
        · have h1 := congrArg (fun m ↦ fgToLinearMap m p.1) S.zero
          have h2 := congrArg (fun m ↦ fgToLinearMap m p.2) sp.s_g
          simp only [fgToLinearMap_comp, fgToLinearMap_id, fgToLinearMap_zero,
            LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
          simp [h1, h2] }
  exact (e.finrank_eq.trans Module.finrank_prod).symm

lemma eval_preservesBinaryBiproducts {J : Type} [SmallCategory J] (j : J) :
    PreservesBinaryBiproducts ((evaluation J (FGModuleRepr.{0} ℚ)).obj j) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

/-- Evaluation of a binary biproduct of `FGModuleRepr.{0} ℚ`-valued functors at `j`. -/
noncomputable def functor_eval_biprod_iso {J : Type} [SmallCategory J]
    (M N : J ⥤ FGModuleRepr.{0} ℚ) (j : J) :
    (M ⊞ N).obj j ≅ M.obj j ⊞ N.obj j :=
  have := eval_preservesBinaryBiproducts (J := J) j
  have := this.preserves (X := M) (Y := N)
  Functor.mapBiprod ((evaluation J (FGModuleRepr.{0} ℚ)).obj j) M N

lemma functor_eval_biprod_finrank {J : Type} [SmallCategory J]
    (M N : J ⥤ FGModuleRepr.{0} ℚ) (j : J) :
    Module.finrank ℚ ((M ⊞ N).obj j) =
      Module.finrank ℚ (M.obj j) + Module.finrank ℚ (N.obj j) :=
  (fg_finrank_eq_of_iso (functor_eval_biprod_iso M N j)).trans (fg_finrank_biprod _ _)

lemma functor_evaluation_shortExact {J : Type} [SmallCategory J]
    {A B D : J ⥤ FGModuleRepr.{0} ℚ} {x : A ⟶ B} {y : B ⟶ D}
    {δ : (ExtriangulatedStructure.abelian (J ⥤ FGModuleRepr.{0} ℚ)).EObj D A}
    (htri : (ExtriangulatedStructure.abelian (J ⥤ FGModuleRepr.{0} ℚ)).IsETriangle x y δ)
    (j : J) :
    (ShortComplex.mk (x.app j) (y.app j)
      (congrArg (fun η : A ⟶ D ↦ η.app j) htri.comp_eq_zero)).ShortExact := by
  obtain ⟨_, hs⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_iff x y).mp ⟨δ, htri⟩
  exact hs.map_of_exact ((evaluation J (FGModuleRepr.{0} ℚ)).obj j)

lemma functor_isETriangle_of_forall_eval {J : Type} [SmallCategory J]
    {A B D : J ⥤ FGModuleRepr.{0} ℚ} (x : A ⟶ B) (y : B ⟶ D) (h : x ≫ y = 0)
    (hs : ∀ j : J, (ShortComplex.mk (x.app j) (y.app j)
      (congrArg (fun η : A ⟶ D ↦ η.app j) h)).ShortExact) :
    ∃ δ : (ExtriangulatedStructure.abelian (J ⥤ FGModuleRepr.{0} ℚ)).EObj D A,
      (ExtriangulatedStructure.abelian (J ⥤ FGModuleRepr.{0} ℚ)).IsETriangle x y δ :=
  (ExtriangulatedStructure.abelian_exists_isETriangle_iff x y).mpr
    ⟨h, ShortComplex.shortExact_of_forall_evaluation _ hs⟩

lemma fg_shortExact_inl_snd (A B : FGModuleRepr.{0} ℚ) :
    (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd).ShortExact := by
  obtain ⟨_, hs⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_iff
    (biprod.inl : A ⟶ A ⊞ B) biprod.snd).mp
    ⟨0, (ExtriangulatedStructure.abelian _).isETriangle_zero A B⟩
  exact hs

lemma fg_shortExact_inr_fst (A B : FGModuleRepr.{0} ℚ) :
    (ShortComplex.mk (biprod.inr : B ⟶ A ⊞ B) biprod.fst biprod.inr_fst).ShortExact :=
  ({ r := biprod.snd, s := biprod.inl, f_r := biprod.inr_snd, s_g := biprod.inl_fst,
     id := by rw [add_comm]; exact biprod.total } : ShortComplex.Splitting _).shortExact

lemma fg_shortExact_zero_id (A : FGModuleRepr.{0} ℚ) :
    (ShortComplex.mk (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ A) (𝟙 A) zero_comp).ShortExact :=
  ({ r := (0 : A ⟶ 0), s := 𝟙 A, f_r := (isZero_zero _).eq_of_src _ _,
     s_g := Category.id_comp _, id := by simp } : ShortComplex.Splitting _).shortExact

lemma fg_shortExact_id_zero (A : FGModuleRepr.{0} ℚ) :
    (ShortComplex.mk (𝟙 A) (0 : A ⟶ (0 : FGModuleRepr.{0} ℚ)) comp_zero).ShortExact :=
  ({ r := 𝟙 A, s := (0 : 0 ⟶ A), f_r := Category.comp_id _,
     s_g := (isZero_zero _).eq_of_src _ _, id := by simp } : ShortComplex.Splitting _).shortExact

/-! ### `RepA3` Construction, Hulls, Covers, and Direct-Sum Helpers -/

/-- The unique arrow `0 ⟶ 1` in `Fin 3`. -/
abbrev fin3_01 : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
/-- The unique arrow `1 ⟶ 2` in `Fin 3`. -/
abbrev fin3_12 : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
/-- The unique arrow `0 ⟶ 2` in `Fin 3`. -/
abbrev fin3_02 : (0 : Fin 3) ⟶ 2 := homOfLE (by decide)

lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, hi⟩ => absurd hi (Nat.not_lt_of_le (Nat.le_add_left 3 _))

/-- Vertex assignment for a representation `A₀ ⟶ A₁ ⟶ A₂` in `RepA3`. -/
@[expose]
def repA3Obj (A₀ A₁ A₂ : FGModuleRepr.{0} ℚ) : Fin 3 → FGModuleRepr.{0} ℚ
  | ⟨0, _⟩ => A₀
  | ⟨1, _⟩ => A₁
  | ⟨2, _⟩ => A₂
  | ⟨_ + 3, hi⟩ => absurd hi (Nat.not_lt_of_le (Nat.le_add_left 3 _))

/-- Arrow assignment for a representation `A₀ \xrightarrow{f₀₁} A₁ \xrightarrow{f₁₂} A₂` in
`RepA3`. -/
@[expose]
def mkRepA3Map {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) (i j : Fin 3) (h : i ⟶ j) :
    repA3Obj A₀ A₁ A₂ i ⟶ repA3Obj A₀ A₁ A₂ j :=
  match i, j, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 A₀
  | ⟨0, _⟩, ⟨1, _⟩, _ => f₀₁
  | ⟨0, _⟩, ⟨2, _⟩, _ => f₀₁ ≫ f₁₂
  | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 A₁
  | ⟨1, _⟩, ⟨2, _⟩, _ => f₁₂
  | ⟨2, _⟩, ⟨2, _⟩, _ => 𝟙 A₂
  | ⟨1, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h =>
      by exfalso; have hle := Fin.le_def.mp h.le; dsimp at hle; omega
  | ⟨_ + 3, hi⟩, _, _ => absurd hi (Nat.not_lt_of_le (Nat.le_add_left 3 _))
  | _, ⟨_ + 3, hj⟩, _ => absurd hj (Nat.not_lt_of_le (Nat.le_add_left 3 _))

/-- Construct an object `A₀ \xrightarrow{f₀₁} A₁ \xrightarrow{f₁₂} A₂` of `RepA3`. -/
@[expose]
def mkRepA3 {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : RepA3 where
  obj := repA3Obj A₀ A₁ A₂
  map {i j} h := mkRepA3Map f₀₁ f₁₂ i j h
  map_id := by rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl | _ + 3 => omega
  map_comp := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ f g
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 1 | 0, 2, 2
    | 1, 1, 1 | 1, 1, 2 | 1, 2, 2 | 2, 2, 2 =>
      dsimp [mkRepA3Map, repA3Obj]
      simp only [Category.id_comp, Category.comp_id]
    | 0, 1, 2 => rfl
    | 1, 0, _ | 2, 0, _ | 2, 1, _ =>
      exfalso; have hle := Fin.le_def.mp f.le; dsimp at hle; omega
    | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 1, 2, 0 | 1, 2, 1 =>
      exfalso; have hle := Fin.le_def.mp g.le; dsimp at hle; omega
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

@[simp] lemma mkRepA3_obj_zero {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).obj 0 = A₀ := rfl
@[simp] lemma mkRepA3_obj_one {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).obj 1 = A₁ := rfl
@[simp] lemma mkRepA3_obj_two {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).obj 2 = A₂ := rfl
@[simp] lemma mkRepA3_map_01 {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).map fin3_01 = f₀₁ := rfl
@[simp] lemma mkRepA3_map_12 {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).map fin3_12 = f₁₂ := rfl
@[simp] lemma mkRepA3_map_02 {A₀ A₁ A₂ : FGModuleRepr.{0} ℚ}
    (f₀₁ : A₀ ⟶ A₁) (f₁₂ : A₁ ⟶ A₂) : (mkRepA3 f₀₁ f₁₂).map fin3_02 = f₀₁ ≫ f₁₂ := rfl

/-- Construct a morphism in `RepA3` from components `(φ₀, φ₁, φ₂)` commuting with the two arrows. -/
@[expose]
def mkRepA3Hom {A B : RepA3}
    (φ₀ : A.obj 0 ⟶ B.obj 0) (φ₁ : A.obj 1 ⟶ B.obj 1) (φ₂ : A.obj 2 ⟶ B.obj 2)
    (h₀₁ : A.map fin3_01 ≫ φ₁ = φ₀ ≫ B.map fin3_01)
    (h₁₂ : A.map fin3_12 ≫ φ₂ = φ₁ ≫ B.map fin3_12) : A ⟶ B where
  app | ⟨0, _⟩ => φ₀ | ⟨1, _⟩ => φ₁ | ⟨2, _⟩ => φ₂
      | ⟨_ + 3, hi⟩ => absurd hi (Nat.not_lt_of_le (Nat.le_add_left 3 _))
  naturality := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ f
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp
    | 0, 1 => have : f = fin3_01 := Subsingleton.elim _ _; subst this; exact h₀₁
    | 1, 2 => have : f = fin3_12 := Subsingleton.elim _ _; subst this; exact h₁₂
    | 0, 2 =>
      have hf : f = fin3_01 ≫ fin3_12 := Subsingleton.elim _ _
      rw [hf, A.map_comp, B.map_comp, Category.assoc, h₁₂, ← Category.assoc, h₀₁, Category.assoc]
    | 1, 0 | 2, 0 | 2, 1 => exfalso; have hle := Fin.le_def.mp f.le; dsimp at hle; omega
    | _ + 3, _ | _, _ + 3 => omega

@[simp] lemma mkRepA3Hom_app_zero {A B : RepA3}
    (φ₀ : A.obj 0 ⟶ B.obj 0) (φ₁ : A.obj 1 ⟶ B.obj 1) (φ₂ : A.obj 2 ⟶ B.obj 2)
    h₀₁ h₁₂ : (mkRepA3Hom φ₀ φ₁ φ₂ h₀₁ h₁₂).app 0 = φ₀ := rfl
@[simp] lemma mkRepA3Hom_app_one {A B : RepA3}
    (φ₀ : A.obj 0 ⟶ B.obj 0) (φ₁ : A.obj 1 ⟶ B.obj 1) (φ₂ : A.obj 2 ⟶ B.obj 2)
    h₀₁ h₁₂ : (mkRepA3Hom φ₀ φ₁ φ₂ h₀₁ h₁₂).app 1 = φ₁ := rfl
@[simp] lemma mkRepA3Hom_app_two {A B : RepA3}
    (φ₀ : A.obj 0 ⟶ B.obj 0) (φ₁ : A.obj 1 ⟶ B.obj 1) (φ₂ : A.obj 2 ⟶ B.obj 2)
    h₀₁ h₁₂ : (mkRepA3Hom φ₀ φ₁ φ₂ h₀₁ h₁₂).app 2 = φ₂ := rfl

lemma repA3_hom_ext {A B : RepA3} {f g : A ⟶ B}
    (h₀ : f.app 0 = g.app 0) (h₁ : f.app 1 = g.app 1) (h₂ : f.app 2 = g.app 2) : f = g :=
  NatTrans.ext (funext (fin3_forall h₀ h₁ h₂))

lemma repA3_eval_zero_isZero (i : Fin 3) : IsZero ((0 : RepA3).obj i) :=
  ((evaluation (Fin 3) (FGModuleRepr.{0} ℚ)).obj i).map_isZero (isZero_zero RepA3)

lemma repA3_map_02_eq (A : RepA3) : A.map fin3_02 = A.map fin3_01 ≫ A.map fin3_12 := by
  rw [← A.map_comp, Subsingleton.elim (fin3_01 ≫ fin3_12) fin3_02]

lemma repA3_isInjective_of_epi {B : RepA3}
    (h01 : Epi (B.map fin3_01)) (h12 : Epi (B.map fin3_12)) :
    IsInjective (ExtriangulatedStructure.abelian RepA3) B := by
  intro A D E x y δ htri f
  have := (functor_evaluation_shortExact htri 0).mono_f
  have := (functor_evaluation_shortExact htri 1).mono_f
  have := (functor_evaluation_shortExact htri 2).mono_f
  obtain ⟨r₀, hr₀⟩ := fg_isSplitMono_of_mono (x.app 0)
  obtain ⟨r₁, hr₁⟩ := fg_isSplitMono_of_mono (x.app 1)
  obtain ⟨r₂, hr₂⟩ := fg_isSplitMono_of_mono (x.app 2)
  obtain ⟨s₀₁, hs₀₁⟩ := fg_isSplitEpi_of_epi (B.map fin3_01)
  obtain ⟨s₁₂, hs₁₂⟩ := fg_isSplitEpi_of_epi (B.map fin3_12)
  let g₂ : D.obj 2 ⟶ B.obj 2 := r₂ ≫ f.app 2
  let g₁ : D.obj 1 ⟶ B.obj 1 :=
    r₁ ≫ f.app 1 + (𝟙 (D.obj 1) - r₁ ≫ x.app 1) ≫ D.map fin3_12 ≫ g₂ ≫ s₁₂
  let g₀ : D.obj 0 ⟶ B.obj 0 :=
    r₀ ≫ f.app 0 + (𝟙 (D.obj 0) - r₀ ≫ x.app 0) ≫ D.map fin3_01 ≫ g₁ ≫ s₀₁
  have hx2 : x.app 2 ≫ g₂ = f.app 2 := by dsimp [g₂]; rw [← Category.assoc, hr₂, Category.id_comp]
  have hx1 : x.app 1 ≫ g₁ = f.app 1 := by
    simp only [g₁, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hr₁, Category.id_comp, sub_self, zero_comp, add_zero]
  have hx0 : x.app 0 ≫ g₀ = f.app 0 := by
    simp only [g₀, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hr₀, Category.id_comp, sub_self, zero_comp, add_zero]
  have hnat12 : D.map fin3_12 ≫ g₂ = g₁ ≫ B.map fin3_12 := by
    simp only [g₁, Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      hs₁₂, Category.comp_id]
    have h1 : r₁ ≫ f.app 1 ≫ B.map fin3_12 = r₁ ≫ x.app 1 ≫ D.map fin3_12 ≫ g₂ := by
      rw [← f.naturality fin3_12, ← hx2, ← x.naturality_assoc fin3_12]
    rw [h1]; abel
  have hnat01 : D.map fin3_01 ≫ g₁ = g₀ ≫ B.map fin3_01 := by
    simp only [g₀, Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      hs₀₁, Category.comp_id]
    have h0 : r₀ ≫ f.app 0 ≫ B.map fin3_01 = r₀ ≫ x.app 0 ≫ D.map fin3_01 ≫ g₁ := by
      rw [← f.naturality fin3_01, ← hx1, ← x.naturality_assoc fin3_01]
    rw [h0]; abel
  refine ⟨mkRepA3Hom g₀ g₁ g₂ hnat01 hnat12, repA3_hom_ext ?_ ?_ ?_⟩ <;> simp [hx0, hx1, hx2]

lemma repA3_isProjective_of_mono {B : RepA3}
    (h01 : Mono (B.map fin3_01)) (h12 : Mono (B.map fin3_12)) :
    IsProjective (ExtriangulatedStructure.abelian RepA3) B := by
  intro A D E x y δ htri f
  have := (functor_evaluation_shortExact htri 0).epi_g
  have := (functor_evaluation_shortExact htri 1).epi_g
  have := (functor_evaluation_shortExact htri 2).epi_g
  obtain ⟨s₀, hs₀⟩ := fg_isSplitEpi_of_epi (y.app 0)
  obtain ⟨s₁, hs₁⟩ := fg_isSplitEpi_of_epi (y.app 1)
  obtain ⟨s₂, hs₂⟩ := fg_isSplitEpi_of_epi (y.app 2)
  obtain ⟨r₀₁, hr₀₁⟩ := fg_isSplitMono_of_mono (B.map fin3_01)
  obtain ⟨r₁₂, hr₁₂⟩ := fg_isSplitMono_of_mono (B.map fin3_12)
  let g₀ : B.obj 0 ⟶ D.obj 0 := f.app 0 ≫ s₀
  let g₁ : B.obj 1 ⟶ D.obj 1 :=
    f.app 1 ≫ s₁ + r₀₁ ≫ g₀ ≫ D.map fin3_01 ≫ (𝟙 (D.obj 1) - y.app 1 ≫ s₁)
  let g₂ : B.obj 2 ⟶ D.obj 2 :=
    f.app 2 ≫ s₂ + r₁₂ ≫ g₁ ≫ D.map fin3_12 ≫ (𝟙 (D.obj 2) - y.app 2 ≫ s₂)
  have hy0 : g₀ ≫ y.app 0 = f.app 0 := by dsimp [g₀]; rw [Category.assoc, hs₀, Category.comp_id]
  have hy1 : g₁ ≫ y.app 1 = f.app 1 := by
    simp only [g₁, Preadditive.add_comp, Category.assoc, Preadditive.sub_comp, Category.id_comp,
      hs₁, Category.comp_id, sub_self, comp_zero, add_zero]
  have hy2 : g₂ ≫ y.app 2 = f.app 2 := by
    simp only [g₂, Preadditive.add_comp, Category.assoc, Preadditive.sub_comp, Category.id_comp,
      hs₂, Category.comp_id, sub_self, comp_zero, add_zero]
  have hnat01 : B.map fin3_01 ≫ g₁ = g₀ ≫ D.map fin3_01 := by
    simp only [g₁, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hr₀₁, Category.id_comp]
    have h0 : (B.map fin3_01 ≫ f.app 1) ≫ s₁ = ((g₀ ≫ D.map fin3_01) ≫ y.app 1) ≫ s₁ := by
      rw [f.naturality fin3_01, ← hy0]
      simp only [Category.assoc, y.naturality_assoc]
    rw [h0]; abel
  have hnat12 : B.map fin3_12 ≫ g₂ = g₁ ≫ D.map fin3_12 := by
    simp only [g₂, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hr₁₂, Category.id_comp]
    have h1 : (B.map fin3_12 ≫ f.app 2) ≫ s₂ = ((g₁ ≫ D.map fin3_12) ≫ y.app 2) ≫ s₂ := by
      rw [f.naturality fin3_12, ← hy1]
      simp only [Category.assoc, y.naturality_assoc]
    rw [h1]; abel
  refine ⟨mkRepA3Hom g₀ g₁ g₂ hnat01 hnat12, repA3_hom_ext ?_ ?_ ?_⟩ <;> simp [hy0, hy1, hy2]

lemma repA3_injective_hull (A : RepA3) :
    ∃ (I B : RepA3) (x : A ⟶ I) (y : I ⟶ B)
      (δ : (ExtriangulatedStructure.abelian RepA3).EObj B A),
      (ExtriangulatedStructure.abelian RepA3).IsETriangle x y δ ∧
      Epi (I.map fin3_01) ∧ Epi (I.map fin3_12) ∧
      IsInjective (ExtriangulatedStructure.abelian RepA3) I := by
  let I : RepA3 := mkRepA3 (biprod.snd : A.obj 0 ⊞ (A.obj 1 ⊞ A.obj 2) ⟶ A.obj 1 ⊞ A.obj 2)
    (biprod.snd : A.obj 1 ⊞ A.obj 2 ⟶ A.obj 2)
  have h01 : Epi (I.map fin3_01) := by change Epi biprod.snd; infer_instance
  have h12 : Epi (I.map fin3_12) := by change Epi biprod.snd; infer_instance
  let ι : A ⟶ I := mkRepA3Hom
    (biprod.lift (𝟙 (A.obj 0)) (biprod.lift (A.map fin3_01) (A.map fin3_02)))
    (biprod.lift (𝟙 (A.obj 1)) (A.map fin3_12)) (𝟙 (A.obj 2))
    (by apply biprod.hom_ext <;> simp [I, repA3_map_02_eq])
    (by simp [I])
  have : ∀ i : Fin 3, Mono (ι.app i) := fin3_forall
    (IsSplitMono.mk' ⟨biprod.fst, biprod.lift_fst _ _⟩).mono
    (IsSplitMono.mk' ⟨biprod.fst, biprod.lift_fst _ _⟩).mono
    (by change Mono (𝟙 (A.obj 2)); infer_instance)
  have : Mono ι := NatTrans.mono_of_mono_app ι
  obtain ⟨δ, htri⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
    (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι))).mpr
    (TauCeti.cokernelSequence_shortExact ι)
  exact ⟨I, cokernel ι, ι, cokernel.π ι, δ, htri, h01, h12, repA3_isInjective_of_epi h01 h12⟩

lemma repA3_projective_cover (A : RepA3) :
    ∃ (B P : RepA3) (x : B ⟶ P) (y : P ⟶ A)
      (δ : (ExtriangulatedStructure.abelian RepA3).EObj A B),
      (ExtriangulatedStructure.abelian RepA3).IsETriangle x y δ ∧
      Mono (P.map fin3_01) ∧ Mono (P.map fin3_12) ∧
      IsProjective (ExtriangulatedStructure.abelian RepA3) P := by
  let P : RepA3 := mkRepA3 (biprod.inl : A.obj 0 ⟶ A.obj 0 ⊞ A.obj 1)
    (biprod.inl : A.obj 0 ⊞ A.obj 1 ⟶ (A.obj 0 ⊞ A.obj 1) ⊞ A.obj 2)
  have h01 : Mono (P.map fin3_01) := by change Mono biprod.inl; infer_instance
  have h12 : Mono (P.map fin3_12) := by change Mono biprod.inl; infer_instance
  let π : P ⟶ A := mkRepA3Hom (𝟙 (A.obj 0)) (biprod.desc (A.map fin3_01) (𝟙 (A.obj 1)))
    (biprod.desc (biprod.desc (A.map fin3_02) (A.map fin3_12)) (𝟙 (A.obj 2)))
    (by simp [P])
    (by apply biprod.hom_ext' <;> simp [P, repA3_map_02_eq])
  have : ∀ i : Fin 3, Epi (π.app i) := fin3_forall
    (by change Epi (𝟙 (A.obj 0)); infer_instance)
    (IsSplitEpi.mk' ⟨biprod.inr, biprod.inr_desc _ _⟩).epi
    (IsSplitEpi.mk' ⟨biprod.inr, biprod.inr_desc _ _⟩).epi
  have : Epi π := NatTrans.epi_of_epi_app π
  obtain ⟨δ, htri⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
    (ShortComplex.mk (kernel.ι π) π (kernel.condition π))).mpr
    (TauCeti.kernelSequence_shortExact π)
  exact ⟨kernel π, P, kernel.ι π, π, δ, htri, h01, h12, repA3_isProjective_of_mono h01 h12⟩

lemma repA3_hasEnoughInjectives :
    HasEnoughInjectives (ExtriangulatedStructure.abelian RepA3) := fun A ↦ by
  obtain ⟨I, B, x, y, δ, htri, _, _, hI⟩ := repA3_injective_hull A
  exact ⟨I, B, x, y, δ, htri, hI⟩

lemma repA3_hasEnoughProjectives :
    HasEnoughProjectives (ExtriangulatedStructure.abelian RepA3) := fun A ↦ by
  obtain ⟨B, P, x, y, δ, htri, _, _, hP⟩ := repA3_projective_cover A
  exact ⟨B, P, x, y, δ, htri, hP⟩

lemma repA3_epi_of_isInjective {B : RepA3}
    (hB : IsInjective (ExtriangulatedStructure.abelian RepA3) B) :
    Epi (B.map fin3_01) ∧ Epi (B.map fin3_12) := by
  obtain ⟨I, _, x, _, _, htri, _, _, _⟩ := repA3_injective_hull B
  obtain ⟨r, hr⟩ := hB htri (𝟙 B)
  obtain ⟨s₀₁, hs₀₁⟩ := fg_isSplitEpi_of_epi (I.map fin3_01)
  obtain ⟨s₁₂, hs₁₂⟩ := fg_isSplitEpi_of_epi (I.map fin3_12)
  refine ⟨(IsSplitEpi.mk' ⟨x.app 1 ≫ s₀₁ ≫ r.app 0, ?_⟩).epi,
      (IsSplitEpi.mk' ⟨x.app 2 ≫ s₁₂ ≫ r.app 1, ?_⟩).epi⟩
  · rw [Category.assoc, Category.assoc, ← r.naturality fin3_01, ← Category.assoc s₀₁, hs₀₁,
      Category.id_comp]; exact congrArg (fun η : B ⟶ B ↦ η.app 1) hr
  · rw [Category.assoc, Category.assoc, ← r.naturality fin3_12, ← Category.assoc s₁₂, hs₁₂,
      Category.id_comp]; exact congrArg (fun η : B ⟶ B ↦ η.app 2) hr

lemma repA3_mono_of_isProjective {B : RepA3}
    (hB : IsProjective (ExtriangulatedStructure.abelian RepA3) B) :
    Mono (B.map fin3_01) ∧ Mono (B.map fin3_12) := by
  obtain ⟨_, P, _, y, _, htri, _, _, _⟩ := repA3_projective_cover B
  obtain ⟨s, hs⟩ := hB htri (𝟙 B)
  obtain ⟨r₀₁, hr₀₁⟩ := fg_isSplitMono_of_mono (P.map fin3_01)
  obtain ⟨r₁₂, hr₁₂⟩ := fg_isSplitMono_of_mono (P.map fin3_12)
  refine ⟨(IsSplitMono.mk' ⟨s.app 1 ≫ r₀₁ ≫ y.app 0, ?_⟩).mono,
      (IsSplitMono.mk' ⟨s.app 2 ≫ r₁₂ ≫ y.app 1, ?_⟩).mono⟩
  · rw [← Category.assoc, s.naturality fin3_01, Category.assoc, reassoc_of% hr₀₁]
    exact congrArg (fun η : B ⟶ B ↦ η.app 0) hs
  · rw [← Category.assoc, s.naturality fin3_12, Category.assoc, reassoc_of% hr₁₂]
    exact congrArg (fun η : B ⟶ B ↦ η.app 1) hs

lemma repA3_mono01_biprod {M N : RepA3}
    (hM : Mono (M.map fin3_01)) (hN : Mono (N.map fin3_01)) :
    Mono ((M ⊞ N).map fin3_01) := by
  obtain ⟨rM, hrM⟩ := fg_isSplitMono_of_mono (M.map fin3_01)
  obtain ⟨rN, hrN⟩ := fg_isSplitMono_of_mono (N.map fin3_01)
  refine (IsSplitMono.mk' ⟨(biprod.fst : M ⊞ N ⟶ M).app 1 ≫ rM ≫ (biprod.inl : M ⟶ M ⊞ N).app 0 +
    (biprod.snd : M ⊞ N ⟶ N).app 1 ≫ rN ≫ (biprod.inr : N ⟶ M ⊞ N).app 0, ?_⟩).mono
  have h1 := (biprod.fst : M ⊞ N ⟶ M).naturality fin3_01
  have h2 := (biprod.snd : M ⊞ N ⟶ N).naturality fin3_01
  simp only [Preadditive.comp_add, reassoc_of% h1, reassoc_of% h2, reassoc_of% hrM, reassoc_of% hrN]
  exact congrArg (fun η : M ⊞ N ⟶ M ⊞ N ↦ η.app 0) (biprod.total (X := M) (Y := N))

lemma repA3_epi12_biprod {M N : RepA3}
    (hM : Epi (M.map fin3_12)) (hN : Epi (N.map fin3_12)) :
    Epi ((M ⊞ N).map fin3_12) := by
  obtain ⟨sM, hsM⟩ := fg_isSplitEpi_of_epi (M.map fin3_12)
  obtain ⟨sN, hsN⟩ := fg_isSplitEpi_of_epi (N.map fin3_12)
  refine (IsSplitEpi.mk' ⟨(biprod.fst : M ⊞ N ⟶ M).app 2 ≫ sM ≫ (biprod.inl : M ⟶ M ⊞ N).app 1 +
    (biprod.snd : M ⊞ N ⟶ N).app 2 ≫ sN ≫ (biprod.inr : N ⟶ M ⊞ N).app 1, ?_⟩).epi
  have h1 := (biprod.inl : M ⟶ M ⊞ N).naturality fin3_12
  have h2 := (biprod.inr : N ⟶ M ⊞ N).naturality fin3_12
  simp only [Preadditive.add_comp, Category.assoc, ← h1, ← h2, reassoc_of% hsM, reassoc_of% hsN]
  exact congrArg (fun η : M ⊞ N ⟶ M ⊞ N ↦ η.app 2) (biprod.total (X := M) (Y := N))

end

end CounterexampleModels

end Papers.arxiv_2408_14098
