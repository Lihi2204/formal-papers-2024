module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428v2, https://arxiv.org/abs/2407.20428v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Modules and Homology over Directed Skeletal Categories

This module formalizes the foundational theory of `C`-modules, principal projectives, free
`C`-modules, directed skeletal categories, and `C`-homology developed in Sections 1.1–1.2 and
Example 1.1 of Gan and Ta (`gt-v2_4.tex`).

## Main declarations

* `CMod`: the abelian category of functors from a small category `C` to `k`-modules.
* `principalProj`, `principalProjHomEquiv`, `IsFreeCMod`, `instEnoughProjectivesCMod`:
  principal projective and free `C`-modules, the Yoneda equivalence, enough projectives, and
  direct-summand characterizations of projectives.
* `homRel`, `homStrictRel`, `IsDirectedCat`, `IsEICat`, `isDirectedCat_of_skeletal_isEICat`:
  directed skeletal small categories and skeletal EI-categories.
* `PointwiseQuotientAdjunction`, `quotRightAdj`, `quotAdjunction`: adjunction construction for
  pointwise quotient endofunctors on `CMod k D`.
* `tildeSubmodule`, `cHomologyZero`, `cHomology`, `cHomologyZeroIso`: the submodule
  $\widetilde{V}$, the right-exact functor $\mathrm{H}^{\mathscr{C}}_0$, and its left derived
  functors $\mathrm{H}^{\mathscr{C}}_i$.

## Source correspondence

* Section 1.1 of `gt-v2_4.tex`: `CMod`, `principalProj`, `principalProjHomEquiv`, `IsFreeCMod`,
  `freeCover`, `instEnoughProjectivesCMod`, `exists_retract_free_of_projective`,
  `exists_iso_biprod_free_of_projective`.
* Section 1.2 & Example 1.1 of `gt-v2_4.tex`: `homRel`, `homStrictRel`, `IsDirectedCat`, `IsEICat`,
  `isDirectedCat_of_skeletal_isEICat`, `tildeSubmodule`, `cHomologyZero`, `cHomology`,
  `cHomologyZeroIso`, `isZero_cHomology_succ_of_projective`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

section CModules

universe u v w

/-- The category of `C`-modules over a commutative ring `k`, i.e., functors `C ⥤ ModuleCat k`
in a universe large enough to contain free modules on hom-sets of `C`. -/
abbrev CMod (k : Type u) [CommRing k] (C : Type v) [SmallCategory C] :=
  C ⥤ ModuleCat.{max u v} k

variable {k : Type u} [CommRing k] {C : Type v} [SmallCategory C]

/-- Any coproduct of projective objects in a category is projective, regardless of the index
universe. -/
theorem projective_sigma {D : Type*} [Category* D] {β : Type w} (g : β → D) [HasCoproduct g]
    [∀ b, Projective (g b)] : Projective (∐ g) where
  factors f e _ :=
    ⟨Sigma.desc fun b ↦ Projective.factorThru (Sigma.ι g b ≫ f) e, by cat_disch⟩

/-- A functor `CMod k C` is zero whenever all its component modules are zero. -/
theorem isZero_cMod_of_forall {V : CMod k C} (h : ∀ X : C, IsZero (V.obj X)) : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.ext <| funext fun X ↦ (h X).eq_of_src (𝟙 (V.obj X)) 0

private theorem shortExact_cMod_of_pointwise {U V Q : CMod k C} (f : U ⟶ V) (g : V ⟶ Q)
    (w : f ≫ g = 0) [Mono f] [Epi g]
    (hpt : ∀ X : C, LinearMap.range (f.app X).hom = LinearMap.ker (g.app X).hom) :
    (ShortComplex.mk f g w).ShortExact where
  exact := by
    let S := ShortComplex.mk f g w
    rw [ShortComplex.exact_iff_isZero_homology]
    refine isZero_cMod_of_forall fun X ↦ ?_
    let ev := (evaluation C (ModuleCat.{max u v} k)).obj X
    have hSpt : (S.map ev).Exact := ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ (hpt X)
    rw [ShortComplex.exact_iff_isZero_homology] at hSpt
    exact hSpt.of_iso (S.mapHomologyIso ev).symm
  mono_f := inferInstance
  epi_g := inferInstance

/-- The principal projective `C`-module generated at an object `W : C`, sending `X` to the free
`k`-module on the morphism set `W ⟶ X`. -/
@[expose] def principalProj (W : C) : CMod k C where
  obj X := ModuleCat.of k ((W ⟶ X) →₀ k)
  map {X Y} g := ModuleCat.ofHom (Finsupp.lmapDomain k k fun f : W ⟶ X ↦ f ≫ g)
  map_id _ := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_comp _ _ := ModuleCat.hom_ext <|
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp [Category.assoc]

theorem principalProj_obj (W X : C) :
    (principalProj (k := k) W).obj X = ModuleCat.of k ((W ⟶ X) →₀ k) := rfl

@[simp]
theorem principalProj_map_single {W X Y : C} (g : X ⟶ Y) (f : W ⟶ X) (r : k) :
    ((principalProj (k := k) W).map g).hom (Finsupp.single f r) = Finsupp.single (f ≫ g) r := by
  change Finsupp.lmapDomain k k (fun f' : W ⟶ X ↦ f' ≫ g) (Finsupp.single f r) = _
  simp

/-- The Yoneda equivalence identifying `C`-module homomorphisms `principalProj W ⟶ V` with
elements of `V.obj W`. -/
@[expose] def principalProjHomEquiv (W : C) (V : CMod k C) :
    (principalProj (k := k) W ⟶ V) ≃ₗ[k] V.obj W where
  toFun α := (α.app W).hom (Finsupp.single (𝟙 W) (1 : k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { app := fun X ↦
        ModuleCat.ofHom (Finsupp.linearCombination k fun f : W ⟶ X ↦ (V.map f).hom v)
      naturality := fun {X Y} g ↦ ModuleCat.hom_ext <|
        Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun r ↦ by
          change (Finsupp.linearCombination k fun f' : W ⟶ Y ↦ (V.map f').hom v)
              (((principalProj (k := k) W).map g).hom (Finsupp.single f r)) =
            (V.map g).hom ((Finsupp.linearCombination k fun f' : W ⟶ X ↦ (V.map f').hom v)
              (Finsupp.single f r))
          rw [principalProj_map_single]
          simp [Functor.map_comp] }
  left_inv α := NatTrans.ext <| funext fun X ↦ ModuleCat.hom_ext <|
    Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun r ↦ by
      have hf := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom (α.naturality f)) (Finsupp.single (𝟙 W) r)
      change (α.app X).hom (((principalProj (k := k) W).map f).hom (Finsupp.single (𝟙 W) r)) =
        (V.map f).hom ((α.app W).hom (Finsupp.single (𝟙 W) r)) at hf
      rw [principalProj_map_single, Category.id_comp] at hf
      have hs : (Finsupp.single (𝟙 W) r : (W ⟶ W) →₀ k) = r • Finsupp.single (𝟙 W) (1 : k) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h1 : (α.app W).hom (Finsupp.single (𝟙 W) r) =
          r • (α.app W).hom (Finsupp.single (𝟙 W) (1 : k)) :=
        (congrArg (α.app W).hom hs).trans (map_smul _ _ _)
      change (Finsupp.linearCombination k fun f' : W ⟶ X ↦ (V.map f').hom
          ((α.app W).hom (Finsupp.single (𝟙 W) (1 : k)))) (Finsupp.single f r) =
        (α.app X).hom (Finsupp.single f r)
      rw [Finsupp.linearCombination_single, ← map_smul, ← h1]
      exact hf.symm
  right_inv v := by
    change (Finsupp.linearCombination k fun f : W ⟶ W ↦ (V.map f).hom v)
      (Finsupp.single (𝟙 W) (1 : k)) = v
    simp

@[simp]
theorem principalProjHomEquiv_apply (W : C) (V : CMod k C) (α : principalProj (k := k) W ⟶ V) :
    principalProjHomEquiv W V α = (α.app W).hom (Finsupp.single (𝟙 W) (1 : k)) := rfl

@[simp]
theorem principalProjHomEquiv_symm_app_single (W : C) (V : CMod k C) (v : V.obj W)
    {X : C} (f : W ⟶ X) (r : k) :
    (((principalProjHomEquiv W V).symm v).app X).hom (Finsupp.single f r) =
      r • (V.map f).hom v := by
  change (Finsupp.linearCombination k fun f' : W ⟶ X ↦ (V.map f').hom v) (Finsupp.single f r) = _
  simp

theorem principalProjHomEquiv_comp (W : C) {U V : CMod k C} (α : principalProj (k := k) W ⟶ U)
    (β : U ⟶ V) :
    principalProjHomEquiv W V (α ≫ β) = (β.app W).hom (principalProjHomEquiv W U α) := rfl

/-- Every principal projective `C`-module is projective. -/
instance instProjectivePrincipalProj (W : C) : Projective (principalProj (k := k) W) where
  factors {E X} f e _ := by
    have he : Function.Surjective (e.app W).hom :=
      (ModuleCat.epi_iff_surjective (e.app W)).1 inferInstance
    obtain ⟨u, hu⟩ := he (principalProjHomEquiv W X f)
    refine ⟨(principalProjHomEquiv W E).symm u, (principalProjHomEquiv W X).injective ?_⟩
    rw [principalProjHomEquiv_comp]
    change (e.app W).hom ((principalProjHomEquiv W E) ((principalProjHomEquiv W E).symm u)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hu

/-- A `C`-module is free if it is isomorphic to a coproduct of principal projective `C`-modules. -/
def IsFreeCMod (V : CMod k C) : Prop :=
  ∃ (J : Type (max u v)) (w : J → C), Nonempty (V ≅ ∐ fun j ↦ principalProj (k := k) (w j))

theorem IsFreeCMod.of_iso {U V : CMod k C} (e : U ≅ V) (hU : IsFreeCMod U) : IsFreeCMod V := by
  obtain ⟨J, w, ⟨e'⟩⟩ := hU
  exact ⟨J, w, ⟨e.symm ≪≫ e'⟩⟩

private theorem sigma_ι_eqToHom {J : Type*} (F : J → CMod k C) [HasCoproduct F]
    {j j' : J} (h : j = j') : eqToHom (congrArg F h.symm) ≫ Sigma.ι F j = Sigma.ι F j' := by
  subst h; simp

theorem IsFreeCMod.of_iso_sigma {I : Type w} (w : I → C)
    [HasCoproduct fun i ↦ principalProj (k := k) (w i)] [Small.{max u v} I] {V : CMod k C}
    (e : V ≅ ∐ fun i ↦ principalProj (k := k) (w i)) : IsFreeCMod V := by
  let eqv := equivShrink.{max u v} I
  refine ⟨Shrink.{max u v} I, fun j ↦ w (eqv.symm j), ⟨e ≪≫ ?_⟩⟩
  refine
    { hom := Sigma.desc fun i ↦
        eqToHom (by rw [eqv.symm_apply_apply]) ≫
          Sigma.ι (fun j ↦ principalProj (k := k) (w (eqv.symm j))) (eqv i)
      inv := Sigma.desc fun j ↦ Sigma.ι (fun i ↦ principalProj (k := k) (w i)) (eqv.symm j)
      hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
        rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
        exact sigma_ι_eqToHom (fun i' ↦ principalProj (k := k) (w i')) (eqv.symm_apply_apply i)
      inv_hom_id := Sigma.hom_ext _ _ fun j ↦ by
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
        exact sigma_ι_eqToHom (fun j' ↦ principalProj (k := k) (w (eqv.symm j')))
          (eqv.apply_symm_apply j) }

theorem isFreeCMod_principalProj (W : C) : IsFreeCMod (principalProj (k := k) W) :=
  IsFreeCMod.of_iso_sigma (fun _ : Unit ↦ W)
    { hom := Sigma.ι (fun _ : Unit ↦ principalProj (k := k) W) ()
      inv := Sigma.desc fun _ ↦ 𝟙 _
      hom_inv_id := by simp
      inv_hom_id := Sigma.hom_ext _ _ fun ⟨⟩ ↦ by simp }

/-- Every free `C`-module is projective. -/
theorem IsFreeCMod.projective {V : CMod k C} (hV : IsFreeCMod V) : Projective V := by
  obtain ⟨J, w, ⟨e⟩⟩ := hV
  exact Projective.of_iso e.symm (projective_sigma fun j ↦ principalProj (k := k) (w j))

/-- A coproduct of free `C`-modules over a small index type is free. -/
theorem IsFreeCMod.sigma {I : Type w} (V : I → CMod k C) [HasCoproduct V] [Small.{max u v} I]
    (hV : ∀ i, IsFreeCMod (V i)) : IsFreeCMod (∐ V) := by
  classical
  choose J w hw using hV
  let K := Σ i : I, J i
  have : Small.{max u v} K := inferInstance
  let eqv : ∀ i, V i ≅ ∐ fun j : J i ↦ principalProj (k := k) (w i j) := fun i ↦ (hw i).some
  refine IsFreeCMod.of_iso_sigma (fun p : K ↦ w p.1 p.2)
    { hom := Sigma.desc fun i ↦ (eqv i).hom ≫
        Sigma.desc fun j ↦ Sigma.ι (fun p : K ↦ principalProj (k := k) (w p.1 p.2)) ⟨i, j⟩
      inv := Sigma.desc fun p ↦ Sigma.ι (fun j ↦ principalProj (k := k) (w p.1 j)) p.2 ≫
        (eqv p.1).inv ≫ Sigma.ι V p.1
      hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
        rw [← Iso.eq_inv_comp]
        exact Sigma.hom_ext _ _ fun j ↦ by
          rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      inv_hom_id := Sigma.hom_ext _ _ fun p ↦ by
        rcases p with ⟨i, j⟩
        simp only [Category.assoc, Sigma.ι_comp_desc_assoc, Iso.inv_hom_id_assoc,
          Sigma.ι_comp_desc, Category.comp_id] }

/-- A binary coproduct of free `C`-modules is free. -/
theorem IsFreeCMod.coprod {U V : CMod k C} (hU : IsFreeCMod U) (hV : IsFreeCMod V) :
    IsFreeCMod (U ⨿ V) := by
  let f : Bool → CMod k C := fun b ↦ bif b then U else V
  have hf : ∀ b, IsFreeCMod (f b) := fun b ↦ by cases b <;> assumption
  have e : U ⨿ V ≅ ∐ f :=
    { hom := coprod.desc (Sigma.ι f true) (Sigma.ι f false)
      inv := Sigma.desc (Bool.rec coprod.inr coprod.inl)
      hom_inv_id := coprod.hom_ext
        (by simp only [coprod.inl_desc_assoc, Sigma.ι_comp_desc, Category.comp_id, f,
          Bool.cond_true])
        (by simp only [coprod.inr_desc_assoc, Sigma.ι_comp_desc, Category.comp_id, f,
          Bool.cond_false])
      inv_hom_id := Sigma.hom_ext _ _ fun b ↦ by
        cases b <;> simp [f, coprod.inl_desc, coprod.inr_desc] }
  exact IsFreeCMod.of_iso e.symm (IsFreeCMod.sigma f hf)

/-- The canonical free `C`-module surjecting onto `V`. -/
def freeCover (V : CMod k C) : CMod k C :=
  ∐ fun p : (Σ W : C, V.obj W) ↦ principalProj (k := k) p.1

theorem isFreeCMod_freeCover (V : CMod k C) : IsFreeCMod (freeCover V) :=
  ⟨Σ W : C, V.obj W, fun p ↦ p.1, ⟨Iso.refl _⟩⟩

/-- The canonical epimorphism from `freeCover V` onto `V`. -/
def freeCoverπ (V : CMod k C) : freeCover V ⟶ V :=
  Sigma.desc fun p ↦ (principalProjHomEquiv p.1 V).symm p.2

instance instEpiFreeCoverπ (V : CMod k C) : Epi (freeCoverπ V) := by
  rw [NatTrans.epi_iff_epi_app]
  intro X
  rw [ModuleCat.epi_iff_surjective]
  intro x
  have hcomp := Sigma.ι_comp_desc (fun p : (Σ W : C, V.obj W) ↦
    (principalProjHomEquiv p.1 V).symm p.2) ⟨X, x⟩
  have happ := DFunLike.congr_fun
    (congrArg (fun t : principalProj (k := k) X ⟶ V ↦ (t.app X).hom) hcomp)
    (Finsupp.single (𝟙 X) (1 : k))
  simp only [NatTrans.comp_app, ModuleCat.hom_comp] at happ
  change ((freeCoverπ V).app X).hom _ = _ at happ
  exact ⟨_, happ.trans ((principalProjHomEquiv X V).apply_symm_apply x)⟩

/-- Every `C`-module is an epimorphic image of a free `C`-module. -/
theorem exists_epi_from_free (V : CMod k C) :
    ∃ F : CMod k C, IsFreeCMod F ∧ ∃ π : F ⟶ V, Epi π :=
  ⟨freeCover V, isFreeCMod_freeCover V, freeCoverπ V, inferInstance⟩

/-- The category `CMod k C` has enough projectives. -/
scoped instance instEnoughProjectivesCMod : EnoughProjectives (CMod k C) where
  presentation V := ⟨{
    p := freeCover V
    projective := (isFreeCMod_freeCover V).projective
    f := freeCoverπ V
    epi := inferInstance }⟩

/-- Every projective `C`-module is a retract of a free `C`-module. -/
theorem exists_retract_free_of_projective (P : CMod k C) [Projective P] :
    ∃ F : CMod k C, IsFreeCMod F ∧ Nonempty (Retract P F) :=
  ⟨freeCover P, isFreeCMod_freeCover P, ⟨{
    i := Projective.factorThru (𝟙 P) (freeCoverπ P)
    r := freeCoverπ P
    retract := Projective.factorThru_comp _ _ }⟩⟩

/-- Every projective `C`-module is isomorphic to a direct summand of a free `C`-module. -/
theorem exists_iso_biprod_free_of_projective (P : CMod k C) [Projective P] :
    ∃ (F Q : CMod k C), IsFreeCMod F ∧ Nonempty (F ≅ P ⊞ Q) := by
  obtain ⟨F, hF, ⟨hR⟩⟩ := exists_retract_free_of_projective P
  let Q := kernel hR.r
  let q : F ⟶ Q := kernel.lift hR.r (𝟙 F - hR.r ≫ hR.i) (by
    simp [Preadditive.sub_comp, Category.assoc])
  refine ⟨F, Q, hF, ⟨{
    hom := biprod.lift hR.r q
    inv := biprod.desc hR.i (kernel.ι hR.r)
    hom_inv_id := by rw [biprod.lift_desc]; simp [q]
    inv_hom_id := by
      apply biprod.hom_ext' <;>
        (apply biprod.hom_ext; simp [q]; rw [← cancel_mono (kernel.ι hR.r)];
          simp [q, Preadditive.comp_sub, Category.assoc]) }⟩⟩

end CModules

section DirectedCategories

universe v v'

/-- The morphism preorder relation `X ≼ Y` on objects of a category `C`. -/
@[expose] def homRel {C : Type v} [Category.{v'} C] (X Y : C) : Prop := Nonempty (X ⟶ Y)

/-- The strict relation `X ≺ Y` on objects of a category `C`: `X ≼ Y` and not `Y ≼ X`. -/
@[expose] def homStrictRel {C : Type v} [Category.{v'} C] (X Y : C) : Prop :=
  homRel X Y ∧ ¬ homRel Y X

theorem homRel_refl {C : Type v} [Category.{v'} C] (X : C) : homRel X X := ⟨𝟙 X⟩

theorem homRel_trans {C : Type v} [Category.{v'} C] {X Y Z : C}
    (h₁ : homRel X Y) (h₂ : homRel Y Z) : homRel X Z :=
  h₁.elim fun f ↦ h₂.elim fun g ↦ ⟨f ≫ g⟩

theorem homStrictRel_irrefl {C : Type v} [Category.{v'} C] (X : C) : ¬ homStrictRel X X :=
  fun h ↦ h.2 h.1

theorem homStrictRel_of_homStrictRel_of_homRel {C : Type v} [Category.{v'} C] {X Y Z : C}
    (h₁ : homStrictRel X Y) (h₂ : homRel Y Z) : homStrictRel X Z :=
  ⟨homRel_trans h₁.1 h₂, fun hZX ↦ h₁.2 (homRel_trans h₂ hZX)⟩

theorem homStrictRel_of_homRel_of_homStrictRel {C : Type v} [Category.{v'} C] {X Y Z : C}
    (h₁ : homRel X Y) (h₂ : homStrictRel Y Z) : homStrictRel X Z :=
  ⟨homRel_trans h₁ h₂.1, fun hZX ↦ h₂.2 (homRel_trans hZX h₁)⟩

theorem homStrictRel_trans {C : Type v} [Category.{v'} C] {X Y Z : C}
    (h₁ : homStrictRel X Y) (h₂ : homStrictRel Y Z) : homStrictRel X Z :=
  homStrictRel_of_homStrictRel_of_homRel h₁ h₂.1

/-- A skeletal small category is directed if `homRel` is a partial order on its objects. -/
class IsDirectedCat (C : Type v) [SmallCategory C] : Prop where
  skeletal : Skeletal C
  homRel_antisymm : ∀ ⦃X Y : C⦄, homRel X Y → homRel Y X → X = Y

theorem IsDirectedCat.of_antisymm {C : Type v} [SmallCategory C]
    (h : ∀ ⦃X Y : C⦄, homRel X Y → homRel Y X → X = Y) : IsDirectedCat C where
  skeletal _ _ e := e.elim fun i ↦ h ⟨i.hom⟩ ⟨i.inv⟩
  homRel_antisymm := h

theorem homStrictRel_iff_homRel_and_ne {C : Type v} [SmallCategory C] [IsDirectedCat C]
    {X Y : C} : homStrictRel X Y ↔ homRel X Y ∧ X ≠ Y :=
  ⟨fun h ↦ ⟨h.1, fun heq ↦ h.2 (heq ▸ homRel_refl X)⟩,
   fun ⟨hXY, hne⟩ ↦ ⟨hXY, fun hYX ↦ hne (IsDirectedCat.homRel_antisymm hXY hYX)⟩⟩

theorem homStrictRel_of_hom_ne {C : Type v} [SmallCategory C] [IsDirectedCat C]
    {X Y : C} (f : X ⟶ Y) (hne : X ≠ Y) : homStrictRel X Y :=
  homStrictRel_iff_homRel_and_ne.2 ⟨⟨f⟩, hne⟩

theorem ne_of_homStrictRel {C : Type v} [SmallCategory C] [IsDirectedCat C]
    {X Y : C} (h : homStrictRel X Y) : X ≠ Y :=
  (homStrictRel_iff_homRel_and_ne.1 h).2

/-- The partial order on objects of a directed skeletal small category induced by `homRel`. -/
@[instance_reducible]
def homRelPartialOrder (C : Type v) [SmallCategory C] [IsDirectedCat C] : PartialOrder C where
  le := homRel
  lt := homStrictRel
  le_refl := homRel_refl
  le_trans _ _ _ := homRel_trans
  le_antisymm _ _ h₁ h₂ := IsDirectedCat.homRel_antisymm h₁ h₂
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- An EI-category is a category in which every endomorphism is an isomorphism. -/
class IsEICat (C : Type v) [Category.{v'} C] : Prop where
  isIso_end : ∀ ⦃X : C⦄ (f : X ⟶ X), IsIso f

/-- Every skeletal small EI-category is directed. -/
theorem isDirectedCat_of_skeletal_isEICat {C : Type v} [SmallCategory C]
    (hSkel : Skeletal C) [IsEICat C] : IsDirectedCat C where
  skeletal := hSkel
  homRel_antisymm {X Y} hXY hYX := by
    obtain ⟨f⟩ := hXY
    obtain ⟨g⟩ := hYX
    have hf : IsIso (f ≫ g) := IsEICat.isIso_end (f ≫ g)
    have hg : IsIso (g ≫ f) := IsEICat.isIso_end (g ≫ f)
    let r : Y ⟶ X := g ≫ inv (f ≫ g)
    let l : Y ⟶ X := inv (g ≫ f) ≫ g
    have hr : f ≫ r = 𝟙 X := by rw [← Category.assoc]; exact IsIso.hom_inv_id (f ≫ g)
    have hl : l ≫ f = 𝟙 Y := by rw [Category.assoc]; exact IsIso.inv_hom_id (g ≫ f)
    have hlr : l = r := calc l = l ≫ (f ≫ r) := by rw [hr, Category.comp_id]
      _ = (l ≫ f) ≫ r := (Category.assoc l f r).symm
      _ = r := by rw [hl, Category.id_comp]
    exact hSkel ⟨{ hom := f, inv := r, hom_inv_id := hr, inv_hom_id := hlr ▸ hl }⟩

end DirectedCategories

section QuotientAdjunctionHelper

universe u v

/-- Structure packaging a pointwise quotient endofunctor `F` on `CMod k D` together with the
submodule kernel condition needed to construct its right adjoint. -/
structure PointwiseQuotientAdjunction {k : Type u} [CommRing k] {D : Type v} [SmallCategory D]
    (F : CMod k D ⥤ CMod k D) (sub : (V : CMod k D) → (x : D) → Submodule k (V.obj x)) where
  /-- Canonical pointwise-surjective quotient natural transformation `𝟭 ⟶ F`. -/
  π : 𝟭 (CMod k D) ⟶ F
  epi_π : ∀ V, Epi (π.app V)
  /-- Universal factorization of equivariant component maps vanishing on `sub` through `F.obj V`. -/
  lift : ∀ {V U : CMod k D} (f : ∀ x : D, V.obj x →ₗ[k] U.obj x),
    (∀ {x y : D} (g : x ⟶ y) (v : V.obj x), f y ((V.map g).hom v) = (U.map g).hom (f x v)) →
    (∀ x, sub V x ≤ LinearMap.ker (f x)) → (F.obj V ⟶ U)
  π_comp_lift : ∀ {V U : CMod k D} (f : ∀ x : D, V.obj x →ₗ[k] U.obj x)
    (hnat : ∀ {x y : D} (g : x ⟶ y) (v : V.obj x),
      f y ((V.map g).hom v) = (U.map g).hom (f x v))
    (hker : ∀ x, sub V x ≤ LinearMap.ker (f x)) (x : D) (v : V.obj x),
    ((lift f hnat hker).app x).hom (((π.app V).app x).hom v) = f x v
  mem_sub_ker_π : ∀ V x {v : V.obj x}, v ∈ sub V x → ((π.app V).app x).hom v = 0
  /-- The submodule of `U.obj x` characterizing maps factoring through `F`. -/
  rightSub : (U : CMod k D) → (x : D) → Submodule k (U.obj x)
  rightSub_map : ∀ (U : CMod k D) {x y : D} (g : x ⟶ y) {u : U.obj x},
    u ∈ rightSub U x → (U.map g).hom u ∈ rightSub U y
  rightSub_app : ∀ {U₁ U₂ : CMod k D} (β : U₁ ⟶ U₂) (x : D) {u : U₁.obj x},
    u ∈ rightSub U₁ x → (β.app x).hom u ∈ rightSub U₂ x
  iff_ker : ∀ (V U : CMod k D) (f : ∀ x : D, V.obj x →ₗ[k] U.obj x),
    (∀ {x y : D} (g : x ⟶ y) (v : V.obj x), f y ((V.map g).hom v) = (U.map g).hom (f x v)) →
    ((∀ x, sub V x ≤ LinearMap.ker (f x)) ↔ (∀ x v, f x v ∈ rightSub U x))

/-- The right adjoint functor associated to a `PointwiseQuotientAdjunction`. -/
@[expose] def quotRightAdj {k : Type u} [CommRing k] {D : Type v} [SmallCategory D]
    {F : CMod k D ⥤ CMod k D} {sub : (V : CMod k D) → (x : D) → Submodule k (V.obj x)}
    (d : PointwiseQuotientAdjunction F sub) : CMod k D ⥤ CMod k D where
  obj U :=
    { obj := fun x ↦ ModuleCat.of k (d.rightSub U x)
      map := fun {x y} g ↦ ModuleCat.ofHom
        ((U.map g).hom.restrict fun _ hu ↦ d.rightSub_map U g hu)
      map_id := fun x ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      map_comp := fun _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦
        Subtype.ext (by simp [Functor.map_comp]) }
  map {U₁ U₂} β :=
    { app := fun x ↦ ModuleCat.ofHom
        ((β.app x).hom.restrict fun _ hu ↦ d.rightSub_app β x hu)
      naturality := fun {x y} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨u, _⟩ ↦
        Subtype.ext <| by
          have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (β.naturality g)) u
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.restrict_apply]
          exact h }
  map_id _ := NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext rfl

/-- The adjunction `F ⊣ quotRightAdj d` associated to a `PointwiseQuotientAdjunction`. -/
def quotAdjunction {k : Type u} [CommRing k] {D : Type v} [SmallCategory D]
    {F : CMod k D ⥤ CMod k D} {sub : (V : CMod k D) → (x : D) → Submodule k (V.obj x)}
    (d : PointwiseQuotientAdjunction F sub) : F ⊣ quotRightAdj d :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V U ↦ by
        dsimp [quotRightAdj]
        exact
          { toFun := fun α ↦
              have hnat : ∀ {x y : D} (g : x ⟶ y) (v : V.obj x),
                  ((d.π.app V ≫ α).app y).hom ((V.map g).hom v) =
                    (U.map g).hom (((d.π.app V ≫ α).app x).hom v) :=
                fun g v ↦ by
                  have h := DFunLike.congr_fun
                    (congrArg ModuleCat.Hom.hom ((d.π.app V ≫ α).naturality g)) v
                  simp [ModuleCat.hom_comp] at h ⊢
              have hker : ∀ x, sub V x ≤ LinearMap.ker ((d.π.app V ≫ α).app x).hom :=
                fun x v hv ↦ by
                  simp only [LinearMap.mem_ker, NatTrans.comp_app, ModuleCat.hom_comp,
                    LinearMap.comp_apply, d.mem_sub_ker_π V x hv, map_zero]
              { app := fun x ↦ ModuleCat.ofHom (((d.π.app V ≫ α).app x).hom.codRestrict
                  (d.rightSub U x) ((d.iff_ker V U _ hnat).1 hker x))
                naturality := fun {x y} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦
                  Subtype.ext <| by
                    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
                      LinearMap.codRestrict_apply, LinearMap.restrict_apply]
                    exact hnat g v }
            invFun := fun γ ↦
              have hnat : ∀ {x y : D} (g : x ⟶ y) (v : V.obj x),
                  (d.rightSub U y).subtype ((γ.app y).hom ((V.map g).hom v)) =
                    (U.map g).hom ((d.rightSub U x).subtype ((γ.app x).hom v)) := fun g v ↦ by
                have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (γ.naturality g)) v
                simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
                exact congr_arg Subtype.val h
              d.lift (fun x ↦ (d.rightSub U x).subtype.comp (γ.app x).hom) hnat
                ((d.iff_ker V U _ hnat).2 fun x v ↦ ((γ.app x).hom v).2)
            left_inv := fun α ↦ by
              have := d.epi_π V
              rw [← cancel_epi (d.π.app V)]
              exact NatTrans.ext <| funext fun x ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
                simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
                exact d.π_comp_lift _ _ _ x v
            right_inv := fun γ ↦ NatTrans.ext <| funext fun x ↦ ModuleCat.hom_ext <|
              LinearMap.ext fun v ↦ Subtype.ext <| d.π_comp_lift _ _ _ x v }
      homEquiv_naturality_left_symm := fun {V₁ V₂ U} h γ ↦ by
        dsimp [quotRightAdj] at γ ⊢
        have := d.epi_π V₁
        rw [← cancel_epi (d.π.app V₁)]
        refine NatTrans.ext <| funext fun x ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
        have hnatπ := DFunLike.congr_fun
          (congrArg (fun η : V₁ ⟶ F.obj V₂ ↦ (η.app x).hom) (d.π.naturality h)) v
        simp only [Functor.id_obj, Functor.id_map, NatTrans.comp_app, ModuleCat.hom_comp,
          LinearMap.comp_apply] at hnatπ
        simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
        refine (d.π_comp_lift _ _ _ x v).trans ?_
        rw [← hnatπ]
        refine Eq.trans ?_ (d.π_comp_lift _ _ _ x ((h.app x).hom v)).symm
        rfl
      homEquiv_naturality_right := fun _ _ ↦ NatTrans.ext <| funext fun _ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }

end QuotientAdjunctionHelper

section CategoryHomology

universe u v

variable {k : Type u} [CommRing k] {C : Type v} [SmallCategory C] [IsDirectedCat C]

/-- For a directed category `C` and `V : CMod k C`, `tildeSubmodule V X` is the `k`-submodule of
`V.obj X` generated by images of morphisms `W ⟶ X` with `W ≺ X`. -/
@[expose] def tildeSubmodule (V : CMod k C) (X : C) : Submodule k (V.obj X) :=
  ⨆ (W : C) (_ : homStrictRel W X) (f : W ⟶ X), LinearMap.range (V.map f).hom

omit [IsDirectedCat C] in
theorem map_mem_tildeSubmodule (V : CMod k C) {W X : C} (hWX : homStrictRel W X)
    (f : W ⟶ X) (v : V.obj W) : (V.map f).hom v ∈ tildeSubmodule V X :=
  Submodule.mem_iSup_of_mem W <| Submodule.mem_iSup_of_mem hWX <|
    Submodule.mem_iSup_of_mem f ⟨v, rfl⟩

omit [IsDirectedCat C] in
theorem tildeSubmodule_le_iff {V : CMod k C} {X : C} (S : Submodule k (V.obj X)) :
    tildeSubmodule V X ≤ S ↔
      ∀ W : C, homStrictRel W X → ∀ (f : W ⟶ X) (v : V.obj W), (V.map f).hom v ∈ S :=
  ⟨fun h _ hWX f v ↦ h (map_mem_tildeSubmodule V hWX f v), fun h ↦
    iSup₂_le fun W hWX ↦ iSup_le fun f ↦ LinearMap.range_le_iff_comap.2 <|
      eq_top_iff.2 fun v _ ↦ h W hWX f v⟩

omit [IsDirectedCat C] in
theorem map_mem_tildeSubmodule_of_mem (V : CMod k C) {X Y : C} (g : X ⟶ Y) {v : V.obj X}
    (hv : v ∈ tildeSubmodule V X) : (V.map g).hom v ∈ tildeSubmodule V Y := by
  have hle : tildeSubmodule V X ≤ (tildeSubmodule V Y).comap (V.map g).hom := by
    rw [tildeSubmodule_le_iff]
    intro _ hWX f w
    rw [Submodule.mem_comap]
    have hcomp : (V.map g).hom ((V.map f).hom w) = (V.map (f ≫ g)).hom w := by
      simp [Functor.map_comp]
    rw [hcomp]
    exact map_mem_tildeSubmodule V (homStrictRel_of_homStrictRel_of_homRel hWX ⟨g⟩) (f ≫ g) w
  exact hle hv

omit [IsDirectedCat C] in
theorem app_mem_tildeSubmodule {U V : CMod k C} (α : U ⟶ V) {X : C} {u : U.obj X}
    (hu : u ∈ tildeSubmodule U X) : (α.app X).hom u ∈ tildeSubmodule V X := by
  have hle : tildeSubmodule U X ≤ (tildeSubmodule V X).comap (α.app X).hom := by
    rw [tildeSubmodule_le_iff]
    intro W hWX f w
    rw [Submodule.mem_comap]
    have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality f)) w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    exact map_mem_tildeSubmodule V hWX f ((α.app W).hom w)
  exact hle hu

/-- The `C`-submodule $\widetilde{V}$ of `V` generated by strict-predecessor morphisms. -/
def tildeMod (V : CMod k C) : CMod k C where
  obj X := ModuleCat.of k (tildeSubmodule V X)
  map {X Y} g := ModuleCat.ofHom
    ((V.map g).hom.restrict fun _ hv ↦ map_mem_tildeSubmodule_of_mem V g hv)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦
    Subtype.ext (by simp [Functor.map_comp])

/-- The canonical monomorphism `tildeMod V ⟶ V`. -/
def tildeModι (V : CMod k C) : tildeMod V ⟶ V where
  app X := ModuleCat.ofHom (tildeSubmodule V X).subtype
  naturality := fun {X Y} g ↦ by
    dsimp [tildeMod]
    exact ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ rfl

instance instMonoTildeModι (V : CMod k C) : Mono (tildeModι V) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun X ↦ (ModuleCat.mono_iff_injective _).2 (tildeSubmodule V X).injective_subtype

/-- The degree-zero homology functor $\mathrm{H}^{\mathscr{C}}_0(V) = V / \widetilde{V}$. -/
@[expose] def cHomologyZero : CMod k C ⥤ CMod k C where
  obj V :=
    { obj := fun X ↦ ModuleCat.of k (V.obj X ⧸ tildeSubmodule V X)
      map := fun {X Y} g ↦ ModuleCat.ofHom
        ((tildeSubmodule V X).mapQ (tildeSubmodule V Y) (V.map g).hom
          fun _ hv ↦ map_mem_tildeSubmodule_of_mem V g hv)
      map_id := fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp
      map_comp := fun _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp [Submodule.mapQ_apply, Functor.map_comp] }
  map {U V} α :=
    { app := fun X ↦ ModuleCat.ofHom
        ((tildeSubmodule U X).mapQ (tildeSubmodule V X) (α.app X).hom
          fun _ hv ↦ app_mem_tildeSubmodule α hv)
      naturality := fun {X Y} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality g)) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        simp [Submodule.mapQ_apply, hnat] }
  map_id _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp

/-- The canonical quotient epimorphism `V ⟶ (cHomologyZero (k := k) (C := C)).obj V`. -/
def cHomologyZeroπ (V : CMod k C) : V ⟶ (cHomologyZero (k := k) (C := C)).obj V where
  app X := ModuleCat.ofHom (tildeSubmodule V X).mkQ
  naturality := fun {X Y} g ↦ by
    dsimp [cHomologyZero]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

instance instEpiCHomologyZeroπ (V : CMod k C) : Epi (cHomologyZeroπ V) := by
  rw [NatTrans.epi_iff_epi_app]
  exact fun X ↦ (ModuleCat.epi_iff_surjective _).2 (Submodule.Quotient.mk_surjective _)

/-- The quotient projection `𝟭 (CMod k C) ⟶ cHomologyZero` as a natural transformation. -/
def cHomologyZeroπNat : 𝟭 (CMod k C) ⟶ cHomologyZero (k := k) (C := C) where
  app := cHomologyZeroπ
  naturality := fun {U V} α ↦ NatTrans.ext <| funext fun _ ↦ by
    dsimp [cHomologyZero, cHomologyZeroπ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

omit [IsDirectedCat C] in
/-- The short exact sequence `0 ⟶ tildeMod V ⟶ V ⟶ cHomologyZero.obj V ⟶ 0`. -/
theorem cHomologyZero_shortExact (V : CMod k C) :
    (ShortComplex.mk (tildeModι V) (cHomologyZeroπ V)
      (NatTrans.ext <| funext fun X ↦ by
        dsimp [tildeMod]
        exact ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, hx⟩ ↦
          (Submodule.Quotient.mk_eq_zero _).2 hx)).ShortExact := by
  refine shortExact_cMod_of_pointwise _ _ _ fun X ↦ ?_
  ext x
  dsimp [tildeModι, cHomologyZeroπ]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 hy
  · intro hx
    exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩

omit [IsDirectedCat C] in
theorem isZero_cHomologyZero_iff (V : CMod k C) :
    IsZero ((cHomologyZero (k := k) (C := C)).obj V) ↔ ∀ X : C, tildeSubmodule V X = ⊤ := by
  constructor
  · intro h X
    rw [eq_top_iff]
    intro x _
    rw [← Submodule.Quotient.mk_eq_zero (tildeSubmodule V X)]
    have hX := Functor.map_isZero ((evaluation C (ModuleCat.{max u v} k)).obj X) h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hX.eq_of_src (𝟙 _) 0))
      (Submodule.Quotient.mk x)
  · intro h
    refine isZero_cMod_of_forall fun X ↦ ?_
    rw [IsZero.iff_id_eq_zero]
    refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : (Submodule.Quotient.mk x : V.obj X ⧸ tildeSubmodule V X) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (h X ▸ trivial)
    simp only [ModuleCat.hom_id, LinearMap.id_coe, ModuleCat.hom_zero]
    exact h0

instance instAdditiveCHomologyZero : (cHomologyZero (k := k) (C := C)).Additive where
  map_add {U V α β} := NatTrans.ext <| funext fun X ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (((α + β).app X).hom x) =
      Submodule.Quotient.mk ((α.app X).hom x) + Submodule.Quotient.mk ((β.app X).hom x)
    simp [← Submodule.Quotient.mk_add]

private def cHomologyZeroAdjData :
    PointwiseQuotientAdjunction (cHomologyZero (k := k) (C := C))
      (tildeSubmodule (k := k) (C := C)) where
  π := cHomologyZeroπNat (k := k) (C := C)
  epi_π := instEpiCHomologyZeroπ
  lift {V U} f hnat hker :=
    { app := fun X ↦ ModuleCat.ofHom ((tildeSubmodule V X).liftQ (f X) (hker X))
      naturality := fun {X Y} g ↦ by
        dsimp [cHomologyZero]
        exact ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
          rw [Submodule.mapQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
          exact hnat g x }
  π_comp_lift _ _ _ _ _ := rfl
  mem_sub_ker_π V X _ hv := (Submodule.Quotient.mk_eq_zero _).2 hv
  rightSub U W :=
    { carrier := { u | ∀ (X : C), homStrictRel W X → ∀ (f : W ⟶ X), (U.map f).hom u = 0 }
      zero_mem' := fun _ _ _ ↦ by simp
      add_mem' := fun hu hv X hWX f ↦ by simp [hu X hWX f, hv X hWX f]
      smul_mem' := fun _ _ hu X hWX f ↦ by simp [hu X hWX f] }
  rightSub_map U {W W'} g {u} hu X hW'X f := by
    have hcomp : (U.map f).hom ((U.map g).hom u) = (U.map (g ≫ f)).hom u := by
      simp [Functor.map_comp]
    rw [hcomp]
    exact hu X (homStrictRel_of_homRel_of_homStrictRel ⟨g⟩ hW'X) (g ≫ f)
  rightSub_app {U₁ U₂} β W {u} hu X hWX f := by
    have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (β.naturality f)) u
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change (U₂.map f).hom ((β.app W).hom u) ∈ ({0} : Set _)
    rw [Set.mem_singleton_iff, ← hnat, hu X hWX f, map_zero]
  iff_ker V U f hnat := by
    simp only [tildeSubmodule_le_iff, LinearMap.mem_ker, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h W v X hWX g ↦ (hnat g v) ▸ h X W hWX g v,
      fun h X W hWX g v ↦ (hnat g v).symm ▸ h W v X hWX g⟩

instance instIsLeftAdjointCHomologyZero : (cHomologyZero (k := k) (C := C)).IsLeftAdjoint :=
  (quotAdjunction cHomologyZeroAdjData).isLeftAdjoint

instance instPreservesFiniteColimitsCHomologyZero :
    PreservesFiniteColimits (cHomologyZero (k := k) (C := C)) :=
  inferInstance

/-- The `i`-th `C`-homology functor $\mathrm{H}^{\mathscr{C}}_i$ as the `i`-th left derived
functor of $\mathrm{H}^{\mathscr{C}}_0$. -/
@[expose] def cHomology (i : ℕ) : CMod k C ⥤ CMod k C :=
  (cHomologyZero (k := k) (C := C)).leftDerived i

/-- Canonical natural isomorphism `cHomology 0 ≅ cHomologyZero`. -/
def cHomologyZeroIso : cHomology (k := k) (C := C) 0 ≅ cHomologyZero (k := k) (C := C) :=
  (cHomologyZero (k := k) (C := C)).leftDerivedZeroIsoSelf

theorem tildeSubmodule_principalProj_of_ne {W X : C} (hne : W ≠ X) :
    tildeSubmodule (k := k) (principalProj (k := k) W) X = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single f r =>
    have h := map_mem_tildeSubmodule (principalProj (k := k) W) (homStrictRel_of_hom_ne f hne) f
      (Finsupp.single (𝟙 W) r)
    simpa only [principalProj_map_single, Category.id_comp] using h

theorem isZero_cHomologyZero_principalProj_obj_of_ne {W X : C} (hne : W ≠ X) :
    IsZero (((cHomologyZero (k := k) (C := C)).obj (principalProj (k := k) W)).obj X) := by
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (Submodule.Quotient.mk x : (principalProj (k := k) W).obj X ⧸
    tildeSubmodule (k := k) (principalProj (k := k) W) X) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2
    (tildeSubmodule_principalProj_of_ne (k := k) hne ▸ trivial)

omit [IsDirectedCat C] in
theorem tildeSubmodule_principalProj_self (W : C) :
    tildeSubmodule (k := k) (principalProj (k := k) W) W = ⊥ := by
  rw [eq_bot_iff, tildeSubmodule_le_iff]
  intro U hUW g x
  have hEmpty : IsEmpty (W ⟶ U) := ⟨fun h ↦ hUW.2 ⟨h⟩⟩
  have hx : x = 0 := Finsupp.ext fun f ↦ hEmpty.elim f
  rw [hx, map_zero]
  exact Submodule.zero_mem _

/-- At the generating object `W`, `((cHomologyZero).obj (principalProj W)).obj W` is
canonically isomorphic to the free `k`-module on `W ⟶ W`. -/
def cHomologyZeroPrincipalProjObjSelfIso (W : C) :
    ((cHomologyZero (k := k) (C := C)).obj (principalProj (k := k) W)).obj W ≅
      ModuleCat.of k ((W ⟶ W) →₀ k) :=
  (Submodule.quotEquivOfEqBot _ (tildeSubmodule_principalProj_self W)).toModuleIso

omit [IsDirectedCat C] in
/-- Higher `C`-homology vanishes on projective `C`-modules. -/
theorem isZero_cHomology_succ_of_projective (P : CMod k C) [Projective P] (n : ℕ) :
    IsZero ((cHomology (k := k) (C := C) (n + 1)).obj P) :=
  Functor.isZero_leftDerived_obj_projective_succ (cHomologyZero (k := k) (C := C)) n P

end CategoryHomology

end Papers.arxiv_2407_20428

end
