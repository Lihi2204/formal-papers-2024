module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Papers.arxiv_2411_16379.Defs

import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Homology.Ext.LeftDerived
import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Auxiliary Homological and Matrix-Lifting Machinery for Green's Lifting Theorem

Provides the $\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) \leftrightarrow H^2(G, \mathrm{End}(V))
\leftrightarrow H^2(G, V \otimes V^*)$ identifications, projective vanishing of $\mathrm{Ext}^2$
and $H^2$, universe transfer of $\mathrm{Ext}^2$ along finite-group equivalences, and the
inductive $\mathrm{GL}_d(\mathbb{Z}/p^s\mathbb{Z}) \to \mathrm{GL}_d(\mathbb{Z}/p^{s+1}\mathbb{Z})$
matrix-lifting step from $H^2(G, \mathrm{End}(V)) = 0$.

## Main declarations

- `Papers.arxiv_2411_16379.isZero_ext2_iff_h2_linHom`,
  `Papers.arxiv_2411_16379.subsingleton_ext2_iff_h2_linHom`,
  `Papers.arxiv_2411_16379.subsingleton_ext2_iff_h2_dualTensor`:
  $\mathrm{Ext}^2$ / $H^2$ bridges.
- `Papers.arxiv_2411_16379.subsingleton_ext2_of_projective`,
  `Papers.arxiv_2411_16379.subsingleton_h2_linHom_of_projective`,
  `Papers.arxiv_2411_16379.subsingleton_h2_dualTensor_of_projective`:
  projective vanishing of $\mathrm{Ext}^2$ and $H^2$.
- `Papers.arxiv_2411_16379.subsingleton_h2_linHom_of_ext2_mulEquiv`:
  universe descent from $\mathrm{Ext}^2 = 0$ to $H^2(G_0, \mathrm{End}(V)) = 0$.
- `Papers.arxiv_2411_16379.exists_next_gl_lift_of_h2`:
  one-step inductive lifting from $\mathbb{Z}/p^s\mathbb{Z}$ to $\mathbb{Z}/p^{s+1}\mathbb{Z}$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 2, lines 261--272.
-/

public section

namespace Papers.arxiv_2411_16379

open CategoryTheory Limits MonoidalCategory
open scoped MonoidAlgebra

section ExtCohomologyBridge

universe w w'

private lemma epi_ihom_map {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (A : Rep (ZMod p) G)
    {Y Z : Rep (ZMod p) G} (f : Y ⟶ Z) [Epi f] : Epi ((Rep.ihom A).map f) := by
  rw [Rep.epi_iff_surjective] at *
  intro ψ
  have hproj : Module.Projective (ZMod p) A.V := inferInstance
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property f.hom.toLinearMap ψ ‹_›
  exact ⟨φ, hφ⟩

private lemma projective_tensor_of_projective {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A X : Rep.{0} (ZMod p) G) [Projective X] : Projective (A ⊗ X) := by
  refine ⟨fun {Y Z} f e _ ↦ ?_⟩
  have : Epi ((Rep.ihom A).map e) := epi_ihom_map A e
  let g' : X ⟶ (Rep.ihom A).obj Y :=
    Projective.factorThru ((Rep.tensorHomEquiv A X Z) f) ((Rep.ihom A).map e)
  refine ⟨(Rep.tensorHomEquiv A X Y).symm g', ?_⟩
  apply (Rep.tensorHomEquiv A X Z).injective
  have hnat : (Rep.tensorHomEquiv A X Z) ((Rep.tensorHomEquiv A X Y).symm g' ≫ e) =
      g' ≫ (Rep.ihom A).map e := by
    have h1 := (ihom.adjunction A).homEquiv_naturality_right
      ((Rep.tensorHomEquiv A X Y).symm g') e
    change (Rep.tensorHomEquiv A X Z) ((Rep.tensorHomEquiv A X Y).symm g' ≫ e) =
      (Rep.tensorHomEquiv A X Y) ((Rep.tensorHomEquiv A X Y).symm g') ≫ (Rep.ihom A).map e at h1
    rwa [Equiv.apply_symm_apply] at h1
  rw [hnat]
  exact Projective.factorThru_comp _ _

private noncomputable def tensorBarComplex {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A : Rep.{0} (ZMod p) G) : ChainComplex (Rep.{0} (ZMod p) G) ℕ :=
  ((MonoidalCategory.tensorLeft A).mapHomologicalComplex _).obj (Rep.barComplex (ZMod p) G)

private noncomputable def tensorBarPi {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A : Rep.{0} (ZMod p) G) :
    tensorBarComplex A ⟶ (ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A :=
  ((MonoidalCategory.tensorLeft A).mapHomologicalComplex _).map
      (Rep.barResolution (ZMod p) G).π ≫
    (HomologicalComplex.singleMapHomologicalComplex (MonoidalCategory.tensorLeft A)
      (ComplexShape.down ℕ) 0).hom.app (Rep.trivial (ZMod p) G (ZMod p)) ≫
    (ChainComplex.single₀ (Rep.{0} (ZMod p) G)).map (ρ_ A).hom

private lemma quasiIso_of_homotopyEquiv {C : Type*} [Category* C] [Preadditive C]
    [CategoryWithHomology C] {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    (h : HomotopyEquiv K L) : QuasiIso h.hom := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact ⟨⟨(h.toHomologyIso i).inv, (h.toHomologyIso i).hom_inv_id,
    (h.toHomologyIso i).inv_hom_id⟩⟩

private lemma subsingleton_tensor_of_isZero {R : Type} [CommRing R]
    {M N : ModuleCat.{0} R} (hN : IsZero N) : Subsingleton ↑(M ⊗ N) := by
  refine ⟨fun x y ↦ ?_⟩
  have hsubN : Subsingleton N := (ModuleCat.isZero_iff_subsingleton).mp hN
  have hzero (z : TensorProduct R M N) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact (hzero x).trans (hzero y).symm

private noncomputable def tensorBarForget₂HomotopyEquiv {p : ℕ} [Fact p.Prime] {G : Type}
    [Group G] (A : Rep.{0} (ZMod p) G) :
    HomotopyEquiv
      ((forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))).mapHomologicalComplex _ |>.obj
        (tensorBarComplex A))
      ((forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))).mapHomologicalComplex _ |>.obj
        ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A)) := by
  let F := forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))
  let T_mod : ModuleCat.{0} (ZMod p) ⥤ ModuleCat.{0} (ZMod p) :=
    MonoidalCategory.tensorLeft (F.obj A)
  let e_bar : (F.mapHomologicalComplex _).obj (tensorBarComplex A) ≅
      (T_mod.mapHomologicalComplex _).obj
        ((F.mapHomologicalComplex _).obj (Rep.barComplex (ZMod p) G)) :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦ by
      ext x
      rfl
  let e_sing : (F.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A) ≅
      (T_mod.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (ModuleCat.{0} (ZMod p))).obj
          (F.obj (Rep.trivial (ZMod p) G (ZMod p)))) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ match i with
        | 0 => (F.mapIso (ρ_ A)).symm
        | n + 1 =>
          let hL : IsZero (((F.mapHomologicalComplex _).obj
              ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A)).X (n + 1)) :=
            F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 A (n + 1) (by simp))
          let hR0 : IsZero (((ChainComplex.single₀ (ModuleCat.{0} (ZMod p))).obj
              (F.obj (Rep.trivial (ZMod p) G (ZMod p)))).X (n + 1)) :=
            HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by simp)
          let hsub : Subsingleton ↑(F.obj A ⊗
              ((ChainComplex.single₀ (ModuleCat.{0} (ZMod p))).obj
                (F.obj (Rep.trivial (ZMod p) G (ZMod p)))).X (n + 1)) :=
            subsingleton_tensor_of_isZero hR0
          let hR : IsZero (((T_mod.mapHomologicalComplex _).obj
              ((ChainComplex.single₀ (ModuleCat.{0} (ZMod p))).obj
                (F.obj (Rep.trivial (ZMod p) G (ZMod p))))).X (n + 1)) :=
            @ModuleCat.isZero_of_subsingleton _ _ _ hsub
          hL.iso hR)
      fun i j hij ↦ by
        rcases i with _ | i <;> rcases j with _ | j
        · simp at hij
        · simp at hij
        · have hL : IsZero (((F.mapHomologicalComplex _).obj
              ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A)).X (i + 1)) :=
            F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 A (i + 1) (by simp))
          exact hL.eq_of_src _ _
        · have hL : IsZero (((F.mapHomologicalComplex _).obj
              ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A)).X (i + 1)) :=
            F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 A (i + 1) (by simp))
          exact hL.eq_of_src _ _
  let h_std : HomotopyEquiv
      ((T_mod.mapHomologicalComplex _).obj (Rep.standardComplex.forget₂ToModuleCat (ZMod p) G))
      ((T_mod.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (ModuleCat.{0} (ZMod p))).obj
          (F.obj (Rep.trivial (ZMod p) G (ZMod p))))) :=
    T_mod.mapHomotopyEquiv (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv (ZMod p) G)
  let iso_bar_std : (T_mod.mapHomologicalComplex _).obj
        ((F.mapHomologicalComplex _).obj (Rep.barComplex (ZMod p) G)) ≅
      (T_mod.mapHomologicalComplex _).obj
        (Rep.standardComplex.forget₂ToModuleCat (ZMod p) G) :=
    (T_mod.mapHomologicalComplex _).mapIso
      ((F.mapHomologicalComplex _).mapIso (Rep.barComplex.isoStandardComplex (ZMod p) G))
  exact (HomotopyEquiv.ofIso e_bar).trans
    ((HomotopyEquiv.ofIso iso_bar_std).trans (h_std.trans (HomotopyEquiv.ofIso e_sing.symm)))

private lemma tensorBarPi_forget₂_eq {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A : Rep.{0} (ZMod p) G) :
    ((forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))).mapHomologicalComplex _).map
        (tensorBarPi A) =
      (tensorBarForget₂HomotopyEquiv A).hom := by
  let F := forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  rcases i with _ | i
  · have h0 := congrArg (fun m ↦ m.f 0)
      (Rep.standardComplex.εToSingle₀_comp_eq (ZMod p) G)
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a m
    have hm : ((Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv (ZMod p) G).hom.f 0)
        ((F.map ((Rep.barComplex.isoStandardComplex (ZMod p) G).hom.f 0)) m) =
        (F.map ((Rep.barResolution (ZMod p) G).π.f 0)) m := by
      have hm0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0)
        ((F.map ((Rep.barComplex.isoStandardComplex (ZMod p) G).hom.f 0)) m)
      exact hm0.symm
    change (F.map (ρ_ A).hom) (a ⊗ₜ[ZMod p] (F.map ((Rep.barResolution (ZMod p) G).π.f 0)) m) =
      (F.map (ρ_ A).hom) (a ⊗ₜ[ZMod p]
        ((Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv (ZMod p) G).hom.f 0)
          ((F.map ((Rep.barComplex.isoStandardComplex (ZMod p) G).hom.f 0)) m))
    rw [hm]
  · have hL : IsZero (((F.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (Rep.{0} (ZMod p) G)).obj A)).X (i + 1)) :=
      F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 A (i + 1) (by simp))
    exact hL.eq_of_tgt _ _

private lemma quasiIso_tensorBarPi {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A : Rep.{0} (ZMod p) G) : QuasiIso (tensorBarPi A) := by
  let F := forget₂ (Rep.{0} (ZMod p) G) (ModuleCat.{0} (ZMod p))
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology (tensorBarPi A) F,
    tensorBarPi_forget₂_eq]
  exact quasiIso_of_homotopyEquiv (tensorBarForget₂HomotopyEquiv A)

private noncomputable def tensorBarResolution {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A : Rep.{0} (ZMod p) G) : ProjectiveResolution A where
  complex := tensorBarComplex A
  projective n := projective_tensor_of_projective A ((Rep.barComplex (ZMod p) G).X n)
  π := tensorBarPi A
  quasiIso := quasiIso_tensorBarPi A

private noncomputable def tensorBarYonedaIso {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A B : Rep.{0} (ZMod p) G) :
    (tensorBarComplex A).linearYonedaObj (ZMod p) B ≅
      (Rep.barComplex (ZMod p) G).linearYonedaObj (ZMod p) ((Rep.ihom A).obj B) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (Rep.MonoidalClosed.linearHomEquiv A ((Rep.barComplex (ZMod p) G).X i) B).toModuleIso)
    ?_
  intro i j hij
  ext f
  have h1 := (ihom.adjunction A).homEquiv_naturality_left
    ((Rep.barComplex (ZMod p) G).d j i) f
  dsimp [Rep.MonoidalClosed.linearHomEquiv, tensorBarComplex]
  exact h1

private noncomputable def extIsoGroupCohomologyLinHom {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (A B : Rep.{0} (ZMod p) G) (n : ℕ) :
    ((_root_.Ext (ZMod p) (Rep.{0} (ZMod p) G) n).obj (Opposite.op A)).obj B ≅
      groupCohomology (Rep.of (Representation.linHom A.ρ B.ρ)) n :=
  (tensorBarResolution A).isoExt n B ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod p)) _ n).mapIso
      (tensorBarYonedaIso A B)) ≪≫
    (Rep.barResolution.extIso (ZMod p) G ((Rep.ihom A).obj B) n).symm ≪≫
    (groupCohomologyIsoExt ((Rep.ihom A).obj B) n).symm

/-- `Ext²_{𝔽_p G}(V, V)` is trivial iff `H²(G, End_{𝔽_p}(V))` is trivial. -/
theorem isZero_ext2_iff_h2_linHom {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) :
    IsZero (((_root_.Ext (ZMod p) (Rep.{0} (ZMod p) G) 2).obj
        (Opposite.op (Rep.of ρ))).obj (Rep.of ρ)) ↔
      Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2) := by
  have hiso := extIsoGroupCohomologyLinHom (Rep.of ρ) (Rep.of ρ) 2
  constructor
  · intro hz
    exact (ModuleCat.isZero_iff_subsingleton).mp (hz.of_iso hiso.symm)
  · intro hsub
    exact ((ModuleCat.isZero_iff_subsingleton).mpr hsub).of_iso hiso

/-- Derived-category `Ext²_{𝔽_p G}(V, V) = 0` iff `H²(G, End_{𝔽_p}(V)) = 0`. -/
theorem subsingleton_ext2_iff_h2_linHom {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [CategoryTheory.HasExt.{w} (Rep (ZMod p) G)] :
    Subsingleton (CategoryTheory.Abelian.Ext.{w} (Rep.of ρ) (Rep.of ρ) 2) ↔
      Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2) := by
  rw [CategoryTheory.Abelian.Ext.subsingleton_iff_isZero_Ext (k := ZMod p)]
  exact isZero_ext2_iff_h2_linHom ρ

private noncomputable def groupCohomologyIsoOfEquiv {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V₁ V₂ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] {ρ₁ : Representation (ZMod p) G V₁}
    {ρ₂ : Representation (ZMod p) G V₂} (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    groupCohomology (Rep.of ρ₁) n ≅ groupCohomology (Rep.of ρ₂) n :=
  groupCohomologyIsoExt (Rep.of ρ₁) n ≪≫
    ((_root_.Ext (ZMod p) (Rep (ZMod p) G) n).obj (Opposite.op _)).mapIso (Rep.mkIso e) ≪≫
    (groupCohomologyIsoExt (Rep.of ρ₂) n).symm

private lemma subsingleton_h2_dualTensor_iff_linHom {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2) ↔
      Subsingleton (groupCohomology (Rep.of (ρ.tprod ρ.dual)) 2) := by
  let e : (ρ.tprod ρ.dual).Equiv (Representation.linHom ρ ρ) :=
    (Representation.TensorProduct.comm ρ ρ.dual).trans
      (Representation.Equiv.dualTensorHomOfProjective ρ ρ)
  let hiso := groupCohomologyIsoOfEquiv e 2
  constructor
  · intro h
    exact (ModuleCat.isZero_iff_subsingleton).mp
      (((ModuleCat.isZero_iff_subsingleton).mpr h).of_iso hiso)
  · intro h
    exact (ModuleCat.isZero_iff_subsingleton).mp
      (((ModuleCat.isZero_iff_subsingleton).mpr h).of_iso hiso.symm)

/-- For finite-dimensional `V`, `Ext²_{𝔽_p G}(V, V) = 0` iff `H²(G, V ⊗ V^*) = 0`. -/
theorem subsingleton_ext2_iff_h2_dualTensor {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] (ρ : Representation (ZMod p) G V)
    [CategoryTheory.HasExt.{w} (Rep (ZMod p) G)] :
    Subsingleton (CategoryTheory.Abelian.Ext.{w} (Rep.of ρ) (Rep.of ρ) 2) ↔
      Subsingleton (groupCohomology (Rep.of (ρ.tprod ρ.dual)) 2) :=
  (subsingleton_ext2_iff_h2_linHom ρ).trans (subsingleton_h2_dualTensor_iff_linHom ρ)

private lemma projective_rep_of_asModule {k : Type*} {G : Type*} [CommRing k] [Monoid G]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] : Projective (Rep.of ρ) :=
  Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective (Rep.of ρ)
    (@ModuleCat.projective_of_categoryTheory_projective k[G] _ (ModuleCat.of k[G] ρ.asModule) ‹_›)

/-- If `V` is projective over `𝔽_p G`, then `Ext²_{𝔽_p G}(V, V) = 0`. -/
theorem subsingleton_ext2_of_projective {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [Module.Projective (ZMod p)[G] ρ.asModule]
    [CategoryTheory.HasExt.{w} (Rep (ZMod p) G)] :
    Subsingleton (CategoryTheory.Abelian.Ext.{w} (Rep.of ρ) (Rep.of ρ) 2) := by
  have : Projective (Rep.of ρ) := projective_rep_of_asModule ρ
  exact CategoryTheory.Abelian.Ext.subsingleton_of_projective (Rep.of ρ) (Rep.of ρ) 1

/-- If `V` is projective over `𝔽_p G`, then `H²(G, End_{𝔽_p}(V)) = 0`. -/
theorem subsingleton_h2_linHom_of_projective {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [Module.Projective (ZMod p)[G] ρ.asModule] :
    Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2) := by
  have : Projective (Rep.of ρ) := projective_rep_of_asModule ρ
  have hz : IsZero (((_root_.Ext (ZMod p) (Rep.{0} (ZMod p) G) 2).obj
      (Opposite.op (Rep.of ρ))).obj (Rep.of ρ)) :=
    isZero_Ext_succ_of_projective (Rep.of ρ) (Rep.of ρ) 1
  exact (isZero_ext2_iff_h2_linHom ρ).mp hz

/-- If `V` is finitely generated and projective over `𝔽_p G`, then `H²(G, V ⊗ V^*) = 0`. -/
theorem subsingleton_h2_dualTensor_of_projective {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] (ρ : Representation (ZMod p) G V)
    [Module.Projective (ZMod p)[G] ρ.asModule] :
    Subsingleton (groupCohomology (Rep.of (ρ.tprod ρ.dual)) 2) :=
  (subsingleton_h2_dualTensor_iff_linHom ρ).mp (subsingleton_h2_linHom_of_projective ρ)

private noncomputable def repULiftFunctor {p : ℕ} [Fact p.Prime] {G : Type*} {G₀ : Type}
    [Group G] [Group G₀] (eG : G ≃* G₀) : Rep.{0} (ZMod p) G₀ ⥤ Rep.{w} (ZMod p) G where
  obj X :=
    Rep.of
      { toFun := fun g ↦
          { toFun := fun x ↦ ULift.up (X.ρ (eG g) x.down)
            map_add' := fun x y ↦ by simp [map_add]; rfl
            map_smul' := fun r x ↦ by simp [map_smul]; rfl }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ ↦ by ext x; simp [map_mul] }
  map {X Y} f :=
    Rep.ofHom
      ⟨{ toFun := fun x ↦ ULift.up (f.hom x.down)
         map_add' := fun x y ↦ by simp [map_add]; rfl
         map_smul' := fun r x ↦ by simp [map_smul]; rfl },
        fun g ↦ by ext x; simp [Rep.hom_comm_apply]⟩
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private lemma repULiftFunctor_additive {p : ℕ} [Fact p.Prime] {G : Type*} {G₀ : Type}
    [Group G] [Group G₀] (eG : G ≃* G₀) : (repULiftFunctor.{w} (p := p) eG).Additive where
  map_add := by intros; ext x; rfl

private lemma repULiftFunctor_projective_free {p : ℕ} [Fact p.Prime] {G : Type*} {G₀ : Type}
    [Group G] [Group G₀] (eG : G ≃* G₀) (β : Type) :
    Projective ((repULiftFunctor.{w} (p := p) eG).obj (Rep.free (ZMod p) G₀ β)) := by
  refine ⟨fun {Y Z} f e _ ↦ ?_⟩
  rw [Rep.epi_iff_surjective] at *
  have hsurj : Function.Surjective e.hom := ‹_›
  choose y hy using fun b : β ↦
    hsurj (f.hom (ULift.up (Finsupp.single b (MonoidAlgebra.single (1 : G₀) (1 : ZMod p)))))
  let ρY₀ : Representation (ZMod p) G₀ Y.V := Y.ρ.comp eG.symm.toMonoidHom
  let g0 : (Representation.free (ZMod p) G₀ β).IntertwiningMap ρY₀ :=
    Representation.freeLift ρY₀ y
  let g : (repULiftFunctor.{w} (p := p) eG).obj (Rep.free (ZMod p) G₀ β) ⟶ Y :=
    Rep.ofHom
      ⟨{ toFun := fun x ↦ g0 x.down
         map_add' := fun x y ↦ g0.map_add x.down y.down
         map_smul' := fun r x ↦ g0.map_smul r x.down },
        fun γ ↦ by
          ext x
          simpa [repULiftFunctor, ρY₀] using LinearMap.congr_fun (g0.isIntertwining' (eG γ))
            x.down⟩
  let uMap : (Rep.free (ZMod p) G₀ β).V →ₗ[ZMod p]
      ((repULiftFunctor.{w} (p := p) eG).obj (Rep.free (ZMod p) G₀ β)).V :=
    { toFun := ULift.up
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let lhs : (Rep.free (ZMod p) G₀ β).V →ₗ[ZMod p] Z.V := (g ≫ e).hom.toLinearMap ∘ₗ uMap
  let rhs : (Rep.free (ZMod p) G₀ β).V →ₗ[ZMod p] Z.V := f.hom.toLinearMap ∘ₗ uMap
  have hlin : ∀ x : β →₀ (ZMod p)[G₀], lhs x = rhs x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | single b r =>
      induction r using MonoidAlgebra.induction_on with
      | of g₀ =>
        have harg : ((repULiftFunctor.{w} (p := p) eG).obj (Rep.free (ZMod p) G₀ β)).ρ
            (eG.symm g₀) (ULift.up (Finsupp.single b (MonoidAlgebra.single 1 1))) =
            uMap (Finsupp.single b (MonoidAlgebra.of (ZMod p) G₀ g₀)) := by
          apply congrArg ULift.up
          change (Representation.free (ZMod p) G₀ β (eG (eG.symm g₀)))
            (Finsupp.single b (MonoidAlgebra.single 1 1)) = _
          rw [eG.apply_symm_apply]
          change ((Representation.leftRegular (ZMod p) G₀).finsupp β g₀)
            (Finsupp.single b (MonoidAlgebra.single 1 1)) = _
          rw [Representation.finsupp_single, Representation.ofMulAction_single, smul_eq_mul,
            mul_one, MonoidAlgebra.of_apply]
        have hLHS : lhs (Finsupp.single b (MonoidAlgebra.of (ZMod p) G₀ g₀)) =
            e.hom (Y.ρ (eG.symm g₀) (y b)) := by
          change e.hom (g0 (Finsupp.single b (MonoidAlgebra.of (ZMod p) G₀ g₀))) = _
          rw [MonoidAlgebra.of_apply, Representation.freeLift_single_single, one_smul]
          rfl
        have hRHS : rhs (Finsupp.single b (MonoidAlgebra.of (ZMod p) G₀ g₀)) =
            Z.ρ (eG.symm g₀)
              (f.hom (ULift.up (Finsupp.single b (MonoidAlgebra.single 1 1)))) := by
          have hcommf := Rep.hom_comm_apply f (eG.symm g₀)
            (ULift.up (Finsupp.single b (MonoidAlgebra.single 1 1)))
          change f.hom (uMap (Finsupp.single b (MonoidAlgebra.of (ZMod p) G₀ g₀))) = _
          rw [← harg]
          exact hcommf
        rw [hLHS, hRHS, Rep.hom_comm_apply e (eG.symm g₀), hy b]
      | add r₁ r₂ hr₁ hr₂ =>
        rw [Finsupp.single_add, map_add, map_add, hr₁, hr₂]
      | smul c r hr =>
        have hsm : Finsupp.single b (c • r) = c • Finsupp.single b r := by ext; simp
        rw [hsm, map_smul, map_smul, hr]
  refine ⟨g, ?_⟩
  ext1
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  rintro ⟨x⟩
  exact hlin x

private lemma repULiftFunctor_projective {p : ℕ} [Fact p.Prime] {G : Type*} {G₀ : Type}
    [Group G] [Group G₀] (eG : G ≃* G₀) (P : Rep.{0} (ZMod p) G₀) [Projective P] :
    Projective ((repULiftFunctor.{w} (p := p) eG).obj P) := by
  let π : Rep.free (ZMod p) G₀ P.V ⟶ P := Rep.freeLift (ZMod p) G₀ P id
  have hsurj : Function.Surjective π.hom := fun x ↦
    ⟨Finsupp.single x (MonoidAlgebra.single 1 1), by simp [π]⟩
  have hEpi : Epi π := (Rep.epi_iff_surjective π).mpr hsurj
  let ι : P ⟶ Rep.free (ZMod p) G₀ P.V := Projective.factorThru (𝟙 P) π
  have hcomp : ι ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
  let Φ := repULiftFunctor.{w} (p := p) eG
  have : Projective (Φ.obj (Rep.free (ZMod p) G₀ P.V)) := repULiftFunctor_projective_free eG P.V
  refine ⟨fun {Y Z} f e _ ↦ ⟨Φ.map ι ≫ Projective.factorThru (Φ.map π ≫ f) e, ?_⟩⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, ← Φ.map_comp, hcomp, Φ.map_id,
    Category.id_comp]

private noncomputable def uLiftModFunctor {k : Type} [CommRing k] :
    ModuleCat.{0} k ⥤ ModuleCat.{w} k where
  obj M := ModuleCat.of k (ULift.{w, 0} M)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ULift.up (f.hom x.down)
      map_add' := fun x y ↦ by simp [map_add]; rfl
      map_smul' := fun r x ↦ by simp [map_smul]; rfl }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private instance uLiftModFunctor_additive {k : Type} [CommRing k] :
    (uLiftModFunctor.{w} (k := k)).Additive where
  map_add := by intros; ext x; rfl

/-- Universe descent from `Ext²(V, V) = 0` over an arbitrary group `G ≃* G₀` (`G₀ : Type`)
to `H²(G₀, End_{𝔽_p}(V)) = 0`. -/
theorem subsingleton_h2_linHom_of_ext2_mulEquiv {p : ℕ} [Fact p.Prime] {G : Type*} {G₀ : Type}
    [Group G] [Group G₀] (eG : G ≃* G₀) {V : Type w} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) {d : ℕ} (ρ₀ : Representation (ZMod p) G₀ (Fin d → ZMod p))
    (eRep : ρ.Equiv (ρ₀.comp eG.toMonoidHom))
    [CategoryTheory.HasExt.{w'} (Rep.{w} (ZMod p) G)]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{w'} (Rep.of ρ) (Rep.of ρ) 2)) :
    Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ₀ ρ₀)) 2) := by
  let Φ := repULiftFunctor.{w} (p := p) eG
  have : Φ.Additive := repULiftFunctor_additive eG
  let A₀ : Rep.{0} (ZMod p) G₀ := Rep.of ρ₀
  let A : Rep.{w} (ZMod p) G := Rep.of ρ
  let eA : Φ.obj A₀ ≅ A := Rep.mkIso <| Representation.Equiv.mk
    { toFun := fun x ↦ eRep.symm x.down
      map_add' := fun x y ↦ eRep.symm.map_add x.down y.down
      map_smul' := fun r x ↦ eRep.symm.map_smul r x.down
      invFun := fun v ↦ ULift.up (eRep v)
      left_inv := fun ⟨x⟩ ↦ congrArg ULift.up (eRep.apply_symm_apply x)
      right_inv := fun v ↦ eRep.symm_apply_apply v }
    fun g ↦ by
      ext ⟨x⟩
      exact LinearMap.congr_fun (eRep.symm.isIntertwining' g) x
  let F_v := forget₂ (Rep.{w} (ZMod p) G) (ModuleCat.{w} (ZMod p))
  let F₀ := forget₂ (Rep.{0} (ZMod p) G₀) (ModuleCat.{0} (ZMod p))
  let U := uLiftModFunctor.{w} (k := ZMod p)
  let h_eqv : HomotopyEquiv
      ((F_v.mapHomologicalComplex _).obj ((Φ.mapHomologicalComplex _).obj (tensorBarComplex A₀)))
      ((F_v.mapHomologicalComplex _).obj
        ((Φ.mapHomologicalComplex _).obj ((ChainComplex.single₀ (Rep.{0} (ZMod p) G₀)).obj A₀))) :=
    U.mapHomotopyEquiv (tensorBarForget₂HomotopyEquiv A₀)
  let π_lift : (Φ.mapHomologicalComplex _).obj (tensorBarComplex A₀) ⟶
      (ChainComplex.single₀ (Rep.{w} (ZMod p) G)).obj A :=
    (Φ.mapHomologicalComplex _).map (tensorBarPi A₀) ≫
      (HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.down ℕ) 0).hom.app A₀ ≫
      (ChainComplex.single₀ (Rep.{w} (ZMod p) G)).map eA.hom
  have hq1 : QuasiIso ((Φ.mapHomologicalComplex _).map (tensorBarPi A₀)) := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F_v]
    have hcomm0 : (F_v.mapHomologicalComplex _).map
        ((Φ.mapHomologicalComplex _).map (tensorBarPi A₀)) = h_eqv.hom := by
      refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
      have hi := congrArg (fun m ↦ m.f i) (tensorBarPi_forget₂_eq A₀)
      apply ModuleCat.hom_ext
      ext ⟨x⟩
      have hxi := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi) x
      change ULift.up (((F₀.mapHomologicalComplex _).map (tensorBarPi A₀)).f i x) =
        ULift.up (((tensorBarForget₂HomotopyEquiv A₀).hom.f i) x)
      rw [hxi]
    rw [hcomm0]
    exact quasiIso_of_homotopyEquiv h_eqv
  let iso_sing : (Φ.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (Rep.{0} (ZMod p) G₀)).obj A₀) ≅
      (ChainComplex.single₀ (Rep.{w} (ZMod p) G)).obj A :=
    (HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.down ℕ) 0).app A₀ ≪≫
      (ChainComplex.single₀ (Rep.{w} (ZMod p) G)).mapIso eA
  have hq : QuasiIso π_lift := by
    change QuasiIso (((Φ.mapHomologicalComplex _).map (tensorBarPi A₀)) ≫ iso_sing.hom)
    exact quasiIso_comp ((Φ.mapHomologicalComplex _).map (tensorBarPi A₀)) iso_sing.hom
  have : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) G₀) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod p) G₀)
  let P_lift : ProjectiveResolution A :=
    { complex := (Φ.mapHomologicalComplex _).obj (tensorBarComplex A₀)
      projective := fun n ↦ @repULiftFunctor_projective _ _ _ _ _ _ eG
        ((tensorBarComplex A₀).X n) ((tensorBarResolution A₀).projective n)
      π := π_lift
      quasiIso := hq }
  have hSub0 : Subsingleton (CategoryTheory.Abelian.Ext.{0} A₀ A₀ 2) := by
    rw [(tensorBarResolution A₀).subsingleton_ext_succ_iff 1]
    have hSub_w := ((P_lift.subsingleton_ext_succ_iff 1).mp hExt)
    intro f₀ hf₀
    let f₀' : (tensorBarComplex A₀).X 2 ⟶ A₀ := f₀
    have hf₀' : (tensorBarComplex A₀).d 3 2 ≫ f₀' = 0 := hf₀
    let f : P_lift.complex.X 2 ⟶ A := Φ.map f₀' ≫ eA.hom
    have hf : P_lift.complex.d 3 2 ≫ f = 0 := by
      change (Φ.map ((tensorBarComplex A₀).d 3 2) ≫ Φ.map f₀') ≫ eA.hom = 0
      rw [← Φ.map_comp, hf₀', Φ.map_zero, zero_comp]
    obtain ⟨g, hg⟩ := hSub_w f hf
    let u₁ : ((tensorBarComplex A₀).X 1).V →ₗ[ZMod p] (P_lift.complex.X 1).V :=
      { toFun := ULift.up
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let d₀ : (Φ.obj A₀).V →ₗ[ZMod p] A₀.V :=
      { toFun := fun x ↦ x.down
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let g₀ : (tensorBarComplex A₀).X 1 ⟶ A₀ :=
      Rep.ofHom
        ⟨d₀ ∘ₗ eA.inv.hom.toLinearMap ∘ₗ g.hom.toLinearMap ∘ₗ u₁,
          fun g_elt ↦ by
            apply LinearMap.ext
            intro x
            have h1 := Rep.hom_comm_apply g (eG.symm g_elt) (ULift.up x)
            have h2 := Rep.hom_comm_apply eA.inv (eG.symm g_elt) (g.hom (ULift.up x))
            have h12 := congrArg ULift.down ((congrArg eA.inv.hom h1).trans h2)
            change (eA.inv.hom (g.hom (ULift.up (((tensorBarComplex A₀).X 1).ρ g_elt x)))).down =
              ρ₀ g_elt (eA.inv.hom (g.hom (ULift.up x))).down
            have hact : ((P_lift.complex.X 1).ρ (eG.symm g_elt)) (ULift.up x) =
                ULift.up (((tensorBarComplex A₀).X 1).ρ g_elt x) := by
              change ULift.up (((tensorBarComplex A₀).X 1).ρ (eG (eG.symm g_elt)) x) = _
              rw [eG.apply_symm_apply]
            rw [← hact, h12]
            change ((Φ.obj A₀).ρ (eG.symm g_elt) (eA.inv.hom (g.hom (ULift.up x)))).down = _
            change A₀.ρ (eG (eG.symm g_elt)) (eA.inv.hom (g.hom (ULift.up x))).down = _
            rw [eG.apply_symm_apply]⟩
    refine ⟨g₀, ?_⟩
    ext1
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hgx := congrArg (fun m : _ ⟶ A ↦ (eA.inv.hom (m.hom (ULift.up x))).down) hg
    have hlhs : (eA.inv.hom ((P_lift.complex.d (1 + 1) 1 ≫ g).hom (ULift.up x))).down =
        ((tensorBarComplex A₀).d (1 + 1) 1 ≫ g₀).hom x := rfl
    have hrhs : (eA.inv.hom (f.hom (ULift.up x))).down = f₀.hom x :=
      congrArg (fun m : Φ.obj A₀ ⟶ Φ.obj A₀ ↦ (m.hom (ULift.up (f₀.hom x))).down) eA.hom_inv_id
    change ((tensorBarComplex A₀).d (1 + 1) 1 ≫ g₀).hom x = f₀.hom x
    rw [← hlhs, ← hrhs]
    exact hgx
  exact (subsingleton_ext2_iff_h2_linHom ρ₀).mp hSub0

end ExtCohomologyBridge

section MatrixLiftStep

private def liftValZMod {p s : ℕ} (x : ZMod (p ^ s)) : ZMod (p ^ (s + 1)) :=
  ((x.val : ℕ) : ZMod (p ^ (s + 1)))

private def mulPowPZMod {p s : ℕ} (a : ZMod p) : ZMod (p ^ (s + 1)) :=
  (p : ZMod (p ^ (s + 1))) ^ s * (a.val : ZMod (p ^ (s + 1)))

private def divPowPZMod {p s : ℕ} (z : ZMod (p ^ (s + 1))) : ZMod p :=
  ((z.val / p ^ s : ℕ) : ZMod p)

private lemma cast_liftValZMod {p s : ℕ} [Fact p.Prime] (x : ZMod (p ^ s)) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)) (liftValZMod x) = x := by
  simp [liftValZMod]

private lemma liftValZMod_one {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    liftValZMod (p := p) (s := s) 1 = 1 := by
  have : Fact (1 < p ^ s) := ⟨one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (Nat.ne_zero_of_lt hs)⟩
  simp [liftValZMod, ZMod.val_one]

private lemma cast_mulPowPZMod {p s : ℕ} (_hs : 1 ≤ s) (a : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)) (mulPowPZMod (s := s) a) = 0 := by
  rw [mulPowPZMod, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma mulPowPZMod_zero {p s : ℕ} :
    mulPowPZMod (p := p) (s := s) 0 = 0 := by
  simp [mulPowPZMod]

private lemma mulPowPZMod_add {p s : ℕ} [Fact p.Prime] (a b : ZMod p) :
    mulPowPZMod (s := s) (a + b) = mulPowPZMod (s := s) a + mulPowPZMod (s := s) b := by
  have hnat : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val :=
    ZMod.val_add a b ▸ Nat.mod_add_div (a.val + b.val) p
  have hcast : ((p ^ s * (a + b).val : ℕ) : ZMod (p ^ (s + 1))) +
      ((p ^ (s + 1) * ((a.val + b.val) / p) : ℕ) : ZMod (p ^ (s + 1))) =
      ((p ^ s * a.val : ℕ) : ZMod (p ^ (s + 1))) +
        ((p ^ s * b.val : ℕ) : ZMod (p ^ (s + 1))) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    congr 1
    calc p ^ s * (a + b).val + p ^ (s + 1) * ((a.val + b.val) / p)
        = p ^ s * ((a + b).val + p * ((a.val + b.val) / p)) := by rw [pow_succ']; ring
      _ = p ^ s * (a.val + b.val) := by rw [hnat]
      _ = p ^ s * a.val + p ^ s * b.val := mul_add _ _ _
  have hzero : ((p ^ (s + 1) * ((a.val + b.val) / p) : ℕ) : ZMod (p ^ (s + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hzero, add_zero] at hcast
  have hmul (z : ZMod p) :
      (p : ZMod (p ^ (s + 1))) ^ s * (z.val : ZMod (p ^ (s + 1))) =
        ((p ^ s * z.val : ℕ) : ZMod (p ^ (s + 1))) := by
    rw [Nat.cast_mul, Nat.cast_pow]
  rw [mulPowPZMod, mulPowPZMod, mulPowPZMod, hmul, hmul, hmul]
  exact hcast

private lemma mulPowPZMod_neg {p s : ℕ} [Fact p.Prime] (a : ZMod p) :
    mulPowPZMod (s := s) (-a) = -mulPowPZMod (s := s) a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mulPowPZMod_add, neg_add_cancel, mulPowPZMod_zero]

private lemma nat_pow_succ_mul_add (p s u v q : ℕ) (h : u + p * q = v) :
    p ^ s * u + p ^ (s + 1) * q = p ^ s * v := by
  rw [pow_succ', ← h]
  ring

private lemma mulPowPZMod_mul_left {p s : ℕ} [Fact p.Prime] (x : ZMod (p ^ (s + 1))) (a : ZMod p) :
    x * mulPowPZMod (s := s) a =
      mulPowPZMod (s := s) (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p) x * a) := by
  let y := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p) x
  have hy : (y * a).val + p * ((x.val * a.val) / p) = x.val * a.val := by
    have hmul : y * a = ((x.val * a.val : ℕ) : ZMod p) := by
      have hxc : y = ((x.val : ℕ) : ZMod p) := by
        change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p) x = _
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rw [hxc, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hmod : (y * a).val = (x.val * a.val) % p := by
      rw [hmul, ZMod.val_natCast]
    rw [hmod, Nat.mod_add_div]
  have hcast : ((p ^ s * (y * a).val : ℕ) : ZMod (p ^ (s + 1))) +
      ((p ^ (s + 1) * ((x.val * a.val) / p) : ℕ) : ZMod (p ^ (s + 1))) =
      (x.val : ZMod (p ^ (s + 1))) *
        ((p : ZMod (p ^ (s + 1))) ^ s * (a.val : ZMod (p ^ (s + 1)))) := by
    have hnat_eq : p ^ s * (y * a).val + p ^ (s + 1) * ((x.val * a.val) / p) =
        x.val * (p ^ s * a.val) :=
      (nat_pow_succ_mul_add p s _ _ _ hy).trans (by ring)
    rw [← Nat.cast_add, hnat_eq]
    push_cast
    rfl
  have hzero : ((p ^ (s + 1) * ((x.val * a.val) / p) : ℕ) : ZMod (p ^ (s + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hzero, add_zero] at hcast
  conv_lhs => rw [← ZMod.natCast_zmod_val x, mulPowPZMod, ← hcast]
  rw [mulPowPZMod, Nat.cast_mul, Nat.cast_pow]

private lemma mulPowPZMod_mul_right {p s : ℕ} [Fact p.Prime] (a : ZMod p)
    (x : ZMod (p ^ (s + 1))) :
    mulPowPZMod (s := s) a * x =
      mulPowPZMod (s := s)
        (a * ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p) x) := by
  rw [mul_comm, mulPowPZMod_mul_left, mul_comm]

private lemma divPowPZMod_mulPowPZMod {p s : ℕ} [Fact p.Prime] (a : ZMod p) :
    divPowPZMod (p := p) (s := s) (mulPowPZMod (s := s) a) = a := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hlt : p ^ s * a.val < p ^ (s + 1) := by
    rw [pow_succ', mul_comm (p : ℕ) (p ^ s)]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (pow_pos hp_pos s)
  have hval : (mulPowPZMod (p := p) (s := s) a).val = p ^ s * a.val := by
    have : mulPowPZMod (p := p) (s := s) a = ((p ^ s * a.val : ℕ) : ZMod (p ^ (s + 1))) := by
      simp [mulPowPZMod]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [divPowPZMod, hval, Nat.mul_div_right _ (pow_pos hp_pos s), ZMod.natCast_zmod_val]

private lemma mulPowPZMod_injective {p s : ℕ} [Fact p.Prime] :
    Function.Injective (mulPowPZMod (p := p) (s := s)) :=
  fun _ _ h ↦ by simpa [divPowPZMod_mulPowPZMod] using congrArg (divPowPZMod (p := p) (s := s)) h

private lemma mulPowPZMod_divPowPZMod {p s : ℕ} [Fact p.Prime] {z : ZMod (p ^ (s + 1))}
    (hz : ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)) z = 0) :
    mulPowPZMod (s := s) (divPowPZMod (p := p) (s := s) z) = z := by
  have hcast : ((z.val : ℕ) : ZMod (p ^ s)) = 0 := by simpa [ZMod.castHom_apply] using hz
  have hdvd : p ^ s ∣ z.val := (ZMod.natCast_eq_zero_iff z.val (p ^ s)).mp hcast
  have hlt : z.val / p ^ s < p := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm (p ^ s) p, ← pow_succ']
    exact ZMod.val_lt z
  rw [mulPowPZMod, divPowPZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private def liftMat {p s d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) :
    Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1))) :=
  M.map liftValZMod

private def mulPowPMat {p s d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod p)) :
    Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1))) :=
  M.map mulPowPZMod

private def divPowPMat {p s d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) :
    Matrix (Fin d) (Fin d) (ZMod p) :=
  M.map divPowPZMod

private def castMatP {p s d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) :
    Matrix (Fin d) (Fin d) (ZMod p) :=
  M.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p))

private lemma mulPowPMat_add {p s d : ℕ} [Fact p.Prime]
    (A B : Matrix (Fin d) (Fin d) (ZMod p)) :
    mulPowPMat (s := s) (A + B) = mulPowPMat (s := s) A + mulPowPMat (s := s) B := by
  ext i j
  simp [mulPowPMat, mulPowPZMod_add]

private lemma mulPowPMat_sub {p s d : ℕ} [Fact p.Prime]
    (A B : Matrix (Fin d) (Fin d) (ZMod p)) :
    mulPowPMat (s := s) (A - B) = mulPowPMat (s := s) A - mulPowPMat (s := s) B := by
  ext i j
  simp [mulPowPMat, sub_eq_add_neg, mulPowPZMod_add, mulPowPZMod_neg]

private lemma mulPowPMat_zero {p s d : ℕ} :
    mulPowPMat (p := p) (s := s) (d := d) 0 = 0 := by
  ext i j
  simp [mulPowPMat, mulPowPZMod_zero]

private lemma mulPowPMat_injective {p s d : ℕ} [Fact p.Prime] :
    Function.Injective (mulPowPMat (p := p) (s := s) (d := d)) := by
  intro A B h
  ext i j
  exact mulPowPZMod_injective (congrFun (congrFun h i) j)

private lemma mulPowPZMod_sum {p s : ℕ} [Fact p.Prime] {ι : Type*} (t : Finset ι)
    (f : ι → ZMod p) :
    mulPowPZMod (p := p) (s := s) (∑ k ∈ t, f k) =
      ∑ k ∈ t, mulPowPZMod (p := p) (s := s) (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mulPowPZMod_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulPowPZMod_add, ih]

private lemma mul_mulPowPMat {p s d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) (A : Matrix (Fin d) (Fin d) (ZMod p)) :
    M * mulPowPMat (s := s) A = mulPowPMat (s := s) (castMatP M * A) := by
  ext i j
  simp only [Matrix.mul_apply, mulPowPMat, castMatP, Matrix.map_apply, mulPowPZMod_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mulPowPZMod_mul_left (M i k) (A k j)

private lemma mulPowPMat_mul {p s d : ℕ} [Fact p.Prime]
    (A : Matrix (Fin d) (Fin d) (ZMod p)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) :
    mulPowPMat (s := s) A * M = mulPowPMat (s := s) (A * castMatP M) := by
  ext i j
  simp only [Matrix.mul_apply, mulPowPMat, castMatP, Matrix.map_apply, mulPowPZMod_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mulPowPZMod_mul_right (A i k) (M k j)

private lemma mulPowPMat_mul_mulPowPMat {p s d : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (A B : Matrix (Fin d) (Fin d) (ZMod p)) :
    mulPowPMat (s := s) A * mulPowPMat (s := s) B = 0 := by
  rw [mul_mulPowPMat]
  have hc : castMatP (mulPowPMat (p := p) (s := s) A) = 0 := by
    ext i j
    change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)
      (mulPowPZMod (p := p) (s := s) (A i j)) = 0
    rw [mulPowPZMod, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega),
      zero_mul]
  rw [hc, Matrix.zero_mul, mulPowPMat_zero]

/-- One inductive lifting step from $\mathrm{GL}_d(\mathbb{Z}/p^s\mathbb{Z})$ to
$\mathrm{GL}_d(\mathbb{Z}/p^{s+1}\mathbb{Z})$ using $H^2(G, \mathrm{End}_{\mathbb{F}_p}(V)) = 0$.
-/
theorem exists_next_gl_lift_of_h2 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {d : ℕ}
    {θ₁ : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod p)}
    {ρ₀ : Representation (ZMod p) G (Fin d → ZMod p)}
    (hρ₀ : ∀ g v, ρ₀ g v = Matrix.mulVec (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) v)
    (hH2 : Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ₀ ρ₀)) 2))
    {s : ℕ} (hs : 1 ≤ s)
    (θ_s : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ s)))
    (hθ_s : (glReduceModPow p s d hs).comp θ_s = θ₁) :
    ∃ θ_next : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (s + 1))),
      (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)))).comp θ_next = θ_s := by
  have hρ₀_toLin : ∀ g, ρ₀ g = Matrix.toLin' (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) := by
    intro g
    apply LinearMap.ext
    intro v
    exact hρ₀ g v
  let π_s := ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s))
  let θ_tilde : G → Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1))) := fun g ↦ liftMat (θ_s g)
  have hθ_tilde_one : θ_tilde 1 = 1 := by
    ext i j
    simp only [θ_tilde, liftMat, Matrix.map_apply, map_one, Units.val_one, Matrix.one_apply]
    split_ifs with hij
    · exact liftValZMod_one hs
    · simp [liftValZMod]
  have hcast_tilde : ∀ g, castMatP (θ_tilde g) = (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) := by
    intro g
    ext i j
    have hπ := DFunLike.congr_fun hθ_s g
    have hπij := congrArg (fun X : Matrix.GeneralLinearGroup (Fin d) (ZMod p) ↦
      (X : Matrix (Fin d) (Fin d) (ZMod p)) i j) hπ
    simp only [MonoidHom.coe_comp, Function.comp_apply, glReduceModPow_apply_entry] at hπij
    rw [← hπij]
    change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)
        (liftValZMod ((θ_s g : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) i j)) =
      ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
        ((θ_s g : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) i j)
    rw [liftValZMod, map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val ((θ_s g : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) i j),
      map_natCast]
  let c : G × G → Matrix (Fin d) (Fin d) (ZMod p) := fun gh ↦
    divPowPMat (θ_tilde gh.1 * θ_tilde gh.2 - θ_tilde (gh.1 * gh.2))
  have hc_spec : ∀ g h, mulPowPMat (s := s) (c (g, h)) =
      θ_tilde g * θ_tilde h - θ_tilde (g * h) := by
    intro g h
    ext i j
    apply mulPowPZMod_divPowPZMod
    dsimp only [θ_tilde, liftMat]
    simp only [map_sub, Matrix.sub_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply,
      cast_liftValZMod, Units.val_mul, sub_self]
  have hc_cocycle : ∀ g h j,
      (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) * c (h, j) - c (g * h, j) +
        c (g, h * j) - c (g, h) * (θ₁ j : Matrix (Fin d) (Fin d) (ZMod p)) = 0 := by
    intro g h j
    apply mulPowPMat_injective
    rw [mulPowPMat_sub, mulPowPMat_add, mulPowPMat_sub, mulPowPMat_zero]
    rw [← hcast_tilde g, ← mul_mulPowPMat, ← hcast_tilde j, ← mulPowPMat_mul]
    rw [hc_spec, hc_spec, hc_spec, hc_spec]
    noncomm_ring
  let A_rep := Rep.of (Representation.linHom ρ₀ ρ₀)
  let f_mat : G × G → Matrix (Fin d) (Fin d) (ZMod p) := fun gh ↦
    c gh * (θ₁ (gh.1 * gh.2)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p))
  let f : G × G → A_rep := fun gh ↦ Matrix.toLin' (f_mat gh)
  have hf_mem : f ∈ groupCohomology.cocycles₂ A_rep := by
    rw [groupCohomology.mem_cocycles₂_def]
    intro g h j
    change (Representation.linHom ρ₀ ρ₀ g) (f (h, j)) - f (g * h, j) + f (g, h * j) - f (g, h) = 0
    have hlin : (Representation.linHom ρ₀ ρ₀ g) (f (h, j)) =
        Matrix.toLin' ((θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) * f_mat (h, j) *
          (θ₁ g⁻¹ : Matrix (Fin d) (Fin d) (ZMod p))) := by
      simp only [Representation.linHom_apply, f, hρ₀_toLin]
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
      congr 1
      simp only [f_mat, Matrix.mul_assoc]
    rw [hlin]
    simp only [f, ← map_sub, ← map_add]
    rw [show (0 : A_rep) = Matrix.toLin' 0 by simp]
    congr 1
    have h_eq : (θ₁ g : Matrix _ _ _) * f_mat (h, j) * (θ₁ g⁻¹ : Matrix _ _ _) -
        f_mat (g * h, j) + f_mat (g, h * j) - f_mat (g, h) =
        ((θ₁ g : Matrix _ _ _) * c (h, j) - c (g * h, j) + c (g, h * j) -
          c (g, h) * (θ₁ j : Matrix _ _ _)) *
          (θ₁ (g * h * j)⁻¹ : Matrix _ _ _) := by
      simp only [f_mat]
      have h1 : (θ₁ (h * j)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) *
          (θ₁ g⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) =
          (θ₁ (g * h * j)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) := by
        rw [← Units.val_mul, ← θ₁.map_mul]
        congr 2
        group
      have h3 : (θ₁ (g * h)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) =
          (θ₁ j : Matrix (Fin d) (Fin d) (ZMod p)) *
            (θ₁ (g * h * j)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) := by
        rw [← Units.val_mul, ← θ₁.map_mul]
        congr 2
        group
      have h4 : (θ₁ (g * h * j)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) =
          (θ₁ (g * (h * j))⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) := by
        congr 2
        group
      calc (θ₁ g : Matrix _ _ _) * (c (h, j) * (θ₁ (h * j)⁻¹ : Matrix _ _ _)) *
            (θ₁ g⁻¹ : Matrix _ _ _) -
            c (g * h, j) * (θ₁ (g * h * j)⁻¹ : Matrix _ _ _) +
            c (g, h * j) * (θ₁ (g * (h * j))⁻¹ : Matrix _ _ _) -
            c (g, h) * (θ₁ (g * h)⁻¹ : Matrix _ _ _)
          = (θ₁ g : Matrix _ _ _) * c (h, j) * ((θ₁ (h * j)⁻¹ : Matrix _ _ _) *
              (θ₁ g⁻¹ : Matrix _ _ _)) -
            c (g * h, j) * (θ₁ (g * h * j)⁻¹ : Matrix _ _ _) +
            c (g, h * j) * (θ₁ (g * h * j)⁻¹ : Matrix _ _ _) -
            c (g, h) * ((θ₁ j : Matrix _ _ _) * (θ₁ (g * h * j)⁻¹ : Matrix _ _ _)) := by
            rw [← h4, ← h3, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ((θ₁ g : Matrix _ _ _) * c (h, j) - c (g * h, j) + c (g, h * j) -
              c (g, h) * (θ₁ j : Matrix _ _ _)) *
              (θ₁ (g * h * j)⁻¹ : Matrix _ _ _) := by
            rw [h1]
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    rw [h_eq, hc_cocycle, Matrix.zero_mul]
  let f_cyc : groupCohomology.cocycles₂ A_rep := ⟨f, hf_mem⟩
  have hf_zero : groupCohomology.H2π A_rep f_cyc = 0 := Subsingleton.elim _ _
  rw [groupCohomology.H2π_eq_zero_iff] at hf_zero
  obtain ⟨α_lin, hα_lin⟩ := hf_zero
  let α : G → Matrix (Fin d) (Fin d) (ZMod p) := fun g ↦ LinearMap.toMatrix' (α_lin g)
  have hα : ∀ g h, c (g, h) =
      (θ₁ g : Matrix _ _ _) * α h * (θ₁ h : Matrix _ _ _) -
        α (g * h) * (θ₁ (g * h) : Matrix _ _ _) +
        α g * (θ₁ g : Matrix _ _ _) * (θ₁ h : Matrix _ _ _) := by
    intro g h
    have hpt := congrFun hα_lin (g, h)
    simp only [groupCohomology.d₁₂_hom_apply, f_cyc, groupCohomology.cocycles₂.coe_mk] at hpt
    have hmat := congrArg LinearMap.toMatrix' hpt
    simp only [map_add, map_sub, f, LinearMap.toMatrix'_toLin'] at hmat
    have hlin : LinearMap.toMatrix' ((A_rep.ρ g) (α_lin h)) =
        (θ₁ g : Matrix _ _ _) * α h * (θ₁ g⁻¹ : Matrix _ _ _) := by
      simp only [A_rep, Representation.linHom_apply, hρ₀_toLin, α,
        LinearMap.toMatrix'_comp]
      rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', Matrix.mul_assoc]
    rw [hlin] at hmat
    have hmat_mul :=
      congrArg (fun M : Matrix (Fin d) (Fin d) (ZMod p) ↦
        M * (θ₁ (g * h) : Matrix (Fin d) (Fin d) (ZMod p))) hmat
    have hid1 : (θ₁ (g * h)⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) *
        (θ₁ (g * h) : Matrix (Fin d) (Fin d) (ZMod p)) = 1 := by
      rw [← Units.val_mul, ← θ₁.map_mul, inv_mul_cancel, θ₁.map_one, Units.val_one]
    have hid2 : (θ₁ g⁻¹ : Matrix (Fin d) (Fin d) (ZMod p)) *
        (θ₁ (g * h) : Matrix (Fin d) (Fin d) (ZMod p)) =
        (θ₁ h : Matrix (Fin d) (Fin d) (ZMod p)) := by
      rw [← Units.val_mul, ← θ₁.map_mul]
      congr 2
      group
    have hid3 : (θ₁ (g * h) : Matrix (Fin d) (Fin d) (ZMod p)) =
        (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) *
          (θ₁ h : Matrix (Fin d) (Fin d) (ZMod p)) := by
      rw [← Units.val_mul, ← θ₁.map_mul]
    simp only [f_mat, Matrix.mul_assoc, hid1, Matrix.mul_one, Matrix.add_mul,
      Matrix.sub_mul] at hmat_mul
    rw [hid2] at hmat_mul
    rw [← hmat_mul, hid3]
    simp only [α, Matrix.mul_assoc]
  have hα_one : α 1 = 0 := by
    have h0 := hα 1 1
    have hc11 : c (1, 1) = 0 := by
      apply mulPowPMat_injective
      rw [hc_spec, one_mul, hθ_tilde_one, mul_one, sub_self, mulPowPMat_zero]
    rw [hc11, map_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, mul_one] at h0
    simpa [sub_add_cancel] using h0.symm
  let θ_mat : G → Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1))) := fun g ↦
    θ_tilde g - mulPowPMat (s := s) (α g * (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)))
  have hθ_one : θ_mat 1 = 1 := by
    simp [θ_mat, hθ_tilde_one, hα_one, mulPowPMat_zero]
  have hθ_mul : ∀ g h, θ_mat (g * h) = θ_mat g * θ_mat h := by
    intro g h
    dsimp [θ_mat]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, mulPowPMat_mul_mulPowPMat hs, sub_zero]
    have hL : θ_tilde g * mulPowPMat (s := s) (α h * (θ₁ h : Matrix _ _ _)) =
        mulPowPMat (s := s) ((θ₁ g : Matrix _ _ _) * (α h * (θ₁ h : Matrix _ _ _))) := by
      rw [mul_mulPowPMat, hcast_tilde g]
    have hR : mulPowPMat (s := s) (α g * (θ₁ g : Matrix _ _ _)) * θ_tilde h =
        mulPowPMat (s := s) (α g * (θ₁ g : Matrix _ _ _) * (θ₁ h : Matrix _ _ _)) := by
      rw [mulPowPMat_mul, hcast_tilde h]
    rw [hL, hR]
    have hdiff : θ_tilde g * θ_tilde h - θ_tilde (g * h) = mulPowPMat (s := s) (c (g, h)) :=
      (hc_spec g h).symm
    apply sub_eq_zero.mp
    calc θ_tilde (g * h) - mulPowPMat (s := s) (α (g * h) * (θ₁ (g * h) : Matrix _ _ _)) -
          (θ_tilde g * θ_tilde h -
            mulPowPMat (s := s) ((θ₁ g : Matrix _ _ _) * (α h * (θ₁ h : Matrix _ _ _))) -
            mulPowPMat (s := s) (α g * (θ₁ g : Matrix _ _ _) * (θ₁ h : Matrix _ _ _)))
        = -(θ_tilde g * θ_tilde h - θ_tilde (g * h)) +
            mulPowPMat (s := s) ((θ₁ g : Matrix _ _ _) * α h * (θ₁ h : Matrix _ _ _) -
              α (g * h) * (θ₁ (g * h) : Matrix _ _ _) +
              α g * (θ₁ g : Matrix _ _ _) * (θ₁ h : Matrix _ _ _)) := by
          rw [mulPowPMat_add, mulPowPMat_sub]
          simp only [Matrix.mul_assoc]
          abel
      _ = -mulPowPMat (s := s) (c (g, h)) + mulPowPMat (s := s) (c (g, h)) := by
          rw [hdiff, hα g h]
      _ = 0 := neg_add_cancel _
  let θ_next : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (s + 1))) :=
    { toFun := fun g ↦
        { val := θ_mat g
          inv := θ_mat g⁻¹
          val_inv := by rw [← hθ_mul, mul_inv_cancel, hθ_one]
          inv_val := by rw [← hθ_mul, inv_mul_cancel, hθ_one] }
      map_one' := Units.ext hθ_one
      map_mul' := fun g h ↦ Units.ext (hθ_mul g h) }
  refine ⟨θ_next, ?_⟩
  ext g i j
  rw [MonoidHom.coe_comp, Function.comp_apply, Matrix.GeneralLinearGroup.map_apply]
  change (ZMod.castHom _ (ZMod (p ^ s)))
    ((θ_tilde g - mulPowPMat (s := s) (α g * (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)))) i j) =
    (θ_s g : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) i j
  dsimp only [θ_tilde, liftMat, mulPowPMat]
  rw [Matrix.sub_apply, map_sub, Matrix.map_apply, cast_liftValZMod, Matrix.map_apply,
    cast_mulPowPZMod hs, sub_zero]

end MatrixLiftStep

end Papers.arxiv_2411_16379
