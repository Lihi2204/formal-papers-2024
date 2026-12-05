module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2401_14143.Modules

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Abelian Categories of Symmetric Rack and Symmetric Quandle Modules

Abelian category structures on `SymRackModuleCat X` and `SymQuandleModuleCat X` (Section 3 of
Karmakar--Saraf--Singh, `arXiv:2401.14143v1`) and equivalences with full subcategories of
`TrunkMap (SymRack.trunk X) abTrunk`.

## Main declarations

* `SymRackModuleCat`, `SymRackModuleCat.instCategory`, `SymRackModuleCat.instPreadditive`,
  `SymRackModuleCat.isoOfEquiv`, `SymRackModuleCat.equivOfIso`,
  `SymRackModuleCat.isIso_iff_bijective`, `SymRackModuleCat.toTrunkMapFunctor`,
  `SymRackModuleCat.equivTrunkMapSubcat`: category of symmetric rack modules and trunk-map
  equivalence.
* `SymRackModuleCat.zeroModule`, `SymRackModuleCat.prodModule`, `SymRackModuleCat.prodBicone`,
  `SymRackModuleCat.kerModule`, `SymRackModuleCat.cokerModule`, `SymRackModuleCat.instAbelian`:
  explicit zero object, binary biproducts, kernels, cokernels, and abelian structure.
* `SymQuandleModuleCat`, `SymQuandleModuleCat.forgetToRack`,
  `SymQuandleModuleCat.equivTrunkMapSubcat`, `SymQuandleModuleCat.equivRackFullSubcat`,
  `SymQuandleModuleCat.instAbelian`: category of symmetric quandle modules and abelian structure.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 3, Definition `\label{map}` (`lines 323–333`): `SymRackModuleCat.isoOfEquiv`,
    `SymRackModuleCat.equivOfIso`, `SymRackModuleCat.isIso_iff_bijective`.
  - Section 3, Remark (`lines 335–337`): `SymRackModuleCat`, `SymQuandleModuleCat`,
    `SymRackModuleCat.instAbelian`, `SymQuandleModuleCat.instAbelian`,
    `SymRackModuleCat.equivTrunkMapSubcat`, `SymQuandleModuleCat.equivTrunkMapSubcat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle CategoryTheory CategoryTheory.Limits
open scoped Quandles

universe u v

/-! ### Category of Symmetric Rack Modules -/

/-- The category `SymRackModuleCat X` of modules over a symmetric rack `X`. -/
structure SymRackModuleCat (X : Type u) [SymmetricRack X] : Type (max u (v + 1)) where
  /-- The underlying `SymRackModule X`. -/
  obj : SymRackModule.{u, v} X

namespace SymRackModuleCat
section Category
variable {X : Type u} [SymmetricRack X]

/-- Category structure on `SymRackModuleCat X`. -/
instance instCategory : Category.{max u v} (SymRackModuleCat.{u, v} X) where
  Hom M N := SymRackModuleHom M.obj N.obj
  id M := SymRackModuleHom.id M.obj
  comp f g := SymRackModuleHom.comp g f
  id_comp _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.comp_id _
  comp_id _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.id_comp _
  assoc _ _ _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.comp_assoc _ _ _
@[ext] theorem hom_ext {M N : SymRackModuleCat.{u, v} X} {f g : M ⟶ N}
    (h : ∀ x : X, f.app x = g.app x) : f = g := SymRackModuleHom.ext h
@[simp, grind =] theorem id_app (M : SymRackModuleCat.{u, v} X) (x : X) :
    (𝟙 M : M ⟶ M).app x = AddMonoidHom.id (M.obj.fiber x) := rfl
@[simp, grind =] theorem comp_app {M N P : SymRackModuleCat.{u, v} X} (f : M ⟶ N) (g : N ⟶ P)
    (x : X) : (f ≫ g).app x = (g.app x).comp (f.app x) := rfl

/-- Preadditive structure on `SymRackModuleCat X`. -/
instance instPreadditive : Preadditive (SymRackModuleCat.{u, v} X) where
  homGroup _ _ := SymRackModuleHom.instAddCommGroup
  add_comp _ _ _ _ _ h := hom_ext fun x ↦ AddMonoidHom.ext fun _ ↦ map_add (h.app x) _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- Construct an isomorphism in `SymRackModuleCat X` from a `SymRackModuleEquiv`. -/
def isoOfEquiv {M N : SymRackModuleCat.{u, v} X}
    (e : SymRackModuleEquiv M.obj N.obj) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := hom_ext fun x ↦ AddMonoidHom.ext fun a ↦ (e.app x).symm_apply_apply a
  inv_hom_id := hom_ext fun x ↦ AddMonoidHom.ext fun b ↦ (e.app x).apply_symm_apply b
@[simp] theorem isoOfEquiv_hom {M N : SymRackModuleCat.{u, v} X}
    (e : SymRackModuleEquiv M.obj N.obj) : (isoOfEquiv e).hom = e.toHom := rfl
@[simp] theorem isoOfEquiv_inv {M N : SymRackModuleCat.{u, v} X}
    (e : SymRackModuleEquiv M.obj N.obj) : (isoOfEquiv e).inv = e.symm.toHom := rfl

/-- Extract a `SymRackModuleEquiv` from an isomorphism in `SymRackModuleCat X`. -/
def equivOfIso {M N : SymRackModuleCat.{u, v} X} (e : M ≅ N) : SymRackModuleEquiv M.obj N.obj :=
  ⟨fun x ↦ { toFun := e.hom.app x, invFun := e.inv.app x, map_add' := (e.hom.app x).map_add
             left_inv := fun a ↦
               DFunLike.congr_fun (congrArg (fun k : M ⟶ M ↦ k.app x) e.hom_inv_id) a
             right_inv := fun b ↦
               DFunLike.congr_fun (congrArg (fun k : N ⟶ N ↦ k.app x) e.inv_hom_id) b },
   e.hom.map_phi, e.hom.map_psi, e.hom.map_eta⟩

/-- A morphism `f : M ⟶ N` in `SymRackModuleCat X` is an isomorphism iff every component is
bijective. -/
theorem isIso_iff_bijective {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    IsIso f ↔ ∀ x : X, Function.Bijective (f.app x) :=
  ⟨fun _ x ↦ ((equivOfIso (asIso f)).app x).bijective, fun hbij ↦
    (isoOfEquiv ⟨fun x ↦ AddEquiv.ofBijective (f.app x) (hbij x),
      f.map_phi, f.map_psi, f.map_eta⟩).isIso_hom⟩

/-- Full faithful functor embedding `SymRackModuleCat X` into
`TrunkMap (SymRack.trunk X) abTrunk`. -/
def toTrunkMapFunctor : SymRackModuleCat.{u, v} X ⥤ TrunkMap (SymRack.trunk X) abTrunk.{v} where
  obj M := M.obj.toTrunkMap
  map f := f.toTrunkNatTrans
  map_id _ := TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  map_comp _ _ := TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
@[simp] theorem toTrunkMapFunctor_obj (M : SymRackModuleCat.{u, v} X) :
    toTrunkMapFunctor.obj M = M.obj.toTrunkMap := rfl
@[simp] theorem toTrunkMapFunctor_map {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    toTrunkMapFunctor.map f = f.toTrunkNatTrans := rfl

/-- `SymRackModuleCat.toTrunkMapFunctor` is fully faithful. -/
def fullyFaithfulToTrunkMapFunctor : (toTrunkMapFunctor (X := X)).FullyFaithful :=
  ⟨SymRackModuleHom.ofTrunkNatTrans, SymRackModuleHom.toTrunkNatTrans_ofTrunkNatTrans,
   SymRackModuleHom.ofTrunkNatTrans_toTrunkNatTrans⟩
/-- Fullness of `SymRackModuleCat.toTrunkMapFunctor`. -/
instance instFullToTrunkMapFunctor : (toTrunkMapFunctor (X := X)).Full :=
  fullyFaithfulToTrunkMapFunctor.full
/-- Faithfulness of `SymRackModuleCat.toTrunkMapFunctor`. -/
instance instFaithfulToTrunkMapFunctor : (toTrunkMapFunctor (X := X)).Faithful :=
  fullyFaithfulToTrunkMapFunctor.faithful

/-- The object property on `TrunkMap (SymRack.trunk X) abTrunk` cutting out symmetric rack
modules. -/
abbrev trunkMapProperty : ObjectProperty (TrunkMap (SymRack.trunk X) abTrunk.{v}) :=
  SymRack.IsModuleTrunkMap

/-- Evaluation of `eqToIso` on trunk maps with identical object components. -/
theorem eqToIso_trunkMap_app {H₁ H₂ : TrunkMap (SymRack.trunk X) abTrunk.{v}}
    (h : H₁ = H₂) (x : X) (hobj : H₁.obj x = H₂.obj x) (u : H₁.obj x) :
    ((eqToIso h).hom.app x).hom u = (hobj ▸ u : H₂.obj x) := by subst h; rfl

/-- Convert a natural transformation between module trunk maps into a `SymRackModuleHom`. -/
def homOfTrunkNatTrans {F G : TrunkMap (SymRack.trunk X) abTrunk.{v}}
    (hF : SymRack.IsModuleTrunkMap F) (hG : SymRack.IsModuleTrunkMap G) (α : F ⟶ G) :
    SymRackModuleHom (SymRackModule.ofTrunkMap F hF) (SymRackModule.ofTrunkMap G hG) :=
  ⟨fun x ↦ (α.app x).hom,
   fun x y a ↦
     (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.alpha x y rfl))) a).symm,
   fun x y b ↦
     (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.beta x y rfl))) b).symm,
   fun x a ↦
     (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.gamma x rfl))) a).symm⟩

/-- Equivalence of categories between `SymRackModuleCat X` and the full subcategory of
`TrunkMap (SymRack.trunk X) abTrunk` on `SymRack.IsModuleTrunkMap`. -/
def equivTrunkMapSubcat :
    SymRackModuleCat.{u, v} X ≌ (trunkMapProperty (X := X)).FullSubcategory where
  functor :=
    { obj := fun M ↦ ⟨M.obj.toTrunkMap, M.obj.toTrunkMap_isModuleTrunkMap⟩
      map := fun f ↦ ObjectProperty.homMk f.toTrunkNatTrans
      map_id := fun _ ↦ ObjectProperty.hom_ext _ <|
        TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ ObjectProperty.hom_ext _ <|
        TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) }
  inverse :=
    { obj := fun F ↦ ⟨SymRackModule.ofTrunkMap F.obj F.property⟩
      map := fun {F G} α ↦ homOfTrunkNatTrans F.property G.property α.hom
      map_id := fun _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun M ↦ Iso.refl M)
    (fun {_ _} _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun F ↦
    ObjectProperty.isoMk (P := trunkMapProperty (X := X))
      (eqToIso (SymRackModule.toTrunkMap_ofTrunkMap F.obj F.property))) (by
    intro F G α; apply ObjectProperty.hom_ext; apply TrunkNatTrans.ext; intro x
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : F.obj.obj x) ↦ ?_)
    have hF := eqToIso_trunkMap_app (SymRackModule.toTrunkMap_ofTrunkMap F.obj F.property) x rfl a
    have hG := eqToIso_trunkMap_app (SymRackModule.toTrunkMap_ofTrunkMap G.obj G.property) x rfl
      ((α.hom.app x).hom a)
    exact hG.trans (congrArg (α.hom.app x).hom hF).symm)
  functor_unitIso_comp M := by
    apply ObjectProperty.hom_ext; apply TrunkNatTrans.ext; intro x
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.obj.fiber x) ↦ ?_)
    exact eqToIso_trunkMap_app (SymRackModule.toTrunkMap_ofTrunkMap M.obj.toTrunkMap
      M.obj.toTrunkMap_isModuleTrunkMap) x rfl a
end Category

/-! ### Explicit Abelian Category Structure on `SymRackModuleCat X` -/

section AbelianStructure

/-- The zero symmetric rack module over `X`, with `PUnit` fiber at every `x : X`. -/
def zeroModule (X : Type u) [SymmetricRack X] : SymRackModule.{u, v} X where
  fiber _ := PUnit.{v + 1}
  instAddCommGroup _ := inferInstance
  phi _ _ := 0
  psi _ _ := 0
  eta _ := 0
  map_phi_phi _ _ _ _ := rfl
  map_phi_psi _ _ _ _ := rfl
  map_eta_eta _ _ := rfl
  map_eta_phi _ _ _ := rfl
  map_psi_symm _ _ _ := rfl
  map_phi_inv _ _ _ := rfl
  map_psi_act _ _ _ _ := rfl
  map_phi_psi_eta _ _ _ := rfl
@[simp] theorem zeroModule_fiber (X : Type u) [SymmetricRack X] (x : X) :
    (zeroModule.{u, v} X).fiber x = PUnit.{v + 1} := rfl

variable {X : Type u} [SymmetricRack X]

/-- The object `⟨zeroModule X⟩` is a zero object in `SymRackModuleCat X`. -/
theorem isZero_zeroModule : IsZero (⟨zeroModule.{u, v} X⟩ : SymRackModuleCat.{u, v} X) := by
  refine ⟨fun M ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ AddMonoidHom.ext fun _ ↦ ?_⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl⟩⟩⟩
  change f.app x (0 : PUnit) = (0 : M.obj.fiber x); exact map_zero (f.app x)
/-- `SymRackModuleCat X` has a zero object. -/
instance instHasZeroObject : HasZeroObject (SymRackModuleCat.{u, v} X) :=
  isZero_zeroModule.hasZeroObject

/-- Transport of a pair across an equality of base points acts componentwise. -/
theorem prod_eq_rec {M N : SymRackModule.{u, v} X} {a b : X} (h : a = b)
    (u : M.fiber a) (v : N.fiber a) :
    (h ▸ (u, v) : M.fiber b × N.fiber b) = ((h ▸ u : M.fiber b), (h ▸ v : N.fiber b)) := by
  subst h; rfl

/-- Direct product (biproduct) of two symmetric rack modules `M` and `N`. -/
def prodModule (M N : SymRackModule.{u, v} X) : SymRackModule.{u, v} X where
  fiber x := M.fiber x × N.fiber x
  instAddCommGroup _ := inferInstance
  phi x y := AddMonoidHom.prodMap (M.phi x y) (N.phi x y)
  psi x y := AddMonoidHom.prodMap (M.psi x y) (N.psi x y)
  eta x := AddMonoidHom.prodMap (M.eta x) (N.eta x)
  map_phi_phi x y z p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_phi_phi x y z p.1) (N.map_phi_phi x y z p.2)
  map_phi_psi x y z p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_phi_psi x y z p.1) (N.map_phi_psi x y z p.2)
  map_eta_eta x p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_eta_eta x p.1) (N.map_eta_eta x p.2)
  map_eta_phi x y p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_eta_phi x y p.1) (N.map_eta_phi x y p.2)
  map_psi_symm x y p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_psi_symm x y p.1) (N.map_psi_symm x y p.2)
  map_phi_inv x y p := by
    rw [prod_eq_rec]; exact Prod.ext (M.map_phi_inv x y p.1) (N.map_phi_inv x y p.2)
  map_psi_act x y z p :=
    (Prod.ext (M.map_psi_act x y z p.1) (N.map_psi_act x y z p.2)).trans
      (prod_eq_rec (M := M) (N := N) (Shelf.self_distrib (α := X)).symm _ _).symm
  map_phi_psi_eta x y p := Prod.ext (M.map_phi_psi_eta x y p.1) (N.map_phi_psi_eta x y p.2)
@[simp] theorem prodModule_fiber (M N : SymRackModule.{u, v} X) (x : X) :
    (prodModule M N).fiber x = (M.fiber x × N.fiber x) := rfl
@[simp] theorem prodModule_phi (M N : SymRackModule.{u, v} X) (x y : X) :
    (prodModule M N).phi x y = AddMonoidHom.prodMap (M.phi x y) (N.phi x y) := rfl
@[simp] theorem prodModule_psi (M N : SymRackModule.{u, v} X) (x y : X) :
    (prodModule M N).psi x y = AddMonoidHom.prodMap (M.psi x y) (N.psi x y) := rfl
@[simp] theorem prodModule_eta (M N : SymRackModule.{u, v} X) (x : X) :
    (prodModule M N).eta x = AddMonoidHom.prodMap (M.eta x) (N.eta x) := rfl

/-- Binary bicone for `M` and `N` in `SymRackModuleCat X`. -/
def prodBicone (M N : SymRackModuleCat.{u, v} X) : BinaryBicone M N where
  pt := ⟨prodModule M.obj N.obj⟩
  fst := ⟨fun x ↦ AddMonoidHom.fst (M.obj.fiber x) (N.obj.fiber x),
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  snd := ⟨fun x ↦ AddMonoidHom.snd (M.obj.fiber x) (N.obj.fiber x),
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  inl := ⟨fun x ↦ AddMonoidHom.inl (M.obj.fiber x) (N.obj.fiber x),
    fun x y _ ↦ Prod.ext rfl (N.obj.phi x y).map_zero,
    fun x y _ ↦ Prod.ext rfl (N.obj.psi x y).map_zero,
    fun x _ ↦ Prod.ext rfl (N.obj.eta x).map_zero⟩
  inr := ⟨fun x ↦ AddMonoidHom.inr (M.obj.fiber x) (N.obj.fiber x),
    fun x y _ ↦ Prod.ext (M.obj.phi x y).map_zero rfl,
    fun x y _ ↦ Prod.ext (M.obj.psi x y).map_zero rfl,
    fun x _ ↦ Prod.ext (M.obj.eta x).map_zero rfl⟩
  inl_fst := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
  inl_snd := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
  inr_fst := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
  inr_snd := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- `SymRackModuleCat X` has binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (SymRackModuleCat.{u, v} X) where
  has_binary_biproduct M N :=
    hasBinaryBiproduct_of_total (prodBicone M N) <|
      hom_ext fun x ↦ AddMonoidHom.ext fun (p : M.obj.fiber x × N.obj.fiber x) ↦
        Prod.ext (add_zero p.1) (zero_add p.2)
/-- `SymRackModuleCat X` has finite products. -/
instance instHasFiniteProducts : HasFiniteProducts (SymRackModuleCat.{u, v} X) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Transport in a family of additive subgroups commutes with subtype coercion. -/
theorem subtype_transport_val {M : SymRackModule.{u, v} X}
    (S : ∀ x : X, AddSubgroup (M.fiber x)) {a b : X} (h : a = b) (u : S a) :
    ((h ▸ u : S b) : M.fiber b) = (h ▸ (u : M.fiber a) : M.fiber b) := by subst h; rfl

private theorem ker_phi {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) {x y : X}
    {a : M.obj.fiber x} (ha : a ∈ (f.app x).ker) : M.obj.phi x y a ∈ (f.app (y ◃ x)).ker := by
  change f.app (y ◃ x) (M.obj.phi x y a) = 0
  rw [← f.map_phi, show f.app x a = 0 from ha, map_zero]
private theorem ker_psi {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) {x y : X}
    {b : M.obj.fiber y} (hb : b ∈ (f.app y).ker) : M.obj.psi x y b ∈ (f.app (y ◃ x)).ker := by
  change f.app (y ◃ x) (M.obj.psi x y b) = 0
  rw [← f.map_psi, show f.app y b = 0 from hb, map_zero]
private theorem ker_eta {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) {x : X}
    {a : M.obj.fiber x} (ha : a ∈ (f.app x).ker) :
    M.obj.eta x a ∈ (f.app (SymmetricRack.symm x)).ker := by
  change f.app (SymmetricRack.symm x) (M.obj.eta x a) = 0
  rw [← f.map_eta, show f.app x a = 0 from ha, map_zero]

/-- Fiberwise kernel submodule of a morphism `f : M ⟶ N` in `SymRackModuleCat X`. -/
def kerModule {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) : SymRackModule.{u, v} X where
  fiber x := (f.app x).ker
  instAddCommGroup _ := inferInstance
  phi x y := ((M.obj.phi x y).domRestrict (f.app x).ker).codRestrict (f.app (y ◃ x)).ker
    fun a ↦ by exact ker_phi f a.2
  psi x y := ((M.obj.psi x y).domRestrict (f.app y).ker).codRestrict (f.app (y ◃ x)).ker
    fun b ↦ by exact ker_psi f b.2
  eta x := ((M.obj.eta x).domRestrict (f.app x).ker).codRestrict
    (f.app (SymmetricRack.symm x)).ker fun a ↦ by exact ker_eta f a.2
  map_phi_phi x y z a := by
    exact Subtype.ext <| (M.obj.map_phi_phi x y z a.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (Shelf.self_distrib (α := X)).symm
        ⟨_, ker_phi f (ker_phi f a.2)⟩).symm
  map_phi_psi x y z b := by
    exact Subtype.ext <| (M.obj.map_phi_psi x y z b.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (Shelf.self_distrib (α := X)).symm
        ⟨_, ker_psi f (ker_phi f b.2)⟩).symm
  map_eta_eta x a := by
    exact Subtype.ext <| (M.obj.map_eta_eta x a.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (SymmetricRack.symm_symm x).symm a).symm
  map_eta_phi x y a := by
    exact Subtype.ext <| (M.obj.map_eta_phi x y a.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (SymmetricRack.symm_act x y).symm
        ⟨_, ker_phi f (ker_eta f a.2)⟩).symm
  map_psi_symm x y b := by
    exact Subtype.ext <| (M.obj.map_psi_symm x y b.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (SymmetricRack.symm_act x y)
        ⟨_, ker_eta f (ker_psi f b.2)⟩).symm
  map_phi_inv x y a := by
    exact Subtype.ext <| (M.obj.map_phi_inv x y a.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (SymRack.act_symm_act x y).symm a).symm
  map_psi_act x y z c := by
    exact Subtype.ext <| (M.obj.map_psi_act x y z c.1).trans
      (subtype_transport_val (fun t ↦ (f.app t).ker) (Shelf.self_distrib (α := X)).symm
        ((⟨_, ker_phi f (ker_psi f c.2)⟩ : (f.app ((z ◃ y) ◃ z ◃ x)).ker) +
          ⟨_, ker_psi f (ker_psi f c.2)⟩)).symm
  map_phi_psi_eta x y b := Subtype.ext <| M.obj.map_phi_psi_eta x y b.1
@[simp] theorem kerModule_fiber {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) (x : X) :
    (kerModule f).fiber x = (f.app x).ker := rfl

/-- Canonical inclusion of `kerModule f` into `M`. -/
def kerι {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    (⟨kerModule f⟩ : SymRackModuleCat.{u, v} X) ⟶ M :=
  ⟨fun x ↦ (f.app x).ker.subtype, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem kerι_app {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) (x : X) :
    (kerι f).app x = (f.app x).ker.subtype := rfl

/-- Universal kernel property of `kerι f`. -/
def kerIsLimit {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerι f) (hom_ext fun x ↦ AddMonoidHom.ext fun
      (a : (f.app x).ker) ↦ show f.app x a.1 = 0 from a.2)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} k hk ↦
      { app := fun x ↦ (k.app x).codRestrict (f.app x).ker fun w ↦
          DFunLike.congr_fun (congrArg (fun m : W ⟶ N ↦ m.app x) hk) w
        map_phi := fun x y w ↦ Subtype.ext (k.map_phi x y w)
        map_psi := fun x y w ↦ Subtype.ext (k.map_psi x y w)
        map_eta := fun x w ↦ Subtype.ext (k.map_eta x w) })
    (fun _ _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)
    (fun _ _ _ hm ↦ hom_ext fun x ↦ AddMonoidHom.ext fun w ↦
      Subtype.ext (DFunLike.congr_fun (congrArg (fun t : _ ⟶ M ↦ t.app x) hm) w))
/-- `SymRackModuleCat X` has kernels. -/
instance instHasKernels : HasKernels (SymRackModuleCat.{u, v} X) where
  has_limit f := ⟨⟨_, kerIsLimit f⟩⟩

private theorem mk_eq_transport_mk {M : SymRackModule.{u, v} X}
    (S : ∀ x : X, AddSubgroup (M.fiber x)) {a b : X} (h : b = a) {u : M.fiber a} {v : M.fiber b}
    (huv : u = (h ▸ v : M.fiber a)) :
    QuotientAddGroup.mk' (S a) u = (h ▸ QuotientAddGroup.mk' (S b) v : M.fiber a ⧸ S a) := by
  subst h; exact congrArg _ huv

/-- Fiberwise cokernel quotient module of a morphism `f : M ⟶ N` in `SymRackModuleCat X`. -/
def cokerModule {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) : SymRackModule.{u, v} X where
  fiber x := N.obj.fiber x ⧸ (f.app x).range
  instAddCommGroup _ := inferInstance
  phi x y := QuotientAddGroup.map (f.app x).range (f.app (y ◃ x)).range (N.obj.phi x y) <| by
    rintro _ ⟨a, rfl⟩; exact ⟨M.obj.phi x y a, (f.map_phi x y a).symm⟩
  psi x y := QuotientAddGroup.map (f.app y).range (f.app (y ◃ x)).range (N.obj.psi x y) <| by
    rintro _ ⟨b, rfl⟩; exact ⟨M.obj.psi x y b, (f.map_psi x y b).symm⟩
  eta x := QuotientAddGroup.map (f.app x).range (f.app (SymmetricRack.symm x)).range (N.obj.eta x)
    (by rintro _ ⟨a, rfl⟩; exact ⟨M.obj.eta x a, (f.map_eta x a).symm⟩)
  map_phi_phi x y z q := Quotient.inductionOn' q fun a ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (Shelf.self_distrib (α := X)).symm
      (N.obj.map_phi_phi x y z a)
  map_phi_psi x y z q := Quotient.inductionOn' q fun b ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (Shelf.self_distrib (α := X)).symm
      (N.obj.map_phi_psi x y z b)
  map_eta_eta x q := Quotient.inductionOn' q fun a ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (SymmetricRack.symm_symm x).symm
      (N.obj.map_eta_eta x a)
  map_eta_phi x y q := Quotient.inductionOn' q fun a ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (SymmetricRack.symm_act x y).symm
      (N.obj.map_eta_phi x y a)
  map_psi_symm x y q := Quotient.inductionOn' q fun b ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (SymmetricRack.symm_act x y)
      (N.obj.map_psi_symm x y b)
  map_phi_inv x y q := Quotient.inductionOn' q fun a ↦ by
    exact mk_eq_transport_mk (fun t ↦ (f.app t).range) (SymRack.act_symm_act x y).symm
      (N.obj.map_phi_inv x y a)
  map_psi_act x y z q := Quotient.inductionOn' q fun c ↦ by
    simpa only [map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.map_mk] using
      mk_eq_transport_mk (fun t ↦ (f.app t).range) (Shelf.self_distrib (α := X)).symm
        (N.obj.map_psi_act x y z c)
  map_phi_psi_eta x y q := Quotient.inductionOn' q fun b ↦ by
    have h := congrArg (QuotientAddGroup.mk' (f.app (y ◃ SymmetricRack.symm y ◃ x)).range)
      (N.obj.map_phi_psi_eta x y b)
    rwa [map_neg] at h
@[simp] theorem cokerModule_fiber {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) (x : X) :
    (cokerModule f).fiber x = (N.obj.fiber x ⧸ (f.app x).range) := rfl

/-- Canonical projection from `N` onto `cokerModule f`. -/
def cokerπ {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    N ⟶ (⟨cokerModule f⟩ : SymRackModuleCat.{u, v} X) :=
  ⟨fun x ↦ QuotientAddGroup.mk' (f.app x).range, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem cokerπ_app {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) (x : X) :
    (cokerπ f).app x = QuotientAddGroup.mk' (f.app x).range := rfl

/-- Universal cokernel property of `cokerπ f`. -/
def cokerIsColimit {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokerπ f) (hom_ext fun x ↦ AddMonoidHom.ext fun a ↦
      (QuotientAddGroup.eq_zero_iff (f.app x a)).mpr ⟨a, rfl⟩)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} k hk ↦
      ⟨fun x ↦ QuotientAddGroup.lift (f.app x).range (k.app x) <| by
          rintro _ ⟨a, rfl⟩
          exact DFunLike.congr_fun (congrArg (fun m : M ⟶ Z ↦ m.app x) hk) a,
       fun x y q ↦ Quotient.inductionOn' q fun a ↦ k.map_phi x y a,
       fun x y q ↦ Quotient.inductionOn' q fun b ↦ k.map_psi x y b,
       fun x q ↦ Quotient.inductionOn' q fun a ↦ k.map_eta x a⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)
    (fun _ _ _ hm ↦ hom_ext fun x ↦ AddMonoidHom.ext fun q ↦ Quotient.inductionOn' q fun a ↦
      DFunLike.congr_fun (congrArg (fun t : N ⟶ _ ↦ t.app x) hm) a)
/-- `SymRackModuleCat X` has cokernels. -/
instance instHasCokernels : HasCokernels (SymRackModuleCat.{u, v} X) where
  has_colimit f := ⟨⟨_, cokerIsColimit f⟩⟩

/-- Every monomorphism in `SymRackModuleCat X` is componentwise injective. -/
theorem injective_app_of_mono {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) [Mono f] (x : X) :
    Function.Injective (f.app x) := by
  have h0 : kerι f = 0 := by
    rw [← cancel_mono f, zero_comp]
    exact hom_ext fun y ↦ AddMonoidHom.ext fun (a : (f.app y).ker) ↦ show f.app y a.1 = 0 from a.2
  rw [injective_iff_map_eq_zero]; intro a ha
  exact DFunLike.congr_fun (congrArg (fun t : (⟨kerModule f⟩ : SymRackModuleCat X) ⟶ M ↦
    t.app x) h0) (⟨a, ha⟩ : (f.app x).ker)

/-- Every epimorphism in `SymRackModuleCat X` is componentwise surjective. -/
theorem surjective_app_of_epi {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) [Epi f] (x : X) :
    Function.Surjective (f.app x) := by
  have h0 : cokerπ f = 0 := by
    rw [← cancel_epi f, comp_zero]
    exact hom_ext fun y ↦ AddMonoidHom.ext fun a ↦
      (QuotientAddGroup.eq_zero_iff (f.app y a)).mpr ⟨a, rfl⟩
  intro b
  exact (QuotientAddGroup.eq_zero_iff b).mp
    (DFunLike.congr_fun (congrArg (fun t : N ⟶ _ ↦ t.app x) h0) b)

/-- Every monomorphism in `SymRackModuleCat X` is the kernel of `cokerπ f`. -/
@[instance_reducible]
noncomputable def normalMono {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) [Mono f] :
    NormalMono f where
  Z := ⟨cokerModule f⟩
  g := cokerπ f
  w := hom_ext fun x ↦ AddMonoidHom.ext fun a ↦
    (QuotientAddGroup.eq_zero_iff (f.app x a)).mpr ⟨a, rfl⟩
  isLimit :=
    let liftHom {W : SymRackModuleCat.{u, v} X} (k : W ⟶ N) (hk : k ≫ cokerπ f = 0) : W ⟶ M :=
      have hmem : ∀ (x : X) (w : W.obj.fiber x), k.app x w ∈ (f.app x).range := fun x w ↦
        (QuotientAddGroup.eq_zero_iff (k.app x w)).mp
          (DFunLike.congr_fun (congrArg (fun t : W ⟶ _ ↦ t.app x) hk) w)
      have hinj := injective_app_of_mono f
      let liftFun (x : X) (w : W.obj.fiber x) : M.obj.fiber x := (hmem x w).choose
      have hspec (x : X) (w : W.obj.fiber x) : f.app x (liftFun x w) = k.app x w :=
        (hmem x w).choose_spec
      { app := fun x ↦
          { toFun := liftFun x
            map_zero' := hinj x (by rw [hspec, map_zero, map_zero])
            map_add' := fun u v ↦ hinj x (by rw [map_add, hspec, hspec, hspec, map_add]) }
        map_phi := fun x y w ↦ hinj (y ◃ x) (by
          change f.app (y ◃ x) (M.obj.phi x y (liftFun x w)) =
            f.app (y ◃ x) (liftFun (y ◃ x) (W.obj.phi x y w))
          rw [← f.map_phi, hspec, hspec, k.map_phi])
        map_psi := fun x y w ↦ hinj (y ◃ x) (by
          change f.app (y ◃ x) (M.obj.psi x y (liftFun y w)) =
            f.app (y ◃ x) (liftFun (y ◃ x) (W.obj.psi x y w))
          rw [← f.map_psi, hspec, hspec, k.map_psi])
        map_eta := fun x w ↦ hinj (SymmetricRack.symm x) (by
          change f.app (SymmetricRack.symm x) (M.obj.eta x (liftFun x w)) =
            f.app (SymmetricRack.symm x) (liftFun (SymmetricRack.symm x) (W.obj.eta x w))
          rw [← f.map_eta, hspec, hspec, k.map_eta]) }
    have hfac {W : SymRackModuleCat.{u, v} X} (k : W ⟶ N) (hk : k ≫ cokerπ f = 0) :
        liftHom k hk ≫ f = k := hom_ext fun x ↦ AddMonoidHom.ext fun w ↦
      ((QuotientAddGroup.eq_zero_iff (k.app x w)).mp
        (DFunLike.congr_fun (congrArg (fun t : W ⟶ _ ↦ t.app x) hk) w)).choose_spec
    KernelFork.IsLimit.ofι _ _ liftHom hfac fun k hk m hm ↦ hom_ext fun x ↦ AddMonoidHom.ext
      fun w ↦ injective_app_of_mono f x <|
        (DFunLike.congr_fun (congrArg (fun t : _ ⟶ N ↦ t.app x) hm) w).trans
        (DFunLike.congr_fun (congrArg (fun t : _ ⟶ N ↦ t.app x) (hfac k hk)) w).symm

/-- Every epimorphism in `SymRackModuleCat X` is the cokernel of `kerι f`. -/
@[instance_reducible]
noncomputable def normalEpi {M N : SymRackModuleCat.{u, v} X} (f : M ⟶ N) [Epi f] :
    NormalEpi f where
  W := ⟨kerModule f⟩
  g := kerι f
  w := hom_ext fun x ↦ AddMonoidHom.ext fun (a : (f.app x).ker) ↦ show f.app x a.1 = 0 from a.2
  isColimit :=
    let descHom {Z : SymRackModuleCat.{u, v} X} (k : M ⟶ Z) (hk : kerι f ≫ k = 0) : N ⟶ Z :=
      have hker : ∀ (x : X) (a : M.obj.fiber x), f.app x a = 0 → k.app x a = 0 := fun x a ha ↦
        DFunLike.congr_fun (congrArg (fun t : (⟨kerModule f⟩ : SymRackModuleCat X) ⟶ Z ↦
          t.app x) hk) (⟨a, ha⟩ : (f.app x).ker)
      have hsurj := surjective_app_of_epi f
      let descFun (x : X) (b : N.obj.fiber x) : Z.obj.fiber x := k.app x (hsurj x b).choose
      have hwelldef (x : X) {a₁ a₂ : M.obj.fiber x} (h : f.app x a₁ = f.app x a₂) :
          k.app x a₁ = k.app x a₂ :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hker x (a₁ - a₂) (by rw [map_sub, h, sub_self]))
      have hfac (x : X) (a : M.obj.fiber x) : descFun x (f.app x a) = k.app x a :=
        hwelldef x (hsurj x (f.app x a)).choose_spec
      { app := fun x ↦
          { toFun := descFun x
            map_zero' := by simpa only [map_zero] using hfac x 0
            map_add' := fun b₁ b₂ ↦ by
              obtain ⟨a₁, rfl⟩ := hsurj x b₁; obtain ⟨a₂, rfl⟩ := hsurj x b₂
              change descFun x (f.app x a₁ + f.app x a₂) =
                descFun x (f.app x a₁) + descFun x (f.app x a₂)
              rw [← map_add, hfac, hfac, hfac, map_add] }
        map_phi := fun x y b ↦ by
          obtain ⟨a, rfl⟩ := hsurj x b
          change Z.obj.phi x y (descFun x (f.app x a)) =
            descFun (y ◃ x) (N.obj.phi x y (f.app x a))
          rw [f.map_phi, hfac, hfac, k.map_phi]
        map_psi := fun x y b ↦ by
          obtain ⟨a, rfl⟩ := hsurj y b
          change Z.obj.psi x y (descFun y (f.app y a)) =
            descFun (y ◃ x) (N.obj.psi x y (f.app y a))
          rw [f.map_psi, hfac, hfac, k.map_psi]
        map_eta := fun x b ↦ by
          obtain ⟨a, rfl⟩ := hsurj x b
          change Z.obj.eta x (descFun x (f.app x a)) =
            descFun (SymmetricRack.symm x) (N.obj.eta x (f.app x a))
          rw [f.map_eta, hfac, hfac, k.map_eta] }
    have hfac {Z : SymRackModuleCat.{u, v} X} (k : M ⟶ Z) (hk : kerι f ≫ k = 0) :
        f ≫ descHom k hk = k := hom_ext fun x ↦ AddMonoidHom.ext fun a ↦ by
      have hker : ∀ (a' : M.obj.fiber x), f.app x a' = 0 → k.app x a' = 0 := fun a' ha' ↦
        DFunLike.congr_fun (congrArg (fun t : (⟨kerModule f⟩ : SymRackModuleCat X) ⟶ Z ↦
          t.app x) hk) (⟨a', ha'⟩ : (f.app x).ker)
      have hspec := (surjective_app_of_epi f x (f.app x a)).choose_spec
      change k.app x (surjective_app_of_epi f x (f.app x a)).choose = k.app x a
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hker _ (by rw [map_sub, hspec, sub_self]))
    CokernelCofork.IsColimit.ofπ _ _ descHom hfac fun k hk m hm ↦ hom_ext fun x ↦
      AddMonoidHom.ext fun b ↦ by
        obtain ⟨a, rfl⟩ := surjective_app_of_epi f x b
        exact (DFunLike.congr_fun (congrArg (fun t : M ⟶ _ ↦ t.app x) hm) a).trans
          (DFunLike.congr_fun (congrArg (fun t : M ⟶ _ ↦ t.app x) (hfac k hk)) a).symm

/-- The category `SymRackModuleCat X` of modules over a symmetric rack `X` is abelian. -/
noncomputable instance instAbelian : Abelian (SymRackModuleCat.{u, v} X) where
  has_finite_products := instHasFiniteProducts
  has_kernels := instHasKernels
  has_cokernels := instHasCokernels
  normalMonoOfMono f _ := ⟨normalMono f⟩
  normalEpiOfEpi f _ := ⟨normalEpi f⟩
end AbelianStructure
end SymRackModuleCat

/-! ### Abelian Category of Symmetric Quandle Modules -/

/-- The category `SymQuandleModuleCat X` of modules over a symmetric quandle `X`. -/
structure SymQuandleModuleCat (X : Type u) [SymmetricQuandle X] : Type (max u (v + 1)) where
  /-- The underlying `SymQuandleModule X`. -/
  obj : SymQuandleModule.{u, v} X

namespace SymQuandleModuleCat
variable {X : Type u} [SymmetricQuandle X]

/-- Category structure on `SymQuandleModuleCat X`. -/
instance instCategory : Category.{max u v} (SymQuandleModuleCat.{u, v} X) where
  Hom M N := SymRackModuleHom M.obj.toSymRackModule N.obj.toSymRackModule
  id M := SymRackModuleHom.id M.obj.toSymRackModule
  comp f g := SymRackModuleHom.comp g f
  id_comp _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.comp_id _
  comp_id _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.id_comp _
  assoc _ _ _ := SymRackModuleHom.ext fun _ ↦ AddMonoidHom.comp_assoc _ _ _
@[ext] theorem hom_ext {M N : SymQuandleModuleCat.{u, v} X} {f g : M ⟶ N}
    (h : ∀ x : X, f.app x = g.app x) : f = g := SymRackModuleHom.ext h
@[simp, grind =] theorem id_app (M : SymQuandleModuleCat.{u, v} X) (x : X) :
    (𝟙 M : M ⟶ M).app x = AddMonoidHom.id (M.obj.fiber x) := rfl
@[simp, grind =] theorem comp_app {M N P : SymQuandleModuleCat.{u, v} X} (f : M ⟶ N) (g : N ⟶ P)
    (x : X) : (f ≫ g).app x = (g.app x).comp (f.app x) := rfl

/-- Preadditive structure on `SymQuandleModuleCat X`. -/
instance instPreadditive : Preadditive (SymQuandleModuleCat.{u, v} X) where
  homGroup _ _ := SymRackModuleHom.instAddCommGroup
  add_comp _ _ _ _ _ h := hom_ext fun x ↦ AddMonoidHom.ext fun _ ↦ map_add (h.app x) _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- Full faithful forgetful embedding `SymQuandleModuleCat X ⥤ SymRackModuleCat X`. -/
def forgetToRack : SymQuandleModuleCat.{u, v} X ⥤ SymRackModuleCat.{u, v} X where
  obj M := ⟨M.obj.toSymRackModule⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
@[simp] theorem forgetToRack_obj (M : SymQuandleModuleCat.{u, v} X) :
    forgetToRack.obj M = ⟨M.obj.toSymRackModule⟩ := rfl
@[simp] theorem forgetToRack_map {M N : SymQuandleModuleCat.{u, v} X} (f : M ⟶ N) :
    forgetToRack.map f = f := rfl

/-- `SymQuandleModuleCat.forgetToRack` is fully faithful. -/
def fullyFaithfulForgetToRack : (forgetToRack (X := X)).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl
/-- Fullness of `SymQuandleModuleCat.forgetToRack`. -/
instance instFullForgetToRack : (forgetToRack (X := X)).Full :=
  fullyFaithfulForgetToRack.full
/-- Faithfulness of `SymQuandleModuleCat.forgetToRack`. -/
instance instFaithfulForgetToRack : (forgetToRack (X := X)).Faithful :=
  fullyFaithfulForgetToRack.faithful

/-- The object property on `TrunkMap (SymRack.trunk X) abTrunk` cutting out symmetric quandle
modules. -/
abbrev trunkMapProperty : ObjectProperty (TrunkMap (SymRack.trunk X) abTrunk.{v}) :=
  SymQuandle.IsModuleTrunkMap

/-- Equivalence of categories between `SymQuandleModuleCat X` and the full subcategory of
`TrunkMap (SymRack.trunk X) abTrunk` on `SymQuandle.IsModuleTrunkMap`. -/
def equivTrunkMapSubcat :
    SymQuandleModuleCat.{u, v} X ≌ (trunkMapProperty (X := X)).FullSubcategory where
  functor :=
    { obj := fun M ↦ ⟨M.obj.toSymRackModule.toTrunkMap, M.obj.toTrunkMap_isModuleTrunkMap⟩
      map := fun f ↦ ObjectProperty.homMk f.toTrunkNatTrans
      map_id := fun _ ↦ ObjectProperty.hom_ext _ <|
        TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ ObjectProperty.hom_ext _ <|
        TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) }
  inverse :=
    { obj := fun F ↦ ⟨SymQuandleModule.ofTrunkMap F.obj F.property⟩
      map := fun α ↦
        ⟨fun x ↦ (α.hom.app x).hom,
         fun x y a ↦ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
           (α.hom.naturality (.alpha x y rfl))) a).symm,
         fun x y b ↦ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
           (α.hom.naturality (.beta x y rfl))) b).symm,
         fun x a ↦ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
           (α.hom.naturality (.gamma x rfl))) a).symm⟩
      map_id := fun _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := ⟨fun x ↦ AddMonoidHom.id (M.obj.fiber x),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      inv := ⟨fun x ↦ AddMonoidHom.id (M.obj.fiber x),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      hom_inv_id := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl })
    (fun {_ _} _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun F ↦
    ObjectProperty.isoMk (P := trunkMapProperty (X := X))
      (eqToIso (SymRackModule.toTrunkMap_ofTrunkMap F.obj F.property.1))) (by
    intro F G α
    apply ObjectProperty.hom_ext; apply TrunkNatTrans.ext; intro x
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : F.obj.obj x) ↦ ?_)
    have hF := SymRackModuleCat.eqToIso_trunkMap_app
      (SymRackModule.toTrunkMap_ofTrunkMap F.obj F.property.1) x rfl a
    have hG := SymRackModuleCat.eqToIso_trunkMap_app
      (SymRackModule.toTrunkMap_ofTrunkMap G.obj G.property.1) x rfl ((α.hom.app x).hom a)
    exact hG.trans (congrArg (α.hom.app x).hom hF).symm)
  functor_unitIso_comp M := by
    apply ObjectProperty.hom_ext; apply TrunkNatTrans.ext; intro x
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.obj.fiber x) ↦ ?_)
    exact SymRackModuleCat.eqToIso_trunkMap_app (SymRackModule.toTrunkMap_ofTrunkMap
      M.obj.toSymRackModule.toTrunkMap M.obj.toSymRackModule.toTrunkMap_isModuleTrunkMap) x rfl a

/-- The object property on `SymRackModuleCat X` cutting out symmetric quandle modules. -/
abbrev rackProperty : ObjectProperty (SymRackModuleCat.{u, v} X) := fun M ↦ M.obj.IsQuandleModule

/-- Equivalence between `SymQuandleModuleCat X` and `(rackProperty X).FullSubcategory`. -/
def equivRackFullSubcat :
    SymQuandleModuleCat.{u, v} X ≌ (rackProperty (X := X)).FullSubcategory where
  functor :=
    { obj := fun M ↦ ⟨⟨M.obj.toSymRackModule⟩, M.obj.isQuandleModule⟩
      map := fun f ↦ ObjectProperty.homMk f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun M ↦ ⟨SymQuandleModule.ofSymRackModule M.obj.obj M.property⟩
      map := fun f ↦ f.hom
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := ⟨fun x ↦ AddMonoidHom.id (M.obj.fiber x),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      inv := ⟨fun x ↦ AddMonoidHom.id (M.obj.fiber x),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      hom_inv_id := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl })
    (fun {_ _} _ ↦ hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun M ↦
    ObjectProperty.isoMk (P := rackProperty (X := X))
      { hom := ⟨fun x ↦ AddMonoidHom.id (M.obj.obj.fiber x),
          fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        inv := ⟨fun x ↦ AddMonoidHom.id (M.obj.obj.fiber x),
          fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        hom_inv_id := SymRackModuleCat.hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
        inv_hom_id := SymRackModuleCat.hom_ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl })
    (fun {_ _} _ ↦ by
      apply ObjectProperty.hom_ext; exact SymRackModuleCat.hom_ext fun _ ↦
        AddMonoidHom.ext fun _ ↦ rfl)

/-- `(rackProperty X)` contains a zero object. -/
instance instContainsZeroRackProperty : (rackProperty.{u, v} (X := X)).ContainsZero :=
  ⟨⟨SymRackModuleCat.zeroModule X⟩, SymRackModuleCat.isZero_zeroModule, fun _ _ ↦ rfl⟩
/-- `(rackProperty X)` is closed under subobjects. -/
instance instClosedSubobjectsRackProperty :
    (rackProperty.{u, v} (X := X)).IsClosedUnderSubobjects where
  prop_of_mono {_ _} f _ hN x a :=
    SymRackModuleCat.injective_app_of_mono f (x ◃ x) <| by
      rw [map_add, ← f.map_phi, ← f.map_psi, f.map_transport]; exact hN x (f.app x a)
/-- `(rackProperty X)` is closed under quotients. -/
instance instClosedQuotientsRackProperty :
    (rackProperty.{u, v} (X := X)).IsClosedUnderQuotients where
  prop_of_epi {_ _} f _ hM x b := by
    obtain ⟨a, rfl⟩ := SymRackModuleCat.surjective_app_of_epi f x b
    rw [f.map_phi, f.map_psi, ← map_add, hM x a, ← f.map_transport]

/-- `(rackProperty X)` is closed under binary products. -/
instance instClosedBinaryProductsRackProperty :
    (rackProperty.{u, v} (X := X)).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro Y ⟨⟨⟨F, π, hc⟩, hF⟩⟩
    let B := SymRackModuleCat.prodBicone (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)
    let cP : Cone F :=
      { pt := B.pt
        π :=
          { app := fun j ↦ match j with | ⟨.left⟩ => B.fst | ⟨.right⟩ => B.snd
            naturality := fun {j₁ j₂} u ↦ by
              rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
              obtain rfl : j₁ = j₂ := Discrete.eq_of_hom u
              obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _
              cases j₁ <;>
                · dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                  rw [F.map_id, Category.id_comp, Category.comp_id] } }
    have hcP : IsLimit cP :=
      { lift := fun s ↦ ⟨fun x ↦ (s.π.app ⟨.left⟩ |>.app x).prod (s.π.app ⟨.right⟩ |>.app x),
          fun x y a ↦ Prod.ext ((s.π.app ⟨.left⟩).map_phi x y a) ((s.π.app ⟨.right⟩).map_phi x y a),
          fun x y b ↦ Prod.ext ((s.π.app ⟨.left⟩).map_psi x y b) ((s.π.app ⟨.right⟩).map_psi x y b),
          fun x a ↦ Prod.ext ((s.π.app ⟨.left⟩).map_eta x a) ((s.π.app ⟨.right⟩).map_eta x a)⟩
        fac := fun _ j ↦ by
          rcases j with ⟨_ | _⟩ <;> exact SymRackModuleCat.hom_ext fun _ ↦
            AddMonoidHom.ext fun _ ↦ rfl
        uniq := fun s m hm ↦ SymRackModuleCat.hom_ext fun x ↦ AddMonoidHom.ext fun a ↦ Prod.ext
          (DFunLike.congr_fun (congrArg (fun t : _ ⟶ F.obj ⟨.left⟩ ↦ t.app x) (hm ⟨.left⟩)) a)
          (DFunLike.congr_fun (congrArg (fun t : _ ⟶ F.obj ⟨.right⟩ ↦ t.app x) (hm ⟨.right⟩)) a) }
    have hP : rackProperty.{u, v} (X := X) B.pt := fun x p ↦ by
      have hL : (F.obj ⟨.left⟩).obj.phi x x p.1 + (F.obj ⟨.left⟩).obj.psi x x p.1 =
          ((Quandle.fix (α := X)).symm ▸ p.1 : (F.obj ⟨.left⟩).obj.fiber (x ◃ x)) := by
        simpa only [SymRackModule.transport_eq_rec] using hF ⟨.left⟩ x p.1
      have hR : (F.obj ⟨.right⟩).obj.phi x x p.2 + (F.obj ⟨.right⟩).obj.psi x x p.2 =
          ((Quandle.fix (α := X)).symm ▸ p.2 : (F.obj ⟨.right⟩).obj.fiber (x ◃ x)) := by
        simpa only [SymRackModule.transport_eq_rec] using hF ⟨.right⟩ x p.2
      rw [← SymRackModule.transport_eq_rec]
      exact (Prod.ext hL hR).trans
        (SymRackModuleCat.prod_eq_rec (M := (F.obj ⟨.left⟩).obj) (N := (F.obj ⟨.right⟩).obj)
          (Quandle.fix (α := X)).symm p.1 p.2).symm
    exact (rackProperty.{u, v} (X := X)).prop_of_iso (hcP.conePointUniqueUpToIso hc) hP

/-- `(rackProperty X)` is closed under finite products. -/
instance instClosedFiniteProductsRackProperty :
    (rackProperty.{u, v} (X := X)).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'
/-- `SymQuandleModuleCat X` has finite products. -/
noncomputable instance instHasFiniteProducts :
    HasFiniteProducts (SymQuandleModuleCat.{u, v} X) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (equivRackFullSubcat.{u, v} (X := X)).functor⟩
/-- The category `SymQuandleModuleCat X` of modules over a symmetric quandle `X` is abelian. -/
noncomputable instance instAbelian : Abelian (SymQuandleModuleCat.{u, v} X) :=
  abelianOfEquivalence (equivRackFullSubcat.{u, v} (X := X)).functor
end SymQuandleModuleCat

end Papers.arxiv_2401_14143
