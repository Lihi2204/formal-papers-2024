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

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Papers.arxiv_2401_14143.ExtensionCohomology
public import Papers.arxiv_2401_14143.LowDegreeCohomology
public import Papers.arxiv_2401_14143.ModuleCategory

import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Tactic.Abel

/-!
# Homogeneous Modules, Module-Algebra Equivalence, and Extension Cohomology Comparison

Section 6 of Karmakar--Saraf--Singh (`arXiv:2401.14143v1`): equivalences between constant-fiber
homogeneous symmetric rack (and quandle) modules and left modules over `SymRackAlgebra X` (and
`SymQuandleAlgebra X`), abelianity and enough projectives/injectives, a counterexample refuting
the literal full-subcategory reading on `SymRackModule.IsHomogeneous`, and extension vs.
generalized second cohomology comparisons.

## Main declarations

* `ConstSymRackModule`, `ConstSymQuandleModule`, `SymRackModule.ofAlgebraModule`,
  `SymQuandleModule.ofAlgebraModule`: constant-fiber homogeneous modules and algebra-induced
  modules.
* `ConstSymRackModuleHom`, `ConstSymRackModuleCat`, `ConstSymQuandleModuleCat`,
  `constSymRackModuleEquivalence`, `constSymQuandleModuleEquivalence`: categories, equivalences
  with `ModuleCat`, abelian structures, and enough projectives/injectives.
* `conjPermFin3Idempotent`, `isEmpty_abelian_homogeneousQuandleFullSubcat`,
  `isEmpty_equiv_moduleCat_homogeneousQuandleFullSubcat`: counterexample on
  `Quandle.Conj (Equiv.Perm (Fin 3))` refuting idempotent completeness and abelianity of the
  literal full subcategory on `IsHomogeneous`.
* `extCohomology₂EquivSymRackCohomology₂`, `ConstSymRackModule.extCohomology₂Equiv`,
  `quandleExtCohomology₂EquivSymQuandleCohomology₂`,
  `ConstSymQuandleModule.quandleExtCohomology₂Equiv`: extension vs. generalized `H^2`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6, Remark `\label{Module-algebra}` (`lines 792–794`): `ConstSymRackModuleCat`,
    `ConstSymQuandleModuleCat`, `constSymRackModuleEquivalence`,
    `constSymQuandleModuleEquivalence`, `ConstSymRackModuleCat.{instAbelian, instEnoughProjectives,
    instEnoughInjectives}`, `ConstSymQuandleModuleCat.{instAbelian, instEnoughProjectives,
    instEnoughInjectives}`.
  - Section 6, Remark (`lines 1004–1006`): `extCohomology₂EquivSymRackCohomology₂`,
    `ConstSymRackModule.extCohomology₂Equiv`, `quandleExtCohomology₂EquivSymQuandleCohomology₂`,
    `ConstSymQuandleModule.quandleExtCohomology₂Equiv`.

## Formalization Notes

* Section 6, Remark `\label{Module-algebra}` (`lines 792–794` of `arXiv:2401.14143v1`): Section 3
  (`lines 286–293`, `323–333`) defines homogeneity as `∀ x y, A_x ≃+ A_y` while morphisms allow
  basepoint-dependent maps `(f_x)_{x ∈ X}`. On `Quandle.Conj (Equiv.Perm (Fin 3))` with
  `SymQuandleModule.trivial _ (ZMod 2)`, `conjPermFin3Idempotent` (`id` at `1`, `0` elsewhere) does
  not split in the full subcategory on `IsHomogeneous`, so that full subcategory is neither
  idempotent-complete, abelian, nor equivalent to `ModuleCat R`
  (`isEmpty_abelian_homogeneousQuandleFullSubcat`,
  `isEmpty_equiv_moduleCat_homogeneousQuandleFullSubcat`). Repaired via `ConstSymRackModuleCat` and
  `ConstSymQuandleModuleCat` matching `\mathscr{F} = (A, \phi, \psi, \eta)` in `line 1005`.
-/

public section

namespace Papers.arxiv_2401_14143

open Quandle CategoryTheory CategoryTheory.Limits
open scoped Quandles

universe u v

/-! ### Constant-Fiber Homogeneous Modules and Algebra-Module Constructions -/

/-- A constant-fiber homogeneous module `\mathscr{F} = (A, ϕ, ψ, η)` over a symmetric rack `X`. -/
structure ConstSymRackModule (X : Type u) [SymmetricRack X] : Type (max u (v + 1)) where
  /-- Common underlying abelian group fiber `A`. -/
  Carrier : Type v
  /-- Additive abelian group instance on `Carrier`. -/
  [instAddCommGroup : AddCommGroup Carrier]
  /-- Action map `ϕ_{x,y} : Carrier →+ Carrier`. -/
  phi (x y : X) : Carrier →+ Carrier
  /-- Action map `ψ_{x,y} : Carrier →+ Carrier`. -/
  psi (x y : X) : Carrier →+ Carrier
  /-- Involution map `η_x : Carrier →+ Carrier`. -/
  eta (x : X) : Carrier →+ Carrier
  map_phi_phi : ∀ x y z a, phi (y ◃ x) z (phi x y a) = phi (z ◃ x) (z ◃ y) (phi x z a)
  map_phi_psi : ∀ x y z b, phi (y ◃ x) z (psi x y b) = psi (z ◃ x) (z ◃ y) (phi y z b)
  map_eta_eta : ∀ x a, eta (SymmetricRack.symm x) (eta x a) = a
  map_eta_phi : ∀ x y a, eta (y ◃ x) (phi x y a) = phi (SymmetricRack.symm x) y (eta x a)
  map_psi_symm : ∀ x y b, psi (SymmetricRack.symm x) y b = eta (y ◃ x) (psi x y b)
  map_phi_inv : ∀ x y a, phi (SymmetricRack.symm y ◃ x) y (phi x (SymmetricRack.symm y) a) = a
  map_psi_act : ∀ x y z c,
    psi (y ◃ x) z c = phi (z ◃ x) (z ◃ y) (psi x z c) + psi (z ◃ x) (z ◃ y) (psi y z c)
  map_phi_psi_eta : ∀ x y b,
    phi (SymmetricRack.symm y ◃ x) y (psi x (SymmetricRack.symm y) (eta y b)) =
      -psi (SymmetricRack.symm y ◃ x) y b

instance ConstSymRackModule.instCarrierAddCommGroup {X : Type u} [SymmetricRack X]
    (M : ConstSymRackModule.{u, v} X) : AddCommGroup M.Carrier := M.instAddCommGroup

namespace ConstSymRackModule
section Ops
variable {X : Type u} [SymmetricRack X] (M : ConstSymRackModule.{u, v} X)
/-- View a `ConstSymRackModule X` as a constant-fiber `SymRackModule X`. -/
@[expose] def toSymRackModule : SymRackModule.{u, v} X where
  fiber _ := M.Carrier; instAddCommGroup _ := M.instAddCommGroup
  phi := M.phi; psi := M.psi; eta := M.eta
  map_phi_phi x y z a := (M.map_phi_phi x y z a).trans (SymRackModule.const_eq_rec _ _).symm
  map_phi_psi x y z b := (M.map_phi_psi x y z b).trans (SymRackModule.const_eq_rec _ _).symm
  map_eta_eta x a := (M.map_eta_eta x a).trans (SymRackModule.const_eq_rec _ _).symm
  map_eta_phi x y a := (M.map_eta_phi x y a).trans (SymRackModule.const_eq_rec _ _).symm
  map_psi_symm x y b := (M.map_psi_symm x y b).trans (SymRackModule.const_eq_rec _ _).symm
  map_phi_inv x y a := (M.map_phi_inv x y a).trans (SymRackModule.const_eq_rec _ _).symm
  map_psi_act x y z c := (M.map_psi_act x y z c).trans (SymRackModule.const_eq_rec _ _).symm
  map_phi_psi_eta := M.map_phi_psi_eta
@[simp, grind =] theorem toSymRackModule_phi_apply (x y : X) (a : M.Carrier) :
    M.toSymRackModule.phi x y a = M.phi x y a := rfl
@[simp, grind =] theorem toSymRackModule_psi_apply (x y : X) (b : M.Carrier) :
    M.toSymRackModule.psi x y b = M.psi x y b := rfl
@[simp, grind =] theorem toSymRackModule_eta_apply (x : X) (a : M.Carrier) :
    M.toSymRackModule.eta x a = M.eta x a := rfl
@[simp] theorem toSymRackModule_transport_apply {x y : X} (h : x = y) (a : M.Carrier) :
    M.toSymRackModule.transport h a = a := by subst h; rfl
/-- Every `ConstSymRackModule X` yields a homogeneous `SymRackModule X`. -/
theorem isHomogeneous_toSymRackModule : M.toSymRackModule.IsHomogeneous :=
  (SymRackModule.isHomogeneous_iff M.toSymRackModule).mpr fun _ _ ↦ ⟨AddEquiv.refl M.Carrier⟩
end Ops

section OfAlgebra
variable (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A]
/-- Construct a `ConstSymRackModule X` from a left `SymRackAlgebra X`-module `A`. -/
@[expose] def ofAlgebraModule : ConstSymRackModule.{u, v} X where
  Carrier := A; phi x y := smulAddHom (SymRackAlgebra X) A (SymRackAlgebra.phi x y)
  psi x y := smulAddHom (SymRackAlgebra X) A (SymRackAlgebra.psi x y)
  eta x := smulAddHom (SymRackAlgebra X) A (SymRackAlgebra.eta x)
  map_phi_phi x y z a := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • a) (SymRackAlgebra.phi_act_mul_phi x y z)
  map_phi_psi x y z b := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • b) (SymRackAlgebra.phi_act_mul_psi x y z)
  map_eta_eta x a := by
    simpa only [smulAddHom_apply, ← mul_smul, one_smul] using
      congrArg (· • a) (SymRackAlgebra.eta_symm_mul_eta x)
  map_eta_phi x y a := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • a) (SymRackAlgebra.phi_symm_mul_eta x y).symm
  map_psi_symm x y b := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • b) (SymRackAlgebra.psi_symm x y)
  map_phi_inv x y a := by
    simpa only [smulAddHom_apply, ← mul_smul, one_smul] using
      congrArg (· • a) (SymRackAlgebra.phi_symm_act_mul_phi_symm x y)
  map_psi_act x y z c := by
    simpa only [smulAddHom_apply, ← mul_smul, ← add_smul] using
      congrArg (· • c) (SymRackAlgebra.psi_act x y z)
  map_phi_psi_eta x y b := by
    simpa only [smulAddHom_apply, ← mul_smul, ← mul_assoc, ← neg_smul] using
      congrArg (· • b) (SymRackAlgebra.phi_symm_act_mul_psi_symm_mul_eta x y)
@[simp, grind =] theorem ofAlgebraModule_phi_apply (x y : X) (a : A) :
    (ofAlgebraModule X A).phi x y a = SymRackAlgebra.phi x y • a := rfl
@[simp, grind =] theorem ofAlgebraModule_psi_apply (x y : X) (b : A) :
    (ofAlgebraModule X A).psi x y b = SymRackAlgebra.psi x y • b := rfl
@[simp, grind =] theorem ofAlgebraModule_eta_apply (x : X) (a : A) :
    (ofAlgebraModule X A).eta x a = SymRackAlgebra.eta x • a := rfl
end OfAlgebra
end ConstSymRackModule

namespace SymRackModule
variable (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A]
/-- Constant-fiber homogeneous `SymRackModule X` induced by a left `SymRackAlgebra X`-module `A`. -/
@[expose] def ofAlgebraModule : SymRackModule.{u, v} X :=
  (ConstSymRackModule.ofAlgebraModule X A).toSymRackModule
@[simp, grind =] theorem ofAlgebraModule_phi_apply (x y : X) (a : A) :
    (ofAlgebraModule X A).phi x y a = SymRackAlgebra.phi x y • a := rfl
@[simp, grind =] theorem ofAlgebraModule_psi_apply (x y : X) (b : A) :
    (ofAlgebraModule X A).psi x y b = SymRackAlgebra.psi x y • b := rfl
@[simp, grind =] theorem ofAlgebraModule_eta_apply (x : X) (a : A) :
    (ofAlgebraModule X A).eta x a = SymRackAlgebra.eta x • a := rfl
@[simp] theorem ofAlgebraModule_transport_apply {x y : X} (h : x = y) (a : A) :
    (ofAlgebraModule X A).transport h a = a := by subst h; rfl
/-- `SymRackModule.ofAlgebraModule X A` is homogeneous. -/
theorem isHomogeneous_ofAlgebraModule : (ofAlgebraModule X A).IsHomogeneous :=
  (ConstSymRackModule.ofAlgebraModule X A).isHomogeneous_toSymRackModule
end SymRackModule

/-- A constant-fiber homogeneous module over a symmetric quandle `X`. -/
structure ConstSymQuandleModule (X : Type u) [SymmetricQuandle X] : Type (max u (v + 1))
    extends ConstSymRackModule.{u, v} X where
  map_quandle : ∀ (x : X) (a : Carrier), phi x x a + psi x x a = a

/-- Underlying constant-fiber symmetric rack module of a `ConstSymQuandleModule`. -/
add_decl_doc ConstSymQuandleModule.toConstSymRackModule

namespace ConstSymQuandleModule
section Ops
variable {X : Type u} [SymmetricQuandle X] (M : ConstSymQuandleModule.{u, v} X)
/-- View a `ConstSymQuandleModule X` as a constant-fiber `SymQuandleModule X`. -/
@[expose] def toSymQuandleModule : SymQuandleModule.{u, v} X where
  toSymRackModule := M.toConstSymRackModule.toSymRackModule
  map_quandle x a := (M.map_quandle x a).trans (SymRackModule.const_eq_rec _ _).symm
/-- Every `ConstSymQuandleModule X` yields a homogeneous `SymQuandleModule X`. -/
theorem isHomogeneous_toSymQuandleModule : M.toSymQuandleModule.toSymRackModule.IsHomogeneous :=
  M.toConstSymRackModule.isHomogeneous_toSymRackModule
end Ops

section OfAlgebra
variable (X : Type u) [SymmetricQuandle X] (A : Type v) [AddCommGroup A]
  [Module (SymQuandleAlgebra X) A]
/-- Construct a `ConstSymQuandleModule X` from a left `SymQuandleAlgebra X`-module `A`. -/
@[expose] def ofAlgebraModule : ConstSymQuandleModule.{u, v} X where
  Carrier := A; phi x y := smulAddHom (SymQuandleAlgebra X) A (SymQuandleAlgebra.phi x y)
  psi x y := smulAddHom (SymQuandleAlgebra X) A (SymQuandleAlgebra.psi x y)
  eta x := smulAddHom (SymQuandleAlgebra X) A (SymQuandleAlgebra.eta x)
  map_phi_phi x y z a := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • a) (SymQuandleAlgebra.phi_act_mul_phi x y z)
  map_phi_psi x y z b := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • b) (SymQuandleAlgebra.phi_act_mul_psi x y z)
  map_eta_eta x a := by
    simpa only [smulAddHom_apply, ← mul_smul, one_smul] using
      congrArg (· • a) (SymQuandleAlgebra.eta_symm_mul_eta x)
  map_eta_phi x y a := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • a) (SymQuandleAlgebra.phi_symm_mul_eta x y).symm
  map_psi_symm x y b := by
    simpa only [smulAddHom_apply, ← mul_smul] using
      congrArg (· • b) (SymQuandleAlgebra.psi_symm x y)
  map_phi_inv x y a := by
    simpa only [smulAddHom_apply, ← mul_smul, one_smul] using
      congrArg (· • a) (SymQuandleAlgebra.phi_symm_act_mul_phi_symm x y)
  map_psi_act x y z c := by
    simpa only [smulAddHom_apply, ← mul_smul, ← add_smul] using
      congrArg (· • c) (SymQuandleAlgebra.psi_act x y z)
  map_phi_psi_eta x y b := by
    simpa only [smulAddHom_apply, ← mul_smul, ← mul_assoc, ← neg_smul] using
      congrArg (· • b) (SymQuandleAlgebra.phi_symm_act_mul_psi_symm_mul_eta x y)
  map_quandle x a := by
    simpa only [smulAddHom_apply, ← add_smul, one_smul] using
      congrArg (· • a) (SymQuandleAlgebra.phi_add_psi_diag x)
@[simp, grind =] theorem ofAlgebraModule_phi_apply (x y : X) (a : A) :
    (ofAlgebraModule X A).phi x y a = SymQuandleAlgebra.phi x y • a := rfl
@[simp, grind =] theorem ofAlgebraModule_psi_apply (x y : X) (b : A) :
    (ofAlgebraModule X A).psi x y b = SymQuandleAlgebra.psi x y • b := rfl
@[simp, grind =] theorem ofAlgebraModule_eta_apply (x : X) (a : A) :
    (ofAlgebraModule X A).eta x a = SymQuandleAlgebra.eta x • a := rfl
end OfAlgebra
end ConstSymQuandleModule

namespace SymQuandleModule
variable (X : Type u) [SymmetricQuandle X] (A : Type v) [AddCommGroup A]
  [Module (SymQuandleAlgebra X) A]
/-- Constant-fiber homogeneous `SymQuandleModule X` induced by a left `SymQuandleAlgebra X`-module
`A`. -/
@[expose] def ofAlgebraModule : SymQuandleModule.{u, v} X :=
  (ConstSymQuandleModule.ofAlgebraModule X A).toSymQuandleModule
@[simp, grind =] theorem ofAlgebraModule_phi_apply (x y : X) (a : A) :
    (ofAlgebraModule X A).phi x y a = SymQuandleAlgebra.phi x y • a := rfl
@[simp, grind =] theorem ofAlgebraModule_psi_apply (x y : X) (b : A) :
    (ofAlgebraModule X A).psi x y b = SymQuandleAlgebra.psi x y • b := rfl
@[simp, grind =] theorem ofAlgebraModule_eta_apply (x : X) (a : A) :
    (ofAlgebraModule X A).eta x a = SymQuandleAlgebra.eta x • a := rfl
@[simp] theorem ofAlgebraModule_transport_apply {x y : X} (h : x = y) (a : A) :
    (ofAlgebraModule X A).toSymRackModule.transport h a = a := by subst h; rfl
/-- `SymQuandleModule.ofAlgebraModule X A` is homogeneous. -/
theorem isHomogeneous_ofAlgebraModule : (ofAlgebraModule X A).toSymRackModule.IsHomogeneous :=
  (ConstSymQuandleModule.ofAlgebraModule X A).isHomogeneous_toSymQuandleModule
end SymQuandleModule

/-! ### Categories of Constant-Fiber Modules and Equivalences with `ModuleCat` -/

/-- A morphism of constant-fiber homogeneous symmetric rack modules: an additive homomorphism
`hom : M.Carrier →+ N.Carrier` intertwining `phi`, `psi`, and `eta`. -/
structure ConstSymRackModuleHom {X : Type u} [SymmetricRack X]
    (M N : ConstSymRackModule.{u, v} X) : Type v where
  /-- Underlying additive group homomorphism `M.Carrier →+ N.Carrier`. -/
  hom : M.Carrier →+ N.Carrier
  map_phi : ∀ (x y : X) (a : M.Carrier), N.phi x y (hom a) = hom (M.phi x y a)
  map_psi : ∀ (x y : X) (b : M.Carrier), N.psi x y (hom b) = hom (M.psi x y b)
  map_eta : ∀ (x : X) (a : M.Carrier), N.eta x (hom a) = hom (M.eta x a)

namespace ConstSymRackModuleHom
variable {X : Type u} [SymmetricRack X] {M N P : ConstSymRackModule.{u, v} X}
@[ext] theorem ext {f g : ConstSymRackModuleHom M N} (h : f.hom = g.hom) : f = g := by
  obtain ⟨_, _, _, _⟩ := f; obtain ⟨_, _, _, _⟩ := g; congr
/-- Identity morphism of a constant-fiber symmetric rack module. -/
@[expose] def id (M : ConstSymRackModule.{u, v} X) : ConstSymRackModuleHom M M :=
  ⟨AddMonoidHom.id M.Carrier, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of morphisms of constant-fiber symmetric rack modules. -/
@[expose] def comp (g : ConstSymRackModuleHom N P) (f : ConstSymRackModuleHom M N) :
    ConstSymRackModuleHom M P :=
  ⟨g.hom.comp f.hom, fun x y a ↦ by simp [g.map_phi, f.map_phi],
    fun x y b ↦ by simp [g.map_psi, f.map_psi], fun x a ↦ by simp [g.map_eta, f.map_eta]⟩
@[simp, grind =] theorem id_hom (M : ConstSymRackModule.{u, v} X) :
    (id M).hom = AddMonoidHom.id M.Carrier := rfl
@[simp, grind =] theorem comp_hom (g : ConstSymRackModuleHom N P) (f : ConstSymRackModuleHom M N) :
    (g.comp f).hom = g.hom.comp f.hom := rfl
/-- Constant-family morphism in `SymRackModuleHom` induced by a `ConstSymRackModuleHom`. -/
@[expose] def toSymRackModuleHom (f : ConstSymRackModuleHom M N) :
    SymRackModuleHom M.toSymRackModule N.toSymRackModule :=
  ⟨fun _ ↦ f.hom, f.map_phi, f.map_psi, f.map_eta⟩
@[simp, grind =] theorem toSymRackModuleHom_app (f : ConstSymRackModuleHom M N) (x : X) :
    f.toSymRackModuleHom.app x = f.hom := rfl
instance instZero : Zero (ConstSymRackModuleHom M N) :=
  ⟨⟨0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
instance instAdd : Add (ConstSymRackModuleHom M N) :=
  ⟨fun f g ↦ ⟨f.hom + g.hom, fun _ _ _ ↦ by simp [f.map_phi, g.map_phi],
    fun _ _ _ ↦ by simp [f.map_psi, g.map_psi], fun _ _ ↦ by simp [f.map_eta, g.map_eta]⟩⟩
instance instNeg : Neg (ConstSymRackModuleHom M N) :=
  ⟨fun f ↦ ⟨-f.hom, fun _ _ _ ↦ by simp [f.map_phi],
    fun _ _ _ ↦ by simp [f.map_psi], fun _ _ ↦ by simp [f.map_eta]⟩⟩
instance instSub : Sub (ConstSymRackModuleHom M N) :=
  ⟨fun f g ↦ ⟨f.hom - g.hom, fun _ _ _ ↦ by simp [f.map_phi, g.map_phi],
    fun _ _ _ ↦ by simp [f.map_psi, g.map_psi], fun _ _ ↦ by simp [f.map_eta, g.map_eta]⟩⟩
instance instSMulNat : SMul ℕ (ConstSymRackModuleHom M N) :=
  ⟨fun n f ↦ ⟨n • f.hom, fun _ _ _ ↦ by simp [f.map_phi],
    fun _ _ _ ↦ by simp [f.map_psi], fun _ _ ↦ by simp [f.map_eta]⟩⟩
instance instSMulInt : SMul ℤ (ConstSymRackModuleHom M N) :=
  ⟨fun n f ↦ ⟨n • f.hom, fun _ _ _ ↦ by simp [f.map_phi],
    fun _ _ _ ↦ by simp [f.map_psi], fun _ _ ↦ by simp [f.map_eta]⟩⟩
instance instAddCommGroup : AddCommGroup (ConstSymRackModuleHom M N) :=
  Function.Injective.addCommGroup (fun f : ConstSymRackModuleHom M N ↦ f.hom) (fun _ _ ↦ ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem add_hom (f g : ConstSymRackModuleHom M N) : (f + g).hom = f.hom + g.hom := rfl
end ConstSymRackModuleHom

/-- Category `ConstSymRackModuleCat X` of constant-fiber homogeneous symmetric rack modules. -/
structure ConstSymRackModuleCat (X : Type u) [SymmetricRack X] : Type (max u (v + 1)) where
  /-- Underlying `ConstSymRackModule X`. -/
  obj : ConstSymRackModule.{u, v} X

namespace ConstSymRackModule
variable {X : Type u} [SymmetricRack X]
/-- Canonical `ℤ`-algebra homomorphism `SymRackAlgebra X →ₐ[ℤ] AddMonoid.End M.Carrier`. -/
def endAlgHom (M : ConstSymRackModule.{u, v} X) :
    SymRackAlgebra X →ₐ[ℤ] AddMonoid.End M.Carrier :=
  SymRackAlgebra.liftOfPhiPsiEta M.phi M.psi M.eta
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_phi_phi _ _ _))
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_phi_psi _ _ _))
    (fun _ ↦ AddMonoidHom.ext (M.map_eta_eta _))
    (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ (M.map_eta_phi _ _ _).symm)
    (fun _ _ ↦ AddMonoidHom.ext (M.map_psi_symm _ _))
    (fun _ _ ↦ AddMonoidHom.ext (M.map_phi_inv _ _))
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_psi_act _ _ _))
    (fun _ _ ↦ AddMonoidHom.ext (M.map_phi_psi_eta _ _))
@[simp] theorem endAlgHom_phi (M : ConstSymRackModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymRackAlgebra.phi x y) = M.phi x y :=
  SymRackAlgebra.liftOfPhiPsiEta_phi _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_phiInv (M : ConstSymRackModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymRackAlgebra.phiInv x y) = M.phi (y ◃ x) (SymmetricRack.symm y) :=
  SymRackAlgebra.liftOfPhiPsiEta_phiInv _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_psi (M : ConstSymRackModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymRackAlgebra.psi x y) = M.psi x y :=
  SymRackAlgebra.liftOfPhiPsiEta_psi _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_eta (M : ConstSymRackModule.{u, v} X) (x : X) :
    M.endAlgHom (SymRackAlgebra.eta x) = M.eta x :=
  SymRackAlgebra.liftOfPhiPsiEta_eta _ _ _ _ _ _ _ _ _ _ _ x
/-- Left `SymRackAlgebra X`-module structure on `M.Carrier` induced by `M.endAlgHom`. -/
@[expose, instance_reducible]
def toAlgebraModule (M : ConstSymRackModule.{u, v} X) : Module (SymRackAlgebra X) M.Carrier :=
  Module.compHom M.Carrier M.endAlgHom.toRingHom
/-- Object of `ModuleCat (SymRackAlgebra X)` associated to `M : ConstSymRackModule X`. -/
@[expose] def toModuleCat (M : ConstSymRackModule.{u, v} X) : ModuleCat.{v} (SymRackAlgebra X) :=
  let _ : Module (SymRackAlgebra X) M.Carrier := M.toAlgebraModule
  ModuleCat.of (SymRackAlgebra X) M.Carrier
private theorem hom_map_of_gen {M N : ConstSymRackModule.{u, v} X}
    (f : ConstSymRackModuleHom M N) {r : SymRackAlgebra X} {u : AddMonoid.End M.Carrier}
    {w : AddMonoid.End N.Carrier} (hM : M.endAlgHom r = u) (hN : N.endAlgHom r = w)
    (hf : ∀ a, f.hom (u a) = w (f.hom a)) (a : M.Carrier) :
    f.hom (M.endAlgHom r a) = N.endAlgHom r (f.hom a) := by rw [hM, hN, hf]
/-- Every `ConstSymRackModuleHom M N` is `SymRackAlgebra X`-linear for `toAlgebraModule`. -/
theorem hom_map_endAlgHom {M N : ConstSymRackModule.{u, v} X} (f : ConstSymRackModuleHom M N)
    (r : SymRackAlgebra X) (a : M.Carrier) :
    f.hom (M.endAlgHom r a) = N.endAlgHom r (f.hom a) := by
  obtain ⟨z, rfl⟩ := SymRackAlgebra.mkAlgHom_surjective r
  induction z using FreeAlgebra.induction generalizing a with
  | grade0 k => simp only [AlgHom.commutes]; exact map_zsmul f.hom k a
  | grade1 g =>
    cases g with
    | phi x y =>
      exact hom_map_of_gen f (M.endAlgHom_phi x y) (N.endAlgHom_phi x y)
        (fun b ↦ (f.map_phi x y b).symm) a
    | phiInv x y =>
      exact hom_map_of_gen f (M.endAlgHom_phiInv x y) (N.endAlgHom_phiInv x y)
        (fun b ↦ (f.map_phi _ _ b).symm) a
    | psi x y =>
      exact hom_map_of_gen f (M.endAlgHom_psi x y) (N.endAlgHom_psi x y)
        (fun b ↦ (f.map_psi x y b).symm) a
    | eta x =>
      exact hom_map_of_gen f (M.endAlgHom_eta x) (N.endAlgHom_eta x)
        (fun b ↦ (f.map_eta x b).symm) a
  | mul _ _ hu hw => simp only [map_mul]; exact (hu _).trans (congrArg (N.endAlgHom _) (hw a))
  | add _ _ hu hw =>
    simp only [map_add]; exact (map_add f.hom _ _).trans (congrArg₂ (· + ·) (hu a) (hw a))
/-- `endAlgHom` of `ofAlgebraModule X A` agrees with scalar multiplication on `A`. -/
theorem endAlgHom_ofAlgebraModule_apply (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A]
    (r : SymRackAlgebra X) (a : A) : (ofAlgebraModule X A).endAlgHom r a = r • a := by
  have heq : (ofAlgebraModule X A).endAlgHom.toRingHom =
      Module.toAddMonoidEnd (SymRackAlgebra X) A := by
    apply SymRackAlgebra.ringHom_ext <;> intro x
    · intro y; exact endAlgHom_phi _ x y
    · intro y; exact (endAlgHom_phiInv _ x y).trans <| by
        rw [SymRackAlgebra.phiInv_eq_phi_symm]; rfl
    · intro y; exact endAlgHom_psi _ x y
    · exact endAlgHom_eta _ x
  exact DFunLike.congr_fun (congrArg (fun g : SymRackAlgebra X →+* AddMonoid.End A ↦ g r) heq) a
end ConstSymRackModule

namespace ConstSymRackModuleCat
variable {X : Type u} [SymmetricRack X]
instance instCategory : Category.{v} (ConstSymRackModuleCat.{u, v} X) where
  Hom M N := ConstSymRackModuleHom M.obj N.obj; id M := ConstSymRackModuleHom.id M.obj
  comp f g := ConstSymRackModuleHom.comp g f
  id_comp _ := ConstSymRackModuleHom.ext (by simp)
  comp_id _ := ConstSymRackModuleHom.ext (by simp)
  assoc _ _ _ := ConstSymRackModuleHom.ext (AddMonoidHom.comp_assoc _ _ _)
@[ext] theorem hom_ext {M N : ConstSymRackModuleCat.{u, v} X} {f g : M ⟶ N}
    (h : f.hom = g.hom) : f = g := ConstSymRackModuleHom.ext h
@[simp, grind =] theorem id_hom (M : ConstSymRackModuleCat.{u, v} X) :
    (𝟙 M : M ⟶ M).hom = AddMonoidHom.id M.obj.Carrier := rfl
@[simp, grind =] theorem comp_hom {M N P : ConstSymRackModuleCat.{u, v} X} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
instance instPreadditive : Preadditive (ConstSymRackModuleCat.{u, v} X) where
  homGroup _ _ := ConstSymRackModuleHom.instAddCommGroup
  add_comp _ _ _ _ _ h := hom_ext <| AddMonoidHom.ext fun _ ↦ map_add h.hom _ _
  comp_add _ _ _ _ _ _ := hom_ext <| AddMonoidHom.ext fun _ ↦ rfl
/-- Embedding functor `ConstSymRackModuleCat X ⥤ SymRackModuleCat X`. -/
@[expose] def toSymRackModuleCat :
    ConstSymRackModuleCat.{u, v} X ⥤ SymRackModuleCat.{u, v} X where
  obj M := ⟨M.obj.toSymRackModule⟩; map f := f.toSymRackModuleHom
  map_id _ := SymRackModuleCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := SymRackModuleCat.hom_ext fun _ ↦ rfl
@[simp] theorem toSymRackModuleCat_obj (M : ConstSymRackModuleCat.{u, v} X) :
    toSymRackModuleCat.obj M = ⟨M.obj.toSymRackModule⟩ := rfl
@[simp] theorem toSymRackModuleCat_map_app {M N : ConstSymRackModuleCat.{u, v} X}
    (f : M ⟶ N) (x : X) : (toSymRackModuleCat.map f).app x = f.hom := rfl
instance instFaithfulToSymRackModuleCat [Nonempty X] :
    (toSymRackModuleCat.{u, v} (X := X)).Faithful where
  map_injective {M N} {f g} h := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact hom_ext <|
      congrArg (fun k : toSymRackModuleCat.obj M ⟶ toSymRackModuleCat.obj N ↦ k.app x₀) h
end ConstSymRackModuleCat

/-- Equivalence `ConstSymRackModuleCat X ≌ ModuleCat (SymRackAlgebra X)`. -/
@[expose] def constSymRackModuleEquivalence (X : Type u) [SymmetricRack X] :
    ConstSymRackModuleCat.{u, v} X ≌ ModuleCat.{v} (SymRackAlgebra X) where
  functor :=
    { obj := fun M ↦ M.obj.toModuleCat
      map := fun {M N} f ↦
        let _ : Module (SymRackAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        let _ : Module (SymRackAlgebra X) N.obj.Carrier := N.obj.toAlgebraModule
        (ModuleCat.ofHom (R := SymRackAlgebra X)
          { toFun := f.hom, map_add' := f.hom.map_add,
            map_smul' := fun r a ↦ M.obj.hom_map_endAlgHom f r a } :
          M.obj.toModuleCat ⟶ N.obj.toModuleCat)
      map_id := fun M ↦ ModuleCat.hom_ext <|
        let _ : Module (SymRackAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        LinearMap.ext fun _ ↦ rfl
      map_comp := fun {M _ P} _ _ ↦ ModuleCat.hom_ext <|
        let _ : Module (SymRackAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        let _ : Module (SymRackAlgebra X) P.obj.Carrier := P.obj.toAlgebraModule
        LinearMap.ext fun _ ↦ rfl }
  inverse :=
    { obj := fun A ↦ ⟨ConstSymRackModule.ofAlgebraModule X A⟩
      map := fun f ↦
        ({ hom := f.hom.toAddMonoidHom, map_phi := fun _ _ a ↦ (f.hom.map_smul _ a).symm,
           map_psi := fun _ _ b ↦ (f.hom.map_smul _ b).symm,
           map_eta := fun _ a ↦ (f.hom.map_smul _ a).symm } : ConstSymRackModuleHom _ _)
      map_id := fun _ ↦ ConstSymRackModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ ConstSymRackModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) }
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := ⟨AddMonoidHom.id M.obj.Carrier,
        fun x y a ↦ DFunLike.congr_fun (M.obj.endAlgHom_phi x y) a,
        fun x y b ↦ DFunLike.congr_fun (M.obj.endAlgHom_psi x y) b,
        fun x a ↦ DFunLike.congr_fun (M.obj.endAlgHom_eta x) a⟩
      inv := ⟨AddMonoidHom.id M.obj.Carrier,
        fun x y a ↦ (DFunLike.congr_fun (M.obj.endAlgHom_phi x y) a).symm,
        fun x y b ↦ (DFunLike.congr_fun (M.obj.endAlgHom_psi x y) b).symm,
        fun x a ↦ (DFunLike.congr_fun (M.obj.endAlgHom_eta x) a).symm⟩
      hom_inv_id := ConstSymRackModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      inv_hom_id := ConstSymRackModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) })
    (fun _ ↦ ConstSymRackModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents (fun A ↦
    { hom := @ModuleCat.ofHom (SymRackAlgebra X) _
        (ConstSymRackModule.ofAlgebraModule X A).toModuleCat A
        _ (ConstSymRackModule.ofAlgebraModule X A).toAlgebraModule _ _
        { toFun := fun a ↦ a, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun r a ↦ ConstSymRackModule.endAlgHom_ofAlgebraModule_apply A r a }
      inv := @ModuleCat.ofHom (SymRackAlgebra X) _
        A (ConstSymRackModule.ofAlgebraModule X A).toModuleCat
        _ _ _ (ConstSymRackModule.ofAlgebraModule X A).toAlgebraModule
        { toFun := fun a ↦ a, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun r a ↦ (ConstSymRackModule.endAlgHom_ofAlgebraModule_apply A r a).symm }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) })
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

namespace ConstSymRackModuleCat
section Abelian
variable {X : Type u} [SymmetricRack X]
instance instAdditiveEquivFunctor :
    (constSymRackModuleEquivalence.{u, v} X).functor.Additive where
  map_add {M N f g} := ModuleCat.hom_ext <| by
    let _ : Module (SymRackAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
    let _ : Module (SymRackAlgebra X) N.obj.Carrier := N.obj.toAlgebraModule
    refine LinearMap.ext fun a ↦ ?_
    exact (DFunLike.congr_fun (@ModuleCat.hom_add (SymRackAlgebra X) _
      M.obj.toModuleCat N.obj.toModuleCat
      ((constSymRackModuleEquivalence.{u, v} X).functor.map f)
      ((constSymRackModuleEquivalence.{u, v} X).functor.map g)) a).symm
noncomputable instance instHasFiniteProducts :
    HasFiniteProducts (ConstSymRackModuleCat.{u, v} X) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (constSymRackModuleEquivalence.{u, v} X).functor⟩
/-- `ConstSymRackModuleCat X` is an abelian category. -/
noncomputable instance instAbelian : Abelian (ConstSymRackModuleCat.{u, v} X) :=
  abelianOfEquivalence (constSymRackModuleEquivalence.{u, v} X).functor
instance instEnoughProjectives [Small.{v} (SymRackAlgebra X)] :
    EnoughProjectives (ConstSymRackModuleCat.{u, v} X) :=
  (constSymRackModuleEquivalence.{u, v} X).enoughProjectives_iff.mpr inferInstance
instance instEnoughInjectives [Small.{v} (SymRackAlgebra X)] :
    EnoughInjectives (ConstSymRackModuleCat.{u, v} X) :=
  (constSymRackModuleEquivalence.{u, v} X).enoughInjectives_iff.mpr inferInstance
end Abelian
/-- `ConstSymRackModuleCat X` at matching universe `v = u` has enough projectives. -/
theorem enoughProjectives_self (X : Type u) [SymmetricRack X] :
    EnoughProjectives (ConstSymRackModuleCat.{u, u} X) := inferInstance
/-- `ConstSymRackModuleCat X` at matching universe `v = u` has enough injectives. -/
theorem enoughInjectives_self (X : Type u) [SymmetricRack X] :
    EnoughInjectives (ConstSymRackModuleCat.{u, u} X) := inferInstance
end ConstSymRackModuleCat

/-- Category `ConstSymQuandleModuleCat X` of constant-fiber homogeneous symmetric quandle
modules. -/
structure ConstSymQuandleModuleCat (X : Type u) [SymmetricQuandle X] : Type (max u (v + 1)) where
  /-- Underlying `ConstSymQuandleModule X`. -/
  obj : ConstSymQuandleModule.{u, v} X

namespace ConstSymQuandleModule
variable {X : Type u} [SymmetricQuandle X]
/-- Canonical `ℤ`-algebra homomorphism `SymQuandleAlgebra X →ₐ[ℤ] AddMonoid.End M.Carrier`. -/
def endAlgHom (M : ConstSymQuandleModule.{u, v} X) :
    SymQuandleAlgebra X →ₐ[ℤ] AddMonoid.End M.Carrier :=
  SymQuandleAlgebra.liftOfPhiPsiEta M.phi M.psi M.eta
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_phi_phi _ _ _))
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_phi_psi _ _ _))
    (fun _ ↦ AddMonoidHom.ext (M.map_eta_eta _))
    (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ (M.map_eta_phi _ _ _).symm)
    (fun _ _ ↦ AddMonoidHom.ext (M.map_psi_symm _ _))
    (fun _ _ ↦ AddMonoidHom.ext (M.map_phi_inv _ _))
    (fun _ _ _ ↦ AddMonoidHom.ext (M.map_psi_act _ _ _))
    (fun _ _ ↦ AddMonoidHom.ext (M.map_phi_psi_eta _ _))
    (fun _ ↦ AddMonoidHom.ext (M.map_quandle _))
@[simp] theorem endAlgHom_phi (M : ConstSymQuandleModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymQuandleAlgebra.phi x y) = M.phi x y :=
  SymQuandleAlgebra.liftOfPhiPsiEta_phi _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_phiInv (M : ConstSymQuandleModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymQuandleAlgebra.phiInv x y) = M.phi (y ◃ x) (SymmetricRack.symm y) :=
  SymQuandleAlgebra.liftOfPhiPsiEta_phiInv _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_psi (M : ConstSymQuandleModule.{u, v} X) (x y : X) :
    M.endAlgHom (SymQuandleAlgebra.psi x y) = M.psi x y :=
  SymQuandleAlgebra.liftOfPhiPsiEta_psi _ _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] theorem endAlgHom_eta (M : ConstSymQuandleModule.{u, v} X) (x : X) :
    M.endAlgHom (SymQuandleAlgebra.eta x) = M.eta x :=
  SymQuandleAlgebra.liftOfPhiPsiEta_eta _ _ _ _ _ _ _ _ _ _ _ _ x
/-- Restricting `M.endAlgHom` along `SymRackAlgebra.toSymQuandleAlgebra` recovers the rack
endomorphism homomorphism. -/
theorem endAlgHom_comp_toSymQuandleAlgebra (M : ConstSymQuandleModule.{u, v} X) :
    M.endAlgHom.comp SymRackAlgebra.toSymQuandleAlgebra = M.toConstSymRackModule.endAlgHom := by
  ext x y <;> simp
/-- Left `SymQuandleAlgebra X`-module structure on `M.Carrier` induced by `M.endAlgHom`. -/
@[expose, instance_reducible]
def toAlgebraModule (M : ConstSymQuandleModule.{u, v} X) : Module (SymQuandleAlgebra X) M.Carrier :=
  Module.compHom M.Carrier M.endAlgHom.toRingHom
/-- Object of `ModuleCat (SymQuandleAlgebra X)` associated to `M : ConstSymQuandleModule X`. -/
@[expose] def toModuleCat (M : ConstSymQuandleModule.{u, v} X) :
    ModuleCat.{v} (SymQuandleAlgebra X) :=
  let _ : Module (SymQuandleAlgebra X) M.Carrier := M.toAlgebraModule
  ModuleCat.of (SymQuandleAlgebra X) M.Carrier
/-- Every `ConstSymRackModuleHom` between constant-fiber quandle modules is
`SymQuandleAlgebra X`-linear for `toAlgebraModule`. -/
theorem hom_map_endAlgHom {M N : ConstSymQuandleModule.{u, v} X}
    (f : ConstSymRackModuleHom M.toConstSymRackModule N.toConstSymRackModule)
    (r : SymQuandleAlgebra X) (a : M.Carrier) :
    f.hom (M.endAlgHom r a) = N.endAlgHom r (f.hom a) := by
  obtain ⟨r₀, rfl⟩ := SymRackAlgebra.toSymQuandleAlgebra_surjective r
  change f.hom ((M.endAlgHom.comp SymRackAlgebra.toSymQuandleAlgebra) r₀ a) =
    (N.endAlgHom.comp SymRackAlgebra.toSymQuandleAlgebra) r₀ (f.hom a)
  rw [M.endAlgHom_comp_toSymQuandleAlgebra, N.endAlgHom_comp_toSymQuandleAlgebra]
  exact M.toConstSymRackModule.hom_map_endAlgHom f r₀ a
/-- `endAlgHom` of `ofAlgebraModule X A` agrees with scalar multiplication on `A`. -/
theorem endAlgHom_ofAlgebraModule_apply (A : Type v) [AddCommGroup A]
    [Module (SymQuandleAlgebra X) A] (r : SymQuandleAlgebra X) (a : A) :
    (ofAlgebraModule X A).endAlgHom r a = r • a := by
  have heq : (ofAlgebraModule X A).endAlgHom.toRingHom =
      Module.toAddMonoidEnd (SymQuandleAlgebra X) A := by
    apply SymQuandleAlgebra.ringHom_ext <;> intro x
    · intro y; exact endAlgHom_phi _ x y
    · intro y; exact (endAlgHom_phiInv _ x y).trans <| by
        rw [SymQuandleAlgebra.phiInv_eq_phi_symm]; rfl
    · intro y; exact endAlgHom_psi _ x y
    · exact endAlgHom_eta _ x
  exact DFunLike.congr_fun (congrArg (fun g : SymQuandleAlgebra X →+* AddMonoid.End A ↦ g r) heq) a
end ConstSymQuandleModule

namespace ConstSymQuandleModuleCat
variable {X : Type u} [SymmetricQuandle X]
instance instCategory : Category.{v} (ConstSymQuandleModuleCat.{u, v} X) where
  Hom M N := ConstSymRackModuleHom M.obj.toConstSymRackModule N.obj.toConstSymRackModule
  id M := ConstSymRackModuleHom.id M.obj.toConstSymRackModule
  comp f g := ConstSymRackModuleHom.comp g f
  id_comp _ := ConstSymRackModuleHom.ext (by simp)
  comp_id _ := ConstSymRackModuleHom.ext (by simp)
  assoc _ _ _ := ConstSymRackModuleHom.ext (AddMonoidHom.comp_assoc _ _ _)
@[ext] theorem hom_ext {M N : ConstSymQuandleModuleCat.{u, v} X} {f g : M ⟶ N}
    (h : f.hom = g.hom) : f = g := ConstSymRackModuleHom.ext h
@[simp, grind =] theorem id_hom (M : ConstSymQuandleModuleCat.{u, v} X) :
    (𝟙 M : M ⟶ M).hom = AddMonoidHom.id M.obj.Carrier := rfl
@[simp, grind =] theorem comp_hom {M N P : ConstSymQuandleModuleCat.{u, v} X}
    (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom.comp f.hom := rfl
instance instPreadditive : Preadditive (ConstSymQuandleModuleCat.{u, v} X) where
  homGroup _ _ := ConstSymRackModuleHom.instAddCommGroup
  add_comp _ _ _ _ _ h := hom_ext <| AddMonoidHom.ext fun _ ↦ map_add h.hom _ _
  comp_add _ _ _ _ _ _ := hom_ext <| AddMonoidHom.ext fun _ ↦ rfl
/-- Full faithful forgetful functor `ConstSymQuandleModuleCat X ⥤ ConstSymRackModuleCat X`. -/
@[expose] def forgetToRack :
    ConstSymQuandleModuleCat.{u, v} X ⥤ ConstSymRackModuleCat.{u, v} X where
  obj M := ⟨M.obj.toConstSymRackModule⟩; map f := f; map_id _ := rfl; map_comp _ _ := rfl
/-- Embedding functor `ConstSymQuandleModuleCat X ⥤ SymQuandleModuleCat X`. -/
@[expose] def toSymQuandleModuleCat :
    ConstSymQuandleModuleCat.{u, v} X ⥤ SymQuandleModuleCat.{u, v} X where
  obj M := ⟨M.obj.toSymQuandleModule⟩
  map f := ⟨fun _ ↦ f.hom, f.map_phi, f.map_psi, f.map_eta⟩
  map_id _ := SymQuandleModuleCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := SymQuandleModuleCat.hom_ext fun _ ↦ rfl
@[simp] theorem toSymQuandleModuleCat_obj (M : ConstSymQuandleModuleCat.{u, v} X) :
    toSymQuandleModuleCat.obj M = ⟨M.obj.toSymQuandleModule⟩ := rfl
@[simp] theorem toSymQuandleModuleCat_map_app {M N : ConstSymQuandleModuleCat.{u, v} X}
    (f : M ⟶ N) (x : X) : (toSymQuandleModuleCat.map f).app x = f.hom := rfl
instance instFaithfulToSymQuandleModuleCat [Nonempty X] :
    (toSymQuandleModuleCat.{u, v} (X := X)).Faithful where
  map_injective {M N} {f g} h := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact hom_ext <|
      congrArg (fun k : toSymQuandleModuleCat.obj M ⟶ toSymQuandleModuleCat.obj N ↦ k.app x₀) h
end ConstSymQuandleModuleCat

/-- Equivalence `ConstSymQuandleModuleCat X ≌ ModuleCat (SymQuandleAlgebra X)`. -/
@[expose] def constSymQuandleModuleEquivalence (X : Type u) [SymmetricQuandle X] :
    ConstSymQuandleModuleCat.{u, v} X ≌ ModuleCat.{v} (SymQuandleAlgebra X) where
  functor :=
    { obj := fun M ↦ M.obj.toModuleCat
      map := fun {M N} f ↦
        let _ : Module (SymQuandleAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        let _ : Module (SymQuandleAlgebra X) N.obj.Carrier := N.obj.toAlgebraModule
        (ModuleCat.ofHom (R := SymQuandleAlgebra X)
          { toFun := f.hom, map_add' := f.hom.map_add,
            map_smul' := fun r a ↦ M.obj.hom_map_endAlgHom f r a } :
          M.obj.toModuleCat ⟶ N.obj.toModuleCat)
      map_id := fun M ↦ ModuleCat.hom_ext <|
        let _ : Module (SymQuandleAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        LinearMap.ext fun _ ↦ rfl
      map_comp := fun {M _ P} _ _ ↦ ModuleCat.hom_ext <|
        let _ : Module (SymQuandleAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
        let _ : Module (SymQuandleAlgebra X) P.obj.Carrier := P.obj.toAlgebraModule
        LinearMap.ext fun _ ↦ rfl }
  inverse :=
    { obj := fun A ↦ ⟨ConstSymQuandleModule.ofAlgebraModule X A⟩
      map := fun f ↦
        ({ hom := f.hom.toAddMonoidHom, map_phi := fun _ _ a ↦ (f.hom.map_smul _ a).symm,
           map_psi := fun _ _ b ↦ (f.hom.map_smul _ b).symm,
           map_eta := fun _ a ↦ (f.hom.map_smul _ a).symm } : ConstSymRackModuleHom _ _)
      map_id := fun _ ↦ ConstSymQuandleModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ ConstSymQuandleModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) }
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := ⟨AddMonoidHom.id M.obj.Carrier,
        fun x y a ↦ DFunLike.congr_fun (M.obj.endAlgHom_phi x y) a,
        fun x y b ↦ DFunLike.congr_fun (M.obj.endAlgHom_psi x y) b,
        fun x a ↦ DFunLike.congr_fun (M.obj.endAlgHom_eta x) a⟩
      inv := ⟨AddMonoidHom.id M.obj.Carrier,
        fun x y a ↦ (DFunLike.congr_fun (M.obj.endAlgHom_phi x y) a).symm,
        fun x y b ↦ (DFunLike.congr_fun (M.obj.endAlgHom_psi x y) b).symm,
        fun x a ↦ (DFunLike.congr_fun (M.obj.endAlgHom_eta x) a).symm⟩
      hom_inv_id := ConstSymQuandleModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
      inv_hom_id := ConstSymQuandleModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl) })
    (fun _ ↦ ConstSymQuandleModuleCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents (fun A ↦
    { hom := @ModuleCat.ofHom (SymQuandleAlgebra X) _
        (ConstSymQuandleModule.ofAlgebraModule X A).toModuleCat A
        _ (ConstSymQuandleModule.ofAlgebraModule X A).toAlgebraModule _ _
        { toFun := fun a ↦ a, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun r a ↦ ConstSymQuandleModule.endAlgHom_ofAlgebraModule_apply A r a }
      inv := @ModuleCat.ofHom (SymQuandleAlgebra X) _
        A (ConstSymQuandleModule.ofAlgebraModule X A).toModuleCat
        _ _ _ (ConstSymQuandleModule.ofAlgebraModule X A).toAlgebraModule
        { toFun := fun a ↦ a, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun r a ↦
            (ConstSymQuandleModule.endAlgHom_ofAlgebraModule_apply A r a).symm }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) })
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

namespace ConstSymQuandleModuleCat
section Abelian
variable {X : Type u} [SymmetricQuandle X]
instance instAdditiveEquivFunctor :
    (constSymQuandleModuleEquivalence.{u, v} X).functor.Additive where
  map_add {M N f g} := ModuleCat.hom_ext <| by
    let _ : Module (SymQuandleAlgebra X) M.obj.Carrier := M.obj.toAlgebraModule
    let _ : Module (SymQuandleAlgebra X) N.obj.Carrier := N.obj.toAlgebraModule
    refine LinearMap.ext fun a ↦ ?_
    exact (DFunLike.congr_fun (@ModuleCat.hom_add (SymQuandleAlgebra X) _
      M.obj.toModuleCat N.obj.toModuleCat
      ((constSymQuandleModuleEquivalence.{u, v} X).functor.map f)
      ((constSymQuandleModuleEquivalence.{u, v} X).functor.map g)) a).symm
noncomputable instance instHasFiniteProducts :
    HasFiniteProducts (ConstSymQuandleModuleCat.{u, v} X) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (constSymQuandleModuleEquivalence.{u, v} X).functor⟩
/-- `ConstSymQuandleModuleCat X` is an abelian category. -/
noncomputable instance instAbelian : Abelian (ConstSymQuandleModuleCat.{u, v} X) :=
  abelianOfEquivalence (constSymQuandleModuleEquivalence.{u, v} X).functor
instance instEnoughProjectives [Small.{v} (SymQuandleAlgebra X)] :
    EnoughProjectives (ConstSymQuandleModuleCat.{u, v} X) :=
  (constSymQuandleModuleEquivalence.{u, v} X).enoughProjectives_iff.mpr inferInstance
instance instEnoughInjectives [Small.{v} (SymQuandleAlgebra X)] :
    EnoughInjectives (ConstSymQuandleModuleCat.{u, v} X) :=
  (constSymQuandleModuleEquivalence.{u, v} X).enoughInjectives_iff.mpr inferInstance
end Abelian
/-- `ConstSymQuandleModuleCat X` at matching universe `v = u` has enough projectives. -/
theorem enoughProjectives_self (X : Type u) [SymmetricQuandle X] :
    EnoughProjectives (ConstSymQuandleModuleCat.{u, u} X) := inferInstance
/-- `ConstSymQuandleModuleCat X` at matching universe `v = u` has enough injectives. -/
theorem enoughInjectives_self (X : Type u) [SymmetricQuandle X] :
    EnoughInjectives (ConstSymQuandleModuleCat.{u, u} X) := inferInstance
end ConstSymQuandleModuleCat

/-! ### Erratum Counterexample: Non-Splitting Idempotent in the Literal Full Subcategory -/

section HomogeneousCounterexample

/-- Object property picking out `SymRackModuleCat X` objects satisfying `IsHomogeneous`. -/
@[expose] def SymRackModuleCat.homogeneousProperty (X : Type u) [SymmetricRack X] :
    ObjectProperty (SymRackModuleCat.{u, v} X) := fun M ↦ M.obj.IsHomogeneous

/-- Object property picking out `SymQuandleModuleCat X` objects satisfying `IsHomogeneous`. -/
@[expose] def SymQuandleModuleCat.homogeneousProperty (X : Type u) [SymmetricQuandle X] :
    ObjectProperty (SymQuandleModuleCat.{u, v} X) := fun M ↦ M.obj.toSymRackModule.IsHomogeneous

/-- Every idempotent `e : M ⟶ M` in an abelian category splits via `equalizer (𝟙 M) e`. -/
theorem exists_split_idempotent_of_abelian {C : Type*} [Category C] [Abelian C]
    {M : C} (e : M ⟶ M) (he : e ≫ e = e) :
    ∃ (K : C) (i : K ⟶ M) (r : M ⟶ K), i ≫ r = 𝟙 K ∧ r ≫ i = e := by
  refine ⟨equalizer (𝟙 M) e, equalizer.ι (𝟙 M) e,
    equalizer.lift e (by rw [Category.comp_id, he]), ?_, equalizer.lift_ι _ _⟩
  rw [← cancel_mono (equalizer.ι (𝟙 M) e), Category.assoc, equalizer.lift_ι, Category.id_comp,
    ← equalizer.condition, Category.comp_id]

/-- Every idempotent in a category equivalent to an abelian category splits. -/
theorem exists_split_idempotent_of_equiv_abelian {C D : Type*} [Category C] [Category D]
    [Abelian D] (E : C ≌ D) {M : C} (e : M ⟶ M) (he : e ≫ e = e) :
    ∃ (K : C) (i : K ⟶ M) (r : M ⟶ K), i ≫ r = 𝟙 K ∧ r ≫ i = e := by
  obtain ⟨K', i', r', hir, hri⟩ :=
    exists_split_idempotent_of_abelian (E.functor.map e) (by rw [← E.functor.map_comp, he])
  let K := E.inverse.obj K'
  let i : K ⟶ M := E.inverse.map i' ≫ E.unitInv.app M
  let r : M ⟶ K := E.unit.app M ≫ E.inverse.map r'
  refine ⟨K, i, r, ?_, ?_⟩
  · calc i ≫ r = E.inverse.map i' ≫ (E.unitInv.app M ≫ E.unit.app M) ≫ E.inverse.map r' := by
          simp only [i, r, Category.assoc]
      _ = E.inverse.map i' ≫ 𝟙 _ ≫ E.inverse.map r' := by
          congr 2; exact E.unitIso.inv_hom_id_app M
      _ = E.inverse.map (i' ≫ r') := by rw [Category.id_comp, E.inverse.map_comp]
      _ = 𝟙 K := by rw [hir, E.inverse.map_id]
  · calc r ≫ i = E.unit.app M ≫ (E.inverse.map r' ≫ E.inverse.map i') ≫ E.unitInv.app M := by
          simp only [r, i, Category.assoc]
      _ = (E.unit.app M ≫ E.inverse.map (E.functor.map e)) ≫ E.unitInv.app M := by
          rw [← E.inverse.map_comp, hri, Category.assoc]
      _ = (e ≫ E.unit.app M) ≫ E.unitInv.app M := by congr 1; exact E.unit_naturality e
      _ = e ≫ (E.unit.app M ≫ E.unitInv.app M) := Category.assoc _ _ _
      _ = e ≫ 𝟙 M := by congr 1; exact E.unitIso.hom_inv_id_app M
      _ = e := Category.comp_id e

private theorem conj_perm_act_eq_one_iff (y x : Quandle.Conj (Equiv.Perm (Fin 3))) :
    (y ◃ x : Equiv.Perm (Fin 3)) = 1 ↔ (x : Equiv.Perm (Fin 3)) = 1 := by
  change (y : Equiv.Perm (Fin 3)) * (x : Equiv.Perm (Fin 3)) * (y : Equiv.Perm (Fin 3))⁻¹ = 1 ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one, mul_inv_cancel]⟩
  calc (x : Equiv.Perm (Fin 3))
      = (y : Equiv.Perm (Fin 3))⁻¹ * ((y : Equiv.Perm (Fin 3)) * (x : Equiv.Perm (Fin 3)) *
          (y : Equiv.Perm (Fin 3))⁻¹) * (y : Equiv.Perm (Fin 3)) := by
        simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    _ = 1 := by rw [h, mul_one, inv_mul_cancel]

/-- Idempotent endomorphism on
`SymQuandleModule.trivial (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 2)` acting by `id` over `1`
and `0` elsewhere. -/
noncomputable def conjPermFin3Idempotent :
    SymRackModuleHom
      (SymQuandleModule.trivial (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 2)).toSymRackModule
      (SymQuandleModule.trivial (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 2)).toSymRackModule where
  app x := by classical exact if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0
  map_phi x y a := by
    classical
    change (if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) a =
      (if (y ◃ x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) a
    by_cases hx : (x : Equiv.Perm (Fin 3)) = 1
    · rw [ite_eq_left hx, ite_eq_left ((conj_perm_act_eq_one_iff y x).mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx ((conj_perm_act_eq_one_iff y x).mp h)]
  map_psi x y _ := by
    classical
    change (0 : ZMod 2) =
      (if (y ◃ x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) 0
    exact (map_zero _).symm
  map_eta x a := by
    classical
    change -((if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) a) =
      (if (x : Equiv.Perm (Fin 3))⁻¹ = 1 then AddMonoidHom.id (ZMod 2) else 0) (-a)
    have hs : (x : Equiv.Perm (Fin 3))⁻¹ = 1 ↔ (x : Equiv.Perm (Fin 3)) = 1 := inv_eq_one
    by_cases hx : (x : Equiv.Perm (Fin 3)) = 1
    · rw [ite_eq_left hx, ite_eq_left (hs.mpr hx)]; rfl
    · rw [ite_eq_right hx, ite_eq_right (mt hs.mp hx)]
      change -(0 : ZMod 2) = (0 : ZMod 2); exact neg_zero

/-- `conjPermFin3Idempotent` is idempotent. -/
theorem conjPermFin3Idempotent_comp_self :
    conjPermFin3Idempotent.comp conjPermFin3Idempotent = conjPermFin3Idempotent := by
  classical
  refine SymRackModuleHom.ext fun x ↦ AddMonoidHom.ext fun a ↦ ?_
  change (if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0)
      ((if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) a) =
    (if (x : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) a
  by_cases hx : (x : Equiv.Perm (Fin 3)) = 1 <;> [rw [ite_eq_left hx]; rw [ite_eq_right hx]] <;> rfl

/-- No `IsHomogeneous` module over `Quandle.Conj (Equiv.Perm (Fin 3))` splits
`conjPermFin3Idempotent`. -/
theorem not_exists_homogeneous_split_conjPermFin3Idempotent :
    ¬ ∃ (K : SymRackModule.{0, 0} (Quandle.Conj (Equiv.Perm (Fin 3)))),
      K.IsHomogeneous ∧
      ∃ (i : SymRackModuleHom K
          (SymQuandleModule.trivial (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 2)).toSymRackModule)
        (r : SymRackModuleHom
          (SymQuandleModule.trivial (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 2)).toSymRackModule
          K),
        r.comp i = SymRackModuleHom.id K ∧ i.comp r = conjPermFin3Idempotent := by
  classical
  rintro ⟨K, hK, i, r, hri, hir⟩
  let Q := Quandle.Conj (Equiv.Perm (Fin 3)); let s : Q := Equiv.swap (0 : Fin 3) 1
  have hs1 : (s : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  have hi1 : Function.Injective (r.app (1 : Q)) := fun a b hab ↦ by
    have hc (u : ZMod 2) : i.app (1 : Q) (r.app (1 : Q) u) = u := by
      have h := congrArg (fun f : SymRackModuleHom _ _ ↦ f.app (1 : Q) u) hir
      change i.app (1 : Q) (r.app (1 : Q) u) =
        (if ((1 : Q) : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) u at h
      have h1 : ((1 : Q) : Equiv.Perm (Fin 3)) = 1 := rfl
      simpa [h1] using h
    exact (hc a).symm.trans ((congrArg (i.app (1 : Q)) hab).trans (hc b))
  have hnontriv : Nontrivial (K.fiber (1 : Q)) :=
    ⟨⟨r.app (1 : Q) (1 : ZMod 2), r.app (1 : Q) (0 : ZMod 2), fun h ↦ by
      have h10 : (1 : ZMod 2) ≠ (0 : ZMod 2) := by decide
      exact h10 (hi1 h)⟩⟩
  have hsub : Subsingleton (K.fiber s) := ⟨fun a b ↦ by
    have hz (u : K.fiber s) : r.app s (0 : ZMod 2) = u := by
      have ha : r.app s (i.app s u) = u :=
        congrArg (fun f : SymRackModuleHom K K ↦ f.app s u) hri
      have hb : i.app s u = (0 : ZMod 2) := by
        have hia : i.app s (r.app s (i.app s u)) = (0 : ZMod 2) := by
          have hc := congrArg (fun f : SymRackModuleHom _ _ ↦ f.app s (i.app s u)) hir
          change i.app s (r.app s (i.app s u)) =
            (if (s : Equiv.Perm (Fin 3)) = 1 then AddMonoidHom.id (ZMod 2) else 0) (i.app s u)
            at hc
          rwa [ite_eq_right hs1] at hc
        rwa [ha] at hia
      change r.app s (0 : ZMod 2) = u; rw [← hb, ha]
    exact (hz a).symm.trans (hz b)⟩
  obtain ⟨e⟩ := hK (1 : Q) s; obtain ⟨u, v, huv⟩ := hnontriv
  exact huv (e.injective (hsub.elim (e u) (e v)))

/-- The full subcategory of `SymQuandleModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` is not idempotent-complete. -/
theorem not_idempotentComplete_homogeneousQuandleFullSubcat :
    ∃ (M : (SymQuandleModuleCat.homogeneousProperty.{0, 0}
        (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory),
      ∃ e : M ⟶ M, e ≫ e = e ∧
        ¬ ∃ (K : (SymQuandleModuleCat.homogeneousProperty.{0, 0}
            (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory)
          (i : K ⟶ M) (r : M ⟶ K), i ≫ r = 𝟙 K ∧ r ≫ i = e :=
  let P := SymQuandleModuleCat.homogeneousProperty.{0, 0} (Quandle.Conj (Equiv.Perm (Fin 3)))
  let M : P.FullSubcategory := ⟨⟨SymQuandleModule.trivial _ (ZMod 2)⟩,
    SymRackModule.isHomogeneous_trivial _ (ZMod 2)⟩
  ⟨M, ObjectProperty.homMk conjPermFin3Idempotent,
    ObjectProperty.hom_ext P conjPermFin3Idempotent_comp_self, fun ⟨K, i, r, hir, hri⟩ ↦
      not_exists_homogeneous_split_conjPermFin3Idempotent
        ⟨K.obj.obj.toSymRackModule, K.property, i.hom, r.hom,
          congrArg InducedCategory.Hom.hom hir, congrArg InducedCategory.Hom.hom hri⟩⟩

/-- The full subcategory of `SymRackModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` is not idempotent-complete. -/
theorem not_idempotentComplete_homogeneousRackFullSubcat :
    ∃ (M : (SymRackModuleCat.homogeneousProperty.{0, 0}
        (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory),
      ∃ e : M ⟶ M, e ≫ e = e ∧
        ¬ ∃ (K : (SymRackModuleCat.homogeneousProperty.{0, 0}
            (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory)
          (i : K ⟶ M) (r : M ⟶ K), i ≫ r = 𝟙 K ∧ r ≫ i = e :=
  let P := SymRackModuleCat.homogeneousProperty.{0, 0} (Quandle.Conj (Equiv.Perm (Fin 3)))
  let M : P.FullSubcategory := ⟨⟨(SymQuandleModule.trivial _ (ZMod 2)).toSymRackModule⟩,
    SymRackModule.isHomogeneous_trivial _ (ZMod 2)⟩
  ⟨M, ObjectProperty.homMk conjPermFin3Idempotent,
    ObjectProperty.hom_ext P conjPermFin3Idempotent_comp_self, fun ⟨K, i, r, hir, hri⟩ ↦
      not_exists_homogeneous_split_conjPermFin3Idempotent
        ⟨K.obj.obj, K.property, i.hom, r.hom,
          congrArg InducedCategory.Hom.hom hir, congrArg InducedCategory.Hom.hom hri⟩⟩

/-- The full subcategory of `SymQuandleModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` admits no `Abelian` category structure. -/
theorem isEmpty_abelian_homogeneousQuandleFullSubcat :
    IsEmpty (Abelian ((SymQuandleModuleCat.homogeneousProperty.{0, 0}
      (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory)) :=
  ⟨fun _ ↦ let ⟨_, e, he, hns⟩ := not_idempotentComplete_homogeneousQuandleFullSubcat
    hns (exists_split_idempotent_of_abelian e he)⟩

/-- The full subcategory of `SymRackModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` admits no `Abelian` category structure. -/
theorem isEmpty_abelian_homogeneousRackFullSubcat :
    IsEmpty (Abelian ((SymRackModuleCat.homogeneousProperty.{0, 0}
      (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory)) :=
  ⟨fun _ ↦ let ⟨_, e, he, hns⟩ := not_idempotentComplete_homogeneousRackFullSubcat
    hns (exists_split_idempotent_of_abelian e he)⟩

/-- The full subcategory of `SymQuandleModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` is not equivalent to `ModuleCat R` for any ring `R`. -/
theorem isEmpty_equiv_moduleCat_homogeneousQuandleFullSubcat (R : Type*) [Ring R] :
    IsEmpty ((SymQuandleModuleCat.homogeneousProperty.{0, 0}
      (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory ≌ ModuleCat.{v} R) :=
  ⟨fun E ↦ let ⟨_, e, he, hns⟩ := not_idempotentComplete_homogeneousQuandleFullSubcat
    hns (exists_split_idempotent_of_equiv_abelian E e he)⟩

/-- The full subcategory of `SymRackModuleCat (Quandle.Conj (Equiv.Perm (Fin 3)))` on
`IsHomogeneous` is not equivalent to `ModuleCat R` for any ring `R`. -/
theorem isEmpty_equiv_moduleCat_homogeneousRackFullSubcat (R : Type*) [Ring R] :
    IsEmpty ((SymRackModuleCat.homogeneousProperty.{0, 0}
      (Quandle.Conj (Equiv.Perm (Fin 3)))).FullSubcategory ≌ ModuleCat.{v} R) :=
  ⟨fun E ↦ let ⟨_, e, he, hns⟩ := not_idempotentComplete_homogeneousRackFullSubcat
    hns (exists_split_idempotent_of_equiv_abelian E e he)⟩

end HomogeneousCounterexample

/-! ### Extension Cohomology vs. Generalized Second Cohomology -/

section ExtensionVsGeneralized

private def quotientSubtypeCongr {G : Type*} [AddCommGroup G]
    (H₁ H₂ : AddSubgroup G) (hH : H₁ = H₂) (K₁ : AddSubgroup H₁) (K₂ : AddSubgroup H₂)
    (hK : ∀ x : G, (hx₁ : x ∈ H₁) → (hx₂ : x ∈ H₂) → (⟨x, hx₁⟩ ∈ K₁ ↔ ⟨x, hx₂⟩ ∈ K₂)) :
    (H₁ ⧸ K₁) ≃+ (H₂ ⧸ K₂) := by
  let e : H₁ ≃+ H₂ :=
    { toFun := fun x ↦ ⟨x.1, hH ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, hH.symm ▸ y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  refine QuotientAddGroup.congr K₁ K₂ e ?_
  ext ⟨y, hy⟩; simp only [AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, hxK, hxy⟩; cases hxy; exact (hK x hx hy).mp hxK
  · intro hyK; exact ⟨⟨y, hH.symm ▸ hy⟩, (hK y (hH.symm ▸ hy) hy).mpr hyK, rfl⟩

private theorem isFactorSet_const_iff {X : Type u} [SymmetricRack X]
    (M : ConstSymRackModule.{u, v} X) (σ : X → X → M.Carrier) :
    IsFactorSet M.toSymRackModule σ ↔
      (∀ x₁ x₂ x₃ : X, -(M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃)) +
        M.phi (x₂ ◃ x₁) x₃ (σ x₁ x₂) + σ (x₂ ◃ x₁) x₃ - σ (x₃ ◃ x₁) (x₃ ◃ x₂) -
        M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃) = 0) ∧
      (∀ x₁ x₂ : X, M.eta (x₂ ◃ x₁) (σ x₁ x₂) - σ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X, M.phi x₁ x₂ (σ (x₂ ◃ x₁) (SymmetricRack.symm x₂)) + σ x₁ x₂ = 0) := by
  let σ' : FactorSet M.toSymRackModule := σ
  refine ⟨fun h ↦ ⟨fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ isFactorSet_iff.mpr ⟨fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩⟩
  · have h1 := (h.f1 x₁ x₂ x₃).trans (M.toSymRackModule_transport_apply _ _)
    have h1' : -(M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃)) + M.phi (x₂ ◃ x₁) x₃ (σ x₁ x₂) +
        σ (x₂ ◃ x₁) x₃ - σ (x₃ ◃ x₁) (x₃ ◃ x₂) - M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃) =
        (σ (x₂ ◃ x₁) x₃ + M.phi (x₂ ◃ x₁) x₃ (σ x₁ x₂)) -
          (M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃) + σ (x₃ ◃ x₁) (x₃ ◃ x₂) +
            M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃)) := by abel
    exact h1'.trans (sub_eq_zero.mpr h1)
  · exact sub_eq_zero.mpr ((h.f2 x₁ x₂).trans (M.toSymRackModule_transport_apply _ _)).symm
  · have h3 := h.f3 (x₂ ◃ x₁) x₂
    have hinv : SymmetricRack.symm x₂ ◃ (x₂ ◃ x₁) = x₁ := by
      rw [SymmetricRack.symm_act_eq_invAct, Rack.left_inv]
    rw [hinv] at h3; exact add_eq_zero_iff_eq_neg.mpr h3
  · have h1' : (σ' (x₂ ◃ x₁) x₃ + M.toSymRackModule.phi (x₂ ◃ x₁) x₃ (σ' x₁ x₂) : M.Carrier) =
        M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃) + σ (x₃ ◃ x₁) (x₃ ◃ x₂) +
          M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃) := by
      calc σ (x₂ ◃ x₁) x₃ + M.phi (x₂ ◃ x₁) x₃ (σ x₁ x₂)
          = (-(M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃)) + M.phi (x₂ ◃ x₁) x₃ (σ x₁ x₂) +
              σ (x₂ ◃ x₁) x₃ - σ (x₃ ◃ x₁) (x₃ ◃ x₂) -
              M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃)) +
            (M.phi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₁ x₃) + σ (x₃ ◃ x₁) (x₃ ◃ x₂) +
              M.psi (x₃ ◃ x₁) (x₃ ◃ x₂) (σ x₂ x₃)) := by abel
        _ = _ := by rw [h1 x₁ x₂ x₃, zero_add]
    exact h1'.trans (M.toSymRackModule_transport_apply _ _).symm
  · have h2' : (σ' (SymmetricRack.symm x₁) x₂ : M.Carrier) = M.eta (x₂ ◃ x₁) (σ x₁ x₂) :=
      (sub_eq_zero.mp (h2 x₁ x₂)).symm
    exact h2'.trans (M.toSymRackModule_transport_apply _ _).symm
  · have h3' := h3 (SymmetricRack.symm x₂ ◃ x₁) x₂
    rw [SymRack.act_symm_act x₁ x₂] at h3'; exact eq_neg_of_add_eq_zero_left h3'

private theorem symRackModule_eq_of_const_ops {X : Type u} [SymmetricRack X]
    (M₁ M₂ : SymRackModule.{u, v} X) {A : Type v} [instA : AddCommGroup A]
    (hf1 : M₁.fiber = fun _ ↦ A) (hf2 : M₂.fiber = fun _ ↦ A)
    (hi1 : HEq M₁.instAddCommGroup (fun _ : X ↦ instA))
    (hi2 : HEq M₂.instAddCommGroup (fun _ : X ↦ instA))
    (hp : HEq M₁.phi M₂.phi) (hq : HEq M₁.psi M₂.psi) (he : HEq M₁.eta M₂.eta) :
    M₁ = M₂ := by
  cases M₁; cases M₂; dsimp only at hf1 hf2; subst hf1; subst hf2
  cases hi1; cases hi2; cases hp; cases hq; cases he; rfl

section SymRackComparison

/-- Membership in `FactorSetSubgroup (SymRackModule.ofAlgebraModule X A)` coincides with
membership in `SymRackTwoCocycle X A`. -/
theorem mem_factorSetSubgroup_ofAlgebraModule_iff {X : Type u} [SymmetricRack X] {A : Type v}
    [AddCommGroup A] [Module (SymRackAlgebra X) A] (σ : X → X → A) :
    (σ : FactorSet (SymRackModule.ofAlgebraModule X A)) ∈
      FactorSetSubgroup (SymRackModule.ofAlgebraModule X A) ↔ σ ∈ SymRackTwoCocycle X A := by
  have h1 : (σ : FactorSet (SymRackModule.ofAlgebraModule X A)) ∈
      FactorSetSubgroup (SymRackModule.ofAlgebraModule X A) ↔
      IsFactorSet (ConstSymRackModule.ofAlgebraModule X A).toSymRackModule σ :=
    mem_factorSetSubgroup_iff
  have h2 := isFactorSet_const_iff (ConstSymRackModule.ofAlgebraModule X A) σ
  have h3 : σ ∈ SymRackTwoCocycle X A ↔ _ := mem_symRackTwoCocycle_iff
  exact h1.trans (h2.trans h3.symm)

/-- Canonical additive equivalence
`FactorSetSubgroup (ofAlgebraModule X A) ≃+ SymRackTwoCocycle X A`. -/
@[expose] def factorSetSubgroupEquivSymRackTwoCocycle (X : Type u) [SymmetricRack X]
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] :
    FactorSetSubgroup (SymRackModule.ofAlgebraModule X A) ≃+ SymRackTwoCocycle X A where
  toFun σ := ⟨σ.1, (mem_factorSetSubgroup_ofAlgebraModule_iff σ.1).mp σ.2⟩
  invFun κ := ⟨κ.1, (mem_factorSetSubgroup_ofAlgebraModule_iff κ.1).mpr κ.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp] theorem coe_factorSetSubgroupEquivSymRackTwoCocycle {X : Type u} [SymmetricRack X]
    {A : Type v} [AddCommGroup A] [Module (SymRackAlgebra X) A]
    (σ : FactorSetSubgroup (SymRackModule.ofAlgebraModule X A)) :
    (factorSetSubgroupEquivSymRackTwoCocycle X A σ : X → X → A) = σ.1 := rfl
@[simp] theorem coe_factorSetSubgroupEquivSymRackTwoCocycle_symm {X : Type u} [SymmetricRack X]
    {A : Type v} [AddCommGroup A] [Module (SymRackAlgebra X) A] (κ : SymRackTwoCocycle X A) :
    ((factorSetSubgroupEquivSymRackTwoCocycle X A).symm κ :
      FactorSet (SymRackModule.ofAlgebraModule X A)) = κ.1 := rfl

/-- Membership in `ExtCoboundarySubgroup (ofAlgebraModule X A)` coincides with membership in
`SymRackTwoCoboundary X A`. -/
theorem mem_extCoboundarySubgroup_ofAlgebraModule_iff {X : Type u} [SymmetricRack X] {A : Type v}
    [AddCommGroup A] [Module (SymRackAlgebra X) A]
    (σ : FactorSetSubgroup (SymRackModule.ofAlgebraModule X A)) :
    σ ∈ ExtCoboundarySubgroup (SymRackModule.ofAlgebraModule X A) ↔
      factorSetSubgroupEquivSymRackTwoCocycle X A σ ∈ SymRackTwoCoboundary X A := by
  have hext : σ ∈ ExtCoboundarySubgroup (SymRackModule.ofAlgebraModule X A) ↔
      IsExtCoboundary (SymRackModule.ofAlgebraModule X A) σ.val := mem_extCoboundarySubgroup_iff
  rw [hext, isExtCoboundary_iff, mem_symRackTwoCoboundary_iff]
  change (∃ v : X → A,
      (∀ x y : X, σ.1 x y = SymRackAlgebra.phi x y • v x + SymRackAlgebra.psi x y • v y -
        v (y ◃ x)) ∧ ∀ x : X, SymRackAlgebra.eta x • v x = v (SymmetricRack.symm x)) ↔ _
  refine ⟨fun ⟨v, hv, heta⟩ ↦ ⟨⟨v, (mem_symRackOneCochain_iff).mpr heta⟩,
      Subtype.ext <| funext₂ fun x y ↦ ?_⟩, fun ⟨v, hv⟩ ↦
      ⟨v.1, fun x y ↦ ?_, (mem_symRackOneCochain_iff).mp v.2⟩⟩
  · rw [SymRackOneCochain.twoCoboundaryMap_apply]; exact (hv x y).symm
  · have hxy := congrFun (congrFun (congrArg Subtype.val hv) x) y
    rw [SymRackOneCochain.twoCoboundaryMap_apply] at hxy; exact hxy.symm

/-- Canonical additive equivalence comparing second extension cohomology and generalized second
cohomology for `SymRackModule.ofAlgebraModule X A`. -/
noncomputable def extCohomology₂EquivSymRackCohomology₂ (X : Type u) [SymmetricRack X]
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] :
    ExtCohomology₂ (SymRackModule.ofAlgebraModule X A) ≃+ SymRackCohomology₂ X A :=
  let hSub : FactorSetSubgroup (SymRackModule.ofAlgebraModule X A) =
      (SymRackTwoCocycle X A).toAddSubgroup :=
    AddSubgroup.ext mem_factorSetSubgroup_ofAlgebraModule_iff
  let qEquiv : (FactorSetSubgroup (SymRackModule.ofAlgebraModule X A) ⧸
        ExtCoboundarySubgroup (SymRackModule.ofAlgebraModule X A)) ≃+
      (SymRackTwoCocycle X A ⧸ SymRackTwoCoboundary X A) :=
    quotientSubtypeCongr (FactorSetSubgroup (SymRackModule.ofAlgebraModule X A))
      (SymRackTwoCocycle X A).toAddSubgroup hSub
      (ExtCoboundarySubgroup (SymRackModule.ofAlgebraModule X A))
      (SymRackTwoCoboundary X A).toAddSubgroup
      fun σ h₁ h₂ ↦ (mem_extCoboundarySubgroup_ofAlgebraModule_iff ⟨σ, h₁⟩).trans <|
        by change (⟨σ, h₂⟩ : SymRackTwoCocycle X A) ∈ SymRackTwoCoboundary X A ↔ _; exact Iff.rfl
  qEquiv.trans (SymRackCohomology₂.equivTwoCocycleQuot (X := X) (A := A)).symm
end SymRackComparison

/-- Every `ConstSymRackModule X` agrees with `SymRackModule.ofAlgebraModule` for `toAlgebraModule`.
-/
theorem ConstSymRackModule.toSymRackModule_eq_ofAlgebraModule
    {X : Type u} [SymmetricRack X] (M : ConstSymRackModule.{u, v} X) :
    M.toSymRackModule = @SymRackModule.ofAlgebraModule X _ M.Carrier _ M.toAlgebraModule := by
  let _ : Module (SymRackAlgebra X) M.Carrier := M.toAlgebraModule
  refine symRackModule_eq_of_const_ops _ _ rfl rfl HEq.rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq <| funext₂ fun x y ↦ AddMonoidHom.ext fun a ↦
      (DFunLike.congr_fun (M.endAlgHom_phi x y) a).symm
  · exact heq_of_eq <| funext₂ fun x y ↦ AddMonoidHom.ext fun b ↦
      (DFunLike.congr_fun (M.endAlgHom_psi x y) b).symm
  · exact heq_of_eq <| funext fun x ↦ AddMonoidHom.ext fun a ↦
      (DFunLike.congr_fun (M.endAlgHom_eta x) a).symm

/-- Extension vs. generalized second cohomology equivalence for any `M : ConstSymRackModule X`. -/
noncomputable def ConstSymRackModule.extCohomology₂Equiv
    {X : Type u} [SymmetricRack X] (M : ConstSymRackModule.{u, v} X) :
    ExtCohomology₂ M.toSymRackModule ≃+
      let _ := M.toAlgebraModule; SymRackCohomology₂ X M.Carrier :=
  let _ := M.toAlgebraModule
  (ConstSymRackModule.toSymRackModule_eq_ofAlgebraModule M) ▸
    extCohomology₂EquivSymRackCohomology₂ X M.Carrier

section SymQuandleComparison

/-- Membership in `QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A)` coincides with
membership in `SymQuandleTwoCocycle X A`. -/
theorem mem_quandleFactorSetSubgroup_ofAlgebraModule_iff {X : Type u} [SymmetricQuandle X]
    {A : Type v} [AddCommGroup A] [Module (SymQuandleAlgebra X) A] (σ : X → X → A) :
    (σ : FactorSet (SymQuandleModule.ofAlgebraModule X A).toSymRackModule) ∈
      QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A) ↔
      σ ∈ SymQuandleTwoCocycle X A := by
  have h1 : (σ : FactorSet (SymQuandleModule.ofAlgebraModule X A).toSymRackModule) ∈
      QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A) ↔
      IsQuandleFactorSet (SymQuandleModule.ofAlgebraModule X A) σ :=
    mem_quandleFactorSetSubgroup_iff
  have h2 : IsQuandleFactorSet (SymQuandleModule.ofAlgebraModule X A) σ ↔
      IsFactorSet (ConstSymQuandleModule.ofAlgebraModule X A).toConstSymRackModule.toSymRackModule
        σ ∧ ∀ x : X, σ x x = 0 := isQuandleFactorSet_iff
  have h3 :=
    isFactorSet_const_iff (ConstSymQuandleModule.ofAlgebraModule X A).toConstSymRackModule σ
  have h4 : σ ∈ SymQuandleTwoCocycle X A ↔ _ := mem_symQuandleTwoCocycle_iff (X := X) (M := A)
  refine h1.trans (h2.trans (Iff.trans ?_ h4.symm))
  exact ⟨fun ⟨ha, hdiag⟩ ↦ let ⟨a, b, c⟩ := h3.mp ha; ⟨a, b, c, hdiag⟩,
    fun ⟨a, b, c, hdiag⟩ ↦ ⟨h3.mpr ⟨a, b, c⟩, hdiag⟩⟩

/-- Canonical additive equivalence
`QuandleFactorSetSubgroup (ofAlgebraModule X A) ≃+ SymQuandleTwoCocycle X A`. -/
@[expose] def quandleFactorSetSubgroupEquivSymQuandleTwoCocycle (X : Type u) [SymmetricQuandle X]
    (A : Type v) [AddCommGroup A] [Module (SymQuandleAlgebra X) A] :
    QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A) ≃+
      SymQuandleTwoCocycle X A where
  toFun σ := ⟨σ.1, (mem_quandleFactorSetSubgroup_ofAlgebraModule_iff σ.1).mp σ.2⟩
  invFun κ := ⟨κ.1, (mem_quandleFactorSetSubgroup_ofAlgebraModule_iff κ.1).mpr κ.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp] theorem coe_quandleFactorSetSubgroupEquivSymQuandleTwoCocycle {X : Type u}
    [SymmetricQuandle X] {A : Type v} [AddCommGroup A] [Module (SymQuandleAlgebra X) A]
    (σ : QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A)) :
    (quandleFactorSetSubgroupEquivSymQuandleTwoCocycle X A σ : X → X → A) = σ.1 := rfl
@[simp] theorem coe_quandleFactorSetSubgroupEquivSymQuandleTwoCocycle_symm {X : Type u}
    [SymmetricQuandle X] {A : Type v} [AddCommGroup A] [Module (SymQuandleAlgebra X) A]
    (κ : SymQuandleTwoCocycle X A) :
    ((quandleFactorSetSubgroupEquivSymQuandleTwoCocycle X A).symm κ :
      FactorSet (SymQuandleModule.ofAlgebraModule X A).toSymRackModule) = κ.1 := rfl

/-- Membership in `QuandleExtCoboundarySubgroup (ofAlgebraModule X A)` coincides with membership in
`SymQuandleTwoCoboundary X A`. -/
theorem mem_quandleExtCoboundarySubgroup_ofAlgebraModule_iff {X : Type u} [SymmetricQuandle X]
    {A : Type v} [AddCommGroup A] [Module (SymQuandleAlgebra X) A]
    (σ : QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A)) :
    σ ∈ QuandleExtCoboundarySubgroup (SymQuandleModule.ofAlgebraModule X A) ↔
      quandleFactorSetSubgroupEquivSymQuandleTwoCocycle X A σ ∈ SymQuandleTwoCoboundary X A := by
  have hext : σ ∈ QuandleExtCoboundarySubgroup (SymQuandleModule.ofAlgebraModule X A) ↔
      IsExtCoboundary (SymQuandleModule.ofAlgebraModule X A).toSymRackModule σ.val :=
    mem_quandleExtCoboundarySubgroup_iff
  rw [hext, isExtCoboundary_iff, mem_symQuandleTwoCoboundary_iff]
  change (∃ v : X → A,
      (∀ x y : X, σ.1 x y = SymQuandleAlgebra.phi x y • v x + SymQuandleAlgebra.psi x y • v y -
        v (y ◃ x)) ∧ ∀ x : X, SymQuandleAlgebra.eta x • v x = v (SymmetricRack.symm x)) ↔ _
  refine ⟨fun ⟨v, hv, heta⟩ ↦ ⟨⟨v, (mem_symQuandleOneCochain_iff).mpr heta⟩,
      Subtype.ext <| funext₂ fun x y ↦ ?_⟩, fun ⟨v, hv⟩ ↦
      ⟨v.1, fun x y ↦ ?_, (mem_symQuandleOneCochain_iff).mp v.2⟩⟩
  · rw [SymQuandleOneCochain.twoCoboundaryMap_apply]; exact (hv x y).symm
  · have hxy := congrFun (congrFun (congrArg Subtype.val hv) x) y
    rw [SymQuandleOneCochain.twoCoboundaryMap_apply] at hxy; exact hxy.symm

/-- Canonical additive equivalence comparing symmetric quandle extension cohomology and
generalized second cohomology for `SymQuandleModule.ofAlgebraModule X A`. -/
noncomputable def quandleExtCohomology₂EquivSymQuandleCohomology₂
    (X : Type u) [SymmetricQuandle X] (A : Type v) [AddCommGroup A]
    [Module (SymQuandleAlgebra X) A] :
    QuandleExtCohomology₂ (SymQuandleModule.ofAlgebraModule X A) ≃+ SymQuandleCohomology₂ X A :=
  let hSub : QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A) =
      (SymQuandleTwoCocycle X A).toAddSubgroup :=
    AddSubgroup.ext mem_quandleFactorSetSubgroup_ofAlgebraModule_iff
  let qEquiv : (QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A) ⧸
        QuandleExtCoboundarySubgroup (SymQuandleModule.ofAlgebraModule X A)) ≃+
      (SymQuandleTwoCocycle X A ⧸ SymQuandleTwoCoboundary X A) :=
    quotientSubtypeCongr (QuandleFactorSetSubgroup (SymQuandleModule.ofAlgebraModule X A))
      (SymQuandleTwoCocycle X A).toAddSubgroup hSub
      (QuandleExtCoboundarySubgroup (SymQuandleModule.ofAlgebraModule X A))
      (SymQuandleTwoCoboundary X A).toAddSubgroup
      fun σ h₁ h₂ ↦ (mem_quandleExtCoboundarySubgroup_ofAlgebraModule_iff ⟨σ, h₁⟩).trans <|
        by change (⟨σ, h₂⟩ : SymQuandleTwoCocycle X A) ∈ SymQuandleTwoCoboundary X A ↔ _
           exact Iff.rfl
  qEquiv.trans (SymQuandleCohomology₂.equivTwoCocycleQuot (X := X) (M := A)).symm
end SymQuandleComparison

/-- Every `ConstSymQuandleModule X` agrees with `SymQuandleModule.ofAlgebraModule` for
`toAlgebraModule`. -/
theorem ConstSymQuandleModule.toSymQuandleModule_eq_ofAlgebraModule
    {X : Type u} [SymmetricQuandle X] (M : ConstSymQuandleModule.{u, v} X) :
    M.toSymQuandleModule = @SymQuandleModule.ofAlgebraModule X _ M.Carrier _ M.toAlgebraModule := by
  let _ : Module (SymQuandleAlgebra X) M.Carrier := M.toAlgebraModule
  apply SymQuandleModule.ext
  refine symRackModule_eq_of_const_ops _ _ rfl rfl HEq.rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq <| funext₂ fun x y ↦ AddMonoidHom.ext fun a ↦
      (DFunLike.congr_fun (M.endAlgHom_phi x y) a).symm
  · exact heq_of_eq <| funext₂ fun x y ↦ AddMonoidHom.ext fun b ↦
      (DFunLike.congr_fun (M.endAlgHom_psi x y) b).symm
  · exact heq_of_eq <| funext fun x ↦ AddMonoidHom.ext fun a ↦
      (DFunLike.congr_fun (M.endAlgHom_eta x) a).symm

/-- Extension vs. generalized second cohomology equivalence for any
`M : ConstSymQuandleModule X`. -/
noncomputable def ConstSymQuandleModule.quandleExtCohomology₂Equiv
    {X : Type u} [SymmetricQuandle X] (M : ConstSymQuandleModule.{u, v} X) :
    QuandleExtCohomology₂ M.toSymQuandleModule ≃+
      let _ := M.toAlgebraModule; SymQuandleCohomology₂ X M.Carrier :=
  let _ := M.toAlgebraModule
  (ConstSymQuandleModule.toSymQuandleModule_eq_ofAlgebraModule M) ▸
    quandleExtCohomology₂EquivSymQuandleCohomology₂ X M.Carrier

end ExtensionVsGeneralized

end Papers.arxiv_2401_14143
