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

public import PaperLib.Algebra.Quandle.Symmetric.AssociatedGroup
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Papers.arxiv_2401_14143.LowDegreeCohomology

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel

/-!
# Relation Between Symmetric Rack Cohomology and Associated Group Cohomology

Formalization of Section 7 (`\label{relation cohom symm rack and group}`, `lines 1087–1194`) of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`), proving the isomorphism between
`H^2_{SR}((X, ρ_X), A)` with trivial coefficients `SymRackAlgebra.TrivialMod X A` and
`H^1(G_{(X, ρ_X)}, InvolutionHom X A)` with coefficients in involution-equivariant maps
`f : X → A` (`f(ρ_X(x)) = -f(x)`), plus a finite non-abelian counterexample on
`Quandle.Conj (Equiv.Perm (Fin 3))` over `ZMod 3` refuting the literal `SymRackHom` phrasing.

## Main declarations

* `InvolutionHom`, `InvolutionHom.equivSymRackOneCochainTrivialMod`, `InvolutionHom.genAut`,
  `InvolutionHom.associatedGroupToAut`, `associatedGroup_smul_apply`, `AssociatedGroupOneCocycle`,
  `AssociatedGroupOneCoboundary`, `AssociatedGroupCohomology₁`,
  `AssociatedGroupCohomology₁.equivGroupH1OfScalar`, `AssociatedGroupCohomology₁.equivGroupH1`,
  `thetaLinearMap`, `AssociatedSemidirect`, `sigmaPrime`, `tauGen`, `tauHom`, `chiOfTwoCocycle`,
  `chiOfTwoCocycle_eq_of_twoCoboundary`, `associatedGroupOneCocycleEquivSymRackTwoCocycle`,
  `groupH1ToSymRackCohomology₂`, `symRackCohomology₂ToGroupH1`,
  `symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁`,
  `symRackCohomology₂TrivialEquivGroupH1OfScalar`, `symRackCohomology₂TrivialEquivGroupH1`.
* `LiteralSymRackHomCoeff`, `subsingleton_literalSymRackHom_groupH1_conjPermFin3_zmod3`,
  `nontrivial_symRackCohomology₂_conjPermFin3_zmod3`,
  `nontrivial_involutionHom_groupH1_conjPermFin3_zmod3`, `not_nonempty_literalSymRackHom_addEquiv`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`),
  Section 7 (`\label{relation cohom symm rack and group}`, `lines 1087–1194`):
  - Left `G_{(X, ρ_X)}`-action (`lines 1091, 1095–1098`): `InvolutionHom`,
    `InvolutionHom.associatedGroupToAut`, `associatedGroup_smul_apply`.
  - Forward map `f ↦ θ_f` (`lines 1101–1128`): `thetaLinearMap`,
    `thetaLinearMap_mem_twoCoboundary`, `groupH1ToSymRackCohomology₂`.
  - Semidirect lift `τ_σ`, projection `χ_σ = p_2 τ_σ` under `\label{cocycle condition (i)}`,
    coboundary formula
    `χ_π(g) = π̃ - g · π̃`, and main isomorphism (`lines 1129–1194`): `tauGen`, `tauHom`,
    `chiOfTwoCocycle`, `chiOfTwoCocycle_eq_of_twoCoboundary`, `symRackCohomology₂ToGroupH1`,
    `symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁`,
    `symRackCohomology₂TrivialEquivGroupH1`.

## Formalization Notes

* Section 7 (`line 1091` of `arXiv:2401.14143v1`): `Hom(X, A)` is stated as symmetric rack
  homomorphisms into `A` with trivial rack operation and involution `a ↦ -a`, whereas the proof
  (`lines 1096–1097, 1117, 1140, 1191`) uses involution-equivariant maps `f : X → A` with
  `f(ρ_X(x)) = -f(x)` (`InvolutionHom X A`). On `X = Quandle.Conj (Equiv.Perm (Fin 3))` with
  `A = ZMod 3`, `LiteralSymRackHomCoeff X A` and its `H^1` are subsingletons while `H^2_{SR}(X, A)`
  is nontrivial (`not_nonempty_literalSymRackHom_addEquiv`). Also on `line 1140`, `-\sigma(x, y)`
  is a typo for `-\sigma(y, x)`.
-/

public section

namespace Papers.arxiv_2401_14143
open CategoryTheory Quandle
open scoped Quandles
universe u v w

/-! ### Involution-Equivariant Coefficient Group and Left `AssociatedGroup` Action -/

/-- Involution-equivariant maps `f : X → A` satisfying `f (SymmetricRack.symm x) = -f x`. -/
structure InvolutionHom (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] where
  /-- Underlying map `X → A`. -/
  toFun : X → A
  /-- Anti-equivariance under the good involution: `f (symm x) = -f x`. -/
  map_symm' : ∀ x : X, toFun (SymmetricRack.symm x) = -toFun x

namespace InvolutionHom
section Basic
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A]
instance instFunLike : FunLike (InvolutionHom X A) X A :=
  { coe := fun f ↦ f.toFun, coe_injective := fun f g h ↦ by cases f; cases g; congr }
@[simp] theorem toFun_eq_coe (f : InvolutionHom X A) : f.toFun = f := (rfl)
@[simp] theorem coe_mk (f : X → A) (hf) : ⇑(⟨f, hf⟩ : InvolutionHom X A) = f := (rfl)
@[ext] theorem ext {f g : InvolutionHom X A} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem map_symm (f : InvolutionHom X A) (x : X) : f (SymmetricRack.symm x) = -f x :=
  f.map_symm' x
instance instZero : Zero (InvolutionHom X A) := ⟨⟨0, fun _ ↦ neg_zero.symm⟩⟩
instance instAdd : Add (InvolutionHom X A) :=
  ⟨fun f g ↦ ⟨f + g, fun x ↦ by simp only [Pi.add_apply, map_symm]; abel⟩⟩
instance instNeg : Neg (InvolutionHom X A) :=
  ⟨fun f ↦ ⟨-f, fun x ↦ by simp only [Pi.neg_apply, map_symm, neg_neg]⟩⟩
instance instSub : Sub (InvolutionHom X A) :=
  ⟨fun f g ↦ ⟨f - g, fun x ↦ by simp only [Pi.sub_apply, map_symm]; abel⟩⟩
instance instSMulNat : SMul ℕ (InvolutionHom X A) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f x, fun x ↦ by rw [map_symm, smul_neg]⟩⟩
instance instSMulInt : SMul ℤ (InvolutionHom X A) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f x, fun x ↦ by rw [map_symm, smul_neg]⟩⟩
@[simp] theorem zero_apply (x : X) : (0 : InvolutionHom X A) x = 0 := (rfl)
@[simp] theorem add_apply (f g : InvolutionHom X A) (x : X) : (f + g) x = f x + g x := (rfl)
@[simp] theorem neg_apply (f : InvolutionHom X A) (x : X) : (-f) x = -f x := (rfl)
@[simp] theorem sub_apply (f g : InvolutionHom X A) (x : X) : (f - g) x = f x - g x := (rfl)
@[simp] theorem nsmul_apply (n : ℕ) (f : InvolutionHom X A) (x : X) : (n • f) x = n • f x := (rfl)
@[simp] theorem zsmul_apply (n : ℤ) (f : InvolutionHom X A) (x : X) : (n • f) x = n • f x := (rfl)
instance instAddCommGroup : AddCommGroup (InvolutionHom X A) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instInhabited : Inhabited (InvolutionHom X A) := ⟨0⟩
instance instSMulULiftInt : SMul (ULift.{w} ℤ) (InvolutionHom X A) := ⟨fun r f ↦ r.down • f⟩
theorem ulift_smul_apply (r : ULift.{w} ℤ) (f : InvolutionHom X A) (x : X) :
    (r • f) x = r.down • f x := (rfl)
instance instModuleULiftInt : Module (ULift.{w} ℤ) (InvolutionHom X A) :=
  { one_smul := one_smul ℤ, mul_smul := fun r s ↦ mul_smul r.down s.down,
    smul_zero := fun r ↦ smul_zero r.down, smul_add := fun r ↦ smul_add r.down,
    add_smul := fun r s ↦ add_smul r.down s.down, zero_smul := zero_smul ℤ }

variable (X A) in
/-- Canonical `ℤ`-linear equivalence identifying `InvolutionHom X A` with `SymRackOneCochain`. -/
def equivSymRackOneCochainTrivialMod :
    InvolutionHom X A ≃ₗ[ℤ] SymRackOneCochain X (SymRackAlgebra.TrivialMod X A) where
  toFun f := ⟨fun x ↦ SymRackAlgebra.TrivialMod.ofVal (f x),
    (mem_symRackOneCochain_trivialMod_iff _).mpr fun x ↦ AugTrivialMod.ext (by simp)⟩
  invFun v := ⟨fun x ↦ (v.1 x).val,
    fun x ↦ congrArg AugTrivialMod.val ((mem_symRackOneCochain_trivialMod_iff v.1).mp v.2 x)⟩
  left_inv _ := by ext; rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ AugTrivialMod.ext rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem equivSymRackOneCochainTrivialMod_apply (f : InvolutionHom X A) (x : X) :
    ((equivSymRackOneCochainTrivialMod X A f).1 x).val = f x := (rfl)
@[simp] theorem equivSymRackOneCochainTrivialMod_symm_apply
    (v : SymRackOneCochain X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    (equivSymRackOneCochainTrivialMod X A).symm v x = (v.1 x).val := (rfl)
end Basic

section AssociatedGroupAction
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A]
/-- Multiplicative additive-automorphism of `InvolutionHom X A` sending `f ↦ (z ↦ f (x ◃ z))`. -/
def genAut (x : X) : Multiplicative (AddAut (InvolutionHom X A)) :=
  Multiplicative.ofAdd
    { toFun := fun f ↦ ⟨fun z ↦ f (x ◃ z), fun z ↦ by rw [← SymmetricRack.symm_act, f.map_symm]⟩
      invFun := fun f ↦
        ⟨fun z ↦ f (x ◃⁻¹ z), fun z ↦ by rw [← SymmetricRack.symm_invAct, f.map_symm]⟩
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; rfl }
@[simp] theorem genAut_toAdd_apply (x : X) (f : InvolutionHom X A) (z : X) :
    (genAut x).toAdd f z = f (x ◃ z) := (rfl)
@[simp] theorem genAut_inv_toAdd_apply (x : X) (f : InvolutionHom X A) (z : X) :
    (genAut x).toAdd.symm f z = f (x ◃⁻¹ z) := (rfl)
theorem genAut_act (x y : X) : genAut (A := A) (y ◃ x) = (genAut y)⁻¹ * genAut x * genAut y := by
  apply Multiplicative.toAdd.injective; ext f z
  simp only [toAdd_mul, toAdd_inv, AddAut.add_apply, AddAut.neg_apply, genAut_toAdd_apply,
    genAut_inv_toAdd_apply, Shelf.self_distrib, Rack.act_invAct_eq]
theorem genAut_map_symm (x : X) : genAut (A := A) (SymmetricRack.symm x) = (genAut x)⁻¹ := by
  apply Multiplicative.toAdd.injective; ext f z
  simp only [toAdd_inv, AddAut.neg_apply, genAut_toAdd_apply, genAut_inv_toAdd_apply,
    SymmetricRack.symm_act_eq_invAct]

variable (X A) in
/-- Group homomorphism `AssociatedGroup X →* Multiplicative (AddAut (InvolutionHom X A))`. -/
def associatedGroupToAut :
    SymRack.AssociatedGroup X →* Multiplicative (AddAut (InvolutionHom X A)) :=
  SymRack.AssociatedGroup.lift genAut genAut_act genAut_map_symm
variable (X A) in
theorem associatedGroupToAut_def :
    associatedGroupToAut X A = SymRack.AssociatedGroup.lift genAut genAut_act genAut_map_symm :=
  (rfl)
@[simp] theorem associatedGroupToAut_of (x : X) :
    associatedGroupToAut X A (SymRack.AssociatedGroup.of x) = genAut x :=
  SymRack.AssociatedGroup.lift_of _ _ _ x
instance instDistribMulActionAssociatedGroup :
    DistribMulAction (SymRack.AssociatedGroup X) (InvolutionHom X A) where
  smul g f := (associatedGroupToAut X A g).toAdd f
  one_smul f := by
    change (associatedGroupToAut X A 1).toAdd f = f; rw [map_one, toAdd_one, AddAut.zero_apply]
  mul_smul g₁ g₂ f := by
    change (associatedGroupToAut X A (g₁ * g₂)).toAdd f =
      (associatedGroupToAut X A g₁).toAdd ((associatedGroupToAut X A g₂).toAdd f)
    rw [map_mul, toAdd_mul, AddAut.add_apply]
  smul_zero g := map_zero (associatedGroupToAut X A g).toAdd
  smul_add g := map_add (associatedGroupToAut X A g).toAdd
instance instSMulCommClassAssociatedGroupULiftInt :
    SMulCommClass (SymRack.AssociatedGroup X) (ULift.{w} ℤ) (InvolutionHom X A) :=
  ⟨fun g r f ↦ smul_comm g r.down f⟩
end AssociatedGroupAction
end InvolutionHom

section AssociatedGroupSMulLemmas
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A]
/-- Evaluation of the left `AssociatedGroup X`-action at `of x`: `(of x • f) z = f (x ◃ z)`. -/
@[simp] theorem associatedGroup_smul_apply (x : X) (f : InvolutionHom X A) (z : X) :
    (SymRack.AssociatedGroup.of x • f) z = f (x ◃ z) := by
  change (InvolutionHom.associatedGroupToAut X A (SymRack.AssociatedGroup.of x)).toAdd f z =
    f (x ◃ z)
  rw [InvolutionHom.associatedGroupToAut_of, InvolutionHom.genAut_toAdd_apply]
@[simp] theorem associatedGroup_inv_of_smul_apply (x : X) (f : InvolutionHom X A) (z : X) :
    ((SymRack.AssociatedGroup.of x)⁻¹ • f) z = f (x ◃⁻¹ z) := by
  rw [← SymRack.AssociatedGroup.of_symm, associatedGroup_smul_apply,
    SymmetricRack.symm_act_eq_invAct]
end AssociatedGroupSMulLemmas

/-! ### Explicit Universe-Polymorphic Group 1-Cocycles, 1-Coboundaries, and `H^1` Bridge -/

section ExplicitGroupH1
private theorem isCocycle₁_iff {G M : Type*} [Mul G] [AddCommGroup M] [SMul G M] (f : G → M) :
    groupCohomology.IsCocycle₁ f ↔ ∀ g h : G, f (g * h) = g • f h + f g := Iff.rfl
private theorem isCoboundary₁_iff {G M : Type*} [AddCommGroup M] [SMul G M] (f : G → M) :
    groupCohomology.IsCoboundary₁ f ↔ ∃ φ : M, ∀ g : G, g • φ - φ = f g := Iff.rfl

section Submodules
variable (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A]
/-- Explicit `ℤ`-submodule of group 1-cocycles `AssociatedGroup X → InvolutionHom X A`. -/
def AssociatedGroupOneCocycle : Submodule ℤ (SymRack.AssociatedGroup X → InvolutionHom X A) where
  carrier := { f | groupCohomology.IsCocycle₁ f }
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ g h := by simp only [Pi.add_apply, h₁ g h, h₂ g h, smul_add]; abel
  smul_mem' k {_} hf g h := by simp only [Pi.smul_apply, hf g h, smul_comm g k, smul_add]
variable {X A}
theorem associatedGroupOneCocycle_def :
    (AssociatedGroupOneCocycle X A : Set (SymRack.AssociatedGroup X → InvolutionHom X A)) =
      { f | groupCohomology.IsCocycle₁ f } := (rfl)
@[simp] theorem mem_associatedGroupOneCocycle_iff
    {f : SymRack.AssociatedGroup X → InvolutionHom X A} :
    f ∈ AssociatedGroupOneCocycle X A ↔ ∀ g h, f (g * h) = g • f h + f g := (Iff.rfl)
instance AssociatedGroupOneCocycle.instFunLike :
    FunLike (AssociatedGroupOneCocycle X A) (SymRack.AssociatedGroup X) (InvolutionHom X A) :=
  { coe := Subtype.val, coe_injective := fun _ _ h ↦ Subtype.ext h }
@[simp] theorem AssociatedGroupOneCocycle.coe_mk (f) (hf : f ∈ AssociatedGroupOneCocycle X A) :
    ⇑(⟨f, hf⟩ : AssociatedGroupOneCocycle X A) = f := (rfl)
@[simp] theorem AssociatedGroupOneCocycle.val_eq_coe (f : AssociatedGroupOneCocycle X A) :
    f.1 = f := (rfl)
@[ext] theorem AssociatedGroupOneCocycle.ext {f₁ f₂ : AssociatedGroupOneCocycle X A}
    (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ := DFunLike.ext f₁ f₂ h
theorem AssociatedGroupOneCocycle.map_mul (f : AssociatedGroupOneCocycle X A)
    (g h : SymRack.AssociatedGroup X) : f (g * h) = g • f h + f g := f.2 g h
@[simp] theorem AssociatedGroupOneCocycle.map_one (f : AssociatedGroupOneCocycle X A) : f 1 = 0 :=
  groupCohomology.map_one_of_isCocycle₁ f.2
/-- Principal 1-coboundary map `InvolutionHom X A →ₗ[ℤ] AssociatedGroupOneCocycle X A`. -/
def AssociatedGroupOneCocycle.oneCoboundaryMap :
    InvolutionHom X A →ₗ[ℤ] AssociatedGroupOneCocycle X A where
  toFun φ := ⟨fun g ↦ g • φ - φ, fun _ _ ↦ by simp only [mul_smul, smul_sub]; abel⟩
  map_add' φ₁ φ₂ := by
    ext g x; change (g • (φ₁ + φ₂) - (φ₁ + φ₂)) x = (g • φ₁ - φ₁) x + (g • φ₂ - φ₂) x
    simp only [smul_add, InvolutionHom.add_apply, InvolutionHom.sub_apply]; abel
  map_smul' k φ := by
    ext g x; change (g • (k • φ) - k • φ) x = k • (g • φ - φ) x
    simp only [smul_comm g k, ← smul_sub, InvolutionHom.zsmul_apply]
theorem AssociatedGroupOneCocycle.oneCoboundaryMap_def (φ : InvolutionHom X A) :
    (AssociatedGroupOneCocycle.oneCoboundaryMap (X := X) (A := A) φ :
      SymRack.AssociatedGroup X → InvolutionHom X A) = fun g ↦ g • φ - φ := (rfl)
@[simp] theorem AssociatedGroupOneCocycle.oneCoboundaryMap_apply (φ : InvolutionHom X A)
    (g : SymRack.AssociatedGroup X) :
    AssociatedGroupOneCocycle.oneCoboundaryMap (X := X) (A := A) φ g = g • φ - φ := (rfl)
variable (X A) in
/-- `ℤ`-submodule of group 1-coboundaries inside `AssociatedGroupOneCocycle X A`. -/
def AssociatedGroupOneCoboundary : Submodule ℤ (AssociatedGroupOneCocycle X A) :=
  LinearMap.range (AssociatedGroupOneCocycle.oneCoboundaryMap (X := X) (A := A))
theorem associatedGroupOneCoboundary_def : AssociatedGroupOneCoboundary X A =
    LinearMap.range (AssociatedGroupOneCocycle.oneCoboundaryMap (X := X) (A := A)) := (rfl)
theorem mem_associatedGroupOneCoboundary_iff (f : AssociatedGroupOneCocycle X A) :
    f ∈ AssociatedGroupOneCoboundary X A ↔
      groupCohomology.IsCoboundary₁ (f : SymRack.AssociatedGroup X → InvolutionHom X A) := by
  rw [associatedGroupOneCoboundary_def, LinearMap.mem_range, isCoboundary₁_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun g ↦ by rw [← hφ, AssociatedGroupOneCocycle.oneCoboundaryMap_apply]⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, by ext g x; rw [AssociatedGroupOneCocycle.oneCoboundaryMap_apply, hφ g]⟩⟩
variable (X A) in
/-- Universe-polymorphic first group cohomology `H^1(AssociatedGroup X, InvolutionHom X A)`. -/
abbrev AssociatedGroupCohomology₁ : Type (max u v) :=
  AssociatedGroupOneCocycle X A ⧸ AssociatedGroupOneCoboundary X A
end Submodules

section MathlibBridge
/-- Additive isomorphism identifying `AssociatedGroupCohomology₁ X A` with Mathlib's
`groupCohomology.H1 (Rep.ofDistribMulAction k (AssociatedGroup X) (InvolutionHom X A))`. -/
noncomputable def AssociatedGroupCohomology₁.equivGroupH1OfScalar
    (k X A : Type u) [CommRing k] [SymmetricRack X] [AddCommGroup A] [Module k (InvolutionHom X A)]
    [SMulCommClass (SymRack.AssociatedGroup X) k (InvolutionHom X A)] :
    AssociatedGroupCohomology₁ X A ≃+ groupCohomology.H1
      (Rep.ofDistribMulAction k (SymRack.AssociatedGroup X) (InvolutionHom X A)) := by
  let R := Rep.ofDistribMulAction k (SymRack.AssociatedGroup X) (InvolutionHom X A)
  let cMap : AssociatedGroupOneCocycle X A →+ groupCohomology.cocycles₁ R :=
    { toFun := fun f ↦ groupCohomology.cocyclesOfIsCocycle₁ (k := k)
        (G := SymRack.AssociatedGroup X) (A := InvolutionHom X A) f.2
      map_zero' := by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl }
  let F := (groupCohomology.H1π R).hom.toAddMonoidHom.comp cMap
  have hF_surj : Function.Surjective F := fun y ↦ by
    induction y using groupCohomology.H1_induction_on with
    | h c =>
      exact ⟨⟨c.1, groupCohomology.isCocycle₁_of_mem_cocycles₁ (k := k)
        (G := SymRack.AssociatedGroup X) (A := InvolutionHom X A) c.1 c.2⟩,
        congrArg (groupCohomology.H1π R) (groupCohomology.cocycles₁_ext fun _ ↦ rfl)⟩
  have hF_ker : (AssociatedGroupOneCoboundary X A).toAddSubgroup = F.ker := by
    ext f; rw [Submodule.mem_toAddSubgroup, mem_associatedGroupOneCoboundary_iff,
      AddMonoidHom.mem_ker]
    change groupCohomology.IsCoboundary₁ ⇑f ↔ groupCohomology.H1π R (cMap f) = 0
    rw [groupCohomology.H1π_eq_zero_iff]
    exact ⟨fun hf ↦ (groupCohomology.coboundariesOfIsCoboundary₁ (k := k)
        (G := SymRack.AssociatedGroup X) (A := InvolutionHom X A) hf).2,
      fun hf ↦ groupCohomology.isCoboundary₁_of_mem_coboundaries₁ (k := k)
        (G := SymRack.AssociatedGroup X) (A := InvolutionHom X A) _ hf⟩
  exact QuotientAddGroup.liftEquiv (AssociatedGroupOneCoboundary X A).toAddSubgroup hF_surj hF_ker
/-- Universe-polymorphic additive isomorphism between `AssociatedGroupCohomology₁ X A` and
Mathlib's `groupCohomology.H1` over `ULift.{u} ℤ`. -/
noncomputable def AssociatedGroupCohomology₁.equivGroupH1
    (X A : Type u) [SymmetricRack X] [AddCommGroup A] :
    AssociatedGroupCohomology₁ X A ≃+ groupCohomology.H1
      (Rep.ofDistribMulAction (ULift.{u} ℤ) (SymRack.AssociatedGroup X) (InvolutionHom X A)) :=
  AssociatedGroupCohomology₁.equivGroupH1OfScalar (ULift.{u} ℤ) X A
end MathlibBridge
end ExplicitGroupH1

/-! ### Forward Map `f ↦ θ_f`, Semidirect Lift `τ_σ`, Reverse Map `σ ↦ χ_σ`, and Main Isomorphism -/

section MainIsomorphism
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A]
private def thetaRaw (f : AssociatedGroupOneCocycle X A) (x y : X) :
    SymRackAlgebra.TrivialMod X A :=
  SymRackAlgebra.TrivialMod.ofVal (f (SymRack.AssociatedGroup.of y) x)
private theorem thetaRaw_mem_symRackTwoCocycle (f : AssociatedGroupOneCocycle X A) :
    thetaRaw f ∈ SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A) := by
  rw [mem_symRackTwoCocycle_trivialMod_iff]
  refine ⟨fun x y z ↦ AugTrivialMod.ext ?_, fun x y ↦ AugTrivialMod.ext ?_,
    fun x y ↦ AugTrivialMod.ext ?_⟩
  · simp only [AugTrivialMod.val_add, thetaRaw]
    have hrel : SymRack.AssociatedGroup.of z * SymRack.AssociatedGroup.of (z ◃ y) =
        SymRack.AssociatedGroup.of y * SymRack.AssociatedGroup.of z := by
      rw [SymRack.AssociatedGroup.of_act, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    calc f (SymRack.AssociatedGroup.of z) x + f (SymRack.AssociatedGroup.of (z ◃ y)) (z ◃ x)
        = f (SymRack.AssociatedGroup.of y * SymRack.AssociatedGroup.of z) x := by
          rw [← hrel, AssociatedGroupOneCocycle.map_mul, InvolutionHom.add_apply,
            associatedGroup_smul_apply, add_comm]
      _ = f (SymRack.AssociatedGroup.of y) x + f (SymRack.AssociatedGroup.of z) (y ◃ x) := by
          rw [AssociatedGroupOneCocycle.map_mul, InvolutionHom.add_apply,
            associatedGroup_smul_apply, add_comm]
  · simp only [AugTrivialMod.val_add, AugTrivialMod.val_zero, thetaRaw, InvolutionHom.map_symm,
      add_neg_cancel]
  · simp only [AugTrivialMod.val_add, AugTrivialMod.val_zero, thetaRaw]
    calc f (SymRack.AssociatedGroup.of y) x +
          f (SymRack.AssociatedGroup.of (SymmetricRack.symm y)) (y ◃ x)
        = f (SymRack.AssociatedGroup.of y *
            SymRack.AssociatedGroup.of (SymmetricRack.symm y)) x := by
          rw [AssociatedGroupOneCocycle.map_mul, InvolutionHom.add_apply,
            associatedGroup_smul_apply, add_comm]
      _ = 0 := by rw [SymRack.AssociatedGroup.of_symm, mul_inv_cancel,
        AssociatedGroupOneCocycle.map_one, InvolutionHom.zero_apply]
variable (X A) in
/-- Forward `ℤ`-linear cocycle map `f ↦ θ_f` into `SymRackTwoCocycle`. -/
def thetaLinearMap :
    AssociatedGroupOneCocycle X A →ₗ[ℤ] SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A) where
  toFun f := ⟨thetaRaw f, thetaRaw_mem_symRackTwoCocycle f⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ AugTrivialMod.ext rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ AugTrivialMod.ext rfl
@[simp] theorem thetaLinearMap_apply_val (f : AssociatedGroupOneCocycle X A) (x y : X) :
    ((thetaLinearMap X A f).1 x y).val = f (SymRack.AssociatedGroup.of y) x := (rfl)
theorem thetaLinearMap_mem_twoCoboundary {f : AssociatedGroupOneCocycle X A}
    (hf : f ∈ AssociatedGroupOneCoboundary X A) :
    thetaLinearMap X A f ∈ SymRackTwoCoboundary X (SymRackAlgebra.TrivialMod X A) := by
  rw [mem_associatedGroupOneCoboundary_iff] at hf; obtain ⟨φ, hφ⟩ := hf
  rw [mem_symRackTwoCoboundary_trivialMod_iff]
  refine ⟨fun x ↦ SymRackAlgebra.TrivialMod.ofVal (-φ x), fun x ↦ AugTrivialMod.ext (by simp),
    fun x y ↦ AugTrivialMod.ext ?_⟩
  simp only [AugTrivialMod.val_sub, thetaLinearMap_apply_val,
    ← hφ (SymRack.AssociatedGroup.of y), InvolutionHom.sub_apply, associatedGroup_smul_apply]; abel
variable (X A) in
/-- Action homomorphism `AssociatedGroup X →* MulAut (Multiplicative (InvolutionHom X A))`. -/
def associatedGroupMulAut :
    SymRack.AssociatedGroup X →* MulAut (Multiplicative (InvolutionHom X A)) where
  toFun g := ⟨⟨fun m ↦ Multiplicative.ofAdd (g • m.toAdd),
    fun m ↦ Multiplicative.ofAdd (g⁻¹ • m.toAdd), fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun _ _ ↦ by simp [smul_add]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
@[simp] theorem associatedGroupMulAut_apply (g : SymRack.AssociatedGroup X)
    (f : InvolutionHom X A) :
    associatedGroupMulAut X A g (Multiplicative.ofAdd f) = Multiplicative.ofAdd (g • f) := (rfl)
variable (X A) in
/-- Semidirect product `Multiplicative (InvolutionHom X A) ⋊ AssociatedGroup X`. -/
abbrev AssociatedSemidirect : Type (max u v) :=
  Multiplicative (InvolutionHom X A) ⋊[associatedGroupMulAut X A] SymRack.AssociatedGroup X
/-- Curried map `σ' : X → InvolutionHom X A` sending `x ↦ (y ↦ (σ y x).val)`. -/
def sigmaPrime (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    InvolutionHom X A where
  toFun y := (σ.1 y x).val
  map_symm' y := eq_neg_of_add_eq_zero_right <| by
    simpa only [AugTrivialMod.val_add, AugTrivialMod.val_zero] using
      congrArg AugTrivialMod.val (((mem_symRackTwoCocycle_trivialMod_iff σ.1).mp σ.2).2.1 y x)
@[simp] theorem sigmaPrime_apply (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A))
    (x y : X) : sigmaPrime σ x y = (σ.1 y x).val := (rfl)
/-- Generator assignment `τ_σ(e_x) = ⟨ofAdd (σ' x), of x⟩` in `AssociatedSemidirect X A`. -/
def tauGen (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    AssociatedSemidirect X A :=
  ⟨Multiplicative.ofAdd (sigmaPrime σ x), SymRack.AssociatedGroup.of x⟩
@[simp] theorem tauGen_left (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    (tauGen σ x).left = Multiplicative.ofAdd (sigmaPrime σ x) := (rfl)
@[simp] theorem tauGen_right (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    (tauGen σ x).right = SymRack.AssociatedGroup.of x := (rfl)
theorem tauGen_mul_symm (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    tauGen σ x * tauGen σ (SymmetricRack.symm x) = 1 := by
  have h3 := ((mem_symRackTwoCocycle_trivialMod_iff σ.1).mp σ.2).2.2
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective (InvolutionHom.ext fun y ↦ ?_))
    (by simp [SymRack.AssociatedGroup.of_symm])
  simpa only [SemidirectProduct.mul_left, tauGen_left, tauGen_right, associatedGroupMulAut_apply,
    ← ofAdd_add, toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one, InvolutionHom.add_apply,
    InvolutionHom.zero_apply, associatedGroup_smul_apply, sigmaPrime_apply, AugTrivialMod.val_add,
    AugTrivialMod.val_zero] using congrArg AugTrivialMod.val (h3 y x)
theorem tauGen_symm_mul (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    tauGen σ (SymmetricRack.symm x) * tauGen σ x = 1 := by
  simpa only [SymmetricRack.symm_symm] using tauGen_mul_symm σ (SymmetricRack.symm x)
theorem tauGen_symm (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    tauGen σ (SymmetricRack.symm x) = (tauGen σ x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (tauGen_mul_symm σ x)
theorem tauGen_mul_act (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x y : X) :
    tauGen σ y * tauGen σ (y ◃ x) = tauGen σ x * tauGen σ y := by
  have h1 := ((mem_symRackTwoCocycle_trivialMod_iff σ.1).mp σ.2).1
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective (InvolutionHom.ext fun z ↦ ?_)) ?_
  · simpa only [SemidirectProduct.mul_left, tauGen_left, tauGen_right, associatedGroupMulAut_apply,
      ← ofAdd_add, toAdd_ofAdd, InvolutionHom.add_apply, associatedGroup_smul_apply,
      sigmaPrime_apply, AugTrivialMod.val_add] using congrArg AugTrivialMod.val (h1 z x y)
  · simp only [SemidirectProduct.mul_right, tauGen_right, SymRack.AssociatedGroup.of_act]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
theorem tauGen_commutator_rel (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A))
    (x y : X) : tauGen σ y * tauGen σ (y ◃ x) * (tauGen σ y)⁻¹ * (tauGen σ x)⁻¹ = 1 := by
  rw [tauGen_mul_act, mul_inv_cancel_right, mul_inv_cancel]
theorem tauGen_act (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x y : X) :
    tauGen σ (y ◃ x) = (tauGen σ y)⁻¹ * tauGen σ x * tauGen σ y := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, tauGen_mul_act]
/-- Group homomorphism `τ_σ : AssociatedGroup X →* AssociatedSemidirect X A` extending `tauGen σ`.
-/
def tauHom (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    SymRack.AssociatedGroup X →* AssociatedSemidirect X A :=
  SymRack.AssociatedGroup.lift (tauGen σ) (tauGen_act σ) (tauGen_symm σ)
theorem tauHom_def (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    tauHom σ = SymRack.AssociatedGroup.lift (tauGen σ) (tauGen_act σ) (tauGen_symm σ) := (rfl)
@[simp] theorem tauHom_of (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) (x : X) :
    tauHom σ (SymRack.AssociatedGroup.of x) = tauGen σ x := SymRack.AssociatedGroup.lift_of _ _ _ x
@[simp] theorem right_tauHom (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A))
    (g : SymRack.AssociatedGroup X) : (tauHom σ g).right = g :=
  DFunLike.congr_fun (by ext x; simp :
    SemidirectProduct.rightHom.comp (tauHom σ) = MonoidHom.id (SymRack.AssociatedGroup X)) g
/-- Reverse cocycle map `σ ↦ χ_σ` defined by projecting `tauHom σ` onto `InvolutionHom X A`. -/
def chiOfTwoCocycle (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    AssociatedGroupOneCocycle X A where
  val g := (tauHom σ g).left.toAdd
  property g h := by
    have hm := congrArg (fun p : AssociatedSemidirect X A ↦ p.left.toAdd) (map_mul (tauHom σ) g h)
    have hr : (tauHom σ g * tauHom σ h).left = Multiplicative.ofAdd ((tauHom σ g).left.toAdd) *
        associatedGroupMulAut X A (tauHom σ g).right
          (Multiplicative.ofAdd ((tauHom σ h).left.toAdd)) := by
      rw [SemidirectProduct.mul_left, ofAdd_toAdd, ofAdd_toAdd]
    rw [hr, right_tauHom, associatedGroupMulAut_apply, ← ofAdd_add, toAdd_ofAdd] at hm
    exact hm.trans (add_comm _ _)
@[simp] theorem chiOfTwoCocycle_of (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A))
    (x : X) : chiOfTwoCocycle σ (SymRack.AssociatedGroup.of x) = sigmaPrime σ x := by
  change (tauHom σ (SymRack.AssociatedGroup.of x)).left.toAdd = sigmaPrime σ x
  rw [tauHom_of, tauGen_left, toAdd_ofAdd]
private def sectionOfOneCocycle (f : AssociatedGroupOneCocycle X A) :
    SymRack.AssociatedGroup X →* AssociatedSemidirect X A where
  toFun g := ⟨Multiplicative.ofAdd (f g), g⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := SemidirectProduct.ext (by
    simp only [SemidirectProduct.mul_left, associatedGroupMulAut_apply, ← ofAdd_add,
      AssociatedGroupOneCocycle.map_mul, add_comm]) rfl
/-- Explicit coboundary formula `χ_π(g) = ṽ - g • ṽ` when `π = δ^1(v)`. -/
theorem chiOfTwoCocycle_eq_of_twoCoboundary
    (v : SymRackOneCochain X (SymRackAlgebra.TrivialMod X A)) (g : SymRack.AssociatedGroup X) :
    chiOfTwoCocycle
        (SymRackOneCochain.twoCoboundaryMap (X := X) (A := SymRackAlgebra.TrivialMod X A) v) g =
      (InvolutionHom.equivSymRackOneCochainTrivialMod X A).symm v -
        g • (InvolutionHom.equivSymRackOneCochainTrivialMod X A).symm v := by
  let v0 : InvolutionHom X A := (InvolutionHom.equivSymRackOneCochainTrivialMod X A).symm v
  let b : AssociatedGroupOneCocycle X A := AssociatedGroupOneCocycle.oneCoboundaryMap (-v0)
  let π := SymRackOneCochain.twoCoboundaryMap (X := X) (A := SymRackAlgebra.TrivialMod X A) v
  have hhom : tauHom π = sectionOfOneCocycle b := SymRack.AssociatedGroup.hom_ext fun x ↦ by
    have hx : sigmaPrime π x = b (SymRack.AssociatedGroup.of x) := InvolutionHom.ext fun y ↦ by
      have hπy : (π.1 y x).val = v0 y - v0 (x ◃ y) := by
        simpa only [π, AugTrivialMod.val_sub, v0,
          InvolutionHom.equivSymRackOneCochainTrivialMod_symm_apply] using
          congrArg AugTrivialMod.val (SymRackOneCochain.twoCoboundaryMap_trivialMod_apply v y x)
      rw [sigmaPrime_apply, hπy]
      simp only [b, AssociatedGroupOneCocycle.oneCoboundaryMap_apply, InvolutionHom.sub_apply,
        smul_neg, InvolutionHom.neg_apply, associatedGroup_smul_apply]; abel
    exact SemidirectProduct.ext (by
      simp only [tauHom_of, tauGen_left, sectionOfOneCocycle, MonoidHom.coe_mk, OneHom.coe_mk, hx])
      (by simp [sectionOfOneCocycle])
  have hleft := congrArg (fun p : AssociatedSemidirect X A ↦ p.left.toAdd)
    (DFunLike.congr_fun hhom g)
  change (tauHom π g).left.toAdd = v0 - g • v0
  have hb : (sectionOfOneCocycle b g).left.toAdd = b g := rfl
  rw [hleft, hb]; simp only [b, AssociatedGroupOneCocycle.oneCoboundaryMap_apply, smul_neg]; abel
theorem chiOfTwoCocycle_mem_oneCoboundary
    {π : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)}
    (hπ : π ∈ SymRackTwoCoboundary X (SymRackAlgebra.TrivialMod X A)) :
    chiOfTwoCocycle π ∈ AssociatedGroupOneCoboundary X A := by
  rw [mem_symRackTwoCoboundary_iff] at hπ; obtain ⟨v, rfl⟩ := hπ
  rw [mem_associatedGroupOneCoboundary_iff, isCoboundary₁_iff]
  refine ⟨-((InvolutionHom.equivSymRackOneCochainTrivialMod X A).symm v), fun g ↦ ?_⟩
  rw [chiOfTwoCocycle_eq_of_twoCoboundary, smul_neg]; abel
@[simp] theorem thetaLinearMap_chiOfTwoCocycle
    (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    thetaLinearMap X A (chiOfTwoCocycle σ) = σ :=
  Subtype.ext <| funext fun x ↦ funext fun y ↦ AugTrivialMod.ext <| by
    rw [thetaLinearMap_apply_val, chiOfTwoCocycle_of, sigmaPrime_apply]
@[simp] theorem chiOfTwoCocycle_thetaLinearMap (f : AssociatedGroupOneCocycle X A) :
    chiOfTwoCocycle (thetaLinearMap X A f) = f := by
  have hhom : tauHom (thetaLinearMap X A f) = sectionOfOneCocycle f :=
    SymRack.AssociatedGroup.hom_ext fun y ↦ SemidirectProduct.ext (by
      have hy : sigmaPrime (thetaLinearMap X A f) y = f (SymRack.AssociatedGroup.of y) :=
        InvolutionHom.ext fun x ↦ thetaLinearMap_apply_val f x y
      simp only [tauHom_of, tauGen_left, sectionOfOneCocycle, MonoidHom.coe_mk, OneHom.coe_mk, hy])
      (by simp [sectionOfOneCocycle])
  ext g x
  exact DFunLike.congr_fun
    (congrArg (fun p : AssociatedSemidirect X A ↦ p.left.toAdd) (DFunLike.congr_fun hhom g)) x
variable (X A) in
/-- Canonical `ℤ`-linear isomorphism `Z^1(G_X, InvolutionHom X A) ≃ₗ[ℤ] Z^2_{SR}(X, A)`. -/
def associatedGroupOneCocycleEquivSymRackTwoCocycle :
    AssociatedGroupOneCocycle X A ≃ₗ[ℤ] SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A) :=
  { thetaLinearMap X A with
    invFun := chiOfTwoCocycle, left_inv := chiOfTwoCocycle_thetaLinearMap
    right_inv := thetaLinearMap_chiOfTwoCocycle }
@[simp] theorem associatedGroupOneCocycleEquivSymRackTwoCocycle_apply
    (f : AssociatedGroupOneCocycle X A) :
    associatedGroupOneCocycleEquivSymRackTwoCocycle X A f = thetaLinearMap X A f := (rfl)
@[simp] theorem associatedGroupOneCocycleEquivSymRackTwoCocycle_symm_apply
    (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    (associatedGroupOneCocycleEquivSymRackTwoCocycle X A).symm σ = chiOfTwoCocycle σ := (rfl)
theorem thetaLinearMap_mem_twoCoboundary_iff (f : AssociatedGroupOneCocycle X A) :
    thetaLinearMap X A f ∈ SymRackTwoCoboundary X (SymRackAlgebra.TrivialMod X A) ↔
      f ∈ AssociatedGroupOneCoboundary X A :=
  ⟨fun h ↦ by simpa only [chiOfTwoCocycle_thetaLinearMap] using chiOfTwoCocycle_mem_oneCoboundary h,
    thetaLinearMap_mem_twoCoboundary⟩
variable (X A) in
/-- Universe-polymorphic `ℤ`-linear isomorphism between `H^2_{SR}((X, ρ_X), A)` with trivial
coefficients and `AssociatedGroupCohomology₁ X A`. -/
noncomputable def symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ :
    SymRackCohomology₂ X (SymRackAlgebra.TrivialMod X A) ≃ₗ[ℤ] AssociatedGroupCohomology₁ X A :=
  let quotEquiv := Submodule.Quotient.equiv (AssociatedGroupOneCoboundary X A)
    (SymRackTwoCoboundary X (SymRackAlgebra.TrivialMod X A))
    (associatedGroupOneCocycleEquivSymRackTwoCocycle X A) <| by
      ext σ; simp only [Submodule.mem_map]
      exact ⟨fun ⟨_, hf, hEq⟩ ↦ hEq ▸ thetaLinearMap_mem_twoCoboundary hf,
        fun hσ ↦ ⟨chiOfTwoCocycle σ, chiOfTwoCocycle_mem_oneCoboundary hσ,
          thetaLinearMap_chiOfTwoCocycle σ⟩⟩
  (SymRackCohomology₂.equivTwoCocycleQuot (X := X)
    (A := SymRackAlgebra.TrivialMod X A)).toIntLinearEquiv.trans quotEquiv.symm
variable (X A) in
/-- Forward `ℤ`-linear cohomology homomorphism `H^1 → H^2_{SR}` induced by `f ↦ [θ_f]`. -/
noncomputable def groupH1ToSymRackCohomology₂ :
    AssociatedGroupCohomology₁ X A →ₗ[ℤ] SymRackCohomology₂ X (SymRackAlgebra.TrivialMod X A) :=
  (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A).symm.toLinearMap
variable (X A) in
/-- Reverse `ℤ`-linear cohomology homomorphism `H^2_{SR} → H^1` induced by `σ ↦ [χ_σ]`. -/
noncomputable def symRackCohomology₂ToGroupH1 :
    SymRackCohomology₂ X (SymRackAlgebra.TrivialMod X A) →ₗ[ℤ] AssociatedGroupCohomology₁ X A :=
  (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A).toLinearMap
@[simp] theorem groupH1ToSymRackCohomology₂_mk (f : AssociatedGroupOneCocycle X A) :
    groupH1ToSymRackCohomology₂ X A (Submodule.Quotient.mk f) =
      SymRackCohomology₂.equivTwoCocycleQuot.symm
        (Submodule.Quotient.mk (thetaLinearMap X A f)) := (rfl)
@[simp] theorem symRackCohomology₂ToGroupH1_symm_mk
    (σ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A)) :
    symRackCohomology₂ToGroupH1 X A (Submodule.Quotient.mk
      ((SymRackCochain.kerDTwoEquivTwoCocycle (X := X)
        (A := SymRackAlgebra.TrivialMod X A)).symm σ)) =
      Submodule.Quotient.mk (chiOfTwoCocycle σ) := by
  apply (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A).symm.injective
  rw [← SymRackCohomology₂.equivTwoCocycleQuot_symm_mk]
  change (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A).symm
    (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A _) =
    groupH1ToSymRackCohomology₂ X A (Submodule.Quotient.mk (chiOfTwoCocycle σ))
  rw [LinearEquiv.symm_apply_apply, groupH1ToSymRackCohomology₂_mk, thetaLinearMap_chiOfTwoCocycle]
end MainIsomorphism

section MainMathlibIsomorphism
/-- Additive isomorphism between `SymRackCohomology₂` with trivial coefficients and Mathlib's
`groupCohomology.H1 (Rep.ofDistribMulAction k (AssociatedGroup X) (InvolutionHom X A))`. -/
noncomputable def symRackCohomology₂TrivialEquivGroupH1OfScalar
    (k X A : Type u) [CommRing k] [SymmetricRack X] [AddCommGroup A] [Module k (InvolutionHom X A)]
    [SMulCommClass (SymRack.AssociatedGroup X) k (InvolutionHom X A)] :
    SymRackCohomology₂ X (SymRackAlgebra.TrivialMod X A) ≃+ groupCohomology.H1
      (Rep.ofDistribMulAction k (SymRack.AssociatedGroup X) (InvolutionHom X A)) :=
  (symRackCohomology₂TrivialLinearEquivAssociatedGroupCohomology₁ X A).toAddEquiv.trans
    (AssociatedGroupCohomology₁.equivGroupH1OfScalar k X A)
/-- Main universe-polymorphic additive isomorphism identifying `SymRackCohomology₂` with trivial
coefficients and Mathlib's `groupCohomology.H1` of `AssociatedGroup X` acting on
`InvolutionHom X A` over `ULift.{u} ℤ`. -/
noncomputable def symRackCohomology₂TrivialEquivGroupH1
    (X : Type u) [SymmetricRack X] (A : Type u) [AddCommGroup A] :
    SymRackCohomology₂ X (SymRackAlgebra.TrivialMod X A) ≃+ groupCohomology.H1
      (Rep.ofDistribMulAction (ULift.{u} ℤ) (SymRack.AssociatedGroup X) (InvolutionHom X A)) :=
  symRackCohomology₂TrivialEquivGroupH1OfScalar (ULift.{u} ℤ) X A
end MainMathlibIsomorphism

/-! ### Counterexample to Literal `SymRackHom` Coefficients and Non-Abelian Benchmark -/

section Counterexample
/-- Involutivity of negation `a ↦ -a` on an additive commutative group `A`. -/
theorem neg_involutive (A : Type v) [AddCommGroup A] : Function.Involutive (fun a : A ↦ -a) :=
  neg_neg
/-- Literal coefficient group of symmetric rack homomorphisms from `X` into `A` with trivial rack
operation and involution `a ↦ -a`. -/
structure LiteralSymRackHomCoeff (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] where
  /-- Underlying symmetric rack homomorphism into `SymQuandle.TrivialWith`. -/
  hom : Quandle.SymRackHom X (Quandle.SymQuandle.TrivialWith (fun a : A ↦ -a) (neg_involutive A))
namespace LiteralSymRackHomCoeff
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A]
instance instFunLike : FunLike (LiteralSymRackHomCoeff X A) X A :=
  { coe := fun f x ↦ (f.hom x).val,
    coe_injective := fun _ _ h ↦
      congrArg mk (SymRackHom.ext fun x ↦ SymQuandle.TrivialWith.ext (congrFun h x)) }
@[ext] theorem ext {f g : LiteralSymRackHomCoeff X A} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem map_act_eq (f : LiteralSymRackHomCoeff X A) (x z : X) : f (x ◃ z) = f z := by
  change (f.hom (x ◃ z)).val = (f.hom z).val; rw [SymRackHom.map_act, SymQuandle.TrivialWith.act_eq]
@[simp] theorem map_symm (f : LiteralSymRackHomCoeff X A) (x : X) :
    f (SymmetricRack.symm x) = -f x := by
  change (f.hom (SymmetricRack.symm x)).val = -(f.hom x).val
  rw [SymRackHom.map_symm, SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal]
instance instZero : Zero (LiteralSymRackHomCoeff X A) :=
  ⟨⟨⟨fun _ ↦ SymQuandle.TrivialWith.ofVal 0, fun {_ _} ↦ rfl⟩,
    fun _ ↦ SymQuandle.TrivialWith.ext neg_zero.symm⟩⟩
instance instAdd : Add (LiteralSymRackHomCoeff X A) :=
  ⟨fun f g ↦ ⟨⟨fun x ↦ SymQuandle.TrivialWith.ofVal (f x + g x),
      fun {_ _} ↦ SymQuandle.TrivialWith.ext (by simp)⟩, fun x ↦ SymQuandle.TrivialWith.ext (by
        simp only [SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal, map_symm]
        abel)⟩⟩
instance instNeg : Neg (LiteralSymRackHomCoeff X A) :=
  ⟨fun f ↦ ⟨⟨fun x ↦ SymQuandle.TrivialWith.ofVal (-f x),
      fun {_ _} ↦ SymQuandle.TrivialWith.ext (by simp)⟩, fun _ ↦ SymQuandle.TrivialWith.ext (by
        simp only [SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal, map_symm,
          neg_neg])⟩⟩
instance instSub : Sub (LiteralSymRackHomCoeff X A) :=
  ⟨fun f g ↦ ⟨⟨fun x ↦ SymQuandle.TrivialWith.ofVal (f x - g x),
      fun {_ _} ↦ SymQuandle.TrivialWith.ext (by simp)⟩, fun x ↦ SymQuandle.TrivialWith.ext (by
        simp only [SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal, map_symm]
        abel)⟩⟩
instance instSMulNat : SMul ℕ (LiteralSymRackHomCoeff X A) :=
  ⟨fun n f ↦ ⟨⟨fun x ↦ SymQuandle.TrivialWith.ofVal (n • f x),
      fun {_ _} ↦ SymQuandle.TrivialWith.ext (by simp)⟩, fun x ↦ SymQuandle.TrivialWith.ext (by
        simp only [SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal, map_symm,
          smul_neg])⟩⟩
instance instSMulInt : SMul ℤ (LiteralSymRackHomCoeff X A) :=
  ⟨fun n f ↦ ⟨⟨fun x ↦ SymQuandle.TrivialWith.ofVal (n • f x),
      fun {_ _} ↦ SymQuandle.TrivialWith.ext (by simp)⟩, fun x ↦ SymQuandle.TrivialWith.ext (by
        simp only [SymQuandle.TrivialWith.symm_eq, SymQuandle.TrivialWith.val_ofVal, map_symm,
          smul_neg])⟩⟩
@[simp] theorem zero_apply (x : X) : (0 : LiteralSymRackHomCoeff X A) x = 0 := (rfl)
@[simp] theorem add_apply (f g : LiteralSymRackHomCoeff X A) (x : X) :
    (f + g) x = f x + g x := (rfl)
@[simp] theorem neg_apply (f : LiteralSymRackHomCoeff X A) (x : X) : (-f) x = -f x := (rfl)
@[simp] theorem sub_apply (f g : LiteralSymRackHomCoeff X A) (x : X) :
    (f - g) x = f x - g x := (rfl)
@[simp] theorem nsmul_apply (n : ℕ) (f : LiteralSymRackHomCoeff X A) (x : X) :
    (n • f) x = n • f x := (rfl)
@[simp] theorem zsmul_apply (n : ℤ) (f : LiteralSymRackHomCoeff X A) (x : X) :
    (n • f) x = n • f x := (rfl)
instance instAddCommGroup : AddCommGroup (LiteralSymRackHomCoeff X A) :=
  DFunLike.coe_injective.addCommGroup _ (funext zero_apply) (fun _ _ ↦ funext (add_apply _ _))
    (fun _ ↦ funext (neg_apply _)) (fun _ _ ↦ funext (sub_apply _ _))
    (fun _ _ ↦ funext (nsmul_apply _ _)) (fun _ _ ↦ funext (zsmul_apply _ _))
/-- Trivial `AssociatedGroup X`-action `(e_x · f)(z) = f(x ◃ z) = f(z)` on `LiteralSymRackHomCoeff`.
-/
instance instDistribMulActionAssociatedGroup :
    DistribMulAction (SymRack.AssociatedGroup X) (LiteralSymRackHomCoeff X A) where
  smul _ f := f; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := rfl; smul_add _ _ _ := rfl
@[simp] theorem associatedGroup_smul_eq (g : SymRack.AssociatedGroup X)
    (f : LiteralSymRackHomCoeff X A) : g • f = f := (rfl)
theorem associatedGroup_of_smul_apply (x : X) (f : LiteralSymRackHomCoeff X A) (z : X) :
    (SymRack.AssociatedGroup.of x • f) z = f (x ◃ z) := (map_act_eq f x z).symm
end LiteralSymRackHomCoeff

private theorem perm_fin3_conj_inv :
    ∀ g : Equiv.Perm (Fin 3), ∃ h : Equiv.Perm (Fin 3), h * g * h⁻¹ = g⁻¹ := by decide
/-- On `Quandle.Conj (Equiv.Perm (Fin 3))` with `ZMod 3`, `LiteralSymRackHomCoeff` is trivial. -/
theorem subsingleton_literalSymRackHomCoeff_conjPermFin3_zmod3 :
    Subsingleton (LiteralSymRackHomCoeff (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)) := by
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  suffices h0 : ∀ f : LiteralSymRackHomCoeff (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3),
      f = 0 by rw [h0 f₁, h0 f₂]
  intro f; ext g; obtain ⟨h, hh⟩ := perm_fin3_conj_inv g
  have hact : ((h : Quandle.Conj (Equiv.Perm (Fin 3))) ◃ g) = SymmetricRack.symm g := by
    rw [Quandle.conj_act_eq_conj, Quandle.conj_symm_eq]; exact hh
  have hneg : f g = -f g := (LiteralSymRackHomCoeff.map_act_eq f h g).symm.trans
    ((congrArg f hact).trans (LiteralSymRackHomCoeff.map_symm f g))
  exact ((by decide : ∀ a : ZMod 3, a = -a → a = 0) (f g) hneg).trans
    (LiteralSymRackHomCoeff.zero_apply g).symm
/-- With literal `SymRackHom` coefficients, `H^1(AssociatedGroup (Conj S_3), Hom(Conj S_3, ZMod 3))`
is a subsingleton. -/
theorem subsingleton_literalSymRackHom_groupH1_conjPermFin3_zmod3 :
    Subsingleton (groupCohomology.H1 (Rep.ofDistribMulAction ℤ
      (SymRack.AssociatedGroup (Quandle.Conj (Equiv.Perm (Fin 3))))
      (LiteralSymRackHomCoeff (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)))) :=
  ⟨fun x y ↦ groupCohomology.H1_induction_on x fun c₁ ↦ groupCohomology.H1_induction_on y fun c₂ ↦
    congrArg (groupCohomology.H1π _) (groupCohomology.cocycles₁_ext fun g ↦
      subsingleton_literalSymRackHomCoeff_conjPermFin3_zmod3.elim (c₁ g) (c₂ g))⟩
private def rot3 : Equiv.Perm (Fin 3) := finRotate 3
private def conjS3CocycleRaw (x y : Equiv.Perm (Fin 3)) : ZMod 3 :=
  (if y = rot3 then 1 else if y = rot3⁻¹ then -1
    else if y = rot3 * Equiv.swap 1 2 * rot3⁻¹ then 1
    else if y = rot3⁻¹ * Equiv.swap 1 2 * rot3 then 2 else 0) *
  (if x = rot3 then 1 else if x = rot3⁻¹ then -1 else 0)
private theorem conjS3CocycleRaw_eq1 : ∀ x y z : Equiv.Perm (Fin 3),
    conjS3CocycleRaw x z + conjS3CocycleRaw (z * x * z⁻¹) (z * y * z⁻¹) =
      conjS3CocycleRaw x y + conjS3CocycleRaw (y * x * y⁻¹) z := by decide
private theorem conjS3CocycleRaw_eq2 :
    ∀ x y : Equiv.Perm (Fin 3), conjS3CocycleRaw x y + conjS3CocycleRaw x⁻¹ y = 0 := by decide
private theorem conjS3CocycleRaw_eq3 : ∀ x y : Equiv.Perm (Fin 3),
    conjS3CocycleRaw x y + conjS3CocycleRaw (y * x * y⁻¹) y⁻¹ = 0 := by decide
private theorem conjS3CocycleRaw_rot3_ne_zero : conjS3CocycleRaw rot3 rot3 ≠ 0 := by decide
/-- On `Quandle.Conj (Equiv.Perm (Fin 3))` with trivial `ZMod 3` coefficients, `SymRackCohomology₂`
is nontrivial. -/
theorem nontrivial_symRackCohomology₂_conjPermFin3_zmod3 :
    Nontrivial (SymRackCohomology₂ (Quandle.Conj (Equiv.Perm (Fin 3)))
      (SymRackAlgebra.TrivialMod (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3))) := by
  let X0 := Quandle.Conj (Equiv.Perm (Fin 3))
  let κ : X0 → X0 → SymRackAlgebra.TrivialMod X0 (ZMod 3) :=
    fun x y ↦ SymRackAlgebra.TrivialMod.ofVal (conjS3CocycleRaw x y)
  have hκ : κ ∈ SymRackTwoCocycle X0 (SymRackAlgebra.TrivialMod X0 (ZMod 3)) :=
    (mem_symRackTwoCocycle_trivialMod_iff κ).mpr
      ⟨fun x y z ↦ AugTrivialMod.ext (conjS3CocycleRaw_eq1 x y z),
        fun x y ↦ AugTrivialMod.ext (conjS3CocycleRaw_eq2 x y),
        fun x y ↦ AugTrivialMod.ext (conjS3CocycleRaw_eq3 x y)⟩
  let q : _ ⧸ SymRackTwoCoboundary X0 (SymRackAlgebra.TrivialMod X0 (ZMod 3)) :=
    Submodule.Quotient.mk ⟨κ, hκ⟩
  have hq : q ≠ 0 := fun h0 ↦ by
    rw [Submodule.Quotient.mk_eq_zero, mem_symRackTwoCoboundary_trivialMod_iff] at h0
    obtain ⟨v, _, hv⟩ := h0
    have hdiag := congrArg AugTrivialMod.val (hv (rot3 : X0) (rot3 : X0))
    rw [Quandle.fix, sub_self, AugTrivialMod.val_zero] at hdiag
    exact conjS3CocycleRaw_rot3_ne_zero hdiag.symm
  exact ⟨⟨0, SymRackCohomology₂.equivTwoCocycleQuot.symm q, fun h ↦ hq (by
    simpa only [map_zero, AddEquiv.apply_symm_apply] using
      congrArg SymRackCohomology₂.equivTwoCocycleQuot h.symm)⟩⟩
/-- Non-abelian, non-involutory `[Nontrivial]` benchmark for `groupCohomology.H1` with coefficients
in `InvolutionHom (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)`. -/
theorem nontrivial_involutionHom_groupH1_conjPermFin3_zmod3 :
    Nontrivial (groupCohomology.H1 (Rep.ofDistribMulAction ℤ
      (SymRack.AssociatedGroup (Quandle.Conj (Equiv.Perm (Fin 3))))
      (InvolutionHom (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)))) := by
  have : Nontrivial (SymRackCohomology₂ (Quandle.Conj (Equiv.Perm (Fin 3)))
      (SymRackAlgebra.TrivialMod (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3))) :=
    nontrivial_symRackCohomology₂_conjPermFin3_zmod3
  exact (symRackCohomology₂TrivialEquivGroupH1OfScalar ℤ
    (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)).symm.surjective.nontrivial
/-- Counterexample refuting the literal `SymRackHom` coefficient formulation on `Conj S_3` over
`ZMod 3`. -/
theorem not_nonempty_literalSymRackHom_addEquiv :
    IsEmpty (SymRackCohomology₂ (Quandle.Conj (Equiv.Perm (Fin 3)))
        (SymRackAlgebra.TrivialMod (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)) ≃+
      groupCohomology.H1 (Rep.ofDistribMulAction ℤ
        (SymRack.AssociatedGroup (Quandle.Conj (Equiv.Perm (Fin 3))))
        (LiteralSymRackHomCoeff (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := nontrivial_symRackCohomology₂_conjPermFin3_zmod3
  have : Subsingleton (groupCohomology.H1 (Rep.ofDistribMulAction ℤ
      (SymRack.AssociatedGroup (Quandle.Conj (Equiv.Perm (Fin 3))))
      (LiteralSymRackHomCoeff (Quandle.Conj (Equiv.Perm (Fin 3))) (ZMod 3)))) :=
    subsingleton_literalSymRackHom_groupH1_conjPermFin3_zmod3
  exact hab (e.injective (Subsingleton.elim (e a) (e b)))
end Counterexample
end Papers.arxiv_2401_14143
