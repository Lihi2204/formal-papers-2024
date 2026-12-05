module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import PaperLib.Algebra.NonAssoc.MockLie
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Anti-Leibniz Algebras, Bimodules, and Matched Pairs

This module formalizes Subsections 2.1 through 2.4 of Bo Hou and Zhanpeng Cui, *Quasi-triangular,
triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation*
(`arXiv:2412.20028`), under standard Lean axioms: anti-Leibniz rings and algebras, mock-Lie and
right anti-Leibniz bridges, low-dimensional models and the two-dimensional characteristic-zero
classification, bimodules, semi-direct products, dual and coregular actions, matched pairs, crossed
products, and dual-space matched pair criteria.

## Main declarations

- `IsAntiLeibniz`, `AntiLeibnizRing`, `AntiLeibnizAlgebra`, `RightAntiLeibnizRing`,
  `RightAntiLeibnizAlgebra`, `isAntiLeibniz_of_isMockLieAlg`, `isRightAntiLeibniz_of_isMockLieAlg`,
  `isMockLieAlg_iff_comm_and_isAntiLeibniz`, `AntiLeibnizSubalgebra`, `AntiLeibnizHom`,
  `AntiLeibnizEquiv`, `BilAlg`.
- `Lambda21`, `Lambda22`, `lambda22EquivLambda21`, `AntiLeibniz3D`, `mul_comm_of_finrank_eq_two`,
  `nonempty_antiLeibnizEquiv_lambda21_of_finrank_eq_two`, `two_dim_classification`.
- `IsAntiLeibnizBimodule`, `BimoduleHom`, `BimoduleEquiv`, `leftMul`, `rightMul`, `SemiDirectProd`,
  `isAntiLeibniz_semiDirectProd_iff`, `dualAct`, `instDualBimodule`, `coregLeft`, `coregRight`,
  `instCoregularBimodule`.
- `IsMatchedPair`, `CrossedProd`, `isAntiLeibniz_crossedProd_iff`, `DualSpaceAlg`, `coregLeftDual`,
  `rightActDual`, `coregRightDual`, `coadjLeft`, `coadjRight`, `isMatchedPair_dualSpaceAlg_iff`.

## Source correspondence

- `\label{def:anti}`, `\label{ex:ant-alg}` (`antLeib.tex`, lines 250–301): `IsAntiLeibniz`,
  `AntiLeibnizRing`, `AntiLeibnizAlgebra`, `mul_mul_comm_left`, `isAntiLeibniz_of_isMockLieAlg`,
  `isMockLieAlg_iff_comm_and_isAntiLeibniz`, `RightAntiLeibnizRing`,
  `isRightAntiLeibniz_mulOpposite_iff`, `Lambda21`, `Lambda22`, `lambda22EquivLambda21`,
  `AntiLeibniz3D`, `two_dim_classification`.
- `\label{def:anti-mod}`, `\label{pro:rep}` (`antLeib.tex`, lines 303–367):
  `IsAntiLeibnizBimodule`, `SemiDirectProd`, `isAntiLeibniz_semiDirectProd_iff`, `dualAct`,
  `instDualBimodule`, `coregLeft`, `coregRight`, `instCoregularBimodule`.
- `\label{def:mat-pair}`, `\label{cor:rep-dir}` (`antLeib.tex`,
  lines 369–526): `IsMatchedPair`, `CrossedProd`, `isAntiLeibniz_crossedProd_iff`, `DualSpaceAlg`,
  `coadjLeft`, `coadjRight`, `isMatchedPair_dualSpaceAlg_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2412_20028

/-! ### Anti-Leibniz rings, algebras, mock-Lie and right anti-Leibniz bridges, and morphisms -/

/-- Predicate that a non-unital non-associative ring satisfies $x(yz) + (xy)z + y(xz) = 0$. -/
class IsAntiLeibniz (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- The left anti-Leibniz identity $x(yz) + (xy)z + y(xz) = 0$. -/
  anti_leibniz (x y z : A) : x * (y * z) + (x * y) * z + y * (x * z) = 0

/-- Definitional unfolding of `IsAntiLeibniz`. -/
theorem isAntiLeibniz_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsAntiLeibniz A ↔ ∀ x y z : A, x * (y * z) + (x * y) * z + y * (x * z) = 0 :=
  ⟨fun h ↦ h.anti_leibniz, fun h ↦ ⟨h⟩⟩

/-- Equational characterization of `IsAntiLeibniz`. -/
@[simp, grind =] theorem isAntiLeibniz_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsAntiLeibniz A ↔ ∀ x y z : A, x * (y * z) + (x * y) * z + y * (x * z) = 0 :=
  isAntiLeibniz_def A

/-- A left anti-Leibniz ring is a non-unital non-associative ring satisfying `IsAntiLeibniz`. -/
class AntiLeibnizRing (A : Type*) extends NonUnitalNonAssocRing A, IsAntiLeibniz A
/-- An anti-Leibniz algebra over $R$ is a left anti-Leibniz ring with $R$-bilinear product. -/
class AntiLeibnizAlgebra (R A : Type*) [CommRing R] [AntiLeibnizRing A] extends
    Module R A, IsScalarTower R A A, SMulCommClass R A A

/-- The left anti-Leibniz identity in any `AntiLeibnizRing`. -/
theorem anti_leibniz {A : Type*} [AntiLeibnizRing A] (x y z : A) :
    x * (y * z) + (x * y) * z + y * (x * z) = 0 := IsAntiLeibniz.anti_leibniz x y z

/-- In any anti-Leibniz ring, left factors commute inside a right product: $(xy)z = (yx)z$. -/
theorem mul_mul_comm_left {A : Type*} [NonUnitalNonAssocRing A] [IsAntiLeibniz A] (x y z : A) :
    (x * y) * z = (y * x) * z := by
  have h1 := IsAntiLeibniz.anti_leibniz x y z; have h2 := IsAntiLeibniz.anti_leibniz y x z
  have hsub : (x * (y * z) + (x * y) * z + y * (x * z)) -
      (y * (x * z) + (y * x) * z + x * (y * z)) = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp (by abel_nf at hsub ⊢; exact hsub)

/-- Direct product of two `IsAntiLeibniz` rings satisfies `IsAntiLeibniz`. -/
instance instIsAntiLeibnizProd {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    [IsAntiLeibniz A] [IsAntiLeibniz B] : IsAntiLeibniz (A × B) where
  anti_leibniz x y z := Prod.ext (IsAntiLeibniz.anti_leibniz x.1 y.1 z.1)
    (IsAntiLeibniz.anti_leibniz x.2 y.2 z.2)

/-- Direct product of two anti-Leibniz rings is an anti-Leibniz ring. -/
instance instAntiLeibnizRingProd {A B : Type*} [AntiLeibnizRing A] [AntiLeibnizRing B] :
    AntiLeibnizRing (A × B) := { anti_leibniz := IsAntiLeibniz.anti_leibniz }

/-- Direct product of two anti-Leibniz algebras over $R$ is an anti-Leibniz algebra over $R$. -/
instance instAntiLeibnizAlgebraProd {R A B : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizRing B] [AntiLeibnizAlgebra R A] [AntiLeibnizAlgebra R B] :
    AntiLeibnizAlgebra R (A × B) where

section MulMaps
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Bilinear multiplication map $A \to_R A \to_R A$. -/
def mulBil : A →ₗ[R] A →ₗ[R] A := LinearMap.mul R A
/-- Left multiplication operator $\mathbf{l}_A : A \to_R \mathrm{End}_R(A)$. -/
def leftMul : A →ₗ[R] Module.End R A := LinearMap.mul R A
/-- Right multiplication operator $\mathbf{r}_A : A \to_R \mathrm{End}_R(A)$. -/
def rightMul : A →ₗ[R] Module.End R A := (LinearMap.mul R A).flip
variable {R A}
/-- Evaluation of `mulBil`. -/
@[simp, grind =] theorem mulBil_apply (x y : A) : mulBil R A x y = x * y := rfl
/-- Evaluation of `leftMul`. -/
@[simp, grind =] theorem leftMul_apply (a₁ a₂ : A) : leftMul R A a₁ a₂ = a₁ * a₂ := rfl
/-- Evaluation of `rightMul`. -/
@[simp, grind =] theorem rightMul_apply (a₁ a₂ : A) : rightMul R A a₁ a₂ = a₂ * a₁ := rfl
end MulMaps

/-- Predicate that a bilinear map $m : V \to_R V \to_R V$ satisfies the anti-Leibniz identity. -/
class IsAntiLeibnizMul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (m : V →ₗ[R] V →ₗ[R] V) : Prop where
  /-- Left anti-Leibniz identity for $m$. -/
  anti_leibniz (x y z : V) : m x (m y z) + m (m x y) z + m y (m x z) = 0

/-- An $R$-module $V$ equipped with the non-unital algebra structure defined by an $R$-bilinear
multiplication map $m : V \to_R V \to_R V$. -/
def BilAlg {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (_m : V →ₗ[R] V →ₗ[R] V) : Type _ := V

namespace BilAlg
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {m : V →ₗ[R] V →ₗ[R] V}
/-- Additive group structure on `BilAlg m`. -/
instance instAddCommGroup : AddCommGroup (BilAlg m) := inferInstanceAs (AddCommGroup V)
/-- Module structure over $R$ on `BilAlg m`. -/
instance instModule : Module R (BilAlg m) := inferInstanceAs (Module R V)
/-- Non-unital non-associative ring structure on `BilAlg m`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilAlg m) where
  toAddCommGroup := instAddCommGroup
  mul x y := m x y
  left_distrib x y z := (m x).map_add y z
  right_distrib x y z := LinearMap.congr_fun (m.map_add x y) z
  zero_mul x := LinearMap.congr_fun m.map_zero x
  mul_zero x := (m x).map_zero
/-- Scalar tower compatibility on `BilAlg m`. -/
instance instIsScalarTower : IsScalarTower R (BilAlg m) (BilAlg m) where
  smul_assoc c x y := LinearMap.congr_fun (m.map_smul c x) y
/-- Scalar commutativity compatibility on `BilAlg m`. -/
instance instSMulCommClass : SMulCommClass R (BilAlg m) (BilAlg m) where
  smul_comm c x y := ((m x).map_smul c y).symm
/-- `IsAntiLeibniz` characterization for `BilAlg m`. -/
theorem isAntiLeibniz_iff_mul : IsAntiLeibniz (BilAlg m) ↔ IsAntiLeibnizMul m :=
  ⟨fun h ↦ ⟨h.anti_leibniz⟩, fun h ↦ ⟨h.anti_leibniz⟩⟩
/-- Anti-Leibniz ring instance on `BilAlg m`. -/
instance instAntiLeibnizRing [h : IsAntiLeibnizMul m] : AntiLeibnizRing (BilAlg m) :=
  { anti_leibniz := h.anti_leibniz }
/-- Anti-Leibniz algebra instance on `BilAlg m`. -/
instance instAntiLeibnizAlgebra [IsAntiLeibnizMul m] : AntiLeibnizAlgebra R (BilAlg m) where
/-- Module finiteness of `BilAlg m`. -/
instance instModuleFinite [Module.Finite R V] : Module.Finite R (BilAlg m) :=
  inferInstanceAs (Module.Finite R V)
/-- Module freeness of `BilAlg m`. -/
instance instModuleFree [Module.Free R V] : Module.Free R (BilAlg m) :=
  inferInstanceAs (Module.Free R V)
/-- Module reflexivity of `BilAlg m`. -/
instance instIsReflexive [Module.IsReflexive R V] : Module.IsReflexive R (BilAlg m) :=
  inferInstanceAs (Module.IsReflexive R V)
/-- Canonical $R$-linear equivalence `BilAlg m ≃ₗ[R] V`. -/
def toVal (m : V →ₗ[R] V →ₗ[R] V) : BilAlg m ≃ₗ[R] V := LinearEquiv.refl R V
/-- Canonical $R$-linear constructor `V ≃ₗ[R] BilAlg m`. -/
def ofVal (m : V →ₗ[R] V →ₗ[R] V) : V ≃ₗ[R] BilAlg m := LinearEquiv.refl R V
/-- Multiplicativity of `BilAlg.toVal` with respect to `m`. -/
@[simp, grind =] theorem toVal_mul (x y : BilAlg m) :
    toVal m (x * y) = m (toVal m x) (toVal m y) := rfl
/-- Left inverse law `toVal (ofVal v) = v` for `BilAlg`. -/
@[simp, grind =] theorem toVal_ofVal (v : V) : toVal m (ofVal m v) = v := rfl
/-- Right inverse law `ofVal (toVal x) = x` for `BilAlg`. -/
@[simp, grind =] theorem ofVal_toVal (x : BilAlg m) : ofVal m (toVal m x) = x := rfl
end BilAlg

/-- Predicate that a non-unital non-associative ring satisfies $x(yz) + (xy)z + (xz)y = 0$. -/
class IsRightAntiLeibniz (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- The right anti-Leibniz identity $x(yz) + (xy)z + (xz)y = 0$. -/
  right_anti_leibniz (x y z : A) : x * (y * z) + (x * y) * z + (x * z) * y = 0

/-- A right anti-Leibniz ring is a non-unital non-associative ring satisfying
`IsRightAntiLeibniz`. -/
class RightAntiLeibnizRing (A : Type*) extends NonUnitalNonAssocRing A, IsRightAntiLeibniz A
/-- A right anti-Leibniz algebra over $R$ is a right anti-Leibniz ring with $R$-bilinear product. -/
class RightAntiLeibnizAlgebra (R A : Type*) [CommRing R] [RightAntiLeibnizRing A] extends
    Module R A, IsScalarTower R A A, SMulCommClass R A A

/-- $A$ is left anti-Leibniz if and only if $A^{\mathrm{op}}$ is right anti-Leibniz. -/
theorem isRightAntiLeibniz_mulOpposite_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsRightAntiLeibniz Aᵐᵒᵖ ↔ IsAntiLeibniz A := by
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  · have hop := congrArg MulOpposite.unop
      (h.right_anti_leibniz (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x))
    simpa only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_zero, add_assoc, add_left_comm, add_comm] using hop
  · refine MulOpposite.unop_injective ?_
    simpa only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_zero,
      add_assoc, add_left_comm, add_comm] using h.anti_leibniz z.unop y.unop x.unop

/-- If $A$ is left anti-Leibniz, then $A^{\mathrm{op}}$ is right anti-Leibniz. -/
instance instIsRightAntiLeibnizMulOpposite {A : Type*} [NonUnitalNonAssocRing A]
    [IsAntiLeibniz A] : IsRightAntiLeibniz Aᵐᵒᵖ :=
  (isRightAntiLeibniz_mulOpposite_iff A).mpr inferInstance

/-- Rewritten left anti-Leibniz form $v_1(v_2 v_3) + (v_1 v_2)v_3 + v_2(v_1 v_3) = 0$ of the
Jacobi identity in any `NonAssocAlg.IsMockLieAlg`. -/
theorem isMockLieAlg_anti_leibniz_left {V : Type*} [NonUnitalNonAssocRing V]
    (h : NonAssocAlg.IsMockLieAlg V) (v₁ v₂ v₃ : V) :
    v₁ * (v₂ * v₃) + (v₁ * v₂) * v₃ + v₂ * (v₁ * v₃) = 0 := by
  have hj := h.jacobi_right v₁ v₂ v₃
  rw [h.mul_comm v₃ v₁, h.mul_comm v₃ (v₁ * v₂)] at hj
  simpa [add_assoc, add_left_comm, add_comm] using hj

/-- Rewritten right anti-Leibniz form $v_1(v_2 v_3) + (v_1 v_2)v_3 + (v_1 v_3)v_2 = 0$ of the
Jacobi identity in any `NonAssocAlg.IsMockLieAlg`. -/
theorem isMockLieAlg_anti_leibniz_right {V : Type*} [NonUnitalNonAssocRing V]
    (h : NonAssocAlg.IsMockLieAlg V) (v₁ v₂ v₃ : V) :
    v₁ * (v₂ * v₃) + (v₁ * v₂) * v₃ + (v₁ * v₃) * v₂ = 0 := by
  rw [h.mul_comm (v₁ * v₃) v₂]
  exact isMockLieAlg_anti_leibniz_left h v₁ v₂ v₃

/-- Every mock-Lie algebra (`NonAssocAlg.IsMockLieAlg`) is left anti-Leibniz. -/
theorem isAntiLeibniz_of_isMockLieAlg {V : Type*} [NonUnitalNonAssocRing V]
    (h : NonAssocAlg.IsMockLieAlg V) : IsAntiLeibniz V :=
  ⟨isMockLieAlg_anti_leibniz_left h⟩

/-- Every mock-Lie algebra (`NonAssocAlg.IsMockLieAlg`) is right anti-Leibniz. -/
theorem isRightAntiLeibniz_of_isMockLieAlg {V : Type*} [NonUnitalNonAssocRing V]
    (h : NonAssocAlg.IsMockLieAlg V) : IsRightAntiLeibniz V :=
  ⟨isMockLieAlg_anti_leibniz_right h⟩

/-- A non-unital non-associative ring is mock-Lie (`NonAssocAlg.IsMockLieAlg`) iff it is
commutative and left anti-Leibniz. -/
theorem isMockLieAlg_iff_comm_and_isAntiLeibniz (V : Type*) [NonUnitalNonAssocRing V] :
    NonAssocAlg.IsMockLieAlg V ↔ NonAssocAlg.IsCommutativeMul V ∧ IsAntiLeibniz V := by
  refine ⟨fun h ↦ ⟨h.1, isAntiLeibniz_of_isMockLieAlg h⟩, fun ⟨hcomm, hanti⟩ ↦ ⟨hcomm, ?_⟩⟩
  intro x y z
  have h := hanti.anti_leibniz x y z
  rw [hcomm.mul_comm x (y * z), hcomm.mul_comm x z, hcomm.mul_comm y (z * x)] at h
  simpa [NonAssocAlg.algJacobian_apply, add_assoc, add_left_comm, add_comm] using h

/-- A non-unital non-associative ring is mock-Lie (`NonAssocAlg.IsMockLieAlg`) iff it is
commutative and right anti-Leibniz. -/
theorem isMockLieAlg_iff_comm_and_isRightAntiLeibniz (V : Type*) [NonUnitalNonAssocRing V] :
    NonAssocAlg.IsMockLieAlg V ↔ NonAssocAlg.IsCommutativeMul V ∧ IsRightAntiLeibniz V := by
  refine ⟨fun h ↦ ⟨h.1, isRightAntiLeibniz_of_isMockLieAlg h⟩, fun ⟨hcomm, hanti⟩ ↦ ⟨hcomm, ?_⟩⟩
  intro x y z
  have h := hanti.right_anti_leibniz x y z
  rw [hcomm.mul_comm x (y * z), hcomm.mul_comm x z] at h
  simpa [NonAssocAlg.algJacobian_apply, add_assoc, add_left_comm, add_comm] using h

/-- Subalgebra of an anti-Leibniz algebra over $R$, realized as `NonUnitalSubalgebra R A`. -/
abbrev AntiLeibnizSubalgebra (R A : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] := NonUnitalSubalgebra R A

/-- Induced `IsAntiLeibniz` instance on a `NonUnitalSubalgebra` of an anti-Leibniz algebra. -/
instance instIsAntiLeibnizSubalgebra {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] (S : NonUnitalSubalgebra R A) : IsAntiLeibniz S where
  anti_leibniz a b c := Subtype.ext (anti_leibniz a.1 b.1 c.1)

/-- Homomorphism of anti-Leibniz algebras over $R$, realized as `A →ₙₐ[R] B`. -/
abbrev AntiLeibnizHom (R A B : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module R A] [Module R B] := A →ₙₐ[R] B

/-- Bundled $R$-linear isomorphism $e : A \simeq B$ preserving multiplication. -/
structure AntiLeibnizEquiv (R A B : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module R A] [Module R B] extends A ≃ₗ[R] B where
  /-- Multiplicativity $e(x * y) = e x * e y$. -/
  map_mul' (x y : A) : toFun (x * y) = toFun x * toFun y

namespace AntiLeibnizEquiv
variable {R A B C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [NonUnitalNonAssocRing C] [Module R A] [Module R B] [Module R C]
/-- Equivalence coercion for `AntiLeibnizEquiv`. -/
instance instEquivLike : EquivLike (AntiLeibnizEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)
/-- Linear equivalence class instance for `AntiLeibnizEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (AntiLeibnizEquiv R A B) R A B where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
/-- Extensionality for `AntiLeibnizEquiv`. -/
@[ext] theorem ext {e₁ e₂ : AntiLeibnizEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Multiplication preservation for `AntiLeibnizEquiv`. -/
@[simp, grind =] theorem map_mul (e : AntiLeibnizEquiv R A B) (x y : A) : e (x * y) = e x * e y :=
  e.map_mul' x y
/-- Inverse `AntiLeibnizEquiv`. -/
def symm (e : AntiLeibnizEquiv R A B) : AntiLeibnizEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective <|
    (e.toLinearEquiv.apply_symm_apply (x * y)).trans <|
      (congrArg₂ (· * ·) (e.toLinearEquiv.apply_symm_apply x).symm
        (e.toLinearEquiv.apply_symm_apply y).symm).trans
        (e.map_mul' (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)).symm
/-- Composition of `AntiLeibnizEquiv` isomorphisms. -/
def trans (e₁ : AntiLeibnizEquiv R A B) (e₂ : AntiLeibnizEquiv R B C) :
    AntiLeibnizEquiv R A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [e₁.map_mul, e₂.map_mul]
end AntiLeibnizEquiv

/-! ### Low-dimensional examples and the two-dimensional classification -/

/-- Bilinear multiplication $(x_1, x_2), (y_1, y_2) \mapsto (0, x_1 y_1)$ defining $\Lambda^2_1$. -/
def lambda21Bil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.1))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (add_mul _ _ _))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (mul_assoc _ _ _))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (mul_add _ _ _))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (mul_left_comm _ _ _))

/-- `lambda21Bil` satisfies the anti-Leibniz identity. -/
instance instIsAntiLeibnizMulLambda21 (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (lambda21Bil R) where
  anti_leibniz x y z := Prod.ext (by simp [lambda21Bil]) (by simp [lambda21Bil])

/-- The canonical $2$-dimensional commutative anti-Leibniz algebra $\Lambda^2_1$ over $R$. -/
abbrev Lambda21 (R : Type*) [CommRing R] : Type _ := BilAlg (lambda21Bil R)

namespace Lambda21
section ExplicitR
variable (R : Type*) [CommRing R]
/-- First standard basis vector $e_0 = (1, 0)$ of `Lambda21 R`. -/
def e₀ : Lambda21 R := BilAlg.ofVal (lambda21Bil R) (1, 0)
/-- Second standard basis vector $e_1 = (0, 1)$ of `Lambda21 R`. -/
def e₁ : Lambda21 R := BilAlg.ofVal (lambda21Bil R) (0, 1)
/-- Linear equivalence `(Fin 2 → R) ≃ₗ[R] Lambda21 R`. -/
def equivFun : (Fin 2 → R) ≃ₗ[R] Lambda21 R :=
  { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
    left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Standard $2$-element basis $\{e_0, e_1\}$ of `Lambda21 R`. -/
noncomputable def basis : Module.Basis (Fin 2) R (Lambda21 R) :=
  (Pi.basisFun R (Fin 2)).map (equivFun R)
end ExplicitR
section ImplicitR
variable {R : Type*} [CommRing R]
/-- First coordinate of $e_0$ in `Lambda21 R`. -/
@[simp, grind =] theorem e₀_fst : (e₀ R).1 = 1 := rfl
/-- Second coordinate of $e_0$ in `Lambda21 R`. -/
@[simp, grind =] theorem e₀_snd : (e₀ R).2 = 0 := rfl
/-- First coordinate of $e_1$ in `Lambda21 R`. -/
@[simp, grind =] theorem e₁_fst : (e₁ R).1 = 0 := rfl
/-- Second coordinate of $e_1$ in `Lambda21 R`. -/
@[simp, grind =] theorem e₁_snd : (e₁ R).2 = 1 := rfl
/-- Basis product $e_0 e_0 = e_1$ in `Lambda21 R`. -/
@[simp] theorem e₀_mul_e₀ : e₀ R * e₀ R = e₁ R := Prod.ext rfl (mul_one 1)
/-- Basis products with $e_1$ vanish in `Lambda21 R`. -/
@[simp] theorem mul_e₁ (x : Lambda21 R) : x * e₁ R = 0 := Prod.ext rfl (mul_zero x.1)
/-- Left multiplication by $e_1$ vanishes in `Lambda21 R`. -/
@[simp] theorem e₁_mul (x : Lambda21 R) : e₁ R * x = 0 := Prod.ext rfl (zero_mul x.1)
/-- Finiteness of `Lambda21 R` over $R$. -/
instance instModuleFinite : Module.Finite R (Lambda21 R) := Module.Finite.of_basis (basis R)
/-- Freeness of `Lambda21 R` over $R$. -/
instance instModuleFree : Module.Free R (Lambda21 R) := Module.Free.of_basis (basis R)
/-- Reflexivity of `Lambda21 R` over $R$. -/
instance instIsReflexive : Module.IsReflexive R (Lambda21 R) := inferInstance
end ImplicitR
/-- Dimension of `Lambda21 k` over a field $k$ is $2$. -/
@[simp] theorem finrank_eq_two (k : Type*) [Field k] : Module.finrank k (Lambda21 k) = 2 := by
  rw [Module.finrank_eq_card_basis (basis k), Fintype.card_fin]
end Lambda21

/-- Bilinear multiplication defining $\Lambda^2_2(a, b)$ over a field $k$. -/
def lambda22Bil {k : Type*} [Field k] (a b : k) : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
  LinearMap.mk₂ k
    (fun x y ↦ (x.1 * y.1 * (-a) + (x.1 * y.2 + x.2 * y.1) * b + x.2 * y.2 * (-(b ^ 2 / a)),
      x.1 * y.1 * (-(a ^ 2 / b)) + (x.1 * y.2 + x.2 * y.1) * a + x.2 * y.2 * (-b)))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))

/-- The parameterized $2$-dimensional commutative anti-Leibniz algebra $\Lambda^2_2(a, b)$. -/
abbrev Lambda22 (k : Type*) [Field k] (a b : k) : Type _ := BilAlg (lambda22Bil a b)

/-- Explicit anti-Leibniz isomorphism $\Lambda^2_2(a, b) \simeq \Lambda^2_1$ for $a, b \neq 0$. -/
def lambda22EquivLambda21 {k : Type*} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    AntiLeibnizEquiv k (Lambda22 k a b) (Lambda21 k) where
  toFun x := (x.1 - (b / a) * x.2, -(b / a ^ 2) * x.2)
  invFun y := (y.1 - a * y.2, -(a ^ 2 / b) * y.2)
  left_inv x := Prod.ext (by dsimp; field_simp [ha, hb]; ring) (by dsimp; field_simp [ha, hb])
  right_inv y := Prod.ext (by dsimp; field_simp [ha, hb]; ring) (by dsimp; field_simp [ha, hb])
  map_add' x y := Prod.ext (by change (x.1 + y.1) - (b / a) * (x.2 + y.2) = _ + _; dsimp; ring)
    (by change -(b / a ^ 2) * (x.2 + y.2) = _ + _; dsimp; ring)
  map_smul' c x := Prod.ext (by change c * x.1 - (b / a) * (c * x.2) = c * _; dsimp; ring)
    (by change -(b / a ^ 2) * (c * x.2) = c * _; dsimp; ring)
  map_mul' x y := Prod.ext
    (by change (x.1 * y.1 * (-a) + (x.1 * y.2 + x.2 * y.1) * b + x.2 * y.2 * (-(b ^ 2 / a))) -
          (b / a) * (x.1 * y.1 * (-(a ^ 2 / b)) + (x.1 * y.2 + x.2 * y.1) * a + x.2 * y.2 * (-b)) =
          0
        field_simp [ha, hb]; ring)
    (by change -(b / a ^ 2) *
          (x.1 * y.1 * (-(a ^ 2 / b)) + (x.1 * y.2 + x.2 * y.1) * a + x.2 * y.2 * (-b)) =
          (x.1 - (b / a) * x.2) * (y.1 - (b / a) * y.2)
        field_simp [ha, hb]; ring)

/-- For $a, b \neq 0$, `Lambda22 k a b` satisfies `IsAntiLeibniz`. -/
theorem Lambda22.isAntiLeibniz {k : Type*} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsAntiLeibniz (Lambda22 k a b) where
  anti_leibniz x y z := (lambda22EquivLambda21 ha hb).toLinearEquiv.injective <| by
    change lambda22EquivLambda21 ha hb (x * (y * z) + (x * y) * z + y * (x * z)) =
      lambda22EquivLambda21 ha hb 0
    simpa only [map_add, map_zero, AntiLeibnizEquiv.map_mul] using
      anti_leibniz (lambda22EquivLambda21 ha hb x) (lambda22EquivLambda21 ha hb y)
        (lambda22EquivLambda21 ha hb z)

/-- Bilinear multiplication $e_0 e_1 = e_2 = e_1 e_1$ on $R \times R \times R$. -/
def antiLeibniz3DBil (R : Type*) [CommRing R] :
    (R × R × R) →ₗ[R] (R × R × R) →ₗ[R] (R × R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, 0, (x.1 + x.2.1) * y.2.1))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm <| Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm <| Prod.ext (smul_zero _).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm <| Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm <| Prod.ext (smul_zero _).symm (by dsimp; ring))

/-- `antiLeibniz3DBil` satisfies the anti-Leibniz identity. -/
instance instIsAntiLeibnizMul3D (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (antiLeibniz3DBil R) where
  anti_leibniz x y z := Prod.ext (by simp [antiLeibniz3DBil]) <|
    Prod.ext (by simp [antiLeibniz3DBil]) (by simp [antiLeibniz3DBil])

/-- The $3$-dimensional non-commutative anti-Leibniz algebra over $R$ with
$e_0 e_1 = e_2 = e_1 e_1$. -/
abbrev AntiLeibniz3D (R : Type*) [CommRing R] : Type _ := BilAlg (antiLeibniz3DBil R)

/-- Over any nontrivial commutative ring $R$, `AntiLeibniz3D R` is non-commutative. -/
theorem AntiLeibniz3D.not_mul_comm {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∀ x y : AntiLeibniz3D R, x * y = y * x := by
  intro h
  have h01 : (antiLeibniz3DBil R (1, 0, 0) (0, 1, 0)).2.2 =
      (antiLeibniz3DBil R (0, 1, 0) (1, 0, 0)).2.2 :=
    congrArg (fun z : R × R × R ↦ z.2.2) (h (1, 0, 0) (0, 1, 0))
  simp only [antiLeibniz3DBil, LinearMap.mk₂_apply] at h01
  exact one_ne_zero (by ring_nf at h01; exact h01)

section TwoDimClassification
variable {k A : Type*} [Field k] [CharZero k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

/-- Every $2$-dimensional anti-Leibniz algebra over a characteristic-zero field is commutative. -/
theorem mul_comm_of_finrank_eq_two (hdim : Module.finrank k A = 2) (x y : A) : x * y = y * x := by
  have : FiniteDimensional k A := FiniteDimensional.of_finrank_pos (by omega)
  by_contra hne; let w : A := x * y - y * x
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_left : ∀ z : A, w * z = 0 := fun z ↦ by
    simp only [w, sub_mul, mul_mul_comm_left x y z, sub_self]
  have hnot_top : Submodule.span k ({w} : Set A) ≠ ⊤ := fun htop ↦ by
    have h1 := finrank_span_singleton (K := k) hw0; rw [htop, finrank_top, hdim] at h1; omega
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : A, u₀ ∉ Submodule.span k ({w} : Set A) := by
    by_contra! hall; exact hnot_top (eq_top_iff.mpr fun z _ ↦ hall z)
  have hli₀ : LinearIndependent k ![w, u₀] := (LinearIndependent.pair_iff' hw0).mpr fun c hc ↦
    hu₀ (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hli₀ (by simp [hdim])
  have hb₀0 : b₀ 0 = w := by simp [b₀]
  have hb₀1 : b₀ 1 = u₀ := by simp [b₀]
  have hx_repr : x = b₀.repr x 0 • w + b₀.repr x 1 • u₀ := by
    conv_lhs => rw [← b₀.sum_repr x, Fin.sum_univ_two, hb₀0, hb₀1]
  have hy_repr : y = b₀.repr y 0 • w + b₀.repr y 1 • u₀ := by
    conv_lhs => rw [← b₀.sum_repr y, Fin.sum_univ_two, hb₀0, hb₀1]
  let δ : k := b₀.repr x 1 * b₀.repr y 0 - b₀.repr y 1 * b₀.repr x 0
  have hw_eq : w = δ • (u₀ * w) := by
    change x * y - y * x = δ • (u₀ * w); conv_lhs => rw [hx_repr, hy_repr]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hw_left, smul_zero, zero_add, δ]
    module
  have hδ : δ ≠ 0 := fun hδ0 ↦ hw0 (by rw [hw_eq, hδ0, zero_smul])
  let u : A := δ • u₀
  have huw : u * w = w := by simp [u, smul_mul_assoc, ← hw_eq]
  have hli : LinearIndependent k ![w, u] :=
    (LinearIndependent.pair_iff' hw0).mpr fun c hc ↦ hu₀ <| by
      have : u₀ = (δ⁻¹ * c) • w := by
        calc u₀ = δ⁻¹ • u := by simp [u, smul_smul, inv_mul_cancel₀ hδ]
          _ = (δ⁻¹ * c) • w := by rw [← hc, smul_smul]
      exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = w := by simp [b]
  have hb1 : b 1 = u := by simp [b]
  let α : k := b.repr (u * u) 0; let β : k := b.repr (u * u) 1
  have huu : u * u = α • w + β • u := by
    conv_lhs => rw [← b.sum_repr (u * u), Fin.sum_univ_two, hb0, hb1]
  have hβ : β = -2 := by
    have huu_w : (u * u) * w = β • w := by
      rw [huu, add_mul, smul_mul_assoc, smul_mul_assoc, hw_left, huw, smul_zero, zero_add]
    have h1 := anti_leibniz u u w; rw [huw, huu_w, huw] at h1
    have hcoef : (2 + β : k) • w = 0 := (by module : (2 + β : k) • w = w + β • w + w).trans h1
    have h2b : (2 : k) + β = 0 := (smul_eq_zero.mp hcoef).resolve_right hw0
    linear_combination h2b
  have hu_uu : u * (u * u) = (-α) • w + (4 : k) • u := by
    rw [huu, hβ, mul_add, mul_smul_comm, mul_smul_comm, huw, huu, hβ]; module
  have huu_u : (u * u) * u = (-2 * α) • w + (4 : k) • u := by
    rw [huu, hβ, add_mul, smul_mul_assoc, smul_mul_assoc, hw_left, huu, hβ]; module
  have h3 := anti_leibniz u u u; rw [hu_uu, huu_u] at h3
  have hlin : (-4 * α) • w + (12 : k) • u = 0 :=
    (by module : (-4 * α) • w + (12 : k) • u =
      ((-α) • w + (4 : k) • u) + ((-2 * α) • w + (4 : k) • u) +
        ((-α) • w + (4 : k) • u)).trans h3
  exact (by norm_num : (12 : k) ≠ 0) (LinearIndependent.pair_iff.mp hli (-4 * α) 12 hlin).2

/-- Every $2$-dimensional anti-Leibniz algebra with nonzero multiplication over a field $k$ of
characteristic zero is isomorphic to $\Lambda^2_1$. -/
theorem nonempty_antiLeibnizEquiv_lambda21_of_finrank_eq_two (hdim : Module.finrank k A = 2)
    (hne : ∃ x y : A, x * y ≠ 0) : Nonempty (AntiLeibnizEquiv k A (Lambda21 k)) := by
  have : FiniteDimensional k A := FiniteDimensional.of_finrank_pos (by omega)
  have hcomm : ∀ u v : A, u * v = v * u := mul_comm_of_finrank_eq_two hdim
  have hex_sq : ∃ v : A, v * v ≠ 0 := by
    by_contra! hsq; rcases hne with ⟨x, y, hxy⟩
    have hpol : (2 : k) • (x * y) = 0 := by
      calc (2 : k) • (x * y) = x * x + x * y + x * y + y * y := by rw [hsq x, hsq y]; module
        _ = (x + y) * (x + y) := by rw [add_mul, mul_add, mul_add, hcomm y x]; abel
        _ = 0 := hsq (x + y)
    exact hxy ((smul_eq_zero.mp hpol).resolve_left two_ne_zero)
  rcases hex_sq with ⟨v, hvv⟩; let w : A := v * v
  have hvw : v * w = 0 := by
    have h3 := anti_leibniz v v v; change v * w + w * v + v * w = 0 at h3; rw [hcomm w v] at h3
    have h3' : (3 : k) • (v * w) = 0 :=
      (by module : (3 : k) • (v * w) = v * w + v * w + v * w).trans h3
    exact (smul_eq_zero.mp h3').resolve_left (by norm_num)
  have hwv : w * v = 0 := by rw [hcomm w v, hvw]
  have hww : w * w = 0 := by
    have h := anti_leibniz v v w; change v * (v * w) + w * w + v * (v * w) = 0 at h
    simpa [hvw] using h
  have hli : LinearIndependent k ![v, w] := LinearIndependent.pair_iff.mpr fun c₀ c₁ hc ↦ by
    have hmul : v * (c₀ • v + c₁ • w) = 0 := by rw [hc, mul_zero]
    rw [mul_add, mul_smul_comm, mul_smul_comm, hvw, smul_zero, add_zero] at hmul
    have hc₀ : c₀ = 0 := (smul_eq_zero.mp hmul).resolve_right hvv
    subst hc₀; rw [zero_smul, zero_add] at hc
    exact ⟨rfl, (smul_eq_zero.mp hc).resolve_right hvv⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = w := by simp [b]
  let φ : A ≃ₗ[k] k × k :=
    { toFun := fun x ↦ (b.repr x 0, b.repr x 1), invFun := fun p ↦ p.1 • v + p.2 • w,
      left_inv := fun x ↦ by conv_rhs => rw [← b.sum_repr x, Fin.sum_univ_two, hb0, hb1],
      right_inv := fun p ↦ by dsimp; rw [← hb0, ← hb1, map_add, map_smul, map_smul]; ext <;> simp,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  refine ⟨⟨φ.trans (BilAlg.ofVal (lambda21Bil k)), fun x y ↦ ?_⟩⟩
  have hx : x = b.repr x 0 • v + b.repr x 1 • w := (φ.left_inv x).symm
  have hy : y = b.repr y 0 • v + b.repr y 1 • w := (φ.left_inv y).symm
  have hxy : x * y = (b.repr x 0 * b.repr y 0) • b 1 := by
    rw [hb1]; conv_lhs => rw [hx, hy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hvw, hwv, hww,
      show v * v = w from rfl, smul_zero, add_zero]; module
  exact (BilAlg.toVal (lambda21Bil k)).injective <| Prod.ext
    (by change b.repr (x * y) 0 = 0; rw [hxy]; simp)
    (by change b.repr (x * y) 1 = b.repr x 0 * b.repr y 0; rw [hxy]; simp)

/-- Complete classification of nontrivial $2$-dimensional anti-Leibniz algebras over a field $k$ of
characteristic zero. -/
theorem two_dim_classification (hdim : Module.finrank k A = 2) (hne : ∃ x y : A, x * y ≠ 0) :
    (∀ x y : A, x * y = y * x) ∧
      (Nonempty (AntiLeibnizEquiv k A (Lambda21 k)) ∨
        ∃ (a b : k), a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (AntiLeibnizEquiv k A (Lambda22 k a b))) :=
  ⟨mul_comm_of_finrank_eq_two hdim,
    Or.inl (nonempty_antiLeibnizEquiv_lambda21_of_finrank_eq_two hdim hne)⟩
end TwoDimClassification

/-! ### Bimodules, semi-direct products, dual bimodules, and coregular bimodules -/

/-- Predicate that $(M, \mathfrak{l}, \mathfrak{r})$ is a bimodule over an anti-Leibniz algebra
$A$ over $R$. -/
class IsAntiLeibnizBimodule (R A M : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M]
    (l r : A →ₗ[R] Module.End R M) : Prop where
  /-- Left action axiom. -/
  left_mul_act (a₁ a₂ : A) (m : M) : l (a₁ * a₂) m + l a₁ (l a₂ m) + l a₂ (l a₁ m) = 0
  /-- Mixed action axiom. -/
  left_right_act (a₁ a₂ : A) (m : M) : l a₁ (r a₂ m) + r a₂ (l a₁ m) + r (a₁ * a₂) m = 0
  /-- Right action axiom. -/
  right_mul_act (a₁ a₂ : A) (m : M) : r (a₁ * a₂) m + r a₂ (r a₁ m) + l a₁ (r a₂ m) = 0

/-- Equational characterization of `IsAntiLeibnizBimodule`. -/
@[simp, grind =] theorem isAntiLeibnizBimodule_iff (R A M : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M] (l r : A →ₗ[R] Module.End R M) :
    IsAntiLeibnizBimodule R A M l r ↔
      (∀ a₁ a₂ m, l (a₁ * a₂) m + l a₁ (l a₂ m) + l a₂ (l a₁ m) = 0) ∧
      (∀ a₁ a₂ m, l a₁ (r a₂ m) + r a₂ (l a₁ m) + r (a₁ * a₂) m = 0) ∧
      (∀ a₁ a₂ m, r (a₁ * a₂) m + r a₂ (r a₁ m) + l a₁ (r a₂ m) = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- In any anti-Leibniz bimodule,
$\mathfrak{r}(a_1)(\mathfrak{r}(a_2)(m)) = \mathfrak{r}(a_1)(\mathfrak{l}(a_2)(m))$. -/
theorem right_comp_right_eq_right_comp_left {R A M : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M] (l r : A →ₗ[R] Module.End R M)
    [h : IsAntiLeibnizBimodule R A M l r] (a₁ a₂ : A) (m : M) :
    r a₁ (r a₂ m) = r a₁ (l a₂ m) := by
  have h2 := h.left_right_act a₂ a₁ m; have h3 := h.right_mul_act a₂ a₁ m
  have hsub : (r (a₂ * a₁) m + r a₁ (r a₂ m) + l a₂ (r a₁ m)) -
      (l a₂ (r a₁ m) + r a₁ (l a₂ m) + r (a₂ * a₁) m) = 0 := by rw [h3, h2, sub_self]
  exact sub_eq_zero.mp (by abel_nf at hsub ⊢; exact hsub)

/-- Bundled morphism of bimodules over $A$. -/
structure BimoduleHom (R A : Type*) {M N : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (l r : A →ₗ[R] Module.End R M) (l' r' : A →ₗ[R] Module.End R N) extends M →ₗ[R] N where
  /-- Intertwining of the left action. -/
  map_left' (a : A) (m : M) : toFun (l a m) = l' a (toFun m)
  /-- Intertwining of the right action. -/
  map_right' (a : A) (m : M) : toFun (r a m) = r' a (toFun m)

/-- Bundled isomorphism of bimodules over $A$. -/
structure BimoduleEquiv (R A : Type*) {M N : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (l r : A →ₗ[R] Module.End R M) (l' r' : A →ₗ[R] Module.End R N) extends M ≃ₗ[R] N where
  /-- Intertwining of the left action. -/
  map_left' (a : A) (m : M) : toFun (l a m) = l' a (toFun m)
  /-- Intertwining of the right action. -/
  map_right' (a : A) (m : M) : toFun (r a m) = r' a (toFun m)

namespace BimoduleEquiv
variable {R A M N : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {l r : A →ₗ[R] Module.End R M}
  {l' r' : A →ₗ[R] Module.End R N}
/-- Equivalence coercion for `BimoduleEquiv`. -/
instance instEquivLike : EquivLike (BimoduleEquiv R A l r l' r') M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)
/-- Linear equivalence class instance for `BimoduleEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (BimoduleEquiv R A l r l' r') R M N where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
/-- Extensionality for `BimoduleEquiv`. -/
@[ext] theorem ext {e₁ e₂ : BimoduleEquiv R A l r l' r'} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Left-action equivariance of a `BimoduleEquiv`. -/
@[simp, grind =] theorem map_left (e : BimoduleEquiv R A l r l' r') (a : A) (m : M) :
    e (l a m) = l' a (e m) := e.map_left' a m
/-- Right-action equivariance of a `BimoduleEquiv`. -/
@[simp, grind =] theorem map_right (e : BimoduleEquiv R A l r l' r') (a : A) (m : M) :
    e (r a m) = r' a (e m) := e.map_right' a m
/-- Inverse of a `BimoduleEquiv`. -/
def symm (e : BimoduleEquiv R A l r l' r') : BimoduleEquiv R A l' r' l r where
  toLinearEquiv := e.toLinearEquiv.symm
  map_left' a n := e.toLinearEquiv.injective <|
    (e.toLinearEquiv.apply_symm_apply _).trans <|
      (congrArg (l' a) (e.toLinearEquiv.apply_symm_apply n).symm).trans
        (e.map_left' a (e.toLinearEquiv.symm n)).symm
  map_right' a n := e.toLinearEquiv.injective <|
    (e.toLinearEquiv.apply_symm_apply _).trans <|
      (congrArg (r' a) (e.toLinearEquiv.apply_symm_apply n).symm).trans
        (e.map_right' a (e.toLinearEquiv.symm n)).symm
end BimoduleEquiv

/-- The regular bimodule $(A, \mathbf{l}_A, \mathbf{r}_A)$ over any anti-Leibniz algebra $A$. -/
instance instRegularBimodule (R A : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] : IsAntiLeibnizBimodule R A A (leftMul R A) (rightMul R A) where
  left_mul_act a₁ a₂ m := by
    simpa only [leftMul_apply, add_assoc, add_left_comm, add_comm] using anti_leibniz a₁ a₂ m
  left_right_act a₁ a₂ m := by
    simpa only [leftMul_apply, rightMul_apply, add_assoc, add_left_comm, add_comm] using
      anti_leibniz a₁ m a₂
  right_mul_act a₁ a₂ m := by
    simpa only [leftMul_apply, rightMul_apply, add_assoc, add_left_comm, add_comm] using
      anti_leibniz m a₁ a₂

/-- Bilinear multiplication $(a_1, m_1)(a_2, m_2) = (a_1 a_2, \mathfrak{l}(a_1)m_2 +
\mathfrak{r}(a_2)m_1)$ on $A \times M$. -/
def semiDirectBil {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
    (l r : A →ₗ[R] Module.End R M) : (A × M) →ₗ[R] (A × M) →ₗ[R] (A × M) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, l x.1 y.2 + r y.1 x.2))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (by dsimp; simp [map_add]; abel))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _) (by dsimp; simp [smul_add]))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (by dsimp; simp [map_add]; abel))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (by dsimp; simp [smul_add]))

/-- Semi-direct product $A \ltimes M$ associated to linear maps $\mathfrak{l}, \mathfrak{r}$. -/
abbrev SemiDirectProd {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
    (l r : A →ₗ[R] Module.End R M) : Type _ := BilAlg (semiDirectBil l r)

/-- $(M, \mathfrak{l}, \mathfrak{r})$ is a bimodule over $A$ if and only if $A \ltimes M$ is an
anti-Leibniz algebra. -/
theorem isAntiLeibniz_semiDirectProd_iff {R A M : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M] (l r : A →ₗ[R] Module.End R M) :
    IsAntiLeibniz (SemiDirectProd l r) ↔ IsAntiLeibnizBimodule R A M l r := by
  rw [BilAlg.isAntiLeibniz_iff_mul]
  refine ⟨fun h ↦ ⟨fun a₁ a₂ m ↦ ?_, fun a₁ a₂ m ↦ ?_, fun a₁ a₂ m ↦ ?_⟩, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  · have hm := congrArg Prod.snd (h.anti_leibniz (a₁, 0) (a₂, 0) (0, m))
    simp only [semiDirectBil, LinearMap.mk₂_apply, Prod.snd_add, Prod.snd_zero, mul_zero, map_zero,
      add_zero] at hm
    abel_nf at hm ⊢; exact hm
  · have hm := congrArg Prod.snd (h.anti_leibniz (a₁, 0) (0, m) (a₂, 0))
    simp only [semiDirectBil, LinearMap.mk₂_apply, Prod.snd_add, Prod.snd_zero, mul_zero, zero_mul,
      map_zero, add_zero, zero_add] at hm
    abel_nf at hm ⊢; exact hm
  · have hm := congrArg Prod.snd (h.anti_leibniz (0, m) (a₁, 0) (a₂, 0))
    simp only [semiDirectBil, LinearMap.mk₂_apply, Prod.snd_add, Prod.snd_zero, mul_zero, zero_mul,
      map_zero, add_zero, zero_add] at hm
    abel_nf at hm ⊢; exact hm
  · refine Prod.ext (anti_leibniz x.1 y.1 z.1) ?_
    simp only [semiDirectBil, LinearMap.mk₂_apply, Prod.snd_add, map_add]
    have h1 := h.left_mul_act x.1 y.1 z.2; have h2 := h.left_right_act x.1 z.1 y.2
    have h3 := h.right_mul_act y.1 z.1 x.2
    calc _ = (l (x.1 * y.1) z.2 + l x.1 (l y.1 z.2) + l y.1 (l x.1 z.2)) +
          (l x.1 (r z.1 y.2) + r z.1 (l x.1 y.2) + r (x.1 * z.1) y.2) +
          (r (y.1 * z.1) x.2 + r z.1 (r y.1 x.2) + l y.1 (r z.1 x.2)) := by abel
      _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

/-- `IsAntiLeibnizMul` instance on `semiDirectBil l r` for any bimodule. -/
instance instIsAntiLeibnizMulSemiDirect {R A M : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M] (l r : A →ₗ[R] Module.End R M)
    [IsAntiLeibnizBimodule R A M l r] : IsAntiLeibnizMul (semiDirectBil l r) :=
  BilAlg.isAntiLeibniz_iff_mul.mp ((isAntiLeibniz_semiDirectProd_iff l r).mpr inferInstance)

/-- Dual transpose action $\psi^* : A \to_R \mathrm{End}_R(V^*)$. -/
def dualAct {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V]
    [Module R V] (ψ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  (Module.Dual.transpose (R := R)).comp ψ

/-- Evaluation of `dualAct`. -/
@[simp, grind =] theorem dualAct_apply {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (ψ : A →ₗ[R] Module.End R V) (a : A) (ξ : Module.Dual R V)
    (v : V) : dualAct ψ a ξ v = ξ (ψ a v) := rfl

/-- For any bimodule $(M, \mathfrak{l}, \mathfrak{r})$ over $A$,
$(M^*, \mathfrak{l}^*, \mathfrak{l}^* - \mathfrak{r}^*)$ is again a bimodule over $A$. -/
instance instDualBimodule {R A M : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AddCommGroup M] [Module R M] (l r : A →ₗ[R] Module.End R M)
    [h : IsAntiLeibnizBimodule R A M l r] :
    IsAntiLeibnizBimodule R A (Module.Dual R M) (dualAct l) (dualAct l - dualAct r) where
  left_mul_act a₁ a₂ ξ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.add_apply, LinearMap.zero_apply, dualAct_apply]; rw [← map_add, ← map_add]
    have h1 : l (a₁ * a₂) m + l a₂ (l a₁ m) + l a₁ (l a₂ m) = 0 := by
      simpa [add_assoc, add_left_comm, add_comm] using h.left_mul_act a₁ a₂ m
    rw [h1, map_zero]
  left_right_act a₁ a₂ ξ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, dualAct_apply,
      map_sub]
    have h1 := congrArg ξ (h.left_mul_act a₁ a₂ m); have h2 := congrArg ξ (h.left_right_act a₁ a₂ m)
    simp only [map_add, map_zero] at h1 h2; linear_combination h1 - h2
  right_mul_act a₁ a₂ ξ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, dualAct_apply,
      map_sub]
    rw [right_comp_right_eq_right_comp_left l r a₁ a₂ m]
    have h1 := congrArg ξ (h.left_mul_act a₁ a₂ m); have h2 := congrArg ξ (h.left_right_act a₁ a₂ m)
    simp only [map_add, map_zero] at h1 h2; linear_combination h1 - h2

section Coregular
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Left coregular action $\mathbf{l}_A^* : A \to_R \mathrm{End}_R(A^*)$. -/
def coregLeft : A →ₗ[R] Module.End R (Module.Dual R A) := dualAct (leftMul R A)
/-- Right coregular action $\mathbf{l}_A^* - \mathbf{r}_A^* : A \to_R \mathrm{End}_R(A^*)$. -/
def coregRight : A →ₗ[R] Module.End R (Module.Dual R A) :=
  dualAct (leftMul R A) - dualAct (rightMul R A)
variable {R A}
/-- Evaluation of `coregLeft`. -/
@[simp, grind =] theorem coregLeft_apply (a₁ : A) (ξ : Module.Dual R A) (a₂ : A) :
    coregLeft R A a₁ ξ a₂ = ξ (a₁ * a₂) := rfl
/-- Evaluation of `coregRight`. -/
@[simp, grind =] theorem coregRight_apply (a₁ : A) (ξ : Module.Dual R A) (a₂ : A) :
    coregRight R A a₁ ξ a₂ = ξ (a₁ * a₂ - a₂ * a₁) := by simp [coregRight, map_sub]
end Coregular

/-- Coregular bimodule $(A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*)$ over any
anti-Leibniz algebra $A$. -/
instance instCoregularBimodule (R A : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] :
    IsAntiLeibnizBimodule R A (Module.Dual R A) (coregLeft R A) (coregRight R A) := by
  change IsAntiLeibnizBimodule R A (Module.Dual R A)
    (dualAct (leftMul R A)) (dualAct (leftMul R A) - dualAct (rightMul R A))
  infer_instance

/-! ### Matched pairs, crossed products, and dual-space matched pair criteria -/

/-- Predicate that $(A, B, \mathfrak{l}_A, \mathfrak{r}_A, \mathfrak{l}_B, \mathfrak{r}_B)$ is a
matched pair of anti-Leibniz algebras over $R$. -/
class IsMatchedPair (R A B : Type*) [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
    [AntiLeibnizRing B] [AntiLeibnizAlgebra R B] (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) : Prop where
  /-- $(B, \mathfrak{l}_A, \mathfrak{r}_A)$ is a bimodule over $A$. -/
  bimodA : IsAntiLeibnizBimodule R A B lA rA
  /-- $(A, \mathfrak{l}_B, \mathfrak{r}_B)$ is a bimodule over $B$. -/
  bimodB : IsAntiLeibnizBimodule R B A lB rB
  /-- First compatibility identity on $B$. -/
  mat1 (a : A) (b₁ b₂ : B) :
    rA a (b₁ * b₂) + b₁ * rA a b₂ + b₂ * rA a b₁ + rA (lB b₂ a) b₁ + rA (lB b₁ a) b₂ = 0
  /-- Second compatibility identity on $B$. -/
  mat2 (a : A) (b₁ b₂ : B) :
    lA a (b₁ * b₂) + lA a b₁ * b₂ + b₁ * lA a b₂ + lA (rB b₁ a) b₂ + rA (rB b₂ a) b₁ = 0
  /-- Third compatibility identity on $B$. -/
  mat3 (a : A) (b₁ b₂ : B) :
    lA a b₁ * b₂ + lA (rB b₁ a) b₂ - rA a b₁ * b₂ - lA (lB b₁ a) b₂ = 0
  /-- First compatibility identity on $A$. -/
  mat4 (b : B) (a₁ a₂ : A) :
    rB b (a₁ * a₂) + a₁ * rB b a₂ + a₂ * rB b a₁ + rB (lA a₂ b) a₁ + rB (lA a₁ b) a₂ = 0
  /-- Second compatibility identity on $A$. -/
  mat5 (b : B) (a₁ a₂ : A) :
    lB b (a₁ * a₂) + lB b a₁ * a₂ + a₁ * lB b a₂ + lB (rA a₁ b) a₂ + rB (rA a₂ b) a₁ = 0
  /-- Third compatibility identity on $A$. -/
  mat6 (b : B) (a₁ a₂ : A) :
    lB b a₁ * a₂ + lB (rA a₁ b) a₂ - rB b a₁ * a₂ - lB (lA a₁ b) a₂ = 0

/-- Symmetry of matched pairs under swapping the two algebras. -/
theorem IsMatchedPair.symm {R A B : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (h : IsMatchedPair R A B lA rA lB rB) : IsMatchedPair R B A lB rB lA rA :=
  ⟨h.bimodB, h.bimodA, h.mat4, h.mat5, h.mat6, h.mat1, h.mat2, h.mat3⟩

/-- Bilinear multiplication on $A \times B$ defining the crossed product $A \bowtie B$. -/
def crossedBil {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun x y ↦ (x.1 * y.1 + lB x.2 y.1 + rB y.2 x.1, x.2 * y.2 + lA x.1 y.2 + rA y.1 x.2))
    (fun _ _ _ ↦ Prod.ext (by dsimp; simp [add_mul, map_add]; abel)
      (by dsimp; simp [add_mul, map_add]; abel))
    (fun _ _ _ ↦ Prod.ext (by dsimp; simp [smul_mul_assoc, smul_add])
      (by dsimp; simp [smul_mul_assoc, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by dsimp; simp [mul_add, map_add]; abel)
      (by dsimp; simp [mul_add, map_add]; abel))
    (fun _ _ _ ↦ Prod.ext (by dsimp; simp [mul_smul_comm, smul_add])
      (by dsimp; simp [mul_smul_comm, smul_add]))

/-- Evaluation of `crossedBil` on pairs in $A \times B$. -/
@[simp, grind =] theorem crossedBil_apply {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (x y : A × B) :
    crossedBil lA rA lB rB x y =
      (x.1 * y.1 + lB x.2 y.1 + rB y.2 x.1, x.2 * y.2 + lA x.1 y.2 + rA y.1 x.2) := rfl

/-- Crossed product $A \bowtie B$ associated to mutual action maps. -/
abbrev CrossedProd {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) : Type _ := BilAlg (crossedBil lA rA lB rB)

private theorem crossedBil_snd_zero_iff {R A B : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (∀ x y z : A × B,
      (crossedBil lA rA lB rB x (crossedBil lA rA lB rB y z) +
        crossedBil lA rA lB rB (crossedBil lA rA lB rB x y) z +
        crossedBil lA rA lB rB y (crossedBil lA rA lB rB x z)).2 = 0) ↔
      IsAntiLeibnizBimodule R A B lA rA ∧
      (∀ a b₁ b₂,
        rA a (b₁ * b₂) + b₁ * rA a b₂ + b₂ * rA a b₁ + rA (lB b₂ a) b₁ + rA (lB b₁ a) b₂ = 0) ∧
      (∀ a b₁ b₂,
        lA a (b₁ * b₂) + lA a b₁ * b₂ + b₁ * lA a b₂ + lA (rB b₁ a) b₂ + rA (rB b₂ a) b₁ = 0) ∧
      (∀ a b₁ b₂, lA a b₁ * b₂ + lA (rB b₁ a) b₂ - rA a b₁ * b₂ - lA (lB b₁ a) b₂ = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨hbim, hm1, hm2, hm3⟩ x y z ↦ ?_⟩
  · have hL : ∀ a₁ a₂ b, lA (a₁ * a₂) b + lA a₁ (lA a₂ b) + lA a₂ (lA a₁ b) = 0 := fun a₁ a₂ b ↦ by
      have := h (a₁, 0) (a₂, 0) (0, b)
      simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
        LinearMap.zero_apply, add_zero, zero_add] at this
      abel_nf at this ⊢; exact this
    have hLR : ∀ a₁ a₂ b, lA a₁ (rA a₂ b) + rA a₂ (lA a₁ b) + rA (a₁ * a₂) b = 0 := fun a₁ a₂ b ↦ by
      have := h (a₁, 0) (0, b) (a₂, 0)
      simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
        LinearMap.zero_apply, add_zero, zero_add] at this
      abel_nf at this ⊢; exact this
    have hR : ∀ a₁ a₂ b, rA (a₁ * a₂) b + rA a₂ (rA a₁ b) + lA a₁ (rA a₂ b) = 0 := fun a₁ a₂ b ↦ by
      have := h (0, b) (a₁, 0) (a₂, 0)
      simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
        LinearMap.zero_apply, add_zero, zero_add] at this
      abel_nf at this ⊢; exact this
    have hm1 : ∀ a b₁ b₂,
        rA a (b₁ * b₂) + b₁ * rA a b₂ + b₂ * rA a b₁ + rA (lB b₂ a) b₁ + rA (lB b₁ a) b₂ = 0 :=
      fun a b₁ b₂ ↦ by
        have := h (0, b₁) (0, b₂) (a, 0)
        simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
          LinearMap.zero_apply, add_zero, zero_add] at this
        abel_nf at this ⊢; exact this
    have hm2 : ∀ a b₁ b₂,
        lA a (b₁ * b₂) + lA a b₁ * b₂ + b₁ * lA a b₂ + lA (rB b₁ a) b₂ + rA (rB b₂ a) b₁ = 0 :=
      fun a b₁ b₂ ↦ by
        have := h (a, 0) (0, b₁) (0, b₂)
        simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
          LinearMap.zero_apply, add_zero, zero_add] at this
        abel_nf at this ⊢; exact this
    have hm3 : ∀ a b₁ b₂, lA a b₁ * b₂ + lA (rB b₁ a) b₂ - rA a b₁ * b₂ - lA (lB b₁ a) b₂ = 0 :=
      fun a b₁ b₂ ↦ by
        have hmid := h (0, b₁) (a, 0) (0, b₂)
        simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_zero, zero_mul, map_zero,
          LinearMap.zero_apply, add_zero, zero_add] at hmid
        have hdiff := sub_eq_zero.mpr ((hm2 a b₁ b₂).trans hmid.symm)
        abel_nf at hdiff ⊢; exact hdiff
    exact ⟨⟨hL, hLR, hR⟩, hm1, hm2, hm3⟩
  · simp only [crossedBil, LinearMap.mk₂_apply, Prod.snd_add, mul_add, add_mul, map_add,
      LinearMap.add_apply]
    have h0 := anti_leibniz x.2 y.2 z.2; have hL := hbim.left_mul_act x.1 y.1 z.2
    have hLR := hbim.left_right_act x.1 z.1 y.2; have hR := hbim.right_mul_act y.1 z.1 x.2
    have e1 := hm1 z.1 x.2 y.2; have e2 := hm2 x.1 y.2 z.2
    have e2' := hm2 y.1 x.2 z.2; have e3 := hm3 y.1 x.2 z.2
    calc _ = (x.2 * (y.2 * z.2) + (x.2 * y.2) * z.2 + y.2 * (x.2 * z.2)) +
          (lA (x.1 * y.1) z.2 + lA x.1 (lA y.1 z.2) + lA y.1 (lA x.1 z.2)) +
          (lA x.1 (rA z.1 y.2) + rA z.1 (lA x.1 y.2) + rA (x.1 * z.1) y.2) +
          (rA (y.1 * z.1) x.2 + rA z.1 (rA y.1 x.2) + lA y.1 (rA z.1 x.2)) +
          (rA z.1 (x.2 * y.2) + x.2 * rA z.1 y.2 + y.2 * rA z.1 x.2 +
            rA (lB y.2 z.1) x.2 + rA (lB x.2 z.1) y.2) +
          (lA x.1 (y.2 * z.2) + lA x.1 y.2 * z.2 + y.2 * lA x.1 z.2 +
            lA (rB y.2 x.1) z.2 + rA (rB z.2 x.1) y.2) +
          ((lA y.1 (x.2 * z.2) + lA y.1 x.2 * z.2 + x.2 * lA y.1 z.2 +
            lA (rB x.2 y.1) z.2 + rA (rB z.2 y.1) x.2) -
           (lA y.1 x.2 * z.2 + lA (rB x.2 y.1) z.2 - rA y.1 x.2 * z.2 - lA (lB x.2 y.1) z.2)) := by
          abel
      _ = 0 := by rw [h0, hL, hLR, hR, e1, e2, e2', e3]; simp

/-- $(A, B, \mathfrak{l}_A, \mathfrak{r}_A, \mathfrak{l}_B, \mathfrak{r}_B)$ is a matched pair if
and only if the crossed product $A \bowtie B$ is an anti-Leibniz algebra. -/
theorem isAntiLeibniz_crossedProd_iff {R A B : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsAntiLeibniz (CrossedProd lA rA lB rB) ↔ IsMatchedPair R A B lA rA lB rB := by
  let mAB := crossedBil lA rA lB rB; let mBA := crossedBil lB rB lA rA
  have hprod : IsAntiLeibniz (CrossedProd lA rA lB rB) ↔
      (∀ x y z : A × B, (mAB x (mAB y z) + mAB (mAB x y) z + mAB y (mAB x z)).1 = 0) ∧
      (∀ x y z : A × B, (mAB x (mAB y z) + mAB (mAB x y) z + mAB y (mAB x z)).2 = 0) :=
    ⟨fun h ↦
      ⟨fun x y z ↦ congrArg Prod.fst ((BilAlg.isAntiLeibniz_iff_mul.mp h).anti_leibniz x y z),
       fun x y z ↦ congrArg Prod.snd ((BilAlg.isAntiLeibniz_iff_mul.mp h).anti_leibniz x y z)⟩,
     fun ⟨h1, h2⟩ ↦ BilAlg.isAntiLeibniz_iff_mul.mpr
      ⟨fun x y z ↦ Prod.ext (h1 x y z) (h2 x y z)⟩⟩
  have hfst : (∀ x y z : A × B, (mAB x (mAB y z) + mAB (mAB x y) z + mAB y (mAB x z)).1 = 0) ↔
      (∀ x y z : B × A, (mBA x (mBA y z) + mBA (mBA x y) z + mBA y (mBA x z)).2 = 0) :=
    ⟨fun h x y z ↦ h (x.2, x.1) (y.2, y.1) (z.2, z.1),
     fun h x y z ↦ h (x.2, x.1) (y.2, y.1) (z.2, z.1)⟩
  rw [hprod, hfst, crossedBil_snd_zero_iff lB rB lA rA, crossedBil_snd_zero_iff lA rA lB rB]
  exact ⟨fun ⟨⟨hbB, m4, m5, m6⟩, ⟨hbA, m1, m2, m3⟩⟩ ↦ ⟨hbA, hbB, m1, m2, m3, m4, m5, m6⟩,
    fun h ↦ ⟨⟨h.bimodB, h.mat4, h.mat5, h.mat6⟩, ⟨h.bimodA, h.mat1, h.mat2, h.mat3⟩⟩⟩

/-- `IsAntiLeibnizMul` instance on `crossedBil` for a matched pair. -/
instance instIsAntiLeibnizMulCrossed {R A B : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    [IsMatchedPair R A B lA rA lB rB] : IsAntiLeibnizMul (crossedBil lA rA lB rB) :=
  BilAlg.isAntiLeibniz_iff_mul.mp ((isAntiLeibniz_crossedProd_iff lA rA lB rB).mpr inferInstance)

/-- Dual space $A^*$ equipped with a specified bilinear multiplication `mulDual`. -/
abbrev DualSpaceAlg {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) : Type _ :=
  BilAlg mulDual

namespace DualSpaceAlg
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  {mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
/-- Function coercion for `DualSpaceAlg mulDual`. -/
instance instFunLike : FunLike (DualSpaceAlg mulDual) A R :=
  inferInstanceAs (FunLike (Module.Dual R A) A R)
/-- Linear map class for `DualSpaceAlg mulDual`. -/
instance instLinearMapClass : LinearMapClass (DualSpaceAlg mulDual) R A R :=
  inferInstanceAs (LinearMapClass (Module.Dual R A) R A R)
/-- Extensionality for `DualSpaceAlg mulDual`. -/
@[ext] theorem ext {ξ₁ ξ₂ : DualSpaceAlg mulDual} (h : ∀ a, ξ₁ a = ξ₂ a) : ξ₁ = ξ₂ :=
  DFunLike.ext ξ₁ ξ₂ h
/-- Evaluation of multiplication in `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem mul_apply (ξ₁ ξ₂ : DualSpaceAlg mulDual) (a : A) :
    (ξ₁ * ξ₂) a = mulDual (BilAlg.toVal mulDual ξ₁) (BilAlg.toVal mulDual ξ₂) a := rfl
/-- Evaluation of `BilAlg.toVal` on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem toVal_apply (ξ : DualSpaceAlg mulDual) (a : A) :
    BilAlg.toVal mulDual ξ a = ξ a := rfl
/-- Evaluation of `BilAlg.ofVal` on `Module.Dual R A`. -/
@[simp, grind =] theorem ofVal_apply (ξ : Module.Dual R A) (a : A) :
    BilAlg.ofVal mulDual ξ a = ξ a := rfl
/-- Pointwise addition on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem add_apply (ξ₁ ξ₂ : DualSpaceAlg mulDual) (a : A) :
    (ξ₁ + ξ₂) a = ξ₁ a + ξ₂ a := rfl
/-- Pointwise subtraction on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem sub_apply (ξ₁ ξ₂ : DualSpaceAlg mulDual) (a : A) :
    (ξ₁ - ξ₂) a = ξ₁ a - ξ₂ a := rfl
/-- Pointwise zero on `DualSpaceAlg mulDual`. -/
@[simp] theorem zero_apply (a : A) : (0 : DualSpaceAlg mulDual) a = 0 := rfl
/-- Pointwise scalar multiplication on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem smul_apply (c : R) (ξ : DualSpaceAlg mulDual) (a : A) :
    (c • ξ) a = c * ξ a := rfl
end DualSpaceAlg

section DualActions
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
  (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)

/-- Left coregular action $\mathbf{l}_A^*$ on `DualSpaceAlg mulDual`. -/
def coregLeftDual : A →ₗ[R] Module.End R (DualSpaceAlg mulDual) := coregLeft R A
/-- Transpose of right multiplication $\mathbf{r}_A^*$ on `DualSpaceAlg mulDual`. -/
def rightActDual : A →ₗ[R] Module.End R (DualSpaceAlg mulDual) := dualAct (rightMul R A)
/-- Right coregular action $\mathbf{l}_A^* - \mathbf{r}_A^*$ on `DualSpaceAlg mulDual`. -/
def coregRightDual : A →ₗ[R] Module.End R (DualSpaceAlg mulDual) :=
  coregLeftDual mulDual - rightActDual mulDual
/-- Evaluation of `coregLeftDual`. -/
@[simp, grind =] theorem coregLeftDual_apply (a₁ : A) (ξ : DualSpaceAlg mulDual) (a₂ : A) :
    coregLeftDual mulDual a₁ ξ a₂ = ξ (a₁ * a₂) := rfl
/-- Evaluation of `rightActDual`. -/
@[simp, grind =] theorem rightActDual_apply (a₁ : A) (ξ : DualSpaceAlg mulDual) (a₂ : A) :
    rightActDual mulDual a₁ ξ a₂ = ξ (a₂ * a₁) := rfl
/-- Definitional unfolding of `coregRightDual`. -/
theorem coregRightDual_def :
    coregRightDual mulDual = coregLeftDual mulDual - rightActDual mulDual := rfl
/-- Evaluation of `coregRightDual`. -/
@[simp, grind =] theorem coregRightDual_apply (a₁ : A) (ξ : DualSpaceAlg mulDual) (a₂ : A) :
    coregRightDual mulDual a₁ ξ a₂ = ξ (a₁ * a₂ - a₂ * a₁) := by simp [coregRightDual, map_sub]

/-- Coregular bimodule instance on `DualSpaceAlg mulDual`. -/
instance instCoregularBimoduleDualSpaceAlg :
    IsAntiLeibnizBimodule R A (DualSpaceAlg mulDual)
      (coregLeftDual mulDual) (coregRightDual mulDual) := instCoregularBimodule R A

variable [Module.IsReflexive R A]

/-- Elements of a reflexive module $A$ are separated by functionals in `DualSpaceAlg mulDual`. -/
theorem eq_of_forall_dualSpace_eq {x y : A}
    (h : ∀ η : DualSpaceAlg mulDual, η x = η y) : x = y :=
  (Module.bijective_dual_eval R A).injective (LinearMap.ext h)

/-- Reflexive left coadjoint action $\mathbf{l}_{A^*}^* : A^* \to_R \mathrm{End}_R(A)$ satisfying
$\langle \eta, \mathbf{l}_{A^*}^*(\xi)(a) \rangle = \langle \xi \cdot \eta, a \rangle$. -/
noncomputable def coadjLeft : DualSpaceAlg mulDual →ₗ[R] Module.End R A :=
  LinearMap.compl₂
    (((LinearMap.llcomp R _ _ A) (Module.evalEquiv R A).symm.toLinearMap).comp
      ((Module.Dual.transpose (R := R)).comp (leftMul R (DualSpaceAlg mulDual))))
    (Module.evalEquiv R A).toLinearMap

/-- Reflexive right coadjoint action $\mathbf{r}_{A^*}^* : A^* \to_R \mathrm{End}_R(A)$ satisfying
$\langle \eta, \mathbf{r}_{A^*}^*(\xi)(a) \rangle = \langle \eta \cdot \xi, a \rangle$. -/
noncomputable def coadjRight : DualSpaceAlg mulDual →ₗ[R] Module.End R A :=
  LinearMap.compl₂
    (((LinearMap.llcomp R _ _ A) (Module.evalEquiv R A).symm.toLinearMap).comp
      ((Module.Dual.transpose (R := R)).comp (rightMul R (DualSpaceAlg mulDual))))
    (Module.evalEquiv R A).toLinearMap

/-- Dual pairing characterization of `coadjLeft` on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem dual_coadjLeft_apply (η ξ : DualSpaceAlg mulDual) (a : A) :
    η (coadjLeft mulDual ξ a) = (ξ * η) a :=
  Module.apply_evalEquiv_symm_apply (R := R) (M := A) η _

/-- Dual pairing characterization of `coadjRight` on `DualSpaceAlg mulDual`. -/
@[simp, grind =] theorem dual_coadjRight_apply (η ξ : DualSpaceAlg mulDual) (a : A) :
    η (coadjRight mulDual ξ a) = (η * ξ) a :=
  Module.apply_evalEquiv_symm_apply (R := R) (M := A) η _

/-- $(A, \mathbf{l}_{A^*}^*, \mathbf{l}_{A^*}^* - \mathbf{r}_{A^*}^*)$ is a bimodule over
`DualSpaceAlg mulDual` when `mulDual` is anti-Leibniz. -/
instance instCoadjBimodule [IsAntiLeibnizMul mulDual] :
    IsAntiLeibnizBimodule R (DualSpaceAlg mulDual) A
      (coadjLeft mulDual) (coadjLeft mulDual - coadjRight mulDual) where
  left_mul_act ξ₁ ξ₂ a := eq_of_forall_dualSpace_eq mulDual fun η ↦ by
    simp only [map_add, map_zero, dual_coadjLeft_apply]
    have h := DFunLike.congr_fun (anti_leibniz ξ₁ ξ₂ η) a
    simp only [DualSpaceAlg.add_apply, DualSpaceAlg.zero_apply] at h; linear_combination h
  left_right_act ξ₁ ξ₂ a := eq_of_forall_dualSpace_eq mulDual fun η ↦ by
    simp only [map_add, map_sub, map_zero, LinearMap.sub_apply, dual_coadjLeft_apply,
      dual_coadjRight_apply]
    have h1 := DFunLike.congr_fun (anti_leibniz ξ₁ ξ₂ η) a
    have h2 := DFunLike.congr_fun (anti_leibniz ξ₁ η ξ₂) a
    simp only [DualSpaceAlg.add_apply, DualSpaceAlg.zero_apply] at h1 h2
    linear_combination h1 - h2
  right_mul_act ξ₁ ξ₂ a := eq_of_forall_dualSpace_eq mulDual fun η ↦ by
    simp only [map_add, map_sub, map_zero, LinearMap.sub_apply, dual_coadjLeft_apply,
      dual_coadjRight_apply]
    have h1 := DFunLike.congr_fun (anti_leibniz ξ₁ ξ₂ η) a
    have h2 := DFunLike.congr_fun (anti_leibniz ξ₁ η ξ₂) a
    simp only [DualSpaceAlg.add_apply, DualSpaceAlg.zero_apply] at h1 h2
    rw [mul_mul_comm_left ξ₂ η ξ₁]; linear_combination h1 - h2

/-- Dual-space matched pair criterion: $(A, A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*,
\mathbf{l}_{A^*}^*, \mathbf{l}_{A^*}^* - \mathbf{r}_{A^*}^*)$ is a matched pair if and only if
the three compatibility equations on $A$ hold. -/
theorem isMatchedPair_dualSpaceAlg_iff [IsAntiLeibnizMul mulDual] :
    IsMatchedPair R A (DualSpaceAlg mulDual) (coregLeftDual mulDual) (coregRightDual mulDual)
      (coadjLeft mulDual) (coadjLeft mulDual - coadjRight mulDual) ↔
      (∀ (a₁ a₂ : A) (ξ : DualSpaceAlg mulDual),
        (coadjLeft mulDual - coadjRight mulDual) ξ (a₁ * a₂) +
          a₁ * (coadjLeft mulDual - coadjRight mulDual) ξ a₂ +
          a₂ * (coadjLeft mulDual - coadjRight mulDual) ξ a₁ +
          (coadjLeft mulDual - coadjRight mulDual) (coregLeftDual mulDual a₂ ξ) a₁ +
          (coadjLeft mulDual - coadjRight mulDual) (coregLeftDual mulDual a₁ ξ) a₂ = 0) ∧
      (∀ (a₁ a₂ : A) (ξ : DualSpaceAlg mulDual),
        coadjLeft mulDual ξ (a₁ * a₂) + coadjLeft mulDual ξ a₁ * a₂ +
          a₁ * coadjLeft mulDual ξ a₂ +
          coadjLeft mulDual (coregRightDual mulDual a₁ ξ) a₂ +
          (coadjLeft mulDual - coadjRight mulDual) (coregRightDual mulDual a₂ ξ) a₁ = 0) ∧
      (∀ (a₁ a₂ : A) (ξ : DualSpaceAlg mulDual),
        coadjRight mulDual ξ a₁ * a₂ -
          coadjLeft mulDual (rightActDual mulDual a₁ ξ) a₂ = 0) := by
  let lA := coregLeftDual mulDual; let rA := coregRightDual mulDual
  let lB := coadjLeft mulDual; let rB := coadjLeft mulDual - coadjRight mulDual
  have hlA : ∀ (η : DualSpaceAlg mulDual) (a x : A), η (a * x) = lA a η x := fun _ _ _ ↦ rfl
  have hrA : ∀ (η : DualSpaceAlg mulDual) (a x : A), η (x * a) = rightActDual mulDual a η x :=
    fun _ _ _ ↦ rfl
  have hm6_iff : (∀ ξ a₁ a₂, lB ξ a₁ * a₂ + lB (rA a₁ ξ) a₂ - rB ξ a₁ * a₂ - lB (lA a₁ ξ) a₂ = 0) ↔
      (∀ a₁ a₂ ξ, coadjRight mulDual ξ a₁ * a₂ - lB (rightActDual mulDual a₁ ξ) a₂ = 0) := by
    refine ⟨fun h a₁ a₂ ξ ↦ eq_of_forall_dualSpace_eq mulDual fun η ↦ ?_,
      fun h ξ a₁ a₂ ↦ eq_of_forall_dualSpace_eq mulDual fun η ↦ ?_⟩
    · have hx := congrArg η (h ξ a₁ a₂)
      simp only [lB, rB, rA, coregRightDual, LinearMap.sub_apply, sub_mul, map_sub, map_add,
        map_zero, dual_coadjLeft_apply] at hx ⊢
      linear_combination hx
    · have hx := congrArg η (h a₁ a₂ ξ)
      simp only [lB, rB, rA, coregRightDual, LinearMap.sub_apply, sub_mul, map_sub, map_add,
        map_zero, dual_coadjLeft_apply] at hx ⊢
      linear_combination hx
  refine ⟨fun h ↦ ⟨fun a₁ a₂ ξ ↦ h.mat4 ξ a₁ a₂, fun a₁ a₂ ξ ↦ h.mat5 ξ a₁ a₂,
    hm6_iff.mp h.mat6⟩, fun ⟨ht1, ht2, ht3⟩ ↦ ?_⟩
  have hm3 : ∀ a ξ₁ ξ₂, lA a ξ₁ * ξ₂ + lA (rB ξ₁ a) ξ₂ - rA a ξ₁ * ξ₂ - lA (lB ξ₁ a) ξ₂ = 0 :=
    fun a₁ ξ₁ ξ₂ ↦ DualSpaceAlg.ext fun a₂ ↦ by
      have hx := congrArg ξ₂ (ht3 a₁ a₂ ξ₁)
      simp only [map_sub, map_zero, hrA, dual_coadjRight_apply, dual_coadjLeft_apply] at hx
      simp only [lA, rA, lB, rB, coregRightDual, DualSpaceAlg.add_apply, DualSpaceAlg.sub_apply,
        DualSpaceAlg.zero_apply, LinearMap.sub_apply, sub_mul, coregLeftDual_apply, map_sub, hrA,
        dual_coadjRight_apply]
      linear_combination -hx
  have hm2 : ∀ a ξ₁ ξ₂,
      lA a (ξ₁ * ξ₂) + lA a ξ₁ * ξ₂ + ξ₁ * lA a ξ₂ + lA (rB ξ₁ a) ξ₂ + rA (rB ξ₂ a) ξ₁ = 0 :=
    fun a₁ ξ₁ ξ₂ ↦ DualSpaceAlg.ext fun a₂ ↦ by
      have hx := congrArg ξ₂ (ht2 a₁ a₂ ξ₁); have hy := congrArg ξ₂ (ht3 a₁ a₂ ξ₁)
      simp only [map_add, map_sub, map_zero, LinearMap.sub_apply, dual_coadjLeft_apply,
        dual_coadjRight_apply] at hx hy
      have hx3 : ξ₂ (a₁ * coadjLeft mulDual ξ₁ a₂) = (ξ₁ * lA a₁ ξ₂) a₂ := by
        rw [hlA, dual_coadjLeft_apply]
      have t5 : rA (rB ξ₂ a₁) ξ₁ a₂ = (rA a₂ ξ₁ * ξ₂) a₁ - (ξ₂ * rA a₂ ξ₁) a₁ := by
        have hsub : rA (rB ξ₂ a₁) ξ₁ a₂ =
            -((rA a₂ ξ₁) (coadjLeft mulDual ξ₂ a₁) - (rA a₂ ξ₁) (coadjRight mulDual ξ₂ a₁)) := by
          simp only [rA, rB, DualSpaceAlg.sub_apply, coregRightDual_apply, LinearMap.sub_apply,
            map_sub]
          ring
        rw [hsub, dual_coadjLeft_apply, dual_coadjRight_apply]; ring
      rw [hx3] at hx
      simp only [DualSpaceAlg.add_apply, DualSpaceAlg.zero_apply, t5]
      simp only [lA, rA, rB, coregRightDual, coregLeftDual_apply, LinearMap.sub_apply, sub_mul,
        map_sub, DualSpaceAlg.sub_apply] at hx hy ⊢
      linear_combination hx - hy
  have hm1 : ∀ a ξ₁ ξ₂,
      rA a (ξ₁ * ξ₂) + ξ₁ * rA a ξ₂ + ξ₂ * rA a ξ₁ + rA (lB ξ₂ a) ξ₁ + rA (lB ξ₁ a) ξ₂ = 0 :=
    fun a₂ ξ₁ ξ₂ ↦ DualSpaceAlg.ext fun a₁ ↦ by
      have hx := congrArg ξ₂ (ht2 a₂ a₁ ξ₁); have hy := congrArg ξ₂ (ht2 a₁ a₂ ξ₁)
      simp only [map_add, map_sub, map_zero, LinearMap.sub_apply, dual_coadjLeft_apply,
        dual_coadjRight_apply] at hx hy
      have hx3 : ξ₂ (a₂ * coadjLeft mulDual ξ₁ a₁) = (ξ₁ * lA a₂ ξ₂) a₁ := by
        rw [hlA, dual_coadjLeft_apply]
      have hy2 : ξ₂ (coadjLeft mulDual ξ₁ a₁ * a₂) = (ξ₁ * rightActDual mulDual a₂ ξ₂) a₁ := by
        rw [hrA, dual_coadjLeft_apply]
      have t4 : rA (lB ξ₂ a₂) ξ₁ a₁ = -(ξ₂ * rA a₁ ξ₁) a₂ := by
        have : rA (lB ξ₂ a₂) ξ₁ a₁ = -(rA a₁ ξ₁) (lB ξ₂ a₂) := by
          simp only [rA, coregRightDual_apply, map_sub]; ring
        rw [this, dual_coadjLeft_apply]
      have t5 : rA (lB ξ₁ a₂) ξ₂ a₁ =
          ξ₂ (coadjLeft mulDual ξ₁ a₂ * a₁) - ξ₂ (a₁ * coadjLeft mulDual ξ₁ a₂) := by
        simp only [rA, lB, coregRightDual_apply, map_sub]
      rw [hx3] at hx; rw [hy2] at hy
      simp only [DualSpaceAlg.add_apply, DualSpaceAlg.zero_apply, t4, t5]
      simp only [rA, coregRightDual, coregLeftDual_apply, rightActDual_apply, LinearMap.sub_apply,
        mul_sub, DualSpaceAlg.sub_apply] at hx hy ⊢
      linear_combination hx - hy
  exact ⟨inferInstance, inferInstance, hm1, hm2, hm3, fun ξ a₁ a₂ ↦ ht1 a₁ a₂ ξ,
    fun ξ a₁ a₂ ↦ ht2 a₁ a₂ ξ, hm6_iff.mpr ht3⟩
end DualActions

end Papers.arxiv_2412_20028
