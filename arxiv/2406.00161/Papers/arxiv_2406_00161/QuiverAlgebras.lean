module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import Mathlib.Algebra.Opposites
public import Mathlib.Algebra.RingQuot
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Five-Dimensional Quiver Algebras, Path Realizations, and Augmentations

This module formalizes the algebraic constructions of Section 3.3 (`Example 3.7` / `examp` and
`Remark 3.8`) of Gao, Liu, Liu, and Wang (`arXiv:2406.00161v1`):

1. **Concrete coordinate algebras**: $A = \mathbb{R}\mathcal{Q} / \langle a - a^2 \rangle$
   (`QuiverAlgA`, ordered basis $\{e_1, e_2, a, b, ab\}$) and $B = \mathbb{R}\mathcal{P}$
   (`QuiverAlgB`, ordered basis $\{\varepsilon_1, \varepsilon_2, \varepsilon_3, \alpha, \beta\}$),
   equipped with normed, complete, and Borel structures.
2. **Canonical quiver path-algebra realizations**: `QuiverQ` and `quiverQRel` with
   `quotientPathAlgebraQuiverQIso : RingQuot quiverQRel ≃ₐ[ℝ] QuiverAlgA`, and `QuiverP` with
   `pathAlgebraQuiverPIso : (TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ ≃ₐ[ℝ] QuiverAlgB`.
3. **Isomorphism, augmentations, and Jacobian**: $\omega : A \xrightarrow{\sim} B$
   (`quiverAlgIso`), inverse $\varpi = \omega^{-1}$ (`quiverAlgIsoInv`), vertex augmentations of
   $A$ and $B$, coordinate-sum linear maps `quiverCoordSumA` and `quiverCoordSumB`, and the
   $5 \times 5$ Jacobian identity $\det(\mathbf{J}) = 1$ (`det_jacobian_quiverAlgIsoInv`).

All declarations are placed inside `namespace Papers.«arxiv-2406.00161»`.
-/

public section

namespace Papers.arxiv_2406_00161

open scoped BigOperators Matrix
open TauCeti TauCeti.PathAlgebra

section ConcreteQuiverAlgebras

/-- Five-dimensional quotient path algebra $A = \mathbb{R}\mathcal{Q} / \langle a - a^2 \rangle$
with coordinates `(e1, e2, a, b, ab)` (`Example 3.7 (1)`). -/
@[ext]
structure QuiverAlgA where
  /-- Coefficient of vertex idempotent $e_1$. -/ e1 : ℝ
  /-- Coefficient of vertex idempotent $e_2$. -/ e2 : ℝ
  /-- Coefficient of idempotent loop $a$ ($a^2 = a$). -/ a : ℝ
  /-- Coefficient of arrow $b : 1 \to 2$. -/ b : ℝ
  /-- Coefficient of composite path $ab : 1 \to 2$. -/ ab : ℝ

/-- Five-dimensional path algebra $B = \mathbb{R}\mathcal{P}$ of
$\mathcal{P} = (1 \xrightarrow{\alpha} 2 \xleftarrow{\beta} 3)$ (`Example 3.7 (2)`). -/
@[ext]
structure QuiverAlgB where
  /-- Coefficient of vertex idempotent $\varepsilon_1$. -/ eps1 : ℝ
  /-- Coefficient of vertex idempotent $\varepsilon_2$. -/ eps2 : ℝ
  /-- Coefficient of vertex idempotent $\varepsilon_3$. -/ eps3 : ℝ
  /-- Coefficient of arrow $\alpha : 1 \to 2$. -/ alpha : ℝ
  /-- Coefficient of arrow $\beta : 3 \to 2$. -/ beta : ℝ

namespace QuiverAlgA

instance : Zero QuiverAlgA := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One QuiverAlgA := ⟨⟨1, 1, 0, 0, 0⟩⟩
instance : Add QuiverAlgA :=
  ⟨fun x y ↦ ⟨x.e1 + y.e1, x.e2 + y.e2, x.a + y.a, x.b + y.b, x.ab + y.ab⟩⟩
instance : Neg QuiverAlgA := ⟨fun x ↦ ⟨-x.e1, -x.e2, -x.a, -x.b, -x.ab⟩⟩
instance : Sub QuiverAlgA :=
  ⟨fun x y ↦ ⟨x.e1 - y.e1, x.e2 - y.e2, x.a - y.a, x.b - y.b, x.ab - y.ab⟩⟩
instance : SMul ℝ QuiverAlgA :=
  ⟨fun r x ↦ ⟨r * x.e1, r * x.e2, r * x.a, r * x.b, r * x.ab⟩⟩
instance : Mul QuiverAlgA :=
  ⟨fun x y ↦ ⟨x.e1 * y.e1, x.e2 * y.e2, x.e1 * y.a + x.a * y.e1 + x.a * y.a,
    x.e1 * y.b + x.b * y.e2, x.e1 * y.ab + x.ab * y.e2 + x.a * y.b + x.a * y.ab⟩⟩
instance : NatCast QuiverAlgA := ⟨fun n ↦ ⟨n, n, 0, 0, 0⟩⟩
instance : IntCast QuiverAlgA := ⟨fun z ↦ ⟨z, z, 0, 0, 0⟩⟩

@[simp] theorem zero_coords : (0 : QuiverAlgA).e1 = 0 ∧ (0 : QuiverAlgA).e2 = 0 ∧
    (0 : QuiverAlgA).a = 0 ∧ (0 : QuiverAlgA).b = 0 ∧ (0 : QuiverAlgA).ab = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem one_coords : (1 : QuiverAlgA).e1 = 1 ∧ (1 : QuiverAlgA).e2 = 1 ∧
    (1 : QuiverAlgA).a = 0 ∧ (1 : QuiverAlgA).b = 0 ∧ (1 : QuiverAlgA).ab = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem add_coords (x y : QuiverAlgA) :
    (x + y).e1 = x.e1 + y.e1 ∧ (x + y).e2 = x.e2 + y.e2 ∧ (x + y).a = x.a + y.a ∧
    (x + y).b = x.b + y.b ∧ (x + y).ab = x.ab + y.ab := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem neg_coords (x : QuiverAlgA) :
    (-x).e1 = -x.e1 ∧ (-x).e2 = -x.e2 ∧ (-x).a = -x.a ∧ (-x).b = -x.b ∧ (-x).ab = -x.ab :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem sub_coords (x y : QuiverAlgA) :
    (x - y).e1 = x.e1 - y.e1 ∧ (x - y).e2 = x.e2 - y.e2 ∧ (x - y).a = x.a - y.a ∧
    (x - y).b = x.b - y.b ∧ (x - y).ab = x.ab - y.ab := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem smul_coords (r : ℝ) (x : QuiverAlgA) :
    (r • x).e1 = r * x.e1 ∧ (r • x).e2 = r * x.e2 ∧ (r • x).a = r * x.a ∧
    (r • x).b = r * x.b ∧ (r • x).ab = r * x.ab := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem mul_coords (x y : QuiverAlgA) :
    (x * y).e1 = x.e1 * y.e1 ∧ (x * y).e2 = x.e2 * y.e2 ∧
    (x * y).a = x.e1 * y.a + x.a * y.e1 + x.a * y.a ∧
    (x * y).b = x.e1 * y.b + x.b * y.e2 ∧
    (x * y).ab = x.e1 * y.ab + x.ab * y.e2 + x.a * y.b + x.a * y.ab := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem natCast_coords (n : ℕ) : (n : QuiverAlgA).e1 = n ∧ (n : QuiverAlgA).e2 = n ∧
    (n : QuiverAlgA).a = 0 ∧ (n : QuiverAlgA).b = 0 ∧ (n : QuiverAlgA).ab = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem intCast_coords (z : ℤ) : (z : QuiverAlgA).e1 = z ∧ (z : QuiverAlgA).e2 = z ∧
    (z : QuiverAlgA).a = 0 ∧ (z : QuiverAlgA).b = 0 ∧ (z : QuiverAlgA).ab = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

instance : Ring QuiverAlgA :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp <;> ring, zero_add := fun _ ↦ by ext <;> simp
    add_zero := fun _ ↦ by ext <;> simp, nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> simp <;> ring
    left_distrib := fun _ _ _ ↦ by ext <;> simp <;> ring
    right_distrib := fun _ _ _ ↦ by ext <;> simp <;> ring
    zero_mul := fun _ ↦ by ext <;> simp, mul_zero := fun _ ↦ by ext <;> simp
    mul_assoc := fun _ _ _ ↦ by ext <;> simp <;> ring
    one_mul := fun _ ↦ by ext <;> simp, mul_one := fun _ ↦ by ext <;> simp
    natCast := NatCast.natCast, intCast := IntCast.intCast, natCast_zero := by ext <;> simp
    natCast_succ := fun _ ↦ by ext <;> simp, intCast_ofNat := fun _ ↦ by ext <;> simp
    intCast_negSucc := fun _ ↦ by ext <;> simp }

instance : Algebra ℝ QuiverAlgA :=
  { algebraMap := { toFun := fun r ↦ ⟨r, r, 0, 0, 0⟩, map_one' := by ext <;> simp
                    map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp
                    map_add' := fun _ _ ↦ by ext <;> simp }
    commutes' := fun _ _ ↦ by ext <;> simp <;> ring, smul_def' := fun _ _ ↦ by ext <;> simp }

@[simp] theorem algebraMap_coords (r : ℝ) :
    (algebraMap ℝ QuiverAlgA r).e1 = r ∧ (algebraMap ℝ QuiverAlgA r).e2 = r ∧
    (algebraMap ℝ QuiverAlgA r).a = 0 ∧ (algebraMap ℝ QuiverAlgA r).b = 0 ∧
    (algebraMap ℝ QuiverAlgA r).ab = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end QuiverAlgA

namespace QuiverAlgB

instance : Zero QuiverAlgB := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One QuiverAlgB := ⟨⟨1, 1, 1, 0, 0⟩⟩
instance : Add QuiverAlgB :=
  ⟨fun x y ↦ ⟨x.eps1 + y.eps1, x.eps2 + y.eps2, x.eps3 + y.eps3,
    x.alpha + y.alpha, x.beta + y.beta⟩⟩
instance : Neg QuiverAlgB := ⟨fun x ↦ ⟨-x.eps1, -x.eps2, -x.eps3, -x.alpha, -x.beta⟩⟩
instance : Sub QuiverAlgB :=
  ⟨fun x y ↦ ⟨x.eps1 - y.eps1, x.eps2 - y.eps2, x.eps3 - y.eps3,
    x.alpha - y.alpha, x.beta - y.beta⟩⟩
instance : SMul ℝ QuiverAlgB :=
  ⟨fun r x ↦ ⟨r * x.eps1, r * x.eps2, r * x.eps3, r * x.alpha, r * x.beta⟩⟩
instance : Mul QuiverAlgB :=
  ⟨fun x y ↦ ⟨x.eps1 * y.eps1, x.eps2 * y.eps2, x.eps3 * y.eps3,
    x.eps1 * y.alpha + x.alpha * y.eps2, x.eps3 * y.beta + x.beta * y.eps2⟩⟩
instance : NatCast QuiverAlgB := ⟨fun n ↦ ⟨n, n, n, 0, 0⟩⟩
instance : IntCast QuiverAlgB := ⟨fun z ↦ ⟨z, z, z, 0, 0⟩⟩

@[simp] theorem zero_coords : (0 : QuiverAlgB).eps1 = 0 ∧ (0 : QuiverAlgB).eps2 = 0 ∧
    (0 : QuiverAlgB).eps3 = 0 ∧ (0 : QuiverAlgB).alpha = 0 ∧ (0 : QuiverAlgB).beta = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem one_coords : (1 : QuiverAlgB).eps1 = 1 ∧ (1 : QuiverAlgB).eps2 = 1 ∧
    (1 : QuiverAlgB).eps3 = 1 ∧ (1 : QuiverAlgB).alpha = 0 ∧ (1 : QuiverAlgB).beta = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem add_coords (x y : QuiverAlgB) :
    (x + y).eps1 = x.eps1 + y.eps1 ∧ (x + y).eps2 = x.eps2 + y.eps2 ∧
    (x + y).eps3 = x.eps3 + y.eps3 ∧ (x + y).alpha = x.alpha + y.alpha ∧
    (x + y).beta = x.beta + y.beta := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem neg_coords (x : QuiverAlgB) :
    (-x).eps1 = -x.eps1 ∧ (-x).eps2 = -x.eps2 ∧ (-x).eps3 = -x.eps3 ∧
    (-x).alpha = -x.alpha ∧ (-x).beta = -x.beta := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem sub_coords (x y : QuiverAlgB) :
    (x - y).eps1 = x.eps1 - y.eps1 ∧ (x - y).eps2 = x.eps2 - y.eps2 ∧
    (x - y).eps3 = x.eps3 - y.eps3 ∧ (x - y).alpha = x.alpha - y.alpha ∧
    (x - y).beta = x.beta - y.beta := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem smul_coords (r : ℝ) (x : QuiverAlgB) :
    (r • x).eps1 = r * x.eps1 ∧ (r • x).eps2 = r * x.eps2 ∧ (r • x).eps3 = r * x.eps3 ∧
    (r • x).alpha = r * x.alpha ∧ (r • x).beta = r * x.beta := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem mul_coords (x y : QuiverAlgB) :
    (x * y).eps1 = x.eps1 * y.eps1 ∧ (x * y).eps2 = x.eps2 * y.eps2 ∧
    (x * y).eps3 = x.eps3 * y.eps3 ∧ (x * y).alpha = x.eps1 * y.alpha + x.alpha * y.eps2 ∧
    (x * y).beta = x.eps3 * y.beta + x.beta * y.eps2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem natCast_coords (n : ℕ) : (n : QuiverAlgB).eps1 = n ∧ (n : QuiverAlgB).eps2 = n ∧
    (n : QuiverAlgB).eps3 = n ∧ (n : QuiverAlgB).alpha = 0 ∧ (n : QuiverAlgB).beta = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem intCast_coords (z : ℤ) : (z : QuiverAlgB).eps1 = z ∧ (z : QuiverAlgB).eps2 = z ∧
    (z : QuiverAlgB).eps3 = z ∧ (z : QuiverAlgB).alpha = 0 ∧ (z : QuiverAlgB).beta = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

instance : Ring QuiverAlgB :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp <;> ring, zero_add := fun _ ↦ by ext <;> simp
    add_zero := fun _ ↦ by ext <;> simp, nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> simp <;> ring
    left_distrib := fun _ _ _ ↦ by ext <;> simp <;> ring
    right_distrib := fun _ _ _ ↦ by ext <;> simp <;> ring
    zero_mul := fun _ ↦ by ext <;> simp, mul_zero := fun _ ↦ by ext <;> simp
    mul_assoc := fun _ _ _ ↦ by ext <;> simp <;> ring
    one_mul := fun _ ↦ by ext <;> simp, mul_one := fun _ ↦ by ext <;> simp
    natCast := NatCast.natCast, intCast := IntCast.intCast, natCast_zero := by ext <;> simp
    natCast_succ := fun _ ↦ by ext <;> simp, intCast_ofNat := fun _ ↦ by ext <;> simp
    intCast_negSucc := fun _ ↦ by ext <;> simp }

instance : Algebra ℝ QuiverAlgB :=
  { algebraMap := { toFun := fun r ↦ ⟨r, r, r, 0, 0⟩, map_one' := by ext <;> simp
                    map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp
                    map_add' := fun _ _ ↦ by ext <;> simp }
    commutes' := fun _ _ ↦ by ext <;> simp <;> ring, smul_def' := fun _ _ ↦ by ext <;> simp }

@[simp] theorem algebraMap_coords (r : ℝ) :
    (algebraMap ℝ QuiverAlgB r).eps1 = r ∧ (algebraMap ℝ QuiverAlgB r).eps2 = r ∧
    (algebraMap ℝ QuiverAlgB r).eps3 = r ∧ (algebraMap ℝ QuiverAlgB r).alpha = 0 ∧
    (algebraMap ℝ QuiverAlgB r).beta = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end QuiverAlgB

/-- Coordinate linear equivalence `QuiverAlgA ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def quiverAlgAEquivFun : QuiverAlgA ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ![x.e1, x.e2, x.a, x.b, x.ab]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- Coordinate linear equivalence `QuiverAlgB ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def quiverAlgBEquivFun : QuiverAlgB ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ![x.eps1, x.eps2, x.eps3, x.alpha, x.beta]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

@[simp] theorem quiverAlgAEquivFun_apply (x : QuiverAlgA) :
    quiverAlgAEquivFun x = ![x.e1, x.e2, x.a, x.b, x.ab] := by rfl
@[simp] theorem quiverAlgAEquivFun_symm_apply (f : Fin 5 → ℝ) :
    quiverAlgAEquivFun.symm f = ⟨f 0, f 1, f 2, f 3, f 4⟩ := by rfl
@[simp] theorem quiverAlgBEquivFun_apply (x : QuiverAlgB) :
    quiverAlgBEquivFun x = ![x.eps1, x.eps2, x.eps3, x.alpha, x.beta] := by rfl
@[simp] theorem quiverAlgBEquivFun_symm_apply (f : Fin 5 → ℝ) :
    quiverAlgBEquivFun.symm f = ⟨f 0, f 1, f 2, f 3, f 4⟩ := by rfl

/-- Ordered `ℝ`-basis $\{e_1, e_2, a, b, ab\}$ of `QuiverAlgA` (`Example 3.7 (1)`). -/
noncomputable def basisQuiverAlgA : Module.Basis (Fin 5) ℝ QuiverAlgA :=
  Module.Basis.ofEquivFun quiverAlgAEquivFun

/-- Ordered `ℝ`-basis $\{\varepsilon_1, \varepsilon_2, \varepsilon_3, \alpha, \beta\}$ of
`QuiverAlgB` (`Example 3.7 (2)`). -/
noncomputable def basisQuiverAlgB : Module.Basis (Fin 5) ℝ QuiverAlgB :=
  Module.Basis.ofEquivFun quiverAlgBEquivFun

@[simp] theorem basisQuiverAlgA_equivFun : basisQuiverAlgA.equivFun = quiverAlgAEquivFun :=
  Module.Basis.equivFun_ofEquivFun quiverAlgAEquivFun
@[simp] theorem basisQuiverAlgB_equivFun : basisQuiverAlgB.equivFun = quiverAlgBEquivFun :=
  Module.Basis.equivFun_ofEquivFun quiverAlgBEquivFun

@[simp] theorem basisQuiverAlgA_apply (i : Fin 5) :
    basisQuiverAlgA i = quiverAlgAEquivFun.symm (Pi.single i 1) := by
  rw [← Basis.equivFun_symm_single basisQuiverAlgA, basisQuiverAlgA_equivFun]
@[simp] theorem basisQuiverAlgB_apply (i : Fin 5) :
    basisQuiverAlgB i = quiverAlgBEquivFun.symm (Pi.single i 1) := by
  rw [← Basis.equivFun_symm_single basisQuiverAlgB, basisQuiverAlgB_equivFun]

noncomputable instance : NormedAddCommGroup QuiverAlgA :=
  NormedAddCommGroup.induced QuiverAlgA (Fin 5 → ℝ) quiverAlgAEquivFun.toLinearMap
    quiverAlgAEquivFun.injective
noncomputable instance : NormedSpace ℝ QuiverAlgA :=
  NormedSpace.induced ℝ QuiverAlgA (Fin 5 → ℝ) quiverAlgAEquivFun.toLinearMap
noncomputable instance : NormedAddCommGroup QuiverAlgB :=
  NormedAddCommGroup.induced QuiverAlgB (Fin 5 → ℝ) quiverAlgBEquivFun.toLinearMap
    quiverAlgBEquivFun.injective
noncomputable instance : NormedSpace ℝ QuiverAlgB :=
  NormedSpace.induced ℝ QuiverAlgB (Fin 5 → ℝ) quiverAlgBEquivFun.toLinearMap

noncomputable instance : Module.Finite ℝ QuiverAlgA := Module.Finite.of_basis basisQuiverAlgA
noncomputable instance : Module.Finite ℝ QuiverAlgB := Module.Finite.of_basis basisQuiverAlgB
noncomputable instance : CompleteSpace QuiverAlgA := FiniteDimensional.completeSpace ℝ QuiverAlgA
noncomputable instance : CompleteSpace QuiverAlgB := FiniteDimensional.completeSpace ℝ QuiverAlgB
noncomputable instance : MeasurableSpace QuiverAlgA := borel QuiverAlgA
instance : BorelSpace QuiverAlgA := ⟨rfl⟩
noncomputable instance : MeasurableSpace QuiverAlgB := borel QuiverAlgB
instance : BorelSpace QuiverAlgB := ⟨rfl⟩

/-- Continuous coordinate equivalence `QuiverAlgA ≃L[ℝ] (Fin 5 → ℝ)`. -/
noncomputable def quiverAlgACLM : QuiverAlgA ≃L[ℝ] (Fin 5 → ℝ) :=
  quiverAlgAEquivFun.toContinuousLinearEquiv

/-- Continuous coordinate equivalence `QuiverAlgB ≃L[ℝ] (Fin 5 → ℝ)`. -/
noncomputable def quiverAlgBCLM : QuiverAlgB ≃L[ℝ] (Fin 5 → ℝ) :=
  quiverAlgBEquivFun.toContinuousLinearEquiv

@[simp] theorem quiverAlgACLM_apply (x : QuiverAlgA) :
    quiverAlgACLM x = quiverAlgAEquivFun x := by rfl
@[simp] theorem quiverAlgACLM_symm_apply (f : Fin 5 → ℝ) :
    quiverAlgACLM.symm f = quiverAlgAEquivFun.symm f := by rfl
@[simp] theorem quiverAlgBCLM_apply (x : QuiverAlgB) :
    quiverAlgBCLM x = quiverAlgBEquivFun x := by rfl
@[simp] theorem quiverAlgBCLM_symm_apply (f : Fin 5 → ℝ) :
    quiverAlgBCLM.symm f = quiverAlgBEquivFun.symm f := by rfl

/-- Both `QuiverAlgA` and `QuiverAlgB` have exact `ℝ`-dimension `5`. -/
theorem finrank_quiverAlgA_and_B :
    Module.finrank ℝ QuiverAlgA = 5 ∧ Module.finrank ℝ QuiverAlgB = 5 :=
  ⟨Module.finrank_eq_card_basis basisQuiverAlgA, Module.finrank_eq_card_basis basisQuiverAlgB⟩

/-- `QuiverAlgA` is genuinely non-commutative (`e₁ * b = b ≠ 0 = b * e₁`). -/
theorem quiverAlgA_not_comm : ¬ ∀ x y : QuiverAlgA, x * y = y * x := by
  intro hcomm
  have hb := congrArg QuiverAlgA.b (hcomm (basisQuiverAlgA 0) (basisQuiverAlgA 3))
  norm_num [basisQuiverAlgA_apply] at hb

/-- `QuiverAlgB` is genuinely non-commutative (`ε₁ * α = α ≠ 0 = α * ε₁`). -/
theorem quiverAlgB_not_comm : ¬ ∀ x y : QuiverAlgB, x * y = y * x := by
  intro hcomm
  have hα := congrArg QuiverAlgB.alpha (hcomm (basisQuiverAlgB 0) (basisQuiverAlgB 3))
  norm_num [basisQuiverAlgB_apply] at hα

/-- Explicit `ℝ`-algebra isomorphism $\omega : A \xrightarrow{\sim} B$ (`Example 3.7`). -/
def quiverAlgIso : QuiverAlgA ≃ₐ[ℝ] QuiverAlgB where
  toFun x := ⟨x.e1 + x.a, x.e2, x.e1, x.b + x.ab, x.b⟩
  invFun r := ⟨r.eps3, r.eps2, r.eps1 - r.eps3, r.beta, r.alpha - r.beta⟩
  left_inv x := by ext <;> ring
  right_inv r := by ext <;> ring
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

/-- Explicit inverse $\varpi = \omega^{-1} : B \xrightarrow{\sim} A$ (`Example 3.7`). -/
def quiverAlgIsoInv : QuiverAlgB ≃ₐ[ℝ] QuiverAlgA := quiverAlgIso.symm

@[simp] theorem quiverAlgIso_apply (x : QuiverAlgA) :
    quiverAlgIso x = ⟨x.e1 + x.a, x.e2, x.e1, x.b + x.ab, x.b⟩ := by rfl
@[simp] theorem quiverAlgIsoInv_apply (r : QuiverAlgB) :
    quiverAlgIsoInv r = ⟨r.eps3, r.eps2, r.eps1 - r.eps3, r.beta, r.alpha - r.beta⟩ := by rfl

end ConcreteQuiverAlgebras

section PathAlgebraRealizations

/-- Vertex set `{1, 2, 3}` of $\mathcal{P} = (1 \xrightarrow{\alpha} 2 \xleftarrow{\beta} 3)$
(`Example 3.7 (2)`). -/
inductive QuiverP : Type | v1 | v2 | v3 deriving DecidableEq

/-- Arrow type of $\mathcal{P}$ with $\alpha : 1 \to 2$ and $\beta : 3 \to 2$. -/
inductive QuiverPArrow : QuiverP → QuiverP → Type
  | alpha : QuiverPArrow .v1 .v2
  | beta : QuiverPArrow .v3 .v2

instance instFintypeQuiverP : Fintype QuiverP := ⟨{.v1, .v2, .v3}, fun v ↦ by cases v <;> simp⟩
instance : Quiver QuiverP := ⟨QuiverPArrow⟩

private def vtxP : QuiverP → QuiverAlgB
  | .v1 => ⟨1, 0, 0, 0, 0⟩ | .v2 => ⟨0, 1, 0, 0, 0⟩ | .v3 => ⟨0, 0, 1, 0, 0⟩
private def arrP : ∀ {a b : QuiverP}, (a ⟶ b) → QuiverAlgB
  | _, _, .alpha => ⟨0, 0, 0, 1, 0⟩ | _, _, .beta => ⟨0, 0, 0, 0, 1⟩
private def evalPathP : ∀ {a b : QuiverP}, _root_.Quiver.Path a b → QuiverAlgB
  | a, _, .nil => vtxP a | _, _, .cons p e => evalPathP p * arrP e

private theorem vtxP_mul_vtxP (u v : QuiverP) :
    vtxP u * vtxP v = if u = v then vtxP u else 0 := by cases u <;> cases v <;> ext <;> simp [vtxP]
private theorem arrP_mul_vtxP {a b : QuiverP} (e : a ⟶ b) : arrP e * vtxP b = arrP e := by
  cases e <;> ext <;> simp [vtxP, arrP]

private theorem vtxP_mul_evalPathP {a b : QuiverP} (p : _root_.Quiver.Path a b) :
    vtxP a * evalPathP p = evalPathP p := by
  induction p with
  | nil => simp [evalPathP, vtxP_mul_vtxP]
  | cons p e ih => rw [evalPathP, ← mul_assoc, ih]

private theorem evalPathP_mul_vtxP {a b : QuiverP} (p : _root_.Quiver.Path a b) :
    evalPathP p * vtxP b = evalPathP p := by
  induction p with
  | nil => simp [evalPathP, vtxP_mul_vtxP]
  | cons p e _ => rw [evalPathP, mul_assoc, arrP_mul_vtxP]

private theorem evalPathP_comp {a b c : QuiverP}
    (q : _root_.Quiver.Path c a) (p : _root_.Quiver.Path a b) :
    evalPathP (q.comp p) = evalPathP q * evalPathP p := by
  induction p with
  | nil => rw [_root_.Quiver.Path.comp_nil, evalPathP, evalPathP_mul_vtxP]
  | cons p e ih => rw [_root_.Quiver.Path.comp_cons, evalPathP, evalPathP, ih, mul_assoc]

private theorem evalPathP_toPath {a b : QuiverP} (e : a ⟶ b) : evalPathP e.toPath = arrP e := by
  cases e <;> ext <;> simp [_root_.Quiver.Hom.toPath, evalPathP, vtxP, arrP]

private theorem liftP_hcomp {a b c : QuiverP} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) :
    MulOpposite.op (evalPathP (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath QuiverP).2.2) *
      MulOpposite.op (evalPathP (⟨c, a, q⟩ : TauCeti.Quiver.TotalPath QuiverP).2.2) =
      MulOpposite.op (evalPathP (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath QuiverP).2.2) := by
  dsimp only; rw [← MulOpposite.op_mul, ← evalPathP_comp]

private theorem liftP_hzero {x y : TauCeti.Quiver.TotalPath QuiverP} (hne : y.2.1 ≠ x.1) :
    MulOpposite.op (evalPathP x.2.2) * MulOpposite.op (evalPathP y.2.2) = 0 := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_zero]; congr 1
  calc evalPathP y.2.2 * evalPathP x.2.2
      = evalPathP y.2.2 * (vtxP y.2.1 * vtxP x.1) * evalPathP x.2.2 := by
        rw [← mul_assoc, evalPathP_mul_vtxP, mul_assoc, vtxP_mul_evalPathP]
    _ = 0 := by rw [vtxP_mul_vtxP, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul]

private theorem liftP_hone_of_fintype (inst : Fintype QuiverP) :
    (@Finset.univ QuiverP inst).sum (fun v ↦ MulOpposite.op
      (evalPathP (⟨v, v, _root_.Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath QuiverP).2.2)) = 1 := by
  rw [Subsingleton.elim inst instFintypeQuiverP]
  have huniv : @Finset.univ QuiverP instFintypeQuiverP = {.v1, .v2, .v3} := rfl
  simp only [evalPathP]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← MulOpposite.op_add, ← MulOpposite.op_add, ← MulOpposite.op_one]
  congr 1; ext <;> simp [vtxP]

private noncomputable def liftQuiverP : TauCeti.pathAlgebra ℝ QuiverP →ₐ[ℝ] QuiverAlgBᵐᵒᵖ :=
  TauCeti.PathAlgebra.liftAlgHom ℝ (fun x ↦ MulOpposite.op (evalPathP x.2.2))
    liftP_hcomp liftP_hzero (liftP_hone_of_fintype (Fintype.ofFinite QuiverP))

private noncomputable def fwdQuiverP : (TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ →ₐ[ℝ] QuiverAlgB :=
  AlgHom.opComm liftQuiverP

private theorem fwdQuiverP_op_ofPath (x : TauCeti.Quiver.TotalPath QuiverP) :
    fwdQuiverP (MulOpposite.op (ofPath x)) = evalPathP x.2.2 := by
  change (liftQuiverP (ofPath x)).unop = evalPathP x.2.2
  rw [liftQuiverP, liftAlgHom_ofPath ℝ _ liftP_hcomp liftP_hzero, MulOpposite.unop_op]

private noncomputable def invQuiverPLin :
    QuiverAlgB →ₗ[ℝ] (TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ where
  toFun r := r.eps1 • MulOpposite.op (vertexIdempotent ℝ .v1) +
    r.eps2 • MulOpposite.op (vertexIdempotent ℝ .v2) +
    r.eps3 • MulOpposite.op (vertexIdempotent ℝ .v3) +
    r.alpha • MulOpposite.op (ofArrow (QuiverPArrow.alpha : QuiverP.v1 ⟶ QuiverP.v2)) +
    r.beta • MulOpposite.op (ofArrow (QuiverPArrow.beta : QuiverP.v3 ⟶ QuiverP.v2))
  map_add' x y := by simp only [QuiverAlgB.add_coords, add_smul]; abel
  map_smul' c x := by simp only [QuiverAlgB.smul_coords, RingHom.id_apply, smul_add, smul_smul]

private theorem fwdQuiverP_invQuiverPLin (r : QuiverAlgB) : fwdQuiverP (invQuiverPLin r) = r := by
  ext <;> simp [invQuiverPLin, vertexIdempotent_eq_ofPath, ofArrow_eq_ofPath,
    fwdQuiverP_op_ofPath, evalPathP_toPath, evalPathP, vtxP, arrP]

private theorem invQuiverPLin_fwdQuiverP (w : (TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ) :
    invQuiverPLin (fwdQuiverP w) = w := by
  have hop : ∀ u : TauCeti.pathAlgebra ℝ QuiverP,
      invQuiverPLin (fwdQuiverP (MulOpposite.op u)) = MulOpposite.op u := by
    intro u
    induction u using TauCeti.PathAlgebra.induction_linear with
    | zero => rw [MulOpposite.op_zero, map_zero, map_zero]
    | add f g ihf ihg => rw [MulOpposite.op_add, map_add, map_add, ihf, ihg]
    | single x c =>
      rcases x with ⟨s, t, p⟩
      rw [single_eq_smul_ofPath, MulOpposite.op_smul, map_smul, map_smul, fwdQuiverP_op_ofPath]
      congr 1
      induction p with
      | nil => cases s <;> simp [evalPathP, vtxP, invQuiverPLin, vertexIdempotent_eq_ofPath]
      | cons p e _ =>
        cases e <;> cases p with
        | nil =>
          simp [evalPathP, vtxP, arrP, invQuiverPLin, ofArrow_eq_ofPath, _root_.Quiver.Hom.toPath]
        | cons _ e' => cases e'
  simpa using hop w.unop

/-- Canonical `ℝ`-algebra isomorphism between `(TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ` (with
left-to-right path multiplication of `main.tex:1141`) and `QuiverAlgB` (`Example 3.7 (2)`). -/
noncomputable def pathAlgebraQuiverPIso :
    (TauCeti.pathAlgebra ℝ QuiverP)ᵐᵒᵖ ≃ₐ[ℝ] QuiverAlgB :=
  AlgEquiv.ofBijective fwdQuiverP
    ⟨fun x y hxy ↦ (invQuiverPLin_fwdQuiverP x).symm.trans
      ((congrArg invQuiverPLin hxy).trans (invQuiverPLin_fwdQuiverP y)),
     fun r ↦ ⟨invQuiverPLin r, fwdQuiverP_invQuiverPLin r⟩⟩

/-- Vertex set `{1, 2}` of $\mathcal{Q} = (a : 1 \to 1,\, b : 1 \to 2)$ (`Example 3.7 (1)`). -/
inductive QuiverQ : Type | u1 | u2 deriving DecidableEq

/-- Arrow type of $\mathcal{Q}$ with loop $a : 1 \to 1$ and arrow $b : 1 \to 2$. -/
inductive QuiverQArrow : QuiverQ → QuiverQ → Type
  | loopA : QuiverQArrow .u1 .u1
  | arrowB : QuiverQArrow .u1 .u2

instance instFintypeQuiverQ : Fintype QuiverQ := ⟨{.u1, .u2}, fun u ↦ by cases u <;> simp⟩
instance : Quiver QuiverQ := ⟨QuiverQArrow⟩

private def vtxQ : QuiverQ → QuiverAlgA | .u1 => ⟨1, 0, 0, 0, 0⟩ | .u2 => ⟨0, 1, 0, 0, 0⟩
private def arrQ : ∀ {a b : QuiverQ}, (a ⟶ b) → QuiverAlgA
  | _, _, .loopA => ⟨0, 0, 1, 0, 0⟩ | _, _, .arrowB => ⟨0, 0, 0, 1, 0⟩
private def evalPathQ : ∀ {a b : QuiverQ}, _root_.Quiver.Path a b → QuiverAlgA
  | a, _, .nil => vtxQ a | _, _, .cons p e => evalPathQ p * arrQ e

private theorem vtxQ_mul_vtxQ (u v : QuiverQ) :
    vtxQ u * vtxQ v = if u = v then vtxQ u else 0 := by cases u <;> cases v <;> ext <;> simp [vtxQ]
private theorem arrQ_mul_vtxQ {a b : QuiverQ} (e : a ⟶ b) : arrQ e * vtxQ b = arrQ e := by
  cases e <;> ext <;> simp [vtxQ, arrQ]

private theorem vtxQ_mul_evalPathQ {a b : QuiverQ} (p : _root_.Quiver.Path a b) :
    vtxQ a * evalPathQ p = evalPathQ p := by
  induction p with
  | nil => simp [evalPathQ, vtxQ_mul_vtxQ]
  | cons p e ih => rw [evalPathQ, ← mul_assoc, ih]

private theorem evalPathQ_mul_vtxQ {a b : QuiverQ} (p : _root_.Quiver.Path a b) :
    evalPathQ p * vtxQ b = evalPathQ p := by
  induction p with
  | nil => simp [evalPathQ, vtxQ_mul_vtxQ]
  | cons p e _ => rw [evalPathQ, mul_assoc, arrQ_mul_vtxQ]

private theorem evalPathQ_comp {a b c : QuiverQ}
    (q : _root_.Quiver.Path c a) (p : _root_.Quiver.Path a b) :
    evalPathQ (q.comp p) = evalPathQ q * evalPathQ p := by
  induction p with
  | nil => rw [_root_.Quiver.Path.comp_nil, evalPathQ, evalPathQ_mul_vtxQ]
  | cons p e ih => rw [_root_.Quiver.Path.comp_cons, evalPathQ, evalPathQ, ih, mul_assoc]

private theorem evalPathQ_toPath {a b : QuiverQ} (e : a ⟶ b) : evalPathQ e.toPath = arrQ e := by
  cases e <;> ext <;> simp [_root_.Quiver.Hom.toPath, evalPathQ, vtxQ, arrQ]

/-- Admissible ideal relation generating $\langle a - a^2 \rangle$ inside
`(TauCeti.pathAlgebra ℝ QuiverQ)ᵐᵒᵖ` (`Example 3.7 (1)`). -/
noncomputable def quiverQRel :
    (TauCeti.pathAlgebra ℝ QuiverQ)ᵐᵒᵖ → (TauCeti.pathAlgebra ℝ QuiverQ)ᵐᵒᵖ → Prop :=
  fun x y ↦ x = MulOpposite.op (ofArrow (QuiverQArrow.loopA : QuiverQ.u1 ⟶ QuiverQ.u1)) -
    (MulOpposite.op (ofArrow (QuiverQArrow.loopA : QuiverQ.u1 ⟶ QuiverQ.u1))) ^ 2 ∧ y = 0

private theorem liftQ_hcomp {a b c : QuiverQ} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) :
    MulOpposite.op (evalPathQ (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath QuiverQ).2.2) *
      MulOpposite.op (evalPathQ (⟨c, a, q⟩ : TauCeti.Quiver.TotalPath QuiverQ).2.2) =
      MulOpposite.op (evalPathQ (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath QuiverQ).2.2) := by
  dsimp only; rw [← MulOpposite.op_mul, ← evalPathQ_comp]

private theorem liftQ_hzero {x y : TauCeti.Quiver.TotalPath QuiverQ} (hne : y.2.1 ≠ x.1) :
    MulOpposite.op (evalPathQ x.2.2) * MulOpposite.op (evalPathQ y.2.2) = 0 := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_zero]; congr 1
  calc evalPathQ y.2.2 * evalPathQ x.2.2
      = evalPathQ y.2.2 * (vtxQ y.2.1 * vtxQ x.1) * evalPathQ x.2.2 := by
        rw [← mul_assoc, evalPathQ_mul_vtxQ, mul_assoc, vtxQ_mul_evalPathQ]
    _ = 0 := by rw [vtxQ_mul_vtxQ, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul]

private theorem liftQ_hone_of_fintype (inst : Fintype QuiverQ) :
    (@Finset.univ QuiverQ inst).sum (fun v ↦ MulOpposite.op
      (evalPathQ (⟨v, v, _root_.Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath QuiverQ).2.2)) = 1 := by
  rw [Subsingleton.elim inst instFintypeQuiverQ]
  have huniv : @Finset.univ QuiverQ instFintypeQuiverQ = {.u1, .u2} := rfl
  simp only [evalPathQ]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton,
    ← MulOpposite.op_add, ← MulOpposite.op_one]
  congr 1; ext <;> simp [vtxQ]

private noncomputable def liftQuiverQ : TauCeti.pathAlgebra ℝ QuiverQ →ₐ[ℝ] QuiverAlgAᵐᵒᵖ :=
  TauCeti.PathAlgebra.liftAlgHom ℝ (fun x ↦ MulOpposite.op (evalPathQ x.2.2))
    liftQ_hcomp liftQ_hzero (liftQ_hone_of_fintype (Fintype.ofFinite QuiverQ))

private noncomputable def fwdQuiverQ0 : (TauCeti.pathAlgebra ℝ QuiverQ)ᵐᵒᵖ →ₐ[ℝ] QuiverAlgA :=
  AlgHom.opComm liftQuiverQ

private theorem fwdQuiverQ0_op_ofPath (x : TauCeti.Quiver.TotalPath QuiverQ) :
    fwdQuiverQ0 (MulOpposite.op (ofPath x)) = evalPathQ x.2.2 := by
  change (liftQuiverQ (ofPath x)).unop = evalPathQ x.2.2
  rw [liftQuiverQ, liftAlgHom_ofPath ℝ _ liftQ_hcomp liftQ_hzero, MulOpposite.unop_op]

private theorem fwdQuiverQ0_rel : ∀ ⦃x y⦄, quiverQRel x y → fwdQuiverQ0 x = fwdQuiverQ0 y := by
  rintro x y ⟨rfl, rfl⟩
  rw [map_zero, map_sub, map_pow, ofArrow_eq_ofPath, fwdQuiverQ0_op_ofPath, evalPathQ_toPath]
  ext <;> simp [arrQ, sq]

private noncomputable def fwdQuiverQ : RingQuot quiverQRel →ₐ[ℝ] QuiverAlgA :=
  RingQuot.liftAlgHom ℝ ⟨fwdQuiverQ0, fwdQuiverQ0_rel⟩

private noncomputable def qEltE1 : RingQuot quiverQRel :=
  RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op (vertexIdempotent ℝ .u1))
private noncomputable def qEltE2 : RingQuot quiverQRel :=
  RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op (vertexIdempotent ℝ .u2))
private noncomputable def qEltA : RingQuot quiverQRel :=
  RingQuot.mkAlgHom ℝ quiverQRel
    (MulOpposite.op (ofArrow (QuiverQArrow.loopA : QuiverQ.u1 ⟶ QuiverQ.u1)))
private noncomputable def qEltB : RingQuot quiverQRel :=
  RingQuot.mkAlgHom ℝ quiverQRel
    (MulOpposite.op (ofArrow (QuiverQArrow.arrowB : QuiverQ.u1 ⟶ QuiverQ.u2)))

private theorem qEltA_mul_self : qEltA * qEltA = qEltA := by
  have hrel : RingQuot.mkAlgHom ℝ quiverQRel
      (MulOpposite.op (ofArrow (QuiverQArrow.loopA : QuiverQ.u1 ⟶ QuiverQ.u1)) -
        (MulOpposite.op (ofArrow (QuiverQArrow.loopA : QuiverQ.u1 ⟶ QuiverQ.u1))) ^ 2) =
      RingQuot.mkAlgHom ℝ quiverQRel 0 := RingQuot.mkAlgHom_rel ℝ ⟨rfl, rfl⟩
  rw [map_sub, map_pow, map_zero, sq] at hrel; exact (sub_eq_zero.mp hrel).symm

private noncomputable def invQuiverQLin : QuiverAlgA →ₗ[ℝ] RingQuot quiverQRel where
  toFun x := x.e1 • qEltE1 + x.e2 • qEltE2 + x.a • qEltA + x.b • qEltB + x.ab • (qEltA * qEltB)
  map_add' x y := by simp only [QuiverAlgA.add_coords, add_smul]; abel
  map_smul' c x := by simp only [QuiverAlgA.smul_coords, RingHom.id_apply, smul_add, smul_smul]

private theorem fwdQuiverQ_invQuiverQLin (x : QuiverAlgA) : fwdQuiverQ (invQuiverQLin x) = x := by
  ext <;> simp [invQuiverQLin, qEltE1, qEltE2, qEltA, qEltB, fwdQuiverQ, vertexIdempotent_eq_ofPath,
    ofArrow_eq_ofPath, fwdQuiverQ0_op_ofPath, evalPathQ_toPath, evalPathQ, vtxQ, arrQ]

private theorem invQuiverQLin_evalPathQ_mul_arrQ {s a b : QuiverQ}
    (p : _root_.Quiver.Path s a) (e : a ⟶ b) :
    invQuiverQLin (evalPathQ p * arrQ e) = invQuiverQLin (evalPathQ p) *
      RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op (ofArrow e)) := by
  have hmk : ∀ (u v : TauCeti.pathAlgebra ℝ QuiverQ),
      RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op u) *
        RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op v) =
        RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op (v * u)) :=
    fun u v ↦ (map_mul (RingQuot.mkAlgHom ℝ quiverQRel) _ _).symm
  cases e with
  | loopA =>
    have he2a : qEltE2 * qEltA = 0 := by
      simp [qEltE2, qEltA, hmk, ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne]
    have hba : qEltB * qEltA = 0 := by
      simp [qEltB, qEltA, hmk, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable]
    have he1a : qEltE1 * qEltA = qEltA := by simp [qEltE1, qEltA, hmk]
    have haba : (qEltA * qEltB) * qEltA = 0 := by rw [mul_assoc, hba, mul_zero]
    change invQuiverQLin (evalPathQ p * arrQ .loopA) = invQuiverQLin (evalPathQ p) * qEltA
    simp only [arrQ, invQuiverQLin, LinearMap.coe_mk, AddHom.coe_mk, QuiverAlgA.mul_coords,
      mul_zero, mul_one, add_zero, zero_add, zero_smul, add_mul, smul_mul_assoc,
      he1a, he2a, qEltA_mul_self, hba, haba, smul_zero, add_smul]
  | arrowB =>
    have he2b : qEltE2 * qEltB = 0 := by
      simp [qEltE2, qEltB, hmk, ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne]
    have hbb : qEltB * qEltB = 0 := by
      simp [qEltB, hmk, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable]
    have he1b : qEltE1 * qEltB = qEltB := by simp [qEltE1, qEltB, hmk]
    have habb : (qEltA * qEltB) * qEltB = 0 := by rw [mul_assoc, hbb, mul_zero]
    change invQuiverQLin (evalPathQ p * arrQ .arrowB) = invQuiverQLin (evalPathQ p) * qEltB
    simp only [arrQ, invQuiverQLin, LinearMap.coe_mk, AddHom.coe_mk, QuiverAlgA.mul_coords,
      mul_zero, mul_one, add_zero, zero_add, zero_smul, add_mul, smul_mul_assoc,
      he1b, he2b, hbb, habb, smul_zero]

private theorem invQuiverQLin_fwdQuiverQ (q : RingQuot quiverQRel) :
    invQuiverQLin (fwdQuiverQ q) = q := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℝ quiverQRel q
  have hop : ∀ u : TauCeti.pathAlgebra ℝ QuiverQ,
      invQuiverQLin (fwdQuiverQ (RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op u))) =
        RingQuot.mkAlgHom ℝ quiverQRel (MulOpposite.op u) := by
    intro u
    induction u using TauCeti.PathAlgebra.induction_linear with
    | zero => rw [MulOpposite.op_zero, map_zero, map_zero, map_zero]
    | add f g ihf ihg => rw [MulOpposite.op_add, map_add, map_add, map_add, ihf, ihg]
    | single x c =>
      rcases x with ⟨s, t, p⟩
      rw [single_eq_smul_ofPath, MulOpposite.op_smul, map_smul, map_smul, map_smul,
        fwdQuiverQ, RingQuot.liftAlgHom_mkAlgHom_apply, fwdQuiverQ0_op_ofPath]
      congr 1
      induction p with
      | nil =>
        cases s <;>
          simp [evalPathQ, vtxQ, invQuiverQLin, qEltE1, qEltE2, vertexIdempotent_eq_ofPath]
      | cons p e ih =>
        rw [evalPathQ, invQuiverQLin_evalPathQ_mul_arrQ, ih, ← ofArrow_mul_ofPath,
          MulOpposite.op_mul, map_mul]
  simpa using hop w.unop

/-- Canonical `ℝ`-algebra isomorphism between the quotient path algebra `RingQuot quiverQRel`
and `QuiverAlgA` (`Example 3.7 (1)`). -/
noncomputable def quotientPathAlgebraQuiverQIso : RingQuot quiverQRel ≃ₐ[ℝ] QuiverAlgA :=
  AlgEquiv.ofBijective fwdQuiverQ
    ⟨fun x y hxy ↦ (invQuiverQLin_fwdQuiverQ x).symm.trans
      ((congrArg invQuiverQLin hxy).trans (invQuiverQLin_fwdQuiverQ y)),
     fun x ↦ ⟨invQuiverQLin x, fwdQuiverQ_invQuiverQLin x⟩⟩

end PathAlgebraRealizations

section AugmentationsAndJacobian

/-- Vertex-`e₁` augmentation `QuiverAlgA →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugA : QuiverAlgA →ₐ[ℝ] ℝ :=
  { toFun := fun x ↦ x.e1 + x.a, map_one' := by simp, map_mul' := fun _ _ ↦ by simp; ring
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring, commutes' := fun _ ↦ by simp }

/-- Complementary idempotent `e₁ - a` augmentation `QuiverAlgA →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugACompl : QuiverAlgA →ₐ[ℝ] ℝ :=
  { toFun := fun x ↦ x.e1, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun _ ↦ by simp }

/-- Vertex-`e₂` augmentation `QuiverAlgA →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugAE2 : QuiverAlgA →ₐ[ℝ] ℝ :=
  { toFun := fun x ↦ x.e2, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun _ ↦ by simp }

/-- Vertex-`ε₁` augmentation `QuiverAlgB →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugB : QuiverAlgB →ₐ[ℝ] ℝ :=
  { toFun := fun r ↦ r.eps1, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun _ ↦ by simp }

/-- Vertex-`ε₂` augmentation `QuiverAlgB →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugBE2 : QuiverAlgB →ₐ[ℝ] ℝ :=
  { toFun := fun r ↦ r.eps2, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun _ ↦ by simp }

/-- Vertex-`ε₃` augmentation `QuiverAlgB →ₐ[ℝ] ℝ` (`Remark 3.8`). -/
def quiverAugBE3 : QuiverAlgB →ₐ[ℝ] ℝ :=
  { toFun := fun r ↦ r.eps3, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun _ ↦ by simp }

@[simp] theorem quiverAugA_apply (x : QuiverAlgA) : quiverAugA x = x.e1 + x.a := by rfl
@[simp] theorem quiverAugACompl_apply (x : QuiverAlgA) : quiverAugACompl x = x.e1 := by rfl
@[simp] theorem quiverAugAE2_apply (x : QuiverAlgA) : quiverAugAE2 x = x.e2 := by rfl
@[simp] theorem quiverAugB_apply (r : QuiverAlgB) : quiverAugB r = r.eps1 := by rfl
@[simp] theorem quiverAugBE2_apply (r : QuiverAlgB) : quiverAugBE2 r = r.eps2 := by rfl
@[simp] theorem quiverAugBE3_apply (r : QuiverAlgB) : quiverAugBE3 r = r.eps3 := by rfl

/-- Compatibility of all three primitive augmentations of `A` and `B` under `quiverAlgIso`. -/
theorem quiverAugB_comp_iso :
    quiverAugB.comp quiverAlgIso.toAlgHom = quiverAugA ∧
      quiverAugBE2.comp quiverAlgIso.toAlgHom = quiverAugAE2 ∧
      quiverAugBE3.comp quiverAlgIso.toAlgHom = quiverAugACompl := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> rfl

/-- Coordinate-sum `ℝ`-linear map $\phi : A \to \mathbb{R}$ (`Remark 3.8`, `main.tex:1226`). -/
def quiverCoordSumA : QuiverAlgA →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ x.e1 + x.e2 + x.a + x.b + x.ab
    map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring }

/-- Coordinate-sum `ℝ`-linear map $\varphi : B \to \mathbb{R}$ (`Remark 3.8`, `main.tex:1252`). -/
def quiverCoordSumB : QuiverAlgB →ₗ[ℝ] ℝ :=
  { toFun := fun r ↦ r.eps1 + r.eps2 + r.eps3 + r.alpha + r.beta
    map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring }

@[simp] theorem quiverCoordSumA_apply (x : QuiverAlgA) :
    quiverCoordSumA x = x.e1 + x.e2 + x.a + x.b + x.ab := by rfl
@[simp] theorem quiverCoordSumB_apply (r : QuiverAlgB) :
    quiverCoordSumB r = r.eps1 + r.eps2 + r.eps3 + r.alpha + r.beta := by rfl

/-- On vertex-spanned elements of `A` and `B`, `quiverCoordSumA` and `quiverCoordSumB` agree with
the sums of the vertex augmentations (`Remark 3.8`, `main.tex:1292–1293`). -/
theorem quiverCoordSum_eq_sum_vertexAugmentations (x : QuiverAlgA) (r : QuiverAlgB)
    (hx : x.b = 0 ∧ x.ab = 0) (hr : r.alpha = 0 ∧ r.beta = 0) :
    quiverCoordSumA x = quiverAugA x + quiverAugAE2 x ∧
      quiverCoordSumB r = quiverAugB r + quiverAugBE2 r + quiverAugBE3 r := by
  rcases hx with ⟨hxb, hxab⟩; rcases hr with ⟨hrα, hrβ⟩; simp [hxb, hxab, hrα, hrβ]; ring

/-- The $5 \times 5$ Jacobian matrix $\mathbf{J}$ of $\varpi : B \to A$ in `Remark 3.8`. -/
def jacobianMatrixQuiverIsoInv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, (1 : ℝ), 0, 0], ![0, 1, 0, 0, 0], ![1, 0, -1, 0, 0],
              ![0, 0, 0, 0, 1], ![0, 0, 0, 1, -1]]

/-- Matrix representation of `quiverAlgIsoInv` in `basisQuiverAlgB` and `basisQuiverAlgA`. -/
theorem toMatrix_quiverAlgIsoInv :
    LinearMap.toMatrix basisQuiverAlgB basisQuiverAlgA quiverAlgIsoInv.toLinearMap =
      jacobianMatrixQuiverIsoInv := by
  ext i j; rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply, basisQuiverAlgA_equivFun]
  fin_cases i <;> fin_cases j <;>
    simp [basisQuiverAlgB_apply, quiverAlgIsoInv_apply, jacobianMatrixQuiverIsoInv]

/-- **Remark 3.8 (`det(J) = 1`)**: The $5 \times 5$ Jacobian matrix $\mathbf{J}$ of $\varpi$
has determinant `1`. -/
theorem det_jacobian_quiverAlgIsoInv :
    (LinearMap.toMatrix basisQuiverAlgB basisQuiverAlgA quiverAlgIsoInv.toLinearMap).det = 1 := by
  rw [toMatrix_quiverAlgIsoInv]
  simp [jacobianMatrixQuiverIsoInv, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

end AugmentationsAndJacobian

end Papers.arxiv_2406_00161
