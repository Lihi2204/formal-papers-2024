module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Complex Commutative Associative Algebra Models

This file defines the 30 canonical $4$-dimensional complex commutative associative algebras
$\mathcal{A}_{01}$ through $\mathcal{A}_{30}$ (together with the auxiliary bases
$\mathcal{A}_{05}'$ and $\mathcal{A}_{07}'$), constructs the explicit complex algebra
isomorphisms $\mathcal{A}_{05} \simeq \mathcal{A}_{05}'$ and
$\mathcal{A}_{07} \simeq \mathcal{A}_{07}'$, and proves in Lean with standard axioms that the
30 canonical models are pairwise non-isomorphic.

## Main declarations

* `Papers.«arxiv-2410.07957».CommAssoc4Tag` and `Papers.«arxiv-2410.07957».CommAssoc4Vec`: tagged
  $4$-coordinate complex commutative associative algebra carrier with standard basis
  $e_1, e_2, e_3, e_4$.
* `Papers.«arxiv-2410.07957».A01`–`Papers.«arxiv-2410.07957».A30`, `A05Prime`, `A07Prime`, and
  `Papers.«arxiv-2410.07957».CommAssoc4Model`: the 30 canonical models and auxiliary bases.
* `Papers.«arxiv-2410.07957».a05EquivA05Prime` and `Papers.«arxiv-2410.07957».a07EquivA07Prime`:
  explicit algebra equivalences $\mathcal{A}_{05} \simeq \mathcal{A}_{05}'$ and
  $\mathcal{A}_{07} \simeq \mathcal{A}_{07}'$.
* `Papers.«arxiv-2410.07957».commAssoc4Model_not_equiv_of_ne` and
  `Papers.«arxiv-2410.07957».commAssoc4Model_nonempty_equiv_iff`: pairwise non-isomorphism across
  $\mathcal{A}_{01}, \ldots, \mathcal{A}_{30}$.

## Source correspondence

* Theorem 3.1 (lines 291–375 of `Poisson_algebras.tex`) ↔ `A01`–`A30`, `CommAssoc4Model`, and
  `commAssoc4Model_nonempty_equiv_iff`.
* Section 4 auxiliary model equivalences ($\mathcal{A}_{05}'$ at lines 1627–1632 and
  $\mathcal{A}_{07}'$ at lines 1747–1750) ↔ `a05EquivA05Prime`, `a07EquivA07Prime`.

## Formalization notes

None in the $4$-dimensional commutative associative model list or auxiliary equivalences.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ## Non-Unital Algebra Equivalence Helpers -/

section NonUnitalAlgEquivHelpers

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [Module R A] [Module R B]

/-- Build a canonical `A ≃ₙₐ[R] B` from mutually inverse `R`-linear multiplicative maps. -/
def mkNonUnitalAlgEquivOfLinear (toFun : A → B) (invFun : B → A)
    (left_inv : ∀ x, invFun (toFun x) = x)
    (right_inv : ∀ y, toFun (invFun y) = y)
    (map_add : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul : ∀ (c : R) x, toFun (c • x) = c • toFun x)
    (map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y) :
    A ≃ₙₐ[R] B where
  toFun := toFun
  invFun := invFun
  left_inv := left_inv
  right_inv := right_inv
  map_mul' := map_mul
  map_add' := map_add
  map_smul' := map_smul

@[simp, grind =]
theorem mkNonUnitalAlgEquivOfLinear_apply (toFun : A → B) (invFun : B → A)
    (h₁ h₂ h₃ h₄ h₅) (x : A) :
    mkNonUnitalAlgEquivOfLinear (R := R) toFun invFun h₁ h₂ h₃ h₄ h₅ x = toFun x :=
  rfl

theorem nonUnitalAlgEquiv_apply_eq_zero_iff (e : A ≃ₙₐ[R] B) {x : A} : e x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← e.symm_apply_apply x, h, map_zero], fun h => by rw [h, map_zero]⟩

end NonUnitalAlgEquivHelpers

/-! ## Concrete Four-Dimensional Complex Carrier -/

/-- Tag enumerating the 30 canonical $4$-dimensional complex commutative associative algebras
together with the auxiliary basis models $\mathcal{A}_{05}'$ and $\mathcal{A}_{07}'$. -/
inductive CommAssoc4Tag : Type
  | a01 | a02 | a03 | a04 | a05 | a05Prime | a06 | a07 | a07Prime | a08 | a09
  | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20
  | a21 | a22 | a23 | a24 | a25 | a26 | a27 | a28 | a29 | a30
  deriving DecidableEq, Repr

/-- Explicit $4$-coordinate complex vector carrier for a tagged commutative associative algebra
with standard basis $e_1, e_2, e_3, e_4$. -/
@[ext]
structure CommAssoc4Vec (t : CommAssoc4Tag) where
  /-- Coordinate along $e_1$. -/
  x₁ : ℂ
  /-- Coordinate along $e_2$. -/
  x₂ : ℂ
  /-- Coordinate along $e_3$. -/
  x₃ : ℂ
  /-- Coordinate along $e_4$. -/
  x₄ : ℂ

namespace CommAssoc4Vec

section LinearStructure

variable {t : CommAssoc4Tag}

instance : Zero (CommAssoc4Vec t) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (CommAssoc4Vec t) :=
  ⟨fun x y => ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃, x.x₄ + y.x₄⟩⟩
instance : Neg (CommAssoc4Vec t) := ⟨fun x => ⟨-x.x₁, -x.x₂, -x.x₃, -x.x₄⟩⟩
instance : Sub (CommAssoc4Vec t) :=
  ⟨fun x y => ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃, x.x₄ - y.x₄⟩⟩
instance : SMul ℕ (CommAssoc4Vec t) := ⟨fun n x => ⟨n • x.x₁, n • x.x₂, n • x.x₃, n • x.x₄⟩⟩
instance : SMul ℤ (CommAssoc4Vec t) := ⟨fun n x => ⟨n • x.x₁, n • x.x₂, n • x.x₃, n • x.x₄⟩⟩
instance : SMul ℂ (CommAssoc4Vec t) := ⟨fun c x => ⟨c * x.x₁, c * x.x₂, c * x.x₃, c * x.x₄⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : CommAssoc4Vec t).x₁ = 0 := rfl
@[simp, grind =] theorem zero_x₂ : (0 : CommAssoc4Vec t).x₂ = 0 := rfl
@[simp, grind =] theorem zero_x₃ : (0 : CommAssoc4Vec t).x₃ = 0 := rfl
@[simp, grind =] theorem zero_x₄ : (0 : CommAssoc4Vec t).x₄ = 0 := rfl

@[simp, grind =] theorem add_x₁ (x y : CommAssoc4Vec t) : (x + y).x₁ = x.x₁ + y.x₁ := rfl
@[simp, grind =] theorem add_x₂ (x y : CommAssoc4Vec t) : (x + y).x₂ = x.x₂ + y.x₂ := rfl
@[simp, grind =] theorem add_x₃ (x y : CommAssoc4Vec t) : (x + y).x₃ = x.x₃ + y.x₃ := rfl
@[simp, grind =] theorem add_x₄ (x y : CommAssoc4Vec t) : (x + y).x₄ = x.x₄ + y.x₄ := rfl

@[simp, grind =] theorem neg_x₁ (x : CommAssoc4Vec t) : (-x).x₁ = -x.x₁ := rfl
@[simp, grind =] theorem neg_x₂ (x : CommAssoc4Vec t) : (-x).x₂ = -x.x₂ := rfl
@[simp, grind =] theorem neg_x₃ (x : CommAssoc4Vec t) : (-x).x₃ = -x.x₃ := rfl
@[simp, grind =] theorem neg_x₄ (x : CommAssoc4Vec t) : (-x).x₄ = -x.x₄ := rfl

@[simp, grind =] theorem sub_x₁ (x y : CommAssoc4Vec t) : (x - y).x₁ = x.x₁ - y.x₁ := rfl
@[simp, grind =] theorem sub_x₂ (x y : CommAssoc4Vec t) : (x - y).x₂ = x.x₂ - y.x₂ := rfl
@[simp, grind =] theorem sub_x₃ (x y : CommAssoc4Vec t) : (x - y).x₃ = x.x₃ - y.x₃ := rfl
@[simp, grind =] theorem sub_x₄ (x y : CommAssoc4Vec t) : (x - y).x₄ = x.x₄ - y.x₄ := rfl

@[simp, grind =] theorem smul_x₁ (c : ℂ) (x : CommAssoc4Vec t) : (c • x).x₁ = c * x.x₁ := rfl
@[simp, grind =] theorem smul_x₂ (c : ℂ) (x : CommAssoc4Vec t) : (c • x).x₂ = c * x.x₂ := rfl
@[simp, grind =] theorem smul_x₃ (c : ℂ) (x : CommAssoc4Vec t) : (c • x).x₃ = c * x.x₃ := rfl
@[simp, grind =] theorem smul_x₄ (c : ℂ) (x : CommAssoc4Vec t) : (c • x).x₄ = c * x.x₄ := rfl

instance : AddCommGroup (CommAssoc4Vec t) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> change (0 : ℕ) • _ = 0 <;> simp
  nsmul_succ n x := by ext <;> change (n + 1 : ℕ) • _ = n • _ + _ <;> simp [add_mul]
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> change (0 : ℤ) • _ = 0 <;> simp
  zsmul_succ' n x := by
    ext <;> change (Int.ofNat n.succ) • _ = (Int.ofNat n) • _ + _ <;> simp [add_mul]
  zsmul_neg' n x := by
    ext <;> change (Int.negSucc n) • _ = -((Int.ofNat n.succ) • _) <;>
      simp [Int.negSucc_eq] <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  add_comm x y := by ext <;> simp [add_comm]

instance : Module ℂ (CommAssoc4Vec t) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- First standard basis vector $e_1$. -/
def e₁ : CommAssoc4Vec t := ⟨1, 0, 0, 0⟩
/-- Second standard basis vector $e_2$. -/
def e₂ : CommAssoc4Vec t := ⟨0, 1, 0, 0⟩
/-- Third standard basis vector $e_3$. -/
def e₃ : CommAssoc4Vec t := ⟨0, 0, 1, 0⟩
/-- Fourth standard basis vector $e_4$. -/
def e₄ : CommAssoc4Vec t := ⟨0, 0, 0, 1⟩

@[simp] theorem e₁_x₁ : (e₁ : CommAssoc4Vec t).x₁ = 1 := rfl
@[simp] theorem e₁_x₂ : (e₁ : CommAssoc4Vec t).x₂ = 0 := rfl
@[simp] theorem e₁_x₃ : (e₁ : CommAssoc4Vec t).x₃ = 0 := rfl
@[simp] theorem e₁_x₄ : (e₁ : CommAssoc4Vec t).x₄ = 0 := rfl

@[simp] theorem e₂_x₁ : (e₂ : CommAssoc4Vec t).x₁ = 0 := rfl
@[simp] theorem e₂_x₂ : (e₂ : CommAssoc4Vec t).x₂ = 1 := rfl
@[simp] theorem e₂_x₃ : (e₂ : CommAssoc4Vec t).x₃ = 0 := rfl
@[simp] theorem e₂_x₄ : (e₂ : CommAssoc4Vec t).x₄ = 0 := rfl

@[simp] theorem e₃_x₁ : (e₃ : CommAssoc4Vec t).x₁ = 0 := rfl
@[simp] theorem e₃_x₂ : (e₃ : CommAssoc4Vec t).x₂ = 0 := rfl
@[simp] theorem e₃_x₃ : (e₃ : CommAssoc4Vec t).x₃ = 1 := rfl
@[simp] theorem e₃_x₄ : (e₃ : CommAssoc4Vec t).x₄ = 0 := rfl

@[simp] theorem e₄_x₁ : (e₄ : CommAssoc4Vec t).x₁ = 0 := rfl
@[simp] theorem e₄_x₂ : (e₄ : CommAssoc4Vec t).x₂ = 0 := rfl
@[simp] theorem e₄_x₃ : (e₄ : CommAssoc4Vec t).x₃ = 0 := rfl
@[simp] theorem e₄_x₄ : (e₄ : CommAssoc4Vec t).x₄ = 1 := rfl

theorem eq_sum_basis (x : CommAssoc4Vec t) :
    x = x.x₁ • e₁ + x.x₂ • e₂ + x.x₃ • e₃ + x.x₄ • e₄ := by
  ext <;> simp

/-- Linear equivalence with `Fin 4 → ℂ` mapping `e₁, e₂, e₃, e₄` to standard coordinates. -/
def toFin4LinearEquiv (t : CommAssoc4Tag) : CommAssoc4Vec t ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x.x₁, x.x₂, x.x₃, x.x₄]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

/-- Canonical `4`-element complex basis `(e₁, e₂, e₃, e₄)` of `CommAssoc4Vec t`. -/
noncomputable def basis (t : CommAssoc4Tag) : Module.Basis (Fin 4) ℂ (CommAssoc4Vec t) :=
  (Pi.basisFun ℂ (Fin 4)).map (toFin4LinearEquiv t).symm

@[simp, grind =]
theorem basis_zero (t : CommAssoc4Tag) : basis t 0 = e₁ := by
  ext <;> simp [basis, toFin4LinearEquiv]

@[simp, grind =]
theorem basis_one (t : CommAssoc4Tag) : basis t 1 = e₂ := by
  ext <;> simp [basis, toFin4LinearEquiv]

@[simp, grind =]
theorem basis_two (t : CommAssoc4Tag) : basis t 2 = e₃ := by
  ext <;> simp [basis, toFin4LinearEquiv]

@[simp, grind =]
theorem basis_three (t : CommAssoc4Tag) : basis t 3 = e₄ := by
  ext <;> simp [basis, toFin4LinearEquiv]

instance : FiniteDimensional ℂ (CommAssoc4Vec t) :=
  Module.Finite.equiv (toFin4LinearEquiv t).symm

instance : Module.Free ℂ (CommAssoc4Vec t) :=
  Module.Free.of_basis (basis t)

@[simp, grind =]
theorem finrank_eq_four (t : CommAssoc4Tag) : Module.finrank ℂ (CommAssoc4Vec t) = 4 := by
  rw [Module.finrank_eq_card_basis (basis t), Fintype.card_fin]

theorem linearIndependent_basis (t : CommAssoc4Tag) :
    LinearIndependent ℂ ![e₁ (t := t), e₂, e₃, e₄] := by
  have h : (![e₁ (t := t), e₂, e₃, e₄] : Fin 4 → CommAssoc4Vec t) = ⇑(basis t) := by
    funext i
    fin_cases i <;> simp
  rw [h]
  exact (basis t).linearIndependent

end LinearStructure

section Multiplication

/-- Coordinatewise bilinear multiplication for each $4$-dimensional complex commutative
associative algebra tag. -/
def mulVec : ∀ t : CommAssoc4Tag, CommAssoc4Vec t → CommAssoc4Vec t → CommAssoc4Vec t
  | .a01, _, _ => ⟨0, 0, 0, 0⟩
  | .a02, x, y => ⟨0, x.x₁ * y.x₁, 0, 0⟩
  | .a03, x, y => ⟨0, 0, x.x₁ * y.x₁ + x.x₂ * y.x₂, 0⟩
  | .a04, x, y => ⟨0, x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0⟩
  | .a05, x, y => ⟨0, 0, -(x.x₁ * y.x₁) + x.x₂ * y.x₂, x.x₁ * y.x₂ + x.x₂ * y.x₁⟩
  | .a05Prime, x, y => ⟨0, 0, x.x₁ * y.x₁, x.x₂ * y.x₂⟩
  | .a06, x, y => ⟨0, 0, x.x₂ * y.x₂, x.x₁ * y.x₂ + x.x₂ * y.x₁⟩
  | .a07, x, y => ⟨0, 0, 0, x.x₁ * y.x₁ + x.x₂ * y.x₂ + x.x₃ * y.x₃⟩
  | .a07Prime, x, y => ⟨0, 0, 0, (x.x₁ * y.x₂ + x.x₂ * y.x₁) + x.x₃ * y.x₃⟩
  | .a08, x, y => ⟨0, x.x₁ * y.x₁, 0, (x.x₁ * y.x₂ + x.x₂ * y.x₁) + x.x₃ * y.x₃⟩
  | .a09, x, y =>
      ⟨0, x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
        (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂⟩
  | .a10, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, x.x₄ * y.x₄⟩
  | .a11, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, x.x₃ * y.x₄ + x.x₄ * y.x₃⟩
  | .a12, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₃ * y.x₃,
        x.x₃ * y.x₄ + x.x₄ * y.x₃⟩
  | .a13, x, y =>
      ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂,
        x.x₂ * y.x₄ + x.x₄ * y.x₂⟩
  | .a14, x, y =>
      ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂,
        (x.x₂ * y.x₄ + x.x₄ * y.x₂) + x.x₃ * y.x₃⟩
  | .a15, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁,
        x.x₁ * y.x₄ + x.x₄ * y.x₁⟩
  | .a16, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
        (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂, x.x₁ * y.x₄ + x.x₄ * y.x₁⟩
  | .a17, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
        (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂,
        (x.x₁ * y.x₄ + x.x₄ * y.x₁) + (x.x₂ * y.x₃ + x.x₃ * y.x₂)⟩
  | .a18, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁,
        (x.x₁ * y.x₄ + x.x₄ * y.x₁) + x.x₂ * y.x₂ + x.x₃ * y.x₃⟩
  | .a19, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, 0⟩
  | .a20, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂, 0⟩
  | .a21, x, y => ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁, 0⟩
  | .a22, x, y =>
      ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
        (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂, 0⟩
  | .a23, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, 0, 0⟩
  | .a24, x, y => ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, 0, x.x₃ * y.x₃⟩
  | .a25, x, y => ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0, 0⟩
  | .a26, x, y => ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0, x.x₃ * y.x₃⟩
  | .a27, x, y => ⟨x.x₁ * y.x₁, 0, 0, 0⟩
  | .a28, x, y => ⟨x.x₁ * y.x₁, 0, 0, x.x₂ * y.x₃ + x.x₃ * y.x₂⟩
  | .a29, x, y => ⟨x.x₁ * y.x₁, 0, x.x₂ * y.x₂, 0⟩
  | .a30, x, y => ⟨x.x₁ * y.x₁, 0, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂⟩

instance {t : CommAssoc4Tag} : Mul (CommAssoc4Vec t) := ⟨mulVec t⟩

theorem mul_def {t : CommAssoc4Tag} (x y : CommAssoc4Vec t) : x * y = mulVec t x y := rfl

instance {t : CommAssoc4Tag} : NonUnitalCommRing (CommAssoc4Vec t) where
  left_distrib x y z := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring
  right_distrib x y z := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring
  zero_mul x := by cases t <;> ext <;> simp [mul_def, mulVec]
  mul_zero x := by cases t <;> ext <;> simp [mul_def, mulVec]
  mul_assoc x y z := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring
  mul_comm x y := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring

instance {t : CommAssoc4Tag} : IsScalarTower ℂ (CommAssoc4Vec t) (CommAssoc4Vec t) where
  smul_assoc c x y := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring

instance {t : CommAssoc4Tag} : SMulCommClass ℂ (CommAssoc4Vec t) (CommAssoc4Vec t) where
  smul_comm c x y := by cases t <;> ext <;> simp [mul_def, mulVec] <;> ring

end Multiplication

end CommAssoc4Vec

/-! ## Named Models and Indexed Canonical Family -/

/-- Canonical $4$-dimensional trivial complex commutative associative algebra $\mathcal{A}_{01}$. -/
abbrev A01 : Type := CommAssoc4Vec .a01
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{02}$. -/
abbrev A02 : Type := CommAssoc4Vec .a02
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{03}$. -/
abbrev A03 : Type := CommAssoc4Vec .a03
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{04}$. -/
abbrev A04 : Type := CommAssoc4Vec .a04
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{05}$. -/
abbrev A05 : Type := CommAssoc4Vec .a05
/-- Auxiliary $4$-dimensional complex commutative associative algebra $\mathcal{A}_{05}'$
with $e_1^2 = e_3$ and $e_2^2 = e_4$. -/
abbrev A05Prime : Type := CommAssoc4Vec .a05Prime
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{06}$. -/
abbrev A06 : Type := CommAssoc4Vec .a06
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{07}$. -/
abbrev A07 : Type := CommAssoc4Vec .a07
/-- Auxiliary $4$-dimensional complex commutative associative algebra $\mathcal{A}_{07}'$
with $e_1 \cdot e_2 = e_4$ and $e_3^2 = e_4$. -/
abbrev A07Prime : Type := CommAssoc4Vec .a07Prime
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{08}$. -/
abbrev A08 : Type := CommAssoc4Vec .a08
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{09}$. -/
abbrev A09 : Type := CommAssoc4Vec .a09
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{10}$. -/
abbrev A10 : Type := CommAssoc4Vec .a10
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{11}$. -/
abbrev A11 : Type := CommAssoc4Vec .a11
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{12}$. -/
abbrev A12 : Type := CommAssoc4Vec .a12
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{13}$. -/
abbrev A13 : Type := CommAssoc4Vec .a13
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{14}$. -/
abbrev A14 : Type := CommAssoc4Vec .a14
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{15}$. -/
abbrev A15 : Type := CommAssoc4Vec .a15
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{16}$. -/
abbrev A16 : Type := CommAssoc4Vec .a16
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{17}$. -/
abbrev A17 : Type := CommAssoc4Vec .a17
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{18}$. -/
abbrev A18 : Type := CommAssoc4Vec .a18
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{19}$. -/
abbrev A19 : Type := CommAssoc4Vec .a19
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{20}$. -/
abbrev A20 : Type := CommAssoc4Vec .a20
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{21}$. -/
abbrev A21 : Type := CommAssoc4Vec .a21
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{22}$. -/
abbrev A22 : Type := CommAssoc4Vec .a22
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{23}$. -/
abbrev A23 : Type := CommAssoc4Vec .a23
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{24}$. -/
abbrev A24 : Type := CommAssoc4Vec .a24
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{25}$. -/
abbrev A25 : Type := CommAssoc4Vec .a25
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{26}$. -/
abbrev A26 : Type := CommAssoc4Vec .a26
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{27}$. -/
abbrev A27 : Type := CommAssoc4Vec .a27
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{28}$. -/
abbrev A28 : Type := CommAssoc4Vec .a28
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{29}$. -/
abbrev A29 : Type := CommAssoc4Vec .a29
/-- Canonical $4$-dimensional complex commutative associative algebra $\mathcal{A}_{30}$. -/
abbrev A30 : Type := CommAssoc4Vec .a30

/-- Map from `Fin 30` (`0` through `29`) to the 30 canonical tags `.a01` through `.a30`. -/
def commAssoc4CanonicalTag : Fin 30 → CommAssoc4Tag
  | ⟨0, _⟩ => .a01 | ⟨1, _⟩ => .a02 | ⟨2, _⟩ => .a03 | ⟨3, _⟩ => .a04 | ⟨4, _⟩ => .a05
  | ⟨5, _⟩ => .a06 | ⟨6, _⟩ => .a07 | ⟨7, _⟩ => .a08 | ⟨8, _⟩ => .a09 | ⟨9, _⟩ => .a10
  | ⟨10, _⟩ => .a11 | ⟨11, _⟩ => .a12 | ⟨12, _⟩ => .a13 | ⟨13, _⟩ => .a14 | ⟨14, _⟩ => .a15
  | ⟨15, _⟩ => .a16 | ⟨16, _⟩ => .a17 | ⟨17, _⟩ => .a18 | ⟨18, _⟩ => .a19 | ⟨19, _⟩ => .a20
  | ⟨20, _⟩ => .a21 | ⟨21, _⟩ => .a22 | ⟨22, _⟩ => .a23 | ⟨23, _⟩ => .a24 | ⟨24, _⟩ => .a25
  | ⟨25, _⟩ => .a26 | ⟨26, _⟩ => .a27 | ⟨27, _⟩ => .a28 | ⟨28, _⟩ => .a29
  | ⟨_ + 29, _⟩ => .a30

/-- Indexed family of the 30 canonical $4$-dimensional complex commutative associative algebras
$\mathcal{A}_{01}$ (`k = 0`) through $\mathcal{A}_{30}$ (`k = 29`). -/
abbrev CommAssoc4Model (k : Fin 30) : Type :=
  CommAssoc4Vec (commAssoc4CanonicalTag k)

theorem finrank_commAssoc4Model (k : Fin 30) :
    Module.finrank ℂ (CommAssoc4Model k) = 4 :=
  CommAssoc4Vec.finrank_eq_four (commAssoc4CanonicalTag k)

/-! ## Explicit Auxiliary Isomorphisms $\mathcal{A}_{05} \simeq \mathcal{A}_{05}'$ and
$\mathcal{A}_{07} \simeq \mathcal{A}_{07}'$ -/

/-- Explicit complex non-unital algebra isomorphism $\mathcal{A}_{05} \simeq \mathcal{A}_{05}'$. -/
noncomputable def a05EquivA05Prime : A05 ≃ₙₐ[ℂ] A05Prime :=
  mkNonUnitalAlgEquivOfLinear
    (fun x =>
      ⟨-Complex.I * x.x₁ + x.x₂,
       Complex.I * x.x₁ + x.x₂,
       x.x₃ - Complex.I * x.x₄,
       x.x₃ + Complex.I * x.x₄⟩)
    (fun y =>
      ⟨(Complex.I / 2) * (y.x₁ - y.x₂),
       (1 / 2 : ℂ) * (y.x₁ + y.x₂),
       (1 / 2 : ℂ) * (y.x₃ + y.x₄),
       (Complex.I / 2) * (y.x₃ - y.x₄)⟩)
    (fun x => by ext <;> dsimp <;> ring_nf <;> simp [Complex.I_sq])
    (fun y => by ext <;> dsimp <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
    (fun x y => by ext <;> simp <;> ring)
    (fun c x => by ext <;> simp <;> ring)
    (fun x y => by
      ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] <;>
        ring_nf <;> simp [Complex.I_sq])

/-- Explicit complex non-unital algebra isomorphism $\mathcal{A}_{07} \simeq \mathcal{A}_{07}'$. -/
noncomputable def a07EquivA07Prime : A07 ≃ₙₐ[ℂ] A07Prime :=
  mkNonUnitalAlgEquivOfLinear
    (fun x =>
      ⟨x.x₁ - Complex.I * x.x₂,
       (1 / 2 : ℂ) * (x.x₁ + Complex.I * x.x₂),
       x.x₃,
       x.x₄⟩)
    (fun y =>
      ⟨(1 / 2 : ℂ) * y.x₁ + y.x₂,
       (Complex.I / 2) * y.x₁ - Complex.I * y.x₂,
       y.x₃,
       y.x₄⟩)
    (fun x => by ext <;> dsimp <;> ring_nf; simp [Complex.I_sq])
    (fun y => by ext <;> dsimp <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
    (fun x y => by ext <;> simp <;> ring)
    (fun c x => by ext <;> simp <;> ring)
    (fun x y => by
      ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
      ring_nf; simp [Complex.I_sq])

/-! ## Structural Algebra Invariants and Preservation under Equivalence -/

section Invariants

/-- Whether a non-unital algebra admits a left (hence two-sided, when commutative) identity. -/
def HasIdentity (A : Type*) [Mul A] : Prop :=
  ∃ u : A, ∀ x : A, u * x = x

theorem hasIdentity_iff_of_nonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : HasIdentity A ↔ HasIdentity B := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨e u, fun y => ?_⟩
    rw [← e.apply_symm_apply y, ← map_mul, hu]
  · rintro ⟨v, hv⟩
    refine ⟨e.symm v, fun x => ?_⟩
    rw [← e.symm_apply_apply (e.symm v * x), map_mul, e.apply_symm_apply, hv, e.symm_apply_apply]

/-- Whether a non-unital algebra is nilpotent of index at most $5$ ($A^5 = 0$). -/
def IsNilpotentAlg5 (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ a b c d f : A, a * b * c * d * f = 0

theorem isNilpotentAlg5_iff_of_nonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : IsNilpotentAlg5 A ↔ IsNilpotentAlg5 B := by
  constructor
  · intro h a b c d f
    calc
      a * b * c * d * f
          = e (e.symm a) * e (e.symm b) * e (e.symm c) * e (e.symm d) * e (e.symm f) := by
            simp only [e.apply_symm_apply]
      _ = e (e.symm a * e.symm b * e.symm c * e.symm d * e.symm f) := by simp only [map_mul]
      _ = 0 := by rw [h, map_zero]
  · intro h a b c d f
    rw [← nonUnitalAlgEquiv_apply_eq_zero_iff e]
    simp only [map_mul]
    exact h _ _ _ _ _

/-- Whether every square-zero element of $A$ annihilates all of $A$ (separates $\mathcal{A}_{05}$
from $\mathcal{A}_{06}$). -/
def SqZeroInAnn (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ x : A, x * x = 0 → ∀ y : A, x * y = 0

theorem sqZeroInAnn_iff_of_nonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : SqZeroInAnn A ↔ SqZeroInAnn B := by
  constructor
  · intro h x hx y
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul]
    have hx' : e.symm x * e.symm x = 0 := by
      rw [← nonUnitalAlgEquiv_apply_eq_zero_iff e, map_mul, e.apply_symm_apply, hx]
    rw [h _ hx', map_zero]
  · intro h x hx y
    rw [← nonUnitalAlgEquiv_apply_eq_zero_iff e, map_mul]
    exact h (e x) (by rw [← map_mul, hx, map_zero]) (e y)

/-- Whether $A$ admits an idempotent $u$ such that both $u$ and its complement annihilate at least
one nonzero square-zero element: $\exists y \neq 0, u y = y \wedge y^2 = 0$ and
$\exists z \neq 0, u z = 0 \wedge z^2 = 0$ (separates $\mathcal{A}_{12}$ from $\mathcal{A}_{13}$).
-/
def HasSplitNilpotentIdempotent (A : Type*) [Mul A] [Zero A] : Prop :=
  ∃ u y z : A, u * u = u ∧ y ≠ 0 ∧ u * y = y ∧ y * y = 0 ∧ z ≠ 0 ∧ u * z = 0 ∧ z * z = 0

private theorem hasSplitNilpotentIdempotent_imp_of_nonUnitalAlgEquiv {R A B : Type*}
    [CommSemiring R] [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
    [Module R A] [Module R B] (e : A ≃ₙₐ[R] B) :
    HasSplitNilpotentIdempotent A → HasSplitNilpotentIdempotent B := by
  rintro ⟨u, y, z, hu, hy, huy, hy2, hz, huz, hz2⟩
  refine ⟨e u, e y, e z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, hu]
  · rwa [Ne, nonUnitalAlgEquiv_apply_eq_zero_iff e]
  · rw [← map_mul, huy]
  · rw [← map_mul, hy2, map_zero]
  · rwa [Ne, nonUnitalAlgEquiv_apply_eq_zero_iff e]
  · rw [← map_mul, huz, map_zero]
  · rw [← map_mul, hz2, map_zero]

theorem hasSplitNilpotentIdempotent_iff_of_nonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) :
    HasSplitNilpotentIdempotent A ↔ HasSplitNilpotentIdempotent B :=
  ⟨hasSplitNilpotentIdempotent_imp_of_nonUnitalAlgEquiv e,
   hasSplitNilpotentIdempotent_imp_of_nonUnitalAlgEquiv e.symm⟩

/-- Positive-exponent power $x^{n+1}$ in any multiplicative type (`powSucc x 0 = x`,
`powSucc x (n + 1) = powSucc x n * x`). -/
def powSucc {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x
  | n + 1 => powSucc x n * x

@[simp, grind =] theorem powSucc_zero {A : Type*} [Mul A] (x : A) : powSucc x 0 = x := rfl
@[simp, grind =] theorem powSucc_succ {A : Type*} [Mul A] (x : A) (n : ℕ) :
    powSucc x (n + 1) = powSucc x n * x := rfl

private lemma mul_powSucc_add_zero {A : Type*} [NonUnitalCommRing A] :
    ∀ s : ℕ, ∀ {m n : ℕ} {c a b : A}, m + n = s →
      c * powSucc a m = 0 → c * powSucc b n = 0 → c * powSucc (a + b) (m + n) = 0
  | 0, m, n, c, a, b, hs, ha, hb => by
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      change c * (a + b) = 0
      have ha' : c * a = 0 := ha
      have hb' : c * b = 0 := hb
      rw [left_distrib, ha', hb', add_zero]
  | s + 1, m, n, c, a, b, hs, ha, hb => by
      cases m with
      | zero =>
          have ha' : c * a = 0 := ha
          cases n with
          | zero => omega
          | succ n =>
              have hidx : 0 + (n + 1) = n + 1 := by omega
              rw [hidx]
              change c * (powSucc (a + b) n * (a + b)) = 0
              rw [mul_left_comm c _ (a + b), left_distrib, ha', zero_add,
                mul_comm (powSucc (a + b) n) (c * b)]
              have hcb : (c * b) * powSucc b n = 0 := by
                simpa [powSucc, mul_assoc, mul_left_comm, mul_comm] using hb
              have hca : (c * b) * powSucc a 0 = 0 := by
                change (c * b) * a = 0
                rw [mul_right_comm, ha', zero_mul]
              have hidx2 : 0 + n = n := by omega
              rw [← hidx2]
              exact mul_powSucc_add_zero s (by omega) hca hcb
      | succ m =>
          cases n with
          | zero =>
              have hb' : c * b = 0 := hb
              have hidx : m + 1 + 0 = m + 1 := by omega
              rw [hidx]
              change c * (powSucc (a + b) m * (a + b)) = 0
              rw [mul_left_comm c _ (a + b), left_distrib, hb', add_zero,
                mul_comm (powSucc (a + b) m) (c * a)]
              have hca : (c * a) * powSucc a m = 0 := by
                simpa [powSucc, mul_assoc, mul_left_comm, mul_comm] using ha
              have hcb : (c * a) * powSucc b 0 = 0 := by
                change (c * a) * b = 0
                rw [mul_right_comm, hb', zero_mul]
              have hidx2 : m + 0 = m := by omega
              rw [← hidx2]
              exact mul_powSucc_add_zero s (by omega) hca hcb
          | succ n =>
              have hidx : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by omega
              rw [hidx]
              change c * (powSucc (a + b) (m + (n + 1)) * (a + b)) = 0
              rw [mul_left_comm c _ (a + b), left_distrib, left_distrib]
              have h1 : (c * a) * powSucc (a + b) (m + (n + 1)) = 0 := by
                have hca : (c * a) * powSucc a m = 0 := by
                  simpa [powSucc, mul_assoc, mul_left_comm, mul_comm] using ha
                have hcb : (c * a) * powSucc b (n + 1) = 0 := by
                  rw [mul_right_comm, hb, zero_mul]
                exact mul_powSucc_add_zero s (by omega) hca hcb
              have h2 : (c * b) * powSucc (a + b) ((m + 1) + n) = 0 := by
                have hca : (c * b) * powSucc a (m + 1) = 0 := by
                  rw [mul_right_comm, ha, zero_mul]
                have hcb : (c * b) * powSucc b n = 0 := by
                  simpa [powSucc, mul_assoc, mul_left_comm, mul_comm] using hb
                exact mul_powSucc_add_zero s (by omega) hca hcb
              have hidx2 : m + (n + 1) = (m + 1) + n := by omega
              rw [mul_comm (powSucc (a + b) (m + (n + 1))) (c * a), h1, zero_add,
                hidx2, mul_comm (powSucc (a + b) (m + 1 + n)) (c * b), h2]

private lemma powSucc_add_zero {A : Type*} [NonUnitalCommRing A] {a b : A} {m n : ℕ}
    (ha : powSucc a m = 0) (hb : powSucc b n = 0) : powSucc (a + b) (m + n + 1) = 0 := by
  change powSucc (a + b) (m + n) * (a + b) = 0
  rw [mul_comm, right_distrib]
  have h1 : a * powSucc (a + b) (m + n) = 0 :=
    mul_powSucc_add_zero (m + n) rfl (by rw [ha, mul_zero]) (by rw [hb, mul_zero])
  have h2 : b * powSucc (a + b) (m + n) = 0 :=
    mul_powSucc_add_zero (m + n) rfl (by rw [ha, mul_zero]) (by rw [hb, mul_zero])
  rw [h1, h2, add_zero]

/-- Nilradical submodule $\{x \in A \mid \exists n : \mathbb{N},\; x^{n+1} = 0\}$ of a
commutative associative non-unital `R`-algebra. -/
def nilSubspace (R A : Type*) [CommSemiring R] [NonUnitalCommRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : Submodule R A where
  carrier := {x : A | ∃ n : ℕ, powSucc x n = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m + n + 1, powSucc_add_zero hm hn⟩
  smul_mem' := by
    intro c x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hsmul : ∀ k : ℕ, ∃ d : R, powSucc (c • x) k = d • powSucc x k := by
      intro k
      induction k with
      | zero => exact ⟨c, rfl⟩
      | succ k ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨d * c, ?_⟩
        change powSucc (c • x) k * (c • x) = (d * c) • (powSucc x k * x)
        rw [hd, smul_mul_assoc, mul_smul_comm, smul_smul]
    obtain ⟨d, hd⟩ := hsmul n
    rw [hd, hn, smul_zero]

/-- Linear span $A^3 = \mathrm{span}_R \{x y z \mid x, y, z \in A\}$. -/
def algCube (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    Submodule R A :=
  Submodule.span R {w : A | ∃ x y z : A, x * y * z = w}

/-- Linear span $N(A)^2 = \mathrm{span}_R \{x y \mid x, y \in N(A)\}$ of products of nilpotent
elements. -/
def nilSq (R A : Type*) [CommSemiring R] [NonUnitalCommRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ nilSubspace R A, ∃ y ∈ nilSubspace R A, x * y = z}

/-- Annihilator $\{x \in N(A) \mid \forall y \in N(A),\; x y = 0\}$ of the nilradical inside
itself. -/
def nilAnn (R A : Type*) [CommSemiring R] [NonUnitalCommRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : Submodule R A where
  carrier := {x : A | x ∈ nilSubspace R A ∧ ∀ y ∈ nilSubspace R A, x * y = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => zero_mul _⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
    ⟨Submodule.add_mem _ hx1 hy1, fun z hz => by rw [right_distrib, hx2 z hz, hy2 z hz, add_zero]⟩
  smul_mem' := fun c x ⟨hx1, hx2⟩ =>
    ⟨Submodule.smul_mem _ c hx1, fun z hz => by rw [smul_mul_assoc, hx2 z hz, smul_zero]⟩

private lemma map_powSucc {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) (x : A) : ∀ n : ℕ, e (powSucc x n) = powSucc (e x) n
  | 0 => rfl
  | n + 1 => by
      change e (powSucc x n * x) = powSucc (e x) n * e x
      rw [map_mul, map_powSucc e x n]

private lemma submodule_finrank_eq_of_map_eq {R A B : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (e : A ≃ₗ[R] B) (S : Submodule R A) (T : Submodule R B)
    (hmap : S.map (e : A →ₗ[R] B) = T) :
    Module.finrank R S = Module.finrank R T := by
  rw [← hmap]
  exact LinearEquiv.finrank_eq (S.equivMapOfInjective (e : A →ₗ[R] B) e.injective)

theorem finrank_nilSubspace_eq_of_nonUnitalAlgEquiv {R A B : Type*} [CommRing R]
    [NonUnitalCommRing A] [NonUnitalCommRing B] [Module R A] [Module R B]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) :
    Module.finrank R (nilSubspace R A) = Module.finrank R (nilSubspace R B) := by
  refine submodule_finrank_eq_of_map_eq (NonAssocAlgebra.toLinearEquiv e)
    (nilSubspace R A) (nilSubspace R B) ?_
  ext y
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    change ∃ k, powSucc (e x) k = 0
    exact ⟨n, by rw [← map_powSucc e x n, hn, map_zero]⟩
  · rintro ⟨n, hn⟩
    refine ⟨e.symm y, ⟨n, by rw [← map_powSucc e.symm y n, hn, map_zero]⟩, ?_⟩
    exact e.apply_symm_apply y

theorem finrank_algCube_eq_of_nonUnitalAlgEquiv {R A B : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) :
    Module.finrank R (algCube R A) = Module.finrank R (algCube R B) := by
  refine submodule_finrank_eq_of_map_eq (NonAssocAlgebra.toLinearEquiv e)
    (algCube R A) (algCube R B) ?_
  unfold algCube
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, y, z, rfl⟩, rfl⟩
    exact ⟨e x, e y, e z, by simp [map_mul]⟩
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨e.symm x * e.symm y * e.symm z, ⟨e.symm x, e.symm y, e.symm z, rfl⟩, ?_⟩
    simp [map_mul]

theorem finrank_nilSq_eq_of_nonUnitalAlgEquiv {R A B : Type*} [CommRing R]
    [NonUnitalCommRing A] [NonUnitalCommRing B] [Module R A] [Module R B]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) :
    Module.finrank R (nilSq R A) = Module.finrank R (nilSq R B) := by
  refine submodule_finrank_eq_of_map_eq (NonAssocAlgebra.toLinearEquiv e)
    (nilSq R A) (nilSq R B) ?_
  unfold nilSq
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, ⟨m, hm⟩, y, ⟨n, hn⟩, rfl⟩, rfl⟩
    refine ⟨e x, ⟨m, ?_⟩, e y, ⟨n, ?_⟩, by simp [map_mul]⟩
    · rw [← map_powSucc e x m, hm, map_zero]
    · rw [← map_powSucc e y n, hn, map_zero]
  · rintro ⟨x, ⟨m, hm⟩, y, ⟨n, hn⟩, rfl⟩
    refine ⟨e.symm x * e.symm y,
      ⟨e.symm x, ⟨m, ?_⟩, e.symm y, ⟨n, ?_⟩, rfl⟩, by simp [map_mul]⟩
    · rw [← map_powSucc e.symm x m, hm, map_zero]
    · rw [← map_powSucc e.symm y n, hn, map_zero]

theorem finrank_nilAnn_eq_of_nonUnitalAlgEquiv {R A B : Type*} [CommRing R]
    [NonUnitalCommRing A] [NonUnitalCommRing B] [Module R A] [Module R B]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) :
    Module.finrank R (nilAnn R A) = Module.finrank R (nilAnn R B) := by
  refine submodule_finrank_eq_of_map_eq (NonAssocAlgebra.toLinearEquiv e)
    (nilAnn R A) (nilAnn R B) ?_
  ext y
  constructor
  · rintro ⟨x, ⟨⟨m, hm⟩, hann⟩, rfl⟩
    change (∃ k, powSucc (e x) k = 0) ∧ ∀ z ∈ nilSubspace R B, e x * z = 0
    refine ⟨⟨m, by rw [← map_powSucc e x m, hm, map_zero]⟩, ?_⟩
    rintro z ⟨n, hn⟩
    have hz : e.symm z ∈ nilSubspace R A := ⟨n, by rw [← map_powSucc e.symm z n, hn, map_zero]⟩
    calc
      e x * z = e x * e (e.symm z) := by rw [e.apply_symm_apply]
      _ = e (x * e.symm z) := (map_mul e _ _).symm
      _ = 0 := by rw [hann _ hz, map_zero]
  · rintro ⟨⟨m, hm⟩, hann⟩
    refine ⟨e.symm y, ⟨⟨m, by rw [← map_powSucc e.symm y m, hm, map_zero]⟩, ?_⟩,
      e.apply_symm_apply y⟩
    rintro x ⟨n, hn⟩
    have hx : e x ∈ nilSubspace R B := ⟨n, by rw [← map_powSucc e x n, hn, map_zero]⟩
    calc
      e.symm y * x = e.symm y * e.symm (e x) := by rw [e.symm_apply_apply]
      _ = e.symm (y * e x) := (map_mul e.symm _ _).symm
      _ = 0 := by rw [hann _ hx, map_zero]

/-- Coordinate subspace of `CommAssoc4Vec t` determined by a boolean mask `(b₁, b₂, b₃, b₄)`:
when `bᵢ = true`, coordinate `xᵢ` may vary freely; when `bᵢ = false`, `xᵢ = 0`. -/
private def coordSubspace (t : CommAssoc4Tag) (b₁ b₂ b₃ b₄ : Bool) :
    Submodule ℂ (CommAssoc4Vec t) where
  carrier := {x | (b₁ = false → x.x₁ = 0) ∧ (b₂ = false → x.x₂ = 0) ∧
    (b₃ = false → x.x₃ = 0) ∧ (b₄ = false → x.x₄ = 0)}
  zero_mem' := by simp
  add_mem' := fun hx hy =>
    ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2.1 h, hy.2.1 h],
     fun h => by simp [hx.2.2.1 h, hy.2.2.1 h], fun h => by simp [hx.2.2.2 h, hy.2.2.2 h]⟩
  smul_mem' := fun c x hx =>
    ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2.1 h],
     fun h => by simp [hx.2.2.1 h], fun h => by simp [hx.2.2.2 h]⟩

private lemma finrank_coordSubspace (t : CommAssoc4Tag) (b₁ b₂ b₃ b₄ : Bool) :
    Module.finrank ℂ (coordSubspace t b₁ b₂ b₃ b₄) =
      (if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
      (if b₃ then 1 else 0) + (if b₄ then 1 else 0) := by
  let S : Finset (Fin 4) := Finset.univ.filter (![b₁, b₂, b₃, b₄] · = true)
  have hspan : coordSubspace t b₁ b₂ b₃ b₄ =
      Submodule.span ℂ ((⇑(CommAssoc4Vec.basis t)) '' (S : Set (Fin 4))) := by
    apply le_antisymm
    · intro x hx
      rw [CommAssoc4Vec.eq_sum_basis x]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · cases hb₁ : b₁
        · simp [hx.1 hb₁]
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_, by simp⟩)
          simp [S, hb₁]
      · cases hb₂ : b₂
        · simp [hx.2.1 hb₂]
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, ?_, by simp⟩)
          simp [S, hb₂]
      · cases hb₃ : b₃
        · simp [hx.2.2.1 hb₃]
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, ?_, by simp⟩)
          simp [S, hb₃]
      · cases hb₄ : b₄
        · simp [hx.2.2.2 hb₄]
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, ?_, by simp⟩)
          simp [S, hb₄]
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
      fin_cases i <;> simp_all [coordSubspace]
  rw [hspan]
  have himg : ((⇑(CommAssoc4Vec.basis t)) '' (S : Set (Fin 4))) =
      Set.range ((⇑(CommAssoc4Vec.basis t)) ∘ Subtype.val : S → CommAssoc4Vec t) := by
    ext x; simp
  rw [himg, finrank_span_eq_card
    ((CommAssoc4Vec.basis t).linearIndependent.comp Subtype.val Subtype.val_injective)]
  rw [Fintype.card_coe]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

private lemma powSucc_coord_zero_of_mul_idem {A : Type*} [Mul A] {f : A → ℂ}
    (hf : ∀ x y : A, f (x * y) = f x * f y) {x : A} {n : ℕ} (hx : f (powSucc x n) = 0) :
    f x = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      change f (powSucc x n * x) = 0 at hx
      rw [hf, mul_eq_zero] at hx
      exact hx.elim ih id

private def nilMask : CommAssoc4Tag → Bool × Bool × Bool × Bool
  | .a10 => (false, false, false, false)
  | .a11 | .a19 => (false, false, false, true)
  | .a12 => (false, true, false, true)
  | .a13 | .a14 | .a20 | .a23 | .a24 => (false, false, true, true)
  | .a15 | .a16 | .a17 | .a18 | .a21 | .a22 | .a25 | .a26
  | .a27 | .a28 | .a29 | .a30 => (false, true, true, true)
  | _ => (true, true, true, true)

private def cubeMask : CommAssoc4Tag → Bool × Bool × Bool × Bool
  | .a01 | .a02 | .a03 | .a05 | .a05Prime | .a06 | .a07 | .a07Prime =>
      (false, false, false, false)
  | .a04 => (false, false, true, false)
  | .a08 => (false, false, false, true)
  | .a09 => (false, false, true, true)
  | .a10 | .a11 | .a12 | .a13 | .a14 | .a15 | .a16 | .a17 | .a18 => (true, true, true, true)
  | .a19 | .a20 | .a21 | .a22 => (true, true, true, false)
  | .a23 | .a24 | .a25 | .a26 => (true, true, false, false)
  | .a27 | .a28 | .a29 => (true, false, false, false)
  | .a30 => (true, false, false, true)

private def nilSqMask : CommAssoc4Tag → Bool × Bool × Bool × Bool
  | .a01 | .a10 | .a11 | .a12 | .a13 | .a15 | .a19 | .a20 | .a21 | .a23 | .a25 | .a27 =>
      (false, false, false, false)
  | .a02 => (false, true, false, false)
  | .a03 | .a16 | .a22 | .a29 => (false, false, true, false)
  | .a04 => (false, true, true, false)
  | .a05 | .a05Prime | .a06 | .a17 | .a30 => (false, false, true, true)
  | .a07 | .a07Prime | .a14 | .a18 | .a24 | .a26 | .a28 => (false, false, false, true)
  | .a08 => (false, true, false, true)
  | .a09 => (false, true, true, true)

private def nilAnnMask : CommAssoc4Tag → Bool × Bool × Bool × Bool
  | .a01 => (true, true, true, true)
  | .a02 => (false, true, true, true)
  | .a03 | .a04 | .a05 | .a05Prime | .a06 | .a13 | .a16 | .a20 | .a22 | .a23 | .a29 =>
      (false, false, true, true)
  | .a07 | .a07Prime | .a08 | .a09 | .a11 | .a14 | .a17 | .a18 | .a19 | .a24 | .a28 | .a30 =>
      (false, false, false, true)
  | .a10 => (false, false, false, false)
  | .a12 | .a26 => (false, true, false, true)
  | .a15 | .a21 | .a25 | .a27 => (false, true, true, true)

private lemma nilSubspace_eq_coord (t : CommAssoc4Tag) :
    nilSubspace ℂ (CommAssoc4Vec t) =
      coordSubspace t (nilMask t).1 (nilMask t).2.1 (nilMask t).2.2.1 (nilMask t).2.2.2 := by
  apply le_antisymm
  · rintro x ⟨n, hn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hm : ∀ u v : CommAssoc4Vec t, (u * v).x₁ = u.x₁ * v.x₁ := by
        cases t <;> simp_all [nilMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
      exact powSucc_coord_zero_of_mul_idem hm (by rw [hn]; rfl)
    · intro h
      have hm : ∀ u v : CommAssoc4Vec t, (u * v).x₂ = u.x₂ * v.x₂ := by
        cases t <;> simp_all [nilMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
      exact powSucc_coord_zero_of_mul_idem hm (by rw [hn]; rfl)
    · intro h
      have hm : ∀ u v : CommAssoc4Vec t, (u * v).x₃ = u.x₃ * v.x₃ := by
        cases t <;> simp_all [nilMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
      exact powSucc_coord_zero_of_mul_idem hm (by rw [hn]; rfl)
    · intro h
      have hm : ∀ u v : CommAssoc4Vec t, (u * v).x₄ = u.x₄ * v.x₄ := by
        cases t <;> simp_all [nilMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
      exact powSucc_coord_zero_of_mul_idem hm (by rw [hn]; rfl)
  · intro x hx
    refine ⟨4, ?_⟩
    rcases hx with ⟨h1, h2, h3, h4⟩
    cases t <;>
      simp only [nilMask, forall_true_left] at h1 h2 h3 h4 <;>
      ext <;>
      simp [powSucc, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, h1, h2, h3, h4]

private lemma finrank_nilSubspace_model (t : CommAssoc4Tag) :
    Module.finrank ℂ (nilSubspace ℂ (CommAssoc4Vec t)) =
      (if (nilMask t).1 then 1 else 0) + (if (nilMask t).2.1 then 1 else 0) +
      (if (nilMask t).2.2.1 then 1 else 0) + (if (nilMask t).2.2.2 then 1 else 0) := by
  rw [nilSubspace_eq_coord t, finrank_coordSubspace]

private lemma coord_basis_span_le {t : CommAssoc4Tag} (m : Bool × Bool × Bool × Bool)
    (S : Submodule ℂ (CommAssoc4Vec t))
    (h1 : m.1 = true → CommAssoc4Vec.e₁ ∈ S)
    (h2 : m.2.1 = true → CommAssoc4Vec.e₂ ∈ S)
    (h3 : m.2.2.1 = true → CommAssoc4Vec.e₃ ∈ S)
    (h4 : m.2.2.2 = true → CommAssoc4Vec.e₄ ∈ S) :
    coordSubspace t m.1 m.2.1 m.2.2.1 m.2.2.2 ≤ S := by
  intro x hx
  rw [CommAssoc4Vec.eq_sum_basis x]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · cases hb : m.1
    · simp [hx.1 hb]
    · exact Submodule.smul_mem _ _ (h1 hb)
  · cases hb : m.2.1
    · simp [hx.2.1 hb]
    · exact Submodule.smul_mem _ _ (h2 hb)
  · cases hb : m.2.2.1
    · simp [hx.2.2.1 hb]
    · exact Submodule.smul_mem _ _ (h3 hb)
  · cases hb : m.2.2.2
    · simp [hx.2.2.2 hb]
    · exact Submodule.smul_mem _ _ (h4 hb)

private lemma mem_algCube_of_basis {t : CommAssoc4Tag} {a b c v : CommAssoc4Vec t}
    (h : a * b * c = v) : v ∈ algCube ℂ (CommAssoc4Vec t) :=
  Submodule.subset_span ⟨a, b, c, h⟩

private lemma basis_mem_algCube_from_fin4 {t : CommAssoc4Tag} {v : CommAssoc4Vec t}
    (h : ∃ i j k : Fin 4, CommAssoc4Vec.basis t i * CommAssoc4Vec.basis t j *
      CommAssoc4Vec.basis t k = v) :
    v ∈ algCube ℂ (CommAssoc4Vec t) :=
  let ⟨_, _, _, hk⟩ := h
  mem_algCube_of_basis hk

private lemma algCube_eq_coord (t : CommAssoc4Tag) :
    algCube ℂ (CommAssoc4Vec t) =
      coordSubspace t (cubeMask t).1 (cubeMask t).2.1 (cubeMask t).2.2.1 (cubeMask t).2.2.2 := by
  apply le_antisymm
  · rw [algCube, Submodule.span_le]
    rintro _ ⟨x, y, z, rfl⟩
    cases t <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [cubeMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  · refine coord_basis_span_le (cubeMask t) (algCube ℂ (CommAssoc4Vec t))
      (fun h => basis_mem_algCube_from_fin4 ?_)
      (fun h => basis_mem_algCube_from_fin4 ?_)
      (fun h => basis_mem_algCube_from_fin4 ?_)
      (fun h => basis_mem_algCube_from_fin4 ?_)
    · cases t <;> simp [cubeMask] at h <;>
        (refine ⟨0, 0, 0, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])
    · cases t <;> simp [cubeMask] at h
      all_goals
        first
        | (refine ⟨1, 1, 1, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 1, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])
    · cases t <;> simp [cubeMask] at h
      all_goals
        first
        | (refine ⟨2, 2, 2, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 2, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 1, 2, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 0, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])
    · cases t <;> simp [cubeMask] at h
      all_goals
        first
        | (refine ⟨3, 3, 3, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨2, 2, 3, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 1, 3, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 3, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 0, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, 1, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 1, 1, ?_⟩; ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])

private lemma finrank_algCube_model (t : CommAssoc4Tag) :
    Module.finrank ℂ (algCube ℂ (CommAssoc4Vec t)) =
      (if (cubeMask t).1 then 1 else 0) + (if (cubeMask t).2.1 then 1 else 0) +
      (if (cubeMask t).2.2.1 then 1 else 0) + (if (cubeMask t).2.2.2 then 1 else 0) := by
  rw [algCube_eq_coord t, finrank_coordSubspace]

private lemma basis_mem_nilSq_from_fin4 {t : CommAssoc4Tag} {v : CommAssoc4Vec t}
    (h : ∃ i j : Fin 4,
      CommAssoc4Vec.basis t i ∈ coordSubspace t (nilMask t).1 (nilMask t).2.1
        (nilMask t).2.2.1 (nilMask t).2.2.2 ∧
      CommAssoc4Vec.basis t j ∈ coordSubspace t (nilMask t).1 (nilMask t).2.1
        (nilMask t).2.2.1 (nilMask t).2.2.2 ∧
      CommAssoc4Vec.basis t i * CommAssoc4Vec.basis t j = v) :
    v ∈ nilSq ℂ (CommAssoc4Vec t) := by
  rcases h with ⟨_, _, hi, hj, rfl⟩
  exact Submodule.subset_span
    ⟨_, (nilSubspace_eq_coord t).symm ▸ hi, _, (nilSubspace_eq_coord t).symm ▸ hj, rfl⟩

private lemma nilSq_eq_coord (t : CommAssoc4Tag) :
    nilSq ℂ (CommAssoc4Vec t) =
      coordSubspace t (nilSqMask t).1 (nilSqMask t).2.1
        (nilSqMask t).2.2.1 (nilSqMask t).2.2.2 := by
  apply le_antisymm
  · rw [nilSq, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [nilSubspace_eq_coord] at hx hy
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    cases t <;>
      simp only [nilMask, forall_true_left] at hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [nilSqMask, CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec,
        hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]
  · refine coord_basis_span_le (nilSqMask t) (nilSq ℂ (CommAssoc4Vec t))
      (fun h => by cases t <;> simp [nilSqMask] at h)
      (fun h => basis_mem_nilSq_from_fin4 ?_)
      (fun h => basis_mem_nilSq_from_fin4 ?_)
      (fun h => basis_mem_nilSq_from_fin4 ?_)
    · cases t <;> simp [nilSqMask] at h <;>
        (refine ⟨0, 0, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
         ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])
    · cases t <;> simp [nilSqMask] at h
      all_goals
        first
        | (refine ⟨0, 0, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 1, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 1, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])
    · cases t <;> simp [nilSqMask] at h
      all_goals
        first
        | (refine ⟨0, 1, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 1, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 0, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨0, 2, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨2, 2, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]; done)
        | (refine ⟨1, 2, by simp [coordSubspace, nilMask], by simp [coordSubspace, nilMask], ?_⟩;
           ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec])

private lemma finrank_nilSq_model (t : CommAssoc4Tag) :
    Module.finrank ℂ (nilSq ℂ (CommAssoc4Vec t)) =
      (if (nilSqMask t).1 then 1 else 0) + (if (nilSqMask t).2.1 then 1 else 0) +
      (if (nilSqMask t).2.2.1 then 1 else 0) + (if (nilSqMask t).2.2.2 then 1 else 0) := by
  rw [nilSq_eq_coord t, finrank_coordSubspace]

private lemma nilAnn_le_coord_helper {t : CommAssoc4Tag} {x : CommAssoc4Vec t}
    (hx : x ∈ nilAnn ℂ (CommAssoc4Vec t)) :
    x ∈ coordSubspace t (nilAnnMask t).1 (nilAnnMask t).2.1
      (nilAnnMask t).2.2.1 (nilAnnMask t).2.2.2 := by
  have hxN : x ∈ coordSubspace t (nilMask t).1 (nilMask t).2.1
      (nilMask t).2.2.1 (nilMask t).2.2.2 := (nilSubspace_eq_coord t) ▸ hx.1
  have he1 : (nilMask t).1 = true → x * CommAssoc4Vec.e₁ = 0 := fun h =>
    hx.2 _ ((nilSubspace_eq_coord t).symm ▸ by simp [coordSubspace, h])
  have he2 : (nilMask t).2.1 = true → x * CommAssoc4Vec.e₂ = 0 := fun h =>
    hx.2 _ ((nilSubspace_eq_coord t).symm ▸ by simp [coordSubspace, h])
  have he3 : (nilMask t).2.2.1 = true → x * CommAssoc4Vec.e₃ = 0 := fun h =>
    hx.2 _ ((nilSubspace_eq_coord t).symm ▸ by simp [coordSubspace, h])
  rcases hxN with ⟨hn1, hn2, hn3, hn4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha1
    cases t <;> simp [nilAnnMask] at ha1
    all_goals
      first
      | exact hn1 rfl
      | (have h := congr_arg CommAssoc4Vec.x₂ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₃ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he2 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
  · intro ha2
    cases t <;> simp [nilAnnMask] at ha2
    all_goals
      first
      | exact hn2 rfl
      | (have h := congr_arg CommAssoc4Vec.x₃ (he2 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h1 : x.x₁ = 0 := by
           have h0 := congr_arg CommAssoc4Vec.x₂ (he1 rfl)
           simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h0
         have h := congr_arg CommAssoc4Vec.x₃ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, h1] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he2 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he3 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
  · intro ha3
    cases t <;> simp [nilAnnMask] at ha3
    all_goals
      first
      | exact hn3 rfl
      | (have h := congr_arg CommAssoc4Vec.x₄ (he3 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he1 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] using h)
      | (have h := congr_arg CommAssoc4Vec.x₄ (he2 rfl)
         simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hn1 rfl] using h)
  · intro ha4
    cases t <;> simp [nilAnnMask] at ha4
    exact hn4 rfl

private lemma nilAnn_eq_coord (t : CommAssoc4Tag) :
    nilAnn ℂ (CommAssoc4Vec t) =
      coordSubspace t (nilAnnMask t).1 (nilAnnMask t).2.1
        (nilAnnMask t).2.2.1 (nilAnnMask t).2.2.2 := by
  apply le_antisymm (fun _ hx => nilAnn_le_coord_helper hx)
  intro x hx
  rcases hx with ⟨h1, h2, h3, h4⟩
  have hxN : x ∈ nilSubspace ℂ (CommAssoc4Vec t) := by
    rw [nilSubspace_eq_coord]
    cases t <;> simp_all [coordSubspace, nilMask, nilAnnMask]
  refine ⟨hxN, ?_⟩
  intro y hy
  rw [nilSubspace_eq_coord] at hy
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  cases t <;>
    simp only [nilAnnMask, forall_true_left] at h1 h2 h3 h4 <;>
    simp only [nilMask, forall_true_left] at hy1 hy2 hy3 hy4 <;>
    ext <;>
    simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, h1, h2, h3, h4, hy1, hy2, hy3, hy4]

private lemma finrank_nilAnn_model (t : CommAssoc4Tag) :
    Module.finrank ℂ (nilAnn ℂ (CommAssoc4Vec t)) =
      (if (nilAnnMask t).1 then 1 else 0) + (if (nilAnnMask t).2.1 then 1 else 0) +
      (if (nilAnnMask t).2.2.1 then 1 else 0) + (if (nilAnnMask t).2.2.2 then 1 else 0) := by
  rw [nilAnn_eq_coord t, finrank_coordSubspace]

private lemma sqZeroInAnn_a05 : SqZeroInAnn A05 := by
  intro x hx y
  have h1 : -(x.x₁ * x.x₁) + x.x₂ * x.x₂ = 0 := congr_arg CommAssoc4Vec.x₃ hx
  have h2 : x.x₁ * x.x₂ + x.x₂ * x.x₁ = 0 := congr_arg CommAssoc4Vec.x₄ hx
  have hx12 : x.x₁ * x.x₂ = 0 := by
    have : (2 : ℂ) * (x.x₁ * x.x₂) = 0 := by
      calc
        (2 : ℂ) * (x.x₁ * x.x₂) = x.x₁ * x.x₂ + x.x₂ * x.x₁ := by ring
        _ = 0 := h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hx12 with hx1 | hx2
  · have hx2sq : x.x₂ * x.x₂ = 0 := by simpa [hx1] using h1
    have hx2 : x.x₂ = 0 := mul_self_eq_zero.mp hx2sq
    ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hx1, hx2]
  · have hx1sq : x.x₁ * x.x₁ = 0 := by
      have : -(x.x₁ * x.x₁) = 0 := by simpa [hx2] using h1
      exact neg_eq_zero.mp this
    have hx1 : x.x₁ = 0 := mul_self_eq_zero.mp hx1sq
    ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hx1, hx2]

private lemma not_sqZeroInAnn_a06 : ¬ SqZeroInAnn A06 := by
  intro h
  have h1sq : (CommAssoc4Vec.e₁ (t := .a06)) * CommAssoc4Vec.e₁ = 0 := by
    ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  have h12 : (CommAssoc4Vec.e₁ (t := .a06)) * CommAssoc4Vec.e₂ = 0 := h _ h1sq CommAssoc4Vec.e₂
  have hx4 := congr_arg CommAssoc4Vec.x₄ h12
  simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec] at hx4

private lemma hasSplitNilpotentIdempotent_a12 : HasSplitNilpotentIdempotent A12 := by
  refine ⟨CommAssoc4Vec.e₁, CommAssoc4Vec.e₂, CommAssoc4Vec.e₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  · intro h; exact one_ne_zero (congr_arg CommAssoc4Vec.x₂ h)
  · ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  · ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  · intro h; exact one_ne_zero (congr_arg CommAssoc4Vec.x₄ h)
  · ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]
  · ext <;> simp [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec]

private lemma not_hasSplitNilpotentIdempotent_a13 : ¬ HasSplitNilpotentIdempotent A13 := by
  rintro ⟨u, y, z, hu, hy, huy, hy2, hz, huz, hz2⟩
  have hy1 : y.x₁ * y.x₁ = 0 := congr_arg CommAssoc4Vec.x₁ hy2
  have hy2c : y.x₂ * y.x₂ = 0 := congr_arg CommAssoc4Vec.x₂ hy2
  have hy1_0 : y.x₁ = 0 := mul_self_eq_zero.mp hy1
  have hy2_0 : y.x₂ = 0 := mul_self_eq_zero.mp hy2c
  have hz1 : z.x₁ * z.x₁ = 0 := congr_arg CommAssoc4Vec.x₁ hz2
  have hz2c : z.x₂ * z.x₂ = 0 := congr_arg CommAssoc4Vec.x₂ hz2
  have hz1_0 : z.x₁ = 0 := mul_self_eq_zero.mp hz1
  have hz2_0 : z.x₂ = 0 := mul_self_eq_zero.mp hz2c
  have hu2 : u.x₂ * u.x₂ = u.x₂ := congr_arg CommAssoc4Vec.x₂ hu
  have hy3 : u.x₂ * y.x₃ = y.x₃ := by
    simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hy2_0] using
      congr_arg CommAssoc4Vec.x₃ huy
  have hy4 : u.x₂ * y.x₄ = y.x₄ := by
    simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hy2_0] using
      congr_arg CommAssoc4Vec.x₄ huy
  have hz3 : u.x₂ * z.x₃ = 0 := by
    simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hz2_0] using
      congr_arg CommAssoc4Vec.x₃ huz
  have hz4 : u.x₂ * z.x₄ = 0 := by
    simpa [CommAssoc4Vec.mul_def, CommAssoc4Vec.mulVec, hz2_0] using
      congr_arg CommAssoc4Vec.x₄ huz
  rcases eq_or_ne u.x₂ 0 with hu2_0 | hu2_ne
  · apply hy
    ext <;> simp [hy1_0, hy2_0]
    · simpa [hu2_0] using hy3.symm
    · simpa [hu2_0] using hy4.symm
  · have hu2_1 : u.x₂ = 1 := by
      have : u.x₂ * (u.x₂ - 1) = 0 := by
        calc
          u.x₂ * (u.x₂ - 1) = u.x₂ * u.x₂ - u.x₂ := by ring
          _ = u.x₂ - u.x₂ := by rw [hu2]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu2_ne)
    apply hz
    ext <;> simp [hz1_0, hz2_0]
    · simpa [hu2_1] using hz3
    · simpa [hu2_1] using hz4

/-- Numerical invariant signature `(dim A^3, dim N(A), dim N(A)^2, dim Ann_N(N))` for a
tagged model. -/
private noncomputable def tagInvariantSig (t : CommAssoc4Tag) : ℕ × ℕ × ℕ × ℕ :=
  (Module.finrank ℂ (algCube ℂ (CommAssoc4Vec t)),
   Module.finrank ℂ (nilSubspace ℂ (CommAssoc4Vec t)),
   Module.finrank ℂ (nilSq ℂ (CommAssoc4Vec t)),
   Module.finrank ℂ (nilAnn ℂ (CommAssoc4Vec t)))

private def maskCount (m : Bool × Bool × Bool × Bool) : ℕ :=
  (if m.1 then 1 else 0) + (if m.2.1 then 1 else 0) +
  (if m.2.2.1 then 1 else 0) + (if m.2.2.2 then 1 else 0)

private def modelMaskSig (k : Fin 30) : ℕ × ℕ × ℕ × ℕ :=
  let t := commAssoc4CanonicalTag k
  (maskCount (cubeMask t), maskCount (nilMask t),
   maskCount (nilSqMask t), maskCount (nilAnnMask t))

private lemma tagInvariantSig_eq_modelMaskSig (k : Fin 30) :
    tagInvariantSig (commAssoc4CanonicalTag k) = modelMaskSig k := by
  simp [tagInvariantSig, modelMaskSig, maskCount, finrank_algCube_model,
    finrank_nilSubspace_model, finrank_nilSq_model, finrank_nilAnn_model]

private lemma modelMaskSig_injective_except :
    ∀ j k : Fin 30, modelMaskSig j = modelMaskSig k →
      j = k ∨ (j = ⟨4, by decide⟩ ∧ k = ⟨5, by decide⟩) ∨
      (j = ⟨5, by decide⟩ ∧ k = ⟨4, by decide⟩) ∨
      (j = ⟨11, by decide⟩ ∧ k = ⟨12, by decide⟩) ∨
      (j = ⟨12, by decide⟩ ∧ k = ⟨11, by decide⟩) := by
  decide

/-- No two distinct canonical $4$-dimensional complex commutative associative algebras
$\mathcal{A}_{01}, \ldots, \mathcal{A}_{30}$ are isomorphic. -/
theorem commAssoc4Model_not_equiv_of_ne {j k : Fin 30} (hjk : j ≠ k) :
    IsEmpty (CommAssoc4Model j ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  refine ⟨fun e => ?_⟩
  have hsig : tagInvariantSig (commAssoc4CanonicalTag j) =
      tagInvariantSig (commAssoc4CanonicalTag k) := by
    simp only [tagInvariantSig]
    rw [finrank_algCube_eq_of_nonUnitalAlgEquiv e,
      finrank_nilSubspace_eq_of_nonUnitalAlgEquiv e,
      finrank_nilSq_eq_of_nonUnitalAlgEquiv e,
      finrank_nilAnn_eq_of_nonUnitalAlgEquiv e]
  rw [tagInvariantSig_eq_modelMaskSig, tagInvariantSig_eq_modelMaskSig] at hsig
  rcases modelMaskSig_injective_except j k hsig with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hjk rfl
  · exact not_sqZeroInAnn_a06 ((sqZeroInAnn_iff_of_nonUnitalAlgEquiv e).mp sqZeroInAnn_a05)
  · exact not_sqZeroInAnn_a06 ((sqZeroInAnn_iff_of_nonUnitalAlgEquiv e).mpr sqZeroInAnn_a05)
  · exact not_hasSplitNilpotentIdempotent_a13
      ((hasSplitNilpotentIdempotent_iff_of_nonUnitalAlgEquiv e).mp
        hasSplitNilpotentIdempotent_a12)
  · exact not_hasSplitNilpotentIdempotent_a13
      ((hasSplitNilpotentIdempotent_iff_of_nonUnitalAlgEquiv e).mpr
        hasSplitNilpotentIdempotent_a12)

/-- Two canonical models $\mathcal{A}_{01}, \ldots, \mathcal{A}_{30}$ are isomorphic over
$\mathbb{C}$ if and only if their indices coincide. -/
theorem commAssoc4Model_nonempty_equiv_iff (j k : Fin 30) :
    Nonempty (CommAssoc4Model j ≃ₙₐ[ℂ] CommAssoc4Model k) ↔ j = k := by
  constructor
  · intro ⟨e⟩
    by_contra hne
    exact (commAssoc4Model_not_equiv_of_ne hne).false e
  · rintro rfl
    exact ⟨NonUnitalAlgEquiv.refl ℂ _⟩

end Invariants

end Papers.arxiv_2410_07957

end
