module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Tactic.FinCases

/-!
# Three- and Four-Dimensional Complex Lie Algebra Models

Explicit three- and four-dimensional complex Lie algebra models on coordinate vector spaces
`CoordLie3` and `CoordLie4`, together with their `LieRing`, `LieAlgebra ℂ`, `Module.Basis`, and
dimension instances in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».CoordLie3`, `Papers.«arxiv-2410.07957».CoordLie4`: parameterized
  coordinate Lie algebra carriers in dimensions $3$ and $4$.
* `Papers.«arxiv-2410.07957».Lie3Abelian`: three-dimensional abelian complex Lie algebra
  $\mathbb{C}^3$.
* `Papers.«arxiv-2410.07957».Lie3Heisenberg`: three-dimensional Heisenberg complex Lie algebra
  $\mathfrak{n}_3(\mathbb{C})$ with $[e_2, e_3] = e_1$.
* `Papers.«arxiv-2410.07957».Lie3SolvableJordan`: three-dimensional solvable Jordan-block complex
  Lie algebra $\mathfrak{r}_3(\mathbb{C})$ with $[e_1, e_3] = e_1$ and $[e_2, e_3] = e_1 + e_2$.
* `Papers.«arxiv-2410.07957».Lie3SolvableDiag`: three-dimensional solvable diagonal complex Lie
  algebra $\mathfrak{r}_{3,\alpha}(\mathbb{C})$ with $[e_1, e_3] = e_1$ and
  $[e_2, e_3] = \alpha e_2$.
* `Papers.«arxiv-2410.07957».Lie3Sl2`: three-dimensional simple complex Lie algebra
  $\mathfrak{sl}_2(\mathbb{C})$ with $[e_2, e_3] = e_1$, $[e_1, e_2] = e_2$, and
  $[e_1, e_3] = -e_3$.
* `Papers.«arxiv-2410.07957».Lie4Abelian`, `Papers.«arxiv-2410.07957».Lie4G1`,
  `Papers.«arxiv-2410.07957».Lie4G2`, `Papers.«arxiv-2410.07957».Lie4G3`,
  `Papers.«arxiv-2410.07957».Lie4G4`, `Papers.«arxiv-2410.07957».Lie4G5`,
  `Papers.«arxiv-2410.07957».Lie4G6`, `Papers.«arxiv-2410.07957».Lie4G7`,
  `Papers.«arxiv-2410.07957».Lie4AbelianNilpExt`, `Papers.«arxiv-2410.07957».Lie4HeisDiag`,
  `Papers.«arxiv-2410.07957».Lie4HeisJordan`, `Papers.«arxiv-2410.07957».Lie4Sl2PlusC`:
  four-dimensional complex Lie algebra models from Burde and Steinhoff.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the Lie algebra case $\mathcal{A}_{01}$ via Burde and
  Steinhoff, and the three-dimensional Lie subalgebra cases $\mathcal{A}_{15}$ and
  $\mathcal{A}_{27}$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ### Coordinate Model Infrastructure -/

/-- Three-dimensional complex coordinate carrier parameterized by structure constants
$(c_{12}, c_{13}, c_{23})$ for $([e_1, e_2], [e_1, e_3], [e_2, e_3])$. -/
@[ext]
structure CoordLie3 (c₁₂ c₁₃ c₂₃ : ℂ × ℂ × ℂ) where
  /-- First coordinate along $e_1$. -/
  x₁ : ℂ
  /-- Second coordinate along $e_2$. -/
  x₂ : ℂ
  /-- Third coordinate along $e_3$. -/
  x₃ : ℂ

namespace CoordLie3

variable {c₁₂ c₁₃ c₂₃ : ℂ × ℂ × ℂ}

/-- Zero vector of `CoordLie3`. -/
instance instZero : Zero (CoordLie3 c₁₂ c₁₃ c₂₃) := ⟨⟨0, 0, 0⟩⟩
/-- Vector addition on `CoordLie3`. -/
instance instAdd : Add (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  ⟨fun x y ↦ ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃⟩⟩
/-- Vector negation on `CoordLie3`. -/
instance instNeg : Neg (CoordLie3 c₁₂ c₁₃ c₂₃) := ⟨fun x ↦ ⟨-x.x₁, -x.x₂, -x.x₃⟩⟩
/-- Vector subtraction on `CoordLie3`. -/
instance instSub : Sub (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  ⟨fun x y ↦ ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃⟩⟩
/-- Scalar multiplication by `ℕ` on `CoordLie3`. -/
instance instSMulNat : SMul ℕ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  ⟨fun n x ↦ ⟨n • x.x₁, n • x.x₂, n • x.x₃⟩⟩
/-- Scalar multiplication by `ℤ` on `CoordLie3`. -/
instance instSMulInt : SMul ℤ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  ⟨fun n x ↦ ⟨n • x.x₁, n • x.x₂, n • x.x₃⟩⟩
/-- Scalar multiplication by `ℂ` on `CoordLie3`. -/
instance instSMulComplex : SMul ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  ⟨fun c x ↦ ⟨c * x.x₁, c * x.x₂, c * x.x₃⟩⟩

@[simp] theorem zero_x₁ : (0 : CoordLie3 c₁₂ c₁₃ c₂₃).x₁ = 0 := by rfl
@[simp] theorem zero_x₂ : (0 : CoordLie3 c₁₂ c₁₃ c₂₃).x₂ = 0 := by rfl
@[simp] theorem zero_x₃ : (0 : CoordLie3 c₁₂ c₁₃ c₂₃).x₃ = 0 := by rfl
@[simp] theorem add_x₁ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x + y).x₁ = x.x₁ + y.x₁ := by rfl
@[simp] theorem add_x₂ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x + y).x₂ = x.x₂ + y.x₂ := by rfl
@[simp] theorem add_x₃ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x + y).x₃ = x.x₃ + y.x₃ := by rfl
@[simp] theorem neg_x₁ (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (-x).x₁ = -x.x₁ := by rfl
@[simp] theorem neg_x₂ (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (-x).x₂ = -x.x₂ := by rfl
@[simp] theorem neg_x₃ (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (-x).x₃ = -x.x₃ := by rfl
@[simp] theorem sub_x₁ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x - y).x₁ = x.x₁ - y.x₁ := by rfl
@[simp] theorem sub_x₂ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x - y).x₂ = x.x₂ - y.x₂ := by rfl
@[simp] theorem sub_x₃ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : (x - y).x₃ = x.x₃ - y.x₃ := by rfl
@[simp] theorem smul_x₁ (c : ℂ) (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (c • x).x₁ = c * x.x₁ := by rfl
@[simp] theorem smul_x₂ (c : ℂ) (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (c • x).x₂ = c * x.x₂ := by rfl
@[simp] theorem smul_x₃ (c : ℂ) (x : CoordLie3 c₁₂ c₁₃ c₂₃) : (c • x).x₃ = c * x.x₃ := by rfl

/-- Additive commutative group structure on `CoordLie3`. -/
instance instAddCommGroup : AddCommGroup (CoordLie3 c₁₂ c₁₃ c₂₃) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> change (0 : ℕ) • _ = 0 <;> simp
  nsmul_succ n x := by
    ext <;> change (n + 1 : ℕ) • _ = n • _ + _ <;> simp [add_mul]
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

/-- Complex vector space structure on `CoordLie3`. -/
instance instModule : Module ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Skew-symmetric bilinear bracket on `CoordLie3` determined by $(c_{12}, c_{13}, c_{23})$. -/
instance instBracket : Bracket (CoordLie3 c₁₂ c₁₃ c₂₃) (CoordLie3 c₁₂ c₁₃ c₂₃) where
  bracket x y :=
    let d₁₂ := x.x₁ * y.x₂ - x.x₂ * y.x₁
    let d₁₃ := x.x₁ * y.x₃ - x.x₃ * y.x₁
    let d₂₃ := x.x₂ * y.x₃ - x.x₃ * y.x₂
    ⟨d₁₂ * c₁₂.1 + d₁₃ * c₁₃.1 + d₂₃ * c₂₃.1,
     d₁₂ * c₁₂.2.1 + d₁₃ * c₁₃.2.1 + d₂₃ * c₂₃.2.1,
     d₁₂ * c₁₂.2.2 + d₁₃ * c₁₃.2.2 + d₂₃ * c₂₃.2.2⟩

@[simp] theorem lie_x₁ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) :
    ⁅x, y⁆.x₁ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.1 +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.1 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.1 := by rfl

@[simp] theorem lie_x₂ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) :
    ⁅x, y⁆.x₂ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.2.1 +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.2.1 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.2.1 := by rfl

@[simp] theorem lie_x₃ (x y : CoordLie3 c₁₂ c₁₃ c₂₃) :
    ⁅x, y⁆.x₃ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.2.2 +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.2.2 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.2.2 := by rfl

/-- Coordinate linear equivalence `CoordLie3 c₁₂ c₁₃ c₂₃ ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
@[simps]
def equivFin3 : CoordLie3 c₁₂ c₁₃ c₂₃ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.x₁, x.x₂, x.x₃]
  invFun f := ⟨f 0, f 1, f 2⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Standard coordinate basis $(e_1, e_2, e_3)$ of `CoordLie3`. -/
noncomputable def basis : Module.Basis (Fin 3) ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  Module.Basis.ofEquivFun equivFin3

/-- Finite-dimensionality of `CoordLie3`. -/
instance instFiniteDimensional : FiniteDimensional ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
  basis.finiteDimensional_of_finite

/-- First standard basis vector $e_1 = (1, 0, 0)$. -/
def e₁ : CoordLie3 c₁₂ c₁₃ c₂₃ := ⟨1, 0, 0⟩
/-- Second standard basis vector $e_2 = (0, 1, 0)$. -/
def e₂ : CoordLie3 c₁₂ c₁₃ c₂₃ := ⟨0, 1, 0⟩
/-- Third standard basis vector $e_3 = (0, 0, 1)$. -/
def e₃ : CoordLie3 c₁₂ c₁₃ c₂₃ := ⟨0, 0, 1⟩

@[simp] theorem e₁_x₁ : (e₁ : CoordLie3 c₁₂ c₁₃ c₂₃).x₁ = 1 := by rfl
@[simp] theorem e₁_x₂ : (e₁ : CoordLie3 c₁₂ c₁₃ c₂₃).x₂ = 0 := by rfl
@[simp] theorem e₁_x₃ : (e₁ : CoordLie3 c₁₂ c₁₃ c₂₃).x₃ = 0 := by rfl
@[simp] theorem e₂_x₁ : (e₂ : CoordLie3 c₁₂ c₁₃ c₂₃).x₁ = 0 := by rfl
@[simp] theorem e₂_x₂ : (e₂ : CoordLie3 c₁₂ c₁₃ c₂₃).x₂ = 1 := by rfl
@[simp] theorem e₂_x₃ : (e₂ : CoordLie3 c₁₂ c₁₃ c₂₃).x₃ = 0 := by rfl
@[simp] theorem e₃_x₁ : (e₃ : CoordLie3 c₁₂ c₁₃ c₂₃).x₁ = 0 := by rfl
@[simp] theorem e₃_x₂ : (e₃ : CoordLie3 c₁₂ c₁₃ c₂₃).x₂ = 0 := by rfl
@[simp] theorem e₃_x₃ : (e₃ : CoordLie3 c₁₂ c₁₃ c₂₃).x₃ = 1 := by rfl

@[simp] theorem basis_zero : (basis : Module.Basis (Fin 3) ℂ (CoordLie3 c₁₂ c₁₃ c₂₃)) 0 = e₁ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp] theorem basis_one : (basis : Module.Basis (Fin 3) ℂ (CoordLie3 c₁₂ c₁₃ c₂₃)) 1 = e₂ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp] theorem basis_two : (basis : Module.Basis (Fin 3) ℂ (CoordLie3 c₁₂ c₁₃ c₂₃)) 2 = e₃ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

/-- Coordinate decomposition $x = x_1 e_1 + x_2 e_2 + x_3 e_3$. -/
theorem eq_sum_basis (x : CoordLie3 c₁₂ c₁₃ c₂₃) :
    x = x.x₁ • e₁ + x.x₂ • e₂ + x.x₃ • e₃ := by
  ext <;> simp

/-- The complex dimension of `CoordLie3` is $3$. -/
@[simp] theorem finrank_eq : Module.finrank ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) = 3 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

/-- Additivity in the first argument for `CoordLie3`. -/
theorem add_lie (x y z : CoordLie3 c₁₂ c₁₃ c₂₃) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext <;> simp only [add_x₁, add_x₂, add_x₃, lie_x₁, lie_x₂, lie_x₃] <;> ring

/-- Additivity in the second argument for `CoordLie3`. -/
theorem lie_add (x y z : CoordLie3 c₁₂ c₁₃ c₂₃) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext <;> simp only [add_x₁, add_x₂, add_x₃, lie_x₁, lie_x₂, lie_x₃] <;> ring

/-- Self-annihilation for `CoordLie3`. -/
theorem lie_self (x : CoordLie3 c₁₂ c₁₃ c₂₃) : ⁅x, x⁆ = 0 := by
  ext <;> simp only [zero_x₁, zero_x₂, zero_x₃, lie_x₁, lie_x₂, lie_x₃] <;> ring

/-- Scalar compatibility in the second argument for `CoordLie3`. -/
theorem lie_smul (c : ℂ) (x y : CoordLie3 c₁₂ c₁₃ c₂₃) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  ext <;> simp only [smul_x₁, smul_x₂, smul_x₃, lie_x₁, lie_x₂, lie_x₃] <;> ring

/-- Jacobi identity for `CoordLie3` from the single basis Jacobi condition. -/
theorem leibniz_lie
    (hJ : ⁅(⟨c₁₂.1, c₁₂.2.1, c₁₂.2.2⟩ : CoordLie3 c₁₂ c₁₃ c₂₃), (e₃ : CoordLie3 c₁₂ c₁₃ c₂₃)⁆ +
          ⁅(⟨c₂₃.1, c₂₃.2.1, c₂₃.2.2⟩ : CoordLie3 c₁₂ c₁₃ c₂₃), (e₁ : CoordLie3 c₁₂ c₁₃ c₂₃)⁆ -
          ⁅(⟨c₁₃.1, c₁₃.2.1, c₁₃.2.2⟩ : CoordLie3 c₁₂ c₁₃ c₂₃), (e₂ : CoordLie3 c₁₂ c₁₃ c₂₃)⁆ =
          (0 : CoordLie3 c₁₂ c₁₃ c₂₃))
    (x y z : CoordLie3 c₁₂ c₁₃ c₂₃) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h₁ := congr_arg x₁ hJ
  have h₂ := congr_arg x₂ hJ
  have h₃ := congr_arg x₃ hJ
  simp only [add_x₁, add_x₂, add_x₃, sub_x₁, sub_x₂, sub_x₃, zero_x₁, zero_x₂, zero_x₃,
    lie_x₁, lie_x₂, lie_x₃, e₁_x₁, e₁_x₂, e₁_x₃, e₂_x₁, e₂_x₂, e₂_x₃, e₃_x₁, e₃_x₂, e₃_x₃]
    at h₁ h₂ h₃
  ext
  · simp only [add_x₁, lie_x₁, lie_x₂, lie_x₃]
    linear_combination -(x.x₁ * (y.x₂ * z.x₃ - y.x₃ * z.x₂) -
      x.x₂ * (y.x₁ * z.x₃ - y.x₃ * z.x₁) +
      x.x₃ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)) * h₁
  · simp only [add_x₂, lie_x₁, lie_x₂, lie_x₃]
    linear_combination -(x.x₁ * (y.x₂ * z.x₃ - y.x₃ * z.x₂) -
      x.x₂ * (y.x₁ * z.x₃ - y.x₃ * z.x₁) +
      x.x₃ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)) * h₂
  · simp only [add_x₃, lie_x₁, lie_x₂, lie_x₃]
    linear_combination -(x.x₁ * (y.x₂ * z.x₃ - y.x₃ * z.x₂) -
      x.x₂ * (y.x₁ * z.x₃ - y.x₃ * z.x₁) +
      x.x₃ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)) * h₃

end CoordLie3

/-- Four-dimensional complex coordinate carrier parameterized by structure constants
$(c_{12}, c_{13}, c_{14}, c_{23}, c_{24}, c_{34})$ for
$([e_1, e_2], [e_1, e_3], [e_1, e_4], [e_2, e_3], [e_2, e_4], [e_3, e_4])$. -/
@[ext]
structure CoordLie4 (c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ) where
  /-- First coordinate along $e_1$. -/
  x₁ : ℂ
  /-- Second coordinate along $e_2$. -/
  x₂ : ℂ
  /-- Third coordinate along $e_3$. -/
  x₃ : ℂ
  /-- Fourth coordinate along $e_4$. -/
  x₄ : ℂ

namespace CoordLie4

variable {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ}

/-- Zero vector of `CoordLie4`. -/
instance instZero : Zero (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Vector addition on `CoordLie4`. -/
instance instAdd : Add (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun x y ↦ ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃, x.x₄ + y.x₄⟩⟩
/-- Vector negation on `CoordLie4`. -/
instance instNeg : Neg (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun x ↦ ⟨-x.x₁, -x.x₂, -x.x₃, -x.x₄⟩⟩
/-- Vector subtraction on `CoordLie4`. -/
instance instSub : Sub (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun x y ↦ ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃, x.x₄ - y.x₄⟩⟩
/-- Scalar multiplication by `ℕ` on `CoordLie4`. -/
instance instSMulNat : SMul ℕ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun n x ↦ ⟨n • x.x₁, n • x.x₂, n • x.x₃, n • x.x₄⟩⟩
/-- Scalar multiplication by `ℤ` on `CoordLie4`. -/
instance instSMulInt : SMul ℤ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun n x ↦ ⟨n • x.x₁, n • x.x₂, n • x.x₃, n • x.x₄⟩⟩
/-- Scalar multiplication by `ℂ` on `CoordLie4`. -/
instance instSMulComplex : SMul ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  ⟨fun c x ↦ ⟨c * x.x₁, c * x.x₂, c * x.x₃, c * x.x₄⟩⟩

@[simp] theorem zero_x₁ : (0 : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₁ = 0 := by rfl
@[simp] theorem zero_x₂ : (0 : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₂ = 0 := by rfl
@[simp] theorem zero_x₃ : (0 : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₃ = 0 := by rfl
@[simp] theorem zero_x₄ : (0 : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₄ = 0 := by rfl
@[simp] theorem add_x₁ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x + y).x₁ = x.x₁ + y.x₁ := by rfl
@[simp] theorem add_x₂ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x + y).x₂ = x.x₂ + y.x₂ := by rfl
@[simp] theorem add_x₃ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x + y).x₃ = x.x₃ + y.x₃ := by rfl
@[simp] theorem add_x₄ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x + y).x₄ = x.x₄ + y.x₄ := by rfl
@[simp] theorem neg_x₁ (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : (-x).x₁ = -x.x₁ := by rfl
@[simp] theorem neg_x₂ (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : (-x).x₂ = -x.x₂ := by rfl
@[simp] theorem neg_x₃ (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : (-x).x₃ = -x.x₃ := by rfl
@[simp] theorem neg_x₄ (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : (-x).x₄ = -x.x₄ := by rfl
@[simp] theorem sub_x₁ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x - y).x₁ = x.x₁ - y.x₁ := by rfl
@[simp] theorem sub_x₂ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x - y).x₂ = x.x₂ - y.x₂ := by rfl
@[simp] theorem sub_x₃ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x - y).x₃ = x.x₃ - y.x₃ := by rfl
@[simp] theorem sub_x₄ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (x - y).x₄ = x.x₄ - y.x₄ := by rfl
@[simp] theorem smul_x₁ (c : ℂ) (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (c • x).x₁ = c * x.x₁ := by rfl
@[simp] theorem smul_x₂ (c : ℂ) (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (c • x).x₂ = c * x.x₂ := by rfl
@[simp] theorem smul_x₃ (c : ℂ) (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (c • x).x₃ = c * x.x₃ := by rfl
@[simp] theorem smul_x₄ (c : ℂ) (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    (c • x).x₄ = c * x.x₄ := by rfl

/-- Additive commutative group structure on `CoordLie4`. -/
instance instAddCommGroup : AddCommGroup (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> change (0 : ℕ) • _ = 0 <;> simp
  nsmul_succ n x := by
    ext <;> change (n + 1 : ℕ) • _ = n • _ + _ <;> simp [add_mul]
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

/-- Complex vector space structure on `CoordLie4`. -/
instance instModule : Module ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Skew-symmetric bilinear bracket on `CoordLie4` determined by structure constants. -/
instance instBracket :
    Bracket (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) where
  bracket x y :=
    let d₁₂ := x.x₁ * y.x₂ - x.x₂ * y.x₁
    let d₁₃ := x.x₁ * y.x₃ - x.x₃ * y.x₁
    let d₁₄ := x.x₁ * y.x₄ - x.x₄ * y.x₁
    let d₂₃ := x.x₂ * y.x₃ - x.x₃ * y.x₂
    let d₂₄ := x.x₂ * y.x₄ - x.x₄ * y.x₂
    let d₃₄ := x.x₃ * y.x₄ - x.x₄ * y.x₃
    ⟨d₁₂ * c₁₂.1 + d₁₃ * c₁₃.1 + d₁₄ * c₁₄.1 +
      d₂₃ * c₂₃.1 + d₂₄ * c₂₄.1 + d₃₄ * c₃₄.1,
     d₁₂ * c₁₂.2.1 + d₁₃ * c₁₃.2.1 + d₁₄ * c₁₄.2.1 +
      d₂₃ * c₂₃.2.1 + d₂₄ * c₂₄.2.1 + d₃₄ * c₃₄.2.1,
     d₁₂ * c₁₂.2.2.1 + d₁₃ * c₁₃.2.2.1 + d₁₄ * c₁₄.2.2.1 +
      d₂₃ * c₂₃.2.2.1 + d₂₄ * c₂₄.2.2.1 + d₃₄ * c₃₄.2.2.1,
     d₁₂ * c₁₂.2.2.2 + d₁₃ * c₁₃.2.2.2 + d₁₄ * c₁₄.2.2.2 +
      d₂₃ * c₂₃.2.2.2 + d₂₄ * c₂₄.2.2.2 + d₃₄ * c₃₄.2.2.2⟩

@[simp] theorem lie_x₁ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, y⁆.x₁ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.1 + (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.1 +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * c₁₄.1 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.1 +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * c₂₄.1 + (x.x₃ * y.x₄ - x.x₄ * y.x₃) * c₃₄.1 := by rfl

@[simp] theorem lie_x₂ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, y⁆.x₂ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.2.1 + (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.2.1 +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * c₁₄.2.1 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.2.1 +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * c₂₄.2.1 + (x.x₃ * y.x₄ - x.x₄ * y.x₃) * c₃₄.2.1 := by rfl

@[simp] theorem lie_x₃ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, y⁆.x₃ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.2.2.1 + (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.2.2.1 +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * c₁₄.2.2.1 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.2.2.1 +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * c₂₄.2.2.1 +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * c₃₄.2.2.1 := by rfl

@[simp] theorem lie_x₄ (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, y⁆.x₄ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * c₁₂.2.2.2 + (x.x₁ * y.x₃ - x.x₃ * y.x₁) * c₁₃.2.2.2 +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * c₁₄.2.2.2 + (x.x₂ * y.x₃ - x.x₃ * y.x₂) * c₂₃.2.2.2 +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * c₂₄.2.2.2 +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * c₃₄.2.2.2 := by rfl

/-- Coordinate linear equivalence `CoordLie4 ... ≃ₗ[ℂ] (Fin 4 → ℂ)`. -/
@[simps]
def equivFin4 : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x.x₁, x.x₂, x.x₃, x.x₄]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Standard coordinate basis $(e_1, e_2, e_3, e_4)$ of `CoordLie4`. -/
noncomputable def basis : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  Module.Basis.ofEquivFun equivFin4

/-- Finite-dimensionality of `CoordLie4`. -/
instance instFiniteDimensional : FiniteDimensional ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
  basis.finiteDimensional_of_finite

/-- First standard basis vector $e_1 = (1, 0, 0, 0)$. -/
def e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := ⟨1, 0, 0, 0⟩
/-- Second standard basis vector $e_2 = (0, 1, 0, 0)$. -/
def e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := ⟨0, 1, 0, 0⟩
/-- Third standard basis vector $e_3 = (0, 0, 1, 0)$. -/
def e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := ⟨0, 0, 1, 0⟩
/-- Fourth standard basis vector $e_4 = (0, 0, 0, 1)$. -/
def e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := ⟨0, 0, 0, 1⟩

@[simp] theorem e₁_x₁ : (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₁ = 1 := by rfl
@[simp] theorem e₁_x₂ : (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₂ = 0 := by rfl
@[simp] theorem e₁_x₃ : (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₃ = 0 := by rfl
@[simp] theorem e₁_x₄ : (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₄ = 0 := by rfl
@[simp] theorem e₂_x₁ : (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₁ = 0 := by rfl
@[simp] theorem e₂_x₂ : (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₂ = 1 := by rfl
@[simp] theorem e₂_x₃ : (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₃ = 0 := by rfl
@[simp] theorem e₂_x₄ : (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₄ = 0 := by rfl
@[simp] theorem e₃_x₁ : (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₁ = 0 := by rfl
@[simp] theorem e₃_x₂ : (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₂ = 0 := by rfl
@[simp] theorem e₃_x₃ : (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₃ = 1 := by rfl
@[simp] theorem e₃_x₄ : (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₄ = 0 := by rfl
@[simp] theorem e₄_x₁ : (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₁ = 0 := by rfl
@[simp] theorem e₄_x₂ : (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₂ = 0 := by rfl
@[simp] theorem e₄_x₃ : (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₃ = 0 := by rfl
@[simp] theorem e₄_x₄ : (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄).x₄ = 1 := by rfl

@[simp] theorem basis_zero :
    (basis : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)) 0 = e₁ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp] theorem basis_one :
    (basis : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)) 1 = e₂ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp] theorem basis_two :
    (basis : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)) 2 = e₃ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp] theorem basis_three :
    (basis : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)) 3 = e₄ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

/-- Coordinate decomposition $x = x_1 e_1 + x_2 e_2 + x_3 e_3 + x_4 e_4$. -/
theorem eq_sum_basis (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    x = x.x₁ • e₁ + x.x₂ • e₂ + x.x₃ • e₃ + x.x₄ • e₄ := by
  ext <;> simp

/-- The complex dimension of `CoordLie4` is $4$. -/
@[simp] theorem finrank_eq :
    Module.finrank ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) = 4 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

/-- Additivity in the first argument for `CoordLie4`. -/
theorem add_lie (x y z : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext <;> simp only [add_x₁, add_x₂, add_x₃, add_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄] <;> ring

/-- Additivity in the second argument for `CoordLie4`. -/
theorem lie_add (x y z : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext <;> simp only [add_x₁, add_x₂, add_x₃, add_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄] <;> ring

/-- Self-annihilation for `CoordLie4`. -/
theorem lie_self (x : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : ⁅x, x⁆ = 0 := by
  ext <;> simp only [zero_x₁, zero_x₂, zero_x₃, zero_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄] <;> ring

/-- Scalar compatibility in the second argument for `CoordLie4`. -/
theorem lie_smul (c : ℂ) (x y : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  ext <;> simp only [smul_x₁, smul_x₂, smul_x₃, smul_x₄,
    lie_x₁, lie_x₂, lie_x₃, lie_x₄] <;> ring

/-- Construct a `CoordLie4` element from a quadruple of complex coordinates. -/
@[simp] def ofTuple (p : ℂ × ℂ × ℂ × ℂ) : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- Jacobi identity for `CoordLie4` from the four triple basis Jacobi equations. -/
theorem leibniz_lie
    (h₁₂₃ : ⁅(ofTuple c₁₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ +
            ⁅(ofTuple c₂₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ -
            ⁅(ofTuple c₁₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ = 0)
    (h₁₂₄ : ⁅(ofTuple c₁₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ +
            ⁅(ofTuple c₂₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ -
            ⁅(ofTuple c₁₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ = 0)
    (h₁₃₄ : ⁅(ofTuple c₁₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ +
            ⁅(ofTuple c₃₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ -
            ⁅(ofTuple c₁₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ = 0)
    (h₂₃₄ : ⁅(ofTuple c₂₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ +
            ⁅(ofTuple c₃₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ -
            ⁅(ofTuple c₂₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
              (e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄)⁆ = 0)
    (x y z : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have J₁₂₃_1 := congr_arg x₁ h₁₂₃
  have J₁₂₃_2 := congr_arg x₂ h₁₂₃
  have J₁₂₃_3 := congr_arg x₃ h₁₂₃
  have J₁₂₃_4 := congr_arg x₄ h₁₂₃
  have J₁₂₄_1 := congr_arg x₁ h₁₂₄
  have J₁₂₄_2 := congr_arg x₂ h₁₂₄
  have J₁₂₄_3 := congr_arg x₃ h₁₂₄
  have J₁₂₄_4 := congr_arg x₄ h₁₂₄
  have J₁₃₄_1 := congr_arg x₁ h₁₃₄
  have J₁₃₄_2 := congr_arg x₂ h₁₃₄
  have J₁₃₄_3 := congr_arg x₃ h₁₃₄
  have J₁₃₄_4 := congr_arg x₄ h₁₃₄
  have J₂₃₄_1 := congr_arg x₁ h₂₃₄
  have J₂₃₄_2 := congr_arg x₂ h₂₃₄
  have J₂₃₄_3 := congr_arg x₃ h₂₃₄
  have J₂₃₄_4 := congr_arg x₄ h₂₃₄
  simp only [ofTuple, add_x₁, add_x₂, add_x₃, add_x₄, sub_x₁, sub_x₂, sub_x₃, sub_x₄,
    zero_x₁, zero_x₂, zero_x₃, zero_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄,
    e₁_x₁, e₁_x₂, e₁_x₃, e₁_x₄, e₂_x₁, e₂_x₂, e₂_x₃, e₂_x₄,
    e₃_x₁, e₃_x₂, e₃_x₃, e₃_x₄] at J₁₂₃_1 J₁₂₃_2 J₁₂₃_3 J₁₂₃_4
  simp only [ofTuple, add_x₁, add_x₂, add_x₃, add_x₄, sub_x₁, sub_x₂, sub_x₃, sub_x₄,
    zero_x₁, zero_x₂, zero_x₃, zero_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄,
    e₁_x₁, e₁_x₂, e₁_x₃, e₁_x₄, e₂_x₁, e₂_x₂, e₂_x₃, e₂_x₄,
    e₄_x₁, e₄_x₂, e₄_x₃, e₄_x₄] at J₁₂₄_1 J₁₂₄_2 J₁₂₄_3 J₁₂₄_4
  simp only [ofTuple, add_x₁, add_x₂, add_x₃, add_x₄, sub_x₁, sub_x₂, sub_x₃, sub_x₄,
    zero_x₁, zero_x₂, zero_x₃, zero_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄,
    e₁_x₁, e₁_x₂, e₁_x₃, e₁_x₄,
    e₃_x₁, e₃_x₂, e₃_x₃, e₃_x₄, e₄_x₁, e₄_x₂, e₄_x₃, e₄_x₄] at J₁₃₄_1 J₁₃₄_2 J₁₃₄_3 J₁₃₄_4
  simp only [ofTuple, add_x₁, add_x₂, add_x₃, add_x₄, sub_x₁, sub_x₂, sub_x₃, sub_x₄,
    zero_x₁, zero_x₂, zero_x₃, zero_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄,
    e₂_x₁, e₂_x₂, e₂_x₃, e₂_x₄,
    e₃_x₁, e₃_x₂, e₃_x₃, e₃_x₄, e₄_x₁, e₄_x₂, e₄_x₃, e₄_x₄] at J₂₃₄_1 J₂₃₄_2 J₂₃₄_3 J₂₃₄_4
  let d₁₂₃ :=
    x.x₁ * (y.x₂ * z.x₃ - y.x₃ * z.x₂) - x.x₂ * (y.x₁ * z.x₃ - y.x₃ * z.x₁) +
      x.x₃ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)
  let d₁₂₄ :=
    x.x₁ * (y.x₂ * z.x₄ - y.x₄ * z.x₂) - x.x₂ * (y.x₁ * z.x₄ - y.x₄ * z.x₁) +
      x.x₄ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)
  let d₁₃₄ :=
    x.x₁ * (y.x₃ * z.x₄ - y.x₄ * z.x₃) - x.x₃ * (y.x₁ * z.x₄ - y.x₄ * z.x₁) +
      x.x₄ * (y.x₁ * z.x₃ - y.x₃ * z.x₁)
  let d₂₃₄ :=
    x.x₂ * (y.x₃ * z.x₄ - y.x₄ * z.x₃) - x.x₃ * (y.x₂ * z.x₄ - y.x₄ * z.x₂) +
      x.x₄ * (y.x₂ * z.x₃ - y.x₃ * z.x₂)
  ext
  · simp only [add_x₁, lie_x₁, lie_x₂, lie_x₃, lie_x₄]
    linear_combination -d₁₂₃ * J₁₂₃_1 - d₁₂₄ * J₁₂₄_1 - d₁₃₄ * J₁₃₄_1 - d₂₃₄ * J₂₃₄_1
  · simp only [add_x₂, lie_x₁, lie_x₂, lie_x₃, lie_x₄]
    linear_combination -d₁₂₃ * J₁₂₃_2 - d₁₂₄ * J₁₂₄_2 - d₁₃₄ * J₁₃₄_2 - d₂₃₄ * J₂₃₄_2
  · simp only [add_x₃, lie_x₁, lie_x₂, lie_x₃, lie_x₄]
    linear_combination -d₁₂₃ * J₁₂₃_3 - d₁₂₄ * J₁₂₄_3 - d₁₃₄ * J₁₃₄_3 - d₂₃₄ * J₂₃₄_3
  · simp only [add_x₄, lie_x₁, lie_x₂, lie_x₃, lie_x₄]
    linear_combination -d₁₂₃ * J₁₂₃_4 - d₁₂₄ * J₁₂₄_4 - d₁₃₄ * J₁₃₄_4 - d₂₃₄ * J₂₃₄_4

end CoordLie4

/-! ### Part A: Explicit Three-Dimensional Complex Lie Algebra Models -/

/-- The three-dimensional abelian complex Lie algebra $\mathbb{C}^3$, with all brackets zero. -/
abbrev Lie3Abelian : Type := CoordLie3 (0, 0, 0) (0, 0, 0) (0, 0, 0)

namespace Lie3Abelian

/-- Lie ring structure on `Lie3Abelian`. -/
instance instLieRing : LieRing Lie3Abelian where
  add_lie := CoordLie3.add_lie
  lie_add := CoordLie3.lie_add
  lie_self := CoordLie3.lie_self
  leibniz_lie := CoordLie3.leibniz_lie (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie3Abelian`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie3Abelian where
  lie_smul := CoordLie3.lie_smul

/-- Standard basis of `Lie3Abelian`. -/
noncomputable abbrev basis : Module.Basis (Fin 3) ℂ Lie3Abelian := CoordLie3.basis
/-- First basis vector $e_1$ of `Lie3Abelian`. -/
abbrev e₁ : Lie3Abelian := CoordLie3.e₁
/-- Second basis vector $e_2$ of `Lie3Abelian`. -/
abbrev e₂ : Lie3Abelian := CoordLie3.e₂
/-- Third basis vector $e_3$ of `Lie3Abelian`. -/
abbrev e₃ : Lie3Abelian := CoordLie3.e₃

theorem finrank_eq : Module.finrank ℂ Lie3Abelian = 3 := CoordLie3.finrank_eq
theorem lie_eq_zero (x y : Lie3Abelian) : ⁅x, y⁆ = 0 := by ext <;> simp

end Lie3Abelian

/-- The three-dimensional Heisenberg complex Lie algebra $\mathfrak{n}_3(\mathbb{C})$ with
non-zero bracket $[e_2, e_3] = e_1$. -/
abbrev Lie3Heisenberg : Type := CoordLie3 (0, 0, 0) (0, 0, 0) (1, 0, 0)

namespace Lie3Heisenberg

/-- Lie ring structure on `Lie3Heisenberg`. -/
instance instLieRing : LieRing Lie3Heisenberg where
  add_lie := CoordLie3.add_lie
  lie_add := CoordLie3.lie_add
  lie_self := CoordLie3.lie_self
  leibniz_lie := CoordLie3.leibniz_lie (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie3Heisenberg`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie3Heisenberg where
  lie_smul := CoordLie3.lie_smul

/-- Standard basis of `Lie3Heisenberg`. -/
noncomputable abbrev basis : Module.Basis (Fin 3) ℂ Lie3Heisenberg := CoordLie3.basis
/-- First basis vector $e_1$ of `Lie3Heisenberg`. -/
abbrev e₁ : Lie3Heisenberg := CoordLie3.e₁
/-- Second basis vector $e_2$ of `Lie3Heisenberg`. -/
abbrev e₂ : Lie3Heisenberg := CoordLie3.e₂
/-- Third basis vector $e_3$ of `Lie3Heisenberg`. -/
abbrev e₃ : Lie3Heisenberg := CoordLie3.e₃

theorem finrank_eq : Module.finrank ℂ Lie3Heisenberg = 3 := CoordLie3.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = 0 := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = 0 := by ext <;> simp
theorem lie_e₂_e₃ : ⁅e₂, e₃⁆ = e₁ := by ext <;> simp

end Lie3Heisenberg

/-- The three-dimensional solvable Jordan-block complex Lie algebra $\mathfrak{r}_3(\mathbb{C})$
with non-zero brackets $[e_1, e_3] = e_1$ and $[e_2, e_3] = e_1 + e_2$. -/
abbrev Lie3SolvableJordan : Type := CoordLie3 (0, 0, 0) (1, 0, 0) (1, 1, 0)

namespace Lie3SolvableJordan

/-- Lie ring structure on `Lie3SolvableJordan`. -/
instance instLieRing : LieRing Lie3SolvableJordan where
  add_lie := CoordLie3.add_lie
  lie_add := CoordLie3.lie_add
  lie_self := CoordLie3.lie_self
  leibniz_lie := CoordLie3.leibniz_lie (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie3SolvableJordan`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie3SolvableJordan where
  lie_smul := CoordLie3.lie_smul

/-- Standard basis of `Lie3SolvableJordan`. -/
noncomputable abbrev basis : Module.Basis (Fin 3) ℂ Lie3SolvableJordan := CoordLie3.basis
/-- First basis vector $e_1$ of `Lie3SolvableJordan`. -/
abbrev e₁ : Lie3SolvableJordan := CoordLie3.e₁
/-- Second basis vector $e_2$ of `Lie3SolvableJordan`. -/
abbrev e₂ : Lie3SolvableJordan := CoordLie3.e₂
/-- Third basis vector $e_3$ of `Lie3SolvableJordan`. -/
abbrev e₃ : Lie3SolvableJordan := CoordLie3.e₃

theorem finrank_eq : Module.finrank ℂ Lie3SolvableJordan = 3 := CoordLie3.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = 0 := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = e₁ := by ext <;> simp
theorem lie_e₂_e₃ : ⁅e₂, e₃⁆ = e₁ + e₂ := by ext <;> simp

end Lie3SolvableJordan

/-- The three-dimensional solvable diagonal complex Lie algebra
$\mathfrak{r}_{3,\alpha}(\mathbb{C})$ with non-zero brackets $[e_1, e_3] = e_1$ and
$[e_2, e_3] = \alpha e_2$ ($\alpha \in \mathbb{C}$; note $\alpha = 0$ is
$\mathfrak{r}_2(\mathbb{C}) \oplus \mathbb{C}$ and $\alpha = -1$ is the unimodular solvable Lie
algebra $\mathfrak{r}_{3,-1}(\mathbb{C})$). -/
abbrev Lie3SolvableDiag (α : ℂ) : Type := CoordLie3 (0, 0, 0) (1, 0, 0) (0, α, 0)

namespace Lie3SolvableDiag

variable {α : ℂ}

/-- Lie ring structure on `Lie3SolvableDiag α`. -/
instance instLieRing (α : ℂ) : LieRing (Lie3SolvableDiag α) where
  add_lie := CoordLie3.add_lie
  lie_add := CoordLie3.lie_add
  lie_self := CoordLie3.lie_self
  leibniz_lie := CoordLie3.leibniz_lie (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie3SolvableDiag α`. -/
instance instLieAlgebra (α : ℂ) : LieAlgebra ℂ (Lie3SolvableDiag α) where
  lie_smul := CoordLie3.lie_smul

/-- Standard basis of `Lie3SolvableDiag α`. -/
noncomputable abbrev basis (α : ℂ) : Module.Basis (Fin 3) ℂ (Lie3SolvableDiag α) :=
  CoordLie3.basis
/-- First basis vector $e_1$ of `Lie3SolvableDiag α`. -/
abbrev e₁ (α : ℂ) : Lie3SolvableDiag α := CoordLie3.e₁
/-- Second basis vector $e_2$ of `Lie3SolvableDiag α`. -/
abbrev e₂ (α : ℂ) : Lie3SolvableDiag α := CoordLie3.e₂
/-- Third basis vector $e_3$ of `Lie3SolvableDiag α`. -/
abbrev e₃ (α : ℂ) : Lie3SolvableDiag α := CoordLie3.e₃

theorem finrank_eq (α : ℂ) : Module.finrank ℂ (Lie3SolvableDiag α) = 3 := CoordLie3.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁ α, e₂ α⁆ = 0 := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁ α, e₃ α⁆ = e₁ α := by ext <;> simp
theorem lie_e₂_e₃ : ⁅e₂ α, e₃ α⁆ = α • e₂ α := by ext <;> simp

end Lie3SolvableDiag

/-- The three-dimensional simple complex Lie algebra $\mathfrak{sl}_2(\mathbb{C})$ in the basis
matching $\mathcal{P}_{4,45}$ and $\mathcal{P}_{4,66}$: $[e_2, e_3] = e_1$, $[e_1, e_2] = e_2$,
and $[e_1, e_3] = -e_3$. -/
abbrev Lie3Sl2 : Type := CoordLie3 (0, 1, 0) (0, 0, -1) (1, 0, 0)

namespace Lie3Sl2

/-- Lie ring structure on `Lie3Sl2`. -/
instance instLieRing : LieRing Lie3Sl2 where
  add_lie := CoordLie3.add_lie
  lie_add := CoordLie3.lie_add
  lie_self := CoordLie3.lie_self
  leibniz_lie := CoordLie3.leibniz_lie (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie3Sl2`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie3Sl2 where
  lie_smul := CoordLie3.lie_smul

/-- Standard basis of `Lie3Sl2`. -/
noncomputable abbrev basis : Module.Basis (Fin 3) ℂ Lie3Sl2 := CoordLie3.basis
/-- First basis vector $e_1$ of `Lie3Sl2`. -/
abbrev e₁ : Lie3Sl2 := CoordLie3.e₁
/-- Second basis vector $e_2$ of `Lie3Sl2`. -/
abbrev e₂ : Lie3Sl2 := CoordLie3.e₂
/-- Third basis vector $e_3$ of `Lie3Sl2`. -/
abbrev e₃ : Lie3Sl2 := CoordLie3.e₃

theorem finrank_eq : Module.finrank ℂ Lie3Sl2 = 3 := CoordLie3.finrank_eq
theorem lie_e₂_e₃ : ⁅e₂, e₃⁆ = e₁ := by ext <;> simp
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = -e₃ := by ext <;> simp

end Lie3Sl2

/-! ### Part B: Four-Dimensional Complex Lie Algebra Models (Burde & Steinhoff 1999, Lemma 3) -/

/-- The four-dimensional abelian complex Lie algebra $\mathbb{C}^4$ with all brackets zero
(Burde–Steinhoff Lemma 3, $\mathbb{C}^4$). -/
abbrev Lie4Abelian : Type :=
  CoordLie4 (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4Abelian

/-- Lie ring structure on `Lie4Abelian`. -/
instance instLieRing : LieRing Lie4Abelian where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4Abelian`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4Abelian where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4Abelian`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4Abelian := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4Abelian`. -/
abbrev e₁ : Lie4Abelian := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4Abelian`. -/
abbrev e₂ : Lie4Abelian := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4Abelian`. -/
abbrev e₃ : Lie4Abelian := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4Abelian`. -/
abbrev e₄ : Lie4Abelian := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4Abelian = 4 := CoordLie4.finrank_eq
theorem lie_eq_zero (x y : Lie4Abelian) : ⁅x, y⁆ = 0 := by ext <;> simp

end Lie4Abelian

/-- The four-dimensional solvable complex Lie algebra
$\mathfrak{g}_1 = \mathfrak{r}_2(\mathbb{C}) \oplus \mathbb{C}^2$ with $[e_1, e_2] = e_2$
(Burde–Steinhoff Lemma 3, $\mathfrak{g}_1$). -/
abbrev Lie4G1 : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G1

/-- Lie ring structure on `Lie4G1`. -/
instance instLieRing : LieRing Lie4G1 where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G1`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4G1 where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G1`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4G1 := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G1`. -/
abbrev e₁ : Lie4G1 := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G1`. -/
abbrev e₂ : Lie4G1 := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G1`. -/
abbrev e₃ : Lie4G1 := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G1`. -/
abbrev e₄ : Lie4G1 := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4G1 = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp

end Lie4G1

/-- The four-dimensional two-step nilpotent complex Lie algebra
$\mathfrak{g}_2 = \mathfrak{n}_3(\mathbb{C}) \oplus \mathbb{C}$ with $[e_1, e_2] = e_3$
(Burde–Steinhoff Lemma 3, $\mathfrak{g}_2$). -/
abbrev Lie4G2 : Type :=
  CoordLie4 (0, 0, 1, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G2

/-- Lie ring structure on `Lie4G2`. -/
instance instLieRing : LieRing Lie4G2 where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G2`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4G2 where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G2`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4G2 := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G2`. -/
abbrev e₁ : Lie4G2 := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G2`. -/
abbrev e₂ : Lie4G2 := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G2`. -/
abbrev e₃ : Lie4G2 := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G2`. -/
abbrev e₄ : Lie4G2 := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4G2 = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp

end Lie4G2

/-- The four-dimensional decomposable solvable complex Lie algebra
$\mathfrak{g}_3 = \mathfrak{r}_2(\mathbb{C}) \oplus \mathfrak{r}_2(\mathbb{C})$ with
$[e_1, e_2] = e_2$ and $[e_3, e_4] = e_4$ (Burde–Steinhoff Lemma 3, $\mathfrak{g}_3$). -/
abbrev Lie4G3 : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 1)

namespace Lie4G3

/-- Lie ring structure on `Lie4G3`. -/
instance instLieRing : LieRing Lie4G3 where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G3`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4G3 where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G3`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4G3 := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G3`. -/
abbrev e₁ : Lie4G3 := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G3`. -/
abbrev e₂ : Lie4G3 := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G3`. -/
abbrev e₃ : Lie4G3 := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G3`. -/
abbrev e₄ : Lie4G3 := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4G3 = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp
theorem lie_e₃_e₄ : ⁅e₃, e₄⁆ = e₄ := by ext <;> simp

end Lie4G3

/-- The four-dimensional filiform nilpotent complex Lie algebra
$\mathfrak{g}_4 = \mathfrak{n}_4(\mathbb{C})$ with $[e_1, e_2] = e_3$ and $[e_1, e_3] = e_4$
(Burde–Steinhoff Lemma 3, $\mathfrak{g}_4$). -/
abbrev Lie4G4 : Type :=
  CoordLie4 (0, 0, 1, 0) (0, 0, 0, 1) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G4

/-- Lie ring structure on `Lie4G4`. -/
instance instLieRing : LieRing Lie4G4 where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G4`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4G4 where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G4`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4G4 := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G4`. -/
abbrev e₁ : Lie4G4 := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G4`. -/
abbrev e₂ : Lie4G4 := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G4`. -/
abbrev e₃ : Lie4G4 := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G4`. -/
abbrev e₄ : Lie4G4 := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4G4 = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = e₄ := by ext <;> simp

end Lie4G4

/-- The four-dimensional solvable complex Lie algebra $\mathfrak{g}_5(\alpha)$ ($\alpha \in
\mathbb{C}$) with $[e_1, e_2] = e_2$, $[e_1, e_3] = e_2 + e_3$, and $[e_1, e_4] = \alpha e_4$
(Burde–Steinhoff Lemma 3, Jordan-plus-eigenvalue family; $\alpha = 0$ is
$\mathfrak{r}_3(\mathbb{C}) \oplus \mathbb{C}$). -/
abbrev Lie4G5 (α : ℂ) : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 1, 1, 0) (0, 0, 0, α) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G5

variable {α : ℂ}

/-- Lie ring structure on `Lie4G5 α`. -/
instance instLieRing (α : ℂ) : LieRing (Lie4G5 α) where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G5 α`. -/
instance instLieAlgebra (α : ℂ) : LieAlgebra ℂ (Lie4G5 α) where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G5 α`. -/
noncomputable abbrev basis (α : ℂ) : Module.Basis (Fin 4) ℂ (Lie4G5 α) := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G5 α`. -/
abbrev e₁ (α : ℂ) : Lie4G5 α := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G5 α`. -/
abbrev e₂ (α : ℂ) : Lie4G5 α := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G5 α`. -/
abbrev e₃ (α : ℂ) : Lie4G5 α := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G5 α`. -/
abbrev e₄ (α : ℂ) : Lie4G5 α := CoordLie4.e₄

theorem finrank_eq (α : ℂ) : Module.finrank ℂ (Lie4G5 α) = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁ α, e₂ α⁆ = e₂ α := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁ α, e₃ α⁆ = e₂ α + e₃ α := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁ α, e₄ α⁆ = α • e₄ α := by ext <;> simp

end Lie4G5

/-- The four-dimensional solvable complex Lie algebra $\mathfrak{g}_6$ with single $3 \times 3$
Jordan block at eigenvalue $1$: $[e_1, e_2] = e_2$, $[e_1, e_3] = e_2 + e_3$, and
$[e_1, e_4] = e_3 + e_4$ (Burde–Steinhoff Lemma 3, $\mathfrak{g}_7$). -/
abbrev Lie4G6 : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 1, 1, 0) (0, 0, 1, 1) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G6

/-- Lie ring structure on `Lie4G6`. -/
instance instLieRing : LieRing Lie4G6 where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G6`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4G6 where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G6`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4G6 := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G6`. -/
abbrev e₁ : Lie4G6 := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G6`. -/
abbrev e₂ : Lie4G6 := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G6`. -/
abbrev e₃ : Lie4G6 := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G6`. -/
abbrev e₄ : Lie4G6 := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4G6 = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = e₂ + e₃ := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁, e₄⁆ = e₃ + e₄ := by ext <;> simp

end Lie4G6

/-- The four-dimensional solvable diagonal complex Lie algebra $\mathfrak{g}_7(\alpha, \beta)$
($\alpha, \beta \in \mathbb{C}$) with $[e_1, e_2] = e_2$, $[e_1, e_3] = \alpha e_3$, and
$[e_1, e_4] = \beta e_4$ (Burde–Steinhoff Lemma 3, diagonal solvable family). -/
abbrev Lie4G7 (α β : ℂ) : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 0, α, 0) (0, 0, 0, β) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4G7

variable {α β : ℂ}

/-- Lie ring structure on `Lie4G7 α β`. -/
instance instLieRing (α β : ℂ) : LieRing (Lie4G7 α β) where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4G7 α β`. -/
instance instLieAlgebra (α β : ℂ) : LieAlgebra ℂ (Lie4G7 α β) where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4G7 α β`. -/
noncomputable abbrev basis (α β : ℂ) : Module.Basis (Fin 4) ℂ (Lie4G7 α β) := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4G7 α β`. -/
abbrev e₁ (α β : ℂ) : Lie4G7 α β := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4G7 α β`. -/
abbrev e₂ (α β : ℂ) : Lie4G7 α β := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4G7 α β`. -/
abbrev e₃ (α β : ℂ) : Lie4G7 α β := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4G7 α β`. -/
abbrev e₄ (α β : ℂ) : Lie4G7 α β := CoordLie4.e₄

theorem finrank_eq (α β : ℂ) : Module.finrank ℂ (Lie4G7 α β) = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁ α β, e₂ α β⁆ = e₂ α β := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁ α β, e₃ α β⁆ = α • e₃ α β := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁ α β, e₄ α β⁆ = β • e₄ α β := by ext <;> simp

end Lie4G7

/-- The four-dimensional solvable complex Lie algebra with $[e_1, e_2] = e_3$ and
$[e_1, e_4] = e_4$, corresponding to $\mathbb{C} \ltimes_A \mathbb{C}^3$ where $A$ has a
$2 \times 2$ Jordan block at eigenvalue $0$ and eigenvalue $1$ (Burde–Steinhoff Lemma 3,
central-nilpotent extension of $\mathfrak{r}_2(\mathbb{C})$). -/
abbrev Lie4AbelianNilpExt : Type :=
  CoordLie4 (0, 0, 1, 0) (0, 0, 0, 0) (0, 0, 0, 1) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4AbelianNilpExt

/-- Lie ring structure on `Lie4AbelianNilpExt`. -/
instance instLieRing : LieRing Lie4AbelianNilpExt where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4AbelianNilpExt`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4AbelianNilpExt where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4AbelianNilpExt`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4AbelianNilpExt := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4AbelianNilpExt`. -/
abbrev e₁ : Lie4AbelianNilpExt := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4AbelianNilpExt`. -/
abbrev e₂ : Lie4AbelianNilpExt := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4AbelianNilpExt`. -/
abbrev e₃ : Lie4AbelianNilpExt := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4AbelianNilpExt`. -/
abbrev e₄ : Lie4AbelianNilpExt := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4AbelianNilpExt = 4 := CoordLie4.finrank_eq
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁, e₄⁆ = e₄ := by ext <;> simp

end Lie4AbelianNilpExt

/-- The four-dimensional solvable complex Lie algebra $\mathfrak{n}_3(\mathbb{C}) \rtimes_\alpha
\mathbb{C}$ ($\alpha \in \mathbb{C}$) with $[e_2, e_3] = e_4$, $[e_1, e_2] = e_2$,
$[e_1, e_3] = \alpha e_3$, and $[e_1, e_4] = (1 + \alpha) e_4$ (Burde–Steinhoff Lemma 3,
diagonal Heisenberg semidirect family). -/
abbrev Lie4HeisDiag (α : ℂ) : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 0, α, 0) (0, 0, 0, 1 + α) (0, 0, 0, 1) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4HeisDiag

variable {α : ℂ}

/-- Lie ring structure on `Lie4HeisDiag α`. -/
instance instLieRing (α : ℂ) : LieRing (Lie4HeisDiag α) where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4HeisDiag α`. -/
instance instLieAlgebra (α : ℂ) : LieAlgebra ℂ (Lie4HeisDiag α) where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4HeisDiag α`. -/
noncomputable abbrev basis (α : ℂ) : Module.Basis (Fin 4) ℂ (Lie4HeisDiag α) := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4HeisDiag α`. -/
abbrev e₁ (α : ℂ) : Lie4HeisDiag α := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4HeisDiag α`. -/
abbrev e₂ (α : ℂ) : Lie4HeisDiag α := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4HeisDiag α`. -/
abbrev e₃ (α : ℂ) : Lie4HeisDiag α := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4HeisDiag α`. -/
abbrev e₄ (α : ℂ) : Lie4HeisDiag α := CoordLie4.e₄

theorem finrank_eq (α : ℂ) : Module.finrank ℂ (Lie4HeisDiag α) = 4 := CoordLie4.finrank_eq
theorem lie_e₂_e₃ : ⁅e₂ α, e₃ α⁆ = e₄ α := by ext <;> simp
theorem lie_e₁_e₂ : ⁅e₁ α, e₂ α⁆ = e₂ α := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁ α, e₃ α⁆ = α • e₃ α := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁ α, e₄ α⁆ = (1 + α) • e₄ α := by ext <;> simp

end Lie4HeisDiag

/-- The four-dimensional solvable complex Lie algebra $\mathfrak{n}_3(\mathbb{C}) \rtimes_J
\mathbb{C}$ with $[e_2, e_3] = e_4$, $[e_1, e_2] = e_2$, $[e_1, e_3] = e_2 + e_3$, and
$[e_1, e_4] = 2 e_4$ (Burde–Steinhoff Lemma 3, Jordan Heisenberg semidirect product). -/
abbrev Lie4HeisJordan : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 1, 1, 0) (0, 0, 0, 2) (0, 0, 0, 1) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4HeisJordan

/-- Lie ring structure on `Lie4HeisJordan`. -/
instance instLieRing : LieRing Lie4HeisJordan where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp; norm_num) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4HeisJordan`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4HeisJordan where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4HeisJordan`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4HeisJordan := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4HeisJordan`. -/
abbrev e₁ : Lie4HeisJordan := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4HeisJordan`. -/
abbrev e₂ : Lie4HeisJordan := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4HeisJordan`. -/
abbrev e₃ : Lie4HeisJordan := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4HeisJordan`. -/
abbrev e₄ : Lie4HeisJordan := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4HeisJordan = 4 := CoordLie4.finrank_eq
theorem lie_e₂_e₃ : ⁅e₂, e₃⁆ = e₄ := by ext <;> simp
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = e₂ + e₃ := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁, e₄⁆ = (2 : ℂ) • e₄ := by ext <;> simp

end Lie4HeisJordan

/-- The four-dimensional reductive complex Lie algebra
$\mathfrak{sl}_2(\mathbb{C}) \oplus \mathbb{C}$ with $[e_2, e_3] = e_1$, $[e_1, e_2] = e_2$,
$[e_1, e_3] = -e_3$, and $e_4$ central (Burde–Steinhoff Lemma 3, $\mathfrak{sl}_2(\mathbb{C})
\oplus \mathbb{C}$). -/
abbrev Lie4Sl2PlusC : Type :=
  CoordLie4 (0, 1, 0, 0) (0, 0, -1, 0) (0, 0, 0, 0) (1, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)

namespace Lie4Sl2PlusC

/-- Lie ring structure on `Lie4Sl2PlusC`. -/
instance instLieRing : LieRing Lie4Sl2PlusC where
  add_lie := CoordLie4.add_lie
  lie_add := CoordLie4.lie_add
  lie_self := CoordLie4.lie_self
  leibniz_lie := CoordLie4.leibniz_lie (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)

/-- Complex Lie algebra structure on `Lie4Sl2PlusC`. -/
instance instLieAlgebra : LieAlgebra ℂ Lie4Sl2PlusC where
  lie_smul := CoordLie4.lie_smul

/-- Standard basis of `Lie4Sl2PlusC`. -/
noncomputable abbrev basis : Module.Basis (Fin 4) ℂ Lie4Sl2PlusC := CoordLie4.basis
/-- Basis vector $e_1$ of `Lie4Sl2PlusC`. -/
abbrev e₁ : Lie4Sl2PlusC := CoordLie4.e₁
/-- Basis vector $e_2$ of `Lie4Sl2PlusC`. -/
abbrev e₂ : Lie4Sl2PlusC := CoordLie4.e₂
/-- Basis vector $e_3$ of `Lie4Sl2PlusC`. -/
abbrev e₃ : Lie4Sl2PlusC := CoordLie4.e₃
/-- Basis vector $e_4$ of `Lie4Sl2PlusC`. -/
abbrev e₄ : Lie4Sl2PlusC := CoordLie4.e₄

theorem finrank_eq : Module.finrank ℂ Lie4Sl2PlusC = 4 := CoordLie4.finrank_eq
theorem lie_e₂_e₃ : ⁅e₂, e₃⁆ = e₁ := by ext <;> simp
theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = e₂ := by ext <;> simp
theorem lie_e₁_e₃ : ⁅e₁, e₃⁆ = -e₃ := by ext <;> simp
theorem lie_e₁_e₄ : ⁅e₁, e₄⁆ = 0 := by ext <;> simp
theorem lie_e₂_e₄ : ⁅e₂, e₄⁆ = 0 := by ext <;> simp
theorem lie_e₃_e₄ : ⁅e₃, e₄⁆ = 0 := by ext <;> simp

end Lie4Sl2PlusC

end Papers.arxiv_2410_07957
