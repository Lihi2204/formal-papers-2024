module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2405_05859.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The 4-Dimensional Lie Algebra Family `𝔮₄(λ, μ)` and Characteristic-Two Example

Coordinate-space model for `𝔮₄(λ, μ)` over a commutative ring `R`, its Jacobi characterization,
the finite-field quadratic root criterion in characteristic 2, and the characteristic-2 semisimple
example over `(ℤ/2ℤ)(s)` with a maximal abelian subalgebra of codimension two (`α = 2`, `β = 0`).

## Main declarations

- `LieAlgebra.Q4`, `LieAlgebra.Q4Bracket`, `LieAlgebra.Q4.jacobi_iff`, `LieAlgebra.Q4Lie`,
  `LieAlgebra.finrank_Q4Lie`, `LieAlgebra.Q4Lie.isRoot_X_sq_add_C_of_fintype`
- `LieAlgebra.Q4Lie.ratFuncS`, `LieAlgebra.Q4Lie.charTwoMat`, `LieAlgebra.Q4Lie.CharTwoExample`,
  `LieAlgebra.Q4Lie.finrank_charTwoExample`, `LieAlgebra.Q4Lie.not_isRoot_X_sq_add_ratFuncS`,
  `LieAlgebra.Q4Lie.irreducible_charpoly_charTwoMat`, `LieAlgebra.Q4Lie.charTwoMaxAbelian`,
  `LieAlgebra.Q4Lie.finrank_charTwoMaxAbelian`, `LieAlgebra.Q4Lie.isCoatom_charTwoMaxAbelian`,
  `LieAlgebra.Q4Lie.hasTrivialRadical_charTwoExample`, `LieAlgebra.Q4Lie.beta_charTwoExample`,
  `LieAlgebra.Q4Lie.alpha_charTwoExample`

## Source correspondence

- `𝔮₄(λ, μ)`: `LieAlgebra.Q4`, `LieAlgebra.Q4Bracket`, `LieAlgebra.Q4.jacobi_iff`,
  `LieAlgebra.Q4Lie`, `LieAlgebra.finrank_Q4Lie`.
- Remark after `\label{lPACODIM2b}`: `LieAlgebra.Q4Lie.isRoot_X_sq_add_C_of_fintype`,
  `LieAlgebra.Q4Lie.CharTwoExample`, `LieAlgebra.Q4Lie.irreducible_charpoly_charTwoMat`,
  `LieAlgebra.Q4Lie.charTwoMaxAbelian`, `LieAlgebra.Q4Lie.isCoatom_charTwoMaxAbelian`,
  `LieAlgebra.Q4Lie.hasTrivialRadical_charTwoExample`, `LieAlgebra.Q4Lie.alpha_charTwoExample`,
  `LieAlgebra.Q4Lie.beta_charTwoExample`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

/-- The 4-dimensional skew-symmetric algebra `𝔮₄(λ, μ)` over `R` with basis `(h, a, x, y)` and
bilinear bracket `[h, x] = λ₀₀ x + λ₀₁ y`, `[h, y] = λ₁₀ x + λ₁₁ y`,
`[a, x] = μ₀₀ x + μ₀₁ y`, `[a, y] = μ₁₀ x + μ₁₁ y`, `[x, y] = h`, `[h, a] = 0`. -/
@[ext]
structure Q4 (R : Type*) (lam mu : Matrix (Fin 2) (Fin 2) R) where
  /-- Coordinate vector in `Fin 4 → R` with respect to `(h, a, x, y)`. -/
  coords : Fin 4 → R

namespace Q4

section CommRing

variable {R : Type*} [CommRing R] {lam mu : Matrix (Fin 2) (Fin 2) R}

instance : Zero (Q4 R lam mu) := ⟨⟨0⟩⟩
instance : Add (Q4 R lam mu) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg (Q4 R lam mu) := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub (Q4 R lam mu) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ (Q4 R lam mu) := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ (Q4 R lam mu) := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul R (Q4 R lam mu) := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] lemma zero_coords : (0 : Q4 R lam mu).coords = 0 := rfl
@[simp] lemma add_coords (u v : Q4 R lam mu) : (u + v).coords = u.coords + v.coords := rfl
@[simp] lemma neg_coords (u : Q4 R lam mu) : (-u).coords = -u.coords := rfl
@[simp] lemma sub_coords (u v : Q4 R lam mu) : (u - v).coords = u.coords - v.coords := rfl
@[simp] lemma smul_coords (r : R) (u : Q4 R lam mu) : (r • u).coords = r • u.coords := rfl

/-- Additive group structure on `Q4 R lam mu`. -/
instance : AddCommGroup (Q4 R lam mu) :=
  Function.Injective.addCommGroup Q4.coords (fun _ _ ↦ Q4.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Q4 R lam mu`. -/
instance : Module R (Q4 R lam mu) :=
  Function.Injective.module R
    { toFun := Q4.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Q4.ext) (fun _ _ ↦ rfl)

/-- Coordinate skew-symmetric bracket on `𝔮₄(λ, μ)`. -/
def bracketCoords (lam mu : Matrix (Fin 2) (Fin 2) R) (u v : Fin 4 → R) : Fin 4 → R
  | 0 => u 2 * v 3 - u 3 * v 2
  | 1 => 0
  | 2 => lam 0 0 * (u 0 * v 2 - u 2 * v 0) + lam 1 0 * (u 0 * v 3 - u 3 * v 0) +
      mu 0 0 * (u 1 * v 2 - u 2 * v 1) + mu 1 0 * (u 1 * v 3 - u 3 * v 1)
  | 3 => lam 0 1 * (u 0 * v 2 - u 2 * v 0) + lam 1 1 * (u 0 * v 3 - u 3 * v 0) +
      mu 0 1 * (u 1 * v 2 - u 2 * v 1) + mu 1 1 * (u 1 * v 3 - u 3 * v 1)

@[simp] lemma bracketCoords_zero (u v : Fin 4 → R) :
    bracketCoords lam mu u v 0 = u 2 * v 3 - u 3 * v 2 := rfl
@[simp] lemma bracketCoords_one (u v : Fin 4 → R) : bracketCoords lam mu u v 1 = 0 := rfl
@[simp] lemma bracketCoords_two (u v : Fin 4 → R) : bracketCoords lam mu u v 2 =
    lam 0 0 * (u 0 * v 2 - u 2 * v 0) + lam 1 0 * (u 0 * v 3 - u 3 * v 0) +
      mu 0 0 * (u 1 * v 2 - u 2 * v 1) + mu 1 0 * (u 1 * v 3 - u 3 * v 1) := rfl
@[simp] lemma bracketCoords_three (u v : Fin 4 → R) : bracketCoords lam mu u v 3 =
    lam 0 1 * (u 0 * v 2 - u 2 * v 0) + lam 1 1 * (u 0 * v 3 - u 3 * v 0) +
      mu 0 1 * (u 1 * v 2 - u 2 * v 1) + mu 1 1 * (u 1 * v 3 - u 3 * v 1) := rfl

end CommRing

/-- Canonical `R`-linear equivalence between `Q4 R lam mu` and `Fin 4 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) :
    Q4 R lam mu ≃ₗ[R] (Fin 4 → R) where
  toFun := Q4.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := Q4.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis `(h, a, x, y)` of `Q4 R lam mu`. -/
noncomputable def basis (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) :
    Module.Basis (Fin 4) R (Q4 R lam mu) :=
  Module.Basis.ofEquivFun (toLinearEquiv R lam mu)

/-- Basis element `h` of `𝔮₄(λ, μ)`. -/
def h (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4 R lam mu := ⟨![1, 0, 0, 0]⟩
/-- Basis element `a` of `𝔮₄(λ, μ)`. -/
def a (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4 R lam mu := ⟨![0, 1, 0, 0]⟩
/-- Basis element `x` of `𝔮₄(λ, μ)`. -/
def x (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4 R lam mu := ⟨![0, 0, 1, 0]⟩
/-- Basis element `y` of `𝔮₄(λ, μ)`. -/
def y (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4 R lam mu := ⟨![0, 0, 0, 1]⟩

section BasisAPI

variable {R : Type*} [CommRing R] {lam mu : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma toLinearEquiv_apply (u : Q4 R lam mu) : toLinearEquiv R lam mu u = u.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 4 → R) :
    (toLinearEquiv R lam mu).symm f = ⟨f⟩ := rfl
@[simp] lemma h_coords_0 : (h R lam mu).coords 0 = 1 := rfl
@[simp] lemma h_coords_1 : (h R lam mu).coords 1 = 0 := rfl
@[simp] lemma h_coords_2 : (h R lam mu).coords 2 = 0 := rfl
@[simp] lemma h_coords_3 : (h R lam mu).coords 3 = 0 := rfl
@[simp] lemma a_coords_0 : (a R lam mu).coords 0 = 0 := rfl
@[simp] lemma a_coords_1 : (a R lam mu).coords 1 = 1 := rfl
@[simp] lemma a_coords_2 : (a R lam mu).coords 2 = 0 := rfl
@[simp] lemma a_coords_3 : (a R lam mu).coords 3 = 0 := rfl
@[simp] lemma x_coords_0 : (x R lam mu).coords 0 = 0 := rfl
@[simp] lemma x_coords_1 : (x R lam mu).coords 1 = 0 := rfl
@[simp] lemma x_coords_2 : (x R lam mu).coords 2 = 1 := rfl
@[simp] lemma x_coords_3 : (x R lam mu).coords 3 = 0 := rfl
@[simp] lemma y_coords_0 : (y R lam mu).coords 0 = 0 := rfl
@[simp] lemma y_coords_1 : (y R lam mu).coords 1 = 0 := rfl
@[simp] lemma y_coords_2 : (y R lam mu).coords 2 = 0 := rfl
@[simp] lemma y_coords_3 : (y R lam mu).coords 3 = 1 := rfl
lemma coords_eq_sum (u : Q4 R lam mu) :
    u = u.coords 0 • h R lam mu + u.coords 1 • a R lam mu +
      u.coords 2 • x R lam mu + u.coords 3 • y R lam mu := by
  ext i; fin_cases i <;> simp

end BasisAPI

end Q4

/-- The `R`-bilinear skew-symmetric bracket on `𝔮₄(λ, μ)`. -/
def Q4Bracket (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) :
    Q4 R lam mu →ₗ[R] Q4 R lam mu →ₗ[R] Q4 R lam mu where
  toFun u :=
    { toFun := fun v ↦ ⟨Q4.bracketCoords lam mu u.coords v.coords⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp <;> ring

section Q4BracketAPI

variable {R : Type*} [CommRing R] {lam mu : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma Q4Bracket_coords (u v : Q4 R lam mu) :
    (Q4Bracket R lam mu u v).coords = Q4.bracketCoords lam mu u.coords v.coords := rfl
@[simp] lemma Q4Bracket_self (u : Q4 R lam mu) : Q4Bracket R lam mu u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring
lemma Q4Bracket_skew (u v : Q4 R lam mu) : Q4Bracket R lam mu u v = -Q4Bracket R lam mu v u := by
  ext i; fin_cases i <;> simp <;> ring
@[simp] lemma Q4Bracket_h_a : Q4Bracket R lam mu (Q4.h R lam mu) (Q4.a R lam mu) = 0 := by
  ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_a_h : Q4Bracket R lam mu (Q4.a R lam mu) (Q4.h R lam mu) = 0 := by
  ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_h_x : Q4Bracket R lam mu (Q4.h R lam mu) (Q4.x R lam mu) =
    lam 0 0 • Q4.x R lam mu + lam 0 1 • Q4.y R lam mu := by ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_x_h : Q4Bracket R lam mu (Q4.x R lam mu) (Q4.h R lam mu) =
    -(lam 0 0 • Q4.x R lam mu + lam 0 1 • Q4.y R lam mu) := by rw [Q4Bracket_skew, Q4Bracket_h_x]
@[simp] lemma Q4Bracket_h_y : Q4Bracket R lam mu (Q4.h R lam mu) (Q4.y R lam mu) =
    lam 1 0 • Q4.x R lam mu + lam 1 1 • Q4.y R lam mu := by ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_y_h : Q4Bracket R lam mu (Q4.y R lam mu) (Q4.h R lam mu) =
    -(lam 1 0 • Q4.x R lam mu + lam 1 1 • Q4.y R lam mu) := by rw [Q4Bracket_skew, Q4Bracket_h_y]
@[simp] lemma Q4Bracket_a_x : Q4Bracket R lam mu (Q4.a R lam mu) (Q4.x R lam mu) =
    mu 0 0 • Q4.x R lam mu + mu 0 1 • Q4.y R lam mu := by ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_x_a : Q4Bracket R lam mu (Q4.x R lam mu) (Q4.a R lam mu) =
    -(mu 0 0 • Q4.x R lam mu + mu 0 1 • Q4.y R lam mu) := by rw [Q4Bracket_skew, Q4Bracket_a_x]
@[simp] lemma Q4Bracket_a_y : Q4Bracket R lam mu (Q4.a R lam mu) (Q4.y R lam mu) =
    mu 1 0 • Q4.x R lam mu + mu 1 1 • Q4.y R lam mu := by ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_y_a : Q4Bracket R lam mu (Q4.y R lam mu) (Q4.a R lam mu) =
    -(mu 1 0 • Q4.x R lam mu + mu 1 1 • Q4.y R lam mu) := by rw [Q4Bracket_skew, Q4Bracket_a_y]
@[simp] lemma Q4Bracket_x_y :
    Q4Bracket R lam mu (Q4.x R lam mu) (Q4.y R lam mu) = Q4.h R lam mu := by
  ext i; fin_cases i <;> simp
@[simp] lemma Q4Bracket_y_x :
    Q4Bracket R lam mu (Q4.y R lam mu) (Q4.x R lam mu) = -Q4.h R lam mu := by
  rw [Q4Bracket_skew, Q4Bracket_x_y]

end Q4BracketAPI

namespace Q4

/-- `𝔮₄(λ, μ)` satisfies the Jacobi identity if and only if `trace λ = 0`, `trace μ = 0`, and
`λ * μ = μ * λ`. -/
theorem jacobi_iff {R : Type*} [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) :
    (∀ u v w : Q4 R lam mu,
      Q4Bracket R lam mu u (Q4Bracket R lam mu v w) +
        Q4Bracket R lam mu v (Q4Bracket R lam mu w u) +
        Q4Bracket R lam mu w (Q4Bracket R lam mu u v) = 0) ↔
      Matrix.trace lam = 0 ∧ Matrix.trace mu = 0 ∧ lam * mu = mu * lam := by
  constructor
  · intro hjac
    have htr_lam : Matrix.trace lam = 0 := by
      have hc := congrFun (congrArg Q4.coords (hjac (h R lam mu) (x R lam mu) (y R lam mu))) 0
      simp only [add_coords, Pi.add_apply, zero_coords, Pi.zero_apply, Q4Bracket_x_y,
        Q4Bracket_y_h, Q4Bracket_h_x, Q4Bracket_coords, neg_coords, smul_coords, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, bracketCoords_zero, h_coords_2, h_coords_3, x_coords_2,
        x_coords_3, y_coords_2, y_coords_3] at hc
      simpa [Matrix.trace, Fin.sum_univ_two, add_comm] using
        (show lam 0 0 + lam 1 1 = 0 by linear_combination -hc)
    have htr_mu : Matrix.trace mu = 0 := by
      have hc := congrFun (congrArg Q4.coords (hjac (a R lam mu) (x R lam mu) (y R lam mu))) 0
      simp only [add_coords, Pi.add_apply, zero_coords, Pi.zero_apply, Q4Bracket_x_y,
        Q4Bracket_y_a, Q4Bracket_a_x, Q4Bracket_coords, neg_coords, smul_coords, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, bracketCoords_zero, a_coords_2, a_coords_3, x_coords_2,
        x_coords_3, y_coords_2, y_coords_3] at hc
      simpa [Matrix.trace, Fin.sum_univ_two, add_comm] using
        (show mu 0 0 + mu 1 1 = 0 by linear_combination -hc)
    refine ⟨htr_lam, htr_mu, ?_⟩
    have hhx2 := congrFun (congrArg Q4.coords (hjac (h R lam mu) (a R lam mu) (x R lam mu))) 2
    have hhx3 := congrFun (congrArg Q4.coords (hjac (h R lam mu) (a R lam mu) (x R lam mu))) 3
    have hhy2 := congrFun (congrArg Q4.coords (hjac (h R lam mu) (a R lam mu) (y R lam mu))) 2
    have hhy3 := congrFun (congrArg Q4.coords (hjac (h R lam mu) (a R lam mu) (y R lam mu))) 3
    simp only [add_coords, Pi.add_apply, zero_coords, Pi.zero_apply, Q4Bracket_a_x, Q4Bracket_x_h,
      Q4Bracket_h_a, Q4Bracket_a_y, Q4Bracket_y_h, map_add, map_smul, map_neg, map_zero, add_zero,
      neg_coords, smul_coords, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Q4Bracket_h_x,
      Q4Bracket_h_y, x_coords_2, x_coords_3, y_coords_2, y_coords_3] at hhx2 hhx3 hhy2 hhy3
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hhx2
    · linear_combination -hhx3
    · linear_combination -hhy2
    · linear_combination -hhy3
  · rintro ⟨htr_lam, htr_mu, hcomm⟩ u v w
    have hl11 : lam 1 1 = -lam 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace, Fin.sum_univ_two] using htr_lam)
    have hm11 : mu 1 1 = -mu 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace, Fin.sum_univ_two] using htr_mu)
    have hc00 := congrFun (congrFun hcomm 0) 0; have hc01 := congrFun (congrFun hcomm 0) 1
    have hc10 := congrFun (congrFun hcomm 1) 0; have hc11 := congrFun (congrFun hcomm 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hl11, hm11] at hc00 hc01 hc10 hc11
    let cx := u.coords 0 * (v.coords 1 * w.coords 2 - v.coords 2 * w.coords 1) +
      v.coords 0 * (w.coords 1 * u.coords 2 - w.coords 2 * u.coords 1) +
      w.coords 0 * (u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1)
    let cy := u.coords 0 * (v.coords 1 * w.coords 3 - v.coords 3 * w.coords 1) +
      v.coords 0 * (w.coords 1 * u.coords 3 - w.coords 3 * u.coords 1) +
      w.coords 0 * (u.coords 1 * v.coords 3 - u.coords 3 * v.coords 1)
    ext i; fin_cases i
    · simp [hl11, hm11]; ring
    · simp
    · simp [hl11, hm11]; linear_combination -cx * hc00 - cy * hc10
    · simp [hl11, hm11]; linear_combination -cx * hc01 - cy * hc11

end Q4

/-- The 4-dimensional Lie algebra `𝔮₄(λ, μ)` for `λ, μ ∈ 𝔰𝔩₂(R)` with `λ * μ = μ * λ`. -/
@[ext]
structure Q4Lie (R : Type*) (lam mu : Matrix (Fin 2) (Fin 2) R) where
  /-- Underlying element of `Q4 R lam mu`. -/
  toQ4 : Q4 R lam mu

namespace Q4Lie

section CommRing

variable {R : Type*} [CommRing R] {lam mu : Matrix (Fin 2) (Fin 2) R}

instance : Zero (Q4Lie R lam mu) := ⟨⟨0⟩⟩
instance : Add (Q4Lie R lam mu) := ⟨fun u v ↦ ⟨u.toQ4 + v.toQ4⟩⟩
instance : Neg (Q4Lie R lam mu) := ⟨fun u ↦ ⟨-u.toQ4⟩⟩
instance : Sub (Q4Lie R lam mu) := ⟨fun u v ↦ ⟨u.toQ4 - v.toQ4⟩⟩
instance : SMul ℕ (Q4Lie R lam mu) := ⟨fun n u ↦ ⟨n • u.toQ4⟩⟩
instance : SMul ℤ (Q4Lie R lam mu) := ⟨fun n u ↦ ⟨n • u.toQ4⟩⟩
instance : SMul R (Q4Lie R lam mu) := ⟨fun r u ↦ ⟨r • u.toQ4⟩⟩
instance : Bracket (Q4Lie R lam mu) (Q4Lie R lam mu) :=
  ⟨fun u v ↦ ⟨Q4Bracket R lam mu u.toQ4 v.toQ4⟩⟩
@[simp] lemma zero_toQ4 : (0 : Q4Lie R lam mu).toQ4 = 0 := rfl
@[simp] lemma add_toQ4 (u v : Q4Lie R lam mu) : (u + v).toQ4 = u.toQ4 + v.toQ4 := rfl
@[simp] lemma neg_toQ4 (u : Q4Lie R lam mu) : (-u).toQ4 = -u.toQ4 := rfl
@[simp] lemma sub_toQ4 (u v : Q4Lie R lam mu) : (u - v).toQ4 = u.toQ4 - v.toQ4 := rfl
@[simp] lemma smul_toQ4 (r : R) (u : Q4Lie R lam mu) : (r • u).toQ4 = r • u.toQ4 := rfl
@[simp] lemma bracket_toQ4 (u v : Q4Lie R lam mu) :
    ⁅u, v⁆.toQ4 = Q4Bracket R lam mu u.toQ4 v.toQ4 := rfl

/-- Additive group structure on `Q4Lie R lam mu`. -/
instance : AddCommGroup (Q4Lie R lam mu) :=
  Function.Injective.addCommGroup Q4Lie.toQ4 (fun _ _ ↦ Q4Lie.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Q4Lie R lam mu`. -/
instance : Module R (Q4Lie R lam mu) :=
  Function.Injective.module R
    { toFun := Q4Lie.toQ4, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Q4Lie.ext) (fun _ _ ↦ rfl)

/-- `LieRing` instance on `Q4Lie R lam mu` when `tr λ = 0`, `tr μ = 0`, and `λ * μ = μ * λ`. -/
@[instance_reducible]
def instLieRing (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) : LieRing (Q4Lie R lam mu) where
  add_lie a b c := Q4Lie.ext <| by
    change Q4Bracket R lam mu (a.toQ4 + b.toQ4) c.toQ4 =
      Q4Bracket R lam mu a.toQ4 c.toQ4 + Q4Bracket R lam mu b.toQ4 c.toQ4
    rw [map_add, LinearMap.add_apply]
  lie_add a b c := Q4Lie.ext (map_add (Q4Bracket R lam mu a.toQ4) b.toQ4 c.toQ4)
  lie_self a := Q4Lie.ext (Q4Bracket_self a.toQ4)
  leibniz_lie a b c := by
    have hj := (Q4.jacobi_iff lam mu).mpr ⟨htr₁, htr₂, hcomm⟩ a.toQ4 b.toQ4 c.toQ4
    rw [Q4Bracket_skew c.toQ4 (Q4Bracket R lam mu a.toQ4 b.toQ4),
      Q4Bracket_skew c.toQ4 a.toQ4, map_neg] at hj
    apply Q4Lie.ext
    change Q4Bracket R lam mu a.toQ4 (Q4Bracket R lam mu b.toQ4 c.toQ4) =
      Q4Bracket R lam mu (Q4Bracket R lam mu a.toQ4 b.toQ4) c.toQ4 +
        Q4Bracket R lam mu b.toQ4 (Q4Bracket R lam mu a.toQ4 c.toQ4)
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)

/-- `LieAlgebra` instance on `Q4Lie R lam mu` when `tr λ = 0`, `tr μ = 0`, and
`λ * μ = μ * λ`. -/
@[instance_reducible]
def instLieAlgebra (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) :
    let _ := instLieRing htr₁ htr₂ hcomm
    LieAlgebra R (Q4Lie R lam mu) :=
  let _ := instLieRing htr₁ htr₂ hcomm
  { lie_smul := fun r a b ↦ Q4Lie.ext (map_smul (Q4Bracket R lam mu a.toQ4) r b.toQ4) }

end CommRing

/-- Canonical `R`-linear equivalence between `Q4Lie R lam mu` and `Fin 4 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) :
    Q4Lie R lam mu ≃ₗ[R] (Fin 4 → R) where
  toFun u := u.toQ4.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun f := ⟨⟨f⟩⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Basis element `h` of `Q4Lie R lam mu`. -/
def h (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4Lie R lam mu :=
  ⟨Q4.h R lam mu⟩
/-- Basis element `a` of `Q4Lie R lam mu`. -/
def a (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4Lie R lam mu :=
  ⟨Q4.a R lam mu⟩
/-- Basis element `x` of `Q4Lie R lam mu`. -/
def x (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4Lie R lam mu :=
  ⟨Q4.x R lam mu⟩
/-- Basis element `y` of `Q4Lie R lam mu`. -/
def y (R : Type*) [CommRing R] (lam mu : Matrix (Fin 2) (Fin 2) R) : Q4Lie R lam mu :=
  ⟨Q4.y R lam mu⟩

section BasisAPI

variable {R : Type*} [CommRing R] {lam mu : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma toLinearEquiv_apply (u : Q4Lie R lam mu) :
    toLinearEquiv R lam mu u = u.toQ4.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 4 → R) :
    (toLinearEquiv R lam mu).symm f = ⟨⟨f⟩⟩ := rfl
@[simp] lemma h_toQ4 : (h R lam mu).toQ4 = Q4.h R lam mu := rfl
@[simp] lemma a_toQ4 : (a R lam mu).toQ4 = Q4.a R lam mu := rfl
@[simp] lemma x_toQ4 : (x R lam mu).toQ4 = Q4.x R lam mu := rfl
@[simp] lemma y_toQ4 : (y R lam mu).toQ4 = Q4.y R lam mu := rfl
lemma coords_eq_sum (u : Q4Lie R lam mu) :
    u = u.toQ4.coords 0 • h R lam mu + u.toQ4.coords 1 • a R lam mu +
      u.toQ4.coords 2 • x R lam mu + u.toQ4.coords 3 • y R lam mu :=
  Q4Lie.ext (Q4.coords_eq_sum u.toQ4)
@[simp] lemma lie_h_a : ⁅h R lam mu, a R lam mu⁆ = 0 := Q4Lie.ext Q4Bracket_h_a
@[simp] lemma lie_a_h : ⁅a R lam mu, h R lam mu⁆ = 0 := Q4Lie.ext Q4Bracket_a_h
@[simp] lemma lie_h_x : ⁅h R lam mu, x R lam mu⁆ = lam 0 0 • x R lam mu + lam 0 1 • y R lam mu :=
  Q4Lie.ext Q4Bracket_h_x
@[simp] lemma lie_x_h :
    ⁅x R lam mu, h R lam mu⁆ = -(lam 0 0 • x R lam mu + lam 0 1 • y R lam mu) :=
  Q4Lie.ext Q4Bracket_x_h
@[simp] lemma lie_h_y : ⁅h R lam mu, y R lam mu⁆ = lam 1 0 • x R lam mu + lam 1 1 • y R lam mu :=
  Q4Lie.ext Q4Bracket_h_y
@[simp] lemma lie_y_h :
    ⁅y R lam mu, h R lam mu⁆ = -(lam 1 0 • x R lam mu + lam 1 1 • y R lam mu) :=
  Q4Lie.ext Q4Bracket_y_h
@[simp] lemma lie_a_x : ⁅a R lam mu, x R lam mu⁆ = mu 0 0 • x R lam mu + mu 0 1 • y R lam mu :=
  Q4Lie.ext Q4Bracket_a_x
@[simp] lemma lie_x_a :
    ⁅x R lam mu, a R lam mu⁆ = -(mu 0 0 • x R lam mu + mu 0 1 • y R lam mu) :=
  Q4Lie.ext Q4Bracket_x_a
@[simp] lemma lie_a_y : ⁅a R lam mu, y R lam mu⁆ = mu 1 0 • x R lam mu + mu 1 1 • y R lam mu :=
  Q4Lie.ext Q4Bracket_a_y
@[simp] lemma lie_y_a :
    ⁅y R lam mu, a R lam mu⁆ = -(mu 1 0 • x R lam mu + mu 1 1 • y R lam mu) :=
  Q4Lie.ext Q4Bracket_y_a
@[simp] lemma lie_x_y : ⁅x R lam mu, y R lam mu⁆ = h R lam mu := Q4Lie.ext Q4Bracket_x_y
@[simp] lemma lie_y_x : ⁅y R lam mu, x R lam mu⁆ = -h R lam mu := Q4Lie.ext Q4Bracket_y_x
private lemma bracket_coord_zero (u v : Q4Lie R lam mu) :
    ⁅u, v⁆.toQ4.coords 0 = u.toQ4.coords 2 * v.toQ4.coords 3 - u.toQ4.coords 3 * v.toQ4.coords 2 :=
  rfl

end BasisAPI

section Field

variable {F : Type*} [Field F] {lam mu : Matrix (Fin 2) (Fin 2) F}

/-- `Q4Lie F lam mu` is finite-dimensional over `F`. -/
instance instFiniteDimensional : FiniteDimensional F (Q4Lie F lam mu) :=
  (toLinearEquiv F lam mu).symm.finiteDimensional

end Field

section FiniteField

/-- Over any finite field `F` of characteristic `2`, the quadratic `t² + ρ` always has the root
`ρ ^ (Fintype.card F / 2)` in `F`. -/
theorem isRoot_X_sq_add_C_of_fintype (F : Type*) [Field F] [Fintype F] [CharP F 2] (ρ : F) :
    (Polynomial.X ^ 2 + Polynomial.C ρ).IsRoot (ρ ^ (Fintype.card F / 2)) := by
  obtain ⟨n, _, hcard⟩ := FiniteField.card F 2
  have hpow : 2 * (Fintype.card F / 2) = Fintype.card F := by
    rw [hcard]; exact Nat.mul_div_cancel' (dvd_pow_self 2 n.pos.ne')
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sq, ← pow_add, ← two_mul, hpow, FiniteField.pow_card]
  exact CharTwo.add_self_eq_zero ρ

end FiniteField

section CharTwoExample

/-- The parameter `s` in the rational function field `(ℤ/2ℤ)(s)`. -/
noncomputable abbrev ratFuncS : RatFunc (ZMod 2) := RatFunc.X

/-- The matrix `m = [[0, s], [1, 0]]` over `(ℤ/2ℤ)(s)` giving `[a, x] = s • y` and `[a, y] = x`.
-/
noncomputable def charTwoMat : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2)) :=
  Matrix.of ![![0, ratFuncS], ![1, 0]]
@[simp] lemma charTwoMat_00 : charTwoMat 0 0 = 0 := rfl
@[simp] lemma charTwoMat_01 : charTwoMat 0 1 = ratFuncS := rfl
@[simp] lemma charTwoMat_10 : charTwoMat 1 0 = 1 := rfl
@[simp] lemma charTwoMat_11 : charTwoMat 1 1 = 0 := rfl

/-- The characteristic-2 4-dimensional Lie algebra `L = 𝔮₄(1, m)` over `(ℤ/2ℤ)(s)`. -/
abbrev CharTwoExample : Type := Q4Lie (RatFunc (ZMod 2)) 1 charTwoMat

private lemma trace_one_charTwo :
    Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply_eq]
  exact CharTwo.add_self_eq_zero _
private lemma trace_charTwoMat : Matrix.trace charTwoMat = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]
private lemma one_mul_charTwoMat :
    (1 : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))) * charTwoMat =
      charTwoMat * (1 : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))) := by
  rw [one_mul, mul_one]

/-- `LieRing` instance on `CharTwoExample`. -/
noncomputable instance : LieRing CharTwoExample :=
  instLieRing
    (by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply_eq]
      exact CharTwo.add_self_eq_zero _)
    (by simp [Matrix.trace, Fin.sum_univ_two]) (by rw [one_mul, mul_one])

/-- `LieAlgebra` instance on `CharTwoExample`. -/
noncomputable instance : LieAlgebra (RatFunc (ZMod 2)) CharTwoExample :=
  instLieAlgebra
    (by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply_eq]
      exact CharTwo.add_self_eq_zero _)
    (by simp [Matrix.trace, Fin.sum_univ_two]) (by rw [one_mul, mul_one])

/-- `CharTwoExample` is finite-dimensional over `(ℤ/2ℤ)(s)`. -/
noncomputable instance : FiniteDimensional (RatFunc (ZMod 2)) CharTwoExample :=
  (toLinearEquiv (RatFunc (ZMod 2)) 1 charTwoMat).symm.finiteDimensional

/-- The dimension of `CharTwoExample` over `(ℤ/2ℤ)(s)` is `4`. -/
theorem finrank_charTwoExample : Module.finrank (RatFunc (ZMod 2)) CharTwoExample = 4 :=
  (toLinearEquiv (RatFunc (ZMod 2)) 1 charTwoMat).finrank_eq.trans (Module.finrank_fin_fun _)

/-- The polynomial `t² + s` has no root in `(ℤ/2ℤ)(s)`. -/
theorem not_isRoot_X_sq_add_ratFuncS (t : RatFunc (ZMod 2)) :
    ¬ (Polynomial.X ^ 2 + Polynomial.C ratFuncS).IsRoot t := by
  intro hr
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hr
  have hsq : t ^ 2 = ratFuncS := by
    simpa [add_assoc, CharTwo.add_self_eq_zero] using congrArg (· + ratFuncS) hr
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq
    have hd := congrArg RatFunc.intDegree hsq; simp [ratFuncS] at hd
  have hdeg := congrArg RatFunc.intDegree hsq
  rw [sq, RatFunc.intDegree_mul ht0 ht0, ratFuncS, RatFunc.intDegree_X] at hdeg; omega

/-- The characteristic polynomial `t² + s` of `charTwoMat` is irreducible over `(ℤ/2ℤ)(s)`. -/
theorem irreducible_charpoly_charTwoMat : Irreducible charTwoMat.charpoly := by
  have hcp : charTwoMat.charpoly = Polynomial.X ^ 2 + Polynomial.C ratFuncS := by
    rw [Matrix.charpoly_fin_two, trace_charTwoMat, map_zero, zero_mul, sub_zero,
      Matrix.det_fin_two]
    simp [CharTwo.neg_eq]
  rw [hcp]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ not_isRoot_X_sq_add_ratFuncS
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C ratFuncS).natDegree = 2 := by compute_degree!
  simp [hdeg]

private lemma ratFuncS_mul_sq_add_sq_ne_zero (p q : RatFunc (ZMod 2))
    (hpq : p ≠ 0 ∨ q ≠ 0) : ratFuncS * p * p + q * q ≠ 0 := by
  intro h0
  have hp0 : p ≠ 0 := hpq.elim id fun hq hp0 ↦ by
    rw [hp0, mul_zero, zero_add, mul_self_eq_zero] at h0; exact hq h0
  apply not_isRoot_X_sq_add_ratFuncS (q / p)
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, show (q / p) ^ 2 + ratFuncS = (ratFuncS * p * p + q * q) / (p * p) by
      field_simp [hp0]; ring, h0, zero_div]

/-- The 2-dimensional abelian subalgebra `A = span(h, a)` of `CharTwoExample`. -/
noncomputable def charTwoMaxAbelian : LieSubalgebra (RatFunc (ZMod 2)) CharTwoExample where
  carrier := {u | u.toQ4.coords 2 = 0 ∧ u.toQ4.coords 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' r {u} hu := ⟨by simp [hu.1], by simp [hu.2]⟩
  lie_mem' {u v} hu hv := ⟨by
    change (Q4Bracket (RatFunc (ZMod 2)) 1 charTwoMat u.toQ4 v.toQ4).coords 2 = 0
    simp [hu.1, hu.2, hv.1, hv.2],
    by
    change (Q4Bracket (RatFunc (ZMod 2)) 1 charTwoMat u.toQ4 v.toQ4).coords 3 = 0
    simp [hu.1, hu.2, hv.1, hv.2]⟩

/-- `charTwoMaxAbelian` is Lie-abelian. -/
instance : _root_.IsLieAbelian charTwoMaxAbelian := ⟨fun u v ↦ Subtype.ext <| Q4Lie.ext <| by
  ext i; fin_cases i <;> simp [u.2.1, u.2.2, v.2.1, v.2.2]⟩

/-- The dimension of `charTwoMaxAbelian` over `(ℤ/2ℤ)(s)` is `2` (codimension two). -/
@[simp]
theorem finrank_charTwoMaxAbelian : Module.finrank (RatFunc (ZMod 2)) charTwoMaxAbelian = 2 := by
  let e : charTwoMaxAbelian ≃ₗ[RatFunc (ZMod 2)] (Fin 2 → RatFunc (ZMod 2)) :=
    { toFun := fun u ↦ ![u.1.toQ4.coords 0, u.1.toQ4.coords 1]
      invFun := fun f ↦ ⟨⟨⟨![f 0, f 1, 0, 0]⟩⟩, rfl, rfl⟩
      left_inv := fun u ↦ Subtype.ext <| Q4Lie.ext <| by ext i; fin_cases i <;> simp [u.2.1, u.2.2]
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- `charTwoMaxAbelian` is a maximal Lie subalgebra of `CharTwoExample`: any strictly larger
Lie subalgebra equals `⊤`. -/
theorem isCoatom_charTwoMaxAbelian :
    charTwoMaxAbelian ≠ ⊤ ∧
      ∀ S : LieSubalgebra (RatFunc (ZMod 2)) CharTwoExample,
        charTwoMaxAbelian ≤ S → S = charTwoMaxAbelian ∨ S = ⊤ := by
  refine ⟨fun htop ↦ one_ne_zero (htop ▸ trivial :
    Q4Lie.x (RatFunc (ZMod 2)) 1 charTwoMat ∈ charTwoMaxAbelian).1, fun S hle ↦ ?_⟩
  by_cases hsub : S ≤ charTwoMaxAbelian
  · exact Or.inl (le_antisymm hsub hle)
  · refine Or.inr ?_
    obtain ⟨w, hwS, hwA⟩ : ∃ w ∈ S, w ∉ charTwoMaxAbelian := by by_contra! h; exact hsub h
    let hh := Q4Lie.h (RatFunc (ZMod 2)) 1 charTwoMat
    let aa := Q4Lie.a (RatFunc (ZMod 2)) 1 charTwoMat
    let xx := Q4Lie.x (RatFunc (ZMod 2)) 1 charTwoMat
    let yy := Q4Lie.y (RatFunc (ZMod 2)) 1 charTwoMat
    have hhS : hh ∈ S := hle (⟨rfl, rfl⟩ : hh ∈ charTwoMaxAbelian)
    have haS : aa ∈ S := hle (⟨rfl, rfl⟩ : aa ∈ charTwoMaxAbelian)
    let p := w.toQ4.coords 2; let q := w.toQ4.coords 3
    have hpq : p ≠ 0 ∨ q ≠ 0 := by by_contra! h0; exact hwA ⟨h0.1, h0.2⟩
    let w₁ : CharTwoExample := p • xx + q • yy
    have hw₁_eq : w₁ = w - w.toQ4.coords 0 • hh - w.toQ4.coords 1 • aa := by
      ext i; fin_cases i <;> simp [w₁, hh, aa, xx, yy, p, q]
    have hw₁S : w₁ ∈ S :=
      hw₁_eq ▸ S.sub_mem (S.sub_mem hwS (S.smul_mem _ hhS)) (S.smul_mem _ haS)
    let w₂ : CharTwoExample := ⁅aa, w₁⁆
    have hw₂S : w₂ ∈ S := S.lie_mem haS hw₁S
    have hw₂_eq : w₂ = q • xx + (ratFuncS * p) • yy := by
      dsimp only [w₂, w₁]; simp [aa, xx, yy, smul_smul, mul_comm, add_comm]
    let det_pq := ratFuncS * p * p + q * q
    have hdet_ne : det_pq ≠ 0 := ratFuncS_mul_sq_add_sq_ne_zero p q hpq
    have hx_lin : (ratFuncS * p) • w₁ - q • w₂ = det_pq • xx := by
      have hsub : ratFuncS * p * p - q * q = det_pq := CharTwo.sub_eq_add _ _
      rw [hw₂_eq, ← hsub]; dsimp only [w₁]; ext i; fin_cases i <;> simp [xx, yy]
      · ring
    have hy_lin : (-q) • w₁ + p • w₂ = det_pq • yy := by
      have hneg : -(q * q) + p * (ratFuncS * p) = det_pq := by rw [CharTwo.neg_eq]; ring
      rw [hw₂_eq, ← hneg]; dsimp only [w₁]; ext i; fin_cases i <;> simp [xx, yy]
      · ring
    have hxS : xx ∈ S := by
      have hm := S.smul_mem det_pq⁻¹
        (S.sub_mem (S.smul_mem (ratFuncS * p) hw₁S) (S.smul_mem q hw₂S))
      rwa [hx_lin, inv_smul_smul₀ hdet_ne] at hm
    have hyS : yy ∈ S := by
      have hm := S.smul_mem det_pq⁻¹ (S.add_mem (S.smul_mem (-q) hw₁S) (S.smul_mem p hw₂S))
      rwa [hy_lin, inv_smul_smul₀ hdet_ne] at hm
    rw [eq_top_iff]; intro u _; rw [coords_eq_sum u]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hhS) (S.smul_mem _ haS))
      (S.smul_mem _ hxS)) (S.smul_mem _ hyS)

private lemma no_nonzero_abelian_ideal_charTwoExample
    (I : LieIdeal (RatFunc (ZMod 2)) CharTwoExample) (hAb : _root_.IsLieAbelian I) : I = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
  let hh := Q4Lie.h (RatFunc (ZMod 2)) 1 charTwoMat
  let aa := Q4Lie.a (RatFunc (ZMod 2)) 1 charTwoMat
  let xx := Q4Lie.x (RatFunc (ZMod 2)) 1 charTwoMat
  let yy := Q4Lie.y (RatFunc (ZMod 2)) 1 charTwoMat
  let c₀ := z.toQ4.coords 0; let c₁ := z.toQ4.coords 1
  let c₂ := z.toQ4.coords 2; let c₃ := z.toQ4.coords 3
  by_cases h23 : c₂ ≠ 0 ∨ c₃ ≠ 0
  · exfalso
    let w₁ : CharTwoExample := ⁅hh, z⁆; have hw₁I : w₁ ∈ I := I.lie_mem hz
    have hw₁_eq : w₁ = c₂ • xx + c₃ • yy := by ext i; fin_cases i <;> simp [w₁, hh, xx, yy, c₂, c₃]
    let w₂ : CharTwoExample := ⁅aa, w₁⁆; have hw₂I : w₂ ∈ I := I.lie_mem hw₁I
    have hw₂_eq : w₂ = c₃ • xx + (ratFuncS * c₂) • yy := by
      dsimp only [w₂]; rw [hw₁_eq]; simp [aa, xx, yy, smul_smul, mul_comm, add_comm]
    have hbr : ⁅w₁, w₂⁆ = 0 := by
      simpa using congrArg Subtype.val (hAb.trivial ⟨w₁, hw₁I⟩ ⟨w₂, hw₂I⟩)
    have h0 := congrArg (fun u : CharTwoExample ↦ u.toQ4.coords 0) hbr
    rw [hw₁_eq, hw₂_eq, bracket_coord_zero] at h0
    exact ratFuncS_mul_sq_add_sq_ne_zero c₂ c₃ h23
      (by simpa [xx, yy, CharTwo.sub_eq_add, add_comm, mul_comm, mul_assoc] using h0)
  · push Not at h23; rcases h23 with ⟨hc2, hc3⟩
    by_contra hz0
    have h01 : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
      by_contra! hzero; apply hz0
      ext i; fin_cases i <;> simp [c₀, c₁, c₂, c₃] at * <;> simp [hzero.1, hzero.2, hc2, hc3]
    have hz_eq : z = c₀ • hh + c₁ • aa := by
      have hc2' : z.toQ4.coords 2 = 0 := hc2; have hc3' : z.toQ4.coords 3 = 0 := hc3
      ext i; fin_cases i <;> simp [hh, aa, c₀, c₁, hc2', hc3']
    let u : CharTwoExample := ⁅z, xx⁆; let v : CharTwoExample := ⁅z, yy⁆
    have huI : u ∈ I := I.neg_mem (I.lie_mem hz) |> fun h ↦ by rwa [← lie_skew, neg_neg] at h
    have hvI : v ∈ I := I.neg_mem (I.lie_mem hz) |> fun h ↦ by rwa [← lie_skew, neg_neg] at h
    have hu_eq : u = c₀ • xx + (c₁ * ratFuncS) • yy := by
      dsimp only [u]; rw [hz_eq]; simp [hh, aa, xx, yy, smul_smul]
    have hv_eq : v = c₁ • xx + c₀ • yy := by
      dsimp only [v]; rw [hz_eq]; simp [hh, aa, xx, yy, add_comm]
    have hbr : ⁅u, v⁆ = 0 := by simpa using congrArg Subtype.val (hAb.trivial ⟨u, huI⟩ ⟨v, hvI⟩)
    have h0 := congrArg (fun w : CharTwoExample ↦ w.toQ4.coords 0) hbr
    rw [hu_eq, hv_eq, bracket_coord_zero] at h0
    exact ratFuncS_mul_sq_add_sq_ne_zero c₁ c₀ (Or.symm h01)
      (by simpa [xx, yy, CharTwo.sub_eq_add, add_comm, mul_comm, mul_assoc] using h0)

/-- `CharTwoExample` has trivial solvable radical (`HasTrivialRadical`). -/
instance hasTrivialRadical_charTwoExample :
    LieAlgebra.HasTrivialRadical (RatFunc (ZMod 2)) CharTwoExample :=
  (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals (RatFunc (ZMod 2)) CharTwoExample).mpr
    no_nonzero_abelian_ideal_charTwoExample

/-- `CharTwoExample` has no nonzero abelian Lie ideals (`β(CharTwoExample) = 0`). -/
theorem beta_charTwoExample : LieAlgebra.beta (RatFunc (ZMod 2)) CharTwoExample = 0 := by
  obtain ⟨I, hI, hfin⟩ :=
    exists_lieIdeal_finrank_eq_beta (RatFunc (ZMod 2)) (L := CharTwoExample)
  rw [← hfin, no_nonzero_abelian_ideal_charTwoExample I hI]
  exact finrank_bot (RatFunc (ZMod 2)) CharTwoExample

/-- Every abelian Lie subalgebra of `CharTwoExample` has dimension at most `2`, hence
`α(CharTwoExample) = 2`. -/
theorem alpha_charTwoExample : LieAlgebra.alpha (RatFunc (ZMod 2)) CharTwoExample = 2 := by
  apply le_antisymm
  · obtain ⟨A, hA, hfin⟩ :=
      exists_lieSubalgebra_finrank_eq_alpha (RatFunc (ZMod 2)) (L := CharTwoExample)
    rw [← hfin]; by_contra! hgt
    have hge3 : 3 ≤ Module.finrank (RatFunc (ZMod 2)) A := hgt
    let proj : A →ₗ[RatFunc (ZMod 2)] (Fin 2 → RatFunc (ZMod 2)) :=
      { toFun := fun u ↦ ![u.1.toQ4.coords 2, u.1.toQ4.coords 3]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    have hrange_le : Module.finrank (RatFunc (ZMod 2)) (LinearMap.range proj) ≤ 1 := by
      by_contra! hrgt
      have hreq : Module.finrank (RatFunc (ZMod 2)) (LinearMap.range proj) = 2 := le_antisymm
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range proj)) hrgt
      have hsurj : Function.Surjective proj := LinearMap.range_eq_top.mp <|
        Submodule.eq_top_of_finrank_eq (by rw [hreq, Module.finrank_fin_fun])
      obtain ⟨u, hu⟩ := hsurj ![1, 0]; obtain ⟨v, hv⟩ := hsurj ![0, 1]
      have hu2 : u.1.toQ4.coords 2 = 1 := congrFun hu 0
      have hu3 : u.1.toQ4.coords 3 = 0 := congrFun hu 1
      have hv2 : v.1.toQ4.coords 2 = 0 := congrFun hv 0
      have hv3 : v.1.toQ4.coords 3 = 1 := congrFun hv 1
      have hbr : ⁅u.1, v.1⁆ = 0 := by simpa using congrArg Subtype.val (hA.trivial u v)
      have h0 := congrArg (fun w : CharTwoExample ↦ w.toQ4.coords 0) hbr
      rw [bracket_coord_zero] at h0; simp [hu2, hu3, hv2, hv3] at h0
    have hrk : Module.finrank (RatFunc (ZMod 2)) (LinearMap.range proj) +
        Module.finrank (RatFunc (ZMod 2)) (LinearMap.ker proj) =
        Module.finrank (RatFunc (ZMod 2)) A := by
      rw [← proj.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]
    have hker_ge : 2 ≤ Module.finrank (RatFunc (ZMod 2)) (LinearMap.ker proj) := by omega
    have hK_eq_max : (LinearMap.ker proj).map A.toSubmodule.subtype =
        charTwoMaxAbelian.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le
        (by rintro z ⟨a, ha, rfl⟩; exact ⟨congrFun ha 0, congrFun ha 1⟩)
        (by rw [Submodule.finrank_map_subtype_eq]
            change Module.finrank (RatFunc (ZMod 2)) charTwoMaxAbelian ≤ _
            rw [finrank_charTwoMaxAbelian]; exact hker_ge)
    have hmax_le_A : charTwoMaxAbelian ≤ A := by
      change charTwoMaxAbelian.toSubmodule ≤ A.toSubmodule
      rw [← hK_eq_max]; rintro z ⟨a, _, rfl⟩; exact a.2
    have hA_ne : A ≠ charTwoMaxAbelian := fun heq ↦ by
      have : Module.finrank (RatFunc (ZMod 2)) A = 2 := heq ▸ finrank_charTwoMaxAbelian; omega
    have hA_top : A = ⊤ := (isCoatom_charTwoMaxAbelian.2 A hmax_le_A).resolve_left hA_ne
    let xx := Q4Lie.x (RatFunc (ZMod 2)) 1 charTwoMat
    let yy := Q4Lie.y (RatFunc (ZMod 2)) 1 charTwoMat
    have hbr : ⁅xx, yy⁆ = 0 := by
      simpa using congrArg Subtype.val
        (hA.trivial ⟨xx, hA_top ▸ trivial⟩ ⟨yy, hA_top ▸ trivial⟩)
    rw [lie_x_y] at hbr
    have h0 := congrArg (fun w : CharTwoExample ↦ w.toQ4.coords 0) hbr; simp at h0
  · exact finrank_charTwoMaxAbelian.symm.trans_le
      (finrank_le_alpha (RatFunc (ZMod 2)) charTwoMaxAbelian inferInstance)

end CharTwoExample

end Q4Lie

/-- The dimension of `Q4Lie F lam mu` over `F` is `4`. -/
@[simp]
theorem finrank_Q4Lie (F : Type*) [Field F] (lam mu : Matrix (Fin 2) (Fin 2) F) :
    Module.finrank F (Q4Lie F lam mu) = 4 :=
  (Q4Lie.toLinearEquiv F lam mu).finrank_eq.trans (Module.finrank_fin_fun F)

end LieAlgebra

end Papers.arxiv_2405_05859
