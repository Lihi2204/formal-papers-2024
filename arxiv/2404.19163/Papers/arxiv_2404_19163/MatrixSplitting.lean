module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adela Habib, Joshua Finkelstein, Anders M.
   N. Niklasson, "Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix
   in Electronic Structure Calculations with AI-Hardware and GPUs", arXiv:2404.19163 (v1),
   https://arxiv.org/abs/2404.19163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Precision Hadamard Matrix Splitting and Three-Term Products

This module formalizes Section 3.1 ("Matrix splitting") and Section 3.2 ("Adapting the inverse
overlap algorithm for Tensor cores: the $(h)(h)+(h)(l)+(l)(h)$ scheme") of Habib, Finkelstein,
and Niklasson (`arXiv:2404.19163v1`). All results are proved under standard Lean axioms.

## Main declarations

- `uHalf`, `uSingle`, `uHalfSq`: IEEE 754 half-precision (`2⁻¹¹`) and single-precision (`2⁻²⁴`)
  unit round-off constants together with `uHalfSq_eq` and `uHalfSq_eq_four_mul_uSingle`.
- `onesMatrix`, `splitHigh`, `splitLow`: two-stage Hadamard splitting
  `A^{(h)} = A ⊙ (𝟏 + Δ_h)` and `A^{(l)} = (A - A^{(h)}) ⊙ (𝟏 + Δ_l)`.
- `splitHigh_add_splitLow`: the exact algebraic identity
  `A^{(h)} + A^{(l)} = A - A ⊙ Δ_h ⊙ Δ_l`.
- `IsHalfSplitError`, `split_componentwise_error_bound`: componentwise error bound
  `|A i j - (A^{(h)} + A^{(l)}) i j| ≤ u_half^2 * |A i j|`.
- `mulThreeTerm`, `add_mul_add_eq_mulThreeTerm_add`, `mul_sub_mulThreeTerm`: the three-term
  mixed-precision product `S_h * Z_h + S_h * Z_l + S_l * Z_h` and its exact product residuals.
- `transpose_mul_eq_of_isSymm`, `sqThreeTerm`, `sq_add_eq_sqThreeTerm_add`: symmetry reduction
  `X_l * X_h = (X_h * X_l)ᵀ` and the symmetric three-term matrix square.

## Source correspondence

- Section 3.1 (`\label{sec:splitting}`, Eqs. `dualRep`, `eq:splitStyle`): unit round-off
  constants, Hadamard matrix splitting, algebraic cancellation identity, and componentwise error
  bound `uHalfSq * |A i j| = 4 * uSingle * |A i j|`.
- Section 3.2 (Eqs. `eq:SZn`, `eq:Xn`, `eq:Xsq`): bilinear three-term multiplication for
  `S * Z_n` and `Z_nᵀ * A`, and symmetry reduction for `X_n^2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_19163

open scoped Matrix

/-! ### Unit round-off constants -/

/-- IEEE 754 binary16 (half-precision, 10 mantissa bits) unit round-off `u_half = 2⁻¹¹`. -/
def uHalf : ℝ := (2 : ℝ)⁻¹ ^ 11

/-- IEEE 754 binary32 (single-precision, 23 mantissa bits) unit round-off `u_single = 2⁻²⁴`. -/
def uSingle : ℝ := (2 : ℝ)⁻¹ ^ 24

/-- Squared half-precision unit round-off `u_half^2`. -/
def uHalfSq : ℝ := uHalf ^ 2

/-- Definitional unfolding of `uHalf`. -/
theorem uHalf_def : uHalf = (2 : ℝ)⁻¹ ^ 11 := by rfl

/-- Definitional unfolding of `uSingle`. -/
theorem uSingle_def : uSingle = (2 : ℝ)⁻¹ ^ 24 := by rfl

/-- Definitional unfolding of `uHalfSq`. -/
theorem uHalfSq_def : uHalfSq = uHalf ^ 2 := by rfl

/-- Positivity of the half-precision unit round-off `uHalf`. -/
theorem uHalf_pos : 0 < uHalf := by
  rw [uHalf_def]
  norm_num

/-- Positivity of the single-precision unit round-off `uSingle`. -/
theorem uSingle_pos : 0 < uSingle := by
  rw [uSingle_def]
  norm_num

/-- Positivity of the squared half-precision unit round-off `uHalfSq`. -/
theorem uHalfSq_pos : 0 < uHalfSq := by
  rw [uHalfSq_def]
  exact sq_pos_of_pos uHalf_pos

/-- Exact power-of-two value `uHalfSq = 2⁻²²`. -/
theorem uHalfSq_eq : uHalfSq = (2 : ℝ)⁻¹ ^ 22 := by
  rw [uHalfSq_def, uHalf_def]
  norm_num

/-- Comparison `uHalfSq = 4 * uSingle` between `2⁻²²` and `2⁻²⁴`. -/
theorem uHalfSq_eq_four_mul_uSingle : uHalfSq = 4 * uSingle := by
  rw [uHalfSq_eq, uSingle_def]
  norm_num

/-! ### Hadamard matrix splitting -/

/-- All-ones matrix `𝟏` of size `m × n` over `ℝ`. -/
def onesMatrix (m n : Type*) : Matrix m n ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_def (m n : Type*) : onesMatrix m n = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `onesMatrix`. -/
@[simp]
theorem onesMatrix_apply {m n : Type*} (i : m) (j : n) : onesMatrix m n i j = 1 := by rfl

/-- Equivalence between `onesMatrix m n` and Mathlib's constant-one matrix `Matrix.of 1`. -/
theorem onesMatrix_eq_of_one (m n : Type*) : onesMatrix m n = Matrix.of 1 := by rfl

/-- High-mantissa component `A^{(h)} = A ⊙ (𝟏 + Δ_h)` of the two-stage matrix splitting. -/
def splitHigh {m n : Type*} (A Δh : Matrix m n ℝ) : Matrix m n ℝ :=
  A ⊙ (onesMatrix m n + Δh)

/-- Definitional unfolding of `splitHigh`. -/
theorem splitHigh_def {m n : Type*} (A Δh : Matrix m n ℝ) :
    splitHigh A Δh = A ⊙ (onesMatrix m n + Δh) := by rfl

/-- Entrywise evaluation of `splitHigh`. -/
@[simp]
theorem splitHigh_apply {m n : Type*} (A Δh : Matrix m n ℝ) (i : m) (j : n) :
    splitHigh A Δh i j = A i j * (1 + Δh i j) := by
  rw [splitHigh_def, Matrix.hadamard_apply, Matrix.add_apply, onesMatrix_apply]

/-- Low-mantissa component `A^{(l)} = (A - A^{(h)}) ⊙ (𝟏 + Δ_l)` of the matrix splitting. -/
def splitLow {m n : Type*} (A Δh Δl : Matrix m n ℝ) : Matrix m n ℝ :=
  (A - splitHigh A Δh) ⊙ (onesMatrix m n + Δl)

/-- Definitional unfolding of `splitLow`. -/
theorem splitLow_def {m n : Type*} (A Δh Δl : Matrix m n ℝ) :
    splitLow A Δh Δl = (A - splitHigh A Δh) ⊙ (onesMatrix m n + Δl) := by rfl

/-- Entrywise evaluation of `splitLow`. -/
@[simp]
theorem splitLow_apply {m n : Type*} (A Δh Δl : Matrix m n ℝ) (i : m) (j : n) :
    splitLow A Δh Δl i j = (A i j - A i j * (1 + Δh i j)) * (1 + Δl i j) := by
  rw [splitLow_def, Matrix.hadamard_apply, Matrix.sub_apply, splitHigh_apply, Matrix.add_apply,
    onesMatrix_apply]

/-- The first-stage residual satisfies `A - A^{(h)} = -(A ⊙ Δ_h)`. -/
theorem sub_splitHigh_eq {m n : Type*} (A Δh : Matrix m n ℝ) :
    A - splitHigh A Δh = -(A ⊙ Δh) := by
  ext i j
  simp only [Matrix.sub_apply, splitHigh_apply, Matrix.neg_apply, Matrix.hadamard_apply]
  ring

/-- Expansion of the low-mantissa component `A^{(l)} = -(A ⊙ Δ_h) - A ⊙ Δ_h ⊙ Δ_l`. -/
theorem splitLow_eq {m n : Type*} (A Δh Δl : Matrix m n ℝ) :
    splitLow A Δh Δl = -(A ⊙ Δh) - A ⊙ Δh ⊙ Δl := by
  ext i j
  simp only [splitLow_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.hadamard_apply]
  ring

/-- Exact algebraic splitting identity `A^{(h)} + A^{(l)} = A - A ⊙ Δ_h ⊙ Δ_l`. -/
theorem splitHigh_add_splitLow {m n : Type*} (A Δh Δl : Matrix m n ℝ) :
    splitHigh A Δh + splitLow A Δh Δl = A - A ⊙ Δh ⊙ Δl := by
  ext i j
  simp only [Matrix.add_apply, splitHigh_apply, splitLow_apply, Matrix.sub_apply,
    Matrix.hadamard_apply]
  ring

/-- Exact residual `A - (A^{(h)} + A^{(l)}) = A ⊙ Δ_h ⊙ Δ_l` of the two-stage splitting. -/
theorem sub_splitHigh_add_splitLow {m n : Type*} (A Δh Δl : Matrix m n ℝ) :
    A - (splitHigh A Δh + splitLow A Δh Δl) = A ⊙ Δh ⊙ Δl := by
  rw [splitHigh_add_splitLow, sub_sub_cancel]

/-- Componentwise relative-error bound `|Δ i j| ≤ u` on a rounding perturbation matrix `Δ`. -/
def IsHalfSplitError {m n : Type*} (u : ℝ) (Δ : Matrix m n ℝ) : Prop :=
  ∀ i j, |Δ i j| ≤ u

/-- Definitional unfolding of `IsHalfSplitError`. -/
theorem isHalfSplitError_def {m n : Type*} (u : ℝ) (Δ : Matrix m n ℝ) :
    IsHalfSplitError u Δ ↔ ∀ i j, |Δ i j| ≤ u := Iff.rfl

/-- Simplification lemma for `IsHalfSplitError`. -/
@[simp]
theorem isHalfSplitError_iff {m n : Type*} (u : ℝ) (Δ : Matrix m n ℝ) :
    IsHalfSplitError u Δ ↔ ∀ i j, |Δ i j| ≤ u := Iff.rfl

/-- General componentwise splitting error bound `|A i j - (A^{(h)} + A^{(l)}) i j| ≤ u^2 * |A i j|`
for any nonnegative unit round-off `u`. -/
theorem split_componentwise_error_bound_of_nonneg {m n : Type*} {u : ℝ} (hu : 0 ≤ u)
    (A Δh Δl : Matrix m n ℝ) (hh : IsHalfSplitError u Δh) (hl : IsHalfSplitError u Δl)
    (i : m) (j : n) :
    |A i j - (splitHigh A Δh + splitLow A Δh Δl) i j| ≤ u ^ 2 * |A i j| := by
  have hres : A i j - (splitHigh A Δh + splitLow A Δh Δl) i j = A i j * Δh i j * Δl i j := by
    have hmat := congrFun (congrFun (sub_splitHigh_add_splitLow A Δh Δl) i) j
    simpa only [Matrix.sub_apply, Matrix.hadamard_apply] using hmat
  rw [hres, abs_mul, abs_mul]
  have h1 : |A i j| * |Δh i j| ≤ |A i j| * u :=
    mul_le_mul_of_nonneg_left (hh i j) (abs_nonneg _)
  have h2 : |A i j| * |Δh i j| * |Δl i j| ≤ |A i j| * u * u := by
    calc
      |A i j| * |Δh i j| * |Δl i j| ≤ |A i j| * u * |Δl i j| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ |A i j| * u * u :=
        mul_le_mul_of_nonneg_left (hl i j) (mul_nonneg (abs_nonneg _) hu)
  linarith [show |A i j| * u * u = u ^ 2 * |A i j| by ring]

/-- Componentwise splitting error bound `|A i j - (A^{(h)} + A^{(l)}) i j| ≤ u_half^2 * |A i j|`
for IEEE 754 binary16 unit round-off `uHalf`. -/
theorem split_componentwise_error_bound {m n : Type*} (A Δh Δl : Matrix m n ℝ)
    (hh : IsHalfSplitError uHalf Δh) (hl : IsHalfSplitError uHalf Δl) (i : m) (j : n) :
    |A i j - (splitHigh A Δh + splitLow A Δh Δl) i j| ≤ uHalfSq * |A i j| := by
  rw [uHalfSq_def]
  exact split_componentwise_error_bound_of_nonneg (le_of_lt uHalf_pos) A Δh Δl hh hl i j

/-- Componentwise splitting error bound expressed in terms of `uSingle = 2⁻²⁴`, giving
`|A i j - (A^{(h)} + A^{(l)}) i j| ≤ 4 * uSingle * |A i j|`. -/
theorem split_componentwise_error_bound_uSingle {m n : Type*} (A Δh Δl : Matrix m n ℝ)
    (hh : IsHalfSplitError uHalf Δh) (hl : IsHalfSplitError uHalf Δl) (i : m) (j : n) :
    |A i j - (splitHigh A Δh + splitLow A Δh Δl) i j| ≤ 4 * uSingle * |A i j| := by
  rw [← uHalfSq_eq_four_mul_uSingle]
  exact split_componentwise_error_bound A Δh Δl hh hl i j

/-! ### Three-term mixed-precision multiplication and symmetric square -/

/-- Three-term mixed-precision matrix product `S_h * Z_h + S_h * Z_l + S_l * Z_h`, omitting the
second-order low-low product `S_l * Z_l`. -/
def mulThreeTerm {m k n : Type*} [Fintype k] (S_h S_l : Matrix m k ℝ) (Z_h Z_l : Matrix k n ℝ) :
    Matrix m n ℝ :=
  S_h * Z_h + S_h * Z_l + S_l * Z_h

/-- Definitional unfolding of `mulThreeTerm`. -/
theorem mulThreeTerm_def {m k n : Type*} [Fintype k] (S_h S_l : Matrix m k ℝ)
    (Z_h Z_l : Matrix k n ℝ) :
    mulThreeTerm S_h S_l Z_h Z_l = S_h * Z_h + S_h * Z_l + S_l * Z_h := by rfl

/-- Entrywise evaluation of `mulThreeTerm`. -/
@[simp]
theorem mulThreeTerm_apply {m k n : Type*} [Fintype k] (S_h S_l : Matrix m k ℝ)
    (Z_h Z_l : Matrix k n ℝ) (i : m) (j : n) :
    mulThreeTerm S_h S_l Z_h Z_l i j =
      (S_h * Z_h) i j + (S_h * Z_l) i j + (S_l * Z_h) i j := by
  rw [mulThreeTerm_def, Matrix.add_apply, Matrix.add_apply]

/-- Exact bilinear expansion of `(S_h + S_l) * (Z_h + Z_l)` into `mulThreeTerm S_h S_l Z_h Z_l`
plus the omitted low-low term `S_l * Z_l`. -/
theorem add_mul_add_eq_mulThreeTerm_add {m k n : Type*} [Fintype k] (S_h S_l : Matrix m k ℝ)
    (Z_h Z_l : Matrix k n ℝ) :
    (S_h + S_l) * (Z_h + Z_l) = mulThreeTerm S_h S_l Z_h Z_l + S_l * Z_l := by
  rw [mulThreeTerm_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, add_assoc, add_assoc,
    add_assoc]

/-- Exact product residual between `S * Z` and `mulThreeTerm S_h S_l Z_h Z_l` when
`S = S_h + S_l + E_S` and `Z = Z_h + Z_l + E_Z`. -/
theorem mul_sub_mulThreeTerm {m k n : Type*} [Fintype k] (S S_h S_l E_S : Matrix m k ℝ)
    (Z Z_h Z_l E_Z : Matrix k n ℝ) (hS : S = S_h + S_l + E_S) (hZ : Z = Z_h + Z_l + E_Z) :
    S * Z - mulThreeTerm S_h S_l Z_h Z_l = S_l * Z_l + (S_h + S_l) * E_Z + E_S * Z := by
  calc
    S * Z - mulThreeTerm S_h S_l Z_h Z_l
      = ((S_h + S_l) + E_S) * Z - mulThreeTerm S_h S_l Z_h Z_l := by rw [hS]
    _ = (S_h + S_l) * Z + E_S * Z - mulThreeTerm S_h S_l Z_h Z_l := by rw [Matrix.add_mul]
    _ = (S_h + S_l) * ((Z_h + Z_l) + E_Z) + E_S * Z - mulThreeTerm S_h S_l Z_h Z_l := by
        rw [hZ]
    _ = ((S_h + S_l) * (Z_h + Z_l) + (S_h + S_l) * E_Z) + E_S * Z -
          mulThreeTerm S_h S_l Z_h Z_l := by rw [Matrix.mul_add]
    _ = ((mulThreeTerm S_h S_l Z_h Z_l + S_l * Z_l) + (S_h + S_l) * E_Z) + E_S * Z -
          mulThreeTerm S_h S_l Z_h Z_l := by rw [add_mul_add_eq_mulThreeTerm_add]
    _ = S_l * Z_l + (S_h + S_l) * E_Z + E_S * Z := by
        simp only [add_assoc, add_sub_cancel_left]

/-- Exact bilinear expansion for the transposed left factor `(Z_h + Z_l)ᵀ * (A_h + A_l)` in the
congruence product `Z_nᵀ * A`. -/
theorem transpose_add_mul_add_eq_mulThreeTerm_add {m k n : Type*} [Fintype k]
    (Z_h Z_l : Matrix k m ℝ) (A_h A_l : Matrix k n ℝ) :
    (Z_h + Z_l)ᵀ * (A_h + A_l) = mulThreeTerm Z_hᵀ Z_lᵀ A_h A_l + Z_lᵀ * A_l := by
  rw [Matrix.transpose_add, add_mul_add_eq_mulThreeTerm_add]

/-- Exact product residual for `Zᵀ * A` approximated by `mulThreeTerm Z_hᵀ Z_lᵀ A_h A_l` when
`Z = Z_h + Z_l + E_Z` and `A = A_h + A_l + E_A`. -/
theorem transpose_mul_sub_mulThreeTerm {m k n : Type*} [Fintype k]
    (Z Z_h Z_l E_Z : Matrix k m ℝ) (A A_h A_l E_A : Matrix k n ℝ)
    (hZ : Z = Z_h + Z_l + E_Z) (hA : A = A_h + A_l + E_A) :
    Zᵀ * A - mulThreeTerm Z_hᵀ Z_lᵀ A_h A_l = Z_lᵀ * A_l + (Z_hᵀ + Z_lᵀ) * E_A + E_Zᵀ * A := by
  have hZt : Zᵀ = Z_hᵀ + Z_lᵀ + E_Zᵀ := by
    rw [hZ, Matrix.transpose_add, Matrix.transpose_add]
  exact mul_sub_mulThreeTerm Zᵀ Z_hᵀ Z_lᵀ E_Zᵀ A A_h A_l E_A hZt hA

/-- Symmetry reduction `X_l * X_h = (X_h * X_l)ᵀ` for symmetric factors `X_h, X_l`. -/
theorem transpose_mul_eq_of_isSymm {n : Type*} [Fintype n] {X_h X_l : Matrix n n ℝ}
    (hh : X_h.IsSymm) (hl : X_l.IsSymm) :
    X_l * X_h = (X_h * X_l)ᵀ := by
  rw [Matrix.transpose_mul, hh.eq, hl.eq]

/-- Three-term symmetric matrix square approximation `X_h * X_h + X_h * X_l + (X_h * X_l)ᵀ`,
requiring only two half-precision matrix multiplications (`X_h * X_h` and `X_h * X_l`). -/
def sqThreeTerm {n : Type*} [Fintype n] (X_h X_l : Matrix n n ℝ) : Matrix n n ℝ :=
  X_h * X_h + X_h * X_l + (X_h * X_l)ᵀ

/-- Definitional unfolding of `sqThreeTerm`. -/
theorem sqThreeTerm_def {n : Type*} [Fintype n] (X_h X_l : Matrix n n ℝ) :
    sqThreeTerm X_h X_l = X_h * X_h + X_h * X_l + (X_h * X_l)ᵀ := by rfl

/-- Entrywise evaluation of `sqThreeTerm`. -/
@[simp]
theorem sqThreeTerm_apply {n : Type*} [Fintype n] (X_h X_l : Matrix n n ℝ) (i j : n) :
    sqThreeTerm X_h X_l i j = (X_h * X_h) i j + (X_h * X_l) i j + (X_h * X_l) j i := by
  rw [sqThreeTerm_def, Matrix.add_apply, Matrix.add_apply, Matrix.transpose_apply]

/-- When `X_h` and `X_l` are symmetric, `sqThreeTerm X_h X_l` coincides with the general
three-term product `mulThreeTerm X_h X_l X_h X_l`. -/
theorem sqThreeTerm_eq_mulThreeTerm {n : Type*} [Fintype n] {X_h X_l : Matrix n n ℝ}
    (hh : X_h.IsSymm) (hl : X_l.IsSymm) :
    sqThreeTerm X_h X_l = mulThreeTerm X_h X_l X_h X_l := by
  rw [sqThreeTerm_def, mulThreeTerm_def, transpose_mul_eq_of_isSymm hh hl]

/-- Whenever `X_h` is symmetric, the three-term square approximation `sqThreeTerm X_h X_l` is
automatically symmetric. -/
theorem sqThreeTerm_isSymm {n : Type*} [Fintype n] {X_h X_l : Matrix n n ℝ}
    (hh : X_h.IsSymm) :
    (sqThreeTerm X_h X_l).IsSymm := by
  rw [Matrix.IsSymm, sqThreeTerm_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, hh.eq, Matrix.transpose_transpose, add_assoc,
    add_comm (X_h * X_l)ᵀ (X_h * X_l), ← add_assoc]

/-- Exact symmetric square expansion `(X_h + X_l) * (X_h + X_l) = sqThreeTerm X_h X_l + X_l * X_l`
for symmetric components `X_h` and `X_l`. -/
theorem sq_add_eq_sqThreeTerm_add {n : Type*} [Fintype n] {X_h X_l : Matrix n n ℝ}
    (hh : X_h.IsSymm) (hl : X_l.IsSymm) :
    (X_h + X_l) * (X_h + X_l) = sqThreeTerm X_h X_l + X_l * X_l := by
  rw [add_mul_add_eq_mulThreeTerm_add, sqThreeTerm_eq_mulThreeTerm hh hl]

/-- Exact square residual between `X * X` and `sqThreeTerm X_h X_l` when `X = X_h + X_l + E_X`
and `X_h, X_l` are symmetric. -/
theorem sq_sub_sqThreeTerm {n : Type*} [Fintype n] {X X_h X_l E_X : Matrix n n ℝ}
    (hh : X_h.IsSymm) (hl : X_l.IsSymm) (hX : X = X_h + X_l + E_X) :
    X * X - sqThreeTerm X_h X_l = X_l * X_l + (X_h + X_l) * E_X + E_X * X := by
  rw [sqThreeTerm_eq_mulThreeTerm hh hl]
  exact mul_sub_mulThreeTerm X X_h X_l E_X X X_h X_l E_X hX hX

end Papers.arxiv_2404_19163
