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
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Polynomial Iteration and Error Expansion for Inverse Overlap Factorization

Formalization of the recursive polynomial matrix iteration, symmetry and commutativity
invariants, and exact degree-5 error recurrence for second-order ($m = 2$) inverse overlap
matrix factorization from Habib, Finkelstein, and Niklasson (`arXiv:2404.19163v1`,
Sections 3 and 4.1, and Appendix A), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_19163.iterPoly`, `Papers.arxiv_2404_19163.iterPoly_def`,
  `Papers.arxiv_2404_19163.coeffA₀`, `Papers.arxiv_2404_19163.coeffA₀_def`,
  `Papers.arxiv_2404_19163.coeffA₁`, `Papers.arxiv_2404_19163.coeffA₁_def`,
  `Papers.arxiv_2404_19163.coeffA₂`, `Papers.arxiv_2404_19163.coeffA₂_def`,
  `Papers.arxiv_2404_19163.iterPoly2`, `Papers.arxiv_2404_19163.iterPoly2_def`,
  `Papers.arxiv_2404_19163.iterPoly2_eq_delta_form`:
  general quadratic update polynomial $P(X) = a_0 I + a_1 X + a_2 X^2$, canonical $m = 2$
  coefficients $(a_0, a_1, a_2) = (15/8, -5/4, 3/8)$, and equivalent $\delta = X - I$ form.
- `Papers.arxiv_2404_19163.iterZWith`, `Papers.arxiv_2404_19163.iterXWith`,
  `Papers.arxiv_2404_19163.iterXWith_def`, `Papers.arxiv_2404_19163.iterZ`,
  `Papers.arxiv_2404_19163.iterZ_def`, `Papers.arxiv_2404_19163.iterX`,
  `Papers.arxiv_2404_19163.iterX_def`: recursive inverse factorization sequence
  $Z_{n+1} = Z_n P(X_n)$ and residual Gram matrix $X_n = Z_n^{\mathsf{T}} S Z_n$.
- `Papers.arxiv_2404_19163.isSymm_iterXWith`,
  `Papers.arxiv_2404_19163.isSymm_iterPoly_of_isSymm`,
  `Papers.arxiv_2404_19163.commute_self_iterPoly`,
  `Papers.arxiv_2404_19163.iterXWith_succ_eq`: preservation of matrix symmetry and commutation
  $X_n P(X_n) = P(X_n) X_n$, yielding $X_{n+1} = X_n P(X_n)^2$ when $S$ is symmetric.
- `Papers.arxiv_2404_19163.errCoeff₀` through `Papers.arxiv_2404_19163.errCoeff₅` (with
  defining equations `errCoeff₀_def`, `errCoeff₁_def`, `errCoeff₂_def`, `errCoeff₃_def`,
  `errCoeff₄_def`, `errCoeff₅_def`),
  `Papers.arxiv_2404_19163.mul_iterPoly_sq_eq_delta_poly`,
  `Papers.arxiv_2404_19163.errCoeff₀_canonical` through
  `Papers.arxiv_2404_19163.errCoeff₅_canonical`,
  `Papers.arxiv_2404_19163.iterX_succ_sub_one`: Appendix A degree-5 expansion of
  $(I + \delta) P(I + \delta)^2$ in powers of $\delta = X - I$, vanishing of the linear and
  quadratic error terms at $(15/8, -5/4, 3/8)$, and exact cubic recurrence
  $X_{n+1} - I = \frac{5}{8}\delta_n^3 - \frac{15}{64}\delta_n^4 + \frac{9}{64}\delta_n^5$.

## Source correspondence

- Section 3 (`\label{sec:algorithm}`, Eqs. `eq:zero`–`eq:np1`, Algorithm 1, and the $\delta_n$
  polynomial expansion): `iterPoly`, `coeffA₀`, `coeffA₁`, `coeffA₂`, `iterPoly2`,
  `iterPoly2_eq_delta_form`, `iterZWith`, `iterXWith`, `iterZ`, `iterX`.
- Section 4.1 (`\label{sec:stopping}`, Eqs. `eq:X0`–`eq:Xp1`): `iterX_succ_sub_one`.
- Appendix A (`\label{sec:stopping}` coefficient derivation): `isSymm_iterXWith`,
  `isSymm_iterPoly_of_isSymm`, `commute_self_iterPoly`, `iterXWith_succ_eq`,
  `errCoeff₀`–`errCoeff₅`, `mul_iterPoly_sq_eq_delta_poly`,
  `errCoeff₀_canonical`–`errCoeff₅_canonical`.

## Formalization Notes

- In Section 3 (`main.tex`, Eq. (6), line 197), the $\delta_n$-expanded update formula is
  printed with left-hand side $X_{n+1}$ instead of $Z_{n+1}$; comparing with Eq. (3)
  (`Z_{n+1} = Z_n \sum_{k=0}^m a_k X_n^k`), the right-hand side
  $Z_n \sum_{k=0}^m c_k \delta_n^k$ defines $Z_{n+1}$ (formalized for $m = 2$ in
  `iterPoly2_eq_delta_form`).
- In Appendix A (`main.tex`, line 636), the derivation substitutes $I - \delta_n$ for
  $X_n = I + \delta_n$ before expanding $(I + \delta_n)(a_0 I + a_1(I + \delta_n) +
  a_2(I + \delta_n)^2)^2$; the subsequent collected polynomial in lines 641–646 corresponds to
  $X_n = I + \delta_n$ (formalized in `mul_iterPoly_sq_eq_delta_poly`).
- In Appendix A (`main.tex`, line 643), the $\delta^2$ coefficient is printed with $6 a_1^2$
  instead of $3 a_1^2$; the exact algebraic expansion gives
  $2 a_0 a_1 + 6 a_0 a_2 + 3 a_1^2 + 12 a_1 a_2 + 10 a_2^2$ (`errCoeff₂`), which vanishes at
  $(a_0, a_1, a_2) = (15/8, -5/4, 3/8)$ (`errCoeff₂_canonical`).
- In Appendix A (`main.tex`, line 652), the first fraction in the intermediate evaluation of
  $c$ is printed as $90/4$ instead of $90/64$; the simplified sum $40/64 = 5/8$ on lines
  653–654 is unaffected (`errCoeff₃_canonical`).
-/

public section

namespace Papers.arxiv_2404_19163

open scoped Matrix

section UpdatePolynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quadratic matrix update polynomial $P_{a_0, a_1, a_2}(X) = a_0 I + a_1 X + a_2 X^2$
appearing in the $m = 2$ iterative inverse overlap refinement step. -/
def iterPoly (a₀ a₁ a₂ : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  a₀ • (1 : Matrix n n ℝ) + a₁ • X + a₂ • (X * X)

/-- Defining formula for `iterPoly`. -/
theorem iterPoly_def (a₀ a₁ a₂ : ℝ) (X : Matrix n n ℝ) :
    iterPoly a₀ a₁ a₂ X = a₀ • (1 : Matrix n n ℝ) + a₁ • X + a₂ • (X * X) := by
  unfold iterPoly
  rfl

/-- Evaluating `iterPoly` at the identity matrix scales $I$ by $a_0 + a_1 + a_2$. -/
theorem iterPoly_one (a₀ a₁ a₂ : ℝ) :
    iterPoly a₀ a₁ a₂ (1 : Matrix n n ℝ) = (a₀ + a₁ + a₂) • (1 : Matrix n n ℝ) := by
  rw [iterPoly_def, Matrix.mul_one]
  module

/-- Canonical zeroth-order coefficient $a_0 = 15/8$ for the $m = 2$ update polynomial. -/
noncomputable def coeffA₀ : ℝ := 15 / 8

/-- Canonical first-order coefficient $a_1 = -5/4$ for the $m = 2$ update polynomial. -/
noncomputable def coeffA₁ : ℝ := -5 / 4

/-- Canonical second-order coefficient $a_2 = 3/8$ for the $m = 2$ update polynomial. -/
noncomputable def coeffA₂ : ℝ := 3 / 8

/-- Defining value of `coeffA₀`. -/
theorem coeffA₀_def : coeffA₀ = 15 / 8 := by
  unfold coeffA₀
  rfl

/-- Defining value of `coeffA₁`. -/
theorem coeffA₁_def : coeffA₁ = -5 / 4 := by
  unfold coeffA₁
  rfl

/-- Defining value of `coeffA₂`. -/
theorem coeffA₂_def : coeffA₂ = 3 / 8 := by
  unfold coeffA₂
  rfl

/-- Canonical second-order ($m = 2$) update polynomial
$P_2(X) = \frac{15}{8} I - \frac{5}{4} X + \frac{3}{8} X^2$. -/
noncomputable def iterPoly2 (X : Matrix n n ℝ) : Matrix n n ℝ :=
  iterPoly coeffA₀ coeffA₁ coeffA₂ X

/-- Defining formula for `iterPoly2`. -/
theorem iterPoly2_def (X : Matrix n n ℝ) :
    iterPoly2 X = iterPoly coeffA₀ coeffA₁ coeffA₂ X := by
  unfold iterPoly2
  rfl

/-- The identity matrix is a fixed point of the canonical update polynomial `iterPoly2`. -/
theorem iterPoly2_one : iterPoly2 (1 : Matrix n n ℝ) = (1 : Matrix n n ℝ) := by
  rw [iterPoly2_def, iterPoly_one, coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- Equivalent $\delta$-expansion of the canonical $m = 2$ update polynomial: setting
$\delta = X - I$, we have $P_2(X) = I - \frac{1}{2}\delta + \frac{3}{8}\delta^2$. -/
theorem iterPoly2_eq_delta_form (X : Matrix n n ℝ) :
    let δ := X - 1
    iterPoly2 X = 1 - (1 / 2 : ℝ) • δ + (3 / 8 : ℝ) • (δ * δ) := by
  intro δ
  have hX : X = 1 + δ := by
    dsimp [δ]
    abel
  rw [iterPoly2_def, iterPoly_def, coeffA₀_def, coeffA₁_def, coeffA₂_def, hX]
  have hsq : (1 + δ) * (1 + δ) = 1 + (2 : ℝ) • δ + δ * δ := by
    noncomm_ring
    module
  rw [hsq]
  module

end UpdatePolynomial

section IterationSequence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Recursive factor iterate $Z_k$ generated by the parameterized quadratic update
$Z_{k+1} = Z_k P_{a_0, a_1, a_2}(Z_k^{\mathsf{T}} S Z_k)$ starting from $Z_0$. -/
def iterZWith (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Z₀
  | k + 1 =>
      iterZWith a₀ a₁ a₂ S Z₀ k *
        iterPoly a₀ a₁ a₂ ((iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ * S * iterZWith a₀ a₁ a₂ S Z₀ k)

/-- Residual Gram matrix $X_k = Z_k^{\mathsf{T}} S Z_k$ at step $k$ for parameterized update
coefficients $(a_0, a_1, a_2)$. -/
def iterXWith (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  (iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ * S * iterZWith a₀ a₁ a₂ S Z₀ k

/-- Defining formula for `iterXWith`. -/
theorem iterXWith_def (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterXWith a₀ a₁ a₂ S Z₀ k =
      (iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ * S * iterZWith a₀ a₁ a₂ S Z₀ k := by
  unfold iterXWith
  rfl

/-- Initial factor iterate $Z_0$ of `iterZWith`. -/
@[simp]
theorem iterZWith_zero (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) :
    iterZWith a₀ a₁ a₂ S Z₀ 0 = Z₀ := by
  unfold iterZWith
  rfl

/-- Recursive step $Z_{k+1} = Z_k P_{a_0, a_1, a_2}(X_k)$ of `iterZWith`. -/
@[simp]
theorem iterZWith_succ (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterZWith a₀ a₁ a₂ S Z₀ (k + 1) =
      iterZWith a₀ a₁ a₂ S Z₀ k * iterPoly a₀ a₁ a₂ (iterXWith a₀ a₁ a₂ S Z₀ k) := by
  rw [iterZWith.eq_2, iterXWith_def]

/-- Initial residual Gram iterate $X_0 = Z_0^{\mathsf{T}} S Z_0$ of `iterXWith`. -/
@[simp]
theorem iterXWith_zero (a₀ a₁ a₂ : ℝ) (S Z₀ : Matrix n n ℝ) :
    iterXWith a₀ a₁ a₂ S Z₀ 0 = Z₀ᵀ * S * Z₀ := by
  rw [iterXWith_def, iterZWith_zero]

/-- Canonical $m = 2$ inverse overlap factor iterate $Z_k$. -/
noncomputable def iterZ (S Z₀ : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  iterZWith coeffA₀ coeffA₁ coeffA₂ S Z₀ k

/-- Canonical $m = 2$ residual Gram iterate $X_k = Z_k^{\mathsf{T}} S Z_k$. -/
noncomputable def iterX (S Z₀ : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  iterXWith coeffA₀ coeffA₁ coeffA₂ S Z₀ k

/-- Defining formula for `iterZ`. -/
theorem iterZ_def (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterZ S Z₀ k = iterZWith coeffA₀ coeffA₁ coeffA₂ S Z₀ k := by
  unfold iterZ
  rfl

/-- Defining formula for `iterX`. -/
theorem iterX_def (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterX S Z₀ k = iterXWith coeffA₀ coeffA₁ coeffA₂ S Z₀ k := by
  unfold iterX
  rfl

/-- Initial factor iterate $Z_0$ for the canonical $m = 2$ iteration. -/
@[simp]
theorem iterZ_zero (S Z₀ : Matrix n n ℝ) : iterZ S Z₀ 0 = Z₀ := by
  rw [iterZ_def, iterZWith_zero]

/-- Recursive step $Z_{k+1} = Z_k P_2(X_k)$ for the canonical $m = 2$ iteration. -/
@[simp]
theorem iterZ_succ (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterZ S Z₀ (k + 1) = iterZ S Z₀ k * iterPoly2 (iterX S Z₀ k) := by
  rw [iterZ_def, iterZWith_succ, iterZ_def, iterPoly2_def, iterX_def]

/-- Initial residual Gram matrix $X_0 = Z_0^{\mathsf{T}} S Z_0$ for the canonical $m = 2$
iteration. -/
@[simp]
theorem iterX_zero (S Z₀ : Matrix n n ℝ) : iterX S Z₀ 0 = Z₀ᵀ * S * Z₀ := by
  rw [iterX_def, iterXWith_zero]

/-- Residual Gram matrix identity $X_{k+1} = Z_{k+1}^{\mathsf{T}} S Z_{k+1}$ at step $k + 1$. -/
@[simp]
theorem iterX_succ (S Z₀ : Matrix n n ℝ) (k : ℕ) :
    iterX S Z₀ (k + 1) = (iterZ S Z₀ (k + 1))ᵀ * S * iterZ S Z₀ (k + 1) := by
  rw [iterX_def, iterXWith_def, iterZ_def]

end IterationSequence

section SymmetryAndCommutativity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If $S$ is symmetric, then every residual Gram matrix $X_k = Z_k^{\mathsf{T}} S Z_k$ is
symmetric. -/
theorem isSymm_iterXWith {a₀ a₁ a₂ : ℝ} {S Z₀ : Matrix n n ℝ}
    (hS : S.IsSymm) (k : ℕ) :
    (iterXWith a₀ a₁ a₂ S Z₀ k).IsSymm := by
  rw [iterXWith_def]
  change ((iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ * S * iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ =
    (iterZWith a₀ a₁ a₂ S Z₀ k)ᵀ * S * iterZWith a₀ a₁ a₂ S Z₀ k
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

/-- If $S$ is symmetric, every canonical residual Gram matrix `iterX S Z₀ k` is symmetric. -/
theorem isSymm_iterX {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) (k : ℕ) :
    (iterX S Z₀ k).IsSymm := by
  rw [iterX_def]
  exact isSymm_iterXWith hS k

/-- Any matrix polynomial $P_{a_0, a_1, a_2}(X)$ preserves symmetry of $X$. -/
theorem isSymm_iterPoly_of_isSymm (a₀ a₁ a₂ : ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (iterPoly a₀ a₁ a₂ X).IsSymm := by
  rw [iterPoly_def]
  have hX2 : (X * X).IsSymm := by
    rw [← sq]
    exact hX.pow 2
  exact ((Matrix.isSymm_one.smul a₀).add (hX.smul a₁)).add (hX2.smul a₂)

/-- The canonical update polynomial `iterPoly2` preserves matrix symmetry. -/
theorem isSymm_iterPoly2_of_isSymm {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (iterPoly2 X).IsSymm := by
  rw [iterPoly2_def]
  exact isSymm_iterPoly_of_isSymm coeffA₀ coeffA₁ coeffA₂ hX

/-- Every matrix $X$ commutes with its polynomial image $P_{a_0, a_1, a_2}(X)$. -/
theorem commute_self_iterPoly (a₀ a₁ a₂ : ℝ) (X : Matrix n n ℝ) :
    Commute X (iterPoly a₀ a₁ a₂ X) := by
  rw [iterPoly_def]
  exact ((Commute.one_right X).smul_right a₀ |>.add_right
    ((Commute.refl X).smul_right a₁)).add_right
    (((Commute.refl X).mul_right (Commute.refl X)).smul_right a₂)

/-- Every matrix $X$ commutes with `iterPoly2 X`. -/
theorem commute_self_iterPoly2 (X : Matrix n n ℝ) :
    Commute X (iterPoly2 X) := by
  rw [iterPoly2_def]
  exact commute_self_iterPoly coeffA₀ coeffA₁ coeffA₂ X

/-- When $S$ is symmetric, the residual Gram update simplifies to
$X_{k+1} = X_k P_{a_0, a_1, a_2}(X_k)^2$. -/
theorem iterXWith_succ_eq {a₀ a₁ a₂ : ℝ} {S Z₀ : Matrix n n ℝ}
    (hS : S.IsSymm) (k : ℕ) :
    iterXWith a₀ a₁ a₂ S Z₀ (k + 1) =
      iterXWith a₀ a₁ a₂ S Z₀ k *
        (iterPoly a₀ a₁ a₂ (iterXWith a₀ a₁ a₂ S Z₀ k)) ^ 2 := by
  set Z := iterZWith a₀ a₁ a₂ S Z₀ k
  set X := iterXWith a₀ a₁ a₂ S Z₀ k
  set P := iterPoly a₀ a₁ a₂ X
  have hX : X.IsSymm := isSymm_iterXWith hS k
  have hP : P.IsSymm := isSymm_iterPoly_of_isSymm a₀ a₁ a₂ hX
  have hcomm : Commute X P := commute_self_iterPoly a₀ a₁ a₂ X
  calc
    iterXWith a₀ a₁ a₂ S Z₀ (k + 1)
        = (Z * P)ᵀ * S * (Z * P) := by
          rw [iterXWith_def, iterZWith_succ]
    _ = Pᵀ * (Zᵀ * S * Z) * P := by
        rw [Matrix.transpose_mul]
        noncomm_ring
    _ = P * X * P := by
        rw [hP.eq, ← iterXWith_def]
    _ = X * P * P := by
        rw [hcomm.symm.eq]
    _ = X * P ^ 2 := by
        rw [sq, Matrix.mul_assoc]

/-- Canonical $m = 2$ Gram update $X_{k+1} = X_k P_2(X_k)^2$ for symmetric $S$. -/
theorem iterX_succ_eq {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) (k : ℕ) :
    iterX S Z₀ (k + 1) = iterX S Z₀ k * (iterPoly2 (iterX S Z₀ k)) ^ 2 := by
  rw [iterX_def, iterX_def, iterPoly2_def]
  exact iterXWith_succ_eq hS k

end SymmetryAndCommutativity

section ErrorExpansion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Zeroth-order coefficient $(a_0 + a_1 + a_2)^2$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₀ (a₀ a₁ a₂ : ℝ) : ℝ :=
  (a₀ + a₁ + a₂) ^ 2

/-- First-order coefficient of $\delta$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₁ (a₀ a₁ a₂ : ℝ) : ℝ :=
  a₀ ^ 2 + 4 * a₀ * a₁ + 6 * a₀ * a₂ + 3 * a₁ ^ 2 + 8 * a₁ * a₂ + 5 * a₂ ^ 2

/-- Second-order coefficient of $\delta^2$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₂ (a₀ a₁ a₂ : ℝ) : ℝ :=
  2 * a₀ * a₁ + 6 * a₀ * a₂ + 3 * a₁ ^ 2 + 12 * a₁ * a₂ + 10 * a₂ ^ 2

/-- Third-order coefficient of $\delta^3$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₃ (a₀ a₁ a₂ : ℝ) : ℝ :=
  2 * a₀ * a₂ + a₁ ^ 2 + 8 * a₁ * a₂ + 10 * a₂ ^ 2

/-- Fourth-order coefficient of $\delta^4$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₄ (_a₀ a₁ a₂ : ℝ) : ℝ :=
  2 * a₁ * a₂ + 5 * a₂ ^ 2

/-- Fifth-order coefficient $a_2^2$ of $\delta^5$ in the Appendix A expansion of
$(I + \delta) P_{a_0, a_1, a_2}(I + \delta)^2$. -/
def errCoeff₅ (_a₀ _a₁ a₂ : ℝ) : ℝ :=
  a₂ ^ 2

/-- Defining formula for `errCoeff₀`. -/
theorem errCoeff₀_def (a₀ a₁ a₂ : ℝ) : errCoeff₀ a₀ a₁ a₂ = (a₀ + a₁ + a₂) ^ 2 := by
  unfold errCoeff₀
  rfl

/-- Defining formula for `errCoeff₁`. -/
theorem errCoeff₁_def (a₀ a₁ a₂ : ℝ) :
    errCoeff₁ a₀ a₁ a₂ =
      a₀ ^ 2 + 4 * a₀ * a₁ + 6 * a₀ * a₂ + 3 * a₁ ^ 2 + 8 * a₁ * a₂ + 5 * a₂ ^ 2 := by
  unfold errCoeff₁
  rfl

/-- Defining formula for `errCoeff₂`. -/
theorem errCoeff₂_def (a₀ a₁ a₂ : ℝ) :
    errCoeff₂ a₀ a₁ a₂ =
      2 * a₀ * a₁ + 6 * a₀ * a₂ + 3 * a₁ ^ 2 + 12 * a₁ * a₂ + 10 * a₂ ^ 2 := by
  unfold errCoeff₂
  rfl

/-- Defining formula for `errCoeff₃`. -/
theorem errCoeff₃_def (a₀ a₁ a₂ : ℝ) :
    errCoeff₃ a₀ a₁ a₂ = 2 * a₀ * a₂ + a₁ ^ 2 + 8 * a₁ * a₂ + 10 * a₂ ^ 2 := by
  unfold errCoeff₃
  rfl

/-- Defining formula for `errCoeff₄`. -/
theorem errCoeff₄_def (a₀ a₁ a₂ : ℝ) :
    errCoeff₄ a₀ a₁ a₂ = 2 * a₁ * a₂ + 5 * a₂ ^ 2 := by
  unfold errCoeff₄
  rfl

/-- Defining formula for `errCoeff₅`. -/
theorem errCoeff₅_def (a₀ a₁ a₂ : ℝ) : errCoeff₅ a₀ a₁ a₂ = a₂ ^ 2 := by
  unfold errCoeff₅
  rfl

private lemma poly_delta_expand (a₀ a₁ a₂ : ℝ) (δ : Matrix n n ℝ) :
    iterPoly a₀ a₁ a₂ (1 + δ) =
      (a₀ + a₁ + a₂) • (1 : Matrix n n ℝ) + (a₁ + 2 * a₂) • δ + a₂ • (δ ^ 2) := by
  rw [iterPoly_def]
  have hsq : (1 + δ) * (1 + δ) = 1 + (2 : ℝ) • δ + δ ^ 2 := by
    rw [sq]
    noncomm_ring
    module
  rw [hsq]
  module

private lemma mul_poly_sq_delta_aux (b₀ b₁ b₂ : ℝ) (δ : Matrix n n ℝ) :
    (1 + δ) * (b₀ • (1 : Matrix n n ℝ) + b₁ • δ + b₂ • (δ ^ 2)) ^ 2 =
      (b₀ ^ 2) • (1 : Matrix n n ℝ) +
      (b₀ ^ 2 + 2 * b₀ * b₁) • δ +
      (2 * b₀ * b₁ + b₁ ^ 2 + 2 * b₀ * b₂) • (δ ^ 2) +
      (b₁ ^ 2 + 2 * b₀ * b₂ + 2 * b₁ * b₂) • (δ ^ 3) +
      (2 * b₁ * b₂ + b₂ ^ 2) • (δ ^ 4) +
      (b₂ ^ 2) • (δ ^ 5) := by
  have hd2 : δ ^ 2 = δ * δ := sq δ
  have hd3 : δ ^ 3 = δ * δ * δ := by rw [pow_succ, sq]
  have hd4 : δ ^ 4 = δ * δ * δ * δ := by rw [pow_succ, pow_succ, sq]
  have hd5 : δ ^ 5 = δ * δ * δ * δ * δ := by rw [pow_succ, pow_succ, pow_succ, sq]
  rw [sq, hd2, hd3, hd4, hd5]
  noncomm_ring
  simp only [add_smul]
  module

/-- General degree-5 expansion of $X P_{a_0, a_1, a_2}(X)^2$ in powers of $\delta = X - I$
(Appendix A). -/
theorem mul_iterPoly_sq_eq_delta_poly (a₀ a₁ a₂ : ℝ) (X : Matrix n n ℝ) :
    let δ := X - 1
    X * (iterPoly a₀ a₁ a₂ X) ^ 2 =
      errCoeff₀ a₀ a₁ a₂ • (1 : Matrix n n ℝ) +
      errCoeff₁ a₀ a₁ a₂ • δ +
      errCoeff₂ a₀ a₁ a₂ • (δ ^ 2) +
      errCoeff₃ a₀ a₁ a₂ • (δ ^ 3) +
      errCoeff₄ a₀ a₁ a₂ • (δ ^ 4) +
      errCoeff₅ a₀ a₁ a₂ • (δ ^ 5) := by
  intro δ
  have hX : X = 1 + δ := by
    dsimp [δ]
    abel
  have h0 : (a₀ + a₁ + a₂) ^ 2 = errCoeff₀ a₀ a₁ a₂ := by rw [errCoeff₀_def]
  have h1 : (a₀ + a₁ + a₂) ^ 2 + 2 * (a₀ + a₁ + a₂) * (a₁ + 2 * a₂) = errCoeff₁ a₀ a₁ a₂ := by
    rw [errCoeff₁_def]
    ring
  have h2 :
      2 * (a₀ + a₁ + a₂) * (a₁ + 2 * a₂) + (a₁ + 2 * a₂) ^ 2 + 2 * (a₀ + a₁ + a₂) * a₂ =
        errCoeff₂ a₀ a₁ a₂ := by
    rw [errCoeff₂_def]
    ring
  have h3 :
      (a₁ + 2 * a₂) ^ 2 + 2 * (a₀ + a₁ + a₂) * a₂ + 2 * (a₁ + 2 * a₂) * a₂ =
        errCoeff₃ a₀ a₁ a₂ := by
    rw [errCoeff₃_def]
    ring
  have h4 : 2 * (a₁ + 2 * a₂) * a₂ + a₂ ^ 2 = errCoeff₄ a₀ a₁ a₂ := by
    rw [errCoeff₄_def]
    ring
  have h5 : a₂ ^ 2 = errCoeff₅ a₀ a₁ a₂ := by
    rw [errCoeff₅_def]
  rw [hX, poly_delta_expand, mul_poly_sq_delta_aux, h1, h0, h2, h3, h4, h5]

/-- At the canonical $m = 2$ coefficients, `errCoeff₀` equals $1$. -/
theorem errCoeff₀_canonical : errCoeff₀ coeffA₀ coeffA₁ coeffA₂ = 1 := by
  rw [errCoeff₀_def, coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- At the canonical $m = 2$ coefficients, the linear error coefficient `errCoeff₁` vanishes. -/
theorem errCoeff₁_canonical : errCoeff₁ coeffA₀ coeffA₁ coeffA₂ = 0 := by
  rw [errCoeff₁_def, coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- At the canonical $m = 2$ coefficients, the quadratic error coefficient `errCoeff₂` vanishes. -/
theorem errCoeff₂_canonical : errCoeff₂ coeffA₀ coeffA₁ coeffA₂ = 0 := by
  rw [errCoeff₂_def, coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- At the canonical $m = 2$ coefficients, the cubic error coefficient `errCoeff₃` equals $5/8$. -/
theorem errCoeff₃_canonical : errCoeff₃ coeffA₀ coeffA₁ coeffA₂ = 5 / 8 := by
  rw [errCoeff₃_def, coeffA₀_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- At the canonical $m = 2$ coefficients, the quartic error coefficient `errCoeff₄` equals
$-15/64$. -/
theorem errCoeff₄_canonical : errCoeff₄ coeffA₀ coeffA₁ coeffA₂ = -15 / 64 := by
  rw [errCoeff₄_def, coeffA₁_def, coeffA₂_def]
  norm_num

/-- At the canonical $m = 2$ coefficients, the quintic error coefficient `errCoeff₅` equals
$9/64$. -/
theorem errCoeff₅_canonical : errCoeff₅ coeffA₀ coeffA₁ coeffA₂ = 9 / 64 := by
  rw [errCoeff₅_def, coeffA₂_def]
  norm_num

/-- Canonical cubic error recurrence (Section 4.1, Eq. `eq:Xp1` and Appendix A): when $S$ is
symmetric, letting $\delta_k = X_k - I$, the next residual satisfies
$X_{k+1} - I = \frac{5}{8}\delta_k^3 - \frac{15}{64}\delta_k^4 + \frac{9}{64}\delta_k^5$. -/
theorem iterX_succ_sub_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) (k : ℕ) :
    let δ := iterX S Z₀ k - 1
    iterX S Z₀ (k + 1) - 1 =
      (5 / 8 : ℝ) • (δ ^ 3) + (-15 / 64 : ℝ) • (δ ^ 4) + (9 / 64 : ℝ) • (δ ^ 5) := by
  intro δ
  have hstep : iterX S Z₀ (k + 1) =
      iterX S Z₀ k * (iterPoly coeffA₀ coeffA₁ coeffA₂ (iterX S Z₀ k)) ^ 2 := by
    rw [iterX_succ_eq hS k, iterPoly2_def]
  rw [hstep, mul_iterPoly_sq_eq_delta_poly, errCoeff₀_canonical, errCoeff₁_canonical,
    errCoeff₂_canonical, errCoeff₃_canonical, errCoeff₄_canonical, errCoeff₅_canonical]
  simp only [one_smul, zero_smul, add_zero]
  abel

/-- If $X_k = I$, then $X_{k+1} = I$ for symmetric $S$. -/
theorem iterX_succ_eq_one_of_eq_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hk : iterX S Z₀ k = 1) :
    iterX S Z₀ (k + 1) = 1 := by
  have hsub := iterX_succ_sub_one (Z₀ := Z₀) hS k
  dsimp only at hsub
  rw [hk, sub_self] at hsub
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, add_zero,
    sub_eq_zero] at hsub
  exact hsub

end ErrorExpansion

end Papers.arxiv_2404_19163
