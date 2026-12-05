module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaliy Bondarenko, Anatoliy Petravchuk,
   Maryna Styopochkina, "Polynomial similarity of pairs of matrices", arXiv:2408.04244,
   https://arxiv.org/abs/2408.04244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04244.FreeMatrixEval
public import Papers.arxiv_2408_04244.PolynomialSimilarity

/-!
# Block Normal Form of the $13 \times 13$ Wildness-Defining Matrix Pair

This module formalizes the $7$-stripe ($13 \times 13$) block matrices $A_0$, $B_0(X, Y)$, and
$\widehat{B}_0(X, Y)$ over the two-generator free algebra `FreeAlgebra K (Fin 2)`, together with
the simultaneous similarity reduction of $(f(A_0, B_0), g(A_0, B_0))$ to $(A_0, \widehat{B}_0)$
for special quadratic polynomial pairs.
The $7$ horizontal and vertical stripes of $A_0$, $B_0$, and $\widehat{B}_0$ have scalar sizes
$(2, 2, 2 \mid 1 \mid 2, 2, 2)$, indexed in `Fin 13` as
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6}`, `{7, 8}`, `{9, 10}`, and `{11, 12}`.

## Main declarations

- `Papers.arxiv_2408_04244.n23ParamA₀`, `Papers.arxiv_2408_04244.n23ParamB₀`,
  `Papers.arxiv_2408_04244.isN23Pair_n23ParamPair`: parameterized $13 \times 13$ matrices $A_0$ and
  $B_0(T, W)$ over any semiring `R`, their entrywise, ring-homomorphism, and multiplication APIs,
  and membership `(A_0, B_0(T, W)) ∈ 𝒩_{23}(R)` for arbitrary blocks
  `T : Matrix (Fin 2) (Fin 2) R` and `W : Matrix (Fin 1) (Fin 2) R`.
- `Papers.arxiv_2408_04244.n23BlockT`, `Papers.arxiv_2408_04244.n23BlockW`,
  `Papers.arxiv_2408_04244.n23EvalBlockT`, `Papers.arxiv_2408_04244.n23EvalBlockW`,
  `Papers.arxiv_2408_04244.n23WDefA₀`, `Papers.arxiv_2408_04244.n23WDefB₀`,
  `Papers.arxiv_2408_04244.n23WDefPair`, `Papers.arxiv_2408_04244.isN23Pair_n23WDefPair`,
  `Papers.arxiv_2408_04244.isN23Pair_evalFreeAlgIn_n23WDefPair`,
  `Papers.arxiv_2408_04244.evalFreeAlgIn_n23WDefB₀_sq_ne_smul`: the free-algebra blocks $T(X, Y)$
  and $W$, the pair $P_0(X, Y) = (A_0, B_0(X, Y))$ over `FreeAlgebra K (Fin 2)`, compatibility
  with `FreeAlgebra.lift` and `Papers.arxiv_2408_04244.evalFreeAlgIn`, and non-proportionality of
  $B_0(M, N)^2$ and $A_0(M, N) B_0(M, N)$ over any field `K` and nonempty index type `n`.
- `Papers.arxiv_2408_04244.n23HatForm`, `Papers.arxiv_2408_04244.isN23Pair_n23HatForm`,
  `Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_specialQuad`,
  `Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_bivarEval_evalFreeAlgIn`: the
  $13 \times 13$ normal form $\widehat{B}_0$, membership $(A_0, \widehat{B}_0) ∈ 𝒩_{23}(R)$, and
  simultaneous similarity of $(f(A_0, B_0), g(A_0, B_0))$ to $(A_0, \widehat{B}_0)$ over
  `FreeAlgebra K (Fin 2)` and upon block evaluation at `(M, N)`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (lines 220–268): definition of the $7$-stripe matrices $A_0$, $B_0(X, Y)$, $T(X, Y)$,
  and $W$, and membership $P_0(X, Y) \in \mathcal{N}_{23}(F_2)$ (`n23ParamA₀`,
  `Papers.arxiv_2408_04244.n23ParamB₀`, `Papers.arxiv_2408_04244.isN23Pair_n23ParamPair`,
  `Papers.arxiv_2408_04244.n23BlockT`, `Papers.arxiv_2408_04244.n23BlockW`,
  `Papers.arxiv_2408_04244.n23WDefA₀`, `Papers.arxiv_2408_04244.n23WDefB₀`,
  `Papers.arxiv_2408_04244.n23WDefPair`, `Papers.arxiv_2408_04244.isN23Pair_n23WDefPair`,
  `Papers.arxiv_2408_04244.evalFreeAlgIn_n23WDefB₀_sq_ne_smul`).
- Section 3, `\label{lemma-1}` (lines 271–398): reduction of $P_0(X, Y)_{f, g}$ to
  $\widehat{P}_0(X, Y) = (A_0, \widehat{B}_0)$ via explicit invertible block matrices $D$ and $Z$
  (`Papers.arxiv_2408_04244.n23HatForm`, `Papers.arxiv_2408_04244.isN23Pair_n23HatForm`,
  `Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_specialQuad`,
  `Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_bivarEval_evalFreeAlgIn`).
-/

public section

namespace Papers.arxiv_2408_04244

open Matrix

private lemma sum_fin13 {M : Type*} [AddCommMonoid M] (f : Fin 13 → M) :
    (∑ k : Fin 13, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-! ### Parameterized $13 \times 13$ Matrices $A_0$ and $B_0(T, W)$ -/

section ParamMatrices

section Semiring

variable (R : Type*) {S F : Type*} [Semiring R] [Semiring S]

/-- First $13 \times 13$ matrix $A_0$ in the $7$-stripe partition `(2, 2, 2 | 1 | 2, 2, 2)`,
placing $2 \times 2$ identity blocks at stripes `(1, 5)`, `(2, 6)`, and `(3, 7)` (entries
`(0, 7)`, `(1, 8)`, `(2, 9)`, `(3, 10)`, `(4, 11)`, and `(5, 12)`) and `0` elsewhere. -/
def n23ParamA₀ : Matrix (Fin 13) (Fin 13) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 7 | 1, 8 | 2, 9 | 3, 10 | 4, 11 | 5, 12 => 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23ParamA₀`. -/
@[grind =]
theorem n23ParamA₀_def :
    n23ParamA₀ R =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 7 | 1, 8 | 2, 9 | 3, 10 | 4, 11 | 5, 12 => 1
        | _, _ => 0 := by rfl

variable {R}

@[simp] theorem n23ParamA₀_zero_apply (j : Fin 13) :
    n23ParamA₀ R 0 j = if j = 7 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_one_apply (j : Fin 13) :
    n23ParamA₀ R 1 j = if j = 8 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_two_apply (j : Fin 13) :
    n23ParamA₀ R 2 j = if j = 9 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_three_apply (j : Fin 13) :
    n23ParamA₀ R 3 j = if j = 10 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_four_apply (j : Fin 13) :
    n23ParamA₀ R 4 j = if j = 11 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_five_apply (j : Fin 13) :
    n23ParamA₀ R 5 j = if j = 12 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23ParamA₀_six_apply (j : Fin 13) : n23ParamA₀ R 6 j = 0 := by rfl
@[simp] theorem n23ParamA₀_seven_apply (j : Fin 13) : n23ParamA₀ R 7 j = 0 := by rfl
@[simp] theorem n23ParamA₀_eight_apply (j : Fin 13) : n23ParamA₀ R 8 j = 0 := by rfl
@[simp] theorem n23ParamA₀_nine_apply (j : Fin 13) : n23ParamA₀ R 9 j = 0 := by rfl
@[simp] theorem n23ParamA₀_ten_apply (j : Fin 13) : n23ParamA₀ R 10 j = 0 := by rfl
@[simp] theorem n23ParamA₀_eleven_apply (j : Fin 13) : n23ParamA₀ R 11 j = 0 := by rfl
@[simp] theorem n23ParamA₀_twelve_apply (j : Fin 13) : n23ParamA₀ R 12 j = 0 := by rfl

variable (R)

/-- Decomposition of `Matrix.n23ParamA₀` as a sum of six `Matrix.single` basis matrices. -/
theorem n23ParamA₀_eq_single :
    n23ParamA₀ R =
      single 0 7 1 + single 1 8 1 + single 2 9 1 +
        single 3 10 1 + single 4 11 1 + single 5 12 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {R}

@[simp]
theorem map_n23ParamA₀ [FunLike F R S] [RingHomClass F R S] (φ : F) :
    (n23ParamA₀ R).map φ = n23ParamA₀ S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left multiplication of an arbitrary $13 \times 13$ matrix `M` by `Matrix.n23ParamA₀`. -/
theorem n23ParamA₀_mul_apply (M : Matrix (Fin 13) (Fin 13) R) (i j : Fin 13) :
    (n23ParamA₀ R * M) i j =
      match i.val with
      | 0 => M 7 j
      | 1 => M 8 j
      | 2 => M 9 j
      | 3 => M 10 j
      | 4 => M 11 j
      | 5 => M 12 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]
  fin_cases i <;> simp

/-- Right multiplication of an arbitrary $13 \times 13$ matrix `M` by `Matrix.n23ParamA₀`. -/
theorem mul_n23ParamA₀_apply (M : Matrix (Fin 13) (Fin 13) R) (i j : Fin 13) :
    (M * n23ParamA₀ R) i j =
      match j.val with
      | 7 => M i 0
      | 8 => M i 1
      | 9 => M i 2
      | 10 => M i 3
      | 11 => M i 4
      | 12 => M i 5
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]
  fin_cases j <;> simp

variable (R)

@[simp]
theorem n23ParamA₀_mul_self : n23ParamA₀ R * n23ParamA₀ R = 0 := by
  ext i j; rw [n23ParamA₀_mul_apply]; fin_cases i <;> simp

@[simp]
theorem n23ParamA₀_sq : n23ParamA₀ R ^ 2 = 0 := by rw [sq, n23ParamA₀_mul_self]

variable {R}

/-- Parameterized second $13 \times 13$ matrix $B_0(T, W)$ in the $7$-stripe partition
`(2, 2, 2 | 1 | 2, 2, 2)`, placing $2 \times 2$ identity blocks at stripes `(1, 3)`, `(2, 5)`,
and `(5, 7)`, `T` at stripe `(3, 6)`, `W` at stripe `(4, 6)`, and `0` elsewhere. -/
def n23ParamB₀ (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    Matrix (Fin 13) (Fin 13) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 | 1, 5 | 2, 7 | 3, 8 | 7, 11 | 8, 12 => 1
    | 4, 9 => T 0 0
    | 4, 10 => T 0 1
    | 5, 9 => T 1 0
    | 5, 10 => T 1 1
    | 6, 9 => W 0 0
    | 6, 10 => W 0 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23ParamB₀`. -/
@[grind =]
theorem n23ParamB₀_def (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamB₀ T W =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 4 | 1, 5 | 2, 7 | 3, 8 | 7, 11 | 8, 12 => 1
        | 4, 9 => T 0 0
        | 4, 10 => T 0 1
        | 5, 9 => T 1 0
        | 5, 10 => T 1 1
        | 6, 9 => W 0 0
        | 6, 10 => W 0 1
        | _, _ => 0 := by rfl

section RowApply

variable (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) (j : Fin 13)

@[simp] theorem n23ParamB₀_zero_apply : n23ParamB₀ T W 0 j = if j = 4 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_one_apply : n23ParamB₀ T W 1 j = if j = 5 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_two_apply : n23ParamB₀ T W 2 j = if j = 7 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_three_apply : n23ParamB₀ T W 3 j = if j = 8 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_four_apply :
    n23ParamB₀ T W 4 j = if j = 9 then T 0 0 else if j = 10 then T 0 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_five_apply :
    n23ParamB₀ T W 5 j = if j = 9 then T 1 0 else if j = 10 then T 1 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_six_apply :
    n23ParamB₀ T W 6 j = if j = 9 then W 0 0 else if j = 10 then W 0 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_seven_apply : n23ParamB₀ T W 7 j = if j = 11 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_eight_apply : n23ParamB₀ T W 8 j = if j = 12 then 1 else 0 := by
  fin_cases j <;> rfl
@[simp] theorem n23ParamB₀_nine_apply : n23ParamB₀ T W 9 j = 0 := by rfl
@[simp] theorem n23ParamB₀_ten_apply : n23ParamB₀ T W 10 j = 0 := by rfl
@[simp] theorem n23ParamB₀_eleven_apply : n23ParamB₀ T W 11 j = 0 := by rfl
@[simp] theorem n23ParamB₀_twelve_apply : n23ParamB₀ T W 12 j = 0 := by rfl

end RowApply

/-- Decomposition of `Matrix.n23ParamB₀` as a sum of `Matrix.single` basis matrices. -/
theorem n23ParamB₀_eq_single (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamB₀ T W =
      single 0 4 1 + single 1 5 1 + single 2 7 1 + single 3 8 1 +
        single 4 9 (T 0 0) + single 4 10 (T 0 1) + single 5 9 (T 1 0) + single 5 10 (T 1 1) +
        single 6 9 (W 0 0) + single 6 10 (W 0 1) + single 7 11 1 + single 8 12 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem map_n23ParamB₀ [FunLike F R S] [RingHomClass F R S] (φ : F)
    (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    (n23ParamB₀ T W).map φ = n23ParamB₀ (T.map φ) (W.map φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left multiplication of an arbitrary $13 \times 13$ matrix `M` by `Matrix.n23ParamB₀`. -/
theorem n23ParamB₀_mul_apply (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
    (M : Matrix (Fin 13) (Fin 13) R) (i j : Fin 13) :
    (n23ParamB₀ T W * M) i j =
      match i.val with
      | 0 => M 4 j
      | 1 => M 5 j
      | 2 => M 7 j
      | 3 => M 8 j
      | 4 => T 0 0 * M 9 j + T 0 1 * M 10 j
      | 5 => T 1 0 * M 9 j + T 1 1 * M 10 j
      | 6 => W 0 0 * M 9 j + W 0 1 * M 10 j
      | 7 => M 11 j
      | 8 => M 12 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]
  fin_cases i <;> simp

/-- Right multiplication of an arbitrary $13 \times 13$ matrix `M` by `Matrix.n23ParamB₀`. -/
theorem mul_n23ParamB₀_apply (M : Matrix (Fin 13) (Fin 13) R)
    (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) (i j : Fin 13) :
    (M * n23ParamB₀ T W) i j =
      match j.val with
      | 4 => M i 0
      | 5 => M i 1
      | 7 => M i 2
      | 8 => M i 3
      | 9 => M i 4 * T 0 0 + M i 5 * T 1 0 + M i 6 * W 0 0
      | 10 => M i 4 * T 0 1 + M i 5 * T 1 1 + M i 6 * W 0 1
      | 11 => M i 7
      | 12 => M i 8
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]
  fin_cases j <;> simp

/-- Explicit formula for `n23ParamB₀ T W ^ 2`, placing `T` at stripe `(1, 6)` and $I_2$ at
stripe `(2, 7)`. -/
theorem n23ParamB₀_sq (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamB₀ T W ^ 2 =
      single 0 9 (T 0 0) + single 0 10 (T 0 1) + single 1 9 (T 1 0) + single 1 10 (T 1 1) +
        single 2 11 1 + single 3 12 1 := by
  rw [sq]; ext i j; rw [n23ParamB₀_mul_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit product formula `n23ParamA₀ R * n23ParamB₀ T W = E_{0,11} + E_{1,12}`, placing $I_2$
at stripe `(1, 7)`. -/
theorem n23ParamA₀_mul_n23ParamB₀ (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamA₀ R * n23ParamB₀ T W = single 0 11 1 + single 1 12 1 := by
  ext i j; rw [n23ParamA₀_mul_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit product formula `n23ParamB₀ T W * n23ParamA₀ R = E_{0,11} + E_{1,12}`, placing $I_2$
at stripe `(1, 7)`. -/
theorem n23ParamB₀_mul_n23ParamA₀ (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamB₀ T W * n23ParamA₀ R = single 0 11 1 + single 1 12 1 := by
  ext i j; rw [mul_n23ParamA₀_apply]; fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.n23ParamA₀` and `Matrix.n23ParamB₀` commute for arbitrary blocks `T` and `W`. -/
theorem commute_n23ParamA₀_n23ParamB₀ (T : Matrix (Fin 2) (Fin 2) R)
    (W : Matrix (Fin 1) (Fin 2) R) : Commute (n23ParamA₀ R) (n23ParamB₀ T W) :=
  show n23ParamA₀ R * n23ParamB₀ T W = n23ParamB₀ T W * n23ParamA₀ R from
    (n23ParamA₀_mul_n23ParamB₀ T W).trans (n23ParamB₀_mul_n23ParamA₀ T W).symm

@[simp]
theorem n23ParamB₀_cube (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23ParamB₀ T W ^ 3 = 0 := by
  rw [pow_succ', n23ParamB₀_sq]; ext i j; rw [n23ParamB₀_mul_apply]; fin_cases i <;> simp

@[simp]
theorem n23ParamA₀_mul_n23ParamB₀_sq (T : Matrix (Fin 2) (Fin 2) R)
    (W : Matrix (Fin 1) (Fin 2) R) : n23ParamA₀ R * n23ParamB₀ T W ^ 2 = 0 := by
  rw [n23ParamB₀_sq]; ext i j; rw [n23ParamA₀_mul_apply]; fin_cases i <;> simp

/-- Over every semiring `R`, the parameterized $13 \times 13$ pair `(n23ParamA₀ R, n23ParamB₀ T W)`
belongs to $\mathcal{N}_{23}(R)$ for arbitrary blocks `T` and `W`. -/
theorem isN23Pair_n23ParamPair (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    IsN23Pair (n23ParamA₀ R, n23ParamB₀ T W) :=
  (isN23Pair_iff _ _).mpr
    ⟨commute_n23ParamA₀_n23ParamB₀ T W, n23ParamA₀_sq R, n23ParamB₀_cube T W,
      n23ParamA₀_mul_n23ParamB₀_sq T W⟩

end Semiring

end ParamMatrices

/-! ### Free-Algebra Blocks $T(X, Y)$, $W$, and the Pair $P_0(X, Y)$ -/

section FreeAlgebraWDef

section EvalBlocks

variable {R S F : Type*} [Semiring R] [Semiring S]

/-- Evaluated $2 \times 2$ block $\begin{pmatrix} 0 & M \\ 1 & N \end{pmatrix}$ over a semiring `R`
associated to elements `M, N : R`. -/
def n23EvalBlockT (M N : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => M
    | 1, 0 => 1
    | 1, 1 => N
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23EvalBlockT`. -/
theorem n23EvalBlockT_def (M N : R) :
    n23EvalBlockT M N =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 => M
        | 1, 0 => 1
        | 1, 1 => N
        | _, _ => 0 := by rfl

@[simp, grind =] theorem n23EvalBlockT_zero_zero (M N : R) : n23EvalBlockT M N 0 0 = 0 := by rfl
@[simp, grind =] theorem n23EvalBlockT_zero_one (M N : R) : n23EvalBlockT M N 0 1 = M := by rfl
@[simp, grind =] theorem n23EvalBlockT_one_zero (M N : R) : n23EvalBlockT M N 1 0 = 1 := by rfl
@[simp, grind =] theorem n23EvalBlockT_one_one (M N : R) : n23EvalBlockT M N 1 1 = N := by rfl

@[simp]
theorem map_n23EvalBlockT [FunLike F R S] [RingHomClass F R S] (φ : F) (M N : R) :
    (n23EvalBlockT M N).map φ = n23EvalBlockT (φ M) (φ N) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

variable (R)

/-- Evaluated $1 \times 2$ block $\begin{pmatrix} 0 & 1 \end{pmatrix}$ over a semiring `R`. -/
def n23EvalBlockW : Matrix (Fin 1) (Fin 2) R :=
  Matrix.of fun _ j ↦
    match j.val with
    | 1 => 1
    | _ => 0

/-- Explicit entrywise formula defining `Matrix.n23EvalBlockW`. -/
@[grind =]
theorem n23EvalBlockW_def :
    n23EvalBlockW R =
      Matrix.of fun _ j ↦
        match j.val with
        | 1 => 1
        | _ => 0 := by rfl

@[simp, grind =] theorem n23EvalBlockW_zero_zero : n23EvalBlockW R 0 0 = 0 := by rfl
@[simp, grind =] theorem n23EvalBlockW_zero_one : n23EvalBlockW R 0 1 = 1 := by rfl

variable {R}

@[simp]
theorem map_n23EvalBlockW [FunLike F R S] [RingHomClass F R S] (φ : F) :
    (n23EvalBlockW R).map φ = n23EvalBlockW S := by
  ext i j; fin_cases i; fin_cases j <;> simp

end EvalBlocks

section CommSemiring

variable {n : Type*} (K : Type*) {A S F : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [Semiring S]

/-- The $2 \times 2$ block $T(X, Y) = \begin{pmatrix} 0 & X \\ 1 & Y \end{pmatrix}$ over
`FreeAlgebra K (Fin 2)` with `X = FreeAlgebra.ι K 0` and `Y = FreeAlgebra.ι K 1`. -/
noncomputable def n23BlockT :
    Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2)) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => FreeAlgebra.ι K 0
    | 1, 0 => 1
    | 1, 1 => FreeAlgebra.ι K 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23BlockT`. -/
@[grind =]
theorem n23BlockT_def :
    n23BlockT K =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 => FreeAlgebra.ι K 0
        | 1, 0 => 1
        | 1, 1 => FreeAlgebra.ι K 1
        | _, _ => 0 := by rfl

variable {K}

@[simp, grind =] theorem n23BlockT_zero_zero : n23BlockT K 0 0 = 0 := by rfl
@[simp, grind =] theorem n23BlockT_zero_one : n23BlockT K 0 1 = FreeAlgebra.ι K 0 := by rfl
@[simp, grind =] theorem n23BlockT_one_zero : n23BlockT K 1 0 = 1 := by rfl
@[simp, grind =] theorem n23BlockT_one_one : n23BlockT K 1 1 = FreeAlgebra.ι K 1 := by rfl

variable (K)

/-- The $1 \times 2$ block $W = \begin{pmatrix} 0 & 1 \end{pmatrix}$ over
`FreeAlgebra K (Fin 2)`. -/
noncomputable def n23BlockW :
    Matrix (Fin 1) (Fin 2) (FreeAlgebra K (Fin 2)) :=
  Matrix.of fun _ j ↦
    match j.val with
    | 1 => 1
    | _ => 0

/-- Explicit entrywise formula defining `Matrix.n23BlockW`. -/
@[grind =]
theorem n23BlockW_def :
    n23BlockW K =
      Matrix.of fun _ j ↦
        match j.val with
        | 1 => 1
        | _ => 0 := by rfl

variable {K}

@[simp, grind =] theorem n23BlockW_zero_zero : n23BlockW K 0 0 = 0 := by rfl
@[simp, grind =] theorem n23BlockW_zero_one : n23BlockW K 0 1 = 1 := by rfl

@[simp]
theorem map_lift_n23BlockT (M N : A) :
    (n23BlockT K).map ⇑(FreeAlgebra.lift K ![M, N]) = n23EvalBlockT M N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem map_lift_n23BlockW (M N : A) :
    (n23BlockW K).map ⇑(FreeAlgebra.lift K ![M, N]) = n23EvalBlockW A := by
  ext i j; fin_cases i; fin_cases j <;> simp

variable (K)

/-- First component $A_0$ of the $13 \times 13$ wildness-defining pair $P_0(X, Y)$ over
`FreeAlgebra K (Fin 2)`. -/
noncomputable def n23WDefA₀ :
    Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2)) :=
  n23ParamA₀ (FreeAlgebra K (Fin 2))

/-- Explicit characterization of `Matrix.n23WDefA₀` in terms of `Matrix.n23ParamA₀`. -/
@[grind =] theorem n23WDefA₀_def : n23WDefA₀ K = n23ParamA₀ (FreeAlgebra K (Fin 2)) := by rfl

/-- Second component $B_0(X, Y)$ of the $13 \times 13$ wildness-defining pair $P_0(X, Y)$ over
`FreeAlgebra K (Fin 2)`. -/
noncomputable def n23WDefB₀ : Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2)) :=
  n23ParamB₀ (n23BlockT K) (n23BlockW K)

/-- Explicit characterization of `Matrix.n23WDefB₀` in terms of `Matrix.n23ParamB₀`. -/
@[grind =] theorem n23WDefB₀_def : n23WDefB₀ K = n23ParamB₀ (n23BlockT K) (n23BlockW K) := by rfl

/-- The $13 \times 13$ wildness-defining pair $P_0(X, Y) = (A_0, B_0(X, Y))$ over
`FreeAlgebra K (Fin 2)`. -/
noncomputable def n23WDefPair :
    Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2)) ×
      Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2)) :=
  (n23WDefA₀ K, n23WDefB₀ K)

/-- Explicit characterization of `Matrix.n23WDefPair`. -/
@[grind =] theorem n23WDefPair_def : n23WDefPair K = (n23WDefA₀ K, n23WDefB₀ K) := by rfl

@[simp] theorem n23WDefPair_fst : (n23WDefPair K).1 = n23WDefA₀ K := by rfl
@[simp] theorem n23WDefPair_snd : (n23WDefPair K).2 = n23WDefB₀ K := by rfl

variable {K}

@[simp]
theorem map_n23WDefA₀ [FunLike F (FreeAlgebra K (Fin 2)) S]
    [RingHomClass F (FreeAlgebra K (Fin 2)) S] (φ : F) :
    (n23WDefA₀ K).map φ = n23ParamA₀ S :=
  map_n23ParamA₀ φ

/-- Mapping `n23WDefA₀ K` entrywise along `FreeAlgebra.lift K ![M, N]` recovers `n23ParamA₀ A`. -/
theorem map_lift_n23WDefA₀ (M N : A) :
    (n23WDefA₀ K).map ⇑(FreeAlgebra.lift K ![M, N]) = n23ParamA₀ A :=
  map_n23WDefA₀ (FreeAlgebra.lift K ![M, N])

@[simp]
theorem map_n23WDefB₀ [FunLike F (FreeAlgebra K (Fin 2)) S]
    [RingHomClass F (FreeAlgebra K (Fin 2)) S] (φ : F) :
    (n23WDefB₀ K).map φ = n23ParamB₀ ((n23BlockT K).map φ) ((n23BlockW K).map φ) :=
  map_n23ParamB₀ φ (n23BlockT K) (n23BlockW K)

/-- Mapping `n23WDefB₀ K` entrywise along `FreeAlgebra.lift K ![M, N]` yields the parameterized
block matrix `n23ParamB₀ (n23EvalBlockT M N) (n23EvalBlockW A)`. -/
theorem map_lift_n23WDefB₀ (M N : A) :
    (n23WDefB₀ K).map ⇑(FreeAlgebra.lift K ![M, N]) =
      n23ParamB₀ (n23EvalBlockT M N) (n23EvalBlockW A) := by
  simp

variable (K)

/-- The $13 \times 13$ pair `n23WDefPair K` over `FreeAlgebra K (Fin 2)` belongs to
$\mathcal{N}_{23}(\mathrm{FreeAlgebra}\ K\ (\mathrm{Fin}\ 2))$. -/
theorem isN23Pair_n23WDefPair :
    IsN23Pair (n23WDefPair K) :=
  isN23Pair_n23ParamPair (n23BlockT K) (n23BlockW K)

variable {K}

/-- Block evaluation of `n23WDefPair K` at any pair of `n × n` matrices `(M, N)` over a `K`-algebra
`A` belongs to $\mathcal{N}_{23}(A)$. -/
theorem isN23Pair_evalFreeAlgIn_n23WDefPair [Fintype n] [DecidableEq n] (M N : Matrix n n A) :
    IsN23Pair (evalFreeAlgIn M N (n23WDefA₀ K), evalFreeAlgIn M N (n23WDefB₀ K)) := by
  have h := (isN23Pair_iff (n23WDefA₀ K) (n23WDefB₀ K)).mp (isN23Pair_n23WDefPair K)
  rw [isN23Pair_iff]
  refine ⟨h.1.map (evalFreeAlgIn M N), ?_, ?_, ?_⟩
  · rw [← map_pow, h.2.1, map_zero]
  · rw [← map_pow, h.2.2.1, map_zero]
  · rw [← map_pow, ← map_mul, h.2.2.2, map_zero]

end CommSemiring

section Field

/-- Non-proportionality of $B_0(M, N)^2$ and $A_0(M, N) B_0(M, N)$: over any field `K` and nonempty
finite index type `n`, `evalFreeAlgIn M N (n23WDefB₀ K) ^ 2` is never a scalar multiple of
`evalFreeAlgIn M N (n23WDefA₀ K) * evalFreeAlgIn M N (n23WDefB₀ K)`. -/
theorem evalFreeAlgIn_n23WDefB₀_sq_ne_smul {n K : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Field K] (M N : Matrix n n K) (c : K) :
    evalFreeAlgIn M N (n23WDefB₀ K) ^ 2 ≠
      c • (evalFreeAlgIn M N (n23WDefA₀ K) * evalFreeAlgIn M N (n23WDefB₀ K)) := by
  obtain ⟨r₀⟩ := ‹Nonempty n›
  let φ := evalFreeAlgIn (m := Fin 13) (K := K) M N
  intro h
  have h' : φ (n23WDefB₀ K ^ 2) = c • φ (n23WDefA₀ K * n23WDefB₀ K) := by
    rwa [map_pow, map_mul]
  have hentry := congr_fun (congr_fun h' (2, r₀)) (11, r₀)
  simp only [Matrix.smul_apply, φ, evalFreeAlgIn_apply, n23WDefA₀_def, n23WDefB₀_def] at hentry
  have hB2 : (n23ParamB₀ (n23BlockT K) (n23BlockW K) ^ 2) 2 11 = 1 := by
    rw [n23ParamB₀_sq]; simp
  have hAB : (n23ParamA₀ (FreeAlgebra K (Fin 2)) *
      n23ParamB₀ (n23BlockT K) (n23BlockW K)) 2 11 = 0 := by
    rw [n23ParamA₀_mul_n23ParamB₀]; simp
  rw [hB2, hAB, map_one, map_zero] at hentry
  simp at hentry

end Field

end FreeAlgebraWDef

/-! ### Block Normal Form $\widehat{B}_0$ and Reduction of Special Quadratic Evaluations -/

section HatForm

section Semiring

variable {R S F : Type*} [Semiring R] [Semiring S]

/-- The $13 \times 13$ block normal form $\widehat{B}_0$ in the $7$-stripe partition
`(2, 2, 2 | 1 | 2, 2, 2)`, placing $I_2$ at stripes `(1, 3)` and `(5, 7)`, `c₂₅ • I₂` at stripe
`(2, 5)`, `c₃₆ • T` at stripe `(3, 6)`, `W` at stripe `(4, 6)`, six auxiliary $2 \times 2$ blocks
`H₁₅, H₁₆, H₁₇, H₂₆, H₂₇, H₃₇` at the corresponding upper-right stripes, and `0` elsewhere. -/
def n23HatForm (c₂₅ c₃₆ : R) (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 13) (Fin 13) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 | 1, 5 => 1
    | 0, 7 => H₁₅ 0 0
    | 0, 8 => H₁₅ 0 1
    | 1, 7 => H₁₅ 1 0
    | 1, 8 => H₁₅ 1 1
    | 0, 9 => H₁₆ 0 0
    | 0, 10 => H₁₆ 0 1
    | 1, 9 => H₁₆ 1 0
    | 1, 10 => H₁₆ 1 1
    | 0, 11 => H₁₇ 0 0
    | 0, 12 => H₁₇ 0 1
    | 1, 11 => H₁₇ 1 0
    | 1, 12 => H₁₇ 1 1
    | 2, 7 | 3, 8 => c₂₅
    | 2, 9 => H₂₆ 0 0
    | 2, 10 => H₂₆ 0 1
    | 3, 9 => H₂₆ 1 0
    | 3, 10 => H₂₆ 1 1
    | 2, 11 => H₂₇ 0 0
    | 2, 12 => H₂₇ 0 1
    | 3, 11 => H₂₇ 1 0
    | 3, 12 => H₂₇ 1 1
    | 4, 9 => c₃₆ * T 0 0
    | 4, 10 => c₃₆ * T 0 1
    | 5, 9 => c₃₆ * T 1 0
    | 5, 10 => c₃₆ * T 1 1
    | 4, 11 => H₃₇ 0 0
    | 4, 12 => H₃₇ 0 1
    | 5, 11 => H₃₇ 1 0
    | 5, 12 => H₃₇ 1 1
    | 6, 9 => W 0 0
    | 6, 10 => W 0 1
    | 7, 11 | 8, 12 => 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23HatForm`. -/
theorem n23HatForm_def (c₂₅ c₃₆ : R) (T : Matrix (Fin 2) (Fin 2) R)
    (W : Matrix (Fin 1) (Fin 2) R) (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R) :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 4 | 1, 5 => 1
        | 0, 7 => H₁₅ 0 0
        | 0, 8 => H₁₅ 0 1
        | 1, 7 => H₁₅ 1 0
        | 1, 8 => H₁₅ 1 1
        | 0, 9 => H₁₆ 0 0
        | 0, 10 => H₁₆ 0 1
        | 1, 9 => H₁₆ 1 0
        | 1, 10 => H₁₆ 1 1
        | 0, 11 => H₁₇ 0 0
        | 0, 12 => H₁₇ 0 1
        | 1, 11 => H₁₇ 1 0
        | 1, 12 => H₁₇ 1 1
        | 2, 7 | 3, 8 => c₂₅
        | 2, 9 => H₂₆ 0 0
        | 2, 10 => H₂₆ 0 1
        | 3, 9 => H₂₆ 1 0
        | 3, 10 => H₂₆ 1 1
        | 2, 11 => H₂₇ 0 0
        | 2, 12 => H₂₇ 0 1
        | 3, 11 => H₂₇ 1 0
        | 3, 12 => H₂₇ 1 1
        | 4, 9 => c₃₆ * T 0 0
        | 4, 10 => c₃₆ * T 0 1
        | 5, 9 => c₃₆ * T 1 0
        | 5, 10 => c₃₆ * T 1 1
        | 4, 11 => H₃₇ 0 0
        | 4, 12 => H₃₇ 0 1
        | 5, 11 => H₃₇ 1 0
        | 5, 12 => H₃₇ 1 1
        | 6, 9 => W 0 0
        | 6, 10 => W 0 1
        | 7, 11 | 8, 12 => 1
        | _, _ => 0 := by rfl

section HatFormRowApply

variable (c₂₅ c₃₆ : R) (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
  (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R) (j : Fin 13)

@[simp] theorem n23HatForm_zero_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 0 j =
      if j = 4 then 1 else if j = 7 then H₁₅ 0 0 else if j = 8 then H₁₅ 0 1
      else if j = 9 then H₁₆ 0 0 else if j = 10 then H₁₆ 0 1
      else if j = 11 then H₁₇ 0 0 else if j = 12 then H₁₇ 0 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_one_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 1 j =
      if j = 5 then 1 else if j = 7 then H₁₅ 1 0 else if j = 8 then H₁₅ 1 1
      else if j = 9 then H₁₆ 1 0 else if j = 10 then H₁₆ 1 1
      else if j = 11 then H₁₇ 1 0 else if j = 12 then H₁₇ 1 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_two_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 2 j =
      if j = 7 then c₂₅ else if j = 9 then H₂₆ 0 0 else if j = 10 then H₂₆ 0 1
      else if j = 11 then H₂₇ 0 0 else if j = 12 then H₂₇ 0 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_three_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 3 j =
      if j = 8 then c₂₅ else if j = 9 then H₂₆ 1 0 else if j = 10 then H₂₆ 1 1
      else if j = 11 then H₂₇ 1 0 else if j = 12 then H₂₇ 1 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_four_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 4 j =
      if j = 9 then c₃₆ * T 0 0 else if j = 10 then c₃₆ * T 0 1
      else if j = 11 then H₃₇ 0 0 else if j = 12 then H₃₇ 0 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_five_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 5 j =
      if j = 9 then c₃₆ * T 1 0 else if j = 10 then c₃₆ * T 1 1
      else if j = 11 then H₃₇ 1 0 else if j = 12 then H₃₇ 1 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_six_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 6 j =
      if j = 9 then W 0 0 else if j = 10 then W 0 1 else 0 := by fin_cases j <;> rfl

@[simp] theorem n23HatForm_seven_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 7 j = if j = 11 then 1 else 0 := by
  fin_cases j <;> rfl

@[simp] theorem n23HatForm_eight_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 8 j = if j = 12 then 1 else 0 := by
  fin_cases j <;> rfl

@[simp] theorem n23HatForm_nine_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 9 j = 0 := by rfl
@[simp] theorem n23HatForm_ten_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 10 j = 0 := by rfl
@[simp] theorem n23HatForm_eleven_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 11 j = 0 := by rfl
@[simp] theorem n23HatForm_twelve_apply :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ 12 j = 0 := by rfl

end HatFormRowApply

@[simp]
theorem map_n23HatForm [FunLike F R S] [RingHomClass F R S] (φ : F) (c₂₅ c₃₆ : R)
    (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R) :
    (n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇).map φ =
      n23HatForm (φ c₂₅) (φ c₃₆) (T.map φ) (W.map φ) (H₁₅.map φ) (H₁₆.map φ) (H₁₇.map φ)
        (H₂₆.map φ) (H₂₇.map φ) (H₃₇.map φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Setting `c₂₅ = 1`, `c₃₆ = 1`, and all six auxiliary blocks to `0` recovers `n23ParamB₀ T W`. -/
theorem n23HatForm_one_one_zero (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R) :
    n23HatForm 1 1 T W 0 0 0 0 0 0 = n23ParamB₀ T W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

section HatFormProps

variable (c₂₅ c₃₆ : R) (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
  (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R)

/-- Left multiplication of an arbitrary $13 \times 13$ matrix `M` by `Matrix.n23HatForm`. -/
theorem n23HatForm_mul_apply (M : Matrix (Fin 13) (Fin 13) R) (i j : Fin 13) :
    (n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ * M) i j =
      match i.val with
      | 0 =>
          M 4 j + H₁₅ 0 0 * M 7 j + H₁₅ 0 1 * M 8 j + H₁₆ 0 0 * M 9 j + H₁₆ 0 1 * M 10 j +
            H₁₇ 0 0 * M 11 j + H₁₇ 0 1 * M 12 j
      | 1 =>
          M 5 j + H₁₅ 1 0 * M 7 j + H₁₅ 1 1 * M 8 j + H₁₆ 1 0 * M 9 j + H₁₆ 1 1 * M 10 j +
            H₁₇ 1 0 * M 11 j + H₁₇ 1 1 * M 12 j
      | 2 =>
          c₂₅ * M 7 j + H₂₆ 0 0 * M 9 j + H₂₆ 0 1 * M 10 j +
            H₂₇ 0 0 * M 11 j + H₂₇ 0 1 * M 12 j
      | 3 =>
          c₂₅ * M 8 j + H₂₆ 1 0 * M 9 j + H₂₆ 1 1 * M 10 j +
            H₂₇ 1 0 * M 11 j + H₂₇ 1 1 * M 12 j
      | 4 =>
          (c₃₆ * T 0 0) * M 9 j + (c₃₆ * T 0 1) * M 10 j +
            H₃₇ 0 0 * M 11 j + H₃₇ 0 1 * M 12 j
      | 5 =>
          (c₃₆ * T 1 0) * M 9 j + (c₃₆ * T 1 1) * M 10 j +
            H₃₇ 1 0 * M 11 j + H₃₇ 1 1 * M 12 j
      | 6 => W 0 0 * M 9 j + W 0 1 * M 10 j
      | 7 => M 11 j
      | 8 => M 12 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]; fin_cases i <;> simp

/-- Explicit product `n23ParamA₀ R * n23HatForm ... = E_{0,11} + E_{1,12}`. -/
theorem n23ParamA₀_mul_n23HatForm :
    n23ParamA₀ R * n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ =
      single 0 11 1 + single 1 12 1 := by
  ext i j; rw [n23ParamA₀_mul_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit product `n23HatForm ... * n23ParamA₀ R = E_{0,11} + E_{1,12}`. -/
theorem n23HatForm_mul_n23ParamA₀ :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ * n23ParamA₀ R =
      single 0 11 1 + single 1 12 1 := by
  ext i j; rw [mul_n23ParamA₀_apply]; fin_cases i <;> fin_cases j <;> simp

private lemma n23HatForm_sq_eq_zero_of_row_ge_four {i : Fin 13} (hi : 4 ≤ i.val) (j : Fin 13) :
    (n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ ^ 2) i j = 0 := by
  rw [sq, n23HatForm_mul_apply]; fin_cases i <;> dsimp at hi ⊢ <;> first | omega | simp

@[simp]
theorem n23HatForm_cube :
    n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ ^ 3 = 0 := by
  set B := n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇
  rw [pow_succ']; ext i j
  have hge : ∀ k : Fin 13, 4 ≤ k.val → (B ^ 2) k j = 0 := fun k hk ↦
    n23HatForm_sq_eq_zero_of_row_ge_four c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ hk j
  rw [n23HatForm_mul_apply]
  fin_cases i <;> simp [B, hge 4 (by decide), hge 5 (by decide), hge 7 (by decide),
    hge 8 (by decide), hge 9 (by decide), hge 10 (by decide), hge 11 (by decide),
    hge 12 (by decide)]

@[simp]
theorem n23ParamA₀_mul_n23HatForm_sq :
    n23ParamA₀ R * n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ ^ 2 = 0 := by
  set B := n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇
  ext i j
  have hge : ∀ k : Fin 13, 4 ≤ k.val → (B ^ 2) k j = 0 := fun k hk ↦
    n23HatForm_sq_eq_zero_of_row_ge_four c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ hk j
  rw [n23ParamA₀_mul_apply]
  fin_cases i <;> simp [B, hge 7 (by decide), hge 8 (by decide), hge 9 (by decide),
    hge 10 (by decide), hge 11 (by decide), hge 12 (by decide)]

/-- Over every semiring `R`, `(n23ParamA₀ R, n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇)`
belongs to $\mathcal{N}_{23}(R)$ for all scalars `c₂₅, c₃₆` and blocks `T, W, H₁₅..H₃₇`. -/
theorem isN23Pair_n23HatForm :
    IsN23Pair (n23ParamA₀ R, n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) := by
  rw [isN23Pair_iff]
  refine ⟨?_, n23ParamA₀_sq R, n23HatForm_cube c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇,
    n23ParamA₀_mul_n23HatForm_sq c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇⟩
  change n23ParamA₀ R * _ = _ * n23ParamA₀ R
  rw [n23ParamA₀_mul_n23HatForm, n23HatForm_mul_n23ParamA₀]

end HatFormProps

end Semiring

/-! ### Reduction of Special Quadratic Evaluations to $\widehat{B}_0$ -/

section Reduction

private def projTopDiag (R : Type*) [Semiring R] : Matrix (Fin 13) (Fin 13) R :=
  diagonal fun i ↦ if i.val < 6 then 1 else 0

private def projBotDiag (R : Type*) [Semiring R] : Matrix (Fin 13) (Fin 13) R :=
  diagonal fun i ↦ if i.val < 6 then 0 else 1

private lemma projTopDiag_add_projBotDiag (R : Type*) [Semiring R] :
    projTopDiag R + projBotDiag R = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [projTopDiag, projBotDiag]
  · simp [projTopDiag, projBotDiag, hij]

private lemma projTopDiag_mul_self (R : Type*) [Semiring R] :
    projTopDiag R * projTopDiag R = projTopDiag R := by
  rw [projTopDiag, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

private lemma projBotDiag_mul_self (R : Type*) [Semiring R] :
    projBotDiag R * projBotDiag R = projBotDiag R := by
  rw [projBotDiag, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

private lemma projTopDiag_mul_projBotDiag (R : Type*) [Semiring R] :
    projTopDiag R * projBotDiag R = 0 := by
  rw [projTopDiag, projBotDiag, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> simp
  · simp [hij]

private lemma projBotDiag_mul_projTopDiag (R : Type*) [Semiring R] :
    projBotDiag R * projTopDiag R = 0 := by
  rw [projBotDiag, projTopDiag, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> simp
  · simp [hij]

private def n23UpperNil {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 13) (Fin 13) A :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 => α₁ • T 0 0
    | 0, 3 => α₁ • T 0 1
    | 1, 2 => α₁ • T 1 0
    | 1, 3 => α₁ • T 1 1
    | 0, 4 | 1, 5 => algebraMap K A α₂
    | 2, 4 | 3, 5 => algebraMap K A α₁
    | _, _ => 0

private def n23UpperNilSq {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ : K) (T : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 13) (Fin 13) A :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 => (α₁ * α₁) • T 0 0
    | 0, 5 => (α₁ * α₁) • T 0 1
    | 1, 4 => (α₁ * α₁) • T 1 0
    | 1, 5 => (α₁ * α₁) • T 1 1
    | _, _ => 0

private lemma projTopDiag_mul_n23UpperNil {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    projTopDiag A * n23UpperNil α₁ α₂ T = n23UpperNil α₁ α₂ T := by
  ext i j; rw [projTopDiag, diagonal_mul]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNil] <;> simp

private lemma n23UpperNil_mul_projTopDiag {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    n23UpperNil α₁ α₂ T * projTopDiag A = n23UpperNil α₁ α₂ T := by
  ext i j; rw [projTopDiag, mul_diagonal]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNil] <;> simp

private lemma projBotDiag_mul_n23UpperNil {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    projBotDiag A * n23UpperNil α₁ α₂ T = 0 := by
  ext i j; rw [projBotDiag, diagonal_mul]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNil] <;> simp

private lemma n23UpperNil_mul_projBotDiag {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    n23UpperNil α₁ α₂ T * projBotDiag A = 0 := by
  ext i j; rw [projBotDiag, mul_diagonal]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNil] <;> simp

private lemma n23UpperNil_mul_apply {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) (M : Matrix (Fin 13) (Fin 13) A) (i j : Fin 13) :
    (n23UpperNil α₁ α₂ T * M) i j =
      match i.val with
      | 0 => (α₁ • T 0 0) * M 2 j + (α₁ • T 0 1) * M 3 j + algebraMap K A α₂ * M 4 j
      | 1 => (α₁ • T 1 0) * M 2 j + (α₁ • T 1 1) * M 3 j + algebraMap K A α₂ * M 5 j
      | 2 => algebraMap K A α₁ * M 4 j
      | 3 => algebraMap K A α₁ * M 5 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]; fin_cases i <;> dsimp [n23UpperNil] <;> simp

private lemma n23UpperNilSq_mul_apply {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ : K) (T : Matrix (Fin 2) (Fin 2) A) (M : Matrix (Fin 13) (Fin 13) A) (i j : Fin 13) :
    (n23UpperNilSq α₁ T * M) i j =
      match i.val with
      | 0 => ((α₁ * α₁) • T 0 0) * M 4 j + ((α₁ * α₁) • T 0 1) * M 5 j
      | 1 => ((α₁ * α₁) • T 1 0) * M 4 j + ((α₁ * α₁) • T 1 1) * M 5 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin13]; fin_cases i <;> dsimp [n23UpperNilSq] <;> simp

private lemma n23UpperNil_sq {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    n23UpperNil α₁ α₂ T ^ 2 = n23UpperNilSq α₁ T := by
  rw [sq]; ext i j; rw [n23UpperNil_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNil, n23UpperNilSq] <;>
    simp [Algebra.mul_smul_comm, smul_smul, Algebra.algebraMap_eq_smul_one]

private lemma n23UpperNil_cube {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    n23UpperNil α₁ α₂ T ^ 3 = 0 := by
  rw [pow_succ', n23UpperNil_sq]; ext i j; rw [n23UpperNil_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [n23UpperNilSq] <;> simp

private def n23ConjD {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    (Matrix (Fin 13) (Fin 13) A)ˣ where
  val := α • projTopDiag A + n23UpperNil α₁ α₂ T + projBotDiag A
  inv :=
    α⁻¹ • projTopDiag A - (α⁻¹ ^ 2) • n23UpperNil α₁ α₂ T +
      (α⁻¹ ^ 3) • n23UpperNil α₁ α₂ T ^ 2 + projBotDiag A
  val_inv := by
    have hPN2 : projTopDiag A * n23UpperNil α₁ α₂ T ^ 2 = n23UpperNil α₁ α₂ T ^ 2 := by
      rw [sq, ← Matrix.mul_assoc, projTopDiag_mul_n23UpperNil]
    have hQN2 : projBotDiag A * n23UpperNil α₁ α₂ T ^ 2 = 0 := by
      rw [sq, ← Matrix.mul_assoc, projBotDiag_mul_n23UpperNil, zero_mul]
    have hN3 : n23UpperNil α₁ α₂ T * n23UpperNil α₁ α₂ T ^ 2 = 0 := by
      rw [← pow_succ', n23UpperNil_cube]
    have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα
    have hc2 : α⁻¹ ^ 2 * α = α⁻¹ := by rw [sq, mul_assoc, hc1, mul_one]
    have hc3 : α⁻¹ ^ 3 * α = α⁻¹ ^ 2 := by rw [pow_succ _ 2, mul_assoc, hc1, mul_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul,
      projTopDiag_mul_self, projBotDiag_mul_self, projTopDiag_mul_projBotDiag,
      projBotDiag_mul_projTopDiag, projTopDiag_mul_n23UpperNil, n23UpperNil_mul_projTopDiag,
      projBotDiag_mul_n23UpperNil, n23UpperNil_mul_projBotDiag,
      (sq (n23UpperNil α₁ α₂ T)).symm, hPN2, hQN2, hN3, hc1, hc2, hc3, one_smul, smul_zero]
    rw [← projTopDiag_add_projBotDiag A]; abel
  inv_val := by
    have hN2P : n23UpperNil α₁ α₂ T ^ 2 * projTopDiag A = n23UpperNil α₁ α₂ T ^ 2 := by
      rw [sq, Matrix.mul_assoc, n23UpperNil_mul_projTopDiag]
    have hN2Q : n23UpperNil α₁ α₂ T ^ 2 * projBotDiag A = 0 := by
      rw [sq, Matrix.mul_assoc, n23UpperNil_mul_projBotDiag, mul_zero]
    have hN3 : n23UpperNil α₁ α₂ T ^ 2 * n23UpperNil α₁ α₂ T = 0 := by
      rw [← pow_succ, n23UpperNil_cube]
    have hc1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    have hc2 : α * α⁻¹ ^ 2 = α⁻¹ := by rw [sq, ← mul_assoc, hc1, one_mul]
    have hc3 : α * α⁻¹ ^ 3 = α⁻¹ ^ 2 := by rw [pow_succ' _ 2, ← mul_assoc, hc1, one_mul]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul,
      projTopDiag_mul_self, projBotDiag_mul_self, projTopDiag_mul_projBotDiag,
      projBotDiag_mul_projTopDiag, projTopDiag_mul_n23UpperNil, n23UpperNil_mul_projTopDiag,
      projBotDiag_mul_n23UpperNil, n23UpperNil_mul_projBotDiag,
      (sq (n23UpperNil α₁ α₂ T)).symm, hN2P, hN2Q, hN3, hc1, hc2, hc3, one_smul, smul_zero]
    rw [← projTopDiag_add_projBotDiag A]; abel

private lemma mul_n23ConjD_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (M : Matrix (Fin 13) (Fin 13) A) (i j : Fin 13) :
    (M * (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A)) i j =
      match j.val with
      | 0 => M i 0 * algebraMap K A α
      | 1 => M i 1 * algebraMap K A α
      | 2 => M i 0 * (α₁ • T 0 0) + M i 1 * (α₁ • T 1 0) + M i 2 * algebraMap K A α
      | 3 => M i 0 * (α₁ • T 0 1) + M i 1 * (α₁ • T 1 1) + M i 3 * algebraMap K A α
      | 4 => M i 0 * algebraMap K A α₂ + M i 2 * algebraMap K A α₁ + M i 4 * algebraMap K A α
      | 5 => M i 1 * algebraMap K A α₂ + M i 3 * algebraMap K A α₁ + M i 5 * algebraMap K A α
      | _ => M i j := by
  change (M * (α • projTopDiag A + n23UpperNil α₁ α₂ T + projBotDiag A)) i j = _
  rw [Matrix.mul_apply, sum_fin13]
  fin_cases j <;> dsimp [projTopDiag, projBotDiag, n23UpperNil] <;>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm]

private def n23DiagVec {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] (c : K) :
    Fin 13 → A :=
  fun i ↦ match i.val with
    | 0 | 1 | 6 | 7 | 8 => algebraMap K A c
    | _ => 1

private def n23ConjZ {K A : Type*} [Field K] [Semiring A] [Algebra K A] {β : K} (hβ : β ≠ 0) :
    (Matrix (Fin 13) (Fin 13) A)ˣ where
  val := diagonal (n23DiagVec β)
  inv := diagonal (n23DiagVec β⁻¹)
  val_inv := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> dsimp [n23DiagVec] <;> simp [← map_mul, mul_inv_cancel₀ hβ]
    · simp [hij]
  inv_val := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> dsimp [n23DiagVec] <;> simp [← map_mul, inv_mul_cancel₀ hβ]
    · simp [hij]

private lemma mul_n23ParamA₀_n23ConjD {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α α₁ α₂ : K} (hα : α ≠ 0) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) :
    (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) * n23ParamA₀ A =
      bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
        (specialQuadF α α₁ α₂) := by
  rw [bivarEval_specialQuadF, n23ParamB₀_sq, n23ParamA₀_mul_n23ParamB₀]
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_n23ParamA₀_apply]; dsimp only [n23ConjD]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    dsimp [projTopDiag, projBotDiag, n23UpperNil] <;>
    simp [Algebra.algebraMap_eq_smul_one]

private lemma n23ParamA₀_mul_n23ConjD {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α α₁ α₂ : K} (hα : α ≠ 0) (T : Matrix (Fin 2) (Fin 2) A) :
    n23ParamA₀ A * (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) = n23ParamA₀ A := by
  refine Matrix.ext fun i j ↦ ?_
  rw [n23ParamA₀_mul_apply]; dsimp only [n23ConjD]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;>
    first | (simp; done) | (fin_cases j <;> simp [projTopDiag, projBotDiag, n23UpperNil])

private lemma n23ConjD_conj_specialQuadF {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α α₁ α₂ : K} (hα : α ≠ 0) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) :
    (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) *
        bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
          (specialQuadF α α₁ α₂) *
        (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) =
      n23ParamA₀ A := by
  rw [← mul_n23ParamA₀_n23ConjD hα T W, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    n23ParamA₀_mul_n23ConjD hα T]

private lemma n23ConjZ_conj_n23ParamA₀ {K A : Type*} [Field K] [Semiring A] [Algebra K A]
    {β : K} (hβ : β ≠ 0) :
    (↑(n23ConjZ (A := A) hβ)⁻¹ : Matrix (Fin 13) (Fin 13) A) * n23ParamA₀ A *
        (n23ConjZ (A := A) hβ : Matrix (Fin 13) (Fin 13) A) =
      n23ParamA₀ A := by
  have hZ1 : (↑(n23ConjZ (A := A) hβ)⁻¹ : Matrix (Fin 13) (Fin 13) A) =
      diagonal (n23DiagVec β⁻¹) := rfl
  have hZ2 : (n23ConjZ (A := A) hβ : Matrix (Fin 13) (Fin 13) A) =
      diagonal (n23DiagVec β) := rfl
  rw [hZ1, hZ2]
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> dsimp [n23DiagVec] <;>
    simp [← map_mul, inv_mul_cancel₀ hβ]

private def n23E₁₃ (R : Type*) [Semiring R] : Matrix (Fin 13) (Fin 13) R :=
  single 0 4 1 + single 1 5 1

private lemma n23ConjD_inv_val {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A) :
    (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) =
      α⁻¹ • projTopDiag A - (α⁻¹ ^ 2) • n23UpperNil α₁ α₂ T +
        (α⁻¹ ^ 3) • n23UpperNilSq α₁ T + projBotDiag A := by
  change α⁻¹ • projTopDiag A - (α⁻¹ ^ 2) • n23UpperNil α₁ α₂ T +
      (α⁻¹ ^ 3) • n23UpperNil α₁ α₂ T ^ 2 + projBotDiag A = _
  rw [n23UpperNil_sq]

private lemma n23ConjD_conj_E₁₃ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ β : K) (T : Matrix (Fin 2) (Fin 2) A) :
    (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) * (β • n23E₁₃ A) *
        (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) =
      β • n23E₁₃ A := by
  have hL : (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) * n23E₁₃ A =
      α⁻¹ • n23E₁₃ A := by
    rw [n23ConjD_inv_val]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_mul, Matrix.sub_mul, Algebra.smul_mul_assoc,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, projTopDiag, projBotDiag,
      diagonal_mul, n23UpperNil_mul_apply, n23UpperNilSq_mul_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [n23E₁₃]
  have hR : n23E₁₃ A * (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) = α • n23E₁₃ A := by
    refine Matrix.ext fun i j ↦ ?_
    rw [mul_n23ConjD_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [n23E₁₃, Algebra.algebraMap_eq_smul_one]
  rw [Algebra.mul_smul_comm, hL, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hR,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one]

private lemma n23ConjD_inv_mul_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (M : Matrix (Fin 13) (Fin 13) A) (i j : Fin 13) :
    ((↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) * M) i j =
      α⁻¹ • ((if i.val < 6 then 1 else 0) * M i j) -
        (α⁻¹ ^ 2) •
          (match i.val with
          | 0 => (α₁ • T 0 0) * M 2 j + (α₁ • T 0 1) * M 3 j + algebraMap K A α₂ * M 4 j
          | 1 => (α₁ • T 1 0) * M 2 j + (α₁ • T 1 1) * M 3 j + algebraMap K A α₂ * M 5 j
          | 2 => algebraMap K A α₁ * M 4 j
          | 3 => algebraMap K A α₁ * M 5 j
          | _ => 0) +
        (α⁻¹ ^ 3) •
          (match i.val with
          | 0 => ((α₁ * α₁) • T 0 0) * M 4 j + ((α₁ * α₁) • T 0 1) * M 5 j
          | 1 => ((α₁ * α₁) • T 1 0) * M 4 j + ((α₁ * α₁) • T 1 1) * M 5 j
          | _ => 0) +
        (if i.val < 6 then 0 else 1) * M i j := by
  rw [n23ConjD_inv_val]
  simp only [Matrix.add_mul, Matrix.sub_mul, Algebra.smul_mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, projTopDiag, projBotDiag,
    diagonal_mul, n23UpperNil_mul_apply, n23UpperNilSq_mul_apply]

private lemma n23ConjD_inv_mul_apply_of_ge_six {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {α : K} (hα : α ≠ 0) (α₁ α₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (M : Matrix (Fin 13) (Fin 13) A) {i : Fin 13} (hi : 6 ≤ i.val) (j : Fin 13) :
    ((↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) * M) i j = M i j := by
  rw [n23ConjD_inv_mul_apply]
  fin_cases i <;> dsimp at hi ⊢ <;> first | omega | simp

section ConjHelpers

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private noncomputable def n23R₀g (γ β β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (W : Matrix (Fin 1) (Fin 2) A) : Matrix (Fin 13) (Fin 13) A :=
  bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
    (specialQuadG γ β β₁ β₂) - β • n23E₁₃ A

private lemma n23R₀g_def_expand (γ β β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (W : Matrix (Fin 1) (Fin 2) A) :
    n23R₀g γ β β₁ β₂ T W =
      γ • n23ParamA₀ A + β • n23ParamB₀ T W +
        β₁ • (single 0 9 (T 0 0) + single 0 10 (T 0 1) + single 1 9 (T 1 0) +
          single 1 10 (T 1 1) + single 2 11 1 + single 3 12 1) +
        β₂ • (single 0 11 1 + single 1 12 1) - β • n23E₁₃ A := by
  rw [n23R₀g, bivarEval_specialQuadG, n23ParamB₀_sq, n23ParamA₀_mul_n23ParamB₀]

private lemma n23R₀g_eq_zero_of_col_lt_seven (γ β β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (W : Matrix (Fin 1) (Fin 2) A) (i : Fin 13) {k : Fin 13} (hk : k.val < 7) :
    n23R₀g γ β β₁ β₂ T W i k = 0 := by
  rw [n23R₀g_def_expand]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, n23E₁₃]
  fin_cases k <;> dsimp at hk ⊢ <;> try omega
  all_goals (fin_cases i <;> simp)

private lemma mul_n23R₀g_eq_zero_of_col_lt_seven (γ β β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A)
    (W : Matrix (Fin 1) (Fin 2) A) (M : Matrix (Fin 13) (Fin 13) A) (i : Fin 13)
    {j : Fin 13} (hj : j.val < 7) :
    (M * n23R₀g γ β β₁ β₂ T W) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W k hj, mul_zero]

private lemma n23R₀g_mul_n23ConjD {α : K} (hα : α ≠ 0) (α₁ α₂ γ β β₁ β₂ : K)
    (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) :
    n23R₀g γ β β₁ β₂ T W * (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) =
      n23R₀g γ β β₁ β₂ T W := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_n23ConjD_apply]
  fin_cases j <;> dsimp <;>
    simp [n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 0) (by decide),
      n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 1) (by decide),
      n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 2) (by decide),
      n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 3) (by decide),
      n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 4) (by decide),
      n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W i (k := 5) (by decide)]

private lemma n23ConjD_conj_specialQuadG {α : K} (hα : α ≠ 0) (α₁ α₂ γ β β₁ β₂ : K)
    (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) :
    (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) *
        bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
          (specialQuadG γ β β₁ β₂) *
        (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A) =
      β • n23E₁₃ A +
        (↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) * n23R₀g γ β β₁ β₂ T W := by
  have hdecomp :
      bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
          (specialQuadG γ β β₁ β₂) =
        β • n23E₁₃ A + n23R₀g γ β β₁ β₂ T W :=
    (add_sub_cancel (β • n23E₁₃ A) _).symm
  rw [hdecomp, Matrix.mul_add, Matrix.add_mul, n23ConjD_conj_E₁₃, Matrix.mul_assoc,
    n23R₀g_mul_n23ConjD]

private noncomputable def n23ConjB₂ {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (α₁ α₂ γ β₁ β₂ : K)
    (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) : Matrix (Fin 13) (Fin 13) A :=
  (↑(n23ConjZ (A := A) hβ)⁻¹ : Matrix (Fin 13) (Fin 13) A) *
    ((↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) *
      bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
        (specialQuadG γ β β₁ β₂) *
      (n23ConjD hα α₁ α₂ T : Matrix (Fin 13) (Fin 13) A)) *
    (n23ConjZ (A := A) hβ : Matrix (Fin 13) (Fin 13) A)

private lemma n23ConjB₂_apply_eq {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (α₁ α₂ γ β₁ β₂ : K)
    (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) (i j : Fin 13) :
    n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W i j =
      n23DiagVec β⁻¹ i *
        (β • n23E₁₃ A i j +
          ((↑(n23ConjD hα α₁ α₂ T)⁻¹ : Matrix (Fin 13) (Fin 13) A) *
            n23R₀g γ β β₁ β₂ T W) i j) *
        n23DiagVec β j := by
  have hZ1 : (↑(n23ConjZ (A := A) hβ)⁻¹ : Matrix (Fin 13) (Fin 13) A) =
      diagonal (n23DiagVec β⁻¹) := rfl
  have hZ2 : (n23ConjZ (A := A) hβ : Matrix (Fin 13) (Fin 13) A) =
      diagonal (n23DiagVec β) := rfl
  rw [n23ConjB₂, hZ1, hZ2, n23ConjD_conj_specialQuadG, mul_diagonal, diagonal_mul,
    Matrix.add_apply, Matrix.smul_apply]

private lemma n23ConjB₂_eq_n23HatForm_of_col_lt_seven {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (α₁ α₂ γ β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) A) (i : Fin 13) {j : Fin 13}
    (hj : j.val < 7) :
    n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W i j =
      n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
        T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ i j := by
  rw [n23ConjB₂_apply_eq, mul_n23R₀g_eq_zero_of_col_lt_seven γ β β₁ β₂ T W _ i hj, add_zero]
  fin_cases j <;> dsimp at hj ⊢ <;> try omega
  all_goals
    fin_cases i <;> dsimp [n23DiagVec] <;>
      simp [n23E₁₃, Algebra.mul_smul_comm, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_inv_cancel₀ hβ]

private lemma n23ConjB₂_eq_n23HatForm_rows_two_three {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (α₁ α₂ γ β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) A)
    (hH₂₆ : H₂₆ = Matrix.of fun r s ↦
      n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W ⟨2 + r.val, by omega⟩ ⟨9 + s.val, by omega⟩)
    (hH₂₇ : H₂₇ = Matrix.of fun r s ↦
      n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W ⟨2 + r.val, by omega⟩ ⟨11 + s.val, by omega⟩)
    {i j : Fin 13} (hi : i = 2 ∨ i = 3) (hj7 : 7 ≤ j.val) :
    n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W i j =
      n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
        T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ i j := by
  rcases hi with rfl | rfl
  · fin_cases j <;> dsimp at hj7 ⊢ <;> try omega
    · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
      simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one,
        smul_smul, div_eq_mul_inv, sq, mul_assoc, mul_comm]
    · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
      simp [n23E₁₃, n23R₀g_def_expand]
    all_goals simp [hH₂₆, hH₂₇]
  · fin_cases j <;> dsimp at hj7 ⊢ <;> try omega
    · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
      simp [n23E₁₃, n23R₀g_def_expand]
    · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
      simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one,
        smul_smul, div_eq_mul_inv, sq, mul_assoc, mul_comm]
    all_goals simp [hH₂₆, hH₂₇]

private lemma n23ConjB₂_eq_n23HatForm_rows_four_five {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (α₁ α₂ γ β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) A)
    (hH₃₇ : H₃₇ = Matrix.of fun r s ↦
      n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W ⟨4 + r.val, by omega⟩ ⟨11 + s.val, by omega⟩)
    {i j : Fin 13} (hi : i = 4 ∨ i = 5) (hj7 : 7 ≤ j.val) :
    n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W i j =
      n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
        T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ i j := by
  rcases hi with rfl | rfl <;>
    (fin_cases j <;> dsimp at hj7 ⊢ <;> try omega
     · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
       simp [n23E₁₃, n23R₀g_def_expand]
     · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
       simp [n23E₁₃, n23R₀g_def_expand]
     · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
       simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one,
         Algebra.smul_mul_assoc, smul_smul, div_eq_mul_inv, mul_comm]
     · rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply]; dsimp [n23DiagVec]
       simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one,
         Algebra.smul_mul_assoc, smul_smul, div_eq_mul_inv, mul_comm]
     all_goals simp [hH₃₇])

private lemma n23ConjB₂_eq_n23HatForm_rows_ge_six {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (α₁ α₂ γ β₁ β₂ : K) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A)
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) A) {i j : Fin 13}
    (hi : 6 ≤ i.val) (hj7 : 7 ≤ j.val) :
    n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W i j =
      n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
        T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ i j := by
  rw [n23ConjB₂_apply_eq, n23ConjD_inv_mul_apply_of_ge_six hα α₁ α₂ T _ hi j]
  fin_cases i <;> dsimp [n23DiagVec] at hi ⊢ <;> try omega
  · fin_cases j <;> dsimp [n23DiagVec] at hj7 ⊢ <;> first | omega |
      simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one, smul_smul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_inv_cancel₀ hβ]
  · fin_cases j <;> dsimp [n23DiagVec] at hj7 ⊢ <;> first | omega |
      simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one, smul_smul,
        Algebra.mul_smul_comm, mul_inv_cancel₀ hβ]
  · fin_cases j <;> dsimp [n23DiagVec] at hj7 ⊢ <;> first | omega |
      simp [n23E₁₃, n23R₀g_def_expand, Algebra.algebraMap_eq_smul_one, smul_smul,
        Algebra.mul_smul_comm, mul_inv_cancel₀ hβ]
  all_goals simp [n23E₁₃, n23R₀g_def_expand]

private lemma exists_n23HatForm_isSimilarPair_specialQuad_param {α β α₁ α₂ γ β₁ β₂ : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (T : Matrix (Fin 2) (Fin 2) A) (W : Matrix (Fin 1) (Fin 2) A) :
    ∃ H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) A,
      IsN23Pair (n23ParamA₀ A,
        n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
          T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) ∧
      IsSimilarPair
        (bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
          (specialQuadF α α₁ α₂),
         bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
          (specialQuadG γ β β₁ β₂))
        (n23ParamA₀ A,
         n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
           T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) := by
  let B₂ := n23ConjB₂ hα hβ α₁ α₂ γ β₁ β₂ T W
  let H₁₅ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨r.val, by omega⟩ ⟨7 + s.val, by omega⟩
  let H₁₆ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨r.val, by omega⟩ ⟨9 + s.val, by omega⟩
  let H₁₇ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨r.val, by omega⟩ ⟨11 + s.val, by omega⟩
  let H₂₆ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨2 + r.val, by omega⟩ ⟨9 + s.val, by omega⟩
  let H₂₇ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨2 + r.val, by omega⟩ ⟨11 + s.val, by omega⟩
  let H₃₇ : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun r s ↦ B₂ ⟨4 + r.val, by omega⟩ ⟨11 + s.val, by omega⟩
  have hB₂_eq : B₂ =
      n23HatForm (algebraMap K A (β ^ 2 / α)) (algebraMap K A (β / α))
        T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hj : j.val < 7
    · exact n23ConjB₂_eq_n23HatForm_of_col_lt_seven hα hβ α₁ α₂ γ β₁ β₂ T W
        H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ i hj
    · have hj7 : 7 ≤ j.val := Nat.le_of_not_lt hj
      fin_cases i
      · fin_cases j <;> dsimp at hj7 ⊢ <;> first | omega | simp [B₂, H₁₅, H₁₆, H₁₇]
      · fin_cases j <;> dsimp at hj7 ⊢ <;> first | omega | simp [B₂, H₁₅, H₁₆, H₁₇]
      · exact n23ConjB₂_eq_n23HatForm_rows_two_three hα hβ α₁ α₂ γ β₁ β₂ T W
          H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ rfl rfl (Or.inl rfl) hj7
      · exact n23ConjB₂_eq_n23HatForm_rows_two_three hα hβ α₁ α₂ γ β₁ β₂ T W
          H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ rfl rfl (Or.inr rfl) hj7
      · exact n23ConjB₂_eq_n23HatForm_rows_four_five hα hβ α₁ α₂ γ β₁ β₂ T W
          H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ rfl (Or.inl rfl) hj7
      · exact n23ConjB₂_eq_n23HatForm_rows_four_five hα hβ α₁ α₂ γ β₁ β₂ T W
          H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ rfl (Or.inr rfl) hj7
      all_goals
        exact n23ConjB₂_eq_n23HatForm_rows_ge_six hα hβ α₁ α₂ γ β₁ β₂ T W
          H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ (by decide) hj7
  let D := n23ConjD hα α₁ α₂ T
  let Z := n23ConjZ (A := A) hβ
  refine ⟨H₁₅, H₁₆, H₁₇, H₂₆, H₂₇, H₃₇,
    isN23Pair_n23HatForm _ _ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇,
    (isSimilarPair_def _ _).mpr ⟨D * Z, ?_, ?_⟩⟩
  · rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    calc
      n23ParamA₀ A
        = (↑(Z⁻¹) : Matrix (Fin 13) (Fin 13) A) * n23ParamA₀ A *
            (Z : Matrix (Fin 13) (Fin 13) A) := (n23ConjZ_conj_n23ParamA₀ hβ).symm
      _ = (↑(Z⁻¹) : Matrix (Fin 13) (Fin 13) A) *
            ((↑(D⁻¹) : Matrix (Fin 13) (Fin 13) A) *
              bivarEval (n23ParamA₀ A) (n23ParamB₀ T W)
                (specialQuadF α α₁ α₂) *
              (D : Matrix (Fin 13) (Fin 13) A)) *
            (Z : Matrix (Fin 13) (Fin 13) A) := by
          rw [n23ConjD_conj_specialQuadF hα T W]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← hB₂_eq]
    simp only [B₂, n23ConjB₂, D, Z, Matrix.mul_assoc]

end ConjHelpers

/-- Over a field `K`, for any nonzero scalars `α, β : K` and arbitrary scalars `α₁, α₂, γ, β₁, β₂`,
the pair `(f(A₀, B₀), g(A₀, B₀))` over `FreeAlgebra K (Fin 2)` associated to `specialQuadF α α₁ α₂`
and `specialQuadG γ β β₁ β₂` is simultaneously similar to `(A₀, B̂₀)` in
$\mathcal{N}_{23}(\mathrm{FreeAlgebra}\ K\ (\mathrm{Fin}\ 2))$ for a normal-form matrix `B̂₀` with
stripe coefficients `β ^ 2 / α` and `β / α`. -/
theorem exists_n23HatForm_isSimilarPair_specialQuad {K : Type*} [Field K]
    {α β α₁ α₂ γ β₁ β₂ : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2)),
      IsN23Pair (n23WDefA₀ K,
        n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
          (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) ∧
      IsSimilarPair
        (bivarEval (n23WDefA₀ K) (n23WDefB₀ K)
          (specialQuadF α α₁ α₂),
         bivarEval (n23WDefA₀ K) (n23WDefB₀ K)
          (specialQuadG γ β β₁ β₂))
        (n23WDefA₀ K,
         n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
           (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) :=
  exists_n23HatForm_isSimilarPair_specialQuad_param hα hβ (n23BlockT K) (n23BlockW K)

/-- Block evaluation of `(n23WDefA₀ K, n23HatForm ...)` at any pair of `n × n` matrices `(M, N)`
over a `K`-algebra `A` belongs to $\mathcal{N}_{23}(A)$. -/
theorem isN23Pair_evalFreeAlgIn_n23HatForm {n K A : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring K] [Semiring A] [Algebra K A] (M N : Matrix n n A)
    (c₂₅ c₃₆ : FreeAlgebra K (Fin 2))
    (T : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2)))
    (W : Matrix (Fin 1) (Fin 2) (FreeAlgebra K (Fin 2)))
    (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2))) :
    IsN23Pair
      (evalFreeAlgIn M N (n23WDefA₀ K),
       evalFreeAlgIn M N (n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇)) := by
  have h := (isN23Pair_def _).mp (isN23Pair_n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇)
  rw [isN23Pair_iff]
  refine ⟨h.1.map (evalFreeAlgIn M N), ?_, ?_, ?_⟩
  · rw [← map_pow, n23WDefA₀_def, h.2.1, map_zero]
  · rw [← map_pow, h.2.2.1, map_zero]
  · rw [← map_pow, ← map_mul, n23WDefA₀_def, h.2.2.2, map_zero]

/-- Evaluated normal-form reduction over a field `K`: for any `n × n` matrices `M, N` over `K` and
nonzero scalars `α, β : K`, evaluating `specialQuadF α α₁ α₂` and `specialQuadG γ β β₁ β₂` at
`(evalFreeAlgIn M N (n23WDefA₀ K), evalFreeAlgIn M N (n23WDefB₀ K))` produces a pair simultaneously
similar to `(evalFreeAlgIn M N (n23WDefA₀ K), evalFreeAlgIn M N (n23HatForm ...))`. -/
theorem exists_n23HatForm_isSimilarPair_bivarEval_evalFreeAlgIn {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] (M N : Matrix n n K)
    {α β α₁ α₂ γ β₁ β₂ : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2)),
      IsSimilarPair
        (bivarEval (evalFreeAlgIn M N (n23WDefA₀ K))
          (evalFreeAlgIn M N (n23WDefB₀ K)) (specialQuadF α α₁ α₂),
         bivarEval (evalFreeAlgIn M N (n23WDefA₀ K))
          (evalFreeAlgIn M N (n23WDefB₀ K)) (specialQuadG γ β β₁ β₂))
        (evalFreeAlgIn M N (n23WDefA₀ K),
         evalFreeAlgIn M N
           (n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
             (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇)) := by
  obtain ⟨H₁₅, H₁₆, H₁₇, H₂₆, H₂₇, H₃₇, _, hsim⟩ :=
    exists_n23HatForm_isSimilarPair_specialQuad (K := K) (α₁ := α₁) (α₂ := α₂)
      (γ := γ) (β₁ := β₁) (β₂ := β₂) hα hβ
  obtain ⟨X, hX1, hX2⟩ := (isSimilarPair_def _ _).mp hsim
  let φ := evalFreeAlgIn (m := Fin 13) (K := K) M N
  refine ⟨H₁₅, H₁₆, H₁₇, H₂₆, H₂₇, H₃₇,
    (isSimilarPair_def _ _).mpr ⟨Units.map φ.toMonoidHom X, ?_, ?_⟩⟩
  · change φ (n23WDefA₀ K) =
      φ ↑(X⁻¹) * bivarEval (φ (n23WDefA₀ K)) (φ (n23WDefB₀ K))
        (specialQuadF α α₁ α₂) * φ X
    rw [← map_bivarEval, ← map_mul, ← map_mul, ← hX1]
  · change φ (n23HatForm _ _ _ _ _ _ _ _ _ _) =
      φ ↑(X⁻¹) * bivarEval (φ (n23WDefA₀ K)) (φ (n23WDefB₀ K))
        (specialQuadG γ β β₁ β₂) * φ X
    rw [← map_bivarEval, ← map_mul, ← map_mul, ← hX2]

end Reduction

end HatForm

end Papers.arxiv_2408_04244
